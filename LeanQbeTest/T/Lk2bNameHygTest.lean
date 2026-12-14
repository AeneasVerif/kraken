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
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
import LeanQbe.T.Examples.LeanKernel.Core.Name
import LeanQbe.T.Examples.LeanKernel.Core.Spec
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
import LeanQbe.T.Examples.LeanKernel.Core.FullCert
meta import Lean
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
meta import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
meta import LeanQbe.T.Examples.LeanKernel.Core.Name
meta import LeanQbe.T.Examples.LeanKernel.Core.Spec
meta import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
meta import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
meta import LeanQbe.T.Examples.LeanKernel.Core.FullCert

/-!
# Live Lean `4.38.0` Differential Suite for `_hyg` Macro Scopes & `replacePrefix`

Arch-isolated (`0` X64 / Arm64 imports, `<= std3`) end-to-end verification of `Core/Name.lean`,
`Core/Spec.lean`, `Core/ProofsCoreAlgNameHyg.lean`, and `Core/FullCert.lean`:
1. **Pure Spec Oracle vs Live Lean `4.38.0`**: exhaustive differential testing of
   `LkName.hasMacroScopes`, `LkName.eraseMacroScopes`, `LkName.extractMacroScopes`,
   `LkMacroScopesView.review`, `LkName.appendCore`, `LkName.append`, `LkName.appendAfter`,
   decimal `appendIndexAfter`, and `LkName.replacePrefix` across plain names, empty names,
   numeric names, hygienic `_hyg` names, multi-scope & nested `_@` module-scoped names,
   malformed `_hyg` edge cases, UTF-8 names, and >20-component deep spines.
2. **4-Way C0 Runtime Differential Suite + ASan/UBSan + Zero-Leak & OOM Checks**:
   serializes live Lean `4.38.0` inputs & oracle answers directly into arena memory and executes
   `lk_name_has_macro_scopes`, `lk_name_erase_macro_scopes`, `lk_name_append_core`,
   `lk_name_append`, `lk_name_append_after`, `lk_name_append_index_after`, and
   `lk_name_replace_prefix` across `FlatInterp`, unfused `FastInterp.RB64`, fused
   `FastInterp.RB64`, and `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror
   -fsanitize=address,undefined`, verifying `lk_name_eq`, exact cached `lk_name_hash`, and
   `rt->live_objs == 0ULL` on every operation and OOM path.
3. **`#assert_std3` Axiom Hygiene Gate** on all new macro-scope & `FullCert` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk2bNameHygTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgNameHyg
open LeanQbe.T.Examples.LeanKernel.Core.FullCert

/-! ## 1. Architecture-Isolation Guard (`0` X64 / Arm64 Imports) -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Lk2bNameHygTest leaked arch imports: {arch.toList}"

/-! ## 2. Live Lean `4.38.0` Name Corpus & Pure Spec Differential Oracle -/

private def toLkName : Lean.Name → LkName
  | .anonymous => .anonymous
  | .str p s => .str (toLkName p) s.toUTF8.toList
  | .num p n => .num (toLkName p) n

private def fromLkName : LkName → Lean.Name
  | .anonymous => .anonymous
  | .str p s => .str (fromLkName p) (String.fromUTF8! ⟨s.toArray⟩)
  | .num p n => .num (fromLkName p) n

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-- Build a deep hygienic name with 20 components after `_@` (forces stack realloc > 16). -/
private def mkDeepHygName : Lean.Name :=
  let base : Lean.Name := Lean.Name.mkStr (Lean.Name.mkStr .anonymous "Rec") "u"
  let ctx0 : Lean.Name :=
    (List.range 12).foldl (fun acc i => Lean.Name.mkStr acc s!"M{i}") .anonymous
  let n0 := Lean.addMacroScope ctx0 base 1
  let n1 := Lean.addMacroScope (Lean.Name.mkStr .anonymous "CtxB") n0 2
  let n2 := Lean.addMacroScope (Lean.Name.mkStr .anonymous "CtxC") n1 3
  (List.range 6).foldl (fun acc i => Lean.Name.mkNum acc (10 + i)) n2

/-- Rich corpus of live Lean `4.38.0` names covering plain, empty, numeric, `_hyg`, nested `_@`,
multi-module imported scopes, non-leaf `_hyg`, malformed `_hyg`, and >20-component deep spines. -/
private def hygCorpus : List Lean.Name :=
  let nEmpty : Lean.Name := .anonymous
  let nBlankStr : Lean.Name := .str .anonymous ""
  let nU : Lean.Name := .str .anonymous "u"
  let nFooBar : Lean.Name := .str (.str .anonymous "Foo") "bar"
  let nNum0 : Lean.Name := .num .anonymous 0
  let nNum42 : Lean.Name := .num .anonymous 42
  let nFooNum : Lean.Name := .num (.str .anonymous "Foo") 3
  let nUtf8 : Lean.Name := .str (.str .anonymous "α") "βγ"
  let nHyg1 : Lean.Name := Lean.addMacroScope `Main `u 1
  let nHyg2 : Lean.Name :=
    Lean.addMacroScope `Init.Data.List.Basic (Lean.Name.mkStr (.str .anonymous "foo") "bla") 2
  let nHygMultiScp : Lean.Name := Lean.addMacroScope `Init.Data.List.Basic nHyg2 5
  let nHygCtx : Lean.Name :=
    Lean.addMacroScope (.str (.num (.str .anonymous "MyMod") 123) "_hygCtx") `motive 42
  let nHygImp2 : Lean.Name :=
    Lean.addMacroScope `Init.Lean.Expr (Lean.addMacroScope `Init.Data.List.Basic `foo.bar 2) 4
  let nHygImp3 : Lean.Name :=
    Lean.addMacroScope `ModC (Lean.addMacroScope `ModB (Lean.addMacroScope `ModA `x 1) 2) 3
  let nHygImp3Multi : Lean.Name := Lean.addMacroScope `ModC nHygImp3 9
  let nHygNumBase : Lean.Name := Lean.addMacroScope `Main (.num (.str .anonymous "foo") 7) 11
  let nHygAnonBase : Lean.Name := Lean.addMacroScope `Main .anonymous 5
  let nHygNestedAt : Lean.Name :=
    Lean.addMacroScope `ModNew (.str (Lean.addMacroScope `ModOld `x 3) "sub") 8
  let nHygEmptyCtx : Lean.Name := .num (.str (.str `foo "_@") "_hyg") 1
  let nHygNumAfterAt : Lean.Name := .num (.str (.num (.str `foo "_@") 1) "_hyg") 2
  let nNonLeafHyg : Lean.Name := .str nHyg1 "tail"
  let nOnlyAt : Lean.Name := .str (.str `foo "_@") "Main"
  let nMalformedNoNum : Lean.Name := .str (.str (.str `foo "_@") "Main") "_hyg"
  let nDeep : Lean.Name := mkDeepHygName
  [ nEmpty, nBlankStr, nU, nFooBar, nNum0, nNum42, nFooNum, nUtf8
  , nHyg1, nHyg2, nHygMultiScp, nHygCtx, nHygImp2, nHygImp3, nHygImp3Multi
  , nHygNumBase, nHygAnonBase, nHygNestedAt, nHygEmptyCtx, nHygNumAfterAt
  , nNonLeafHyg, nOnlyAt, nMalformedNoNum, nDeep ]

#eval show IO Unit from do
  -- 2.1 `hasMacroScopes`, `eraseMacroScopes`, `extractMacroScopes`, `review`, `appendAfter`,
  --     `appendIndexAfter` against live Lean 4.38.0 on all 24 corpus names + big-Nat scope!
  let bigCorpus := hygCorpus ++
    [ .num (.str (.str (.str `big "_@") "Mod") "_hyg") (2 ^ 70 + 17)
    , .num (.str .anonymous "Big") (2 ^ 70 + 3) ]
  let suffixes := ["", "_ih", "_1", "_aux_0", "αβ"]
  let indices := [0, 1, 9, 10, 42, 123456]
  for n in bigCorpus do
    let lk := toLkName n
    assertEqIO lk.hasMacroScopes n.hasMacroScopes s!"hasMacroScopes ({n})"
    assertEqIO (fromLkName lk.eraseMacroScopes) n.eraseMacroScopes s!"eraseMacroScopes ({n})"
    let vLk := lk.extractMacroScopes
    let vUp := Lean.extractMacroScopes n
    assertEqIO (fromLkName vLk.name) vUp.name s!"extractMacroScopes.name ({n})"
    assertEqIO (fromLkName vLk.imported) vUp.imported s!"extractMacroScopes.imported ({n})"
    assertEqIO (fromLkName vLk.ctx) vUp.ctx s!"extractMacroScopes.ctx ({n})"
    assertEqIO vLk.scopes vUp.scopes s!"extractMacroScopes.scopes ({n})"
    assertEqIO (fromLkName vLk.review) vUp.review s!"MacroScopesView.review ({n})"
    for suf in suffixes do
      assertEqIO (fromLkName (lk.appendAfter suf.toUTF8.toList)) (n.appendAfter suf)
        s!"appendAfter ({n}, {suf})"
    for idx in indices do
      let idxBytes : List UInt8 := (95 : UInt8) :: lkNatDecBytes idx
      assertEqIO (fromLkName (lk.appendAfter idxBytes)) (n.appendIndexAfter idx)
        s!"appendIndexAfter ({n}, {idx})"
  -- 2.2 Full pairwise `append` & `appendCore` oracle (all pairs not both hygienic)
  for a in hygCorpus do
    for b in hygCorpus do
      let la := toLkName a
      let lb := toLkName b
      assertEqIO (fromLkName (la.appendCore lb)) (Lean.Name.appendCore a b)
        s!"appendCore ({a}, {b})"
      if !(a.hasMacroScopes && b.hasMacroScopes) then
        assertEqIO (fromLkName (la.append lb)) (Lean.Name.append a b)
          s!"append ({a}, {b})"
      else
        assertEqIO (la.append lb) .anonymous s!"append both-hyg ({a}, {b})"
  -- 2.3 `replacePrefix` oracle across rich `(n, pfx, newPfx)` matrix
  let replCases : List (Lean.Name × Lean.Name × Lean.Name) :=
    [ (.anonymous, .anonymous, `NewRoot)
    , (.anonymous, `Foo, `Bar)
    , (`Foo.bar.baz, `Foo, `Qux)
    , (`Foo.bar.baz, `Foo.bar, .anonymous)
    , (`Foo.bar.baz, `Foo.bar.baz, `Exact)
    , (`Foo.bar.baz, .anonymous, `Pre)
    , (`Foo.bar.baz, `Other, `Qux)
    , (.num (.str `J "mk") 2, `J, .str (.str .anonymous "_nested") "J_1")
    , (mkDeepHygName, `Rec, `RecNew)
    , (mkDeepHygName, `NotAPrefix, `X) ]
  for (n, pfx, newPfx) in replCases do
    assertEqIO (fromLkName ((toLkName n).replacePrefix (toLkName pfx) (toLkName newPfx)))
      (n.replacePrefix pfx newPfx) s!"replacePrefix ({n}, {pfx}, {newPfx})"

/-! ## 3. Live-Oracle Binary Stream Serializer & C0 Runtime Differential Harness -/

private def pushU64LE (v : UInt64) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8
  , ((v >>> 8) &&& 0xFF).toUInt8
  , ((v >>> 16) &&& 0xFF).toUInt8
  , ((v >>> 24) &&& 0xFF).toUInt8
  , ((v >>> 32) &&& 0xFF).toUInt8
  , ((v >>> 40) &&& 0xFF).toUInt8
  , ((v >>> 48) &&& 0xFF).toUInt8
  , ((v >>> 56) &&& 0xFF).toUInt8 ]

private def encStrBytes (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList
  [bs.length.toUInt8, s.length.toUInt8] ++ bs

private def encNameComps : Lean.Name → List UInt8
  | .anonymous => []
  | .str p s => encNameComps p ++ (1 : UInt8) :: encStrBytes s
  | .num p k => encNameComps p ++ (2 : UInt8) :: pushU64LE k.toUInt64

private def encName (n : Lean.Name) : List UInt8 :=
  encNameComps n ++ [0]

/-- Build the live Lean `4.38.0` differential test stream consumed directly by C0. -/
private def buildDiffStream : List UInt8 := Id.run do
  let mut out : List UInt8 := []
  -- Ops 1 & 2: `hasMacroScopes` & `eraseMacroScopes` on every corpus name
  for n in hygCorpus do
    out := out ++ [1] ++ encName n ++ [if n.hasMacroScopes then 1 else 0]
    out := out ++ [2] ++ encName n ++ encName n.eraseMacroScopes
  -- Ops 5 & 6: `appendAfter` & `appendIndexAfter` on every corpus name
  let sufSubset := ["", "_ih", "αβ"]
  let idxSubset := [0, 1, 42, 99999]
  for n in hygCorpus do
    for suf in sufSubset do
      out := out ++ [5] ++ encName n ++ encStrBytes suf ++ encName (n.appendAfter suf)
    for idx in idxSubset do
      out := out ++ [6] ++ encName n ++ pushU64LE idx.toUInt64 ++ encName (n.appendIndexAfter idx)
  -- Ops 3 & 4: `appendCore` & `append` on representative pairs (all 4 hyg combinations!)
  let pairA : List Lean.Name :=
    [ .anonymous, `u, `Foo.bar, .num `Foo 3
    , Lean.addMacroScope `Main `u 1
    , Lean.addMacroScope `ModB (Lean.addMacroScope `ModA `foo.bar 2) 4
    , Lean.addMacroScope `Main .anonymous 5
    , Lean.addMacroScope `ModNew (.str (Lean.addMacroScope `ModOld `x 3) "sub") 8
    , .str (.str (.str `foo "_@") "Main") "_hyg"
    , mkDeepHygName ]
  let pairB : List Lean.Name :=
    [ .anonymous, `sub, `A.B, .num .anonymous 7
    , Lean.addMacroScope `Main `v 9
    , Lean.addMacroScope `ModC (Lean.addMacroScope `ModB `y 3) 6
    , .str (.str (.str `bar "_@") "Mod") "_hyg" ]
  for a in pairA do
    for b in pairB do
      out := out ++ [3] ++ encName a ++ encName b ++ encName (Lean.Name.appendCore a b)
      let expApp := if a.hasMacroScopes && b.hasMacroScopes then .anonymous
        else Lean.Name.append a b
      out := out ++ [4] ++ encName a ++ encName b ++ encName expApp
  -- Malformed `_hyg` without `_@` (both `append` & `appendAfter` match upstream default view!)
  let nNoAt : Lean.Name := .num (.str `foo "_hyg") 1
  out := out ++ [1] ++ encName nNoAt ++ [1]
  out := out ++ [2] ++ encName nNoAt ++ encName .anonymous
  out := out ++ [4] ++ encName nNoAt ++ encName `bar ++ encName `bar
  out := out ++ [4] ++ encName `bar ++ encName nNoAt ++ encName `bar
  out := out ++ [5] ++ encName nNoAt ++ encStrBytes "_ih" ++ encName `_ih
  -- Op 7: `replacePrefix` across exact match, anon prefix, anon newPrefix, non-prefix, deep
  let replCases : List (Lean.Name × Lean.Name × Lean.Name) :=
    [ (.anonymous, .anonymous, `NewRoot)
    , (.anonymous, `Foo, `Bar)
    , (`Foo.bar.baz, `Foo, `Qux)
    , (`Foo.bar.baz, `Foo.bar, .anonymous)
    , (`Foo.bar.baz, `Foo.bar.baz, `Exact)
    , (`Foo.bar.baz, .anonymous, `Pre)
    , (`Foo.bar.baz, `Other, `Qux)
    , (.num (.str `J "mk") 2, `J, .str (.str .anonymous "_nested") "J_1")
    , (mkDeepHygName, `Rec, `RecNew)
    , (mkDeepHygName, `NotAPrefix, `X) ]
  for (n, pfx, newPfx) in replCases do
    out := out ++ [7] ++ encName n ++ encName pfx ++ encName newPfx ++
      encName (n.replacePrefix pfx newPfx)
  out ++ [0]

c0_decl! (wf := true) lk2bNameHygDrv "
#include \"c0_growable_alloc.h\"
#include \"c0_std_bignum.h\"
#include \"lk_lean_obj.h\"
#include \"lk_name.h\"

extern void lk_rt_init(LkRuntime *rt);
extern u64 lk_rt_add_region(LkRuntime *rt, u64 base, u64 len);
extern void lk_rt_destroy(LkRuntime *rt);
extern u64 lk_box(u64 n);
extern u32 lk_dec(LkRuntime *rt, u64 o);
extern u64 lk_alloc_string(LkRuntime *rt, u64 sz, u64 cap, u64 utf8_len);
extern u64 lk_name_anon(void);
extern u64 lk_name_hash(u64 n);
extern u64 lk_name_mk_str(LkRuntime *rt, u64 pre, u64 s);
extern u64 lk_name_mk_num(LkRuntime *rt, u64 pre, u64 num);
extern u32 lk_name_eq(BiPool *pool, u64 a, u64 b);
extern u32 lk_name_has_macro_scopes(u64 n);
extern u64 lk_name_erase_macro_scopes(u64 n);
extern u64 lk_name_append_core(LkRuntime *rt, u64 a, u64 b);
extern u64 lk_name_append(LkRuntime *rt, u64 a, u64 b);
extern u64 lk_name_append_after(LkRuntime *rt, u64 n, u64 suf);
extern u64 lk_name_append_index_after(LkRuntime *rt, u64 n, u64 idx);
extern u64 lk_name_replace_prefix(LkRuntime *rt, BiPool *pool, u64 n, u64 pfx, u64 new_pfx);

u64 drv_read_u64(u8 *buf, u64 *pos_p) {
  u64 p = *pos_p;
  u64 v = ((u64)buf[p]) |
          (((u64)buf[p + 1ULL]) << 8ULL) |
          (((u64)buf[p + 2ULL]) << 16ULL) |
          (((u64)buf[p + 3ULL]) << 24ULL) |
          (((u64)buf[p + 4ULL]) << 32ULL) |
          (((u64)buf[p + 5ULL]) << 40ULL) |
          (((u64)buf[p + 6ULL]) << 48ULL) |
          (((u64)buf[p + 7ULL]) << 56ULL);
  *pos_p = p + 8ULL;
  return v;
}

u64 drv_decode_str(LkRuntime *rt, u8 *buf, u64 *pos_p) {
  u64 p = *pos_p;
  u64 blen = (u64)buf[p];
  u64 ulen = (u64)buf[p + 1ULL];
  p = p + 2ULL;
  u64 s = lk_alloc_string(rt, blen + 1ULL, blen + 1ULL, ulen);
  if (s == 0ULL) {
    return 0ULL;
  }
  u8 *dst = (u8 *)(s + 32ULL);
  u64 i = 0ULL;
  while (i < blen) {
    dst[i] = buf[p + i];
    i = i + 1ULL;
  }
  *pos_p = p + blen;
  return s;
}

u64 drv_decode_name(LkRuntime *rt, u8 *buf, u64 *pos_p) {
  u64 acc = lk_name_anon();
  while (1) {
    u64 p = *pos_p;
    u32 tag = (u32)buf[p];
    *pos_p = p + 1ULL;
    if (tag == 0u) {
      return acc;
    }
    if (tag == 1u) {
      u64 s = drv_decode_str(rt, buf, pos_p);
      if (s == 0ULL) {
        (void)lk_dec(rt, acc);
        return 0ULL;
      }
      u64 nxt = lk_name_mk_str(rt, acc, s);
      if (nxt == 0ULL) {
        return 0ULL;
      }
      acc = nxt;
    } else {
      u64 v = drv_read_u64(buf, pos_p);
      u64 nxt = lk_name_mk_num(rt, acc, lk_box(v));
      if (nxt == 0ULL) {
        return 0ULL;
      }
      acc = nxt;
    }
  }
  return acc;
}

/* Execute live Lean 4.38.0 differential stream at `stream_ptr`, returning `0` on full pass or
   `op_idx * 100 + err_code` on first mismatch / leak. */
u64 lk2b_name_hyg_diff_run(u64 arena, u64 arena_len, u64 stream_ptr) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
    return 1ULL;
  }
  u8 *buf = (u8 *)stream_ptr;
  u64 *pos_p = (u64 *)(arena + 1664ULL);
  *pos_p = 0ULL;
  u64 step = 1ULL;
  while (1) {
    u64 p = *pos_p;
    u32 op = (u32)buf[p];
    *pos_p = p + 1ULL;
    if (op == 0u) {
      break;
    }
    if (op == 1u) {
      u64 a = drv_decode_name(rt, buf, pos_p);
      u64 ep = *pos_p;
      u32 exp = (u32)buf[ep];
      *pos_p = ep + 1ULL;
      if (a == 0ULL) { return step * 100ULL + 10ULL; }
      u32 got = lk_name_has_macro_scopes(a);
      (void)lk_dec(rt, a);
      if (got != exp) { return step * 100ULL + 11ULL; }
    } else if (op == 2u) {
      u64 a = drv_decode_name(rt, buf, pos_p);
      u64 exp = drv_decode_name(rt, buf, pos_p);
      if (a == 0ULL || exp == 0ULL) { return step * 100ULL + 20ULL; }
      u64 got = lk_name_erase_macro_scopes(a);
      u32 ok = (lk_name_eq(pool, got, exp) == 1u &&
                lk_name_hash(got) == lk_name_hash(exp)) ? 1u : 0u;
      (void)lk_dec(rt, a);
      (void)lk_dec(rt, exp);
      if (ok == 0u) { return step * 100ULL + 21ULL; }
    } else if (op == 3u || op == 4u) {
      u64 a = drv_decode_name(rt, buf, pos_p);
      u64 b = drv_decode_name(rt, buf, pos_p);
      u64 exp = drv_decode_name(rt, buf, pos_p);
      if (a == 0ULL || b == 0ULL || exp == 0ULL) { return step * 100ULL + 30ULL; }
      u64 got = (op == 3u) ? lk_name_append_core(rt, a, b) : lk_name_append(rt, a, b);
      if (got == 0ULL) { return step * 100ULL + 31ULL; }
      u32 ok = (lk_name_eq(pool, got, exp) == 1u &&
                lk_name_hash(got) == lk_name_hash(exp)) ? 1u : 0u;
      (void)lk_dec(rt, got);
      (void)lk_dec(rt, a);
      (void)lk_dec(rt, b);
      (void)lk_dec(rt, exp);
      if (ok == 0u) { return step * 100ULL + 32ULL; }
    } else if (op == 5u) {
      u64 a = drv_decode_name(rt, buf, pos_p);
      u64 suf = drv_decode_str(rt, buf, pos_p);
      u64 exp = drv_decode_name(rt, buf, pos_p);
      if (a == 0ULL || suf == 0ULL || exp == 0ULL) { return step * 100ULL + 50ULL; }
      u64 got = lk_name_append_after(rt, a, suf);
      if (got == 0ULL) { return step * 100ULL + 51ULL; }
      u32 ok = (lk_name_eq(pool, got, exp) == 1u &&
                lk_name_hash(got) == lk_name_hash(exp)) ? 1u : 0u;
      (void)lk_dec(rt, got);
      (void)lk_dec(rt, a);
      (void)lk_dec(rt, suf);
      (void)lk_dec(rt, exp);
      if (ok == 0u) { return step * 100ULL + 52ULL; }
    } else if (op == 6u) {
      u64 a = drv_decode_name(rt, buf, pos_p);
      u64 idx = drv_read_u64(buf, pos_p);
      u64 exp = drv_decode_name(rt, buf, pos_p);
      if (a == 0ULL || exp == 0ULL) { return step * 100ULL + 60ULL; }
      u64 got = lk_name_append_index_after(rt, a, idx);
      if (got == 0ULL) { return step * 100ULL + 61ULL; }
      u32 ok = (lk_name_eq(pool, got, exp) == 1u &&
                lk_name_hash(got) == lk_name_hash(exp)) ? 1u : 0u;
      (void)lk_dec(rt, got);
      (void)lk_dec(rt, a);
      (void)lk_dec(rt, exp);
      if (ok == 0u) { return step * 100ULL + 62ULL; }
    } else if (op == 7u) {
      u64 n = drv_decode_name(rt, buf, pos_p);
      u64 pfx = drv_decode_name(rt, buf, pos_p);
      u64 npfx = drv_decode_name(rt, buf, pos_p);
      u64 exp = drv_decode_name(rt, buf, pos_p);
      if (n == 0ULL || pfx == 0ULL || npfx == 0ULL || exp == 0ULL) {
        return step * 100ULL + 70ULL;
      }
      u64 got = lk_name_replace_prefix(rt, pool, n, pfx, npfx);
      if (got == 0ULL) { return step * 100ULL + 71ULL; }
      u32 ok = (lk_name_eq(pool, got, exp) == 1u &&
                lk_name_hash(got) == lk_name_hash(exp)) ? 1u : 0u;
      (void)lk_dec(rt, got);
      (void)lk_dec(rt, n);
      (void)lk_dec(rt, pfx);
      (void)lk_dec(rt, npfx);
      (void)lk_dec(rt, exp);
      if (ok == 0u) { return step * 100ULL + 72ULL; }
    } else {
      return step * 100ULL + 99ULL;
    }
    if (rt->live_objs != 0ULL) {
      return step * 100ULL + 98ULL;
    }
    step = step + 1ULL;
  }
  lk_rt_destroy(rt);
  return 0ULL;
}

/* OOM zero-leak check: build a hygienic name, exhaust heap with filler, call `append`,
   `append_after`, `append_index_after`, `replace_prefix` under OOM, free filler + inputs,
   and verify `rt->live_objs == 0ULL`! */
u64 lk2b_name_hyg_oom_test(u64 arena, u64 arena_len) {
  LkRuntime *rt = (LkRuntime *)arena;
  BiPool *pool = (BiPool *)0ULL;
  lk_rt_init(rt);
  if (lk_rt_add_region(rt, arena + 2048ULL, arena_len - 2048ULL) == 0ULL) {
    return 1ULL;
  }
  /* Pre-warm `rt->del_stack` (`del_cap = 64`) so OOM rollback `lk_dec` frees every child. */
  u64 sWarm = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  if (sWarm == 0ULL) { return 2ULL; }
  u64 nWarm = lk_name_mk_str(rt, lk_name_anon(), sWarm);
  if (nWarm == 0ULL) { return 2ULL; }
  (void)lk_dec(rt, nWarm);
  u64 sX = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  u64 sAt = lk_alloc_string(rt, 3ULL, 3ULL, 2ULL);
  u64 sM = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  u64 sHyg = lk_alloc_string(rt, 5ULL, 5ULL, 4ULL);
  u64 sIh = lk_alloc_string(rt, 4ULL, 4ULL, 3ULL);
  u64 sP = lk_alloc_string(rt, 2ULL, 2ULL, 1ULL);
  if (sX == 0ULL || sAt == 0ULL || sM == 0ULL || sHyg == 0ULL || sIh == 0ULL || sP == 0ULL) {
    return 2ULL;
  }
  ((u8 *)(sX + 32ULL))[0ULL] = 120u;
  ((u8 *)(sAt + 32ULL))[0ULL] = 95u; ((u8 *)(sAt + 32ULL))[1ULL] = 64u;
  ((u8 *)(sM + 32ULL))[0ULL] = 77u;
  ((u8 *)(sHyg + 32ULL))[0ULL] = 95u; ((u8 *)(sHyg + 32ULL))[1ULL] = 104u;
  ((u8 *)(sHyg + 32ULL))[2ULL] = 121u; ((u8 *)(sHyg + 32ULL))[3ULL] = 103u;
  ((u8 *)(sIh + 32ULL))[0ULL] = 95u; ((u8 *)(sIh + 32ULL))[1ULL] = 105u;
  ((u8 *)(sIh + 32ULL))[2ULL] = 104u;
  ((u8 *)(sP + 32ULL))[0ULL] = 112u;
  u64 nPlain = lk_name_mk_str(rt, lk_name_anon(), sP);
  if (nPlain == 0ULL) { return 3ULL; }
  u64 nX = lk_name_mk_str(rt, lk_name_anon(), sX);
  if (nX == 0ULL) { return 4ULL; }
  u64 nAt = lk_name_mk_str(rt, nX, sAt);
  if (nAt == 0ULL) { return 5ULL; }
  u64 nM = lk_name_mk_str(rt, nAt, sM);
  if (nM == 0ULL) { return 6ULL; }
  u64 nH = lk_name_mk_str(rt, nM, sHyg);
  if (nH == 0ULL) { return 7ULL; }
  u64 nHyg = lk_name_mk_num(rt, nH, lk_box(7ULL));
  if (nHyg == 0ULL) { return 8ULL; }
  /* Exhaust heap with leaf strings stored in scratch slots (0 leaks on cleanup). */
  u64 *fill = (u64 *)(arena + 1664ULL);
  u64 nfill = 0ULL;
  while (nfill < 40ULL) {
    u64 f = lk_alloc_string(rt, 1024ULL, 1024ULL, 1023ULL);
    if (f == 0ULL) { break; }
    fill[nfill] = f;
    nfill = nfill + 1ULL;
  }
  u64 r1 = lk_name_append(rt, nHyg, nHyg);
  if (r1 != lk_name_anon()) { return 9ULL; }
  u64 r1l = lk_name_append(rt, nHyg, nPlain);
  if (r1l != 0ULL) { (void)lk_dec(rt, r1l); }
  u64 r1r = lk_name_append(rt, nPlain, nHyg);
  if (r1r != 0ULL) { (void)lk_dec(rt, r1r); }
  u64 r2 = lk_name_append_after(rt, nHyg, sIh);
  if (r2 != 0ULL) { (void)lk_dec(rt, r2); }
  u64 r3 = lk_name_append_index_after(rt, nHyg, 3ULL);
  if (r3 != 0ULL) { (void)lk_dec(rt, r3); }
  u64 r4 = lk_name_replace_prefix(rt, pool, nHyg, nHyg, lk_name_anon());
  if (r4 != lk_name_anon()) { return 10ULL; }
  u64 r5 = lk_name_replace_prefix(rt, pool, nHyg, nPlain, nPlain);
  if (r5 != 0ULL) { (void)lk_dec(rt, r5); }
  while (nfill > 0ULL) {
    nfill = nfill - 1ULL;
    (void)lk_dec(rt, fill[nfill]);
  }
  (void)lk_dec(rt, sIh);
  (void)lk_dec(rt, nPlain);
  (void)lk_dec(rt, nHyg);
  if (rt->live_objs != 0ULL) { return 11ULL; }
  lk_rt_destroy(rt);
  return 0ULL;
}
"

private def lk2bNameHygMod : LeanQbe.T.Module :=
  { fns := lkNameMod.fns ++ lk2bNameHygDrv_fns
    externs := []
    exits := [] }

#guard lk2bNameHygMod.checkAcyclic == true
#guard lk2bNameHygMod.fns.all Fn.noStackAlloc == true
#guard (PrintC.ppTModule lk2bNameHygMod).isOk
#guard (PrintC.ppTHeader lk2bNameHygMod).isOk

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def initDiffMem (arenaBase : BitVec 64) (arenaLen : Nat)
    (stream : List UInt8) : Mem 64 :=
  (List.replicate arenaLen (0 : UInt8) ++ stream).At arenaBase

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 12000000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleStack m fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

-- 3.1 `FlatInterp` parity (live Lean 4.38.0 stream + OOM leak check)
#eval show IO Unit from do
  let stream := buildDiffStream
  let m0 := initDiffMem 4096#64 262144 stream
  let streamPtr : BitVec 64 := 4096#64 + 262144#64
  let ((rc1, ()), _) ← runFlatOn lk2bNameHygMod "lk2b_name_hyg_diff_run"
    [i64, i64, i64] [i64] (4096#64, 262144#64, streamPtr, ()) m0
  assertEqIO rc1 0#64 "FlatInterp lk2b_name_hyg_diff_run"
  let mOom := zeroMemRegion 4096#64 32768
  let ((rc2, ()), _) ← runFlatOn lk2bNameHygMod "lk2b_name_hyg_oom_test"
    [i64, i64] [i64] (4096#64, 32768#64, ()) mOom
  assertEqIO rc2 0#64 "FlatInterp lk2b_name_hyg_oom_test"

-- 3.2 Unfused & Fused `FastInterp.RB64` parity
private def runNameHygFast (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleOpt lk2bNameHygMod fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp RB64 compile failed (fused={fused})")
  let stream := buildDiffStream
  let m0 := initDiffMem 4096#64 262144 stream
  match FastInterp.AVM.run prog 12000000
      (FastInterp.AVM.init prog "lk2b_name_hyg_diff_run" [4096, 262144, 4096 + 262144] m0) with
  | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) lk2b_name_hyg_diff_run"
  | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) diff: bad arity")
  | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) diff: outOfFuel")
  | .trap => throw (IO.userError s!"FastInterp(fused={fused}) diff: trap")
  let mOom := zeroMemRegion 4096#64 32768
  match FastInterp.AVM.run prog 12000000
      (FastInterp.AVM.init prog "lk2b_name_hyg_oom_test" [4096, 32768] mOom) with
  | .done [r] _ => assertEqIO r 0 s!"FastInterp(fused={fused}) lk2b_name_hyg_oom_test"
  | .done _ _ => throw (IO.userError s!"FastInterp(fused={fused}) oom: bad arity")
  | .outOfFuel => throw (IO.userError s!"FastInterp(fused={fused}) oom: outOfFuel")
  | .trap => throw (IO.userError s!"FastInterp(fused={fused}) oom: trap")

#eval runNameHygFast false
#eval runNameHygFast true

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def mkAsanDriver (stream : List UInt8) : String :=
  let bytesStr := String.intercalate "," (stream.map fun b => toString b.toNat)
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include \"lk2b_name_hyg.h\"\n" ++
  "static uint64_t arena[32768];\n" ++
  "static uint64_t small_arena[4096];\n" ++
  s!"static uint8_t diff_stream[{stream.length}] = \{" ++ bytesStr ++ "};\n" ++
  "int main(void) {\n" ++
  "  uint64_t r = lk2b_name_hyg_diff_run((uint64_t)(uintptr_t)arena, sizeof(arena),\n" ++
  "    (uint64_t)(uintptr_t)diff_stream);\n" ++
  "  if (r != 0ULL) { fprintf(stderr, \"FAIL diff %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1; }\n" ++
  "  r = lk2b_name_hyg_oom_test((uint64_t)(uintptr_t)small_arena, sizeof(small_arena));\n" ++
  "  if (r != 0ULL) { fprintf(stderr, \"FAIL oom %llu\\n\", (unsigned long long)r);\n" ++
  "    return 1; }\n" ++
  "  printf(\"LK2B_NAME_HYG_ASAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule lk2bNameHygMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader lk2bNameHygMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let dir := System.FilePath.mk s!"/tmp/lk2b_name_hyg_asan_{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "lk2b_name_hyg.h") hSrc
    IO.FS.writeFile (dir / "lk2b_name_hyg_mod.c") cSrc
    IO.FS.writeFile (dir / "driver.c") (mkAsanDriver buildDiffStream)
    let cc ← IO.Process.output {
      cmd := "gcc"
      args := #["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
                (dir / "lk2b_name_hyg_mod.c").toString,
                (dir / "driver.c").toString, "-o", (dir / "run_hyg").toString]
    }
    if cc.exitCode != 0 then
      throw (IO.userError s!"gcc ASan compile failed:\n{cc.stderr}")
    let run ← IO.Process.output { cmd := (dir / "run_hyg").toString }
    if run.exitCode != 0 then
      throw (IO.userError s!"ASan run failed:\n{run.stderr}\n{run.stdout}")
    if !run.stdout.trimAscii.toString.endsWith "LK2B_NAME_HYG_ASAN_OK" then
      throw (IO.userError s!"unexpected ASan output: {run.stdout}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 4. `<= std3` Axiom Hygiene Audit Gate -/

#assert_std3 lkNameMod_checkAcyclic
#assert_std3 lkName_fns_wf
#assert_std3 lkName_modifyBase_char
#assert_std3 lkName_append_char
#assert_std3 lkName_eraseMacroScopesAux_char
#assert_std3 lkPersistNameHygOps
#assert_std3 lkCoreFullCertMod_moduleOk
#assert_std3 lk_str_is_hyg_sound
#assert_std3 lk_str_is_macro_at_sound
#assert_std3 lk_name_has_macro_scopes_sound
#assert_std3 lk_name_find_macro_at_sound
#assert_std3 lk_name_erase_macro_scopes_sound
#assert_std3 lk_name_append_core_sound
#assert_std3 lk_name_reattach_macro_scopes_sound
#assert_std3 lk_name_finish_hyg_sound
#assert_std3 lk_name_append_sound
#assert_std3 lk_name_append_after_core_sound
#assert_std3 lk_name_append_after_sound
#assert_std3 lk_name_replace_prefix_sound
#assert_std3 lk_name_append_index_after_sound
#assert_std3 nv_lk_core_full_cert_world

end LeanQbeTest.T.Lk2bNameHygTest
