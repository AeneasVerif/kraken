/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Elab
public meta import LeanQbe.T.Frontend.C0.Elab

/-!
# FastInterp Base-0 C0 Wrapper Elaborators (`FastInterp.KitElab`)

Shared command elaborators for thin 6-argument base-0 FastInterp C0 wrapper modules:
- `fastinterp_c0! <pfx> <src>`: elaborate an arbitrary C0 wrapper snippet with
  `forceExpose := true`.
- `fastinterp_wrap5_fuel_c0! <pfx> <entry> <callee>`: standard 5-argument fuel-reading wrapper
  (`len1 < 16`, 64-byte workspace alignment `w`, `fuel = *(u64 *)p1`, forward to `callee`).
- `fastinterp_wrap6_c0! <pfx> <entry> <callee>`: standard 6-argument two-buffer wrapper
  (`len1 < 16`, 64-byte workspace alignment `w`, forward `(p1+16, len1-16, p2, len2, w, n-(w-po))`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.FastInterp

elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

elab "fastinterp_wrap5_fuel_c0! " pfx:ident entry:ident callee:ident : command => do
  let e := entry.getId.toString
  let c := callee.getId.toString
  let src :=
    s!"extern u64 {c}(u64 a0, u64 a1, u64 work_ptr, u64 work_cap, u64 fuel);\n\n" ++
    s!"u64 {e}(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) \{\n" ++
    "  if (len1 < 16ULL) { return 0ULL; }\n" ++
    "  u64 w = (po + 63ULL) & (~63ULL);\n" ++
    "  if (w - po > n) { return 0ULL; }\n" ++
    "  u64 fuel = *(u64 *)p1;\n" ++
    s!"  return {c}(p1 + 16ULL, len1 - 16ULL, w, n - (w - po), fuel);\n" ++
    "}\n"
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src
    (forceExpose := true) (emitModule := false)

elab "fastinterp_wrap6_c0! " pfx:ident entry:ident callee:ident : command => do
  let e := entry.getId.toString
  let c := callee.getId.toString
  let src :=
    s!"extern u64 {c}(u64 a0, u64 a1, u64 a2, u64 a3, u64 work_ptr, u64 work_cap);\n\n" ++
    s!"u64 {e}(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) \{\n" ++
    "  if (len1 < 16ULL) { return 0ULL; }\n" ++
    "  u64 w = (po + 63ULL) & (~63ULL);\n" ++
    "  if (w - po > n) { return 0ULL; }\n" ++
    s!"  return {c}(p1 + 16ULL, len1 - 16ULL, p2, len2, w, n - (w - po));\n" ++
    "}\n"
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src
    (forceExpose := true) (emitModule := false)

end LeanQbe.T.Examples.FastInterp
