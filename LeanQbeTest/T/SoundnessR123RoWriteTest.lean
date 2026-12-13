/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.IL
import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.ToFlat
meta import Lean
meta import LeanQbe.T.IL
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Module
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.ToFlat
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Audit R123 `RoWritePass` Soundness Regression Suite

Arch-isolated leaf test (`0` X64/Arm64 imports, `rdeps == 0`) covering:
1. `P0-1`: `roArgMayCarryRo` inspecting `retFieldParamFields` (`use_box(make_box(q), &out)` and
   `make_box2(&loc)` / `.ternary` / `.field` variants).
2. `P0-2`: fail-closed `roMaxDerefDepth = 4` handling on `****p5 = src`, `helper_p4(*p5, src)`,
   `*out = ****p5`, and `*(****p5) = 99u`.
3. `P1-1`: multi-wave `roParamReached` convergence beyond `2 * allFns.length + 4` rounds.
4. `P2-1` + positive `FlatInterpRo`: repeated nested field names (`o.f.f` vs `o.f.w`), writable
   sibling fields alongside `use_box(make_box(q), &out)`, non-ro `****p5 = &loc`, and linked-list
   `n = n->next` loops.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR123RoWriteTest

open LeanQbe.T
open LeanQbe.T.Frontend.C0

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArm "SoundnessR123RoWriteTest"
  checkEnvNoX64 "SoundnessR123RoWriteTest"

private def c0LowerRejects (src : String) : Bool :=
  match parseC0 src {} with
  | .error _ => false
  | .ok tu =>
    match lowerTranslationUnit tu (rodataTables := true) with
    | .error _ => true
    | .ok _ => false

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

private def r123NegCases : List (String × Bool) := [
  ("R123 P0-1 use_box(make_box(q), out) direct call arg", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint64_t tag; uint32_t * p; };
    static struct Box make_box(uint32_t * q) {
      struct Box b = { 0 };
      b.p = q;
      return b;
    }
    static void use_box(struct Box b, uint32_t ** out) {
      *out = b.p;
    }
    static void forward(uint32_t * q, uint32_t ** out) {
      use_box(make_box(q), out);
    }
    uint32_t bad(void) {
      uint32_t * p = 0;
      forward((uint32_t *)kArr, &p);
      *p = 99u;
      return kArr[0];
    }"),
  ("R123 P0-1 use_box2(make_box2(&loc), out) addrOf local arg", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box2 { uint64_t tag; uint32_t ** pp; };
    static struct Box2 make_box2(uint32_t ** pp) {
      struct Box2 b = { 0 };
      b.pp = pp;
      return b;
    }
    static void use_box2(struct Box2 b, uint32_t ** out) {
      *out = *(b.pp);
    }
    static void forward2(uint32_t * q, uint32_t ** out) {
      uint32_t * loc = q;
      use_box2(make_box2(&loc), out);
    }
    uint32_t bad(void) {
      uint32_t * p = 0;
      forward2((uint32_t *)kArr, &p);
      *p = 99u;
      return kArr[0];
    }"),
  ("R123 P0-1 ternary & field projection wrapping make_box(q)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint64_t tag; uint32_t * p; };
    struct Outer { struct Box inner; };
    static struct Outer make_outer(uint32_t * q) {
      struct Outer o = { 0 };
      o.inner.p = q;
      return o;
    }
    static void use_box(struct Box b, uint32_t ** out) {
      *out = b.p;
    }
    static void forward3(uint32_t * q, uint32_t ** out, uint32_t flag) {
      struct Box z = { 0 };
      use_box(flag ? make_outer(q).inner : z, out);
    }
    uint32_t bad(void) {
      uint32_t * p = 0;
      forward3((uint32_t *)kArr, &p, 1u);
      *p = 99u;
      return kArr[0];
    }"),
  ("R123 P0-2 5-level ****p5 = src fail-closed", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void store_p5(uint32_t ***** p5, uint32_t * src) {
      ****p5 = src;
    }
    uint32_t bad(void) {
      uint32_t * p1 = 0;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      uint32_t **** p4 = &p3;
      store_p5(&p4, (uint32_t *)kArr);
      *p1 = 99u;
      return kArr[0];
    }"),
  ("R123 P0-2 helper_p4(*p5, src) depth-3 helper at depth-4", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void helper_p4(uint32_t **** p4, uint32_t * src) {
      ***p4 = src;
    }
    static void store_p5(uint32_t ***** p5, uint32_t * src) {
      helper_p4(*p5, src);
    }
    uint32_t bad(void) {
      uint32_t * p1 = 0;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      uint32_t **** p4 = &p3;
      store_p5(&p4, (uint32_t *)kArr);
      *p1 = 99u;
      return kArr[0];
    }"),
  ("R123 P0-2 load *out = ****p5 fail-closed", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void load_p5(uint32_t ***** p5, uint32_t ** out) {
      *out = ****p5;
    }
    uint32_t bad(void) {
      uint32_t * p1 = (uint32_t *)kArr;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      uint32_t **** p4 = &p3;
      uint32_t * q = 0;
      load_p5(&p4, &q);
      *q = 99u;
      return kArr[0];
    }"),
  ("R123 P0-2 direct write *(****p5) = 99u fail-closed", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void write_p5(uint32_t ***** p5) {
      *(****p5) = 99u;
    }
    uint32_t bad(void) {
      uint32_t * p1 = (uint32_t *)kArr;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      uint32_t **** p4 = &p3;
      write_p5(&p4);
      return kArr[0];
    }"),
  ("R123 P1-1 multi-wave roParamReached convergence (>10 rounds)", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void f1(uint32_t * a, uint32_t ** o1,
                   uint32_t * b, uint32_t ** o2,
                   uint32_t * c, uint32_t ** o3,
                   uint32_t * d, uint32_t ** o4) {
      *o1 = a; *o2 = b; *o3 = c; *o4 = d;
    }
    static void f2(uint32_t * a, uint32_t ** o1,
                   uint32_t * b, uint32_t ** o2,
                   uint32_t * c, uint32_t ** o3,
                   uint32_t * d, uint32_t ** o4) {
      f1(a, o1, b, o2, c, o3, d, o4);
    }
    static void f3(uint32_t * q, uint32_t ** out) {
      uint32_t * p0 = 0;
      uint32_t * p1 = 0;
      uint32_t * p2 = 0;
      uint32_t * p3 = 0;
      f2(q, &p0, 0, &p1, 0, &p2, 0, &p3);
      f2(0, &p0, p0, &p1, 0, &p2, 0, &p3);
      f2(0, &p0, 0, &p1, p1, &p2, 0, &p3);
      f2(0, &p0, 0, &p1, 0, &p2, p2, &p3);
      *out = p3;
    }
    uint32_t bad(void) {
      uint32_t * r = 0;
      f3((uint32_t *)kArr, &r);
      *r = 99u;
      return kArr[0];
    }")
]

private def r123PosSrc : String := "
  #include <stdint.h>
  static const uint32_t kArr[2] = { 10u, 20u };
  struct Box { uint32_t * w; uint32_t * p; };
  struct Inner { uint32_t * w; uint32_t * f; };
  struct Outer { struct Inner f; };
  struct Node { struct Node * next; uint32_t val; };
  static struct Box make_box(uint32_t * q, uint32_t * wr) {
    struct Box b = { 0 };
    b.w = wr;
    b.p = q;
    return b;
  }
  static void use_box(struct Box b, uint32_t ** out) {
    *out = b.p;
    *(b.w) = 15u;
  }
  static void forward(uint32_t * q, uint32_t * wr, uint32_t ** out) {
    use_box(make_box(q, wr), out);
  }
  static void store_p5_writable(uint32_t ***** p5, uint32_t * src) {
    ****p5 = src;
  }
  static void write_inner_f(struct Outer o) {
    *(o.f.f) = 25u;
  }
  static void bump_list(struct Node * n, uint32_t delta) {
    while (n != 0) {
      n->val = n->val + delta;
      n = n->next;
    }
  }
  uint64_t test_r123_pos(uint64_t x) {
    uint32_t loc1 = 1u;
    uint32_t loc2 = 2u;
    uint32_t loc3 = 3u;
    uint32_t * p = 0;
    forward((uint32_t *)kArr, &loc1, &p);
    uint32_t * wp1 = 0;
    uint32_t ** wp2 = &wp1;
    uint32_t *** wp3 = &wp2;
    uint32_t **** wp4 = &wp3;
    store_p5_writable(&wp4, &loc2);
    *wp1 = 20u;
    struct Outer o = { 0 };
    o.f.w = (uint32_t *)kArr;
    o.f.f = &loc3;
    write_inner_f(o);
    struct Node n2 = { 0 };
    n2.val = (uint32_t)x;
    struct Node n1 = { 0 };
    n1.next = &n2;
    n1.val = 10u;
    bump_list(&n1, 5u);
    return (uint64_t)(*p) + (uint64_t)loc1 + (uint64_t)loc2 +
      (uint64_t)loc3 + (uint64_t)n1.val + (uint64_t)n2.val;
  }"

#eval show IO Unit from do
  for (lbl, ok) in r123NegCases do
    if !ok then
      throw <| IO.userError s!"R123 expected rejection failed: {lbl}"
  match runC0Flat1 r123PosSrc "test_r123_pos" 4#64 with
  | .ok r =>
    -- *p = 10, loc1 = 15, loc2 = 20, loc3 = 25, n1.val = 15, n2.val = 9 => 94
    if r != 94#64 then
      throw <| IO.userError s!"R123 positive mismatch: got {r}, expected 94"
  | .error e =>
    throw <| IO.userError s!"R123 positive failed: {e}"

end

end LeanQbeTest.T.SoundnessR123RoWriteTest
