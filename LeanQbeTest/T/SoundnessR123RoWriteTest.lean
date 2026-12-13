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

private def c0LowerRejectsWith (src needle : String) : Bool :=
  match parseC0 src {} with
  | .error _ => false
  | .ok tu =>
    match lowerTranslationUnit tu (rodataTables := true) with
    | .error msg => needle.isEmpty || (msg.splitOn needle).length > 1
    | .ok _ => false

private def c0LowerRejects (src : String) : Bool :=
  c0LowerRejectsWith src ""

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
    }"),
  ("R124 P0-1 18-step reverse chain inside for loop", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(void) {
      uint32_t * p01 = 0; uint32_t * p02 = 0; uint32_t * p03 = 0;
      uint32_t * p04 = 0; uint32_t * p05 = 0; uint32_t * p06 = 0;
      uint32_t * p07 = 0; uint32_t * p08 = 0; uint32_t * p09 = 0;
      uint32_t * p10 = 0; uint32_t * p11 = 0; uint32_t * p12 = 0;
      uint32_t * p13 = 0; uint32_t * p14 = 0; uint32_t * p15 = 0;
      uint32_t * p16 = 0; uint32_t * p17 = 0; uint32_t * p18 = 0;
      for (uint32_t i = 0u; i < 20u; i = i + 1u) {
        if (p18 != 0) { *p18 = 99u; }
        p18 = p17; p17 = p16; p16 = p15; p15 = p14; p14 = p13; p13 = p12;
        p12 = p11; p11 = p10; p10 = p09; p09 = p08; p08 = p07; p07 = p06;
        p06 = p05; p05 = p04; p04 = p03; p03 = p02; p02 = p01;
        p01 = (uint32_t *)kArr;
      }
      return kArr[0];
    }"),
  ("R124 P0-1 18-step reverse chain inside while loop", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(void) {
      uint32_t * p01 = 0; uint32_t * p02 = 0; uint32_t * p03 = 0;
      uint32_t * p04 = 0; uint32_t * p05 = 0; uint32_t * p06 = 0;
      uint32_t * p07 = 0; uint32_t * p08 = 0; uint32_t * p09 = 0;
      uint32_t * p10 = 0; uint32_t * p11 = 0; uint32_t * p12 = 0;
      uint32_t * p13 = 0; uint32_t * p14 = 0; uint32_t * p15 = 0;
      uint32_t * p16 = 0; uint32_t * p17 = 0; uint32_t * p18 = 0;
      uint32_t i = 0u;
      while (i < 20u) {
        if (p18 != 0) { *p18 = 99u; }
        p18 = p17; p17 = p16; p16 = p15; p15 = p14; p14 = p13; p13 = p12;
        p12 = p11; p11 = p10; p10 = p09; p09 = p08; p08 = p07; p07 = p06;
        p06 = p05; p05 = p04; p04 = p03; p03 = p02; p02 = p01;
        p01 = (uint32_t *)kArr;
        i = i + 1u;
      }
      return kArr[0];
    }"),
  ("R124 P2-1 5-level nested by-value struct arg", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct L5 { uint32_t * p; };
    struct L4 { struct L5 d; };
    struct L3 { struct L4 c; };
    struct L2 { struct L3 b; };
    struct L1 { struct L2 a; };
    static void write_deep(struct L1 s) {
      *(s.a.b.c.d.p) = 99u;
    }
    uint32_t bad(void) {
      struct L1 s = { 0 };
      s.a.b.c.d.p = (uint32_t *)kArr;
      write_deep(s);
      return kArr[0];
    }" "to mutating call 'write_deep'"),
  ("R125 P0 set_deep(&s, kArr) + write_sub(s.a.b) loop prefix bypass", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct L5 { uint64_t tag; uint32_t * p; };
    struct L4 { struct L5 d; };
    struct L3 { struct L4 c; };
    struct L2 { struct L3 b; };
    struct L1 { struct L2 a; };
    static void set_deep(struct L1 * out, uint32_t * q) {
      out->a.b.c.d.p = q;
    }
    static void write_sub(struct L3 x) {
      if (x.c.d.p != 0) {
        *(x.c.d.p) = 99u;
      }
    }
    uint32_t bad(void) {
      struct L1 s = { 0 };
      for (uint32_t i = 0u; i < 2u; i = i + 1u) {
        write_sub(s.a.b);
        set_deep(&s, (uint32_t *)kArr);
      }
      return kArr[0];
    }" "to mutating call 'write_sub'"),
  ("R125 P0 make_L1(kArr) + write_sub(s.a.b) prefix bypass", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct L5 { uint64_t tag; uint32_t * p; };
    struct L4 { struct L5 d; };
    struct L3 { struct L4 c; };
    struct L2 { struct L3 b; };
    struct L1 { struct L2 a; };
    static struct L1 make_L1(uint32_t * q) {
      struct L1 s = { 0 };
      s.a.b.c.d.p = q;
      return s;
    }
    static void write_sub(struct L3 x) {
      if (x.c.d.p != 0) {
        *(x.c.d.p) = 99u;
      }
    }
    uint32_t bad(void) {
      struct L1 s = make_L1((uint32_t *)kArr);
      for (uint32_t i = 0u; i < 2u; i = i + 1u) {
        write_sub(s.a.b);
      }
      return kArr[0];
    }" "to mutating call 'write_sub'"),
  ("R125 P0 set_deep(&s, kArr) + **(&s.a.b.c.d.p) prefix bypass", c0LowerRejects "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct L5 { uint64_t tag; uint32_t * p; };
    struct L4 { struct L5 d; };
    struct L3 { struct L4 c; };
    struct L2 { struct L3 b; };
    struct L1 { struct L2 a; };
    static void set_deep(struct L1 * out, uint32_t * q) {
      out->a.b.c.d.p = q;
    }
    uint32_t bad(void) {
      struct L1 s = { 0 };
      set_deep(&s, (uint32_t *)kArr);
      uint32_t ** pp = &(s.a.b.c.d.p);
      **pp = 99u;
      return kArr[0];
    }"),
  ("R126 P0-1 write_sub(make_L1(q)) capped prefix strip bypass", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct L7 { uint32_t * p; };
    struct L6 { struct L7 d; };
    struct L5 { uint64_t pad; struct L6 c; };
    struct L2 { struct L5 b; };
    struct L1 { struct L2 a; };
    static struct L1 make_L1(struct L5 q) {
      struct L1 s = { 0 };
      s.a.b = q;
      return s;
    }
    static void write_sub(struct L1 x) {
      if (x.a.b.c.d.p != 0) {
        *(x.a.b.c.d.p) = 99u;
      }
    }
    uint32_t bad(void) {
      struct L5 q = { 0 };
      for (uint32_t i = 0u; i < 2u; i = i + 1u) {
        write_sub(make_L1(q));
        q.c.d.p = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "to mutating call 'write_sub'"),
  ("R126 P0-2 wrapper(q) -> write_a_p(make_outer(q)) mutFields", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; uint32_t * w; };
    struct Outer { struct Box a; };
    static struct Outer make_outer(uint32_t * q) {
      struct Outer o = { 0 };
      o.a.p = q;
      return o;
    }
    static void write_a_p(struct Outer x) {
      *(x.a.p) = 99u;
    }
    static void wrapper(uint32_t * q) {
      write_a_p(make_outer(q));
    }
    uint32_t bad(void) {
      wrapper((uint32_t *)kArr);
      return kArr[0];
    }" "to mutating call 'wrapper'"),
  ("R126 P0-2 derefMutFields via make_box2(pp)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box2 { uint32_t ** pp; };
    static struct Box2 make_box2(uint32_t ** pp) {
      struct Box2 b = { 0 };
      b.pp = pp;
      return b;
    }
    static void write_deref(struct Box2 b) {
      **(b.pp) = 99u;
    }
    static void wrapper2(uint32_t ** pp) {
      write_deref(make_box2(pp));
    }
    uint32_t bad(void) {
      uint32_t * ro = (uint32_t *)kArr;
      wrapper2(&ro);
      return kArr[0];
    }" "to mutating call 'wrapper2'"),
  ("R126 P2-1 direct const struct field write", c0LowerRejectsWith "
    #include <stdint.h>
    struct Pair { uint32_t x; uint32_t y; };
    static const struct Pair kStruct = { 1u, 2u };
    uint32_t bad(void) {
      kStruct.x = 99u;
      return kStruct.x;
    }" "cannot write to read-only constant .rodata object 'kStruct.x'"),
  ("R126 P2-2 >=4-deref param inside make_box(****p5) return", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; };
    static struct Box make_box(uint32_t * p) {
      struct Box b = { 0 };
      b.p = p;
      return b;
    }
    static struct Box wrap_ret(uint32_t ***** p5) {
      return make_box(****p5);
    }
    uint32_t bad(void) {
      uint32_t * p1 = (uint32_t *)kArr;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      uint32_t **** p4 = &p3;
      struct Box b = wrap_ret(&p4);
      *(b.p) = 99u;
      return kArr[0];
    }" "levels of indirection")
]

private def r127NegCases : List (String × Bool) := [
  ("R127 P0-A capped prefix strip loop", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct L5 { uint32_t * p; };
    struct L4 { struct L5 b; };
    struct L3 { struct L4 a; };
    struct L2 { struct L3 y; };
    struct L1 { struct L2 x; };
    static struct L3 make_inner(uint32_t * q) {
      struct L3 s = { 0 };
      s.a.b.p = q;
      return s;
    }
    static struct L1 make_outer(struct L3 z) {
      struct L1 o = { 0 };
      o.x.y = z;
      return o;
    }
    static void write_deep(struct L1 w) {
      if (w.x.y.a.b.p != 0) *(w.x.y.a.b.p) = 99u;
    }
    uint32_t bad(void) {
      uint32_t * q = 0;
      for (uint32_t i = 0u; i < 2u; i = i + 1u) {
        write_deep(make_outer(make_inner(q)));
        q = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "to mutating call 'write_deep'"),
  ("R127 P0-A capped prefix strip wrapper", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct L5 { uint32_t * p; };
    struct L4 { struct L5 b; };
    struct L3 { struct L4 a; };
    struct L2 { struct L3 y; };
    struct L1 { struct L2 x; };
    static struct L3 make_inner(uint32_t * q) {
      struct L3 s = { 0 };
      s.a.b.p = q;
      return s;
    }
    static struct L1 make_outer(struct L3 z) {
      struct L1 o = { 0 };
      o.x.y = z;
      return o;
    }
    static void write_deep(struct L1 w) {
      if (w.x.y.a.b.p != 0) *(w.x.y.a.b.p) = 99u;
    }
    static void wrapper(uint32_t * q) {
      write_deep(make_outer(make_inner(q)));
    }
    uint32_t bad(void) {
      wrapper((uint32_t *)kArr);
      return kArr[0];
    }" "to mutating call 'wrapper'"),
  ("R127 P0-B wrapper write_p(*pp)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void write_p(uint32_t * p) { *p = 99u; }
    static void wrapper(uint32_t ** pp) { write_p(*pp); }
    uint32_t bad(void) {
      uint32_t * ro = (uint32_t *)kArr;
      wrapper(&ro);
      return kArr[0];
    }" "to mutating call 'wrapper'"),
  ("R127 P0-B wrapper q = *pp; write_p(q)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void write_p(uint32_t * p) { *p = 99u; }
    static void wrapper(uint32_t ** pp) {
      uint32_t * q = *pp;
      write_p(q);
    }
    uint32_t bad(void) {
      uint32_t * ro = (uint32_t *)kArr;
      wrapper(&ro);
      return kArr[0];
    }" "to mutating call 'wrapper'"),
  ("R127 P0-B wrapper b.p = *pp; write_box(b)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; };
    static void write_box(struct Box b) { *(b.p) = 99u; }
    static void wrapper(uint32_t ** pp) {
      struct Box b = { 0 };
      b.p = *pp;
      write_box(b);
    }
    uint32_t bad(void) {
      uint32_t * ro = (uint32_t *)kArr;
      wrapper(&ro);
      return kArr[0];
    }" "to mutating call 'wrapper'"),
  ("R127 P0-C depth-3 write ***ppp = 99u", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static void write_p3(uint32_t *** ppp) { ***ppp = 99u; }
    uint32_t bad(void) {
      uint32_t * p1 = (uint32_t *)kArr;
      uint32_t ** p2 = &p1;
      write_p3(&p2);
      return kArr[0];
    }" "to mutating call 'write_p3'"),
  ("R127 P0-C depth-3 field write *((*pp)->p) = 99u", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * w; uint32_t * p; };
    static void write_box_p2(struct Box ** pp) { *((*pp)->p) = 99u; }
    uint32_t bad(void) {
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      struct Box * pb = &b;
      write_box_p2(&pb);
      return kArr[0];
    }" "to mutating call 'write_box_p2'"),
  ("R127 P0-D local struct return b = make_box(****p5)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; };
    static struct Box make_box(uint32_t * p) {
      struct Box b = { 0 };
      b.p = p;
      return b;
    }
    static struct Box wrap_ret(uint32_t ***** p5) {
      struct Box b = make_box(****p5);
      return b;
    }
    uint32_t bad(void) {
      uint32_t * p1 = (uint32_t *)kArr;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      uint32_t **** p4 = &p3;
      struct Box b = wrap_ret(&p4);
      *(b.p) = 99u;
      return kArr[0];
    }" "levels of indirection"),
  ("R127 P0-D local struct field b.p = ****p5 write_box(b)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; };
    static void write_box(struct Box b) { *(b.p) = 99u; }
    static void wrap_call(uint32_t ***** p5) {
      struct Box b = { 0 };
      b.p = ****p5;
      write_box(b);
    }
    uint32_t bad(void) {
      uint32_t * p1 = (uint32_t *)kArr;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      uint32_t **** p4 = &p3;
      wrap_call(&p4);
      return kArr[0];
    }" "read-only pointer to mutating call 'write_box'"),
  ("R127 P2 roArgMayCarryRo .arrow (.unary .deref / .index)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box4 { uint32_t **** p4; };
    struct Wrap { struct Box4 ** pp; };
    static struct Wrap make_w(struct Box4 ** pp) {
      struct Wrap w = { 0 };
      w.pp = pp;
      return w;
    }
    static void deep_w(uint32_t **** p4) { ****p4 = 99u; }
    uint32_t bad(void) {
      uint32_t * p1 = (uint32_t *)kArr;
      uint32_t ** p2 = &p1;
      uint32_t *** p3 = &p2;
      struct Box4 b = { 0 };
      b.p4 = &p3;
      struct Box4 * pb = &b;
      deep_w((*(make_w(&pb).pp))->p4);
      return kArr[0];
    }" "read-only")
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

private def r125PosSiblingSrc : String := "
  #include <stdint.h>
  static const uint32_t kArr[2] = { 10u, 20u };
  struct L5 { uint32_t * p; };
  struct L4 { struct L5 d; uint32_t * w; };
  struct L3 { struct L4 c; };
  struct L2 { struct L3 b; };
  struct L1 { struct L2 a; };
  static void set_deep(struct L1 * out, uint32_t * q) {
    out->a.b.c.d.p = q;
  }
  static void write_sibling(struct L3 x) {
    if (x.c.w != 0) {
      *(x.c.w) = 42u;
    }
  }
  uint64_t test_r125_pos_sibling(uint64_t x) {
    uint32_t loc = (uint32_t)x;
    struct L1 s = { 0 };
    s.a.b.c.w = &loc;
    set_deep(&s, (uint32_t *)kArr);
    write_sibling(s.a.b);
    return (uint64_t)(*(s.a.b.c.d.p)) + (uint64_t)loc;
  }"

private def r127PosSiblingSrc : String := "
  #include <stdint.h>
  static const uint32_t kArr[2] = { 10u, 20u };
  struct Box { uint32_t * w; uint32_t * p; };
  static void write_p3(uint32_t *** ppp) { ***ppp = 11u; }
  static void write_box_p2(struct Box ** pp) { *((*pp)->p) = 22u; }
  static void write_box_p(struct Box b) { *(b.p) = 33u; }
  static void wrap_ovf_sibling(uint32_t ***** p5, uint32_t * wp) {
    struct Box b = { 0 };
    b.w = ****p5;
    b.p = wp;
    write_box_p(b);
  }
  uint64_t test_r127_pos_sibling(uint64_t x) {
    uint32_t loc1 = (uint32_t)x;
    uint32_t * p1 = &loc1;
    uint32_t ** p2 = &p1;
    write_p3(&p2);
    uint32_t loc2 = 0u;
    struct Box b = { 0 };
    b.w = (uint32_t *)kArr;
    b.p = &loc2;
    struct Box * pb = &b;
    write_box_p2(&pb);
    uint32_t loc3 = 0u;
    uint32_t * r1 = (uint32_t *)kArr;
    uint32_t ** r2 = &r1;
    uint32_t *** r3 = &r2;
    uint32_t **** r4 = &r3;
    wrap_ovf_sibling(&r4, &loc3);
    return (uint64_t)loc1 + (uint64_t)loc2 + (uint64_t)loc3;
  }"

private def r128NegCases : List (String × Bool) := [
  ("R128 P0-1 id_box(make_box(x)) inside wrap", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; };
    static struct Box make_box(uint32_t * x) {
      struct Box b = { 0 };
      b.p = x;
      return b;
    }
    static struct Box id_box(struct Box z) { return z; }
    static void wrap(uint32_t * x) {
      struct Box b = id_box(make_box(x));
      *(b.p) = 99u;
    }
    uint32_t bad(void) {
      wrap((uint32_t *)kArr);
      return kArr[0];
    }" "to mutating call 'wrap'"),
  ("R128 P0-1 write_via_pun(make_box(*pp))", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; };
    static struct Box make_box(uint32_t * x) {
      struct Box b = { 0 };
      b.p = x;
      return b;
    }
    static void write_via_pun(struct Box b) {
      uint32_t * q = *(uint32_t **)&b;
      *q = 99u;
    }
    static void wrap(uint32_t ** pp) {
      write_via_pun(make_box(*pp));
    }
    uint32_t bad(void) {
      uint32_t * ro = (uint32_t *)kArr;
      wrap(&ro);
      return kArr[0];
    }" "to mutating call 'wrap'"),
  ("R128 P0-1 write_via_pun(id_box(make_box(kArr)))", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * p; };
    static struct Box make_box(uint32_t * x) {
      struct Box b = { 0 };
      b.p = x;
      return b;
    }
    static struct Box id_box(struct Box z) { return z; }
    static void write_via_pun(struct Box b) {
      uint32_t * q = *(uint32_t **)&b;
      *q = 99u;
    }
    uint32_t bad(void) {
      write_via_pun(id_box(make_box((uint32_t *)kArr)));
      return kArr[0];
    }" "to mutating call 'write_via_pun'"),
  ("R128 P0-2 copy_sub(&out, &o) 16B struct offset-8 subfield", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Sub { uint64_t ok; uint32_t * p; };
    static void copy_sub(struct Sub * dst, struct Sub * src) { *dst = *src; }
    uint32_t bad(void) {
      struct Sub o = { 0 };
      o.p = (uint32_t *)kArr;
      struct Sub out = { 0 };
      copy_sub(&out, &o);
      *(out.p) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R128 P0-2 wrap_copy(&out) 16B struct offset-8 subfield", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Sub { uint64_t ok; uint32_t * p; };
    static void copy_sub(struct Sub * dst, struct Sub * src) { *dst = *src; }
    static void wrap_copy(struct Sub * dst) {
      struct Sub o = { 0 };
      o.p = (uint32_t *)kArr;
      copy_sub(dst, &o);
    }
    uint32_t bad(void) {
      struct Sub out = { 0 };
      wrap_copy(&out);
      *(out.p) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R128 P0-2 derefMutSegs punning 16B struct offset-8", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Sub { uint64_t ok; uint32_t * p; };
    static void write_pun2(struct Sub ** pp) {
      uint32_t * q = *(uint32_t **)((uint64_t)(*pp) + 8ULL);
      *q = 99u;
    }
    uint32_t bad(void) {
      struct Sub s = { 0 };
      s.p = (uint32_t *)kArr;
      struct Sub * ps = &s;
      write_pun2(&ps);
      return kArr[0];
    }" "to mutating call 'write_pun2'"),
  ("R128 P0-3 *((*pp)->arr[0]) = 99u embedded array field", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct S { uint32_t * arr[2]; };
    static void write_arr2(struct S ** pp) { *((*pp)->arr[0]) = 99u; }
    uint32_t bad(void) {
      struct S s = { 0 };
      s.arr[0] = (uint32_t *)kArr;
      struct S * ps = &s;
      write_arr2(&ps);
      return kArr[0];
    }" "to mutating call 'write_arr2'"),
  ("R128 P0-3 *(s.arr[0]) = 99u by-value struct array field", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct S { uint32_t * arr[2]; };
    static void write_arr_val(struct S s) { *(s.arr[0]) = 99u; }
    uint32_t bad(void) {
      struct S s = { 0 };
      s.arr[0] = (uint32_t *)kArr;
      write_arr_val(s);
      return kArr[0];
    }" "to mutating call 'write_arr_val'"),
  ("R128 P0-4 union FnPun u.fp2 = write_u32; u.fp1((uint64_t)kArr)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    union FnPun { void (*fp1)(uint64_t); void (*fp2)(uint32_t *); };
    static void write_u32(uint32_t * p) { *p = 99u; }
    uint32_t bad(void) {
      union FnPun u = { 0 };
      u.fp2 = write_u32;
      u.fp1((uint64_t)kArr);
      return kArr[0];
    }" "read-only"),
  ("R128 P0-4 union FnPun ret mismatch u64 vs void", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    union FnPun2 { uint64_t (*fp1)(uint64_t); void (*fp2)(uint32_t *); };
    static void write_u32(uint32_t * p) { *p = 99u; }
    uint32_t bad(void) {
      union FnPun2 u = { 0 };
      u.fp2 = write_u32;
      (void)u.fp1((uint64_t)kArr);
      return kArr[0];
    }" "read-only"),
  ("R128 P1-1 intermediate star *p.pp in roVars & roMemRanges", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * q; };
    struct Outer { struct Inner * pp; };
    static const struct Inner kIn = { (uint32_t *)kArr };
    static void write_inner_q(struct Outer * p) { *(p->pp->q) = 99u; }
    static void wrap(struct Outer * p) {
      p->pp = (struct Inner *)&kIn;
      write_inner_q(p);
    }
    uint32_t bad(void) {
      struct Outer o = { 0 };
      wrap(&o);
      return kArr[0];
    }" "read-only"),
  ("R128 P1-1 extern source intermediate star *p.pp", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * q; };
    struct Outer { struct Inner * pp; };
    static const struct Inner kIn = { (uint32_t *)kArr };
    extern struct Outer * ext_get_outer(void);
    static void write_inner_q(struct Outer * p) { *(p->pp->q) = 99u; }
    static void wrap_ext(struct Outer * p) {
      p->pp = (struct Inner *)&kIn;
      write_inner_q(p);
    }
    uint32_t bad(void) {
      struct Outer * p = ext_get_outer();
      wrap_ext(p);
      return kArr[0];
    }" "read-only")
]

private def r128PosSiblingSrc : String := "
  #include <stdint.h>
  static const uint32_t kArr[2] = { 10u, 20u };
  struct Sub { uint32_t * ok; uint32_t * p; };
  struct SArr { uint32_t * w; uint32_t * arr[2]; };
  struct Box { uint32_t * ok; uint32_t * p; };
  static void copy_sub(struct Sub * dst, struct Sub * src) { *dst = *src; }
  static void write_arr2(struct SArr ** pp) { *((*pp)->arr[0]) = 22u; }
  static struct Box make_box(uint32_t * p, uint32_t * ok) {
    struct Box b = { 0 };
    b.p = p;
    b.ok = ok;
    return b;
  }
  static struct Box id_box(struct Box z) { return z; }
  uint64_t test_r128_pos_sibling(uint64_t x) {
    uint32_t loc1 = (uint32_t)x;
    struct Sub o = { 0 };
    o.ok = &loc1;
    o.p = (uint32_t *)kArr;
    struct Sub out = { 0 };
    copy_sub(&out, &o);
    *(out.ok) = 11u;
    uint32_t loc2 = 0u;
    struct SArr sa = { 0 };
    sa.w = (uint32_t *)kArr;
    sa.arr[0] = &loc2;
    struct SArr * psa = &sa;
    write_arr2(&psa);
    uint32_t loc3 = 0u;
    struct Box b = id_box(make_box((uint32_t *)kArr, &loc3));
    *(b.ok) = 33u;
    return (uint64_t)loc1 + (uint64_t)loc2 + (uint64_t)loc3 +
      (uint64_t)(*(out.p)) + (uint64_t)(*(sa.w)) + (uint64_t)(*(b.p));
  }"

private def r129NegCases : List (String × Bool) := [
  ("R129 P0-1a ABI-vs-C0 arity mismatch forward (Pair16 vs u64, u32*)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Pair16 { uint64_t ok; uint32_t * p; };
    static void write_two(uint64_t ok, uint32_t * p) { (void)ok; *p = 99u; }
    union FnPun { void (*fp1)(struct Pair16); void (*fp2)(uint64_t, uint32_t *); };
    uint32_t bad(void) {
      union FnPun u = { 0 };
      u.fp2 = write_two;
      struct Pair16 s = { 0 };
      s.p = (uint32_t *)kArr;
      u.fp1(s);
      return kArr[0];
    }" "read-only"),
  ("R129 P0-1a ABI-vs-C0 arity mismatch reverse (u64, u32* vs Pair16)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Pair16 { uint64_t ok; uint32_t * p; };
    static void write_pair(struct Pair16 s) { *(s.p) = 99u; }
    union FnPun { void (*fp1)(struct Pair16); void (*fp2)(uint64_t, uint32_t *); };
    uint32_t bad(void) {
      union FnPun u = { 0 };
      u.fp1 = write_pair;
      u.fp2(0ULL, (uint32_t *)kArr);
      return kArr[0];
    }" "read-only"),
  ("R129 P0-1b struct pointer layout mismatch (struct A* vs struct B*)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct A { uint64_t ok; uint32_t * p; };
    struct B { uint32_t * p; uint32_t * q; };
    static void write_a(struct A * s) { *(s->p) = 99u; }
    union FnPunPtr { void (*f1)(struct A *); void (*f2)(struct B *); };
    uint32_t bad(void) {
      uint32_t loc = 0u;
      struct B b = { 0 };
      b.p = &loc;
      b.q = (uint32_t *)kArr;
      union FnPunPtr u = { 0 };
      u.f1 = write_a;
      u.f2(&b);
      return kArr[0];
    }" "read-only"),
  ("R129 P0-1b 16B struct return layout mismatch (Pair1 vs Pair2)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Pair1 { uint32_t * p; uint64_t ok; };
    struct Pair2 { uint64_t ok; uint32_t * p; };
    static struct Pair2 make_p2(void) {
      struct Pair2 r = { 0 };
      r.p = (uint32_t *)kArr;
      return r;
    }
    union FnPunRet { struct Pair1 (*f1)(void); struct Pair2 (*f2)(void); };
    uint32_t bad(void) {
      union FnPunRet u = { 0 };
      u.f2 = make_p2;
      struct Pair1 r = u.f1();
      *(uint32_t *)(r.ok) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R129 P0-2a return *pp summary (load_ptr)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    static uint32_t * load_ptr(uint32_t ** pp) { return *pp; }
    uint32_t bad(void) {
      uint32_t * p = (uint32_t *)kArr;
      uint32_t * q = load_ptr(&p);
      *q = 99u;
      return kArr[0];
    }" "read-only"),
  ("R129 P0-2a return (*pp)->p summary (get_pp_p)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * ok; uint32_t * p; };
    static uint32_t * get_pp_p(struct Box ** pp) { return (*pp)->p; }
    uint32_t bad(void) {
      struct Box b = { 0 };
      b.p = (uint32_t *)kArr;
      struct Box * pb = &b;
      uint32_t * q = get_pp_p(&pb);
      *q = 99u;
      return kArr[0];
    }" "read-only"),
  ("R129 P0-2b struct return s.p = *pp (make_sub)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Sub { uint32_t * ok; uint32_t * p; };
    static struct Sub make_sub(uint32_t ** pp) {
      struct Sub s = { 0 };
      s.p = *pp;
      return s;
    }
    uint32_t bad(void) {
      uint32_t * ro = (uint32_t *)kArr;
      struct Sub b = make_sub(&ro);
      *(b.p) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R129 P0-2b outParamFields struct-by-value s.p = *pp (store_sub)", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Sub { uint32_t * ok; uint32_t * p; };
    static void store_sub(struct Sub * dst, struct Sub s) { *dst = s; }
    static void wrap_store(struct Sub * dst, uint32_t ** pp) {
      struct Sub s = { 0 };
      s.p = *pp;
      store_sub(dst, s);
    }
    uint32_t bad(void) {
      uint32_t * ro = (uint32_t *)kArr;
      struct Sub out = { 0 };
      wrap_store(&out, &ro);
      *(out.p) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R129 P0-2c return o.pp->q preserves deref seg", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * ok; uint32_t * q; };
    struct Outer { struct Inner * pp; };
    static uint32_t * get_inner_q(struct Outer o) { return o.pp->q; }
    uint32_t bad(void) {
      struct Inner in = { 0 };
      in.q = (uint32_t *)kArr;
      struct Outer o = { 0 };
      o.pp = &in;
      uint32_t * w = get_inner_q(o);
      *w = 99u;
      return kArr[0];
    }" "read-only"),
  ("R129 P0-3a pointer type-punning void* cast", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * ok; uint32_t * p; };
    struct Outer { struct Inner in; uint64_t pad; };
    static void write_inner(void * vp) { struct Inner * ip = (struct Inner *)vp; *(ip->p) = 99u; }
    uint32_t bad(void) {
      struct Outer o = { 0 };
      o.in.p = (uint32_t *)kArr;
      write_inner((void *)&o);
      return kArr[0];
    }" "read-only"),
  ("R129 P0-3b typed struct-prefix cast in while loop", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * ok; uint32_t * p; };
    struct Outer { struct Inner in; uint64_t pad; };
    static void write_inner(struct Inner * ip) { *(ip->p) = 99u; }
    uint32_t bad(void) {
      uint32_t loc = 0u;
      struct Outer o = { 0 };
      o.in.ok = &loc; o.in.p = &loc;
      struct Inner * ip = (struct Inner *)&o;
      uint32_t i = 0u;
      while (i < 2u) {
        if (i == 1u) { write_inner(ip); }
        o.in.p = (uint32_t *)kArr;
        i = i + 1u;
      }
      return kArr[0];
    }" "read-only"),
  ("R129 P1 <64-bit split/reassemble via struct uint32_t fields", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Split { uint32_t lo; uint32_t hi; };
    uint32_t bad(void) {
      struct Split s = { 0 };
      uint64_t addr = (uint64_t)kArr;
      s.lo = (uint32_t)(addr & 0xFFFFFFFFULL);
      s.hi = (uint32_t)(addr >> 32);
      uint64_t re = (uint64_t)s.lo | ((uint64_t)s.hi << 32);
      *(uint32_t *)re = 99u;
      return kArr[0];
    }" "read-only"),
  ("R129 P1 <64-bit pointer deref in loop & register bitfield", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(void) {
      uint32_t lo = 0u;
      uint32_t * plo = &lo;
      for (uint32_t i = 0u; i < 2u; i = i + 1u) {
        if (i == 1u) {
          uint32_t lo2 = *plo;
          *(uint32_t *)(uint64_t)lo2 = 99u;
        }
        lo = (uint32_t)(uint64_t)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R129 P2 derefMutFields none fallback whole-object check", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct S { uint32_t * ok; uint32_t * p; };
    static void write_s_void(void * vp) { struct S * sp = (struct S *)vp; *(sp->p) = 99u; }
    uint32_t bad(void) {
      uint32_t loc = 0u;
      struct S s = { 0 };
      s.ok = &loc;
      s.p = (uint32_t *)kArr;
      write_s_void((void *)&s);
      return kArr[0];
    }" "read-only")
]

private def r129PosSiblingSrc : String := "
  #include <stdint.h>
  static const uint32_t kArr[2] = { 10u, 20u };
  struct Sub { uint32_t * ok; uint32_t * p; };
  struct Inner { uint32_t * ok; uint32_t * q; };
  struct Outer { struct Inner * pp; };
  static uint32_t * load_ptr(uint32_t ** pp) { return *pp; }
  static struct Sub make_sub(uint32_t ** pp, uint32_t * ok) {
    struct Sub s = { 0 };
    s.ok = ok;
    s.p = *pp;
    return s;
  }
  static uint32_t * get_inner_ok(struct Outer o) { return o.pp->ok; }
  static void write_sub_ok(struct Sub * s) { *(s->ok) = 44u; }
  uint64_t test_r129_pos_sibling(uint64_t x) {
    uint32_t loc1 = (uint32_t)x;
    uint32_t * p1 = &loc1;
    uint32_t * q1 = load_ptr(&p1);
    *q1 = 11u;
    uint32_t loc2 = 0u;
    uint32_t * ro = (uint32_t *)kArr;
    struct Sub b = make_sub(&ro, &loc2);
    *(b.ok) = 22u;
    uint32_t loc3 = 0u;
    struct Inner in = { 0 };
    in.ok = &loc3;
    in.q = (uint32_t *)kArr;
    struct Outer o = { 0 };
    o.pp = &in;
    uint32_t * w3 = get_inner_ok(o);
    *w3 = 33u;
    struct Sub s2 = { 0 };
    s2.ok = &loc2;
    s2.p = (uint32_t *)kArr;
    write_sub_ok(&s2);
    return (uint64_t)loc1 + (uint64_t)loc2 + (uint64_t)loc3 + (uint64_t)(*(b.p)) +
      (uint64_t)(*(in.q));
  }"

private def r130NegCases : List (String × Bool) := [
  ("R130 P0-1a union bitfield store -> sibling ptr write", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct BF { uint64_t a : 64; uint64_t pad1; uint64_t pad2; };
    struct Plain { uint32_t * ptr; uint64_t pad1; uint64_t pad2; };
    union U { struct BF bf; struct Plain pl; };
    uint32_t bad(void) {
      union U u = { 0 };
      u.bf.a = (uint64_t)kArr;
      *(u.pl.ptr) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R130 P0-1b pointer-cast bitfield store -> struct ptr write", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct BF { uint64_t a : 64; uint64_t pad; };
    struct Plain { uint32_t * ptr; uint64_t pad; };
    uint32_t bad(void) {
      struct Plain p = { 0 };
      struct BF * bp = (struct BF *)&p;
      bp->a = (uint64_t)kArr;
      *(p.ptr) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R130 P0-2a uint64_t *pp -> write_inner_u64", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * ok; uint32_t * p; };
    struct Outer { struct Inner in; uint64_t pad; };
    static void write_inner_u64(uint64_t ip) {
      struct Inner * p = (struct Inner *)ip;
      *(p->p) = 99u;
    }
    uint32_t bad(void) {
      uint32_t loc = 0u;
      struct Outer o = { 0 };
      o.in.ok = &loc;
      o.in.p = (uint32_t *)kArr;
      uint64_t addr = (uint64_t)&o;
      uint64_t * pp = &addr;
      write_inner_u64(*pp);
      return kArr[0];
    }" "read-only"),
  ("R130 P0-2b if-join memPtrTargets -> write_inner_u64", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * ok; uint32_t * p; };
    struct Outer { struct Inner in; uint64_t pad; };
    static void write_inner_u64(uint64_t ip) {
      struct Inner * p = (struct Inner *)ip;
      *(p->p) = 99u;
    }
    uint32_t bad(uint32_t cond) {
      uint32_t loc = 0u;
      struct Outer o1 = { 0 };
      o1.in.ok = &loc;
      o1.in.p = (uint32_t *)kArr;
      struct Outer o2 = { 0 };
      o2.in.ok = &loc;
      o2.in.p = &loc;
      uint64_t addr = 0ULL;
      if (cond != 0u) { addr = (uint64_t)&o1; } else { addr = (uint64_t)&o2; }
      write_inner_u64(addr);
      return kArr[0];
    }" "read-only"),
  ("R130 P0-3a void* derefOutParamFields non-zero slot offset", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * ok; uint32_t * ro; };
    struct Outer { struct Inner in; uint64_t pad; };
    struct S { uint64_t pad; uint32_t ** pp; };
    static void copy_out(struct S * dst, uint64_t src) {
      struct Inner * ip = (struct Inner *)src;
      *(dst->pp) = ip->ro;
    }
    union FpPun { void (*fn_s)(struct S *, uint64_t); void (*fn_v)(void *, uint64_t); };
    uint32_t bad(void) {
      uint32_t loc = 0u;
      uint32_t * slot = &loc;
      struct Outer o = { 0 };
      o.in.ok = &loc; o.in.ro = (uint32_t *)kArr;
      struct S s = { 0 };
      s.pp = &slot;
      union FpPun u = { 0 };
      u.fn_s = copy_out;
      u.fn_v((void *)&s, (uint64_t)&o);
      *slot = 99u;
      return kArr[0];
    }" "read-only"),
  ("R130 P0-3b void* both src and dst non-zero offsets", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * ok; uint32_t * ro; };
    struct S { uint64_t pad; uint32_t ** pp; };
    static void copy_out2(struct S * dst, struct Inner * src) {
      *(dst->pp) = src->ro;
    }
    union FpPun2 {
      void (*fn_s)(struct S *, struct Inner *);
      void (*fn_v)(void *, void *);
    };
    uint32_t bad(void) {
      uint32_t loc = 0u;
      uint32_t * slot = &loc;
      struct Inner in = { 0 };
      in.ok = &loc; in.ro = (uint32_t *)kArr;
      struct S s = { 0 };
      s.pp = &slot;
      union FpPun2 u = { 0 };
      u.fn_s = copy_out2;
      u.fn_v((void *)&s, (void *)&in);
      *slot = 99u;
      return kArr[0];
    }" "read-only"),
  ("R130 P1 <64-bit split field read after whole-struct taint", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Split { uint32_t lo; uint32_t hi; };
    static void fill_split_pun(void * vp, uint64_t addr) {
      struct Split * sp = (struct Split *)vp;
      sp->lo = (uint32_t)(addr & 0xFFFFFFFFULL);
      sp->hi = (uint32_t)(addr >> 32);
    }
    uint32_t bad(void) {
      struct Split s = { 0 };
      fill_split_pun((void *)&s, (uint64_t)kArr);
      uint64_t re = (uint64_t)s.lo | ((uint64_t)s.hi << 32);
      *(uint32_t *)re = 99u;
      return kArr[0];
    }" "read-only"),
  ("R130 P1b <64-bit bitfield punning via arrow/deref", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct BF { uint32_t a : 32; uint32_t b : 32; };
    struct Split { uint32_t lo; uint32_t hi; };
    uint32_t bad(void) {
      struct BF s = { 0 };
      uint64_t addr = (uint64_t)kArr;
      s.a = (uint32_t)(addr & 0xFFFFFFFFULL);
      s.b = (uint32_t)(addr >> 32);
      uint32_t lo = ((struct Split *)&s)->lo;
      uint32_t hi = *(uint32_t *)((uint64_t)&s + 4ULL);
      uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
      *(uint32_t *)re = 99u;
      return kArr[0];
    }" "read-only"),
  ("R130 P2 derefOutParamFields 1-seg srcSegs under FpPun", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t * ok; uint32_t * p; };
    struct Other { uint32_t * p; uint32_t * ok; };
    struct S { uint64_t pad; uint32_t ** pp; };
    static void store_box_p(struct S * dst, struct Box b) { *(dst->pp) = b.p; }
    union FpPun {
      void (*fn_b)(struct S *, struct Box);
      void (*fn_v)(void *, struct Other);
    };
    uint32_t bad(void) {
      uint32_t loc = 0u;
      uint32_t * slot = &loc;
      struct Box bx = { 0 };
      bx.ok = &loc; bx.p = (uint32_t *)kArr;
      struct S s = { 0 };
      s.pp = &slot;
      union FpPun u = { 0 };
      u.fn_b = store_box_p;
      struct Other * op = (struct Other *)&bx;
      u.fn_v((void *)&s, *op);
      *slot = 99u;
      return kArr[0];
    }" "read-only")
]

private def r130PosSiblingSrc : String := "
  #include <stdint.h>
  static const uint32_t kArr[2] = { 10u, 20u };
  struct BF { uint64_t a : 64; uint64_t pad1; uint64_t pad2; };
  struct Plain { uint32_t * ptr; uint64_t pad1; uint64_t pad2; };
  union U { struct BF bf; struct Plain pl; };
  struct Inner { uint32_t * ok; uint32_t * ro; };
  struct Outer { struct Inner in; uint64_t pad; };
  struct S { uint64_t pad; uint32_t ** pp; };
  static void write_inner_u64(uint64_t ip) {
    struct Inner * p = (struct Inner *)ip;
    *(p->ok) = 22u;
  }
  static void copy_out_ok(struct S * dst, uint64_t src) {
    struct Inner * ip = (struct Inner *)src;
    *(dst->pp) = ip->ok;
  }
  union FpPun { void (*fn_s)(struct S *, uint64_t); void (*fn_v)(void *, uint64_t); };
  uint64_t test_r130_pos_sibling(uint64_t x) {
    uint32_t loc1 = (uint32_t)x;
    union U u = { 0 };
    u.bf.a = (uint64_t)&loc1;
    *(u.pl.ptr) = 11u;
    uint32_t loc2 = 0u;
    struct Outer o = { 0 };
    o.in.ok = &loc2; o.in.ro = &loc2;
    uint64_t addr = (uint64_t)&o;
    uint64_t * pp = &addr;
    write_inner_u64(*pp);
    uint32_t loc3 = 0u;
    uint32_t * slot = &loc1;
    struct Inner in3 = { 0 };
    in3.ok = &loc3; in3.ro = &loc3;
    struct S s = { 0 };
    s.pp = &slot;
    union FpPun fp = { 0 };
    fp.fn_s = copy_out_ok;
    fp.fn_v((void *)&s, (uint64_t)&in3);
    *slot = 33u;
    return (uint64_t)loc1 + (uint64_t)loc2 + (uint64_t)loc3 + (uint64_t)(kArr[0]);
  }"

private def r131NegCases : List (String × Bool) := [
  ("R131 P0-A <64-bit helper p->lo / p->hi straight-line", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Split { uint32_t lo; uint32_t hi; };
    static uint32_t read_lo(struct Split * p) { return p->lo; }
    static uint32_t read_hi(struct Split * p) { return p->hi; }
    uint32_t bad(void) {
      struct Split s = { 0 };
      uint64_t addr = (uint64_t)kArr;
      s.lo = (uint32_t)(addr & 0xFFFFFFFFULL);
      s.hi = (uint32_t)(addr >> 32);
      uint64_t re = (uint64_t)read_lo(&s) | ((uint64_t)read_hi(&s) << 32);
      *(uint32_t *)re = 99u;
      return kArr[0];
    }" "read-only"),
  ("R131 P0-A <64-bit helper by-val s.lo / (*p).lo / *p / p[0]", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Split { uint32_t lo; uint32_t hi; };
    static uint32_t read_val_lo(struct Split s) { return s.lo; }
    static uint32_t read_deref_hi(struct Split * p) { return (*p).hi; }
    static uint32_t read_u32(uint32_t * p) { return *p; }
    static uint32_t read_idx0(uint32_t * p) { return p[0]; }
    uint32_t bad(void) {
      struct Split s = { 0 };
      uint64_t addr = (uint64_t)kArr;
      s.lo = (uint32_t)(addr & 0xFFFFFFFFULL);
      s.hi = (uint32_t)(addr >> 32);
      uint32_t lo = read_u32(&s.lo) ^ (read_val_lo(s) ^ read_val_lo(s));
      uint32_t hi = read_idx0(&s.hi) ^ (read_deref_hi(&s) ^ read_deref_hi(&s));
      uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
      *(uint32_t *)re = 99u;
      return kArr[0];
    }" "read-only"),
  ("R131 P0-B1 straight-line punned <64-bit read from .data.rel.ro", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * q; };
    struct Split { uint32_t lo; uint32_t hi; };
    static const struct Inner kIn = { (uint32_t *)kArr };
    uint32_t bad(void) {
      struct Split * sp = (struct Split *)&kIn;
      uint64_t re = (uint64_t)sp->lo | ((uint64_t)sp->hi << 32);
      *(uint32_t *)re = 99u;
      return kArr[0];
    }" "read-only"),
  ("R131 P0-B1b straight-line (*sp).lo and ((uint32_t *)&kIn)[1]", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Inner { uint32_t * q; };
    struct Split { uint32_t lo; uint32_t hi; };
    static const struct Inner kIn = { (uint32_t *)kArr };
    uint32_t bad(void) {
      uint32_t lo = (*((struct Split *)&kIn)).lo;
      uint32_t hi = ((uint32_t *)&kIn)[1];
      uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
      *(uint32_t *)re = 99u;
      return kArr[0];
    }" "read-only"),
  ("R131 P0-B2 (*((struct Split *)&s)).lo loop punning", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct BF { uint32_t a : 32; uint32_t b : 32; };
    struct Split { uint32_t lo; uint32_t hi; };
    uint32_t bad(uint32_t n) {
      struct BF s = { 0 };
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = (*((struct Split *)&s)).lo;
          uint32_t hi = (*((struct Split *)&s)).hi;
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        uint64_t addr = (uint64_t)kArr;
        s.a = (uint32_t)(addr & 0xFFFFFFFFULL);
        s.b = (uint32_t)(addr >> 32);
      }
      return kArr[0];
    }" "read-only"),
  ("R131 P0-C uint64_t param bitfield punning in loop", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct BF { uint64_t a : 64; uint64_t pad; };
    struct Plain { uint32_t * ptr; uint64_t pad; };
    static void taint_u64(uint64_t p, uint64_t v) { ((struct BF *)p)->a = v; }
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct Plain pl = { 0 };
      pl.ptr = &loc;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) { *(pl.ptr) = 99u; }
        taint_u64((uint64_t)&pl, (uint64_t)kArr);
      }
      return kArr[0];
    }" "read-only"),
  ("R131 P0-D write_elem(&p.a) sibling p.b in loop", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Pair { uint32_t * a; uint32_t * b; };
    static void write_elem(uint32_t ** q) { *(q[1]) = 99u; }
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct Pair p = { 0 };
      p.a = &loc; p.b = &loc;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) { write_elem(&p.a); }
        p.b = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R131 P0-Db pointer arith q + 1 and q[1] = kArr in loop", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Pair { uint32_t * a; uint32_t * b; };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct Pair p = { 0 };
      p.a = &loc; p.b = &loc;
      uint32_t ** q = &p.a;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) { *(p.b) = 99u; }
        *(q + 1) = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R131 P1-A(i)+(ii) struct-by-value punning *(struct Plain *)&bf", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct BF { uint64_t a : 64; uint64_t pad; };
    struct Plain { uint32_t * ptr; uint64_t pad; };
    uint32_t bad(void) {
      struct BF bf = { 0 };
      bf.a = (uint64_t)kArr;
      struct Plain pl = *(struct Plain *)&bf;
      *(pl.ptr) = 99u;
      return kArr[0];
    }" "read-only"),
  ("R131 P1-A(iii) roResolveRetPath struct-by-value pun_read in loop", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct BF { uint64_t a : 64; uint64_t pad; };
    struct Plain { uint32_t * ptr; uint64_t pad; };
    static struct Plain pun_read(struct BF * bp) { return *(struct Plain *)bp; }
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct BF bf = { 0 };
      bf.a = (uint64_t)&loc;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          struct Plain pl = pun_read(&bf);
          *(pl.ptr) = 99u;
        }
        bf.a = (uint64_t)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R131 P1-A(iv) roExprSegsIsRo intermediate void* field in loop", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Holder { void * vp; };
    struct BF { uint64_t a : 64; uint64_t pad; };
    struct Plain { uint32_t * ptr; uint64_t pad; };
    static uint32_t * read_holder(struct Holder * h) {
      return (uint32_t *)((struct BF *)h->vp)->a;
    }
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct Plain pl = { 0 };
      pl.ptr = &loc;
      struct Holder h = { 0 };
      h.vp = (void *)&pl;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) { *(read_holder(&h)) = 99u; }
        pl.ptr = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R131 P1-B derefOutParamFields multi-seg slotPtrTargets", c0LowerRejectsWith "
    #include <stdint.h>
    static const uint32_t kArr[2] = { 10u, 20u };
    struct Box { uint32_t ** pp; };
    static void copy_pp(struct Box * dst, struct Box * src) { *(dst->pp) = *(src->pp); }
    uint32_t bad(void) {
      uint32_t loc = 0u;
      uint32_t * src_slot = (uint32_t *)kArr;
      uint32_t * dst_slot = &loc;
      struct Box src = { 0 };
      struct Box dst = { 0 };
      src.pp = &src_slot;
      dst.pp = &dst_slot;
      copy_pp(&dst, &src);
      *dst_slot = 99u;
      return kArr[0];
    }" "read-only")
]

private def r133NegCases : List (String × Bool) := [
  ("R133 P0-1 <64-bit p[2]/p[3] from .rodata struct in loop", c0LowerRejectsWith "
    #include <stdint.h>
    struct Pair { uint32_t a; uint32_t b; uint32_t * q; };
    static const uint32_t kArr[2] = { 10u, 20u };
    static const struct Pair kP = { 1u, 2u, (uint32_t *)kArr };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct Pair locP = { 0 };
      locP.q = &loc;
      uint32_t * p = &locP.a;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = p[2];
          uint32_t hi = p[3];
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        p = (uint32_t *)&kP.a;
      }
      return kArr[0];
    }" "read-only"),
  ("R133 P0-2a hp[1].lo/hi from .rodata struct in loop", c0LowerRejectsWith "
    #include <stdint.h>
    struct Half { uint32_t lo; uint32_t hi; };
    struct TwoHalves { struct Half h0; uint32_t * q; };
    static const uint32_t kArr[2] = { 10u, 20u };
    static const struct TwoHalves kTH = { { 1u, 2u }, (uint32_t *)kArr };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct TwoHalves locTH = { 0 };
      locTH.q = &loc;
      struct Half * hp = &locTH.h0;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = hp[1].lo;
          uint32_t hi = hp[1].hi;
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        hp = (struct Half *)&kTH.h0;
      }
      return kArr[0];
    }" "read-only"),
  ("R133 P0-2b hp[1].lo/hi from stack struct sibling ptr in loop", c0LowerRejectsWith "
    #include <stdint.h>
    struct Half { uint32_t lo; uint32_t hi; };
    struct TwoHalves { struct Half h0; uint32_t * q; };
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct TwoHalves locTH = { 0 };
      locTH.q = &loc;
      struct Half * hp = &locTH.h0;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = hp[1].lo;
          uint32_t hi = hp[1].hi;
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        locTH.q = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only")
]

private def r131PosSiblingSrc : String := "
  #include <stdint.h>
  static const uint32_t kArr[2] = { 10u, 20u };
  struct Desc { uint32_t id; const uint32_t * ro; };
  static const struct Desc kDesc = { 42u, kArr };
  struct SArr { uint32_t * ro; uint32_t arr[2]; uint32_t * ok; };
  static uint32_t get_desc_id(const struct Desc * d) { return d->id; }
  static void write_arr1(uint32_t * a) { a[1] = 22u; }
  static void write_ok1(struct SArr * s) { s->ok[1] = 33u; }
  uint64_t test_r131_pos_sibling(uint64_t x) {
    uint32_t buf[2] = { 0 };
    buf[0] = (uint32_t)x;
    struct SArr s = { 0 };
    s.ro = (uint32_t *)kArr;
    s.arr[0] = get_desc_id(&kDesc);
    s.ok = buf;
    write_arr1(s.arr);
    write_ok1(&s);
    return (uint64_t)s.arr[0] + (uint64_t)s.arr[1] + (uint64_t)s.ok[1] + (uint64_t)(*(s.ro));
  }"

private def r134NegCases : List (String × Bool) := [
  ("R134 P0/P1 <64-bit p[2]/p[3] OOB from locS.arr in loop", c0LowerRejectsWith "
    #include <stdint.h>
    struct S { uint32_t arr[2]; uint32_t * q; };
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct S locS = { 0 };
      locS.q = &loc;
      uint32_t * p = locS.arr;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = p[2];
          uint32_t hi = p[3];
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        locS.q = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R134 P0/P1 <64-bit *(p+2)/*(p+3) OOB from locS.arr in loop", c0LowerRejectsWith "
    #include <stdint.h>
    struct S { uint32_t arr[2]; uint32_t * q; };
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct S locS = { 0 };
      locS.q = &loc;
      uint32_t * p = locS.arr;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = *(p + 2);
          uint32_t hi = *(p + 3);
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        locS.q = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R134 P0/P1 <64-bit r[1]/r[2] via p+1 from locS.arr in loop", c0LowerRejectsWith "
    #include <stdint.h>
    struct S { uint32_t arr[2]; uint32_t * q; };
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct S locS = { 0 };
      locS.q = &loc;
      uint32_t * p = locS.arr;
      uint32_t * r = p + 1;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = r[1];
          uint32_t hi = r[2];
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        locS.q = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only"),
  ("R134 P0/P1 <64-bit p[i]/p[i+1] non-const from locS.arr in loop", c0LowerRejectsWith "
    #include <stdint.h>
    struct S { uint32_t arr[2]; uint32_t * q; };
    static const uint32_t kArr[2] = { 10u, 20u };
    uint32_t bad(uint32_t n) {
      uint32_t loc = 0u;
      struct S locS = { 0 };
      locS.q = &loc;
      uint32_t * p = locS.arr;
      for (uint32_t i = 0u; i < n; i = i + 1u) {
        if (i > 0u) {
          uint32_t lo = p[i];
          uint32_t hi = p[i + 1u];
          uint64_t re = (uint64_t)lo | ((uint64_t)hi << 32);
          *(uint32_t *)re = 99u;
        }
        locS.q = (uint32_t *)kArr;
      }
      return kArr[0];
    }" "read-only")
]

private def r134PosInBoundsSrc : String := "
  #include <stdint.h>
  struct S { uint32_t arr[2]; uint32_t * q; };
  static const uint32_t kArr[2] = { 10u, 20u };
  uint64_t test_r134_pos_inbounds(uint64_t n) {
    uint32_t loc = 0u;
    struct S locS = { 0 };
    locS.arr[0] = 5u;
    locS.arr[1] = 7u;
    locS.q = &loc;
    uint32_t * p = locS.arr;
    uint64_t acc = 0ULL;
    for (uint32_t i = 0u; i < (uint32_t)n; i = i + 1u) {
      if (i > 0u) {
        uint32_t a = p[0];
        uint32_t b = p[1];
        uint64_t c = (uint64_t)a + (uint64_t)b;
        p[1] = (uint32_t)c;
        acc = acc + c;
      }
      locS.q = (uint32_t *)kArr;
    }
    return acc + (uint64_t)(*(locS.q));
  }"

#eval show IO Unit from do
  for (lbl, ok) in r123NegCases do
    if !ok then
      throw <| IO.userError s!"R123 expected rejection failed: {lbl}"
  for (lbl, ok) in r127NegCases do
    if !ok then
      throw <| IO.userError s!"R127 expected rejection failed: {lbl}"
  for (lbl, ok) in r128NegCases do
    if !ok then
      throw <| IO.userError s!"R128 expected rejection failed: {lbl}"
  for (lbl, ok) in r129NegCases do
    if !ok then
      throw <| IO.userError s!"R129 expected rejection failed: {lbl}"
  for (lbl, ok) in r130NegCases do
    if !ok then
      throw <| IO.userError s!"R130 expected rejection failed: {lbl}"
  for (lbl, ok) in r131NegCases do
    if !ok then
      throw <| IO.userError s!"R131 expected rejection failed: {lbl}"
  for (lbl, ok) in r133NegCases do
    if !ok then
      throw <| IO.userError s!"R133 expected rejection failed: {lbl}"
  for (lbl, ok) in r134NegCases do
    if !ok then
      throw <| IO.userError s!"R134 expected rejection failed: {lbl}"
  match runC0Flat1 r123PosSrc "test_r123_pos" 4#64 with
  | .ok r =>
    -- *p = 10, loc1 = 15, loc2 = 20, loc3 = 25, n1.val = 15, n2.val = 9 => 94
    if r != 94#64 then
      throw <| IO.userError s!"R123 positive mismatch: got {r}, expected 94"
  | .error e =>
    throw <| IO.userError s!"R123 positive failed: {e}"
  match runC0Flat1 r125PosSiblingSrc "test_r125_pos_sibling" 7#64 with
  | .ok r =>
    -- *(s.a.b.c.d.p) = 10, loc = 42 => 52
    if r != 52#64 then
      throw <| IO.userError s!"R125 positive sibling mismatch: got {r}, expected 52"
  | .error e =>
    throw <| IO.userError s!"R125 positive sibling failed: {e}"
  match runC0Flat1 r127PosSiblingSrc "test_r127_pos_sibling" 7#64 with
  | .ok r =>
    -- loc1 = 11, loc2 = 22, loc3 = 33 => 66
    if r != 66#64 then
      throw <| IO.userError s!"R127 positive sibling mismatch: got {r}, expected 66"
  | .error e =>
    throw <| IO.userError s!"R127 positive sibling failed: {e}"
  match runC0Flat1 r128PosSiblingSrc "test_r128_pos_sibling" 7#64 with
  | .ok r =>
    -- loc1 = 11, loc2 = 22, loc3 = 33, *(out.p) = 10, *(sa.w) = 10, *(b.p) = 10 => 96
    if r != 96#64 then
      throw <| IO.userError s!"R128 positive sibling mismatch: got {r}, expected 96"
  | .error e =>
    throw <| IO.userError s!"R128 positive sibling failed: {e}"
  match runC0Flat1 r129PosSiblingSrc "test_r129_pos_sibling" 7#64 with
  | .ok r =>
    -- loc1 = 11, loc2 = 44, loc3 = 33, *(b.p) = 10, *(in.q) = 10 => 108
    if r != 108#64 then
      throw <| IO.userError s!"R129 positive sibling mismatch: got {r}, expected 108"
  | .error e =>
    throw <| IO.userError s!"R129 positive sibling failed: {e}"
  match runC0Flat1 r130PosSiblingSrc "test_r130_pos_sibling" 7#64 with
  | .ok r =>
    -- loc1 = 11, loc2 = 22, loc3 = 33, *(in3.ro) = 10 => 76
    if r != 76#64 then
      throw <| IO.userError s!"R130 positive sibling mismatch: got {r}, expected 76"
  | .error e =>
    throw <| IO.userError s!"R130 positive sibling failed: {e}"
  match runC0Flat1 r131PosSiblingSrc "test_r131_pos_sibling" 7#64 with
  | .ok r =>
    -- s.arr[0] = 42, s.arr[1] = 22, s.ok[1] = 33, *(s.ro) = 10 => 107
    if r != 107#64 then
      throw <| IO.userError s!"R131 positive sibling mismatch: got {r}, expected 107"
  | .error e =>
    throw <| IO.userError s!"R131 positive sibling failed: {e}"
  match runC0Flat1 r134PosInBoundsSrc "test_r134_pos_inbounds" 2#64 with
  | .ok r =>
    -- a = 5, b = 7, c = 12, *(locS.q) = 10 => 22
    if r != 22#64 then
      throw <| IO.userError s!"R134 positive in-bounds mismatch: got {r}, expected 22"
  | .error e =>
    throw <| IO.userError s!"R134 positive in-bounds failed: {e}"

end

end LeanQbeTest.T.SoundnessR123RoWriteTest
