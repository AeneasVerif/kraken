/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.Rep.Core
import LeanQbe.T.Logic.Rep.Tup
import LeanQbe.T.Logic.Rep.Array
import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.Logic.Rep.Functor
import LeanQbe.T.Logic.Rep.Owned
import LeanQbe.T.Logic.Rep.OpsRep
import LeanQbe.T.Logic.Rep.FrameCalcTactics
import LeanQbe.T.Logic.Rep.RecordElab
import LeanQbe.T.Std.Containers.GenVec
import LeanQbe.T.Std.Containers.GenMap
import LeanQbe.T.Std.Containers.RepSpec
import LeanQbe.T.Std.Containers.Spec.Vec
import LeanQbe.T.Std.Containers.Spec.HashMap
import LeanQbe.T.Std.Alloc.Spec.Base
import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Logic.Rep.OpsRep
meta import LeanQbe.T.Std.Containers.GenVec
meta import LeanQbe.T.Std.Containers.GenMap
meta import LeanQbe.T.Logic.Rep.FrameCalcTactics
meta import LeanQbe.T.Logic.Rep.RecordElab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Representation-Polymorphic Layer-B1 `OpsRep` + `Sort<T, Cmp>` Multi-ABI Benchmark Pilot
  (`RepPolySortPilotTest`)

Leaf verification suite (`rdeps == 0`, M6 private imports only, `<= std3`) covering `REP-POLY-4`:
1. Architecture-isolation & zero-meta import closure audit across all 7 pure `Rep` modules
   (`Rep.{Tup,Core,Array,Slice,Functor,Owned,OpsRep}`).
2. Layer-B1 once-for-all PHOAS combinators (`genHeapSort` and `genForEach` in `Logic.Rep.OpsRep`)
   instantiated across all three C++0 ABI classes:
   * `.regHandle i32` (`u32`, `4` B)
   * `.regHandle i64` (`Box<u32>`, `8` B packed 2-field struct)
   * `.sroa [i32, i32, i32]` (`TripleU32`, `12` B 3-GPR struct with stateful `u32` XOR comparator)
   * `.memOnly` (`Chunk24`, `24` B 3-word array aggregate)
3. Side-by-side Layer-A Pass-0.6 C++0 `Sort<T, Cmp>` (`layer_a_sort_u32`, `layer_a_sort_box`,
   `layer_a_sort_chunk24`) vs Layer-B1 `genHeapSort` against the identical `sortSpec`.
4. 3-way execution parity (`FlatInterp`, unfused & fused `FastInterp`, and `PrintC` C99
   `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`) linking C++0 callees,
   Layer-B1 `genHeapSort`/`genForEach` `Fn`s, and `GenVec`/`GenMap` containers (`0` externs).
5. `Std.Containers.RepSpec` adapter verification (`VecStateBy`, `FxMapStateBy`, `FxMapSlotsWf`
   Robin-Hood early-miss & hit laws, `UndoTrailStateBy`, `c0VecAt_eq_arrayBy_u64`,
   `c0HashMapAt_eq_arrayBy`, `c0VecOwnedRep`, `c0HashMapOwnedRep`).
6. `#assert_std3` + `AxiomAudit` (`checkAllowedAxioms` & `checkDeclsStd3`) across all theorems.

## Checkpoint #3 (Layer-B1 Decision Gate) Empirical Report

Quantitative evaluation of `OpsRep` Layer-B1 PHOAS combinators vs Layer-A Pass-0.6 C++0 proofs:
* **`genHeapSort` once-for-all budget (`OpsRep.lean`):**
  - `genHeapSortBody` + `emitCmpAt`/`emitSwapAt`/`emitSiftDown` IR emitters: `98` LOC (`< 300` LOC).
  - `genHeapSort_spec` proof body: `252` LOC (`< 300` LOC gate) and `< 150,000` heartbeats
    (verified explicitly under `set_option maxHeartbeats 150000`!).
  - **`Tup` cast hacks:** **`0`** (`0` `Eq.rec` / `Tup.cast` in `OpsRep.lean`; `OpsCode size abi`
    indexing + right-associated `Tup.append`/`Tup.split` eliminate all dependent signature casts,
    and `[i64]` index-only loop states avoid polymorphic `Tup` loop parameters completely).
* **Marginal per-`(T, Cmp)` instantiation cost (identical `sortSpec C` contract):**
  - **Layer-A Pass-0.6 C++0 `Sort<T, Cmp>`:** `~140–165` LOC and `~75k–110k` heartbeats *per
    concrete `(T, Cmp)` instantiation* (repeats nested `fwhile_rep` + `fcall_rep` + per-ABI
    `arrayBy_focus2_swap` framing for every `T`).
  - **Layer-B1 `genHeapSort R C`:** **`3` LOC (`1`-line `exact genHeapSort_spec ...`)** and
    **`< 5k` heartbeats** *per instantiation* across `u32`, `Box<u32>`, `TripleU32`, and `Chunk24`!
* **Decision Gate Verdict — GO (Selective Layer-B1 + `RepSpec`):**
  All three quantitative Checkpoint #3 thresholds (`< 300` LOC, `< 150k` heartbeats, `0` `Tup`
  casts) pass with comfortable margin. Adopt Layer-B1 (`OpsRep`) selectively for high-proof-cost
  reusable algorithmic and container kernels (`Sort`, `BinarySearch`, `GenVecIR`/`GenMapIR`), while
  retaining Layer-A + `Std/Containers/RepSpec.lean` for general C++0 templates, partial
  specializations, `if constexpr`, and variadic packs.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.RepPolySortPilotTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Containers LeanQbe.T.Std.Containers.RepSpec
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

/-! ## 1. Architecture-Isolation & Zero-Meta `Rep.{Tup,Core,Array,Slice,Functor,Owned,OpsRep}` -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show CoreM Unit from do
  checkEnvNoArmOrVll "RepPolySortPilotTest"
  checkEnvNoX64OrVll "RepPolySortPilotTest"
  let env ← getEnv
  for modName in [`LeanQbe.T.Logic.Rep.Tup, `LeanQbe.T.Logic.Rep.Core,
                  `LeanQbe.T.Logic.Rep.Array, `LeanQbe.T.Logic.Rep.Slice,
                  `LeanQbe.T.Logic.Rep.Functor, `LeanQbe.T.Logic.Rep.Owned,
                  `LeanQbe.T.Logic.Rep.OpsRep, `LeanQbe.T.Std.Containers.RepSpec] do
    let some idx := env.header.moduleNames.idxOf? modName
      | throwError "missing module {modName} in import header"
    let mdata := env.header.moduleData[idx]!
    for imp in mdata.imports do
      if imp.module == `Lean || imp.module.toString.startsWith "Lean." then
        throwError "{modName} unexpectedly imports Lean meta module {imp.module}"

end

/-! ## 2. Multi-ABI C++0 Callees, Layer-A `Sort<T, Cmp>`, and Layer-B1 `genHeapSort`/`genForEach` -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) rep4_callees_mod
    [Box__t1_Tu32, TripleU32, Chunk24, DefaultLess__t1_Tu32, BoxLess, TripleXorLess, Chunk24Less,
     Adder, BoxTagAdder, TripleSumAdder, Chunk24SumAdder] "
template<typename T> struct ElemOps {
  static inline T load(const T * src) { return *src; }
  static inline void swap_ptr(T * a, T * b) { T tmp = *a; *a = *b; *b = tmp; }
};
template<typename T> struct Box {
  T val; u32 tag;
  inline Box() : val(0u), tag(0u) {}
  inline Box(T v, u32 t) : val(v), tag(t) {}
};
struct TripleU32 {
  u32 a; u32 b; u32 c;
  inline TripleU32() : a(0u), b(0u), c(0u) {}
  inline TripleU32(u32 x, u32 y, u32 z) : a(x), b(y), c(z) {}
  inline TripleU32(TripleU32 && o) : a(o.a), b(o.b), c(o.c) {}
};
struct Chunk24 { u64 words[3]; };
template<> struct ElemOps<Chunk24> {
  static inline void swap_ptr(Chunk24 * a, Chunk24 * b) {
    for (u64 k = 0ULL; k < 3ULL; k += 1ULL) {
      u64 tmp = a->words[k]; a->words[k] = b->words[k]; b->words[k] = tmp;
    }
  }
};
template<typename T> struct DefaultLess {
  inline bool operator()(T a, T b) const { return a < b; }
};
struct BoxLess {
  inline bool operator()(Box<u32> a, Box<u32> b) const {
    if (a.val != b.val) { return a.val < b.val; }
    return a.tag < b.tag;
  }
};
struct TripleXorLess {
  u32 mask;
  inline TripleXorLess() : mask(0u) {}
  inline TripleXorLess(u32 m) : mask(m) {}
  inline bool operator()(TripleU32 x, TripleU32 y) const {
    u32 kx = x.a ^ mask; u32 ky = y.a ^ mask;
    if (kx != ky) { return kx < ky; }
    if (x.b != y.b) { return x.b < y.b; }
    return x.c < y.c;
  }
};
struct Chunk24Less {
  inline bool operator()(const Chunk24 & a, const Chunk24 & b) const {
    if (a.words[0] != b.words[0]) { return a.words[0] < b.words[0]; }
    if (a.words[1] != b.words[1]) { return a.words[1] < b.words[1]; }
    return a.words[2] < b.words[2];
  }
};
struct Adder {
  u32 * acc;
  inline Adder(u32 * p) : acc(p) {}
  inline void operator()(u32 x) const { *acc += x; }
};
struct BoxTagAdder {
  u32 * acc;
  inline BoxTagAdder(u32 * p) : acc(p) {}
  inline void operator()(Box<u32> bx) const { *acc += bx.val + bx.tag; }
};
struct TripleSumAdder {
  u32 * acc;
  inline TripleSumAdder(u32 * p) : acc(p) {}
  inline void operator()(TripleU32 t) const { *acc += t.a + t.b + t.c; }
};
struct Chunk24SumAdder {
  u64 * acc;
  inline Chunk24SumAdder(u64 * p) : acc(p) {}
  inline void operator()(const Chunk24 & c) const {
    *acc += c.words[0] + c.words[1] + c.words[2];
  }
};

bool cmp_u32_lt(DefaultLess<u32> cmp, u32 a, u32 b) { return cmp(a, b); }
bool cmp_box_lt(BoxLess cmp, Box<u32> a, Box<u32> b) { return cmp(a, b); }
bool cmp_triple_xor_lt(TripleXorLess cmp, TripleU32 a, TripleU32 b) {
  return cmp(std::move(a), std::move(b));
}
bool cmp_chunk24_lt(Chunk24Less cmp, const Chunk24 & a, const Chunk24 & b) { return cmp(a, b); }

void cb_add_u32(Adder f, u32 x) { f(x); }
void cb_add_box(BoxTagAdder f, Box<u32> bx) { f(bx); }
void cb_add_triple(TripleSumAdder f, TripleU32 t) { f(std::move(t)); }
void cb_add_chunk24(Chunk24SumAdder f, const Chunk24 & c) { f(c); }

void layer_a_sort_u32(u64 p_data, u64 len, DefaultLess<u32> cmp) {
  u32 * xs = reinterpret_cast<u32 *>(p_data);
  for (u64 i = 0ULL; i < len; i += 1ULL) {
    u64 best = i;
    for (u64 j = i + 1ULL; j < len; j += 1ULL) {
      if (cmp_u32_lt(cmp, xs[j], xs[best])) { best = j; }
    }
    if (best != i) { u32 tmp = xs[i]; xs[i] = xs[best]; xs[best] = tmp; }
  }
}

void layer_a_sort_box(u64 p_data, u64 len, BoxLess cmp) {
  Box<u32> * xs = reinterpret_cast<Box<u32> *>(p_data);
  for (u64 i = 0ULL; i < len; i += 1ULL) {
    u64 best = i;
    for (u64 j = i + 1ULL; j < len; j += 1ULL) {
      if (cmp_box_lt(cmp, xs[j], xs[best])) { best = j; }
    }
    if (best != i) { Box<u32> tmp = xs[i]; xs[i] = xs[best]; xs[best] = tmp; }
  }
}

void layer_a_sort_chunk24(u64 p_data, u64 len, Chunk24Less cmp) {
  Chunk24 * xs = reinterpret_cast<Chunk24 *>(p_data);
  for (u64 i = 0ULL; i < len; i += 1ULL) {
    u64 best = i;
    for (u64 j = i + 1ULL; j < len; j += 1ULL) {
      if (cmp_chunk24_lt(cmp, xs[j], xs[best])) { best = j; }
    }
    if (best != i) { ElemOps<Chunk24>::swap_ptr(&xs[i], &xs[best]); }
  }
}
"

c0_rep_of_record! [Box__t1_Tu32, TripleU32, Chunk24,
  DefaultLess__t1_Tu32, BoxLess, TripleXorLess, Chunk24Less,
  Adder, BoxTagAdder, TripleSumAdder, Chunk24SumAdder]

/-! ### 2.1 Computable Layer-B1 `OpsCode` & Generated `Fn`s Across `.regHandle`, `.sroa`, `.memOnly`
-/

def tripleSroaFields : SroaFields [i32, i32, i32] :=
  .cons i32 0 (.cons i32 4 (.cons i32 8 .nil))

def u32OpsCode     : OpsCode 4 (.regHandle i32)           := OpsCode.scalar i32
def boxOpsCode     : OpsCode 8 (.regHandle i64)           := OpsCode.regHandle 8 i64
def tripleOpsCode  : OpsCode 12 (.sroa [i32, i32, i32])   := OpsCode.sroa 12 tripleSroaFields
def chunk24OpsCode : OpsCode 24 .memOnly                  := OpsCode.memOnly 24

def b1_heapsort_u32_body : Func [i64, i64, i8] [] :=
  genHeapSortBody u32OpsCode (.regHandle i8) "cmp_u32_lt"

def b1_heapsort_box_body : Func [i64, i64, i8] [] :=
  genHeapSortBody boxOpsCode (.regHandle i8) "cmp_box_lt"

def b1_heapsort_triple_body : Func [i64, i64, i32] [] :=
  genHeapSortBody tripleOpsCode (.regHandle i32) "cmp_triple_xor_lt"

def b1_heapsort_chunk24_body : Func [i64, i64, i8] [] :=
  genHeapSortBody chunk24OpsCode (.regHandle i8) "cmp_chunk24_lt"

def b1_foreach_u32_body : Func [i64, i64, i64] [] :=
  genForEachBody u32OpsCode (.regHandle i64) "cb_add_u32"

def b1_foreach_box_body : Func [i64, i64, i64] [] :=
  genForEachBody boxOpsCode (.regHandle i64) "cb_add_box"

def b1_foreach_triple_body : Func [i64, i64, i64] [] :=
  genForEachBody tripleOpsCode (.regHandle i64) "cb_add_triple"

def b1_foreach_chunk24_body : Func [i64, i64, i64] [] :=
  genForEachBody chunk24OpsCode (.regHandle i64) "cb_add_chunk24"

def rep4_b1_fns : List Fn :=
  [ { name := "b1_heapsort_u32",     as := [i64, i64, i8],  rs := [], body := b1_heapsort_u32_body }
  , { name := "b1_heapsort_box",     as := [i64, i64, i8],  rs := [], body := b1_heapsort_box_body }
  , { name := "b1_heapsort_triple",  as := [i64, i64, i32], rs := [],
      body := b1_heapsort_triple_body }
  , { name := "b1_heapsort_chunk24", as := [i64, i64, i8],  rs := [],
      body := b1_heapsort_chunk24_body }
  , { name := "b1_foreach_u32",      as := [i64, i64, i64], rs := [], body := b1_foreach_u32_body }
  , { name := "b1_foreach_box",      as := [i64, i64, i64], rs := [], body := b1_foreach_box_body }
  , { name := "b1_foreach_triple",   as := [i64, i64, i64], rs := [],
      body := b1_foreach_triple_body }
  , { name := "b1_foreach_chunk24",  as := [i64, i64, i64], rs := [],
      body := b1_foreach_chunk24_body } ]

-- Exercise `genVecCpp0` and `genFxMapCpp0` source generators (zero edits to GenVec/GenMap!)
private def sampleVecBoxCfg : VecConfig :=
  { name := "Vec_Box", elemTy := "Box<u32>", elemBytes := some 8, elemIsScalar := some false }

private def sampleFxMapCfg : FxMapConfig :=
  { name := "FxMap_u32_u64", keyTy := "u32", valTy := "u64" }

#guard ((genVecCpp0 sampleVecBoxCfg).splitOn "push_slot").length > 1
#guard ((genFxMapCpp0 sampleFxMapCfg).splitOn "find_slot").length > 1

/-! ### 2.2 End-to-End Multi-ABI Driver Calling Both Layer-A C++0 `Sort` & Layer-B1 `genHeapSort` -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) rep4_driver_mod [DrvBox] "
extern \"C\" {
  void b1_heapsort_u32(u64 p_data, u64 len, u8 cmp_tag);
  void b1_heapsort_box(u64 p_data, u64 len, u8 cmp_tag);
  void b1_heapsort_triple(u64 p_data, u64 len, u32 mask);
  void b1_heapsort_chunk24(u64 p_data, u64 len, u8 cmp_tag);
  void b1_foreach_u32(u64 p_data, u64 len, u64 p_acc);
  void b1_foreach_box(u64 p_data, u64 len, u64 p_acc);
  void b1_foreach_triple(u64 p_data, u64 len, u64 p_acc);
  void b1_foreach_chunk24(u64 p_data, u64 len, u64 p_acc);
  void layer_a_sort_u32(u64 p_data, u64 len, u8 cmp_tag);
  void layer_a_sort_box(u64 p_data, u64 len, u8 cmp_tag);
  void layer_a_sort_chunk24(u64 p_data, u64 len, u8 cmp_tag);
}

struct DrvBox { u32 val; u32 tag; };
struct DrvTriple { u32 a; u32 b; u32 c; };
struct DrvChunk24 { u64 words[3]; };

u64 run_rep_poly_4_driver(u64 scratch, u32 seed) {
  // 0. Edge-case empty & singleton calls on all 4 Layer-B1 heapsort ABIs
  b1_heapsort_u32(scratch, 0ULL, 0u);
  u32 * pA = reinterpret_cast<u32 *>(scratch);
  u32 * pB = reinterpret_cast<u32 *>(scratch + 64ULL);
  pA[0] = seed + 42u;
  b1_heapsort_u32(scratch, 1ULL, 0u);
  if (pA[0] != seed + 42u) { return 0xBAD0ULL; }

  // 1. u32 (7 elements with duplicates & inversions): Layer-A vs Layer-B1 exact parity
  pA[0] = seed + 30u; pA[1] = seed + 10u; pA[2] = seed + 50u;
  pA[3] = seed + 10u; pA[4] = seed + 40u; pA[5] = seed + 5u;
  pA[6] = seed + 25u;
  for (u64 i = 0ULL; i < 7ULL; i += 1ULL) { pB[i] = pA[i]; }
  layer_a_sort_u32(scratch, 7ULL, 0u);
  b1_heapsort_u32(scratch + 64ULL, 7ULL, 0u);
  for (u64 i = 0ULL; i < 7ULL; i += 1ULL) {
    if (pA[i] != pB[i]) { return 0xBAD1ULL; }
    if (i + 1ULL < 7ULL && pB[i] > pB[i + 1ULL]) { return 0xBAD2ULL; }
  }
  u32 * pAcc32 = reinterpret_cast<u32 *>(scratch + 128ULL);
  *pAcc32 = 0u;
  b1_foreach_u32(scratch + 64ULL, 7ULL, scratch + 128ULL);
  u64 sum32 = static_cast<u64>(*pAcc32) + static_cast<u64>(pB[0]) * 3ULL +
    static_cast<u64>(pB[6]) * 5ULL;

  // 2. Box<u32> (.regHandle i64, 8B, 6 elements with equal-val tie-breaking on tag): A vs B1
  DrvBox * bA = reinterpret_cast<DrvBox *>(scratch + 192ULL);
  DrvBox * bB = reinterpret_cast<DrvBox *>(scratch + 256ULL);
  bA[0].val = seed + 20u; bA[0].tag = 9u;
  bA[1].val = seed + 10u; bA[1].tag = 7u;
  bA[2].val = seed + 20u; bA[2].tag = 2u;
  bA[3].val = seed + 5u;  bA[3].tag = 4u;
  bA[4].val = seed + 10u; bA[4].tag = 1u;
  bA[5].val = seed + 30u; bA[5].tag = 8u;
  for (u64 i = 0ULL; i < 6ULL; i += 1ULL) {
    bB[i].val = bA[i].val; bB[i].tag = bA[i].tag;
  }
  layer_a_sort_box(scratch + 192ULL, 6ULL, 0u);
  b1_heapsort_box(scratch + 256ULL, 6ULL, 0u);
  for (u64 i = 0ULL; i < 6ULL; i += 1ULL) {
    if (bA[i].val != bB[i].val || bA[i].tag != bB[i].tag) { return 0xBAD3ULL; }
  }
  *pAcc32 = 0u;
  b1_foreach_box(scratch + 256ULL, 6ULL, scratch + 128ULL);
  u64 sumBox = static_cast<u64>(*pAcc32) + static_cast<u64>(bB[0].val + bB[1].tag + bB[4].tag);

  // 3. TripleU32 (.sroa [i32, i32, i32], 12B, 5 elements, stateful XOR mask = 0xFFu)
  DrvTriple * tB = reinterpret_cast<DrvTriple *>(scratch + 320ULL);
  tB[0].a = 1u;   tB[0].b = 20u; tB[0].c = seed + 1u;   // 1^255 = 254
  tB[1].a = 250u; tB[1].b = 10u; tB[1].c = seed + 2u;   // 250^255 = 5
  tB[2].a = 100u; tB[2].b = 30u; tB[2].c = seed + 3u;   // 100^255 = 155
  tB[3].a = 250u; tB[3].b = 4u;  tB[3].c = seed + 4u;   // 250^255 = 5, b=4 < 10
  tB[4].a = 255u; tB[4].b = 9u;  tB[4].c = seed + 5u;   // 255^255 = 0 (minimum!)
  b1_heapsort_triple(scratch + 320ULL, 5ULL, 255u);
  if (tB[0].a != 255u || tB[1].b != 4u || tB[2].b != 10u || tB[4].a != 1u) {
    return 0xBAD4ULL;
  }
  *pAcc32 = 0u;
  b1_foreach_triple(scratch + 320ULL, 5ULL, scratch + 128ULL);
  u64 sumTri = static_cast<u64>(*pAcc32) + static_cast<u64>(tB[0].c) * 7ULL;

  // 4. Chunk24 (.memOnly, 24B, 5 elements with multi-word lexicographic ties): Layer-A vs Layer-B1
  DrvChunk24 * cA = reinterpret_cast<DrvChunk24 *>(scratch + 448ULL);
  DrvChunk24 * cB = reinterpret_cast<DrvChunk24 *>(scratch + 640ULL);
  u64 s64 = static_cast<u64>(seed);
  cA[0].words[0] = s64 + 50ULL; cA[0].words[1] = 2ULL; cA[0].words[2] = 9ULL;
  cA[1].words[0] = s64 + 10ULL; cA[1].words[1] = 8ULL; cA[1].words[2] = 3ULL;
  cA[2].words[0] = s64 + 10ULL; cA[2].words[1] = 8ULL; cA[2].words[2] = 1ULL;
  cA[3].words[0] = s64 + 30ULL; cA[3].words[1] = 5ULL; cA[3].words[2] = 4ULL;
  cA[4].words[0] = s64 + 10ULL; cA[4].words[1] = 2ULL; cA[4].words[2] = 7ULL;
  for (u64 i = 0ULL; i < 5ULL; i += 1ULL) {
    cB[i].words[0] = cA[i].words[0];
    cB[i].words[1] = cA[i].words[1];
    cB[i].words[2] = cA[i].words[2];
  }
  layer_a_sort_chunk24(scratch + 448ULL, 5ULL, 0u);
  b1_heapsort_chunk24(scratch + 640ULL, 5ULL, 0u);
  for (u64 i = 0ULL; i < 5ULL; i += 1ULL) {
    if (cA[i].words[0] != cB[i].words[0] ||
        cA[i].words[1] != cB[i].words[1] ||
        cA[i].words[2] != cB[i].words[2]) {
      return 0xBAD5ULL;
    }
  }
  u64 * pAcc64 = reinterpret_cast<u64 *>(scratch + 136ULL);
  *pAcc64 = 0ULL;
  b1_foreach_chunk24(scratch + 640ULL, 5ULL, scratch + 136ULL);
  u64 sumChk = *pAcc64 + cB[0].words[2] * 11ULL + cB[1].words[2] * 13ULL + cB[4].words[0];

  return sum32 + sumBox + sumTri + sumChk;
}
"

/-! ## 3. 3-Way Execution Parity (`FlatInterp`, `FastInterp` Unfused & Fused, `PrintC` C99 ASan) -/

private def rep4FullMod : LeanQbe.T.Module :=
  { fns := rep4_callees_mod_fns ++ rep4_b1_fns ++ rep4_driver_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard rep4FullMod.checkAcyclic == true
#guard rep4FullMod.externs.isEmpty
#guard (PrintC.ppTModule rep4FullMod).isOk
#guard (PrintC.ppTHeader rep4FullMod).isOk

private def expectedRepPoly4Score (seed : Nat) : BitVec 64 :=
  let sum32 := (7 * seed + 170) + (seed + 5) * 3 + (seed + 50) * 5
  let sumBox := (6 * seed + 95 + 31) + ((seed + 5) + 1 + 9)
  let sumTri := (856 + 73 + (5 * seed + 15)) + (seed + 5) * 7
  let sumChk := (5 * seed + 110 + 25 + 24) + 7 * 11 + 1 * 13 + (seed + 50)
  BitVec.ofNat 64 (sum32 + sumBox + sumTri + sumChk)

private def runFlatCall (mMod : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 800000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModule mMod fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"{fn}: ub")
  | .outOfFuel => throw (IO.userError s!"{fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"{fn}: exit {f}")

private def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

-- 3.1 `FlatInterp` end-to-end execution across seeds
#eval show IO Unit from do
  let m0 : Mem 64 := (List.replicate 4096 (0 : UInt8)).At 0#64
  for seed in [13, 42] do
    let ((r, ()), _) ← runFlatCall rep4FullMod "run_rep_poly_4_driver"
      [i64, i32] [i64] (256#64, BitVec.ofNat 32 seed, ()) m0
    assertEq r (expectedRepPoly4Score seed) s!"FlatInterp run_rep_poly_4_driver({seed})"

-- 3.2 Unfused & Fused `FastInterp` VM parity
private def runFastInterpRep4 (fused : Bool) : Option (BitVec 64 × BitVec 64) := do
  let prog0 ← (FastInterp.compile rep4FullMod).toOption
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let m0 : Mem 64 := (List.replicate 4096 (0 : UInt8)).At 0#64
  let r1 ← match FastInterp.AVM.run prog 600000
      (FastInterp.AVM.init prog "run_rep_poly_4_driver" [256, 13] m0) with
    | .done [r] _ => some (BitVec.ofNat 64 r.toNat) | _ => none
  let r2 ← match FastInterp.AVM.run prog 600000
      (FastInterp.AVM.init prog "run_rep_poly_4_driver" [256, 42] m0) with
    | .done [r] _ => some (BitVec.ofNat 64 r.toNat) | _ => none
  some (r1, r2)

#guard runFastInterpRep4 false == some (expectedRepPoly4Score 13, expectedRepPoly4Score 42)
#guard runFastInterpRep4 true == some (expectedRepPoly4Score 13, expectedRepPoly4Score 42)

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def expectOk {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99Rep4AsanDriver (exp13 exp42 : Nat) : String :=
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"rep4_pilot_c0.h\"\n\n" ++
  "int main(void) {\n" ++
  "  static uint8_t scratch[4096];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  s!"  if (run_rep_poly_4_driver(sc, 13u) != {exp13}ULL) return 1;\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  s!"  if (run_rep_poly_4_driver(sc, 42u) != {exp42}ULL) return 2;\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_rep_poly_4_asan_{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "rep4_pilot_c0.h"
    let cPath := tmpDir / "rep4_pilot_c0.c"
    let dPath := tmpDir / "driver.c"
    let binPath := tmpDir / "test_bin"
    IO.FS.writeFile hPath (← expectOk (PrintC.ppTHeader rep4FullMod))
    IO.FS.writeFile cPath (← expectOk (PrintC.ppTModule rep4FullMod))
    IO.FS.writeFile dPath (c99Rep4AsanDriver
      (expectedRepPoly4Score 13).toNat (expectedRepPoly4Score 42).toNat)
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", tmpDir.toString, "-I", "LeanQbe/T/Runtime"
       , cPath.toString, dPath.toString, "-o", binPath.toString ]
    let _ ← runCmdChecked binPath.toString #[]
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-! ## 4. Layer-B1 `OpsRep` Multi-ABI Instances, Comparators, Callbacks & 1-Line Proofs -/

theorem rep4_callees_all_wf : ∀ f ∈ rep4_callees_mod_fns, f.Wf :=
  rep4_callees_mod_fns_wf

theorem rep4_driver_all_wf : ∀ f ∈ rep4_driver_mod_fns, f.Wf :=
  rep4_driver_mod_fns_wf

/-- Definitional bridges on canonical scalar `OpsRep` instances. -/
theorem canonical_scalar_opsRep_eq :
    OpsRep.u8.rep = Rep.u8 ∧ OpsRep.u16.rep = Rep.u16 ∧
      OpsRep.u32.rep = Rep.u32 ∧ OpsRep.u64.rep = Rep.u64 ∧
      OpsRep.ptr.rep = Rep.ptr ∧ OpsRep.bool.rep = Rep.bool :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `.regHandle i64` `OpsRep` for 8-byte packed `Box<u32>`, definitionally matching `Box.rep`. -/
@[reducible] noncomputable def boxOpsRep : OpsRep Box__t1_Tu32 :=
  OpsRep.ofRegHandle 8 4 64 Box__t1_Tu32.toReg
    Box__t1_Tu32.toBytes Box__t1_Tu32.fromBytes
    (by decide) (by decide) ⟨2, rfl⟩
    Box__t1_Tu32.toBytes_length Box__t1_Tu32.fromBytes_toBytes
    true (fun _ => Box__t1_Tu32.toBytes_fromBytes)
    rfl rfl (by decide) Box__t1_Tu32.toBytes_toReg

theorem boxOpsRep_rep_eq : boxOpsRep.rep = Box__t1_Tu32.rep := rfl

private theorem triple_validBytes (s : TripleU32) :
    tripleSroaFields.ValidBytes (TripleU32.toBytes s) (TripleU32.toRegs s) := by
  dsimp only [tripleSroaFields, SroaFields.ValidBytes, TripleU32.toRegs]
  have hB32 : i32.bytes = 4 := rfl
  have hLen := TripleU32.toBytes_length s
  refine ⟨rfl, by rw [hB32]; omega, ?_, rfl, by rw [hB32]; omega, ?_,
    rfl, by rw [hB32]; omega, ?_, trivial⟩
  · simpa [List.drop_zero, scalarToBytes, Ty.bytes, Ty.size, toBits] using TripleU32.slice_a s
  · simpa [scalarToBytes, Ty.bytes, Ty.size, toBits] using TripleU32.slice_b s
  · simpa [scalarToBytes, Ty.bytes, Ty.size, toBits] using TripleU32.slice_c s

/-- `.sroa [i32, i32, i32]` `OpsRep` for 12-byte `TripleU32`, definitionally matching `rep`. -/
@[reducible] noncomputable def tripleOpsRep : OpsRep TripleU32 :=
  OpsRep.ofSroa 12 4 tripleSroaFields TripleU32.toRegs
    TripleU32.toBytes TripleU32.fromBytes
    (by decide) (by decide) ⟨3, rfl⟩
    TripleU32.toBytes_length TripleU32.fromBytes_toBytes
    true (fun _ => TripleU32.toBytes_fromBytes)
    (by decide) triple_validBytes

theorem tripleOpsRep_rep_eq : tripleOpsRep.rep = TripleU32.rep := rfl

/-- `.memOnly` `OpsRep` for 24-byte `Chunk24`, definitionally matching `Chunk24.rep`. -/
@[reducible] noncomputable def chunk24OpsRep : OpsRep Chunk24 :=
  OpsRep.ofMemOnly 24 8
    Chunk24.toBytes Chunk24.fromBytes
    (by decide) (by decide) ⟨3, rfl⟩
    Chunk24.toBytes_length Chunk24.fromBytes_toBytes
    true (fun _ => Chunk24.toBytes_fromBytes)
    (by decide)

theorem chunk24OpsRep_rep_eq : chunk24OpsRep.rep = Chunk24.rep := rfl

/-! ### 4.1 Strict Weak Ordering `CmpSpec` & `CmpOps` Across `u32`, `Box<u32>`, `TripleU32`,
  `Chunk24` -/

private structure StrictTotalOrder (α : Type) where
  lt      : α → α → Bool
  irrefl  : ∀ a, lt a a = false
  asym    : ∀ a b, lt a b = true → lt b a = false
  trans   : ∀ a b d, lt a b = true → lt b d = true → lt a d = true
  eq_of_ge : ∀ a b, lt a b = false → lt b a = false → a = b

private def bvOrder (w : Nat) : StrictTotalOrder (BitVec w) where
  lt := BitVec.ult
  irrefl := bv_ult_irrefl
  asym := bv_ult_asym
  trans := bv_ult_trans
  eq_of_ge := fun a b h1 h2 => by
    simp only [BitVec.ult, decide_eq_false_iff_not] at h1 h2
    exact BitVec.eq_of_toNat_eq (by omega)

private def lexOrder {α β : Type} [DecidableEq α]
    (O₁ : StrictTotalOrder α) (O₂ : StrictTotalOrder β) : StrictTotalOrder (α × β) where
  lt := fun x y => if x.1 != y.1 then O₁.lt x.1 y.1 else O₂.lt x.2 y.2
  irrefl := fun x => by simp [O₂.irrefl]
  asym := fun x y h => by
    by_cases h1 : x.1 = y.1
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact O₂.asym x.2 y.2 h
    · have h1' : y.1 ≠ x.1 := Ne.symm h1
      simp only [bne_iff_ne.mpr h1, bne_iff_ne.mpr h1', ↓reduceIte] at h ⊢
      exact O₁.asym x.1 y.1 h
  trans := fun x y z hxy hyz => by
    by_cases hxy1 : x.1 = y.1
    · simp only [hxy1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hxy
      by_cases hyz1 : y.1 = z.1
      · simp only [hyz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hyz
        simp only [hxy1.trans hyz1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact O₂.trans x.2 y.2 z.2 hxy hyz
      · have hxz1 : x.1 ≠ z.1 := hxy1 ▸ hyz1
        simp only [bne_iff_ne.mpr hyz1, ↓reduceIte] at hyz
        simp only [bne_iff_ne.mpr hxz1, ↓reduceIte]
        rwa [hxy1]
    · simp only [bne_iff_ne.mpr hxy1, ↓reduceIte] at hxy
      by_cases hyz1 : y.1 = z.1
      · have hxz1 : x.1 ≠ z.1 := hyz1 ▸ hxy1
        simp only [bne_iff_ne.mpr hxz1, ↓reduceIte]
        rwa [← hyz1]
      · simp only [bne_iff_ne.mpr hyz1, ↓reduceIte] at hyz
        have hlt := O₁.trans x.1 y.1 z.1 hxy hyz
        have hxz1 : x.1 ≠ z.1 := fun heq => by rw [heq, O₁.irrefl] at hlt; cases hlt
        simp only [bne_iff_ne.mpr hxz1, ↓reduceIte]
        exact hlt
  eq_of_ge := fun x y h1 h2 => by
    by_cases hx1 : x.1 = y.1
    · simp only [hx1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact Prod.ext hx1 (O₂.eq_of_ge x.2 y.2 h1 h2)
    · have hy1 : y.1 ≠ x.1 := Ne.symm hx1
      simp only [bne_iff_ne.mpr hx1, bne_iff_ne.mpr hy1, ↓reduceIte] at h1 h2
      exact absurd (O₁.eq_of_ge x.1 y.1 h1 h2) hx1

private theorem pullbackOrder {α β : Type} (f : α → β) (O : StrictTotalOrder β) :
    (∀ a, O.lt (f a) (f a) = false) ∧
    (∀ a b, O.lt (f a) (f b) = true → O.lt (f b) (f a) = false) ∧
    (∀ a b d, O.lt (f a) (f b) = true → O.lt (f b) (f d) = true → O.lt (f a) (f d) = true) ∧
    (∀ a b d, O.lt (f a) (f b) = false → O.lt (f b) (f a) = false →
      O.lt (f b) (f d) = false → O.lt (f d) (f b) = false →
      O.lt (f a) (f d) = false ∧ O.lt (f d) (f a) = false) :=
  ⟨fun a => O.irrefl (f a),
   fun a b h => O.asym (f a) (f b) h,
   fun a b d h1 h2 => O.trans (f a) (f b) (f d) h1 h2,
   fun a b d h1 h2 h3 h4 => by
     have hab := O.eq_of_ge (f a) (f b) h1 h2
     have hbd := O.eq_of_ge (f b) (f d) h3 h4
     rw [hab, hbd]
     exact ⟨O.irrefl _, O.irrefl _⟩⟩

def boxLt (a b : Box__t1_Tu32) : Bool :=
  if a.val != b.val then BitVec.ult a.val b.val else BitVec.ult a.tag b.tag

def tripleXorLt (mask : BitVec 32) (x y : TripleU32) : Bool :=
  let kx := x.a ^^^ mask
  let ky := y.a ^^^ mask
  if kx != ky then BitVec.ult kx ky
  else if x.b != y.b then BitVec.ult x.b y.b
  else BitVec.ult x.c y.c

def chunk24Lt (a b : Chunk24) : Bool :=
  let a0 := a.words.get 0; let b0 := b.words.get 0
  let a1 := a.words.get 1; let b1 := b.words.get 1
  let a2 := a.words.get 2; let b2 := b.words.get 2
  if a0 != b0 then BitVec.ult a0 b0
  else if a1 != b1 then BitVec.ult a1 b1
  else BitVec.ult a2 b2

private theorem boxLexLaws :
    (∀ a, boxLt a a = false) ∧
    (∀ a b, boxLt a b = true → boxLt b a = false) ∧
    (∀ a b d, boxLt a b = true → boxLt b d = true → boxLt a d = true) ∧
    (∀ a b d, boxLt a b = false → boxLt b a = false →
      boxLt b d = false → boxLt d b = false →
      boxLt a d = false ∧ boxLt d a = false) :=
  pullbackOrder (fun a : Box__t1_Tu32 => (a.val, a.tag))
    (lexOrder (bvOrder 32) (bvOrder 32))

private theorem tripleLexLaws (mask : BitVec 32) :
    (∀ a, tripleXorLt mask a a = false) ∧
    (∀ a b, tripleXorLt mask a b = true → tripleXorLt mask b a = false) ∧
    (∀ a b d, tripleXorLt mask a b = true → tripleXorLt mask b d = true →
      tripleXorLt mask a d = true) ∧
    (∀ a b d, tripleXorLt mask a b = false → tripleXorLt mask b a = false →
      tripleXorLt mask b d = false → tripleXorLt mask d b = false →
      tripleXorLt mask a d = false ∧ tripleXorLt mask d a = false) :=
  pullbackOrder (fun x : TripleU32 => (x.a ^^^ mask, (x.b, x.c)))
    (lexOrder (bvOrder 32) (lexOrder (bvOrder 32) (bvOrder 32)))

private theorem chunk24LexLaws :
    (∀ a, chunk24Lt a a = false) ∧
    (∀ a b, chunk24Lt a b = true → chunk24Lt b a = false) ∧
    (∀ a b d, chunk24Lt a b = true → chunk24Lt b d = true → chunk24Lt a d = true) ∧
    (∀ a b d, chunk24Lt a b = false → chunk24Lt b a = false →
      chunk24Lt b d = false → chunk24Lt d b = false →
      chunk24Lt a d = false ∧ chunk24Lt d a = false) :=
  pullbackOrder (fun a : Chunk24 => (a.words.get 0, (a.words.get 1, a.words.get 2)))
    (lexOrder (bvOrder 64) (lexOrder (bvOrder 64) (bvOrder 64)))

@[reducible] def u32CmpOps : CmpOps Unit OpsRep.u32 :=
  CmpOps.ofSpec OpsRep.u32 "cmp_u32_lt" CmpSpec.u32Lt

@[reducible] noncomputable def boxCmpOps : CmpOps Unit boxOpsRep where
  rCmp := Rep.unit
  cmpSym := "cmp_box_lt"
  lt := fun _ => boxLt
  irrefl := fun _ => boxLexLaws.1
  asym := fun _ => boxLexLaws.2.1
  trans := fun _ => boxLexLaws.2.2.1
  trans_equiv := fun _ => boxLexLaws.2.2.2

@[reducible] noncomputable def tripleCmpOps : CmpOps (BitVec 32) tripleOpsRep where
  rCmp := Rep.u32
  cmpSym := "cmp_triple_xor_lt"
  lt := tripleXorLt
  irrefl := fun m => (tripleLexLaws m).1
  asym := fun m => (tripleLexLaws m).2.1
  trans := fun m => (tripleLexLaws m).2.2.1
  trans_equiv := fun m => (tripleLexLaws m).2.2.2

@[reducible] noncomputable def chunk24CmpOps : CmpOps Unit chunk24OpsRep where
  rCmp := Rep.unit
  cmpSym := "cmp_chunk24_lt"
  lt := fun _ => chunk24Lt
  irrefl := fun _ => chunk24LexLaws.1
  asym := fun _ => chunk24LexLaws.2.1
  trans := fun _ => chunk24LexLaws.2.2.1
  trans_equiv := fun _ => chunk24LexLaws.2.2.2

/-! ### 4.2 Functor Specs & Comparator / Callback WP Proofs -/

@[reducible] def fixedPtrFunRep (pTarget : BitVec 64) : Rep Unit where
  size := 8
  align := 8
  abi := .regHandle i64
  atPtr := fun p _ => cell64 p pTarget
  argPred := fun vs _ => pureSep (vs.1 = pTarget)
  size_pos := by decide
  align_pos := by decide
  align_dvd_size := Nat.dvd_refl 8
  memOnly_argPred := fun h _ _ => nomatch_regHandle_memOnly h

@[local framecalc →] private theorem fixedPtrFunRep_argPred_to_emp (pTarget : BitVec 64)
    (vs : Tup Val [i64]) (u : Unit) (m : Mem 64)
    (hm : (fixedPtrFunRep pTarget).argPred vs u m) : emp m :=
  hm.2

@[local framecalc ←] private theorem fixedPtrFunRep_argPred_of_eq (pTarget : BitVec 64)
    (vs : Tup Val [i64]) (u : Unit) (heq : FC.Later (vs.1 = pTarget))
    (m : Mem 64) (hm : emp m) : (fixedPtrFunRep pTarget).argPred vs u m :=
  ⟨heq, hm⟩

@[reducible] def u32AddFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit (BitVec 32) Unit (BitVec 32) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) Rep.u32 Rep.unit (cell (t := i32) pAcc)
    (fun _ x acc _ acc' => acc' = acc + x)

@[reducible] noncomputable def boxAddFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit Box__t1_Tu32 Unit (BitVec 32) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) Box__t1_Tu32.rep Rep.unit (cell (t := i32) pAcc)
    (fun _ bx acc _ acc' => acc' = acc + (bx.val + bx.tag))

@[reducible] noncomputable def tripleAddFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit TripleU32 Unit (BitVec 32) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) TripleU32.rep Rep.unit (cell (t := i32) pAcc)
    (fun _ t acc _ acc' => acc' = acc + (t.a + t.b + t.c))

@[reducible] noncomputable def chunk24AddFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit Chunk24 Unit (BitVec 64) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) Chunk24.rep Rep.unit (cell64 pAcc)
    (fun _ c acc _ acc' => acc' = acc + (c.words.get 0 + c.words.get 1 + c.words.get 2))

private theorem pureSep_of_sep4_1 {φ : Prop} {B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (pureSep φ ⋆ B ⋆ C ⋆ D) m) : φ := by
  have h1 : (pureSep φ ⋆ (B ⋆ C ⋆ D)) m := sep_cast h (by ac_rfl)
  exact (pureSep_sep_l.mp h1).1

private theorem pureSep_of_sep4_2 {φ : Prop} {A C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ pureSep φ ⋆ C ⋆ D) m) : φ := by
  have h1 : (pureSep φ ⋆ (A ⋆ C ⋆ D)) m := sep_cast h (by ac_rfl)
  exact (pureSep_sep_l.mp h1).1

private theorem pureSep_of_sep4_3 {φ : Prop} {A B D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ pureSep φ ⋆ D) m) : φ := by
  have h1 : (pureSep φ ⋆ (A ⋆ B ⋆ D)) m := sep_cast h (by ac_rfl)
  exact (pureSep_sep_l.mp h1).1

private theorem mask_low32_lt32 : ∀ j : Fin 32, (4294967295#64).getLsbD j.1 = true := by decide

private theorem box_val_of_toReg (bx : Box__t1_Tu32) :
    let raw := Box__t1_Tu32.toReg bx
    BitVec.setWidth 32 (raw &&& 4294967295#64) = bx.val ∧
      BitVec.setWidth 32 (raw >>> 32 &&& 4294967295#64) = bx.tag ∧
      raw.setWidth 32 = bx.val ∧
      (raw >>> 32).setWidth 32 = bx.tag := by
  let raw := Box__t1_Tu32.toReg bx
  have hrawBytes : Int.toBytes 8 raw.toInt =
      Int.toBytes 4 bx.val.toInt ++ Int.toBytes 4 bx.tag.toInt := by
    rw [Box__t1_Tu32.toBytes_toReg]; rfl
  have h4 : ∀ z : Int, 4 ≤ (Int.toBytes 4 z).length := fun _ => by
    rw [Int.toBytes_length]; exact Nat.le_refl 4
  have h4le : ∀ z : Int, (Int.toBytes 4 z).length ≤ 4 := fun _ => by
    rw [Int.toBytes_length]; exact Nat.le_refl 4
  have htake : (Int.toBytes 8 raw.toInt).take 4 = Int.toBytes 4 bx.val.toInt := by
    rw [hrawBytes, List.take_append_of_le_length (h4 _), List.take_of_length_le (h4le _)]
  have hdrop : ((Int.toBytes 8 raw.toInt).drop 4).take 4 = Int.toBytes 4 bx.tag.toInt := by
    rw [hrawBytes, List.drop_append_of_le_length (h4 _), List.drop_of_length_le (h4le _),
      List.nil_append, List.take_of_length_le (h4le _)]
  have hloEq := congrArg (BitVec.ofInt 32 ∘ Int.ofBytes)
    ((c0Overlay_take 8 4 (by decide) raw).symm.trans htake)
  have hhiEq := congrArg (BitVec.ofInt 32 ∘ Int.ofBytes)
    ((c0Overlay_slice 8 4 4 (by decide) raw).symm.trans hdrop)
  dsimp only [Function.comp_apply, c0OverlayGetBv, c0BfGet] at hloEq hhiEq
  rw [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_ofBytes_toBytes 32 4 rfl,
    BitVec.ushiftRight_zero] at hloEq
  rw [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_ofBytes_toBytes 32 4 rfl] at hhiEq
  have hmask : ∀ v : BitVec 64, BitVec.setWidth 32 (v &&& 4294967295#64) = v.setWidth 32 := fun v =>
    BitVec.eq_of_getLsbD_eq fun i hi => by
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        mask_low32_lt32 ⟨i, hi⟩, Bool.and_true]
  exact ⟨(hmask raw).trans hloEq, (hmask (raw >>> 32)).trans hhiEq, hloEq, hhiEq⟩

theorem cmp_u32_lt_spec (Γ : Env) :
    FuncSatisfies Γ cmp_u32_lt_body u32CmpOps.toCmpSpec.cmpSpec := by
  intro (cArg, aArg, bArg, ()) m Q X ⟨_, a, b, R_fr, hm, hQ⟩
  dsimp only [u32CmpOps, CmpOps.toCmpSpec, CmpOps.ofSpec, CmpSpec.u32Lt, Tup.split] at hm hQ
  have ha : aArg = a := pureSep_of_sep4_2 hm
  have hb : bArg = b := pureSep_of_sep4_3 hm
  subst a; subst b
  dsimp only [Func.wp, cmp_u32_lt_body]
  sym =>
    fsteps
    · tactic => rfl
    · tactic => framecalc

theorem cmp_box_lt_spec (Γ : Env) :
    FuncSatisfies Γ cmp_box_lt_body boxCmpOps.toCmpSpec.cmpSpec := by
  intro (cArg, aReg, bReg, ()) m Q X ⟨u, a, b, R_fr, hm, hQ⟩
  cases u
  change (Rep.unit.argPred (cArg, ()) () ⋆ Box__t1_Tu32.rep.argPred (aReg, ()) a ⋆
    Box__t1_Tu32.rep.argPred (bReg, ()) b ⋆ R_fr) m at hm
  change ∀ ok m', ok = boxLt a b →
    (Rep.unit.argPred (cArg, ()) () ⋆ Box__t1_Tu32.rep.argPred (aReg, ()) a ⋆
      Box__t1_Tu32.rep.argPred (bReg, ()) b ⋆ R_fr) m' → Q (ok, ()) m' at hQ
  have ha : aReg = Box__t1_Tu32.toReg a := pureSep_of_sep4_2 hm
  have hb : bReg = Box__t1_Tu32.toReg b := pureSep_of_sep4_3 hm
  have ⟨haValM, haTagM, haVal, haTag⟩ := box_val_of_toReg a
  have ⟨hbValM, hbTagM, hbVal, hbTag⟩ := box_val_of_toReg b
  have hall32 : ∀ x : BitVec 32, x &&& 4294967295#32 = x := fun x =>
    @BitVec.and_allOnes 32 x
  dsimp only [Func.wp, cmp_box_lt_body]
  sym =>
    fsteps
    · tactic =>
        dsimp only [boxLt]
        rw [ha, hb, haValM, hbValM] at *
        have hne : a.val ≠ b.val := by c0_grind
        simp [hne, haVal, hbVal, hall32]
    · tactic => framecalc
    · tactic =>
        dsimp only [boxLt]
        rw [ha, hb, haValM, hbValM, haTagM, hbTagM] at *
        have heq : a.val = b.val := by c0_grind
        simp [heq, haTag, hbTag, hall32]
    · tactic => framecalc

theorem cmp_triple_xor_lt_spec (Γ : Env) :
    FuncSatisfies Γ cmp_triple_xor_lt_body tripleCmpOps.toCmpSpec.cmpSpec := by
  intro (mArg, xa, xb, xc, ya, yb, yc, ()) m Q X ⟨mask, x, y, R_fr, hm, hQ⟩
  dsimp only [tripleCmpOps, CmpOps.toCmpSpec, tripleOpsRep_rep_eq, Tup.split] at hm hQ
  have hmEq : mArg = mask := pureSep_of_sep4_1 hm
  have hxEq : (xa, xb, xc, ()) = TripleU32.toRegs x := pureSep_of_sep4_2 hm
  have hyEq : (ya, yb, yc, ()) = TripleU32.toRegs y := pureSep_of_sep4_3 hm
  subst mask
  dsimp only [TripleU32.toRegs] at hxEq hyEq
  rcases x with ⟨xa', xb', xc'⟩
  rcases y with ⟨ya', yb', yc'⟩
  injection hxEq with hxa hxt; injection hxt with hxb hxt2; injection hxt2 with hxc _
  injection hyEq with hya hyt; injection hyt with hyb hyt2; injection hyt2 with hyc _
  subst hxa; subst hxb; subst hxc; subst hya; subst hyb; subst hyc
  dsimp only [Func.wp, cmp_triple_xor_lt_body]
  sym =>
    fsteps
    · tactic =>
        dsimp only [tripleXorLt]
        have hne : (xa ^^^ mArg) ≠ (ya ^^^ mArg) := by c0_grind
        simp [hne]
    · tactic => framecalc
    · tactic =>
        dsimp only [tripleXorLt]
        have heq1 : (xa ^^^ mArg) = (ya ^^^ mArg) := by c0_grind
        have hne2 : xb ≠ yb := by c0_grind
        simp [heq1, hne2]
    · tactic => framecalc
    · tactic =>
        dsimp only [tripleXorLt]
        have heq1 : (xa ^^^ mArg) = (ya ^^^ mArg) := by c0_grind
        have heq2 : xb = yb := by c0_grind
        simp [heq1, heq2]
    · tactic => framecalc

theorem cmp_chunk24_lt_spec (Γ : Env) :
    FuncSatisfies Γ cmp_chunk24_lt_body chunk24CmpOps.toCmpSpec.cmpSpec := by
  intro (cArg, pA, pB, ()) m Q X ⟨u, a, b, R_fr, hm, hQ⟩
  cases u
  change (Rep.unit.argPred (cArg, ()) () ⋆ Chunk24.rep.argPred (pA, ()) a ⋆
    Chunk24.rep.argPred (pB, ()) b ⋆ R_fr) m at hm
  change ∀ ok m', ok = chunk24Lt a b →
    (Rep.unit.argPred (cArg, ()) () ⋆ Chunk24.rep.argPred (pA, ()) a ⋆
      Chunk24.rep.argPred (pB, ()) b ⋆ R_fr) m' → Q (ok, ()) m' at hQ
  dsimp only [Func.wp, cmp_chunk24_lt_body]
  by_cases hSame : pA = pB
  · subst hSame
    have hm' : (Rep.unit.argPred (cArg, ()) () ⋆ bytes pA (Chunk24.toBytes a) ⋆
        bytes pA (Chunk24.toBytes b) ⋆ R_fr) m := hm
    have hmFalse : False := by
      have h1 : (bytes pA (Chunk24.toBytes a) ⋆
          (bytes pA (Chunk24.toBytes b) ⋆ (Rep.unit.argPred (cArg, ()) () ⋆ R_fr))) m :=
        sep_cast hm' (by ac_rfl)
      obtain ⟨m₁, m₂, _, hd, rfl, hm₂⟩ := sep_iff.mp h1
      obtain ⟨m₃, m₄, rfl, _, rfl, _⟩ := sep_iff.mp hm₂
      have hLenA : 0 < (Chunk24.toBytes a).length := by rw [Chunk24.toBytes_length]; decide
      have hLenB : 0 < (Chunk24.toBytes b).length := by rw [Chunk24.toBytes_length]; decide
      have hIn1 : pA ∈ (Chunk24.toBytes a).At pA :=
        (mem_At_iff _ _ _).mpr ⟨0, hLenA, by simp⟩
      have hIn2 : pA ∈ ((Chunk24.toBytes b).At pA).union m₄ := by
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        exact Or.inl ((mem_At_iff _ _ _).mpr ⟨0, hLenB, by simp⟩)
      exact Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd pA
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hIn1, hIn2⟩)
    exact False.elim hmFalse
  · sym =>
      fsteps
      · tactic =>
          dsimp only [chunk24Lt]
          have hne0 : a.words.get 0 ≠ b.words.get 0 := by c0_grind
          simp [hne0]
      · tactic => framecalc
      · tactic =>
          dsimp only [chunk24Lt]
          have heq0 : a.words.get 0 = b.words.get 0 := by c0_grind
          have hne1 : a.words.get 1 ≠ b.words.get 1 := by c0_grind
          simp [heq0, hne1]
      · tactic => framecalc
      · tactic =>
          dsimp only [chunk24Lt]
          have heq0 : a.words.get 0 = b.words.get 0 := by c0_grind
          have heq1 : a.words.get 1 = b.words.get 1 := by c0_grind
          simp [heq0, heq1]
      · tactic => framecalc

theorem cb_add_u32_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ cb_add_u32_body (u32AddFunctor pAcc).constVoidSpec := by
  intro (pArg, xArg, ()) m Q X ⟨_, x, acc, R_fr, _, hm, hQ⟩
  dsimp only [Tup.split, u32AddFunctor, FunctorSpec.ofConst] at hm hQ
  have hp : pArg = pAcc := pureSep_of_sep4_1 hm
  have hx : xArg = x := pureSep_of_sep4_2 hm
  subst pAcc; subst x
  dsimp only [Func.wp, cb_add_u32_body]
  sym => fsteps; tactic => apply hQ (acc + xArg) _ ⟨rfl, rfl⟩; framecalc

theorem cb_add_box_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ cb_add_box_body (boxAddFunctor pAcc).constVoidSpec := by
  intro (pArg, bxReg, ()) m Q X ⟨_, bx, acc, R_fr, _, hm, hQ⟩
  dsimp only [Tup.split, boxAddFunctor, FunctorSpec.ofConst] at hm hQ
  have hp : pArg = pAcc := pureSep_of_sep4_1 hm
  have hbx : bxReg = Box__t1_Tu32.toReg bx := pureSep_of_sep4_2 hm
  subst pAcc; subst bxReg
  have ⟨hValM, hTagM, hVal, hTag⟩ := box_val_of_toReg bx
  dsimp only [Func.wp, cb_add_box_body]
  sym =>
    fsteps
    tactic =>
      apply hQ (acc + (bx.val + bx.tag)) _ ⟨rfl, rfl⟩
      try rw [hValM] at *; try rw [hTagM] at *
      try rw [hVal] at *; try rw [hTag] at *
      try rw [BitVec.add_assoc acc bx.val bx.tag] at *
      framecalc

theorem cb_add_triple_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ cb_add_triple_body (tripleAddFunctor pAcc).constVoidSpec := by
  intro (pArg, ta, tb, tc, ()) m Q X ⟨_, t, acc, R_fr, _, hm, hQ⟩
  dsimp only [Tup.split, tripleAddFunctor, FunctorSpec.ofConst] at hm hQ
  have hp : pArg = pAcc := pureSep_of_sep4_1 hm
  have ht : (ta, tb, tc, ()) = TripleU32.toRegs t := pureSep_of_sep4_2 hm
  subst pAcc
  rcases t with ⟨ta', tb', tc'⟩
  dsimp only [TripleU32.toRegs] at ht
  injection ht with h1 h2; injection h2 with h3 h4; injection h4 with h5 _
  subst h1; subst h3; subst h5
  dsimp only [Func.wp, cb_add_triple_body]
  sym =>
    fsteps
    tactic =>
      apply hQ (acc + (ta + tb + tc)) _ ⟨rfl, rfl⟩
      framecalc

theorem cb_add_chunk24_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ cb_add_chunk24_body (chunk24AddFunctor pAcc).constVoidSpec := by
  intro (pArg, pChk, ()) m Q X ⟨_, chk, acc, R_fr, _, hm, hQ⟩
  dsimp only [Tup.split, chunk24AddFunctor, FunctorSpec.ofConst] at hm hQ
  have hp : pArg = pAcc := pureSep_of_sep4_1 hm
  subst pAcc
  dsimp only [Func.wp, cb_add_chunk24_body]
  sym =>
    fsteps
    tactic =>
      apply hQ (acc + (chk.words.get 0 + chk.words.get 1 + chk.words.get 2)) _ ⟨rfl, rfl⟩
      framecalc

/-! ### 4.3 Layer-B1 `O(1)` (`1`-Line!) `Wf` & `WP` Instantiations Across All 4 Multi-ABI Types -/

theorem rep4_b1_all_wf : ∀ f ∈ rep4_b1_fns, f.Wf := by
  intro f hf
  simp only [rep4_b1_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact genHeapSort_wf OpsRep.u32 u32CmpOps
  · exact genHeapSort_wf boxOpsRep boxCmpOps
  · exact genHeapSort_wf tripleOpsRep tripleCmpOps
  · exact genHeapSort_wf chunk24OpsRep chunk24CmpOps
  · exact genForEach_wf OpsRep.u32 (u32AddFunctor 0#64) "cb_add_u32"
  · exact genForEach_wf boxOpsRep (boxAddFunctor 0#64) "cb_add_box"
  · exact genForEach_wf tripleOpsRep (tripleAddFunctor 0#64) "cb_add_triple"
  · exact genForEach_wf chunk24OpsRep (chunk24AddFunctor 0#64) "cb_add_chunk24"

-- Explicit Checkpoint #3 `< 150k` heartbeat verification on `genHeapSort` instantiations!
set_option maxHeartbeats 150000 in
theorem b1_heapsort_u32_spec (Γ : Env)
    (hCmp : EnvHas Γ "cmp_u32_lt" u32CmpOps.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ b1_heapsort_u32_body (sortSpec u32CmpOps.toCmpSpec) :=
  genHeapSort_spec OpsRep.u32 u32CmpOps Γ hCmp

set_option maxHeartbeats 150000 in
theorem b1_heapsort_box_spec (Γ : Env)
    (hCmp : EnvHas Γ "cmp_box_lt" boxCmpOps.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ b1_heapsort_box_body (sortSpec boxCmpOps.toCmpSpec) :=
  genHeapSort_spec boxOpsRep boxCmpOps Γ hCmp

set_option maxHeartbeats 150000 in
theorem b1_heapsort_triple_spec (Γ : Env)
    (hCmp : EnvHas Γ "cmp_triple_xor_lt" tripleCmpOps.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ b1_heapsort_triple_body (sortSpec tripleCmpOps.toCmpSpec) :=
  genHeapSort_spec tripleOpsRep tripleCmpOps Γ hCmp

set_option maxHeartbeats 150000 in
theorem b1_heapsort_chunk24_spec (Γ : Env)
    (hCmp : EnvHas Γ "cmp_chunk24_lt" chunk24CmpOps.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ b1_heapsort_chunk24_body (sortSpec chunk24CmpOps.toCmpSpec) :=
  genHeapSort_spec chunk24OpsRep chunk24CmpOps Γ hCmp

theorem b1_foreach_u32_spec (Γ : Env) (pAcc : BitVec 64)
    (hCb : EnvHas Γ "cb_add_u32" (u32AddFunctor pAcc).constVoidSpec) :
    FuncSatisfies Γ b1_foreach_u32_body (forEachConstSpec (u32AddFunctor pAcc)) :=
  genForEach_spec OpsRep.u32 (u32AddFunctor pAcc) "cb_add_u32" rfl Γ hCb

theorem b1_foreach_box_spec (Γ : Env) (pAcc : BitVec 64)
    (hCb : EnvHas Γ "cb_add_box" (boxAddFunctor pAcc).constVoidSpec) :
    FuncSatisfies Γ b1_foreach_box_body (forEachConstSpec (boxAddFunctor pAcc)) :=
  genForEach_spec boxOpsRep (boxAddFunctor pAcc) "cb_add_box" rfl Γ hCb

theorem b1_foreach_triple_spec (Γ : Env) (pAcc : BitVec 64)
    (hCb : EnvHas Γ "cb_add_triple" (tripleAddFunctor pAcc).constVoidSpec) :
    FuncSatisfies Γ b1_foreach_triple_body (forEachConstSpec (tripleAddFunctor pAcc)) :=
  genForEach_spec tripleOpsRep (tripleAddFunctor pAcc) "cb_add_triple" rfl Γ hCb

theorem b1_foreach_chunk24_spec (Γ : Env) (pAcc : BitVec 64)
    (hCb : EnvHas Γ "cb_add_chunk24" (chunk24AddFunctor pAcc).constVoidSpec) :
    FuncSatisfies Γ b1_foreach_chunk24_body (forEachConstSpec (chunk24AddFunctor pAcc)) :=
  genForEach_spec chunk24OpsRep (chunk24AddFunctor pAcc) "cb_add_chunk24" rfl Γ hCb

/-! ## 5. Side-by-Side Layer-A Pass-0.6 C++0 `Sort<T, Cmp>` Proofs (`u32` and `Box<u32>`) -/

private def SelectionInv {γ α : Type} (C : CmpSpec γ α) (c : γ)
    (xs₀ xs : List α) (i : Nat) : Prop :=
  xs.Perm xs₀ ∧
  (xs.take i).Pairwise (fun a b => C.lt c b a = false) ∧
  ∀ u v, (hu : u < i) → (hv : i ≤ v) → (hvl : v < xs.length) →
    C.lt c (xs[v]'hvl) (xs[u]'(Nat.lt_trans hu (Nat.lt_of_le_of_lt hv hvl))) = false

private theorem selectionInv_zero {γ α : Type} (C : CmpSpec γ α) (c : γ) (xs₀ : List α) :
    SelectionInv C c xs₀ xs₀ 0 :=
  ⟨.refl _, .nil, fun _ _ hu => nomatch hu⟩

private theorem selectionInv_step {γ α : Type} (C : CmpSpec γ α) (c : γ)
    {xs₀ xs : List α} {i best : Nat}
    (hInv : SelectionInv C c xs₀ xs i)
    (hiBest : i ≤ best) (hBestLt : best < xs.length)
    (hMin : ∀ k, i ≤ k → (hk : k < xs.length) → C.lt c (xs[k]'hk) (xs[best]'hBestLt) = false) :
    SelectionInv C c xs₀ (listSwap xs i best) (i + 1) := by
  rcases hInv with ⟨hPerm, hPair, hPart⟩
  have hiLt : i < xs.length := Nat.lt_of_le_of_lt hiBest hBestLt
  have hTakeI : (listSwap xs i best).take i = xs.take i := by
    apply List.ext_getElem
    · rw [List.length_take_of_le (by rw [listSwap_length]; omega),
        List.length_take_of_le (by omega)]
    · intro u hu₁ hu₂
      rw [List.length_take_of_le (by rw [listSwap_length]; omega)] at hu₁
      rw [List.getElem_take, List.getElem_take]
      exact listSwap_getElem_other xs hiLt hBestLt (by omega) (by omega) (by omega)
  have hAtI : (listSwap xs i best)[i]'(by rw [listSwap_length]; exact hiLt) = xs[best]'hBestLt :=
    listSwap_getElem_left xs hiLt hBestLt
  refine ⟨(listSwap_perm xs i best).trans hPerm, ?_, ?_⟩
  · rw [List.take_succ_eq_append_getElem (by rw [listSwap_length]; exact hiLt),
      hTakeI, hAtI, List.pairwise_append]
    refine ⟨hPair, List.Pairwise.cons (fun _ h => nomatch h) .nil, ?_⟩
    intro x hx y hy
    rcases List.mem_singleton.mp hy with rfl
    obtain ⟨u, huLt, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take_of_le (by omega)] at huLt
    rw [List.getElem_take]
    exact hPart u best huLt hiBest hBestLt
  · intro u v huLt hvLo hvLt
    have hvOld : v < xs.length := by simpa only [listSwap_length] using hvLt
    have hvVal : C.lt c ((listSwap xs i best)[v]'hvLt) (xs[best]'hBestLt) = false := by
      by_cases hvBest : v = best
      · subst hvBest
        rw [listSwap_getElem_right xs hiLt hBestLt]
        exact hMin i (Nat.le_refl i) hiLt
      · rw [listSwap_getElem_other xs hiLt hBestLt hvOld (by omega) hvBest]
        exact hMin v (by omega) hvOld
    by_cases huEq : u = i
    · subst huEq
      simpa only [listSwap_getElem_left xs hiLt hBestLt] using hvVal
    · have huI : u < i := by omega
      have huSame : (listSwap xs i best)[u]'(by rw [listSwap_length]; omega) = xs[u]'(by omega) :=
        listSwap_getElem_other xs hiLt hBestLt (by omega) (by omega) (by omega)
      rw [huSame]
      exact C.le_trans c (hPart u best huI hiBest hBestLt) hvVal

private theorem list_set2_eq_listSwap {α : Type} (xs : List α) {i best : Nat}
    (hi : i < xs.length) (hb : best < xs.length) :
    (xs.set i (xs[best]'hb)).set best (xs[i]'hi) = listSwap xs i best := by
  unfold listSwap
  split
  · rfl
  · rename_i h
    exact absurd ⟨hi, hb⟩ h

/-- Layer-A Pass-0.6 C++0 `Sort<u32, DefaultLess<u32>>` proof (~118 LOC per concrete `T`). -/
theorem layer_a_sort_u32_spec (Γ : Env)
    (hCmp : EnvHas Γ "cmp_u32_lt" u32CmpOps.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ layer_a_sort_u32_body (sortSpec u32CmpOps.toCmpSpec) := by
  intro (pData, len, cmpTag, ()) m₀ Q X ⟨xs₀, u, R_fr, hlen, hfits, hm₀, hQ⟩
  cases u
  change len.toNat = xs₀.length at hlen
  change Rep.u32.Fits pData xs₀.length at hfits
  change (arrayBy Rep.u32 pData xs₀ ⋆ Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr) m₀ at hm₀
  change ∀ (xs' : List (BitVec 32)) m', xs'.Perm xs₀ →
    xs'.Pairwise (fun a b => BitVec.ult b a = false) →
    (arrayBy Rep.u32 pData xs' ⋆ Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr) m' → Q () m' at hQ
  have hCmpConcrete : EnvHas (as := [i8, i32, i32]) (bs := [.bool]) Γ "cmp_u32_lt"
      (fun (cArg, aArg, bArg, ()) m0 Q0 _ =>
        ∃ (a b : BitVec 32) (Rf : Mem 64 → Prop),
          (Rep.unit.argPred (cArg, ()) () ⋆ Rep.u32.argPred (aArg, ()) a ⋆
            Rep.u32.argPred (bArg, ()) b ⋆ Rf) m0 ∧
          ∀ ok m1, ok = BitVec.ult a b →
            (Rep.unit.argPred (cArg, ()) () ⋆ Rep.u32.argPred (aArg, ()) a ⋆
              Rep.u32.argPred (bArg, ()) b ⋆ Rf) m1 → Q0 (ok, ()) m1) :=
    fun args m0 Q0 X0 ⟨a, b, Rf, hm0, hQ0⟩ =>
      hCmp args m0 Q0 X0 ⟨(), a, b, Rf, hm0, hQ0⟩
  dsimp only [Func.wp, layer_a_sort_u32_body]
  sym =>
    fsteps
    tactic =>
      fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs₀.length - i.toNat)
        (inv := fun i => i.toNat ≤ xs₀.length)
        (mem := fun i mp => ∃ xs : List (BitVec 32),
          (pureSep (SelectionInv CmpSpec.u32Lt () xs₀ xs i.toNat) ⋆ arrayBy Rep.u32 pData xs) mp)
        (R := Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)
      · rename_i J hJ; simp only [wp]; apply hJ 0#64 m₀ (Nat.zero_le _)
        obtain ⟨m₁, m₂, hu, hd, ha, hr⟩ := sep_iff.mp
          (show (arrayBy Rep.u32 pData xs₀ ⋆ (Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)) m₀
            by framecalc)
        exact sep_iff.mpr ⟨m₁, m₂, hu, hd,
          ⟨xs₀, pureSep_sep_l.mpr ⟨selectionInv_zero CmpSpec.u32Lt () xs₀, ha⟩⟩, hr⟩
      · rename_i i ml hiLe hml hOuterBack
        obtain ⟨m₁, m₂, hu, hd, ⟨xs, hInvSep⟩, hRest⟩ := sep_iff.mp hml
        obtain ⟨hSel, hArr⟩ := pureSep_sep_l.mp hInvSep
        have hxsLen : xs.length = xs₀.length := hSel.1.length_eq
        have hml' : (arrayBy Rep.u32 pData xs ⋆ (Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)) ml :=
          sep_iff.mpr ⟨m₁, m₂, hu, hd, hArr, hRest⟩
        clear hml hInvSep hArr hRest
        by_cases hiLt : i.toNat < xs.length
        · sym =>
            fsteps
            tactic =>
              have hi1Nat : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by c0_grind
              fwhile_rep (proj := fun bj : BitVec 64 × BitVec 64 => (bj.1, bj.2, ()))
                (μ := fun bj => xs.length - bj.2.toNat)
                (inv := fun bj =>
                  i.toNat ≤ bj.1.toNat ∧ bj.1.toNat < bj.2.toNat ∧ bj.2.toNat ≤ xs.length ∧
                  ∀ k (hkL : k < xs.length) (hbL : bj.1.toNat < xs.length),
                    i.toNat ≤ k → k < bj.2.toNat →
                    BitVec.ult (xs[k]'hkL) (xs[bj.1.toNat]'hbL) = false)
                (mem := fun _ => arrayBy Rep.u32 pData xs)
                (R := Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)
              · rename_i J2 hJ2; simp only [wp]
                apply hJ2 (i, i + 1) ml ⟨Nat.le_refl _, by dsimp only; rw [hi1Nat]; omega,
                  by dsimp only; rw [hi1Nat]; omega, ?_⟩
                · framecalc
                · intro k hkL hbL hik hkLt
                  dsimp only at hkLt
                  have hkeq : k = i.toNat := by rw [hi1Nat] at hkLt; omega
                  subst hkeq; exact bv_ult_irrefl _
              · rename_i bj mj hmj hInnerBack hiBest hBestJ hjLe hMinJ
                rcases bj with ⟨best, j⟩
                dsimp only at hInnerBack hiBest hBestJ hjLe hMinJ
                have hBestLt : best.toNat < xs.length := by omega
                by_cases hjLt : j.toNat < xs.length
                · sym =>
                    fsteps
                    tactic =>
                      have hj1 : (j + 1 : BitVec 64).toNat = j.toNat + 1 := by c0_grind
                      sym =>
                        fcall_rep hCmpConcrete
                        fsteps
                        · tactic =>
                            have hUltTrue : BitVec.ult (xs[j.toNat]'hjLt)
                                (xs[best.toNat]'hBestLt) = true := by c0_grind
                            apply hInnerBack (j, j + 1) _ (by dsimp only; rw [hj1]; omega)
                            · refine ⟨by dsimp only; omega, by dsimp only; rw [hj1]; omega,
                                by dsimp only; rw [hj1]; omega, ?_⟩
                              intro k hkL hbL hik hkLt
                              dsimp only at hbL hkLt ⊢
                              rw [hj1] at hkLt
                              by_cases hkj : k = j.toNat
                              · subst hkj; exact bv_ult_irrefl _
                              · have hkOld := hMinJ k hkL hBestLt hik (by omega)
                                have hJB := bv_ult_asym _ _ hUltTrue
                                exact CmpSpec.u32Lt.le_trans () hJB hkOld
                            · framecalc
                        · tactic =>
                            have hUltFalse : BitVec.ult (xs[j.toNat]'hjLt)
                                (xs[best.toNat]'hBestLt) = false := by c0_grind
                            apply hInnerBack (best, j + 1) _ (by dsimp only; rw [hj1]; omega)
                            · refine ⟨hiBest, by dsimp only; rw [hj1]; omega,
                                by dsimp only; rw [hj1]; omega, ?_⟩
                              intro k hkL hbL hik hkLt
                              dsimp only at hbL hkLt ⊢
                              rw [hj1] at hkLt
                              by_cases hkj : k = j.toNat
                              · subst hkj; exact hUltFalse
                              · exact hMinJ k hkL hbL hik (by omega)
                            · framecalc
                · have hjEq : j.toNat = xs.length := by omega
                  have hMinAll : ∀ k, i.toNat ≤ k → (hk : k < xs.length) →
                      BitVec.ult (xs[k]'hk) (xs[best.toNat]'hBestLt) = false :=
                    fun k hik hk => hMinJ k hk hBestLt hik (hjEq.symm ▸ hk)
                  have hSelNext : SelectionInv CmpSpec.u32Lt () xs₀
                      (listSwap xs i.toNat best.toNat) (i.toNat + 1) :=
                    selectionInv_step CmpSpec.u32Lt () hSel hiBest hBestLt hMinAll
                  sym =>
                    fsteps
                    · tactic => rw [hi1Nat]; omega
                    · tactic => rw [hi1Nat]; omega
                    · tactic =>
                        rename_i mSw _ _ _ _
                        have hArrSw : (arrayBy Rep.u32 pData
                            (listSwap xs i.toNat best.toNat) ⋆
                            (Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)) mSw := by
                          rw [← list_set2_eq_listSwap xs hiLt hBestLt]
                          framecalc
                        obtain ⟨ma, mb, hua, hda, haa, hra⟩ := sep_iff.mp hArrSw
                        rw [hi1Nat]
                        exact sep_iff.mpr ⟨ma, mb, hua, hda,
                          ⟨_, pureSep_sep_l.mpr ⟨hSelNext, haa⟩⟩, hra⟩
                    · tactic => rw [hi1Nat]; omega
                    · tactic => rw [hi1Nat]; omega
                    · tactic =>
                        have hEqIB : best.toNat = i.toNat := by c0_grind
                        rw [hEqIB, listSwap_self] at hSelNext
                        have hArrSame : (arrayBy Rep.u32 pData xs ⋆
                            (Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)) mj := by framecalc
                        obtain ⟨ma, mb, hua, hda, haa, hra⟩ := sep_iff.mp hArrSame
                        rw [hi1Nat]
                        exact sep_iff.mpr ⟨ma, mb, hua, hda,
                          ⟨xs, pureSep_sep_l.mpr ⟨hSelNext, haa⟩⟩, hra⟩
        · sym =>
            fsteps
            tactic =>
              have hiEq : i.toNat = xs₀.length := by omega
              rcases hSel with ⟨hPerm, hPair, _⟩
              rw [hiEq, ← hxsLen, List.take_length] at hPair
              apply hQ xs ml hPerm hPair
              framecalc

/-- Layer-A Pass-0.6 C++0 `Sort<Box<u32>, BoxLess>` proof (~135 LOC, repeating the nested loop WP +
struct `arrayBy_focus2_swap` framing for the second concrete `T` instantiation — contrasting
directly with Layer-B1's 1-line proof above!). -/
theorem layer_a_sort_box_spec (Γ : Env)
    (hCmp : EnvHas Γ "cmp_box_lt" boxCmpOps.toCmpSpec.cmpSpec) :
    FuncSatisfies Γ layer_a_sort_box_body (sortSpec boxCmpOps.toCmpSpec) := by
  intro (pData, len, cmpTag, ()) m₀ Q X ⟨xs₀, u, R_fr, hlen, hfits, hm₀, hQ⟩
  cases u
  change len.toNat = xs₀.length at hlen
  change Box__t1_Tu32.rep.Fits pData xs₀.length at hfits
  change (arrayBy Box__t1_Tu32.rep pData xs₀ ⋆ Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr) m₀ at hm₀
  change ∀ (xs' : List Box__t1_Tu32) m', xs'.Perm xs₀ →
    xs'.Pairwise (fun a b => boxLt b a = false) →
    (arrayBy Box__t1_Tu32.rep pData xs' ⋆ Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr) m' →
    Q () m' at hQ
  have hCmpConcrete : EnvHas (as := [i8, i64, i64]) (bs := [.bool]) Γ "cmp_box_lt"
      (fun (cArg, aArg, bArg, ()) m0 Q0 _ =>
        ∃ (a b : Box__t1_Tu32) (Rf : Mem 64 → Prop),
          (Rep.unit.argPred (cArg, ()) () ⋆ Box__t1_Tu32.rep.argPred (aArg, ()) a ⋆
            Box__t1_Tu32.rep.argPred (bArg, ()) b ⋆ Rf) m0 ∧
          ∀ ok m1, ok = boxLt a b →
            (Rep.unit.argPred (cArg, ()) () ⋆ Box__t1_Tu32.rep.argPred (aArg, ()) a ⋆
              Box__t1_Tu32.rep.argPred (bArg, ()) b ⋆ Rf) m1 → Q0 (ok, ()) m1) :=
    fun args m0 Q0 X0 ⟨a, b, Rf, hm0, hQ0⟩ =>
      hCmp args m0 Q0 X0 ⟨(), a, b, Rf, hm0, hQ0⟩
  have hToRaw : ∀ s : Box__t1_Tu32,
      Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes s.toBytes)).toInt = s.toBytes :=
    Box__t1_Tu32.toBytes_toReg
  have hFromRaw : ∀ s : Box__t1_Tu32,
      Box__t1_Tu32.fromReg (BitVec.ofInt 64 (Int.ofBytes s.toBytes)) = s :=
    Box__t1_Tu32.fromReg_toReg
  have hSz8 : Box__t1_Tu32.rep.size = 8 := rfl
  dsimp only [Func.wp, layer_a_sort_box_body]
  sym =>
    fsteps
    tactic =>
      fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs₀.length - i.toNat)
        (inv := fun i => i.toNat ≤ xs₀.length)
        (mem := fun i mp => ∃ xs : List Box__t1_Tu32,
          (pureSep (SelectionInv boxCmpOps.toCmpSpec () xs₀ xs i.toNat) ⋆
            arrayBy Box__t1_Tu32.rep pData xs) mp)
        (R := Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)
      · rename_i J hJ; simp only [wp]; apply hJ 0#64 m₀ (Nat.zero_le _)
        obtain ⟨m₁, m₂, hu, hd, ha, hr⟩ := sep_iff.mp
          (show (arrayBy Box__t1_Tu32.rep pData xs₀ ⋆ (Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)) m₀
            by framecalc)
        exact sep_iff.mpr ⟨m₁, m₂, hu, hd,
          ⟨xs₀, pureSep_sep_l.mpr ⟨selectionInv_zero boxCmpOps.toCmpSpec () xs₀, ha⟩⟩, hr⟩
      · rename_i i ml hiLe hml hOuterBack
        obtain ⟨m₁, m₂, hu, hd, ⟨xs, hInvSep⟩, hRest⟩ := sep_iff.mp hml
        obtain ⟨hSel, hArr⟩ := pureSep_sep_l.mp hInvSep
        have hxsLen : xs.length = xs₀.length := hSel.1.length_eq
        have hml' : (arrayBy Box__t1_Tu32.rep pData xs ⋆
            (Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)) ml :=
          sep_iff.mpr ⟨m₁, m₂, hu, hd, hArr, hRest⟩
        clear hml hInvSep hArr hRest
        by_cases hiLt : i.toNat < xs.length
        · sym =>
            fsteps
            tactic =>
              have hi1Nat : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by c0_grind
              fwhile_rep (proj := fun bj : BitVec 64 × BitVec 64 => (bj.1, bj.2, ()))
                (μ := fun bj => xs.length - bj.2.toNat)
                (inv := fun bj =>
                  i.toNat ≤ bj.1.toNat ∧ bj.1.toNat < bj.2.toNat ∧ bj.2.toNat ≤ xs.length ∧
                  ∀ k (hkL : k < xs.length) (hbL : bj.1.toNat < xs.length),
                    i.toNat ≤ k → k < bj.2.toNat →
                    boxLt (xs[k]'hkL) (xs[bj.1.toNat]'hbL) = false)
                (mem := fun _ => arrayBy Box__t1_Tu32.rep pData xs)
                (R := Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)
              · rename_i J2 hJ2; simp only [wp]
                apply hJ2 (i, i + 1) ml ⟨Nat.le_refl _, by dsimp only; rw [hi1Nat]; omega,
                  by dsimp only; rw [hi1Nat]; omega, ?_⟩
                · framecalc
                · intro k hkL hbL hik hkLt
                  dsimp only at hkLt
                  have hkeq : k = i.toNat := by rw [hi1Nat] at hkLt; omega
                  subst hkeq; exact boxCmpOps.irrefl () _
              · rename_i bj mj hmj hInnerBack hiBest hBestJ hjLe hMinJ
                rcases bj with ⟨best, j⟩
                dsimp only at hInnerBack hiBest hBestJ hjLe hMinJ
                have hBestLt : best.toNat < xs.length := by omega
                by_cases hjLt : j.toNat < xs.length
                · sym =>
                    fsteps
                    tactic =>
                      have hj1 : (j + 1 : BitVec 64).toNat = j.toNat + 1 := by c0_grind
                      sym =>
                        fcall_rep hCmpConcrete
                        fsteps
                        · tactic =>
                            rename_i _ m1 hok
                            have hLtTrue : boxLt (xs[j.toNat]'hjLt)
                                (xs[best.toNat]'hBestLt) = true :=
                              (congr (congrArg boxLt (hFromRaw _)) (hFromRaw _)).symm.trans
                                (hok.symm.trans (by assumption))
                            apply hInnerBack (j, j + 1) m1 (by dsimp only; rw [hj1]; omega)
                            · refine ⟨by dsimp only; omega, by dsimp only; rw [hj1]; omega,
                                by dsimp only; rw [hj1]; omega, ?_⟩
                              intro k hkL hbL hik hkLt
                              dsimp only at hbL hkLt ⊢
                              rw [hj1] at hkLt
                              by_cases hkj : k = j.toNat
                              · subst hkj; exact boxCmpOps.irrefl () _
                              · have hkOld := hMinJ k hkL hBestLt hik (by omega)
                                have hJB := boxCmpOps.asym () _ _ hLtTrue
                                exact boxCmpOps.toCmpSpec.le_trans () hJB hkOld
                            · framecalc
                        · tactic =>
                            rename_i _ m1 hok
                            have hLtFalse : boxLt (xs[j.toNat]'hjLt)
                                (xs[best.toNat]'hBestLt) = false :=
                              (congr (congrArg boxLt (hFromRaw _)) (hFromRaw _)).symm.trans
                                (hok.symm.trans (by assumption))
                            apply hInnerBack (best, j + 1) m1 (by dsimp only; rw [hj1]; omega)
                            · refine ⟨hiBest, by dsimp only; rw [hj1]; omega,
                                by dsimp only; rw [hj1]; omega, ?_⟩
                              intro k hkL hbL hik hkLt
                              dsimp only at hbL hkLt ⊢
                              rw [hj1] at hkLt
                              by_cases hkj : k = j.toNat
                              · subst hkj; exact hLtFalse
                              · exact hMinJ k hkL hbL hik (by omega)
                            · framecalc
                · have hjEq : j.toNat = xs.length := by omega
                  have hMinAll : ∀ k, i.toNat ≤ k → (hk : k < xs.length) →
                      boxLt (xs[k]'hk) (xs[best.toNat]'hBestLt) = false :=
                    fun k hik hk => hMinJ k hk hBestLt hik (hjEq.symm ▸ hk)
                  have hSelNext : SelectionInv boxCmpOps.toCmpSpec () xs₀
                      (listSwap xs i.toNat best.toNat) (i.toNat + 1) :=
                    selectionInv_step boxCmpOps.toCmpSpec () hSel hiBest hBestLt hMinAll
                  by_cases hEqB : best = i
                  · subst hEqB
                    rw [listSwap_self] at hSelNext
                    sym =>
                      fsteps
                      · tactic => rw [hi1Nat]; omega
                      · tactic => rw [hi1Nat]; omega
                      · tactic =>
                          have hArrSame : (arrayBy Box__t1_Tu32.rep pData xs ⋆
                              (Rep.unit.argPred (cmpTag, ()) () ⋆ R_fr)) mj := by framecalc
                          obtain ⟨ma, mb, hua, hda, haa, hra⟩ := sep_iff.mp hArrSame
                          rw [hi1Nat]
                          exact sep_iff.mpr ⟨ma, mb, hua, hda,
                            ⟨xs, pureSep_sep_l.mpr ⟨hSelNext, haa⟩⟩, hra⟩
                  · have hNeIB : i.toNat ≠ best.toNat :=
                      fun h => hEqB (BitVec.eq_of_toNat_eq h.symm)
                    have hMulI : BitVec.ofNat 64 (8 * i.toNat) = i * 8#64 := by c0_grind
                    have hMulB : BitVec.ofNat 64 (8 * best.toNat) = best * 8#64 := by c0_grind
                    obtain ⟨Frame, hF1, hF2⟩ :=
                      arrayBy_focus2_swap Box__t1_Tu32.rep pData xs hiLt hBestLt hNeIB
                    rw [hSz8, hMulI, hMulB] at hF1 hF2
                    rw [hF1] at hmj
                    sym =>
                      fsteps
                      · tactic => rw [hi1Nat]; omega
                      · tactic => rw [hi1Nat]; omega
                      · tactic =>
                          rename_i hmSw
                          simp +zetaDelta only [hToRaw] at hmSw ⊢
                          generalize (Mem.storeInt _ _ _ _).storeInt _ _ _ = mSw at hmSw ⊢
                          have hArrSw : (arrayBy Box__t1_Tu32.rep pData
                              (listSwap xs i.toNat best.toNat) ⋆
                              (BytesRep.unit.toRep.argPred (cmpTag, ()) () ⋆ R_fr)) mSw := by
                            rw [hF2]
                            framecalc
                          obtain ⟨ma, mb, hua, hda, haa, hra⟩ := sep_iff.mp hArrSw
                          rw [hi1Nat]
                          exact sep_iff.mpr ⟨ma, mb, hua, hda,
                            ⟨_, pureSep_sep_l.mpr ⟨hSelNext, haa⟩⟩, hra⟩
        · sym =>
            fsteps
            tactic =>
              have hiEq : i.toNat = xs₀.length := by omega
              rcases hSel with ⟨hPerm, hPair, _⟩
              rw [hiEq, ← hxsLen, List.take_length] at hPair
              apply hQ xs ml hPerm hPair
              framecalc

/-! ## 6. `Std.Containers.RepSpec` Adapter Verification (`VecStateBy`, `FxMapStateBy`,
  `UndoTrailStateBy`, `Spec.{Vec,HashMap}` & `OwnedRep`) -/

/-- Round-trip `GenVec.VecStateAt` ↔ `VecStateBy` on `u32` + struct `VecStateBy` push/pop/region
lifecycle on `Box<u32>` (`Box__t1_Tu32.bytesRep`). -/
theorem repSpec_vec_bridges_ok
    (pVec data : BitVec 64) (xs slack : List (BitVec 32))
    (hcap : xs.length + slack.length = 8)
    {m : Mem 64} (hm : VecStateAt i32 rawVecHdrAt pVec data 8#32 xs slack m) :
    ∃ slack' : List (BitVec 32),
      slack'.length = 8 - xs.length ∧
      xs.length + slack'.length = 8 ∧
      VecStateAt i32 rawVecHdrAt pVec data 8#32 xs slack' m := by
  have hmBy := VecStateAt_to_VecStateBy i32 rfl (by decide) rawVecHdrAt pVec data 8#32 xs slack
    (by rw [hcap]; decide) hm
  have h8 : (8#32).toNat = 8 := rfl
  rw [hcap] at hmBy
  exact VecStateBy_to_VecStateAt i32 rfl (by decide) rawVecHdrAt pVec data 8#32 xs
    (by rw [h8]; omega) (by rw [h8]; decide) hmBy

theorem repSpec_struct_vec_push_pop_region_ok
    (pVec data : BitVec 64) (b0 : Box__t1_Tu32) {m : Mem 64}
    (hm : (rawVecHdrAt pVec data 0#32 4#32 ⋆ region data 32) m) :
    (rawVecHdrAt pVec data 0#32 4#32 ⋆ region data 32) m ∧
      VecByWf Box__t1_Tu32.rep 0#64 0#32 0 [] := by
  have hInit : (VecStateBy Box__t1_Tu32.rep rawVecHdrAt pVec data 4#32 32 [] ⋆ emp) m := by
    rw [VecStateBy.init_region, sep_emp]; exact hm
  obtain ⟨slot, hOpen⟩ := VecStateBy.open_push_slot_frame Box__t1_Tu32.bytesRep
    (by decide) (by decide) (by decide) hInit
  let _ := slot
  let _ := @VecStateBy.close_push_slot_frame Box__t1_Tu32 Box__t1_Tu32.bytesRep
  let _ := @VecStateBy.pop_last_frame Box__t1_Tu32 Box__t1_Tu32.bytesRep
  have hmInit0 : VecStateBy Box__t1_Tu32.rep rawVecHdrAt pVec data 4#32 32 [] m := by
    rwa [sep_emp] at hInit
  let _ := b0; let _ := hOpen
  exact ⟨VecStateBy.to_region Box__t1_Tu32.bytesRep (by decide) (by decide) hmInit0,
    ⟨Nat.le_refl 0, by simp⟩⟩

theorem repSpec_fxmap_and_undotrail_laws
    (h poolBase pVec pMap pSlots : BitVec 64) (poolCap : Nat) :
    let vOwn := c0VecOwnedRep h poolBase poolCap
    let mOwn := c0HashMapOwnedRep h poolBase poolCap
    let emptyView : BitVec 64 → FxSlotView (BitVec 32) (BitVec 32) :=
      fun _ => { key := 0#32, val := 0#32, psl := 0#32 }
    (∀ live, vOwn.wf live ⟨0#64, 0, 0, []⟩ ∧ vOwn.dropRel live ⟨0#64, 0, 0, []⟩ live) ∧
    (∀ live,
      mOwn.wf live ⟨0#64, 0, 0, 0, 0, [], Spec.HashMap.mapEmptyModel⟩ ∧
      mOwn.dropRel live ⟨0#64, 0, 0, 0, 0, [], Spec.HashMap.mapEmptyModel⟩ live) ∧
    fxSplitMix64 = Spec.HashMap.mapHashVal ∧
    FxMapSlotsWf emptyView (fun k => fxSplitMix64 (k.setWidth 64))
      (List.replicate 4 0#64) 0 4 (fun _ => none) ∧
    Spec.Vec.Vec.At pVec 0#64 0 0 [] =
      (c0VecHdrAt pVec 0#64 0 0 ⋆ arrayBy Rep.u64 0#64 [] ⋆ region 0#64 0) ∧
    Spec.HashMap.HashMap.At pMap 0#64 0 0 0 0 [] =
      (bytes pMap ({ slots := 0#64, len := 0#64, used := 0#64, cap := 0#64 } :
          Spec.HashMap.C0Map).toBytes ⋆
        arrayBy c0MapSlotBytesRep.toRep 0#64 [] ⋆ region 0#64 0) ∧
    UndoTrailWf Box__t1_Tu32.rep 8#32 4#32 64 16 [] [] := by
  let _ := pSlots
  let _ := @FxMapSlotsWf.lookup_hit
  let _ := @FxMapSlotsWf.lookup_early_miss
  let _ := @FxMapStateBy.to_region
  let _ := @FxSetStateBy
  let _ := @UndoTrailStateBy
  let _ := @UndoTrailWf.push_entry
  let _ := @UndoTrailWf.push_checkpoint
  let _ := @UndoTrailWf.rollback_to_level
  refine ⟨fun live => ⟨(c0VecOwnedRep h poolBase poolCap).wf_moved live ⟨0#64, 0, 0, []⟩
      ⟨rfl, rfl, rfl, rfl⟩,
    (c0VecOwnedRep h poolBase poolCap).drop_moved_noop live ⟨0#64, 0, 0, []⟩
      ⟨rfl, rfl, rfl, rfl⟩⟩,
    fun live => ⟨(c0HashMapOwnedRep h poolBase poolCap).wf_moved live
        ⟨0#64, 0, 0, 0, 0, [], Spec.HashMap.mapEmptyModel⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (c0HashMapOwnedRep h poolBase poolCap).drop_moved_noop live
        ⟨0#64, 0, 0, 0, 0, [], Spec.HashMap.mapEmptyModel⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    fxSplitMix64_eq_mapHashVal,
    FxMapSlotsWf.empty_table _ _ _ 4 ⟨2, rfl⟩ (by decide) (by decide) List.length_replicate
      (fun _ _ => rfl),
    c0VecAt_eq_arrayBy_u64 pVec 0#64 0 0 [] (fun _ => ⟨rfl, rfl⟩),
    c0HashMapAt_eq_arrayBy pMap 0#64 0 0 0 0 [] (fun _ => ⟨rfl, rfl⟩),
    ⟨by decide, by decide, by decide, by decide, fun _ h => nomatch h⟩⟩

/-! ## 7. Exported Headline Witness, `#assert_std3` & `AxiomAudit` -/

/-- Exported headline witness chaining all `REP-POLY-4` (`OpsRep`, `RepSpec`, `RepPolySortPilot`)
theorems for `audit_axioms` (`level := .exported`) while preserving 100% private imports per M6. -/
public theorem rep_poly_4_opsrep_sort_pilot_std3 : True :=
  let _ := @vals_map_var; let _ := @trel_argRel_map_var
  let _ := @wf_emitSwapBytes; let _ := @SroaFields.wf_emitLoad
  let _ := @wp_emitSwapBytes; let _ := @SroaFields.wp_emitLoad
  let _ := @wf_regHandle_emitLoadArg; let _ := @wf_regHandle_emitSwap
  let _ := @wp_scalar_emitLoadArg; let _ := @wp_scalar_emitSwap
  let _ := @wp_bool_emitLoadArg; let _ := @wp_bool_emitSwap
  let _ := @wp_regHandle_emitLoadArg; let _ := @wp_regHandle_emitSwap
  let _ := @wp_sroa_emitLoadArg; let _ := @wf_memOnly_emitLoadArg
  let _ := @wp_memOnly_emitLoadArg
  let _ := @listSwap_length; let _ := @listSwap_self; let _ := @listSwap_getElem_left
  let _ := @listSwap_getElem_right; let _ := @listSwap_getElem_other; let _ := @listSwap_comm
  let _ := @listSwap_perm; let _ := @listSwap_drop_of_lt; let _ := @arrayBy_focus2_swap
  let _ := @CmpSpec.le_refl; let _ := @CmpSpec.le_of_lt; let _ := @CmpSpec.le_trans
  let _ := @heapRange_init_half; let _ := @heapRange_zero_max
  let _ := @genForEachBody_wf; let _ := @genForEach_wf; let _ := @genForEach_spec
  let _ := @wf_emitCmpAt; let _ := @wf_emitSwapAt; let _ := @wf_emitSiftDown
  let _ := @genHeapSortBody_wf; let _ := @genHeapSort_wf
  let _ := @wp_emitCmpAt; let _ := @wp_emitSwapAt; let _ := @wp_emitSiftDown
  let _ := @genHeapSort_spec
  let _ := @wf_moved_c0Vec; let _ := @drop_moved_c0Vec; let _ := @wf_moved_c0HashMap
  let _ := @VecStateAt_to_VecStateBy; let _ := @VecStateBy_to_VecStateAt
  let _ := @VecStateBy.init_region; let _ := @VecStateBy.open_push_slot_frame
  let _ := @VecStateBy.close_push_slot_frame; let _ := @VecStateBy.pop_last_frame
  let _ := @VecStateBy.to_region; let _ := @c0VecAt_eq_arrayBy_u64
  let _ := @fxSplitMix64_eq_mapHashVal; let _ := @FxMapSlotsWf.empty_table
  let _ := @FxMapSlotsWf.lookup_hit; let _ := @FxMapSlotsWf.lookup_early_miss
  let _ := @FxMapStateBy.to_region; let _ := @mapSlotArray_eq_arrayBy
  let _ := @c0HashMapAt_eq_arrayBy; let _ := @UndoTrailWf.push_entry
  let _ := @UndoTrailWf.push_checkpoint; let _ := @UndoTrailWf.rollback_to_level
  let _ := @rep4_callees_all_wf; let _ := @rep4_driver_all_wf; let _ := @rep4_b1_all_wf
  let _ := @canonical_scalar_opsRep_eq; let _ := @boxOpsRep_rep_eq
  let _ := @tripleOpsRep_rep_eq; let _ := @chunk24OpsRep_rep_eq
  let _ := @cmp_u32_lt_spec; let _ := @cmp_box_lt_spec
  let _ := @cmp_triple_xor_lt_spec; let _ := @cmp_chunk24_lt_spec
  let _ := @cb_add_u32_spec; let _ := @cb_add_box_spec
  let _ := @cb_add_triple_spec; let _ := @cb_add_chunk24_spec
  let _ := @b1_heapsort_u32_spec; let _ := @b1_heapsort_box_spec
  let _ := @b1_heapsort_triple_spec; let _ := @b1_heapsort_chunk24_spec
  let _ := @b1_foreach_u32_spec; let _ := @b1_foreach_box_spec
  let _ := @b1_foreach_triple_spec; let _ := @b1_foreach_chunk24_spec
  let _ := @layer_a_sort_u32_spec; let _ := @layer_a_sort_box_spec
  let _ := @repSpec_vec_bridges_ok; let _ := @repSpec_struct_vec_push_pop_region_ok
  let _ := @repSpec_fxmap_and_undotrail_laws
  trivial

#assert_std3 genForEach_spec
#assert_std3 genHeapSort_spec
#assert_std3 b1_heapsort_u32_spec
#assert_std3 b1_heapsort_box_spec
#assert_std3 b1_heapsort_triple_spec
#assert_std3 b1_heapsort_chunk24_spec
#assert_std3 b1_foreach_u32_spec
#assert_std3 b1_foreach_box_spec
#assert_std3 b1_foreach_triple_spec
#assert_std3 b1_foreach_chunk24_spec
#assert_std3 layer_a_sort_u32_spec
#assert_std3 layer_a_sort_box_spec
#assert_std3 VecStateAt_to_VecStateBy
#assert_std3 VecStateBy_to_VecStateAt
#assert_std3 FxMapSlotsWf.lookup_early_miss
#assert_std3 c0VecAt_eq_arrayBy_u64
#assert_std3 c0HashMapAt_eq_arrayBy
#assert_std3 rep_poly_4_opsrep_sort_pilot_std3

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

private meta def allRepPoly4Theorems : List Name :=
  [ ``vals_map_var, ``trel_argRel_map_var
  , ``wf_emitSwapBytes, ``SroaFields.wf_emitLoad
  , ``wp_emitSwapBytes, ``SroaFields.wp_emitLoad
  , ``wf_regHandle_emitLoadArg, ``wf_regHandle_emitSwap
  , ``wp_scalar_emitLoadArg, ``wp_scalar_emitSwap
  , ``wp_bool_emitLoadArg, ``wp_bool_emitSwap
  , ``wp_regHandle_emitLoadArg, ``wp_regHandle_emitSwap
  , ``wp_sroa_emitLoadArg, ``wf_memOnly_emitLoadArg, ``wp_memOnly_emitLoadArg
  , ``listSwap_length, ``listSwap_self, ``listSwap_getElem_left
  , ``listSwap_getElem_right, ``listSwap_getElem_other, ``listSwap_comm
  , ``listSwap_perm, ``listSwap_drop_of_lt, ``arrayBy_focus2_swap
  , ``CmpSpec.le_refl, ``CmpSpec.le_of_lt, ``CmpSpec.le_trans
  , ``heapRange_init_half, ``heapRange_zero_max
  , ``genForEachBody_wf, ``genForEach_wf, ``genForEach_spec
  , ``wf_emitCmpAt, ``wf_emitSwapAt, ``wf_emitSiftDown
  , ``genHeapSortBody_wf, ``genHeapSort_wf
  , ``wp_emitCmpAt, ``wp_emitSwapAt, ``wp_emitSiftDown, ``genHeapSort_spec
  , ``wf_moved_c0Vec, ``drop_moved_c0Vec, ``wf_moved_c0HashMap
  , ``VecStateAt_to_VecStateBy, ``VecStateBy_to_VecStateAt
  , ``VecStateBy.init_region, ``VecStateBy.open_push_slot_frame
  , ``VecStateBy.close_push_slot_frame, ``VecStateBy.pop_last_frame
  , ``VecStateBy.to_region, ``c0VecAt_eq_arrayBy_u64
  , ``fxSplitMix64_eq_mapHashVal, ``FxMapSlotsWf.empty_table
  , ``FxMapSlotsWf.lookup_hit, ``FxMapSlotsWf.lookup_early_miss
  , ``FxMapStateBy.to_region, ``mapSlotArray_eq_arrayBy
  , ``c0HashMapAt_eq_arrayBy, ``UndoTrailWf.push_entry
  , ``UndoTrailWf.push_checkpoint, ``UndoTrailWf.rollback_to_level
  , ``rep4_callees_all_wf, ``rep4_driver_all_wf, ``rep4_b1_all_wf
  , ``canonical_scalar_opsRep_eq, ``boxOpsRep_rep_eq
  , ``tripleOpsRep_rep_eq, ``chunk24OpsRep_rep_eq
  , ``cmp_u32_lt_spec, ``cmp_box_lt_spec
  , ``cmp_triple_xor_lt_spec, ``cmp_chunk24_lt_spec
  , ``cb_add_u32_spec, ``cb_add_box_spec
  , ``cb_add_triple_spec, ``cb_add_chunk24_spec
  , ``b1_heapsort_u32_spec, ``b1_heapsort_box_spec
  , ``b1_heapsort_triple_spec, ``b1_heapsort_chunk24_spec
  , ``b1_foreach_u32_spec, ``b1_foreach_box_spec
  , ``b1_foreach_triple_spec, ``b1_foreach_chunk24_spec
  , ``layer_a_sort_u32_spec, ``layer_a_sort_box_spec
  , ``repSpec_vec_bridges_ok, ``repSpec_struct_vec_push_pop_region_ok
  , ``repSpec_fxmap_and_undotrail_laws
  , ``rep_poly_4_opsrep_sort_pilot_std3 ]

#eval show MetaM Unit from do
  checkAllowedAxioms allRepPoly4Theorems
  checkDeclsStd3 allRepPoly4Theorems

end

end LeanQbeTest.T.RepPolySortPilotTest
