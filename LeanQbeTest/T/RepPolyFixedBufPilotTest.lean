/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.Rep.Core
import LeanQbe.T.Logic.Rep.Tup
import LeanQbe.T.Logic.Rep.Array
import LeanQbe.T.Logic.Rep.Slice
import LeanQbe.T.Logic.Rep.FrameCalcTactics
import LeanQbe.T.Logic.Rep.RecordElab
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
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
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
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Representation-Polymorphic `fixed_buffer<T, N>` Multi-ABI Pilot (`RepPolyFixedBufPilotTest`)

Leaf verification suite (`rdeps == 0`, M6 private imports only, `<= std3`) covering `REP-POLY-2`:
1. Architecture-isolation & zero-meta import closure audit for `Rep.{Tup,Core,Array,Slice}`.
2. `c0_rep_of_record!` zero-boilerplate `BytesRep` + `@[framecalc]` synthesis across `.regHandle`
   (1-field `Wrap32<u32>` and packed 2-field `Box<u32>`), `.sroa` (unpadded 3-GPR `TripleU32`,
   2-GPR `PairU64`, and padded `PaddedSroa`), and `.memOnly` (`Chunk24`, `WordOrPair` override,
   and monomorphized `fixed_buffer<T, N>` records).
3. 3-way execution parity (`FlatInterp`, unfused & fused `FastInterp`, `PrintC` C99 ASan+UBSan)
   on Pass-0.6 C++0 `fixed_buffer<T, N>` across all three ABI classes.
4. `@[frameproc arrayBy] arrayBySlice` inner-field carving (including non-power-of-2 stride `12`
   and stride `24`), slice focusing, and symbolic-stride Layer-B1 graceful fallback.
5. Uniform `fixedBuf{Init,Size,Push,Get}Spec` WP proofs (both full and non-full `push`, direct
   register and `.memOnly` `outPtr` `get`) across `.regHandle`, `.sroa`, and `.memOnly`, plus
   Go/No-Go Checkpoint #1 (`PairU64` in `<= 25` LOC and `< 50k` heartbeats).
6. Modular `fcall_rep` multi-call client proofs and `fwhile_rep` struct-array loop proof.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.RepPolyFixedBufPilotTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

/-! ## 1. Architecture-Isolation & Zero-Meta `Rep.{Tup,Core,Array,Slice}` Closure Guard -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show CoreM Unit from do
  checkEnvNoArmOrVll "RepPolyFixedBufPilotTest"
  checkEnvNoX64OrVll "RepPolyFixedBufPilotTest"
  let env ← getEnv
  for modName in [`LeanQbe.T.Logic.Rep.Tup, `LeanQbe.T.Logic.Rep.Core,
                  `LeanQbe.T.Logic.Rep.Array, `LeanQbe.T.Logic.Rep.Slice] do
    let some idx := env.header.moduleNames.idxOf? modName
      | throwError "missing module {modName} in import header"
    let mdata := env.header.moduleData[idx]!
    for imp in mdata.imports do
      if imp.module == `Lean || imp.module.toString.startsWith "Lean." then
        throwError "{modName} unexpectedly imports Lean meta module {imp.module}"

end

/-! ## 2. Pass-0.6 C++0 Multi-ABI `fixed_buffer<T, N>` & `c0_rep_of_record!` Synthesis -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) fixedbuf_pilot_mod
    [Wrap32__t1_Tu32, Box__t1_Tu32, TripleU32, PairU64, PaddedSroa, Chunk24,
     WordOrBytes,
     fixed_buffer__t2_Tu32_Vu64_8,
     fixed_buffer__t2_TN9TripleU32_Vu64_3,
     fixed_buffer__t2_TN7Chunk24_Vu64_4] "
template<typename T>
struct ElemOps {
  static inline void store(T * dst, T v) { *dst = v; }
  static inline T load(const T * src) { return *src; }
  static inline void copy(T * dst, const T & src) { *dst = src; }
};

template<typename T>
struct Wrap32 {
  T val;
  inline Wrap32() : val(0u) {}
  inline Wrap32(T v) : val(v) {}
};

template<typename T>
struct Box {
  T val;
  u32 tag;
  inline Box() : val(0u), tag(0u) {}
  inline Box(T v, u32 t) : val(v), tag(t) {}
};

struct TripleU32 {
  u32 a;
  u32 b;
  u32 c;
  inline TripleU32() : a(0u), b(0u), c(0u) {}
  inline TripleU32(u32 x, u32 y, u32 z) : a(x), b(y), c(z) {}
  inline TripleU32(TripleU32 && o) : a(o.a), b(o.b), c(o.c) {}
};

template<>
struct ElemOps<TripleU32> {
  static inline void store(TripleU32 * dst, TripleU32 v) {
    dst->a = v.a;
    dst->b = v.b;
    dst->c = v.c;
  }
  static inline TripleU32 load(const TripleU32 * src) {
    return TripleU32(src->a, src->b, src->c);
  }
  static inline void copy(TripleU32 * dst, const TripleU32 & src) {
    dst->a = src.a;
    dst->b = src.b;
    dst->c = src.c;
  }
};

struct PairU64 {
  u64 lo;
  u64 hi;
  inline PairU64() : lo(0ULL), hi(0ULL) {}
  inline PairU64(u64 x, u64 y) : lo(x), hi(y) {}
  inline PairU64(PairU64 && o) : lo(o.lo), hi(o.hi) {}
};

template<>
struct ElemOps<PairU64> {
  static inline void store(PairU64 * dst, PairU64 v) {
    dst->lo = v.lo;
    dst->hi = v.hi;
  }
  static inline PairU64 load(const PairU64 * src) {
    return PairU64(src->lo, src->hi);
  }
  static inline void copy(PairU64 * dst, const PairU64 & src) {
    dst->lo = src.lo;
    dst->hi = src.hi;
  }
};

struct PaddedSroa {
  u64 key;
  u32 tag;
};

struct Chunk24 {
  u64 words[3];
};

union WordOrBytes {
  u64 word;
  u32 lo32;
};

template<>
struct ElemOps<Chunk24> {
  static inline void copy(Chunk24 * dst, const Chunk24 & src) {
    dst->words[0] = src.words[0];
    dst->words[1] = src.words[1];
    dst->words[2] = src.words[2];
  }
};

template<typename T, size_t N = 16>
struct fixed_buffer {
  static_assert(N > 0, \"fixed_buffer capacity must be positive\");
  using value_type = T;
  static constexpr size_t CAP = N;

  T data[N];
  size_t len;

  inline fixed_buffer() : len(0ULL) {}
  inline size_t size() const { return len; }

  inline bool push(T v) {
    if (len >= N) { return false; }
    ElemOps<T>::store(&data[len], std::move(v));
    len += 1ULL;
    return true;
  }

  inline T get(size_t i) const {
    return ElemOps<T>::load(&data[i]);
  }

  inline bool push_ref(const T & v) {
    if (len >= N) { return false; }
    ElemOps<T>::copy(&data[len], v);
    len += 1ULL;
    return true;
  }

  inline void get_out(size_t i, T * out) const {
    ElemOps<T>::copy(out, data[i]);
  }
};

// --- 2.1 Array inner-field read/write kernels (for arrayBySlice verification) ---
u32 box_arr_read_tag(u64 base, u64 idx) {
  const Box<u32> * arr = reinterpret_cast<const Box<u32> *>(base);
  return arr[idx].tag;
}

void box_arr_write_tag(u64 base, u64 idx, u32 new_tag) {
  Box<u32> * arr = reinterpret_cast<Box<u32> *>(base);
  arr[idx].tag = new_tag;
}

u32 triple_arr_read_b(u64 base, u64 idx) {
  const TripleU32 * arr = reinterpret_cast<const TripleU32 *>(base);
  return arr[idx].b;
}

void triple_arr_write_b(u64 base, u64 idx, u32 new_b) {
  TripleU32 * arr = reinterpret_cast<TripleU32 *>(base);
  arr[idx].b = new_b;
}

u64 chunk_arr_read_w2(u64 base, u64 idx) {
  const Chunk24 * arr = reinterpret_cast<const Chunk24 *>(base);
  return arr[idx].words[2];
}

// --- 2.2 Uniform fixed_buffer<T, N> entrypoints across .regHandle, .sroa, and .memOnly ---
void fb_u8_init(fixed_buffer<u8, 16> * b) { fixed_buffer<u8, 16>::init(b); }
u64 fb_u8_size(const fixed_buffer<u8, 16> * b) { return b->size(); }
bool fb_u8_push(fixed_buffer<u8, 16> * b, u8 v) { return b->push(v); }
u8 fb_u8_get(const fixed_buffer<u8, 16> * b, u64 i) { return b->get(i); }

void fb_u32_init(fixed_buffer<u32, 8> * b) { fixed_buffer<u32, 8>::init(b); }
u64 fb_u32_size(const fixed_buffer<u32, 8> * b) { return b->size(); }
bool fb_u32_push(fixed_buffer<u32, 8> * b, u32 v) { return b->push(v); }
u32 fb_u32_get(const fixed_buffer<u32, 8> * b, u64 i) { return b->get(i); }

bool fb_wrap_push(fixed_buffer<Wrap32<u32>, 8> * b, Wrap32<u32> v) { return b->push(v); }
Wrap32<u32> fb_wrap_get(const fixed_buffer<Wrap32<u32>, 8> * b, u64 i) { return b->get(i); }

void fb_box_init(fixed_buffer<Box<u32>, 8> * b) { fixed_buffer<Box<u32>, 8>::init(b); }
u64 fb_box_size(const fixed_buffer<Box<u32>, 8> * b) { return b->size(); }
bool fb_box_push(fixed_buffer<Box<u32>, 8> * b, Box<u32> v) { return b->push(v); }
Box<u32> fb_box_get(const fixed_buffer<Box<u32>, 8> * b, u64 i) { return b->get(i); }

void fb_triple_init(fixed_buffer<TripleU32, 3> * b) { fixed_buffer<TripleU32, 3>::init(b); }
u64 fb_triple_size(const fixed_buffer<TripleU32, 3> * b) { return b->size(); }
bool fb_triple_push(fixed_buffer<TripleU32, 3> * b, TripleU32 v) {
  return b->push(std::move(v));
}
TripleU32 fb_triple_get(const fixed_buffer<TripleU32, 3> * b, u64 i) { return b->get(i); }

bool fb_pair_push(fixed_buffer<PairU64, 4> * b, PairU64 v) { return b->push(std::move(v)); }

void fb_chunk_init(fixed_buffer<Chunk24, 4> * b) { fixed_buffer<Chunk24, 4>::init(b); }
u64 fb_chunk_size(const fixed_buffer<Chunk24, 4> * b) { return b->size(); }
bool fb_chunk_push(fixed_buffer<Chunk24, 4> * b, const Chunk24 & v) { return b->push_ref(v); }
void fb_chunk_get_out(const fixed_buffer<Chunk24, 4> * b, u64 i, Chunk24 * out) {
  b->get_out(i, out);
}

// --- 2.3 Modular `fcall_rep` clients & `fwhile_rep` loop aggregation ---
u32 client_push2_get_u32(fixed_buffer<u32, 8> * b, u32 x, u32 y) {
  fb_u32_init(b);
  fb_u32_push(b, x);
  fb_u32_push(b, y);
  return fb_u32_get(b, 1ULL);
}

u32 client_push2_get_triple_b(fixed_buffer<TripleU32, 3> * b, u32 x, u32 y, u32 z) {
  fb_triple_init(b);
  fb_triple_push(b, TripleU32(1u, 2u, 3u));
  fb_triple_push(b, TripleU32(x, y, z));
  TripleU32 r = fb_triple_get(b, 1ULL);
  return r.b;
}

u64 client_push_get_chunk_w1(fixed_buffer<Chunk24, 4> * b, const Chunk24 * src, Chunk24 * out) {
  fb_chunk_init(b);
  fb_chunk_push(b, *src);
  fb_chunk_get_out(b, 0ULL, out);
  return out->words[1];
}

u32 sum_triple_buf_b(const fixed_buffer<TripleU32, 3> * b) {
  u32 acc = 0u;
  u64 n = b->len;
  for (u64 i = 0ULL; i < n; i++) {
    acc += b->data[i].b;
  }
  return acc;
}

// --- 2.4 End-to-end 3-way execution parity driver across all 6 instantiations ---
u64 run_fixedbuf_multi_abi(u64 scratch, u32 seed) {
  auto * b8 = reinterpret_cast<fixed_buffer<u8, 16> *>(scratch);
  auto * b32 = reinterpret_cast<fixed_buffer<u32, 8> *>(scratch + 64ULL);
  auto * bWrap = reinterpret_cast<fixed_buffer<Wrap32<u32>, 8> *>(scratch + 128ULL);
  auto * bBox = reinterpret_cast<fixed_buffer<Box<u32>, 8> *>(scratch + 192ULL);
  auto * bTri = reinterpret_cast<fixed_buffer<TripleU32, 3> *>(scratch + 320ULL);
  auto * bPair = reinterpret_cast<fixed_buffer<PairU64, 4> *>(scratch + 448ULL);
  auto * bChk = reinterpret_cast<fixed_buffer<Chunk24, 4> *>(scratch + 576ULL);
  auto * cSrc = reinterpret_cast<Chunk24 *>(scratch + 704ULL);
  auto * cOut = reinterpret_cast<Chunk24 *>(scratch + 768ULL);
  auto * pPad = reinterpret_cast<PaddedSroa *>(scratch + 832ULL);
  auto * uwb = reinterpret_cast<WordOrBytes *>(scratch + 864ULL);

  pPad->key = 7ULL;
  pPad->tag = 3u;
  uwb->word = 9ULL;

  fb_u8_init(b8);
  fb_u8_push(b8, static_cast<u8>(seed + 1u));
  fb_u8_push(b8, static_cast<u8>(seed + 2u));
  u64 s8 = static_cast<u64>(fb_u8_get(b8, 0ULL)) + static_cast<u64>(fb_u8_get(b8, 1ULL)) +
    fb_u8_size(b8);

  u32 c32 = client_push2_get_u32(b32, seed + 10u, seed + 20u);

  fixed_buffer<Wrap32<u32>, 8>::init(bWrap);
  fb_wrap_push(bWrap, Wrap32<u32>(seed + 5u));
  Wrap32<u32> wr0 = fb_wrap_get(bWrap, 0ULL);
  u32 w0 = wr0.val;

  fb_box_init(bBox);
  fb_box_push(bBox, Box<u32>(seed + 30u, 7u));
  fb_box_push(bBox, Box<u32>(seed + 40u, 8u));
  box_arr_write_tag(scratch + 192ULL, 0ULL, 99u);
  u32 bt0 = box_arr_read_tag(scratch + 192ULL, 0ULL);
  Box<u32> bx1 = fb_box_get(bBox, 1ULL);

  u32 tb1 = client_push2_get_triple_b(bTri, 11u, seed + 50u, 33u);
  bool ok3 = fb_triple_push(bTri, TripleU32(4u, 5u, 6u));
  bool ovf4 = fb_triple_push(bTri, TripleU32(7u, 8u, 9u));
  triple_arr_write_b(scratch + 320ULL, 0ULL, 12u);
  u32 tb0 = triple_arr_read_b(scratch + 320ULL, 0ULL);
  u32 triSumB = sum_triple_buf_b(bTri);

  fixed_buffer<PairU64, 4>::init(bPair);
  fb_pair_push(bPair, PairU64(100ULL, static_cast<u64>(seed) + 200ULL));
  PairU64 pr0 = bPair->get(0ULL);

  cSrc->words[0] = 1000ULL;
  cSrc->words[1] = static_cast<u64>(seed) + 2000ULL;
  cSrc->words[2] = 3000ULL;
  u64 cw1 = client_push_get_chunk_w1(bChk, cSrc, cOut);
  u64 cw2 = chunk_arr_read_w2(scratch + 576ULL, 0ULL);

  return s8 + static_cast<u64>(c32) + static_cast<u64>(w0) +
    static_cast<u64>(bt0) + static_cast<u64>(bx1.val) + static_cast<u64>(bx1.tag) +
    static_cast<u64>(tb1) + (ok3 ? 1ULL : 0ULL) + (ovf4 ? 100ULL : 0ULL) +
    static_cast<u64>(tb0) + static_cast<u64>(triSumB) +
    pr0.lo + pr0.hi + cw1 + cw2 + fb_box_size(bBox) + fb_triple_size(bTri) + fb_chunk_size(bChk) +
    pPad->key + static_cast<u64>(pPad->tag) + uwb->word;
}
"

-- Zero-boilerplate `BytesRep` & `@[framecalc]` synthesis across all 3 ABI classes!
c0_rep_of_record! [Wrap32__t1_Tu32, Box__t1_Tu32, TripleU32, PairU64, PaddedSroa, Chunk24,
  fixed_buffer__t2_Tu32_Vu64_8,
  fixed_buffer__t2_TN9TripleU32_Vu64_3,
  fixed_buffer__t2_TN7Chunk24_Vu64_4]

c0_rep_of_record! WordOrBytes (align := 8) (memOnly := true)

theorem synthesized_rep_metadata_defeq :
    Wrap32__t1_Tu32.rep.size = 4 ∧
      Wrap32__t1_Tu32.rep.align = 4 ∧
      Wrap32__t1_Tu32.rep.abi = AbiClass.regHandle i32 ∧
      Box__t1_Tu32.rep.size = 8 ∧
      Box__t1_Tu32.rep.align = 4 ∧
      Box__t1_Tu32.rep.abi = AbiClass.regHandle i64 ∧
      TripleU32.rep.size = 12 ∧
      TripleU32.rep.align = 4 ∧
      TripleU32.rep.abi = AbiClass.sroa [i32, i32, i32] ∧
      PairU64.rep.size = 16 ∧
      PairU64.rep.align = 8 ∧
      PairU64.rep.abi = AbiClass.sroa [i64, i64] ∧
      PaddedSroa.rep.size = 16 ∧
      PaddedSroa.rep.align = 8 ∧
      PaddedSroa.rep.abi = AbiClass.sroa [i64, i32] ∧
      Chunk24.rep.size = 24 ∧
      Chunk24.rep.align = 8 ∧
      Chunk24.rep.abi = AbiClass.memOnly ∧
      WordOrBytes.rep.size = 8 ∧
      WordOrBytes.rep.abi = AbiClass.memOnly :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. 3-Way Execution Parity (`FlatInterp`, `FastInterp` Unfused/Fused, `PrintC` C99 ASan) -/

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def pilotFullMod : LeanQbe.T.Module :=
  { fns := topoSortFns fixedbuf_pilot_mod_fns.length [] fixedbuf_pilot_mod_fns
    externs := []
    exits := ["c0_abort"] }

#guard pilotFullMod.checkAcyclic == true
#guard pilotFullMod.externs.isEmpty
#guard (PrintC.ppTModule pilotFullMod).isOk
#guard (PrintC.ppTHeader pilotFullMod).isOk

private def expectedMultiAbiScore (seed : Nat) : BitVec 64 :=
  let s8 := (seed + 1) + (seed + 2) + 2
  let c32 := seed + 20
  let w0 := seed + 5
  let bt0 := 99
  let bx1Val := seed + 40
  let bx1Tag := 8
  let tb1 := seed + 50
  let ok3 := 1
  let ovf4 := 0
  let tb0 := 12
  let triSumB := 12 + (seed + 50) + 5
  let prLo := 100
  let prHi := seed + 200
  let cw1 := seed + 2000
  let cw2 := 3000
  let szs := 2 + 3 + 1
  let padMisc := 7 + 3 + 9
  BitVec.ofNat 64 (s8 + c32 + w0 + bt0 + bx1Val + bx1Tag + tb1 + ok3 + ovf4 +
    tb0 + triSumB + prLo + prHi + cw1 + cw2 + szs + padMisc)

private def runFlatPilot (seed : BitVec 32) : IO (BitVec 64) := do
  let m0 : Mem 64 := (List.replicate 2048 (0 : UInt8)).At 0#64
  match interpModule pilotFullMod 200000 "run_fixedbuf_multi_abi" [i64, i32] [i64]
      (64#64, seed, ()) m0 with
  | .ok (r, ()) _ => pure r
  | .ub => throw (IO.userError "FlatInterp: ub")
  | .outOfFuel => throw (IO.userError "FlatInterp: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp: exit {f}")

#eval show IO Unit from do
  for s in [7, 25] do
    let got ← runFlatPilot (BitVec.ofNat 32 s)
    let exp := expectedMultiAbiScore s
    if got != exp then
      throw (IO.userError s!"FlatInterp mismatch for seed={s}: got {got}, expected {exp}")

private def runFastInterpPilot (fused : Bool) (seed : UInt64) : Option (BitVec 64) := do
  let prog ← (FastInterp.RB64.compileModuleOpt pilotFullMod fused fused true).toOption
  let m0 : Mem 64 := (List.replicate 2048 (0 : UInt8)).At 0#64
  let st0 := FastInterp.AVM.init prog "run_fixedbuf_multi_abi" [64, seed] m0
  match FastInterp.AVM.run prog 200000 st0 with
  | .done [r] _ => some (BitVec.ofNat 64 r.toNat)
  | _ => none

#guard runFastInterpPilot false 7 == some (expectedMultiAbiScore 7)
#guard runFastInterpPilot true 7 == some (expectedMultiAbiScore 7)
#guard runFastInterpPilot false 25 == some (expectedMultiAbiScore 25)
#guard runFastInterpPilot true 25 == some (expectedMultiAbiScore 25)

private def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99PilotDriver (exp7 exp25 : Nat) : String :=
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"pilot_c0.h\"\n\n" ++
  "int main(void) {\n" ++
  "  static uint8_t buf[2048];\n" ++
  "  memset(buf, 0, sizeof(buf));\n" ++
  "  uint64_t base = (uint64_t)(uintptr_t)buf;\n" ++
  s!"  if (run_fixedbuf_multi_abi(base, 7u) != {exp7}ULL) return 1;\n" ++
  "  memset(buf, 0, sizeof(buf));\n" ++
  s!"  if (run_fixedbuf_multi_abi(base, 25u) != {exp25}ULL) return 2;\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_rep_poly_2_asan_{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "pilot_c0.h"
    let cPath := tmpDir / "pilot_c0.c"
    let dPath := tmpDir / "driver.c"
    let binPath := tmpDir / "test_bin"
    IO.FS.writeFile hPath (← expectOk (PrintC.ppTHeader pilotFullMod))
    IO.FS.writeFile cPath (← expectOk (PrintC.ppTModule pilotFullMod))
    IO.FS.writeFile dPath (c99PilotDriver
      (expectedMultiAbiScore 7).toNat (expectedMultiAbiScore 25).toNat)
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", tmpDir.toString, "-I", "LeanQbe/T/Runtime"
       , cPath.toString, dPath.toString, "-o", binPath.toString ]
    let _ ← runCmdChecked binPath.toString #[]
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-! ## 4. `arrayBySlice` (`@[frameproc arrayBy]`) & Symbolic-Stride Fallback Proofs -/

theorem fixedbuf_pilot_mod_all_wf : ∀ f ∈ fixedbuf_pilot_mod_fns, f.Wf :=
  fixedbuf_pilot_mod_fns_wf

/-- `arrayBySlice` focuses and reads inner field `.tag` (`+4`) inside `arrayBy Box<u32>.rep`. -/
theorem box_arr_read_tag_wp (Γ : Env) (X : XPost) (base idx : BitVec 64)
    (xs : List Box__t1_Tu32) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : idx.toNat < xs.length)
    (hm : (arrayBy Box__t1_Tu32.rep base xs ⋆ R) m) :
    Func.wp Γ box_arr_read_tag_body (base, idx, ()) m
      (fun r m' => r.1 = (xs[idx.toNat]'hi).tag ∧
        (arrayBy Box__t1_Tu32.rep base xs ⋆ R) m') X := by
  dsimp only [Func.wp, box_arr_read_tag_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨rfl, ?_⟩
      framecalc

/-- `arrayBySlice` focuses, mutates inner field `.tag` (`+4`), and repacks `arrayBy Box<u32>.rep`
with zero manual `arrayBy_focus`/`arrayBy_set` rewrites! -/
theorem box_arr_write_tag_wp (Γ : Env) (X : XPost) (base idx : BitVec 64) (newTag : BitVec 32)
    (xs : List Box__t1_Tu32) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : idx.toNat < xs.length)
    (hm : (arrayBy Box__t1_Tu32.rep base xs ⋆ R) m) :
    Func.wp Γ box_arr_write_tag_body (base, idx, newTag, ()) m
      (fun _ m' =>
        (arrayBy Box__t1_Tu32.rep base
          (xs.set idx.toNat { (xs[idx.toNat]'hi) with tag := newTag }) ⋆ R) m') X := by
  dsimp only [Func.wp, box_arr_write_tag_body]
  sym =>
    fsteps
    tactic =>
      framecalc

/-- Non-power-of-2 stride `12`: `arrayBySlice` reads middle field `.b` (`+4`) of `TripleU32`
with zero `/ 12` or `% 12` goals! -/
theorem triple_arr_read_b_wp (Γ : Env) (X : XPost) (base idx : BitVec 64)
    (xs : List TripleU32) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : idx.toNat < xs.length)
    (hm : (arrayBy TripleU32.rep base xs ⋆ R) m) :
    Func.wp Γ triple_arr_read_b_body (base, idx, ()) m
      (fun r m' => r.1 = (xs[idx.toNat]'hi).b ∧
        (arrayBy TripleU32.rep base xs ⋆ R) m') X := by
  dsimp only [Func.wp, triple_arr_read_b_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨rfl, ?_⟩
      framecalc

/-- Non-power-of-2 stride `12`: `arrayBySlice` writes middle field `.b` (`+4`) and repacks
`arrayBy TripleU32.rep` automatically! -/
theorem triple_arr_write_b_wp (Γ : Env) (X : XPost) (base idx : BitVec 64) (newB : BitVec 32)
    (xs : List TripleU32) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : idx.toNat < xs.length)
    (hm : (arrayBy TripleU32.rep base xs ⋆ R) m) :
    Func.wp Γ triple_arr_write_b_body (base, idx, newB, ()) m
      (fun _ m' =>
        (arrayBy TripleU32.rep base
          (xs.set idx.toNat { (xs[idx.toNat]'hi) with b := newB }) ⋆ R) m') X := by
  dsimp only [Func.wp, triple_arr_write_b_body]
  sym =>
    fsteps
    tactic =>
      framecalc

/-- Stride `24` (`.memOnly` `Chunk24`): `arrayBySlice` reads `words[2]` (`+16`) directly! -/
theorem chunk_arr_read_w2_wp (Γ : Env) (X : XPost) (base idx : BitVec 64)
    (xs : List Chunk24) (R : Mem 64 → Prop) (m : Mem 64)
    (hi : idx.toNat < xs.length)
    (hm : (arrayBy Chunk24.rep base xs ⋆ R) m) :
    Func.wp Γ chunk_arr_read_w2_body (base, idx, ()) m
      (fun r m' => r.1 = (xs[idx.toNat]'hi).words.get 2 ∧
        (arrayBy Chunk24.rep base xs ⋆ R) m') X := by
  dsimp only [Func.wp, chunk_arr_read_w2_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨rfl, ?_⟩
      framecalc

/-- Sub-array slice focusing, `arrayBy_len0` / `arrayBy_len0_of_emp`, and `Rep.atPtr` norm rules
via `framecalc`. -/
theorem arrayBy_subslice_and_empty_framecalc (base : BitVec 64) (xs emptyXs : List TripleU32)
    (u32v : BitVec 32) (pCell : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : 5 ≤ xs.length) (hempty : emptyXs.length = 0)
    (hm : (arrayBy TripleU32.rep base xs ⋆ arrayBy TripleU32.rep base emptyXs ⋆
      Rep.u32.atPtr pCell u32v ⋆ R) m) :
    (arrayBy TripleU32.rep (base + 24#64) ((xs.drop 2).take 3) ⋆
      arrayBy TripleU32.rep base (xs.take 2) ⋆
      arrayBy TripleU32.rep (base + 60#64) (xs.drop 5) ⋆
      arrayBy TripleU32.rep (base + 96#64) ([] : List TripleU32) ⋆
      cell (t := i32) pCell u32v ⋆ R) m := by
  framecalc

/-- Symbolic-stride Layer-B1 fallback: when `(R : Rep α)` is abstract, `arrayBySlice` returns `none`
with zero overhead and `arrayBy_isArray R` + `IsArray.split_mul_at` applies polymorphically. -/
theorem symbolic_stride_fallback {α : Type} (R : Rep α) (base addr : BitVec 64)
    (xs : List α) (k : Nat) (F : Mem 64 → Prop) (m : Mem 64)
    (haddr : addr = base + BitVec.ofNat 64 (R.size * k)) (hk : k < xs.length)
    (hm : (arrayBy R base xs ⋆ F) m) :
    (R.atPtr addr xs[k] ⋆ arrayBy R base (xs.take k) ⋆
      arrayBy R (base + BitVec.ofNat 64 (R.size * k + R.size)) (xs.drop (k + 1)) ⋆ F) m := by
  rw [(arrayBy_isArray R).split_mul_at base addr xs k haddr hk] at hm
  framecalc

/-! ## 5. Uniform Multi-ABI `fixed_buffer<T, N>` Specification Proofs -/

private theorem if_le8_1 : (if 1 ≤ 8 then 8 else 1) = 8 := rfl
private theorem if_le8_4 : (if 4 ≤ 8 then 8 else 4) = 8 := rfl
private theorem if_le8_8 : (if 8 ≤ 8 then 8 else 8) = 8 := rfl

local macro "norm_fb" : tactic =>
  `(tactic| simp only [FixedBufAt, arrayBySlack, fixedBufLenOff, fixedBufBytes, Rep.alignUp,
    bytesRep_u8_size, bytesRep_u32_size, Wrap32__t1_Tu32.bytesRep_size,
    Box__t1_Tu32.bytesRep_size, TripleU32.bytesRep_size, PairU64.bytesRep_size,
    Chunk24.bytesRep_size, bytesRep_u8_align, bytesRep_u32_align,
    Wrap32__t1_Tu32.bytesRep_align, Box__t1_Tu32.bytesRep_align,
    TripleU32.bytesRep_align, PairU64.bytesRep_align, Chunk24.bytesRep_align,
    if_le8_1, if_le8_4, if_le8_8, region_zero_eq, sep_emp,
    Nat.one_mul, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv])

local macro "norm_fb_at" h:ident : tactic =>
  `(tactic| simp only [FixedBufAt, arrayBySlack, fixedBufLenOff, fixedBufBytes, Rep.alignUp,
    bytesRep_u8_size, bytesRep_u32_size, Wrap32__t1_Tu32.bytesRep_size,
    Box__t1_Tu32.bytesRep_size, TripleU32.bytesRep_size, PairU64.bytesRep_size,
    Chunk24.bytesRep_size, bytesRep_u8_align, bytesRep_u32_align,
    Wrap32__t1_Tu32.bytesRep_align, Box__t1_Tu32.bytesRep_align,
    TripleU32.bytesRep_align, PairU64.bytesRep_align, Chunk24.bytesRep_align,
    if_le8_1, if_le8_4, if_le8_8, region_zero_eq, sep_emp,
    Nat.one_mul, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv] at $h:ident)

/-! ### 5.1 `.regHandle i8` (`fixed_buffer<u8, 16>`) -/

theorem fb_u8_init_spec (Γ : Env) :
    FuncSatisfies Γ fb_u8_init_body (fixedBufInitSpec BytesRep.u8 16) := by
  intro (pBuf, ()) m Q X ⟨R_fr, hf, hm, hQ⟩
  obtain ⟨oldLen, hmOpen⟩ := FixedBufAt.open_init_frame BytesRep.u8 16 hf hm
  clear hm
  norm_fb_at hmOpen
  dsimp only [Func.wp, fb_u8_init_body]
  sym =>
    fsteps
    tactic =>
      apply FixedBufAt.close_init_frame BytesRep.u8 16 hf
      norm_fb
      framecalc

theorem fb_u8_size_spec (Γ : Env) :
    FuncSatisfies Γ fb_u8_size_body (fixedBufSizeSpec BytesRep.u8 16) := by
  intro (pBuf, ()) m Q X ⟨xs, R_fr, _, _, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_u8_size_body]
  sym =>
    fsteps
    · tactic => rfl
    · tactic => norm_fb; framecalc

theorem fb_u8_push_spec (Γ : Env) :
    FuncSatisfies Γ fb_u8_push_body (fixedBufPushSpec BytesRep.u8 16) := by
  intro (pBuf, v, ()) m Q X ⟨xs, a, R_fr, hf, hle, hm, hQ⟩
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  have hv : v = a := pureSep_mid_prop hm
  subst hv
  by_cases hlt : xs.length < 16
  · obtain ⟨slot, hmSlot⟩ := FixedBufAt.open_push_arg_frame BytesRep.u8 hf hlt hm
    clear hm
    norm_fb_at hmSlot
    dsimp only [Func.wp, fb_u8_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_true, ↓reduceIte, true_and]
        apply FixedBufAt.close_push_arg_frame BytesRep.u8
        norm_fb
        rw [BitVec.ofNat_add xs.length 1]
        framecalc
  · norm_fb_at hm
    dsimp only [Func.wp, fb_u8_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_false, ↓reduceIte, true_and]
        norm_fb
        framecalc

theorem fb_u8_get_spec (Γ : Env) :
    FuncSatisfies Γ fb_u8_get_body (fixedBufGetSpec BytesRep.u8 16) := by
  intro (pBuf, idx, ()) m Q X ⟨xs, R_fr, _, _, hi, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_u8_get_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨xs[idx.toNat]'hi, ?_⟩
      simp only [List.getElem?_eq_getElem hi]
      norm_fb
      framecalc

/-! ### 5.2 `.regHandle i32` (`fixed_buffer<u32, 8>` and `Wrap32<u32>`) -/

theorem fb_u32_init_spec (Γ : Env) :
    FuncSatisfies Γ fb_u32_init_body (fixedBufInitSpec BytesRep.u32 8) := by
  intro (pBuf, ()) m Q X ⟨R_fr, hf, hm, hQ⟩
  obtain ⟨oldLen, hmOpen⟩ := FixedBufAt.open_init_frame BytesRep.u32 8 hf hm
  clear hm
  norm_fb_at hmOpen
  dsimp only [Func.wp, fb_u32_init_body]
  sym =>
    fsteps
    tactic =>
      apply FixedBufAt.close_init_frame BytesRep.u32 8 hf
      norm_fb
      framecalc

theorem fb_u32_size_spec (Γ : Env) :
    FuncSatisfies Γ fb_u32_size_body (fixedBufSizeSpec BytesRep.u32 8) := by
  intro (pBuf, ()) m Q X ⟨xs, R_fr, _, _, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_u32_size_body]
  sym =>
    fsteps
    · tactic => rfl
    · tactic => norm_fb; framecalc

theorem fb_u32_push_spec (Γ : Env) :
    FuncSatisfies Γ fb_u32_push_body (fixedBufPushSpec BytesRep.u32 8) := by
  intro (pBuf, v, ()) m Q X ⟨xs, a, R_fr, hf, hle, hm, hQ⟩
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  have hv : v = a := pureSep_mid_prop hm
  subst hv
  by_cases hlt : xs.length < 8
  · have hptr := hf.slot_ptr_eq hlt
    obtain ⟨slot, hmSlot⟩ := FixedBufAt.open_push_arg_frame BytesRep.u32 hf hlt hm
    clear hm
    norm_fb_at hmSlot
    norm_fb_at hptr
    rw [← hptr] at hmSlot
    dsimp only [Func.wp, fb_u32_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_true, ↓reduceIte, true_and]
        apply FixedBufAt.close_push_arg_frame BytesRep.u32
        norm_fb
        rw [← hptr, BitVec.ofNat_add xs.length 1]
        framecalc
  · norm_fb_at hm
    dsimp only [Func.wp, fb_u32_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_false, ↓reduceIte, true_and]
        norm_fb
        framecalc

theorem fb_u32_get_spec (Γ : Env) :
    FuncSatisfies Γ fb_u32_get_body (fixedBufGetSpec BytesRep.u32 8) := by
  intro (pBuf, idx, ()) m Q X ⟨xs, R_fr, _, _, hi, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_u32_get_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨xs[idx.toNat]'hi, ?_⟩
      simp only [List.getElem?_eq_getElem hi]
      norm_fb
      framecalc

theorem fb_wrap_push_spec (Γ : Env) :
    FuncSatisfies Γ fb_wrap_push_body (fixedBufPushSpec Wrap32__t1_Tu32.bytesRep 8) := by
  intro (pBuf, v, ()) m Q X ⟨xs, w, R_fr, hf, hle, hm, hQ⟩
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  have hv : v = Wrap32__t1_Tu32.toReg w := pureSep_mid_prop hm
  by_cases hlt : xs.length < 8
  · have hptr := hf.slot_ptr_eq hlt
    obtain ⟨slot, hmSlot⟩ := FixedBufAt.open_push_arg_frame Wrap32__t1_Tu32.bytesRep hf hlt hm
    clear hm
    norm_fb_at hmSlot
    norm_fb_at hptr
    rw [← hptr] at hmSlot
    dsimp only [Func.wp, fb_wrap_push_body]
    sym =>
      fsteps
      tactic =>
        have hw : ({ val := v } : Wrap32__t1_Tu32) = w := by cases w; cases hv; rfl
        simp only [hlt, decide_true, ↓reduceIte, true_and]
        apply FixedBufAt.close_push_arg_frame Wrap32__t1_Tu32.bytesRep
        norm_fb
        rw [← hptr, ← hw, BitVec.ofNat_add xs.length 1]
        framecalc
  · norm_fb_at hm
    dsimp only [Func.wp, fb_wrap_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_false, ↓reduceIte, true_and]
        norm_fb
        framecalc

theorem fb_wrap_get_spec (Γ : Env) :
    FuncSatisfies Γ fb_wrap_get_body (fixedBufGetSpec Wrap32__t1_Tu32.bytesRep 8) := by
  intro (pBuf, idx, ()) m Q X ⟨xs, R_fr, _, _, hi, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_wrap_get_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨xs[idx.toNat]'hi, ?_⟩
      simp only [List.getElem?_eq_getElem hi, Wrap32__t1_Tu32.toReg]
      norm_fb
      framecalc

/-! ### 5.3 `.regHandle i64` Packed 2-Field Struct (`fixed_buffer<Box<u32>, 8>`) -/

theorem fb_box_init_spec (Γ : Env) :
    FuncSatisfies Γ fb_box_init_body (fixedBufInitSpec Box__t1_Tu32.bytesRep 8) := by
  intro (pBuf, ()) m Q X ⟨R_fr, hf, hm, hQ⟩
  obtain ⟨oldLen, hmOpen⟩ := FixedBufAt.open_init_frame Box__t1_Tu32.bytesRep 8 hf hm
  clear hm
  norm_fb_at hmOpen
  dsimp only [Func.wp, fb_box_init_body]
  sym =>
    fsteps
    tactic =>
      apply FixedBufAt.close_init_frame Box__t1_Tu32.bytesRep 8 hf
      norm_fb
      framecalc

theorem fb_box_size_spec (Γ : Env) :
    FuncSatisfies Γ fb_box_size_body (fixedBufSizeSpec Box__t1_Tu32.bytesRep 8) := by
  intro (pBuf, ()) m Q X ⟨xs, R_fr, _, _, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_box_size_body]
  sym =>
    fsteps
    · tactic => rfl
    · tactic => norm_fb; framecalc

private theorem mask_low32_getElem : ∀ j : Fin 64, (4294967295#64)[j.1] = decide (j.1 < 32) := by
  decide

private theorem mask_hi32_getElem :
    ∀ j : Fin 64, (18446744069414584320#64)[j.1] = decide (32 ≤ j.1) := by
  decide

private theorem hi32_mask_shift (v : BitVec 64) :
    (v &&& 18446744069414584320#64 ||| 0#64) >>> 32 = v >>> 32 := by
  rw [BitVec.or_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
  by_cases h : 32 + i < 64
  · have hm : (18446744069414584320#64).getLsbD (32 + i) = true := by
      rw [BitVec.getLsbD_eq_getElem h, mask_hi32_getElem ⟨32 + i, h⟩]
      exact decide_eq_true (Nat.le_add_right 32 i)
    rw [hm, Bool.and_true]
  · simp [show 64 ≤ 32 + i by omega]

private theorem box64_move_repack (v : BitVec 64) :
    ((0#64 ||| BitVec.setWidth 64 (BitVec.setWidth 32 (v &&& 4294967295#64)) &&&
          4294967295#64) &&& 4294967295#64 |||
        (BitVec.setWidth 64 (BitVec.setWidth 32 (v >>> 32 &&& 4294967295#64)) &&&
          4294967295#64) <<< 32) = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hm : (4294967295#64)[i] = decide (i < 32) := mask_low32_getElem ⟨i, hi⟩
  simp [BitVec.getElem_shiftLeft, hm]
  by_cases h32 : i < 32
  · simp [h32]; rfl
  · have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    have hm2 : (4294967295#64)[i - 32] = decide (i - 32 < 32) :=
      mask_low32_getElem ⟨i - 32, by omega⟩
    simp [h32, hsub, hadd, hm2]; rfl

theorem fb_box_push_spec (Γ : Env) :
    FuncSatisfies Γ fb_box_push_body (fixedBufPushSpec Box__t1_Tu32.bytesRep 8) := by
  intro (pBuf, v, ()) m Q X ⟨xs, bx, R_fr, hf, hle, hm, hQ⟩
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  have hv : v = Box__t1_Tu32.toReg bx := pureSep_mid_prop hm
  by_cases hlt : xs.length < 8
  · have hptr := hf.slot_ptr_eq hlt
    obtain ⟨slot, hmSlot⟩ := FixedBufAt.open_push_arg_frame Box__t1_Tu32.bytesRep hf hlt hm
    clear hm
    norm_fb_at hmSlot
    norm_fb_at hptr
    rw [← hptr] at hmSlot
    dsimp only [Func.wp, fb_box_push_body]
    sym =>
      fsteps
      tactic =>
        rw [hi32_mask_shift v, box64_move_repack v] at *
        simp only [hlt, decide_true, ↓reduceIte, true_and]
        apply FixedBufAt.close_push_arg_frame Box__t1_Tu32.bytesRep
        norm_fb
        rw [Box__t1_Tu32.rep_atPtr_eq, ← hptr, ← Box__t1_Tu32.toBytes_toReg bx, ← hv,
          BitVec.ofNat_add xs.length 1]
        framecalc
  · norm_fb_at hm
    dsimp only [Func.wp, fb_box_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_false, ↓reduceIte, true_and]
        norm_fb
        framecalc

theorem fb_box_get_spec (Γ : Env) :
    FuncSatisfies Γ fb_box_get_body (fixedBufGetSpec Box__t1_Tu32.bytesRep 8) := by
  intro (pBuf, idx, ()) m Q X ⟨xs, R_fr, _, _, hi, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_box_get_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨xs[idx.toNat]'hi, ?_⟩
      dsimp only [Box__t1_Tu32.toReg] at *
      simp only [List.getElem?_eq_getElem hi]
      norm_fb
      framecalc

/-! ### 5.4 `.sroa [i32, i32, i32]` Stride-12 + Padded `len` (`fixed_buffer<TripleU32, 3>`) -/

theorem fb_triple_init_spec (Γ : Env) :
    FuncSatisfies Γ fb_triple_init_body (fixedBufInitSpec TripleU32.bytesRep 3) := by
  intro (pBuf, ()) m Q X ⟨R_fr, hf, hm, hQ⟩
  obtain ⟨oldLen, hmOpen⟩ := FixedBufAt.open_init_frame TripleU32.bytesRep 3 hf hm
  clear hm
  norm_fb_at hmOpen
  dsimp only [Func.wp, fb_triple_init_body]
  sym =>
    fsteps
    tactic =>
      apply FixedBufAt.close_init_frame TripleU32.bytesRep 3 hf
      norm_fb
      framecalc

theorem fb_triple_size_spec (Γ : Env) :
    FuncSatisfies Γ fb_triple_size_body (fixedBufSizeSpec TripleU32.bytesRep 3) := by
  intro (pBuf, ()) m Q X ⟨xs, R_fr, _, _, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_triple_size_body]
  sym =>
    fsteps
    · tactic => rfl
    · tactic => norm_fb; framecalc

theorem fb_triple_push_spec (Γ : Env) :
    FuncSatisfies Γ fb_triple_push_body (fixedBufPushSpec TripleU32.bytesRep 3) := by
  intro (pBuf, va, vb, vc, ()) m Q X ⟨xs, tr, R_fr, hf, hle, hm, hQ⟩
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  have hregs : (va, vb, vc, ()) = TripleU32.toRegs tr := pureSep_mid_prop hm
  by_cases hlt : xs.length < 3
  · have hptr := hf.slot_ptr_eq hlt
    obtain ⟨slot, hmSlot⟩ := FixedBufAt.open_push_arg_frame TripleU32.bytesRep hf hlt hm
    clear hm
    norm_fb_at hmSlot
    norm_fb_at hptr
    rw [← hptr] at hmSlot
    dsimp only [Func.wp, fb_triple_push_body]
    sym =>
      fsteps
      tactic =>
        have htr : ({ a := va, b := vb, c := vc } : TripleU32) = tr := by
          cases tr; simp [TripleU32.toRegs] at hregs; obtain ⟨rfl, rfl, rfl⟩ := hregs; rfl
        simp only [hlt, decide_true, ↓reduceIte, true_and]
        apply FixedBufAt.close_push_arg_frame TripleU32.bytesRep
        norm_fb
        rw [← hptr, ← htr, BitVec.ofNat_add xs.length 1]
        framecalc
  · norm_fb_at hm
    dsimp only [Func.wp, fb_triple_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_false, ↓reduceIte, true_and]
        norm_fb
        framecalc

theorem fb_triple_get_spec (Γ : Env) :
    FuncSatisfies Γ fb_triple_get_body (fixedBufGetSpec TripleU32.bytesRep 3) := by
  intro (pBuf, idx, ()) m Q X ⟨xs, R_fr, _, _, hi, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_triple_get_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨xs[idx.toNat]'hi, ?_⟩
      simp only [List.getElem?_eq_getElem hi, TripleU32.toRegs]
      norm_fb
      framecalc

/-! ### 5.5 `.memOnly` 24B Aggregate (`fixed_buffer<Chunk24, 4>`) -/

theorem fb_chunk_init_spec (Γ : Env) :
    FuncSatisfies Γ fb_chunk_init_body (fixedBufInitSpec Chunk24.bytesRep 4) := by
  intro (pBuf, ()) m Q X ⟨R_fr, hf, hm, hQ⟩
  obtain ⟨oldLen, hmOpen⟩ := FixedBufAt.open_init_frame Chunk24.bytesRep 4 hf hm
  clear hm
  norm_fb_at hmOpen
  dsimp only [Func.wp, fb_chunk_init_body]
  sym =>
    fsteps
    tactic =>
      apply FixedBufAt.close_init_frame Chunk24.bytesRep 4 hf
      norm_fb
      framecalc

theorem fb_chunk_size_spec (Γ : Env) :
    FuncSatisfies Γ fb_chunk_size_body (fixedBufSizeSpec Chunk24.bytesRep 4) := by
  intro (pBuf, ()) m Q X ⟨xs, R_fr, _, _, hm, hQ⟩
  norm_fb_at hm
  dsimp only [Func.wp, fb_chunk_size_body]
  sym =>
    fsteps
    · tactic => rfl
    · tactic => norm_fb; framecalc

private theorem chunk24_overwrite_all (old src : Chunk24) :
    { words := ((old.words.set 0 (src.words.get 0)).set 1 (src.words.get 1)).set 2
        (src.words.get 2) : Chunk24 } = src := by
  rcases src with ⟨⟨ws, hlen⟩⟩
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hlen; done)
  rcases old with ⟨⟨ows, ohlen⟩⟩
  rcases ows with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | _⟩⟩⟩ <;> try (simp at ohlen; done)
  rfl

theorem fb_chunk_push_spec (Γ : Env) :
    FuncSatisfies Γ fb_chunk_push_body (fixedBufPushSpec Chunk24.bytesRep 4) := by
  intro (pBuf, pSrc, ()) m Q X ⟨xs, chk, R_fr, hf, hle, hm, hQ⟩
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  by_cases hlt : xs.length < 4
  · have hptr := hf.slot_ptr_eq hlt
    obtain ⟨slot, hmSlot⟩ := FixedBufAt.open_push_arg_frame Chunk24.bytesRep hf hlt hm
    clear hm
    norm_fb_at hmSlot
    norm_fb_at hptr
    rw [← hptr] at hmSlot
    dsimp only [Func.wp, fb_chunk_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_true, ↓reduceIte, true_and]
        rw [chunk24_overwrite_all slot chk] at *
        apply FixedBufAt.close_push_arg_frame Chunk24.bytesRep
        norm_fb
        rw [← hptr, BitVec.ofNat_add xs.length 1]
        framecalc
  · norm_fb_at hm
    dsimp only [Func.wp, fb_chunk_push_body]
    sym =>
      fsteps
      tactic =>
        simp only [hlt, decide_false, ↓reduceIte, true_and]
        norm_fb
        framecalc

theorem fb_chunk_get_out_spec (Γ : Env) :
    FuncSatisfies Γ fb_chunk_get_out_body (fixedBufGetSpec Chunk24.bytesRep 4) := by
  intro (pBuf, idx, pOut, ()) m Q X ⟨xs, R_fr, _, _, hi, hm, hQ⟩
  have hmReg : (region pOut 24 ⋆ (FixedBufAt Chunk24.bytesRep 4 pBuf xs ⋆ R_fr)) m := by
    framecalc
  clear hm
  obtain ⟨oldOut, hmOpen⟩ := Chunk24.bytesRep.of_region_frame hmReg
  clear hmReg
  norm_fb_at hmOpen
  dsimp only [Func.wp, fb_chunk_get_out_body]
  sym =>
    fsteps
    tactic =>
      rw [chunk24_overwrite_all oldOut (xs[idx.toNat]'hi)] at *
      refine ⟨xs[idx.toNat]'hi, ?_⟩
      simp only [List.getElem?_eq_getElem hi, Chunk24.rep_outPtrOf_eq]
      norm_fb
      framecalc

/-! ### 5.6 Go/No-Go Checkpoint #1: 4th+ `T` (`PairU64`) in `<= 25` LOC & `< 50k` Heartbeats -/

set_option maxHeartbeats 50000 in
theorem fb_pair_push_spec (Γ : Env) :
    FuncSatisfies Γ fb_pair_push_body (fixedBufPushSpec PairU64.bytesRep 4) := by
  intro (pBuf, vlo, vhi, ()) m Q X ⟨xs, pr, R_fr, hf, hle, hm, hQ⟩
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  have hr : (vlo, vhi, ()) = PairU64.toRegs pr := pureSep_mid_prop hm
  by_cases hlt : xs.length < 4
  · have hptr := hf.slot_ptr_eq hlt
    obtain ⟨slot, hmSlot⟩ := FixedBufAt.open_push_arg_frame PairU64.bytesRep hf hlt hm
    clear hm; norm_fb_at hmSlot; norm_fb_at hptr; rw [← hptr] at hmSlot
    dsimp only [Func.wp, fb_pair_push_body]
    sym =>
      fsteps
      tactic =>
        have hpr : ({ lo := vlo, hi := vhi } : PairU64) = pr := by
          cases pr; simp [PairU64.toRegs] at hr; obtain ⟨rfl, rfl⟩ := hr; rfl
        simp only [hlt, decide_true, ↓reduceIte, true_and]
        apply FixedBufAt.close_push_arg_frame PairU64.bytesRep
        norm_fb; rw [← hptr, ← hpr, BitVec.ofNat_add xs.length 1]; framecalc
  · norm_fb_at hm; dsimp only [Func.wp, fb_pair_push_body]
    sym =>
      fsteps
      tactic => simp only [hlt, decide_false, ↓reduceIte, true_and]; norm_fb; framecalc

/-! ### 5.7 `c0_record_bytes!` ↔ `FixedBufAt` & `region` Bridges -/

theorem record_to_fixedBufAt_bridges (p1 p2 p3 : BitVec 64)
    (bU32 : fixed_buffer__t2_Tu32_Vu64_8)
    (bTri : fixed_buffer__t2_TN9TripleU32_Vu64_3)
    (bChk : fixed_buffer__t2_TN7Chunk24_Vu64_4)
    (hf1 : FixedBufFits BytesRep.u32 8 p1) (hl1 : bU32.len.toNat ≤ 8)
    (hf2 : FixedBufFits TripleU32.bytesRep 3 p2) (hl2 : bTri.len.toNat ≤ 3)
    (hf3 : FixedBufFits Chunk24.bytesRep 4 p3) (hl3 : bChk.len.toNat ≤ 4)
    (m1 m2 m3 : Mem 64)
    (hm1 : Eq (bU32.At p1) m1) (hm2 : Eq (bTri.At p2) m2) (hm3 : Eq (bChk.At p3) m3) :
    FixedBufAt BytesRep.u32 8 p1 (bU32.data.toList.take bU32.len.toNat) m1 ∧
      FixedBufAt TripleU32.bytesRep 3 p2 (bTri.data.toList.take bTri.len.toNat) m2 ∧
      FixedBufAt Chunk24.bytesRep 4 p3 (bChk.data.toList.take bChk.len.toNat) m3 ∧
      region p2 (fixedBufBytes 12 3) m2 := by
  have h1 : FixedBufAt BytesRep.u32 8 p1 (bU32.data.toList.take bU32.len.toNat) m1 :=
    FixedBufAt.of_record_unpadded BytesRep.u32 p1 bU32.data bU32.len hf1 hl1 rfl rfl hm1
  have h2 : FixedBufAt TripleU32.bytesRep 3 p2 (bTri.data.toList.take bTri.len.toNat) m2 :=
    FixedBufAt.of_record_padded TripleU32.bytesRep p2 bTri.data
      (Int.toBytes 4 bTri._pad0.toInt) bTri.len hf2 hl2 (Int.toBytes_length 4 _) rfl hm2
  have h3 : FixedBufAt Chunk24.bytesRep 4 p3 (bChk.data.toList.take bChk.len.toNat) m3 :=
    FixedBufAt.of_record_unpadded Chunk24.bytesRep p3 bChk.data bChk.len hf3 hl3 rfl rfl hm3
  have htk2 : (bTri.data.toList.take bTri.len.toNat).length ≤ 3 := by
    rw [List.length_take]; omega
  exact ⟨h1, h2, h3, FixedBufAt.to_region TripleU32.bytesRep hf2 htk2 h2⟩

/-! ## 6. Modular `fcall_rep` Multi-Call Clients & `fwhile_rep` Struct-Array Loop -/

/-- Modular client verification via `fcall_rep` chaining `init → push → push → get` (`u32`). -/
theorem client_push2_get_u32_wp (Γ : Env) (X : XPost) (pBuf : BitVec 64) (x y : BitVec 32)
    (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hInit : EnvHas Γ "fb_u32_init" (fixedBufInitSpec BytesRep.u32 8))
    (hPush : EnvHas Γ "fb_u32_push" (fixedBufPushSpec BytesRep.u32 8))
    (hGet : EnvHas Γ "fb_u32_get" (fixedBufGetSpec BytesRep.u32 8))
    (hf : FixedBufFits BytesRep.u32 8 pBuf)
    (hm : (region pBuf 40 ⋆ R_fr) m) :
    Func.wp Γ client_push2_get_u32_body (pBuf, x, y, ()) m
      (fun r m' => r.1 = y ∧ (FixedBufAt BytesRep.u32 8 pBuf [x, y] ⋆ R_fr) m') X := by
  dsimp only [Func.wp, client_push2_get_u32_body]
  sym =>
    fcall_rep
    fcall_rep
    fcall_rep
    fcall_rep
    fsteps
    tactic =>
      refine ⟨by grind, ?_⟩
      framecalc

/-- Modular client verification via `fcall_rep` chaining 3-GPR `.sroa` `TripleU32` calls. -/
theorem client_push2_get_triple_b_wp (Γ : Env) (X : XPost) (pBuf : BitVec 64)
    (x y z : BitVec 32) (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hInit : EnvHas Γ "fb_triple_init" (fixedBufInitSpec TripleU32.bytesRep 3))
    (hPush : EnvHas Γ "fb_triple_push" (fixedBufPushSpec TripleU32.bytesRep 3))
    (hGet : EnvHas Γ "fb_triple_get" (fixedBufGetSpec TripleU32.bytesRep 3))
    (hf : FixedBufFits TripleU32.bytesRep 3 pBuf)
    (hm : (region pBuf 48 ⋆ R_fr) m) :
    Func.wp Γ client_push2_get_triple_b_body (pBuf, x, y, z, ()) m
      (fun r m' => r.1 = y ∧
        (FixedBufAt TripleU32.bytesRep 3 pBuf
          [⟨1#32, 2#32, 3#32⟩, ⟨x, y, z⟩] ⋆ R_fr) m') X := by
  dsimp only [Func.wp, client_push2_get_triple_b_body]
  sym =>
    fcall_rep hInit
    fcall_rep hPush
    fcall_rep hPush
    fcall_rep hGet
    fsteps
    tactic =>
      refine ⟨by subst_vars; rfl, ?_⟩
      dsimp only [TripleU32.fromRegs] at *
      framecalc

/-- Modular client verification via `fcall_rep` chaining `.memOnly` `Chunk24` (`push_ref` +
`get_out` with `outSlot` `region pOut 24` → `Eq (src.At pOut)`!). -/
theorem client_push_get_chunk_w1_wp (Γ : Env) (X : XPost) (pBuf pSrc pOut : BitVec 64)
    (src : Chunk24) (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hInit : EnvHas Γ "fb_chunk_init" (fixedBufInitSpec Chunk24.bytesRep 4))
    (hPush : EnvHas Γ "fb_chunk_push" (fixedBufPushSpec Chunk24.bytesRep 4))
    (hGet : EnvHas Γ "fb_chunk_get_out" (fixedBufGetSpec Chunk24.bytesRep 4))
    (hf : FixedBufFits Chunk24.bytesRep 4 pBuf)
    (hm : (region pBuf 104 ⋆ Eq (src.At pSrc) ⋆ region pOut 24 ⋆ R_fr) m) :
    Func.wp Γ client_push_get_chunk_w1_body (pBuf, pSrc, pOut, ()) m
      (fun r m' => r.1 = src.words.get 1 ∧
        (FixedBufAt Chunk24.bytesRep 4 pBuf [src] ⋆
          Eq (src.At pSrc) ⋆ Eq (src.At pOut) ⋆ R_fr) m') X := by
  dsimp only [Func.wp, client_push_get_chunk_w1_body]
  sym =>
    fcall_rep hInit
    fcall_rep hPush
    fcall_rep hGet
    tactic =>
      subst_vars
      simp only [Chunk24.rep_outPtrOf_eq] at *
      sym =>
        fsteps
        tactic =>
          refine ⟨rfl, ?_⟩
          framecalc

/-- Prefix sum of `.b` fields over `List TripleU32`. -/
def sumTriplePrefixB (xs : List TripleU32) (k : Nat) : BitVec 32 :=
  (xs.take k).foldl (fun acc t => acc + t.b) 0#32

private theorem sumTriplePrefixB_succ {xs : List TripleU32} {k : Nat} (hk : k < xs.length) :
    sumTriplePrefixB xs (k + 1) = sumTriplePrefixB xs k + (xs[k]'hk).b := by
  simp only [sumTriplePrefixB, List.take_succ_eq_append_getElem hk, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- `fwhile_rep` + `arrayBySlice` loop verification over `fixed_buffer<TripleU32, 3>`:
unboxes `FixedBufFits` inside the loop body automatically and reads `.b` (`+4`) at stride `12`
with zero manual index division lemmas! -/
theorem sum_triple_buf_b_wp (Γ : Env) (X : XPost) (pBuf : BitVec 64)
    (xs : List TripleU32) (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hf : FixedBufFits TripleU32.bytesRep 3 pBuf) (hle : xs.length ≤ 3)
    (hm : (FixedBufAt TripleU32.bytesRep 3 pBuf xs ⋆ R_fr) m) :
    Func.wp Γ sum_triple_buf_b_body (pBuf, ()) m
      (fun r m' =>
        r.1 = sumTriplePrefixB xs xs.length ∧
        (FixedBufAt TripleU32.bytesRep 3 pBuf xs ⋆ R_fr) m') X := by
  have htn : (BitVec.ofNat 64 xs.length).toNat = xs.length := hf.len_toNat hle
  norm_fb_at hm
  dsimp only [Func.wp, sum_triple_buf_b_body]
  sym =>
    fsteps
    tactic =>
      fwhile_rep
        (proj := fun st : BitVec 32 × BitVec 64 => (st.1, st.2, ()))
        (μ := fun st => xs.length - st.2.toNat)
        (inv := fun st => st.2.toNat ≤ xs.length ∧ st.1 = sumTriplePrefixB xs st.2.toNat)
        (mem := fun _ => emp)
        (R := arrayBy TripleU32.rep pBuf xs ⋆
          region (pBuf + BitVec.ofNat 64 (12 * xs.length)) (12 * (3 - xs.length)) ⋆
          region (pBuf + 36#64) 4 ⋆
          cell64 (pBuf + 40#64) (BitVec.ofNat 64 xs.length) ⋆ R_fr)
      · rename_i J hJ
        simp only [wp]
        apply hJ (0#32, 0#64) m ⟨Nat.zero_le _, rfl⟩
        framecalc
      · rename_i st ml hml hBack hiLe hAcc
        rcases st with ⟨acc, i⟩
        dsimp only [] at hiLe hAcc hBack ⊢
        subst hAcc
        sym =>
          fsteps
          · tactic =>
              have hiLt : i.toNat < xs.length := by c0_grind
              apply hBack (_, _) ml
              · c0_grind
              · refine ⟨by c0_grind, ?_⟩
                dsimp only []
                have hi1 : (i + BitVec.ofNat 64 1).toNat = i.toNat + 1 := by c0_grind
                rw [hi1, sumTriplePrefixB_succ hiLt]
              · exact hml
          · tactic =>
              have heq : i.toNat = xs.length := by c0_grind
              refine ⟨by rw [heq], ?_⟩
              norm_fb
              framecalc

/-! ## 7. `#assert_std3` & Comprehensive `AxiomAudit` (`<= std3`) -/

/-- Exported headline witness chaining all `REP-POLY-2` theorems for `audit_axioms`
(`level := .exported`) while preserving 100% private imports per M6. -/
public theorem rep_poly_2_fixedbuf_pilot_std3 : True :=
  let _ := @synthesized_rep_metadata_defeq
  let _ := @fixedbuf_pilot_mod_all_wf
  let _ := @box_arr_read_tag_wp
  let _ := @box_arr_write_tag_wp
  let _ := @triple_arr_read_b_wp
  let _ := @triple_arr_write_b_wp
  let _ := @chunk_arr_read_w2_wp
  let _ := @arrayBy_subslice_and_empty_framecalc
  let _ := @symbolic_stride_fallback
  let _ := @fb_u8_init_spec
  let _ := @fb_u8_size_spec
  let _ := @fb_u8_push_spec
  let _ := @fb_u8_get_spec
  let _ := @fb_u32_init_spec
  let _ := @fb_u32_size_spec
  let _ := @fb_u32_push_spec
  let _ := @fb_u32_get_spec
  let _ := @fb_wrap_push_spec
  let _ := @fb_wrap_get_spec
  let _ := @fb_box_init_spec
  let _ := @fb_box_size_spec
  let _ := @fb_box_push_spec
  let _ := @fb_box_get_spec
  let _ := @fb_triple_init_spec
  let _ := @fb_triple_size_spec
  let _ := @fb_triple_push_spec
  let _ := @fb_triple_get_spec
  let _ := @fb_chunk_init_spec
  let _ := @fb_chunk_size_spec
  let _ := @fb_chunk_push_spec
  let _ := @fb_chunk_get_out_spec
  let _ := @fb_pair_push_spec
  let _ := @record_to_fixedBufAt_bridges
  let _ := @client_push2_get_u32_wp
  let _ := @client_push2_get_triple_b_wp
  let _ := @client_push_get_chunk_w1_wp
  let _ := @sum_triple_buf_b_wp
  trivial

#assert_std3 box_arr_write_tag_wp
#assert_std3 triple_arr_write_b_wp
#assert_std3 chunk_arr_read_w2_wp
#assert_std3 fb_u8_push_spec
#assert_std3 fb_u32_push_spec
#assert_std3 fb_box_push_spec
#assert_std3 fb_triple_push_spec
#assert_std3 fb_chunk_push_spec
#assert_std3 fb_chunk_get_out_spec
#assert_std3 fb_pair_push_spec
#assert_std3 client_push2_get_u32_wp
#assert_std3 client_push2_get_triple_b_wp
#assert_std3 client_push_get_chunk_w1_wp
#assert_std3 sum_triple_buf_b_wp
#assert_std3 rep_poly_2_fixedbuf_pilot_std3

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

private meta def allRepPoly2Theorems : List Name :=
  [ ``le_fixedBufLenOff
  , ``fixedBufLenOff_lt_add8
  , ``fixedBufLenOff_dvd8
  , ``FixedBufFits.cap_lt
  , ``FixedBufFits.data_le
  , ``FixedBufFits.len_toNat
  , ``FixedBufFits.slot_ptr_eq
  , ``arrayBySlack_nil
  , ``arrayBySlack_full
  , ``arrayBySlack_peel_slot
  , ``arrayBySlack_open_slot_frame
  , ``arrayBySlack_snoc
  , ``arrayBySlack_to_region
  , ``c0Arr_to_arrayBySlack
  , ``FixedBufAt.open_init_frame
  , ``FixedBufAt.close_init_frame
  , ``FixedBufAt.open_push_slot_frame
  , ``FixedBufAt.close_push_slot_frame
  , ``pureSep_mid_prop
  , ``FixedBufAt.open_push_arg_frame
  , ``FixedBufAt.close_push_arg_frame
  , ``FixedBufAt.to_region
  , ``FixedBufAt.of_record_padded
  , ``FixedBufAt.of_record_unpadded
  , ``arrayBy_isArray
  , ``arrayBy_isArray_of
  , ``bv64_base_eq_add_mul_zero
  , ``bv64_mul_ofNat_uncond
  , ``bv64_add_mul_ofNat_eq
  , ``bv64_add_ofNat_mul_eq
  , ``bv64_add_stride1_eq
  , ``bv64_add_shl_nat_eq
  , ``bv64_add_shl_bv_eq
  , ``repElem_eq_bytes
  , ``arrayBy_len0
  , ``arrayBy_len0_of_emp
  , ``pureSep_to_emp
  , ``pureSep_of_emp
  , ``scalar_atPtr_eq
  , ``u8_atPtr_norm
  , ``u16_atPtr_norm
  , ``u32_atPtr_norm
  , ``u64_atPtr_norm
  , ``f32_atPtr_norm
  , ``f64_atPtr_norm
  , ``bool_atPtr_norm
  , ``unit_atPtr_norm
  , ``mkRegHandle_atPtr_eq
  , ``mkSroa_atPtr_eq
  , ``mkMemOnly_atPtr_eq
  , ``mkMemOnly_argPred_eq
  , ``scalar_argPred_bwd
  , ``scalar_argPred_of_eq
  , ``scalar_argPred_to_emp
  , ``u8_argPred_bwd
  , ``u8_argPred_of_eq
  , ``u8_argPred_to_emp
  , ``u16_argPred_bwd
  , ``u16_argPred_of_eq
  , ``u16_argPred_to_emp
  , ``u32_argPred_bwd
  , ``u32_argPred_of_eq
  , ``u32_argPred_to_emp
  , ``u64_argPred_bwd
  , ``u64_argPred_of_eq
  , ``u64_argPred_to_emp
  , ``bool_argPred_bwd
  , ``bool_argPred_of_eq
  , ``bool_argPred_to_emp
  , ``unit_argPred_bwd
  , ``unit_argPred_to_emp
  , ``u8_outSlot_norm
  , ``u16_outSlot_norm
  , ``u32_outSlot_norm
  , ``u64_outSlot_norm
  , ``f32_outSlot_norm
  , ``f64_outSlot_norm
  , ``bool_outSlot_norm
  , ``unit_outSlot_norm
  , ``bytesRep_u8_size
  , ``bytesRep_u16_size
  , ``bytesRep_u32_size
  , ``bytesRep_u64_size
  , ``bytesRep_f32_size
  , ``bytesRep_f64_size
  , ``bytesRep_bool_size
  , ``bytesRep_unit_size
  , ``strip_pureSep_atom
  , ``strip_pureSep_left
  , ``strip_pureSep_left_emp
  , ``strip_pureSep_right
  , ``strip_pureSep_right_emp
  , ``synthesized_rep_metadata_defeq
  , ``fixedbuf_pilot_mod_all_wf
  , ``box_arr_read_tag_wp
  , ``box_arr_write_tag_wp
  , ``triple_arr_read_b_wp
  , ``triple_arr_write_b_wp
  , ``chunk_arr_read_w2_wp
  , ``arrayBy_subslice_and_empty_framecalc
  , ``symbolic_stride_fallback
  , ``fb_u8_init_spec
  , ``fb_u8_size_spec
  , ``fb_u8_push_spec
  , ``fb_u8_get_spec
  , ``fb_u32_init_spec
  , ``fb_u32_size_spec
  , ``fb_u32_push_spec
  , ``fb_u32_get_spec
  , ``fb_wrap_push_spec
  , ``fb_wrap_get_spec
  , ``fb_box_init_spec
  , ``fb_box_size_spec
  , ``fb_box_push_spec
  , ``fb_box_get_spec
  , ``fb_triple_init_spec
  , ``fb_triple_size_spec
  , ``fb_triple_push_spec
  , ``fb_triple_get_spec
  , ``fb_chunk_init_spec
  , ``fb_chunk_size_spec
  , ``fb_chunk_push_spec
  , ``fb_chunk_get_out_spec
  , ``fb_pair_push_spec
  , ``record_to_fixedBufAt_bridges
  , ``client_push2_get_u32_wp
  , ``client_push2_get_triple_b_wp
  , ``client_push_get_chunk_w1_wp
  , ``sum_triple_buf_b_wp
  , ``rep_poly_2_fixedbuf_pilot_std3
  ]

#eval show MetaM Unit from do
  checkAllowedAxioms allRepPoly2Theorems
  checkDeclsStd3 allRepPoly2Theorems

end

end LeanQbeTest.T.RepPolyFixedBufPilotTest
