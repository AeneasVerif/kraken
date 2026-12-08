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
import LeanQbe.T.Logic.Rep.FrameCalcTactics
import LeanQbe.T.Logic.Rep.RecordElab
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.Std.Alloc.Spec.Base
import LeanQbe.T.Std.Alloc.Spec.Buddy
import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.AllocCert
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
meta import LeanQbe.T.Logic.Rep.FrameCalcTactics
meta import LeanQbe.T.Logic.Rep.RecordElab
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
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
# Representation-Polymorphic `FunctorSpec` + `OwnedRep` Multi-ABI Pilots
  (`RepPolyFunctorOwnedPilotTest`)

Leaf verification suite (`rdeps == 0`, M6 private imports only, `<= std3`) covering `REP-POLY-3`:
1. Architecture-isolation & zero-meta import closure audit for
   `Rep.{Tup,Core,Array,Slice,Functor,Owned}`.
2. Pass-0.6 C++0 multi-ABI `FunctorSpec` (`DefaultLess`, `AddConst`, `MulConst`, `Compose`,
   `Adder`, `BoundedAdder`, `BoxTagAdder`, `TripleBMixer`, `ChunkWord0Adder`, `Stats`, `PolyAcc`),
   higher-order templates (`for_each_fn`, `for_each_ref`, `map_span`, variadic C++17 comma-fold
   `apply_all_ref`, modular external callback), and multi-ABI `OwnedRep` RAII types (`.regHandle`
   `ScopedCounter`, 4-GPR `.sroa` `dyn_buffer<T>` across `u32`/`u64`/`TripleU32`/`Chunk24`, and
   48B `.memOnly` `MemDynBuf<u32>`).
3. 3-way execution parity (`FlatInterp`, unfused & fused `FastInterp`, `PrintC` C99 ASan+UBSan)
   linked with `c0AllocMod` (`27` functions) + 0-leak `C0Heap` runtime audit.
4. Uniform `FunctorSpec`, `CmpSpec`, `forEachConstSpec`, `forEachRefSpec`, `mapSpanConstSpec`,
   and `applyAllRefSpec` WP proofs (`<= std3`, default `200k` heartbeats).
5. Multi-ABI `OwnedRep` (`moveRegSpec`, `dtorValSpec`, `movePtrSpec`, `dtorMemSpec`, `condOwned`,
   `RaiiStack` LIFO unwinding, `dropArrayRel`) and `dyn_buffer<T>` WP proofs + 0-leak scope
   lifecycle (`dyn_buf_sum_moved_u32`).
6. Closed whole-module `SegCert` + `ModuleOk` (`c0AllocMod` + `REP-POLY-3` verified functions,
   `0` externs, `<= std3`) + `#assert_std3` + `AxiomAudit`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.RepPolyFunctorOwnedPilotTest

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Src.PageBuddy LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Buddy LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.AllocCert
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

/-! ## 1. Architecture-Isolation & Zero-Meta `Rep.{Tup,Core,Array,Slice,Functor,Owned}` Guard -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show CoreM Unit from do
  checkEnvNoArmOrVll "RepPolyFunctorOwnedPilotTest"
  checkEnvNoX64OrVll "RepPolyFunctorOwnedPilotTest"
  let env ← getEnv
  for modName in [`LeanQbe.T.Logic.Rep.Tup, `LeanQbe.T.Logic.Rep.Core,
                  `LeanQbe.T.Logic.Rep.Array, `LeanQbe.T.Logic.Rep.Slice,
                  `LeanQbe.T.Logic.Rep.Functor, `LeanQbe.T.Logic.Rep.Owned] do
    let some idx := env.header.moduleNames.idxOf? modName
      | throwError "missing module {modName} in import header"
    let mdata := env.header.moduleData[idx]!
    for imp in mdata.imports do
      if imp.module == `Lean || imp.module.toString.startsWith "Lean." then
        throwError "{modName} unexpectedly imports Lean meta module {imp.module}"

end

/-! ## 2. Pass-0.6 C++0 Multi-ABI `FunctorSpec` + `OwnedRep` + `for_each` + `dyn_buffer` -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) rep3_pilot_mod
    [Box__t1_Tu32, TripleU32, Chunk24, DefaultLess__t1_Tu32, DefaultLess__t1_Tu64,
     AddConst, MulConst, Compose__t2_TN8AddConst_TN8MulConst,
     Adder, BoundedAdder, BoxTagAdder, TripleBMixer, ChunkWord0Adder, Stats, PolyAcc] "
extern \"C\" {
  u64 c0_calloc(void * h, u64 count, u64 elem_size);
  void c0_free(void * h, u64 p);
}
template<typename T> struct ElemOps {
  static inline void store(T * dst, T v) { *dst = v; }
  static inline T load(const T * src) { return *src; }
  static inline void copy(T * dst, const T & src) { *dst = src; }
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
template<> struct ElemOps<TripleU32> {
  static inline void store(TripleU32 * d, TripleU32 v) { d->a = v.a; d->b = v.b; d->c = v.c; }
  static inline TripleU32 load(const TripleU32 * s) { return TripleU32(s->a, s->b, s->c); }
  static inline void copy(TripleU32 * d, const TripleU32 & s) {
    d->a = s.a; d->b = s.b; d->c = s.c;
  }
};
struct Chunk24 { u64 words[3]; };
template<> struct ElemOps<Chunk24> {
  static inline void copy(Chunk24 * d, const Chunk24 & s) {
    d->words[0] = s.words[0]; d->words[1] = s.words[1]; d->words[2] = s.words[2];
  }
};
template<typename T> struct DefaultLess {
  inline bool operator()(T a, T b) const { return a < b; }
};
struct AddConst {
  u32 k;
  inline AddConst() : k(0u) {}
  inline AddConst(u32 kv) : k(kv) {}
  inline AddConst(const AddConst & o) : k(o.k) {}
  inline u32 operator()(u32 x) const { return x + k; }
};
struct MulConst {
  u32 m;
  inline MulConst() : m(1u) {}
  inline MulConst(u32 mv) : m(mv) {}
  inline MulConst(const MulConst & o) : m(o.m) {}
  inline u32 operator()(u32 x) const { return x * m; }
};
template<typename F, typename G> struct Compose {
  F f; G g;
  inline Compose() {}
  inline Compose(F fv, G gv) : f(fv), g(gv) {}
  inline Compose(Compose && o) : f(o.f), g(o.g) {}
  inline u32 operator()(u32 x) const { return g(f(x)); }
};
struct Adder {
  u32 * acc;
  inline Adder(u32 * p) : acc(p) {}
  inline void operator()(u32 x) const { *acc += x; }
};
struct BoundedAdder {
  u32 * acc; u32 bound;
  inline BoundedAdder(u32 * p, u32 b) : acc(p), bound(b) {}
  inline BoundedAdder(BoundedAdder && o) : acc(o.acc), bound(o.bound) {}
  inline void operator()(u32 x) const { if (x <= bound) { *acc += x; } }
};
struct BoxTagAdder {
  u32 * acc;
  inline BoxTagAdder(u32 * p) : acc(p) {}
  inline void operator()(Box<u32> bx) const { *acc += bx.val + bx.tag; }
};
struct TripleBMixer {
  u32 * acc;
  inline TripleBMixer(u32 * p) : acc(p) {}
  inline void operator()(const TripleU32 & t) const { *acc += t.b; }
};
struct ChunkWord0Adder {
  u64 * acc;
  inline ChunkWord0Adder(u64 * p) : acc(p) {}
  inline void operator()(const Chunk24 & c) const { *acc += c.words[0]; }
};
struct Stats {
  u64 sum; u32 count; u32 maxv;
  inline Stats() : sum(0ULL), count(0u), maxv(0u) {}
  inline Stats(u64 s, u32 c, u32 m) : sum(s), count(c), maxv(m) {}
  inline Stats(Stats && o) : sum(o.sum), count(o.count), maxv(o.maxv) {}
  inline void operator()(u32 x) {
    sum += static_cast<u64>(x); count += 1u; if (x > maxv) { maxv = x; }
  }
};
struct PolyAcc {
  u64 total;
  inline void operator()(u32 x) { total += static_cast<u64>(x); }
  inline void operator()(u64 x) { total += x * 2ULL; }
};
template<typename T, typename F> void for_each_fn(span<const T> xs, F f) {
  for (size_t i = 0ULL; i < xs.size(); i++) { f(xs[i]); }
}
template<typename T, typename F> void for_each_ref(span<const T> xs, F & f) {
  for (size_t i = 0ULL; i < xs.size(); i++) { f(xs[i]); }
}
template<typename T, typename U, typename F> void map_span(span<const T> xs, U * dst, F f) {
  for (size_t i = 0ULL; i < xs.size(); i++) { dst[i] = f(xs[i]); }
}
template<typename F, typename... Args> void apply_all_ref(F & f, Args... args) { (f(args), ...); }
class ScopedCounter {
private: u64 m_cnt_ptr;
public:
  inline ScopedCounter(u32 * p) : m_cnt_ptr(reinterpret_cast<u64>(p)) {
    if (m_cnt_ptr != 0ULL) { *reinterpret_cast<u32 *>(m_cnt_ptr) += 1u; }
  }
  ScopedCounter(const ScopedCounter &) = delete;
  ScopedCounter & operator=(const ScopedCounter &) = delete;
  inline ScopedCounter(ScopedCounter && o) : m_cnt_ptr(o.m_cnt_ptr) { o.m_cnt_ptr = 0ULL; }
  inline ~ScopedCounter() {
    if (m_cnt_ptr != 0ULL) { *reinterpret_cast<u32 *>(m_cnt_ptr) -= 1u; m_cnt_ptr = 0ULL; }
  }
  inline bool is_active() const { return m_cnt_ptr != 0ULL; }
};
template<typename T> class dyn_buffer {
private: void * m_heap; T * m_data; size_t m_len; size_t m_cap;
public:
  inline dyn_buffer(void * heap, size_t cap)
      : m_heap(heap), m_data(nullptr), m_len(0ULL), m_cap(0ULL) {
    if (cap > 0ULL) {
      T * p = reinterpret_cast<T *>(c0_calloc(heap, cap, sizeof(T)));
      if (p != nullptr) { m_data = p; m_cap = cap; }
    }
  }
  dyn_buffer(const dyn_buffer &) = delete;
  dyn_buffer & operator=(const dyn_buffer &) = delete;
  inline dyn_buffer(dyn_buffer && o)
      : m_heap(o.m_heap), m_data(o.m_data), m_len(o.m_len), m_cap(o.m_cap) {
    o.m_data = nullptr; o.m_len = 0ULL; o.m_cap = 0ULL;
  }
  inline dyn_buffer & operator=(dyn_buffer && o) {
    if (this != &o) {
      if (m_data != nullptr) { c0_free(m_heap, reinterpret_cast<u64>(m_data)); }
      m_heap = o.m_heap; m_data = o.m_data; m_len = o.m_len; m_cap = o.m_cap;
      o.m_data = nullptr; o.m_len = 0ULL; o.m_cap = 0ULL;
    }
    return *this;
  }
  inline ~dyn_buffer() {
    if (m_data != nullptr) { c0_free(m_heap, reinterpret_cast<u64>(m_data)); m_data = nullptr; }
  }
  inline bool push(T v) {
    if (m_len >= m_cap) { return false; }
    ElemOps<T>::store(&m_data[m_len], std::move(v)); m_len += 1ULL; return true;
  }
  inline bool push_ref(const T & v) {
    if (m_len >= m_cap) { return false; }
    ElemOps<T>::copy(&m_data[m_len], v); m_len += 1ULL; return true;
  }
  inline T get(size_t i) const { return ElemOps<T>::load(&m_data[i]); }
  inline void get_out(size_t i, T * out) const { ElemOps<T>::copy(out, m_data[i]); }
  inline size_t size() const { return m_len; }
  inline span<const T> as_span() const { return span<const T>(m_data, m_len); }
};
template<typename T> struct MemDynBuf {
  void * m_heap; T * m_data; size_t m_len; size_t m_cap; u64 m_tag[2];
  static inline void init_empty(MemDynBuf * p, void * heap, size_t cap, u64 t0, u64 t1) {
    p->m_heap = heap; p->m_data = nullptr; p->m_len = 0ULL; p->m_cap = 0ULL;
    p->m_tag[0] = t0; p->m_tag[1] = t1;
    if (cap > 0ULL) {
      T * d = reinterpret_cast<T *>(c0_calloc(heap, cap, sizeof(T)));
      if (d != nullptr) { p->m_data = d; p->m_cap = cap; }
    }
  }
  static inline void move_into(MemDynBuf * dst, MemDynBuf * src) {
    dst->m_heap = src->m_heap; dst->m_data = src->m_data;
    dst->m_len = src->m_len; dst->m_cap = src->m_cap;
    dst->m_tag[0] = src->m_tag[0]; dst->m_tag[1] = src->m_tag[1];
    src->m_data = nullptr; src->m_len = 0ULL; src->m_cap = 0ULL;
  }
  static inline void destroy_at(MemDynBuf * p) {
    if (p->m_data != nullptr) {
      c0_free(p->m_heap, reinterpret_cast<u64>(p->m_data)); p->m_data = nullptr;
    }
  }
};
bool cmp_u32_lt(DefaultLess<u32> cmp, u32 a, u32 b) { return cmp(a, b); }
bool cmp_u64_lt(DefaultLess<u64> cmp, u64 a, u64 b) { return cmp(a, b); }
u32 eval_compose_u32(Compose<AddConst, MulConst> fg, u32 x) { return fg(x); }
void eval_chunk_scale_out(u64 factor, const Chunk24 & src, Chunk24 * out) {
  out->words[0] = src.words[0] * factor; out->words[1] = src.words[1] * factor;
  out->words[2] = src.words[2] * factor;
}
void ext_adder_cb(u64 p_acc, u32 x) { *reinterpret_cast<u32 *>(p_acc) += x; }
void for_each_u32_modular(u64 p_data, u64 len, u64 cb_ctx) {
  const u32 * xs = reinterpret_cast<const u32 *>(p_data);
  for (u64 i = 0ULL; i < len; i++) { ext_adder_cb(cb_ctx, xs[i]); }
}
void fe_u32_adder(u64 p_data, u64 len, Adder f) {
  for_each_fn(span<const u32>(reinterpret_cast<const u32 *>(p_data), len), f);
}
void fe_u32_bounded(u64 p_data, u64 len, BoundedAdder f) {
  for_each_fn(span<const u32>(reinterpret_cast<const u32 *>(p_data), len), std::move(f));
}
void fe_box_adder(u64 p_data, u64 len, BoxTagAdder f) {
  for_each_fn(span<const Box<u32>>(reinterpret_cast<const Box<u32> *>(p_data), len), f);
}
void fe_triple_mixer(u64 p_data, u64 len, TripleBMixer f) {
  for_each_fn(span<const TripleU32>(reinterpret_cast<const TripleU32 *>(p_data), len), f);
}
void fe_chunk_w0_adder(u64 p_data, u64 len, ChunkWord0Adder f) {
  for_each_fn(span<const Chunk24>(reinterpret_cast<const Chunk24 *>(p_data), len), f);
}
Stats stats_step_sroa(Stats st, u32 x) { st(x); return st; }
void stats_step_ref(Stats * st, u32 x) { (*st)(x); }
void fe_u32_stats_ref(u64 p_data, u64 len, Stats * st) {
  for_each_ref(span<const u32>(reinterpret_cast<const u32 *>(p_data), len), *st);
}
void map_u32_compose(u64 p_in, u64 len, u64 p_out, Compose<AddConst, MulConst> fg) {
  map_span(span<const u32>(reinterpret_cast<const u32 *>(p_in), len),
    reinterpret_cast<u32 *>(p_out), std::move(fg));
}
void apply_poly_pack3(PolyAcc * acc, u32 a, u64 b, u32 c) { apply_all_ref(*acc, a, b, c); }
ScopedCounter sc_move(ScopedCounter && s) { ScopedCounter out = std::move(s); return out; }
void sc_dtor(ScopedCounter && s) { ScopedCounter dead = std::move(s); (void)dead.is_active(); }
u32 sc_cond_move_scope(u32 * cnt_ptr, bool move_to_sink) {
  ScopedCounter guard(cnt_ptr);
  if (move_to_sink) { sc_dtor(std::move(guard)); return 1u; }
  return 0u;
}
dyn_buffer<u32> db_u32_new(void * h, u64 cap) { return dyn_buffer<u32>(h, cap); }
dyn_buffer<u32> db_u32_move(dyn_buffer<u32> && b) {
  dyn_buffer<u32> out = std::move(b); return out;
}
void db_u32_dtor(dyn_buffer<u32> && b) { dyn_buffer<u32> tmp = std::move(b); (void)tmp.size(); }
dyn_buffer<u32> db_u32_push_sroa(dyn_buffer<u32> && b, u32 v) {
  dyn_buffer<u32> cur = std::move(b); cur.push(v); return cur;
}
bool db_u32_push_ptr(dyn_buffer<u32> * b, u32 v) { return b->push(v); }
u32 db_u32_get_ptr(const dyn_buffer<u32> * b, u64 i) { return b->get(i); }
dyn_buffer<u64> db_u64_new(void * h, u64 cap) { return dyn_buffer<u64>(h, cap); }
dyn_buffer<u64> db_u64_move(dyn_buffer<u64> && b) {
  dyn_buffer<u64> out = std::move(b); return out;
}
void db_u64_dtor(dyn_buffer<u64> && b) { dyn_buffer<u64> tmp = std::move(b); (void)tmp.size(); }
dyn_buffer<u64> db_u64_push_sroa(dyn_buffer<u64> && b, u64 v) {
  dyn_buffer<u64> cur = std::move(b); cur.push(v); return cur;
}
dyn_buffer<TripleU32> db_triple_new(void * h, u64 cap) { return dyn_buffer<TripleU32>(h, cap); }
void db_triple_dtor(dyn_buffer<TripleU32> && b) {
  dyn_buffer<TripleU32> tmp = std::move(b); (void)tmp.size();
}
bool db_triple_push_ptr(dyn_buffer<TripleU32> * b, TripleU32 v) { return b->push(std::move(v)); }
TripleU32 db_triple_get_ptr(const dyn_buffer<TripleU32> * b, u64 i) { return b->get(i); }
dyn_buffer<Chunk24> db_chunk_new(void * h, u64 cap) { return dyn_buffer<Chunk24>(h, cap); }
void db_chunk_dtor(dyn_buffer<Chunk24> && b) {
  dyn_buffer<Chunk24> tmp = std::move(b); (void)tmp.size();
}
bool db_chunk_push_ptr(dyn_buffer<Chunk24> * b, const Chunk24 & v) { return b->push_ref(v); }
void db_chunk_get_out(const dyn_buffer<Chunk24> * b, u64 i, Chunk24 * out) { b->get_out(i, out); }
void dyn_buf_sum_moved_u32(void * h, u32 x, u32 y, u32 z, u32 * acc_out) {
  dyn_buffer<u32> b1(h, 4ULL); b1.push(x); b1.push(y); b1.push(z);
  dyn_buffer<u32> b2 = std::move(b1); for_each_fn(b2.as_span(), Adder(acc_out));
}
void mdb_u32_init(MemDynBuf<u32> * p, void * h, u64 cap, u64 t0, u64 t1) {
  MemDynBuf<u32>::init_empty(p, h, cap, t0, t1);
}
void mdb_u32_move_into(MemDynBuf<u32> * dst, MemDynBuf<u32> * src) {
  MemDynBuf<u32>::move_into(dst, src);
}
void mdb_u32_dtor_mem(MemDynBuf<u32> * p) { MemDynBuf<u32>::destroy_at(p); }
void mdb_u32_relocate_zero_leak(MemDynBuf<u32> * s1, MemDynBuf<u32> * s2, void * h, u64 a, u64 b) {
  mdb_u32_init(s1, h, 4ULL, a, b); mdb_u32_move_into(s2, s1);
  mdb_u32_dtor_mem(s1); mdb_u32_dtor_mem(s2);
}
u64 run_rep_poly_3_driver(void * heap, u64 scratch, u32 seed) {
  u32 * pArr32 = reinterpret_cast<u32 *>(scratch);
  pArr32[0] = seed + 1u; pArr32[1] = seed + 4u; pArr32[2] = seed + 9u;
  u32 * pAcc = reinterpret_cast<u32 *>(scratch + 32ULL); *pAcc = 10u;
  fe_u32_adder(scratch, 3ULL, Adder(pAcc)); for_each_u32_modular(scratch, 3ULL, scratch + 32ULL);
  u32 accAfterAdder = *pAcc; *pAcc = 0u;
  fe_u32_bounded(scratch, 3ULL, BoundedAdder(pAcc, seed + 5u));
  u32 accBounded = *pAcc; *pAcc = 0u;
  Box<u32> * pBoxes = reinterpret_cast<Box<u32> *>(scratch + 64ULL);
  pBoxes[0] = Box<u32>(seed + 2u, 3u); pBoxes[1] = Box<u32>(seed + 5u, 7u);
  fe_box_adder(scratch + 64ULL, 2ULL, BoxTagAdder(pAcc));
  u32 boxSum = *pAcc; *pAcc = 0u;
  TripleU32 * pTris = reinterpret_cast<TripleU32 *>(scratch + 128ULL);
  ElemOps<TripleU32>::store(&pTris[0], TripleU32(1u, seed + 11u, 2u));
  ElemOps<TripleU32>::store(&pTris[1], TripleU32(3u, seed + 22u, 4u));
  fe_triple_mixer(scratch + 128ULL, 2ULL, TripleBMixer(pAcc));
  u32 triBSum = *pAcc;
  Chunk24 * pChunks = reinterpret_cast<Chunk24 *>(scratch + 192ULL);
  pChunks[0].words[0] = static_cast<u64>(seed) + 100ULL;
  pChunks[0].words[1] = 200ULL; pChunks[0].words[2] = 300ULL;
  pChunks[1].words[0] = static_cast<u64>(seed) + 400ULL;
  pChunks[1].words[1] = 500ULL; pChunks[1].words[2] = 600ULL;
  u64 * pAcc64 = reinterpret_cast<u64 *>(scratch + 40ULL); *pAcc64 = 5ULL;
  fe_chunk_w0_adder(scratch + 192ULL, 2ULL, ChunkWord0Adder(pAcc64));
  u64 chkW0Sum = *pAcc64;
  Stats * pSt = reinterpret_cast<Stats *>(scratch + 256ULL);
  pSt->sum = 0ULL; pSt->count = 0u; pSt->maxv = 0u;
  fe_u32_stats_ref(scratch, 3ULL, pSt);
  u64 stScore = pSt->sum + static_cast<u64>(pSt->count) + static_cast<u64>(pSt->maxv);
  u32 * pMapped = reinterpret_cast<u32 *>(scratch + 320ULL);
  map_u32_compose(scratch, 3ULL, scratch + 320ULL,
    Compose<AddConst, MulConst>(AddConst(3u), MulConst(2u)));
  u32 mapSum = pMapped[0] + pMapped[1] + pMapped[2] +
    eval_compose_u32(Compose<AddConst, MulConst>(AddConst(3u), MulConst(2u)), 5u);
  PolyAcc * pPoly = reinterpret_cast<PolyAcc *>(scratch + 384ULL); pPoly->total = 1ULL;
  apply_poly_pack3(pPoly, seed + 2u, 10ULL, 5u);
  u64 polyTot = pPoly->total;
  u32 * pCnt = reinterpret_cast<u32 *>(scratch + 416ULL); *pCnt = 0u;
  u32 c0 = sc_cond_move_scope(pCnt, false); u32 c1 = sc_cond_move_scope(pCnt, true);
  u32 cntAfter = *pCnt; *pAcc = 0u;
  dyn_buf_sum_moved_u32(heap, seed + 10u, seed + 20u, seed + 30u, pAcc);
  u32 dynMovedSum = *pAcc;
  dyn_buffer<u64> b64 = db_u64_new(heap, 2ULL);
  b64 = db_u64_push_sroa(std::move(b64), static_cast<u64>(seed) + 77ULL);
  b64 = db_u64_move(std::move(b64));
  u64 b64Len = b64.size(); db_u64_dtor(std::move(b64));
  mdb_u32_relocate_zero_leak(reinterpret_cast<MemDynBuf<u32> *>(scratch + 448ULL),
    reinterpret_cast<MemDynBuf<u32> *>(scratch + 512ULL), heap, 11ULL, 22ULL);
  bool ltOk = cmp_u32_lt(DefaultLess<u32>(), 3u, 9u) && !cmp_u64_lt(DefaultLess<u64>(), 9ULL, 3ULL);
  return static_cast<u64>(accAfterAdder) + static_cast<u64>(accBounded) +
    static_cast<u64>(boxSum) + static_cast<u64>(triBSum) + chkW0Sum + stScore +
    static_cast<u64>(mapSum) + polyTot + static_cast<u64>(c0 + c1 + cntAfter) +
    static_cast<u64>(dynMovedSum) + b64Len + (ltOk ? 1ULL : 0ULL);
}
"

-- Zero-boilerplate `BytesRep` & `@[framecalc]` synthesis across functors & multi-ABI structs!
c0_rep_of_record! [Box__t1_Tu32, TripleU32, Chunk24,
  DefaultLess__t1_Tu32, DefaultLess__t1_Tu64,
  AddConst, MulConst, Compose__t2_TN8AddConst_TN8MulConst,
  Adder, BoundedAdder, BoxTagAdder, TripleBMixer, ChunkWord0Adder, Stats, PolyAcc]

/-! ## 3. 3-Way Execution Parity (`FlatInterp`, `FastInterp` Unfused/Fused, `PrintC` C99 ASan) -/

private def rep3FullMod : LeanQbe.T.Module :=
  { fns := c0AllocMod.fns ++ rep3_pilot_mod_fns, externs := [], exits := ["c0_abort"] }

#guard rep3FullMod.checkAcyclic == true
#guard rep3FullMod.externs.isEmpty
#guard (PrintC.ppTModule rep3FullMod).isOk
#guard (PrintC.ppTHeader rep3FullMod).isOk

private def expectedRepPoly3Score (seed : Nat) : BitVec 64 :=
  let arrSum := (seed + 1) + (seed + 4) + (seed + 9)
  let mapSum := ((seed + 4) * 2) + ((seed + 7) * 2) + ((seed + 12) * 2) + 16
  BitVec.ofNat 64 ((10 + 2 * arrSum) + ((seed + 1) + (seed + 4)) + (2 * seed + 17) +
    (2 * seed + 33) + (505 + 2 * seed) + (arrSum + 3 + seed + 9) + mapSum + (seed + 28) +
    1 + (3 * seed + 60) + 1 + 1)

private def runFlatCall (mMod : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 600000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModule mMod fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"{fn}: ub")
  | .outOfFuel => throw (IO.userError s!"{fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"{fn}: exit {f}")

private def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

-- 3.1 `FlatInterp` end-to-end execution + 0-leak `C0Heap` audit
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let scratch : BitVec 64 := BitVec.ofNat 64 (poolCap + 256)
  let m0 : Mem 64 := (List.replicate (poolCap + 2048) (0 : UInt8)).At 0#64
  let ((hAddr, ()), mh0) ← runFlatCall rep3FullMod "c0_heap_init"
    [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEq (hAddr != 0#64) true "c0_heap_init succeeded"
  let free0 := loadVal mh0 i32 (hAddr + 76#64)
  let mut mh := mh0
  for seed in [7, 25] do
    let ((r, ()), mh') ← runFlatCall rep3FullMod "run_rep_poly_3_driver"
      [i64, i64, i32] [i64] (hAddr, scratch, BitVec.ofNat 32 seed, ()) mh
    assertEq r (expectedRepPoly3Score seed) s!"FlatInterp run_rep_poly_3_driver({seed})"
    assertEq (loadVal mh' i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0"
    assertEq (loadVal mh' i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0"
    assertEq (loadVal mh' i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored"
    mh := mh'

-- 3.2 Unfused & Fused `FastInterp` VM parity + 0-leak `C0Heap` check
private def leToBv (w bytesN : Nat) (m : Mem 64) (addr : Nat) : BitVec w :=
  BitVec.ofNat w <| (List.range bytesN).foldl (fun acc i =>
    acc ||| (((m.get? (BitVec.ofNat 64 (addr + i))).getD 0).toNat <<< (8 * i))) 0

private def runFastInterpRep3 (fused : Bool) : Option (Bool × BitVec 64 × BitVec 64) := do
  let prog0 ← (FastInterp.compile rep3FullMod).toOption
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let poolCap : Nat := 65536
  let sc : UInt64 := (poolCap + 256).toUInt64
  let m0 : Mem 64 := (List.replicate (poolCap + 2048) (0 : UInt8)).At 0#64
  let (hU64, m1) ← match FastInterp.AVM.run prog 500000
      (FastInterp.AVM.init prog "c0_heap_init" [0, poolCap.toUInt64] m0) with
    | .done [h] m' => some (h, m') | _ => none
  let hNat := hU64.toNat
  let free0 := leToBv 32 4 m1 (hNat + 76)
  let (r1, m2) ← match FastInterp.AVM.run prog 500000
      (FastInterp.AVM.init prog "run_rep_poly_3_driver" [hU64, sc, 7] m1) with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m') | _ => none
  let (r2, m3) ← match FastInterp.AVM.run prog 500000
      (FastInterp.AVM.init prog "run_rep_poly_3_driver" [hU64, sc, 25] m2) with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m') | _ => none
  some (leToBv 64 8 m3 (hNat + 56) == 0#64 && leToBv 64 8 m3 (hNat + 64) == 0#64 &&
    leToBv 32 4 m3 (hNat + 76) == free0, r1, r2)

#guard runFastInterpRep3 false == some (true, expectedRepPoly3Score 7, expectedRepPoly3Score 25)
#guard runFastInterpRep3 true == some (true, expectedRepPoly3Score 7, expectedRepPoly3Score 25)

-- 3.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def expectOk {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99Rep3AsanDriver (exp7 exp25 : Nat) : String :=
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"rep3_pilot_c0.h\"\n\n" ++
  "int main(void) {\n" ++
  "  static uint8_t pool[65536];\n" ++
  "  static uint8_t scratch[2048];\n" ++
  "  memset(pool, 0, sizeof(pool));\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)sizeof(pool));\n" ++
  "  if (h == 0ULL) return 1;\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  s!"  if (run_rep_poly_3_driver(h, sc, 7u) != {exp7}ULL) return 2;\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  s!"  if (run_rep_poly_3_driver(h, sc, 25u) != {exp25}ULL) return 3;\n" ++
  "  if (*(uint64_t *)(uintptr_t)(h + 56ULL) != 0ULL) return 4;\n" ++
  "  if (*(uint64_t *)(uintptr_t)(h + 64ULL) != 0ULL) return 5;\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/leanqbe_rep_poly_3_asan_{stamp}"
  IO.FS.createDirAll tmpDir
  try
    let hPath := tmpDir / "rep3_pilot_c0.h"
    let cPath := tmpDir / "rep3_pilot_c0.c"
    let dPath := tmpDir / "driver.c"
    let binPath := tmpDir / "test_bin"
    IO.FS.writeFile hPath (← expectOk (PrintC.ppTHeader rep3FullMod))
    IO.FS.writeFile cPath (← expectOk (PrintC.ppTModule rep3FullMod))
    IO.FS.writeFile dPath (c99Rep3AsanDriver
      (expectedRepPoly3Score 7).toNat (expectedRepPoly3Score 25).toNat)
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", tmpDir.toString, "-I", "LeanQbe/T/Runtime"
       , cPath.toString, dPath.toString, "-o", binPath.toString ]
    let _ ← runCmdChecked binPath.toString #[]
  finally
    try IO.FS.removeDirAll tmpDir catch _ => pure ()

/-! ## 4. `FunctorSpec`, `CmpSpec`, `for_each_fn`, `for_each_ref`, `map_span` & `RepPack` Proofs -/

theorem rep3_pilot_mod_all_wf : ∀ f ∈ rep3_pilot_mod_fns, f.Wf :=
  rep3_pilot_mod_fns_wf

/-- Fixed-pointer 8-byte `.regHandle i64` representation for pointer-capturing `const` functors
(`Adder`, `BoxTagAdder`, `TripleBMixer`, `ChunkWord0Adder`) bound to target cell `pTarget`. -/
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

private theorem pureSep_of_sep4_1 {φ : Prop} {B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (pureSep φ ⋆ B ⋆ C ⋆ D) m) : φ := by
  rw [sep_assoc, sep_assoc, pureSep_sep_l] at h; exact h.1

private theorem pureSep_of_sep4_2 {φ : Prop} {A C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ pureSep φ ⋆ C ⋆ D) m) : φ := by
  rw [sep_assoc (A ⋆ pureSep φ)] at h; exact pureSep_mid_prop h

private theorem pureSep_of_sep4_3 {φ : Prop} {A B D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ pureSep φ ⋆ D) m) : φ :=
  pureSep_mid_prop h

private theorem pureSep_of_sep5_1 {φ : Prop} {B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (pureSep φ ⋆ B ⋆ C ⋆ D ⋆ E) m) : φ := by
  rw [sep_assoc, sep_assoc, sep_assoc, pureSep_sep_l] at h; exact h.1

private theorem pureSep_of_sep5_2 {φ : Prop} {A C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ pureSep φ ⋆ C ⋆ D ⋆ E) m) : φ := by
  rw [sep_assoc (A ⋆ pureSep φ), sep_assoc (A ⋆ pureSep φ)] at h; exact pureSep_mid_prop h

private theorem pureSep_of_sep5_3 {φ : Prop} {A B D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ pureSep φ ⋆ D ⋆ E) m) : φ := by
  rw [sep_assoc (A ⋆ B ⋆ pureSep φ)] at h; exact pureSep_mid_prop h

/-! ### 4.1 `CmpSpec` Proofs (`DefaultLess<u32>`, `DefaultLess<u64>`) -/

theorem cmp_u32_lt_spec (Γ : Env) :
    FuncSatisfies Γ cmp_u32_lt_body CmpSpec.u32Lt.cmpSpec := by
  intro (cArg, aArg, bArg, ()) m Q X ⟨_, a, b, R_fr, hm, hQ⟩
  have ha : aArg = a := pureSep_of_sep4_2 hm; have hb : bArg = b := pureSep_of_sep4_3 hm
  subst a; subst b; dsimp only [CmpSpec.u32Lt, Tup.split, Func.wp, cmp_u32_lt_body] at hm hQ ⊢
  sym =>
    fsteps
    · tactic => rfl
    · tactic => framecalc

theorem cmp_u64_lt_spec (Γ : Env) :
    FuncSatisfies Γ cmp_u64_lt_body CmpSpec.u64Lt.cmpSpec := by
  intro (cArg, aArg, bArg, ()) m Q X ⟨_, a, b, R_fr, hm, hQ⟩
  have ha : aArg = a := pureSep_of_sep4_2 hm; have hb : bArg = b := pureSep_of_sep4_3 hm
  subst a; subst b; dsimp only [CmpSpec.u64Lt, Tup.split, Func.wp, cmp_u64_lt_body] at hm hQ ⊢
  sym =>
    fsteps
    · tactic => rfl
    · tactic => framecalc

/-! ### 4.2 `FunctorSpec.ofPure`, `comp`, `adaptFun` & Multi-ABI `constValSpec` Proofs -/

@[reducible] noncomputable def addConstFunctor :
    FunctorSpec AddConst (BitVec 32) (BitVec 32) Unit :=
  FunctorSpec.ofPure AddConst.rep Rep.u32 Rep.u32 (fun f x => x + f.k)

@[reducible] noncomputable def mulConstFunctor :
    FunctorSpec MulConst (BitVec 32) (BitVec 32) Unit :=
  FunctorSpec.ofPure MulConst.rep Rep.u32 Rep.u32 (fun g x => x * g.m)

@[reducible] noncomputable def composeFunctor :
    FunctorSpec Compose__t2_TN8AddConst_TN8MulConst (BitVec 32) (BitVec 32) (Unit × Unit) :=
  (addConstFunctor.comp mulConstFunctor).adaptFun
    Compose__t2_TN8AddConst_TN8MulConst.rep (fun fg => (fg.f, fg.g))

theorem composeFunctor_isConst : composeFunctor.IsConst :=
  FunctorSpec.adaptFun_isConst Compose__t2_TN8AddConst_TN8MulConst.rep (fun fg => (fg.f, fg.g))
    (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl)
    (FunctorSpec.comp_isConst (FunctorSpec.ofPure_isConst _ _ _ _)
      (FunctorSpec.ofPure_isConst _ _ _ _))

theorem composeFunctor_step_iff (fg fg' : Compose__t2_TN8AddConst_TN8MulConst)
    (x y : BitVec 32) (s s' : Unit × Unit) :
    composeFunctor.step fg x s fg' y s' ↔ fg' = fg ∧ y = (x + fg.f.k) * fg.g.m := by
  dsimp only [composeFunctor, FunctorSpec.adaptFun, addConstFunctor, mulConstFunctor]
  rw [FunctorSpec.comp_ofPure_step_iff]
  exact ⟨fun ⟨hfg, hy⟩ => by
      rcases fg with ⟨_, _⟩; rcases fg' with ⟨_, _⟩; cases hfg; exact ⟨rfl, hy⟩,
    by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩

theorem eval_compose_u32_spec (Γ : Env) :
    FuncSatisfies Γ eval_compose_u32_body composeFunctor.constValSpec := by
  intro (fk, gm, xArg, ()) m Q X ⟨fg, x, s, R_fr, _, hm, hQ⟩
  rcases s with ⟨⟨⟩, ⟨⟩⟩
  have hfg : (fk, gm, ()) = Compose__t2_TN8AddConst_TN8MulConst.toRegs fg := pureSep_of_sep5_1 hm
  have hx : xArg = x := pureSep_of_sep5_2 hm; subst x
  rcases fg with ⟨⟨_⟩, ⟨_⟩⟩
  simp only [Compose__t2_TN8AddConst_TN8MulConst.toRegs, AddConst.toReg, MulConst.toReg] at hfg
  obtain ⟨rfl, rfl⟩ := hfg
  change (Compose__t2_TN8AddConst_TN8MulConst.rep.argPred (fk, gm, ()) ⟨⟨fk⟩, ⟨gm⟩⟩ ⋆
      Rep.u32.argPred (xArg, ()) xArg ⋆ Rep.u32.outSlot () ⋆ (emp ⋆ emp) ⋆ R_fr) m at hm
  dsimp only [Func.wp, eval_compose_u32_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨(xArg + fk) * gm, ?_⟩
      have hStep := (composeFunctor_step_iff ⟨⟨fk⟩, ⟨gm⟩⟩ ⟨⟨fk⟩, ⟨gm⟩⟩ xArg
        ((xArg + fk) * gm) ((), ()) ((), ())).mpr ⟨rfl, rfl⟩
      have hStepTrue : pureSep (composeFunctor.step ⟨⟨fk⟩, ⟨gm⟩⟩ xArg ((), ()) ⟨⟨fk⟩, ⟨gm⟩⟩
          ((xArg + fk) * gm) ((), ())) = emp := by
        rw [propext ⟨fun _ => trivial, fun _ => hStep⟩, pureSep_true]
      obtain ⟨m₁, m₂, hu, hd, h₁, h₂⟩ := sep_iff.mp (show
        (Rep.u32.argPred ((xArg + fk) * gm, ()) ((xArg + fk) * gm) ⋆
          (pureSep (composeFunctor.step ⟨⟨fk⟩, ⟨gm⟩⟩ xArg ((), ()) ⟨⟨fk⟩, ⟨gm⟩⟩
            ((xArg + fk) * gm) ((), ())) ⋆
            Compose__t2_TN8AddConst_TN8MulConst.rep.argPred (fk, gm, ()) ⟨⟨fk⟩, ⟨gm⟩⟩ ⋆
            Rep.u32.argPred (xArg, ()) xArg ⋆ (emp ⋆ emp) ⋆ R_fr)) m by rw [hStepTrue]; framecalc)
      exact sep_iff.mpr ⟨m₁, m₂, hu, hd, h₁, ⟨((), ()), h₂⟩⟩

/-- Scale every 64-bit word of a `.memOnly` `Chunk24` by `factor`. -/
def scaleChunk24 (factor : BitVec 64) (c : Chunk24) : Chunk24 :=
  { words := ⟨[c.words.get 0 * factor, c.words.get 1 * factor, c.words.get 2 * factor], rfl⟩ }

@[reducible] noncomputable def chunkScaleFunctor :
    FunctorSpec (BitVec 64) Chunk24 Chunk24 Unit :=
  FunctorSpec.ofPure Rep.u64 Chunk24.rep Chunk24.rep scaleChunk24

private theorem chunk24_scale_overwrite (old src : Chunk24) (factor : BitVec 64) :
    { words := ((old.words.set 0 (src.words.get 0 * factor)).set 1
        (src.words.get 1 * factor)).set 2 (src.words.get 2 * factor) : Chunk24 } =
      scaleChunk24 factor src := by
  rcases old with ⟨⟨ows, ohlen⟩⟩
  rcases ows with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try (simp at ohlen; done)
  rfl

/-- `.memOnly`-returning `FunctorSpec.constValSpec` verification (`outSlot` → `retPost`). -/
theorem eval_chunk_scale_out_spec (Γ : Env) :
    FuncSatisfies Γ eval_chunk_scale_out_body chunkScaleFunctor.constValSpec := by
  intro (fArg, pSrc, pOut, ()) m Q X ⟨factor, src, _, R_fr, _, hm, hQ⟩
  have hf : fArg = factor := pureSep_of_sep5_1 hm
  subst factor
  change (Rep.u64.argPred (fArg, ()) fArg ⋆ Chunk24.rep.argPred (pSrc, ()) src ⋆
      region pOut 24 ⋆ emp ⋆ R_fr) m at hm
  have hmReg : (region pOut 24 ⋆ (Rep.u64.argPred (fArg, ()) fArg ⋆
      Chunk24.rep.argPred (pSrc, ()) src ⋆ emp ⋆ R_fr)) m := by
    framecalc
  clear hm
  obtain ⟨oldOut, hmOpen⟩ := Chunk24.bytesRep.of_region_frame hmReg
  clear hmReg
  dsimp only [Func.wp, eval_chunk_scale_out_body]
  sym =>
    fsteps
    tactic =>
      rename_i mOut hmOut
      rw [chunk24_scale_overwrite oldOut src fArg] at *
      refine ⟨scaleChunk24 fArg src, ?_⟩
      have hStepTrue :
          pureSep (chunkScaleFunctor.step fArg src () fArg (scaleChunk24 fArg src) ()) = emp := by
        have hs : chunkScaleFunctor.step fArg src () fArg (scaleChunk24 fArg src) () := ⟨rfl, rfl⟩
        rw [propext ⟨fun _ => trivial, fun _ => hs⟩, pureSep_true]
      have hm' : (Chunk24.rep.atPtr pOut (scaleChunk24 fArg src) ⋆
          (pureSep (chunkScaleFunctor.step fArg src () fArg (scaleChunk24 fArg src) ()) ⋆
            Rep.u64.argPred (fArg, ()) fArg ⋆ Chunk24.rep.argPred (pSrc, ()) src ⋆
            emp ⋆ R_fr)) mOut := by
        rw [hStepTrue]
        dsimp only [chunkScaleFunctor, FunctorSpec.ofPure, FunctorSpec.ofConst] at *
        framecalc
      obtain ⟨m₁, m₂, hu, hd, h₁, h₂⟩ := sep_iff.mp hm'
      exact sep_iff.mpr ⟨m₁, m₂, hu, hd, h₁, ⟨(), h₂⟩⟩

/-! ### 4.3 Multi-ABI `for_each_fn` (`forEachConstSpec`) + Modular `fcall_rep` Callback -/

@[reducible] def adderFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit (BitVec 32) Unit (BitVec 32) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) Rep.u32 Rep.unit (cell (t := i32) pAcc)
    (fun _ x acc _ acc' => acc' = acc + x)

theorem adderFunctor_isConst (pAcc : BitVec 64) : (adderFunctor pAcc).IsConst :=
  FunctorSpec.ofConst_isConst _ _ _ _ _

theorem adderFunctor_foldRel_iff (pAcc : BitVec 64) (xs : List (BitVec 32))
    (acc₀ acc' : BitVec 32) :
    FoldRel (adderFunctor pAcc).VoidStep xs () acc₀ () acc' ↔
      acc' = xs.foldl (· + ·) acc₀ := by
  simpa using FoldRel.det_const_iff (step := (adderFunctor pAcc).VoidStep) (fun _ x acc => acc + x)
    (fun c x s c' s' => by cases c; cases c'; simp [adderFunctor, FunctorSpec.VoidStep,
      FunctorSpec.ofConst]) xs () () acc₀ acc'

theorem ext_adder_cb_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ ext_adder_cb_body (adderFunctor pAcc).constVoidSpec := by
  intro (pArg, xArg, ()) m Q X ⟨_, x, acc, R_fr, _, hm, hQ⟩
  have hp : pArg = pAcc := pureSep_of_sep4_1 hm; have hx : xArg = x := pureSep_of_sep4_2 hm
  subst pAcc; subst x
  dsimp only [Tup.split, adderFunctor, FunctorSpec.ofConst, Func.wp, ext_adder_cb_body] at hm hQ ⊢
  sym => fsteps; tactic => apply hQ (acc + xArg) _ ⟨rfl, rfl⟩; framecalc

/-- Modular `for_each_fn` proof discharging an external non-inline callback via `fcall_rep`! -/
theorem for_each_u32_modular_spec (Γ : Env) (pAcc : BitVec 64)
    (hCb : EnvHas Γ "ext_adder_cb" (adderFunctor pAcc).constVoidSpec) :
    FuncSatisfies Γ for_each_u32_modular_body (forEachConstSpec (adderFunctor pAcc)) := by
  intro (pData, len, cbCtx, ()) m Q X ⟨xs, _, acc₀, R_fr, hlen, hfits, _, hm, hQ⟩
  have hp : cbCtx = pAcc := pureSep_of_sep4_2 hm; subst pAcc
  dsimp only [adderFunctor, FunctorSpec.ofConst] at hlen hfits hm hQ
  have hCbConcrete : EnvHas (as := [i64, i32]) (bs := []) Γ "ext_adder_cb"
      (fun (pArg, xArg, ()) m0 Q0 _ =>
        ∃ (x acc : BitVec 32) (Rf : Mem 64 → Prop),
          ((fixedPtrFunRep cbCtx).argPred (pArg, ()) () ⋆ Rep.u32.argPred (xArg, ()) x ⋆
            cell (t := i32) cbCtx acc ⋆ Rf) m0 ∧
          ∀ acc' m1, acc' = acc + x →
            ((fixedPtrFunRep cbCtx).argPred (pArg, ()) () ⋆ Rep.u32.argPred (xArg, ()) x ⋆
              cell (t := i32) cbCtx acc' ⋆ Rf) m1 → Q0 () m1) := fun (pArg, xArg, ()) m0 Q0 X0
    ⟨x, acc, Rf, hm0, hQ0⟩ => hCb (pArg, xArg, ()) m0 Q0 X0 ⟨(), x, acc, Rf, trivial, hm0,
      fun acc' m1 ⟨_, hs⟩ hm1 => hQ0 acc' m1 hs hm1⟩
  dsimp only [Func.wp, for_each_u32_modular_body]
  sym =>
    fsteps
    tactic =>
      fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs.length - i.toNat)
        (inv := fun i => i.toNat ≤ xs.length)
        (mem := fun i mp => ∃ acc,
          (pureSep (FoldRel (adderFunctor cbCtx).VoidStep (xs.take i.toNat) () acc₀ () acc) ⋆
            cell (t := i32) cbCtx acc) mp)
        (R := arrayBy Rep.u32 pData xs ⋆ (fixedPtrFunRep cbCtx).argPred (cbCtx, ()) () ⋆ R_fr)
      · rename_i J hJ; simp only [wp]; apply hJ 0#64 m (Nat.zero_le _)
        obtain ⟨m₁, m₂, hu, hd, hc, hr⟩ := sep_iff.mp (show (cell (t := i32) cbCtx acc₀ ⋆
          (arrayBy Rep.u32 pData xs ⋆ (fixedPtrFunRep cbCtx).argPred (cbCtx, ()) () ⋆ R_fr)) m
          by framecalc)
        exact sep_iff.mpr ⟨m₁, m₂, hu, hd, ⟨acc₀, pureSep_sep_l.mpr
          ⟨FoldRel.take_zero xs () acc₀, hc⟩⟩, hr⟩
      · rename_i i ml hiLe hml hBack
        obtain ⟨m₁, m₂, hu, hd, ⟨acc, hAccSep⟩, hRest⟩ := sep_iff.mp hml
        obtain ⟨hFold, hCell⟩ := pureSep_sep_l.mp hAccSep
        have hml' : (cell (t := i32) cbCtx acc ⋆ (arrayBy Rep.u32 pData xs ⋆
            (fixedPtrFunRep cbCtx).argPred (cbCtx, ()) () ⋆ R_fr)) ml :=
          sep_iff.mpr ⟨m₁, m₂, hu, hd, hCell, hRest⟩
        clear hml hAccSep hCell hRest
        sym =>
          fsteps
          · tactic =>
              have hiLt : i.toNat < xs.length := by c0_grind
              sym =>
                fcall_rep hCbConcrete; fsteps
                · tactic => c0_grind
                · tactic => c0_grind
                · tactic =>
                    rename_i acc' m1' hStepEq
                    have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                        i.toNat + 1 := by c0_grind
                    have hNext : FoldRel (adderFunctor cbCtx).VoidStep
                        (xs.take (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat)
                        () acc₀ () acc' := by
                      rw [hi1]; exact hFold.take_succ hiLt ⟨rfl, hStepEq⟩
                    obtain ⟨m₁', m₂', hu', hd', hc', hr'⟩ := sep_iff.mp (show
                      (cell (t := i32) cbCtx acc' ⋆ (arrayBy Rep.u32 pData xs ⋆
                        (fixedPtrFunRep cbCtx).argPred (cbCtx, ()) () ⋆ R_fr)) m1' by framecalc)
                    exact sep_iff.mpr ⟨m₁', m₂', hu', hd',
                      ⟨acc', pureSep_sep_l.mpr ⟨hNext, hc'⟩⟩, hr'⟩
          · tactic =>
              have heq : i.toNat = xs.length := by c0_grind
              rw [heq, List.take_length] at hFold; apply hQ acc ml hFold; framecalc

set_option hygiene false in
local macro "prove_fe_const_fold" "(" body:ident "," fnDef:ident "," elemRep:term ","
    cellFn:term "," stepFn:term "," foldIff:ident "," pAcc:ident ")" : tactic =>
  `(tactic| (
    intro (pData, len, fArg, ()) m Q X ⟨xs, _, acc₀, R_fr, hlen, hfits, _, hm, hQ⟩
    have hp : fArg = $pAcc := pureSep_of_sep4_2 hm
    subst $pAcc
    dsimp only [$fnDef:ident, FunctorSpec.ofConst] at hlen hfits hm hQ
    dsimp only [Func.wp, $body:ident]
    sym =>
      fsteps
      tactic =>
        fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs.length - i.toNat)
          (inv := fun i => i.toNat ≤ xs.length)
          (mem := fun i => $cellFn fArg ((xs.take i.toNat).foldl $stepFn acc₀))
          (R := arrayBy $elemRep pData xs ⋆ (fixedPtrFunRep fArg).argPred (fArg, ()) () ⋆ R_fr)
        · rename_i J hJ; simp only [wp]; apply hJ 0#64 m (Nat.zero_le _)
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.foldl_nil]; framecalc
        · rename_i i ml hiLe hml hBack
          sym =>
            fsteps
            · tactic => c0_grind
            · tactic => c0_grind
            · tactic =>
                have hiLt : i.toNat < xs.length := by c0_grind
                have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                    i.toNat + 1 := by c0_grind
                rw [hi1, List.take_succ_eq_append_getElem hiLt, List.foldl_append,
                  List.foldl_cons, List.foldl_nil]
                framecalc
            · tactic =>
                have heq : i.toNat = xs.length := by c0_grind
                rw [heq, List.take_length] at hml
                apply hQ (xs.foldl $stepFn acc₀) ml
                · exact ($foldIff fArg xs acc₀ _).mpr rfl
                · framecalc))

/-- Inlined `for_each_fn<u32, Adder>` verified against `forEachConstSpec (adderFunctor pAcc)`. -/
theorem fe_u32_adder_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ fe_u32_adder_body (forEachConstSpec (adderFunctor pAcc)) := by
  prove_fe_const_fold (fe_u32_adder_body, adderFunctor, Rep.u32, cell (t := i32), (· + ·),
    adderFunctor_foldRel_iff, pAcc)

/-- `FunctorSpec.ofConstPre` verification (`BoundedAdder` with explicit per-element precondition
`x.toNat ≤ f.bound.toNat` discharged via `FunctorSpec.seqPre_at`). -/
@[reducible] noncomputable def boundedAdderFunctor (pAcc : BitVec 64) :
    FunctorSpec BoundedAdder (BitVec 32) Unit (BitVec 32) :=
  FunctorSpec.ofConstPre BoundedAdder.rep Rep.u32 Rep.unit (cell (t := i32) pAcc)
    (fun f x _ => f.acc = pAcc ∧ x.toNat ≤ f.bound.toNat)
    (fun _ x acc _ acc' => acc' = acc + x)

theorem boundedAdderFunctor_isConst (pAcc : BitVec 64) :
    (boundedAdderFunctor pAcc).IsConst :=
  FunctorSpec.ofConstPre_isConst _ _ _ _ _ _

theorem fe_u32_bounded_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ fe_u32_bounded_body (forEachConstSpec (boundedAdderFunctor pAcc)) := by
  intro (pData, len, fAcc, fBound, ()) m Q X ⟨xs, f, acc₀, R_fr, hlen, hfits, hSeq, hm, hQ⟩
  have hfRegs : (fAcc, fBound, ()) = BoundedAdder.toRegs f := pureSep_of_sep4_2 hm
  simp only [BoundedAdder.toRegs] at hfRegs; obtain ⟨rfl, rfl⟩ := hfRegs
  dsimp only [boundedAdderFunctor, FunctorSpec.ofConstPre, Func.wp, fe_u32_bounded_body]
    at hlen hfits hm hQ ⊢
  sym =>
    fsteps
    tactic =>
      fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs.length - i.toNat)
        (inv := fun i => i.toNat ≤ xs.length ∧
          FoldRel (boundedAdderFunctor pAcc).VoidStep (xs.take i.toNat)
            f acc₀ f ((xs.take i.toNat).foldl (· + ·) acc₀))
        (mem := fun i => cell (t := i32) pAcc ((xs.take i.toNat).foldl (· + ·) acc₀))
        (R := arrayBy Rep.u32 pData xs ⋆ BoundedAdder.rep.argPred (f.acc, f.bound, ()) f ⋆ R_fr)
      · rename_i J hJ; simp only [wp]; apply hJ 0#64 m ⟨Nat.zero_le _, FoldRel.take_zero xs f acc₀⟩
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.foldl_nil]; framecalc
      · rename_i i ml hml hBack hiLe hPref
        by_cases hiLt : i.toNat < xs.length
        · obtain ⟨hpEq, hBnd⟩ : f.acc = pAcc ∧ (xs[i.toNat]'hiLt).toNat ≤ f.bound.toNat :=
            (boundedAdderFunctor pAcc).seqPre_at hiLt hSeq
              (FoldRel.void_to_any (boundedAdderFunctor pAcc) hPref)
          rw [← hpEq] at hml hBack
          sym =>
            fsteps
            · tactic => c0_grind
            · tactic =>
                have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                    i.toNat + 1 := by c0_grind
                have hStep : (boundedAdderFunctor pAcc).VoidStep f (xs[i.toNat]'hiLt)
                    ((xs.take i.toNat).foldl (· + ·) acc₀) f
                    ((xs.take i.toNat).foldl (· + ·) acc₀ + xs[i.toNat]'hiLt) := ⟨rfl, rfl⟩
                have hNext := hPref.take_succ hiLt hStep
                rw [← show (xs.take (i.toNat + 1)).foldl (· + ·) acc₀ =
                  (xs.take i.toNat).foldl (· + ·) acc₀ + xs[i.toNat]'hiLt by
                    rw [List.take_succ_eq_append_getElem hiLt, List.foldl_append, List.foldl_cons,
                      List.foldl_nil]] at hNext
                exact ⟨by c0_grind, by rwa [hi1]⟩
            · tactic =>
                have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                    i.toNat + 1 := by c0_grind
                rw [hi1, List.take_succ_eq_append_getElem hiLt, List.foldl_append,
                  List.foldl_cons, List.foldl_nil, hpEq]; framecalc
        · sym => fsteps; tactic =>
            have heq : i.toNat = xs.length := by c0_grind
            rw [heq, List.take_length] at hPref hml; apply hQ _ ml hPref; framecalc

/-- Packed 2-field `.regHandle i64` `Box<u32>` `for_each_fn` (`stride = 8`). -/
@[reducible] noncomputable def boxAdderFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit Box__t1_Tu32 Unit (BitVec 32) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) Box__t1_Tu32.rep Rep.unit (cell (t := i32) pAcc)
    (fun _ bx acc _ acc' => acc' = acc + (bx.val + bx.tag))

theorem boxAdderFunctor_foldRel_iff (pAcc : BitVec 64) (xs : List Box__t1_Tu32)
    (acc₀ acc' : BitVec 32) :
    FoldRel (boxAdderFunctor pAcc).VoidStep xs () acc₀ () acc' ↔
      acc' = xs.foldl (fun acc bx => acc + (bx.val + bx.tag)) acc₀ := by
  simpa using FoldRel.det_const_iff (step := (boxAdderFunctor pAcc).VoidStep)
    (fun _ bx acc => acc + (bx.val + bx.tag))
    (fun c _ _ c' _ => by cases c; cases c'; simp [boxAdderFunctor, FunctorSpec.VoidStep,
      FunctorSpec.ofConst]) xs () () acc₀ acc'

private theorem mask_low32_lt32 : ∀ j : Fin 32, (4294967295#64).getLsbD j.1 = true := by decide

private theorem box64_unpack_val_tag (bx : Box__t1_Tu32) :
    let raw := BitVec.ofInt 64 (Int.ofBytes bx.toBytes)
    BitVec.setWidth 32 (raw &&& 4294967295#64) = bx.val ∧
      BitVec.setWidth 32 (raw >>> 32 &&& 4294967295#64) = bx.tag := by
  let raw := BitVec.ofInt 64 (Int.ofBytes bx.toBytes)
  have hrawBytes : Int.toBytes 8 raw.toInt =
      Int.toBytes 4 bx.val.toInt ++ Int.toBytes 4 bx.tag.toInt := by
    rw [show raw = Box__t1_Tu32.toReg bx from rfl, Box__t1_Tu32.toBytes_toReg]; rfl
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
  exact ⟨(hmask raw).trans hloEq, (hmask (raw >>> 32)).trans hhiEq⟩

theorem fe_box_adder_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ fe_box_adder_body (forEachConstSpec (boxAdderFunctor pAcc)) := by
  intro (pData, len, fArg, ()) m Q X ⟨xs, _, acc₀, R_fr, hlen, hfits, _, hm, hQ⟩
  have hp : fArg = pAcc := pureSep_of_sep4_2 hm; subst pAcc
  dsimp only [boxAdderFunctor, FunctorSpec.ofConst, Func.wp, fe_box_adder_body]
    at hlen hfits hm hQ ⊢
  sym =>
    fsteps
    tactic =>
      fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs.length - i.toNat)
        (inv := fun i => i.toNat ≤ xs.length)
        (mem := fun i => cell (t := i32) fArg
          ((xs.take i.toNat).foldl (fun acc bx => acc + (bx.val + bx.tag)) acc₀))
        (R := arrayBy Box__t1_Tu32.rep pData xs ⋆
          (fixedPtrFunRep fArg).argPred (fArg, ()) () ⋆ R_fr)
      · rename_i J hJ; simp only [wp]; apply hJ 0#64 m (Nat.zero_le _)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.foldl_nil]; framecalc
      · rename_i i ml hiLe hml hBack
        sym =>
          fsteps
          · tactic => c0_grind
          · tactic => c0_grind
          · tactic =>
              have hiLt : i.toNat < xs.length := by c0_grind
              have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                  i.toNat + 1 := by c0_grind
              have ⟨hVal, hTag⟩ := box64_unpack_val_tag (xs[i.toNat]'hiLt)
              rw [hi1, List.take_succ_eq_append_getElem hiLt, List.foldl_append,
                List.foldl_cons, List.foldl_nil, ← hVal, ← hTag]; framecalc
          · tactic =>
              have heq : i.toNat = xs.length := by c0_grind
              rw [heq, List.take_length] at hml
              exact hQ _ ml ((boxAdderFunctor_foldRel_iff fArg xs acc₀ _).mpr rfl) (by framecalc)

/-- 3-GPR `.sroa` `TripleU32` `for_each_fn` at non-power-of-2 `stride = 12`! -/
@[reducible] noncomputable def tripleMixerFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit TripleU32 Unit (BitVec 32) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) TripleU32.rep Rep.unit (cell (t := i32) pAcc)
    (fun _ t acc _ acc' => acc' = acc + t.b)

theorem tripleMixerFunctor_foldRel_iff (pAcc : BitVec 64) (xs : List TripleU32)
    (acc₀ acc' : BitVec 32) :
    FoldRel (tripleMixerFunctor pAcc).VoidStep xs () acc₀ () acc' ↔
      acc' = xs.foldl (fun acc t => acc + t.b) acc₀ := by
  simpa using FoldRel.det_const_iff (step := (tripleMixerFunctor pAcc).VoidStep)
    (fun _ t acc => acc + t.b)
    (fun c _ _ c' _ => by cases c; cases c'; simp [tripleMixerFunctor, FunctorSpec.VoidStep,
      FunctorSpec.ofConst]) xs () () acc₀ acc'

theorem fe_triple_mixer_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ fe_triple_mixer_body (forEachConstSpec (tripleMixerFunctor pAcc)) := by
  prove_fe_const_fold (fe_triple_mixer_body, tripleMixerFunctor, TripleU32.rep, cell (t := i32),
    (fun acc t => acc + t.b), tripleMixerFunctor_foldRel_iff, pAcc)

/-- `.memOnly` 24B `Chunk24` `for_each_fn` at `stride = 24`! -/
@[reducible] noncomputable def chunkW0AdderFunctor (pAcc : BitVec 64) :
    FunctorSpec Unit Chunk24 Unit (BitVec 64) :=
  FunctorSpec.ofConst (fixedPtrFunRep pAcc) Chunk24.rep Rep.unit (cell64 pAcc)
    (fun _ c acc _ acc' => acc' = acc + c.words.get 0)

theorem chunkW0AdderFunctor_foldRel_iff (pAcc : BitVec 64) (xs : List Chunk24)
    (acc₀ acc' : BitVec 64) :
    FoldRel (chunkW0AdderFunctor pAcc).VoidStep xs () acc₀ () acc' ↔
      acc' = xs.foldl (fun acc c => acc + c.words.get 0) acc₀ := by
  simpa using FoldRel.det_const_iff (step := (chunkW0AdderFunctor pAcc).VoidStep)
    (fun _ c acc => acc + c.words.get 0)
    (fun u c s u' s' => by cases u; cases u'; simp [chunkW0AdderFunctor, FunctorSpec.VoidStep,
      FunctorSpec.ofConst]) xs () () acc₀ acc'

theorem fe_chunk_w0_adder_spec (Γ : Env) (pAcc : BitVec 64) :
    FuncSatisfies Γ fe_chunk_w0_adder_body (forEachConstSpec (chunkW0AdderFunctor pAcc)) := by
  prove_fe_const_fold (fe_chunk_w0_adder_body, chunkW0AdderFunctor, Chunk24.rep, cell64,
    (fun acc c => acc + c.words.get 0), chunkW0AdderFunctor_foldRel_iff, pAcc)

/-! ### 4.4 Mutating Stateful Functor `Stats` (`mutSroaVoidSpec`, `mutRefVoidSpec`,
  `forEachRefSpec`) -/

def statsStep (st : Stats) (x : BitVec 32) : Stats :=
  { sum := st.sum + BitVec.setWidth 64 x
    count := st.count + 1#32
    maxv := if BitVec.ult st.maxv x then x else st.maxv }

@[reducible] noncomputable def statsFunctor : FunctorSpec Stats (BitVec 32) Unit Unit :=
  FunctorSpec.ofMutPure Stats.rep Rep.u32 Rep.unit (fun st x => (statsStep st x, ()))

theorem statsFunctor_foldRel_iff (xs : List (BitVec 32)) (st₀ st' : Stats) :
    FoldRel statsFunctor.VoidStep xs st₀ () st' () ↔ st' = xs.foldl statsStep st₀ :=
  FoldRel.det_mut_iff statsStep
    (fun c x _ c' _ => by simp [statsFunctor, FunctorSpec.VoidStep]) xs st₀ st'

theorem stats_step_sroa_spec (Γ : Env) :
    FuncSatisfies Γ stats_step_sroa_body statsFunctor.mutSroaVoidSpec := by
  intro (vSum, vCnt, vMax, xArg, ()) m Q X ⟨st, x, _, R_fr, _, hm, hQ⟩
  have hst : (vSum, vCnt, vMax, ()) = Stats.toRegs st := pureSep_of_sep4_1 hm
  have hx : xArg = x := pureSep_of_sep4_2 hm; subst x; rcases st with ⟨_, _, _⟩
  simp only [Stats.toRegs] at hst; obtain ⟨rfl, rfl, rfl⟩ := hst
  change (Stats.rep.argPred (vSum, vCnt, vMax, ()) ⟨vSum, vCnt, vMax⟩ ⋆
      Rep.u32.argPred (xArg, ()) xArg ⋆ emp ⋆ R_fr) m at hm
  dsimp only [Func.wp, stats_step_sroa_body]
  sym =>
    fsteps
    · tactic =>
        have hlt : BitVec.ult vMax xArg = true := by simp [BitVec.ult]; bv_omega
        apply hQ (vSum + BitVec.setWidth 64 xArg, vCnt + 1, xArg, ())
          (statsStep ⟨vSum, vCnt, vMax⟩ xArg) () m rfl
        have hEqTrue : Stats.rep.argPred (vSum + BitVec.setWidth 64 xArg, vCnt + 1, xArg, ())
            (statsStep ⟨vSum, vCnt, vMax⟩ xArg) = emp := by
          dsimp only [Stats.rep, BytesRep.mkSroa, statsStep, Stats.toRegs]
          simp only [hlt, ↓reduceIte]
          exact (congrArg pureSep (propext ⟨fun _ => trivial, fun _ => rfl⟩)).trans pureSep_true
        change (Stats.rep.argPred (vSum + BitVec.setWidth 64 xArg, vCnt + 1, xArg, ())
          (statsStep ⟨vSum, vCnt, vMax⟩ xArg) ⋆ Rep.u32.argPred (xArg, ()) xArg ⋆ emp ⋆ R_fr) m
        rw [hEqTrue]; framecalc
    · tactic =>
        have hlt : BitVec.ult vMax xArg = false := by simp [BitVec.ult]; bv_omega
        apply hQ (vSum + BitVec.setWidth 64 xArg, vCnt + 1, vMax, ())
          (statsStep ⟨vSum, vCnt, vMax⟩ xArg) () m rfl
        have hEqTrue : Stats.rep.argPred (vSum + BitVec.setWidth 64 xArg, vCnt + 1, vMax, ())
            (statsStep ⟨vSum, vCnt, vMax⟩ xArg) = emp := by
          dsimp only [Stats.rep, BytesRep.mkSroa, statsStep, Stats.toRegs]
          simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          exact (congrArg pureSep (propext ⟨fun _ => trivial, fun _ => rfl⟩)).trans pureSep_true
        change (Stats.rep.argPred (vSum + BitVec.setWidth 64 xArg, vCnt + 1, vMax, ())
          (statsStep ⟨vSum, vCnt, vMax⟩ xArg) ⋆ Rep.u32.argPred (xArg, ()) xArg ⋆ emp ⋆ R_fr) m
        rw [hEqTrue]; framecalc

theorem stats_step_ref_spec (Γ : Env) :
    FuncSatisfies Γ stats_step_ref_body statsFunctor.mutRefVoidSpec := by
  intro (pSt, xArg, ()) m Q X ⟨st, x, _, R_fr, _, hm, hQ⟩
  have hx : xArg = x := pureSep_of_sep4_2 hm; subst hx
  dsimp only [statsFunctor, FunctorSpec.ofMutPure, Func.wp, stats_step_ref_body] at hm ⊢
  sym =>
    fsteps
    · tactic =>
        have hlt : BitVec.ult st.maxv xArg = true := by simp [BitVec.ult]; bv_omega
        apply hQ (statsStep st xArg) () _ rfl
        dsimp only [statsFunctor, FunctorSpec.ofMutPure, statsStep]
        simp only [hlt, ↓reduceIte]; framecalc
    · tactic =>
        have hlt : BitVec.ult st.maxv xArg = false := by simp [BitVec.ult]; bv_omega
        apply hQ (statsStep st xArg) () _ rfl
        dsimp only [statsFunctor, FunctorSpec.ofMutPure, statsStep]
        simp only [hlt, Bool.false_eq_true, ↓reduceIte]; framecalc

theorem fe_u32_stats_ref_spec (Γ : Env) :
    FuncSatisfies Γ fe_u32_stats_ref_body (forEachRefSpec statsFunctor) := by
  intro (pData, len, pSt, ()) m Q X ⟨xs, st₀, _, R_fr, hlen, hfits, _, hm, hQ⟩
  dsimp only [statsFunctor, FunctorSpec.ofMutPure, Func.wp, fe_u32_stats_ref_body]
    at hlen hfits hm hQ ⊢
  sym =>
    fsteps
    tactic =>
      fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs.length - i.toNat)
        (inv := fun i => i.toNat ≤ xs.length)
        (mem := fun i => Stats.rep.atPtr pSt ((xs.take i.toNat).foldl statsStep st₀))
        (R := arrayBy Rep.u32 pData xs ⋆ emp ⋆ R_fr)
      · rename_i J hJ; simp only [wp]; apply hJ 0#64 m (Nat.zero_le _)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.foldl_nil]; framecalc
      · rename_i i ml hiLe hml hBack
        sym =>
          fsteps
          · tactic => c0_grind
          · tactic => c0_grind
          · tactic =>
              have hiLt : i.toNat < xs.length := by c0_grind
              have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                  i.toNat + 1 := by c0_grind
              have hlt : BitVec.ult ((xs.take i.toNat).foldl statsStep st₀).maxv
                  (xs[i.toNat]'hiLt) = true := by simp [BitVec.ult]; bv_omega
              rw [hi1, List.take_succ_eq_append_getElem hiLt, List.foldl_append,
                List.foldl_cons, List.foldl_nil]
              dsimp only [statsStep]; simp only [hlt, ↓reduceIte]; framecalc
          · tactic => c0_grind
          · tactic => c0_grind
          · tactic =>
              have hiLt : i.toNat < xs.length := by c0_grind
              have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                  i.toNat + 1 := by c0_grind
              have hlt : BitVec.ult ((xs.take i.toNat).foldl statsStep st₀).maxv
                  (xs[i.toNat]'hiLt) = false := by simp [BitVec.ult]; bv_omega
              rw [hi1, List.take_succ_eq_append_getElem hiLt, List.foldl_append,
                List.foldl_cons, List.foldl_nil]
              dsimp only [statsStep]; simp only [hlt, Bool.false_eq_true, ↓reduceIte]; framecalc
          · tactic =>
              have heq : i.toNat = xs.length := by c0_grind
              rw [heq, List.take_length] at hml
              exact hQ _ () ml ((statsFunctor_foldRel_iff xs st₀ _).mpr rfl) (by framecalc)

/-! ### 4.5 Higher-Order `map_span` (`Compose<AddConst, MulConst>`) & Variadic `RepPack` Fold -/

theorem map_u32_compose_spec (Γ : Env) :
    FuncSatisfies Γ map_u32_compose_body (mapSpanConstSpec BytesRep.u32 composeFunctor) := by
  intro (pIn, len, pOut, fk, gm, ()) m Q X
    ⟨xs, fg, s₀, R_fr, hlen, hfitsIn, hfitsOut, _, hm, hQ⟩
  rcases s₀ with ⟨⟨⟩, ⟨⟩⟩; rcases fg with ⟨⟨_⟩, ⟨_⟩⟩
  have hfg : (fk, gm, ()) = _ := pureSep_of_sep5_3 hm
  simp only [Compose__t2_TN8AddConst_TN8MulConst.toRegs, AddConst.toReg, MulConst.toReg] at hfg
  obtain ⟨rfl, rfl⟩ := hfg
  dsimp only [composeFunctor, FunctorSpec.adaptFun, addConstFunctor, mulConstFunctor,
    FunctorSpec.comp, FunctorSpec.ofPure, FunctorSpec.ofConst] at hlen hfitsIn hfitsOut hm hQ
  have hOutEq : region pOut (4 * xs.length) = arrayBySlack Rep.u32 xs.length pOut [] :=
    (arrayBySlack_nil Rep.u32 xs.length pOut).symm
  rw [show BytesRep.u32.size = 4 from rfl, hOutEq] at hm
  dsimp only [Func.wp, map_u32_compose_body]
  sym =>
    fsteps
    tactic =>
      fwhile_rep (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => xs.length - i.toNat)
        (inv := fun i => i.toNat ≤ xs.length)
        (mem := fun i => arrayBySlack Rep.u32 xs.length pOut
          ((xs.take i.toNat).map (fun x => (x + fk) * gm)))
        (R := arrayBy Rep.u32 pIn xs ⋆
          Compose__t2_TN8AddConst_TN8MulConst.rep.argPred (fk, gm, ()) ⟨⟨fk⟩, ⟨gm⟩⟩ ⋆
          (emp ⋆ emp) ⋆ R_fr)
      · rename_i J hJ; simp only [wp]; apply hJ 0#64 m (Nat.zero_le _)
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.map_nil]; framecalc
      · rename_i i ml hiLe hml hBack _
        by_cases hiLt : i.toNat < xs.length
        · have hMapLen : ((xs.take i.toNat).map (fun x => (x + fk) * gm)).length = i.toNat := by
            rw [List.length_map, List.length_take_of_le (Nat.le_of_lt hiLt)]
          obtain ⟨slot, hmlOpen⟩ := arrayBySlack_open_slot_frame BytesRep.u32
            (by rw [hMapLen]; exact hiLt) (Nat.le_of_lt hfitsOut.1) hml
          clear hml; rw [hMapLen, ← hfitsOut.ptr_index_eq hiLt] at hmlOpen
          simp only [bytesRep_u32_size] at hmlOpen
          sym =>
            fsteps
            · tactic => c0_grind
            · tactic => c0_grind
            · tactic =>
                have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                    i.toNat + 1 := by c0_grind
                rw [hi1, List.take_succ_eq_append_getElem hiLt, List.map_append, List.map_cons,
                  List.map_nil, ← arrayBySlack_snoc Rep.u32 xs.length pOut
                    ((xs.take i.toNat).map (fun x => (x + fk) * gm)) ((xs[i.toNat]'hiLt + fk) * gm),
                  hMapLen, show Rep.u32.size = BytesRep.u32.size from rfl,
                  ← hfitsOut.ptr_index_eq hiLt]
                simp only [bytesRep_u32_size]; framecalc
        · sym => fsteps; tactic =>
            have heq : i.toNat = xs.length := by c0_grind
            rw [heq, List.take_length,
              arrayBySlack_full Rep.u32 xs.length pOut _ (List.length_map _)] at hml
            have hMapRel : MapRel composeFunctor.step xs (xs.map (fun x => (x + fk) * gm))
                ⟨⟨fk⟩, ⟨gm⟩⟩ ((), ()) ⟨⟨fk⟩, ⟨gm⟩⟩ ((), ()) :=
              xs.rec .nil fun _ _ ih => .cons ((composeFunctor_step_iff ..).mpr ⟨rfl, rfl⟩) ih
            have _ := And.intro hMapRel.length_eq (hMapRel.to_foldAny composeFunctor)
            exact hQ _ ((), ()) ml hMapRel (by framecalc)

/-- Heterogeneous variadic `RepPack` (`(u32, u64, u32)`) for `apply_all_ref(PolyAcc & f, ...)`. -/
def polyPack3 : RepPack (BitVec 32 × (BitVec 64 × (BitVec 32 × Unit))) :=
  .cons Rep.u32 (.cons Rep.u64 (.cons Rep.u32 .nil))

/-- Polymorphic overloaded step relation for `PolyAcc::operator()` across `Rep.u32` and `Rep.u64`.
-/
def polyAccStep : {α : Type} → Rep α → PolyAcc → α → Unit → PolyAcc → Unit → Prop :=
  fun {α} R acc v _ acc' _ =>
    (∃ (h : α = BitVec 32), R.size = 4 ∧
      acc' = { total := acc.total + BitVec.setWidth 64 (h ▸ v) }) ∨
    (∃ (h : α = BitVec 64), R.size = 8 ∧
      acc' = { total := acc.total + (h ▸ v) * 2#64 })

theorem apply_poly_pack3_spec (Γ : Env) :
    FuncSatisfies Γ apply_poly_pack3_body
      (applyAllRefSpec PolyAcc.rep (fun (_ : Unit) => emp) polyAccStep polyPack3) := by
  intro (pAcc, aArg, bArg, cArg, ()) m Q X ⟨acc₀, ⟨a, b, c, ()⟩, _, R_fr, hm, hQ⟩
  dsimp only [polyPack3, RepPack.argPred, Tup.split] at hm hQ
  have hPack : aArg = a ∧ bArg = b ∧ cArg = c := by
    obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm
    obtain ⟨_, _, _, _, hm2, _⟩ := sep_iff.mp hm1
    obtain ⟨_, _, _, _, _, hpack⟩ := sep_iff.mp hm2
    obtain ⟨_, _, _, _, ha0, hbc⟩ := sep_iff.mp hpack
    obtain ⟨_, _, _, _, hb0, hc0⟩ := sep_iff.mp hbc
    obtain ⟨_, _, _, _, hc1, _⟩ := sep_iff.mp hc0
    exact ⟨ha0.1, hb0.1, hc1.1⟩
  obtain ⟨ha, hb, hc⟩ := hPack
  subst a; subst b; subst c
  dsimp only [Func.wp, apply_poly_pack3_body]
  sym =>
    fsteps
    tactic =>
      let acc₁ : PolyAcc := { total := acc₀.total + BitVec.setWidth 64 aArg }
      let acc₂ : PolyAcc := { total := acc₁.total + bArg * 2#64 }
      let acc₃ : PolyAcc := { total := acc₂.total + BitVec.setWidth 64 cArg }
      have hs₁ : polyAccStep Rep.u32 acc₀ aArg () acc₁ () := .inl ⟨rfl, rfl, rfl⟩
      have hs₂ : polyAccStep Rep.u64 acc₁ bArg () acc₂ () := .inr ⟨rfl, rfl, rfl⟩
      have hs₃ : polyAccStep Rep.u32 acc₂ cArg () acc₃ () := .inl ⟨rfl, rfl, rfl⟩
      apply hQ acc₃ () _ (.cons hs₁ (.cons hs₂ (.cons hs₃ .nil)))
      dsimp only [acc₁, acc₂, acc₃]
      framecalc

/-! ## 5. Multi-ABI `OwnedRep` (`.regHandle`, `.sroa`, `.memOnly`) & `dyn_buffer<T>` Proofs -/

/-! ### 5.1 `.regHandle i64` `ScopedCounter`, Conditional Move (`condOwned`), & `dropArrayRel` -/

theorem pod_and_dropArray_laws (pCnt : BitVec 64) (hp : pCnt ≠ 0#64) (k : Nat) :
    let u32Owned := BytesRep.u32.toOwned
    let scOwned := scopedCounterOwnedRep pCnt hp
    let movedStack : RaiiStack Nat :=
      .cons scOwned false emp (.cons scOwned false emp .nil)
    u32Owned.wf () 42#32 ∧ u32Owned.dropRel () 42#32 () ∧
      scOwned.condOwned true (pCnt, ()) true = scOwned.rep.argPred (pCnt, ()) true ∧
      scOwned.condOwned false (0#64, ()) false = emp ∧
      (scOwned.condDropRel true (k + 1) true k ∧ scOwned.condDropRel false k true k) ∧
      movedStack.wf k ∧ movedStack.unwindRel k k ∧
      scOwned.dropArrayRel (k + 1) [false, true] k ∧
      scOwned.dropArrayRel k [false, false] k := by
  refine ⟨trivial, trivial, rfl, rfl, ⟨by simp [OwnedRep.condDropRel, scopedCounterOwnedRep], rfl⟩,
    RaiiStack.wf_of_allMoved k _ ⟨rfl, rfl, trivial⟩,
    RaiiStack.unwind_allMoved_refl k _ ⟨rfl, rfl, trivial⟩, ?_,
    OwnedRep.dropArrayRel_allMoved_refl _ k [false, false]
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx;
          rcases hx with rfl | rfl <;> rfl)⟩
  have hLast : (scopedCounterOwnedRep pCnt hp).dropRel (k + 1) true k := by
    simp [scopedCounterOwnedRep]
  have hPref : (scopedCounterOwnedRep pCnt hp).dropArrayRel k [false] k :=
    OwnedRep.dropArrayRel_allMoved_refl _ k [false]
      (by intro x hx; dsimp only [scopedCounterOwnedRep]; simpa using hx)
  exact OwnedRep.dropArrayRel_snoc _ hLast hPref

theorem sc_move_spec (Γ : Env) (pCnt : BitVec 64) (hp : pCnt ≠ 0#64) :
    FuncSatisfies Γ sc_move_body (scopedCounterOwnedRep pCnt hp).moveRegSpec := by
  intro (vPtr, ()) m Q X ⟨k, active, R_fr, _, hm, hQ⟩
  dsimp only [scopedCounterOwnedRep] at hm hQ
  have hv : vPtr = (if active then pCnt else 0#64) := pureSep_mid_prop hm; subst vPtr
  dsimp only [Func.wp, sc_move_body]; sym => fsteps; tactic => framecalc

theorem sc_dtor_spec (Γ : Env) (pCnt : BitVec 64) (hp : pCnt ≠ 0#64) :
    FuncSatisfies Γ sc_dtor_body (scopedCounterOwnedRep pCnt hp).dtorValSpec := by
  intro (vPtr, ()) m Q X ⟨k, active, R_fr, hwf, hm, hQ⟩
  dsimp only [scopedCounterOwnedRep] at hwf hm hQ
  have hv : vPtr = (if active then pCnt else 0#64) := pureSep_mid_prop hm; subst vPtr
  cases active
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢; dsimp only [Func.wp, sc_dtor_body]
    sym => fsteps; tactic => apply hQ k m rfl; framecalc
  · have hkPos : 0 < k := hwf.2 rfl
    simp only [↓reduceIte] at hm ⊢; dsimp only [Func.wp, sc_dtor_body]
    sym => fsteps; tactic =>
      apply hQ (k - 1) _ rfl; have h1 : k = (k - 1) + 1 := by omega
      have hsub1 : BitVec.ofNat 32 k + 4294967295#32 = BitVec.ofNat 32 (k - 1) := by
        conv => lhs; arg 1; rw [h1]
        rw [BitVec.ofNat_add]; bv_omega
      have hsub2 : BitVec.ofNat 32 k - 1#32 = BitVec.ofNat 32 (k - 1) := by
        conv => lhs; arg 1; rw [h1]
        rw [BitVec.ofNat_add]; bv_omega
      try rw [hsub1] at *
      try rw [hsub2] at *
      framecalc

private theorem step_wp_call {Γ : Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    (Q' : Post bs) (hCall : Γ f as bs (vals args) m Q' X)
    (hCont : ∀ ys m', Q' ys m' → wp Γ Q X (k ys) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨Q', X, hCall, hCont, fun _ _ _ _ hx => hx⟩

theorem sc_cond_move_scope_wp (Γ : Env) (X : XPost) (pCnt : BitVec 64) (hp : pCnt ≠ 0#64)
    (moveToSink : Bool) (k : Nat) (R_fr : Mem 64 → Prop) (m : Mem 64)
    (hDtor : EnvHas Γ "sc_dtor" (scopedCounterOwnedRep pCnt hp).dtorValSpec)
    (hm : (cell (t := i32) pCnt (BitVec.ofNat 32 k) ⋆ R_fr) m) :
    Func.wp Γ sc_cond_move_scope_body (pCnt, moveToSink, ()) m
      (fun r m' => r.1 = (if moveToSink then 1#32 else 0#32) ∧
        (cell (t := i32) pCnt (BitVec.ofNat 32 k) ⋆ R_fr) m') X := by
  have hAdd1 : BitVec.ofNat 32 k + 1#32 = BitVec.ofNat 32 (k + 1) := (BitVec.ofNat_add k 1).symm
  cases moveToSink
  · dsimp only [Func.wp, sc_cond_move_scope_body]
    sym => fsteps; tactic =>
      refine ⟨rfl, ?_⟩
      have hC1 : BitVec.ofNat 32 k + 1#32 + 4294967295#32 = BitVec.ofNat 32 k := by bv_omega
      have hC2 : BitVec.ofNat 32 k + 1#32 - 1#32 = BitVec.ofNat 32 k := by bv_omega
      try rw [hC1] at *
      try rw [hC2] at *
      framecalc
  · dsimp only [Func.wp, sc_cond_move_scope_body]
    sym => fsteps; tactic =>
      rename_i mInc hmInc
      change (cell (t := i32) pCnt (BitVec.ofNat 32 k + 1#32) ⋆ R_fr) mInc at hmInc
      rw [hAdd1] at hmInc
      have hPre : ((scopedCounterOwnedRep pCnt hp).res (k + 1) ⋆
          (scopedCounterOwnedRep pCnt hp).rep.argPred (pCnt, ()) true ⋆ R_fr) mInc := by
        dsimp only [scopedCounterOwnedRep]; framecalc
      apply step_wp_call (Q' := fun _ m1 =>
        ∃ k', k' = k ∧ ((scopedCounterOwnedRep pCnt hp).res k' ⋆ R_fr) m1)
      · exact hDtor (pCnt, ()) mInc _ X ⟨k + 1, true, R_fr, ⟨hp, fun _ => Nat.succ_pos k⟩, hPre,
          fun k' m1 hk' hm1 => ⟨k', by simpa [scopedCounterOwnedRep] using hk', hm1⟩⟩
      · intro _ m1 ⟨k', hk', hm1⟩; subst k'; dsimp only [scopedCounterOwnedRep] at hm1
        sym => fsteps; tactic => exact ⟨rfl, hm1⟩

/-! ### 5.2 4-GPR `.sroa` `dyn_buffer<T>` (`dynBufOwnedRep` + `C0Alloc` `AllocHeapInv`) -/

@[reducible] def allocHeapAt (poolBase : BitVec 64) (poolCap : Nat) (h : BitVec 64) :
    LiveAllocMap → Mem 64 → Prop :=
  AllocHeapInv h poolBase poolCap

private theorem dynBufWf_moved_empty {α : Type} (R : BytesRep α) (live : LiveAllocMap) :
    DynBufWf R live { buf := 0#64, cap := 0, bufCap := 0, xs := [] } :=
  wf_moved_dynBuf R live 0#64 0 0 [] ⟨rfl, rfl, rfl, rfl⟩

private theorem dynBufWf_of_calloc {α : Type} (R : BytesRep α) (live : LiveAllocMap)
    {p : BitVec 64} {cap bufCap : Nat}
    (hne : p ≠ 0#64) (hcapPos : 0 < cap) (hcapLt : cap < 2 ^ 64)
    (hsz : cap * R.size ≤ bufCap) (haddr : p.toNat + bufCap < 2 ^ 64) :
    DynBufWf R (live.insert p bufCap) { buf := p, cap := cap, bufCap := bufCap, xs := [] } := by
  refine ⟨Nat.zero_le cap, hcapLt, ?_⟩
  simp only [hne, ↓reduceIte, LiveAllocMap.insert_self]
  exact ⟨hcapPos, Nat.mul_comm R.size cap ▸ hsz, haddr, trivial⟩

private theorem dynBufArgPred_moved_intro {α : Type} (R : BytesRep α) (h : BitVec 64)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : F m) :
    (dynBufArgPred R h (h, 0#64, 0#64, 0#64, ())
      { buf := 0#64, cap := 0, bufCap := 0, xs := [] } ⋆ F) m := by
  dsimp only [dynBufArgPred, DynBufPayload]
  rw [sep_assoc, pureSep_sep_l]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  simp only [↓reduceIte, emp_sep]; exact hm

private theorem dynBufArgPred_alloc_intro {α : Type} (R : BytesRep α) (h p capW : BitVec 64)
    (bufCap : Nat) (hne : p ≠ 0#64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p (List.replicate bufCap 0) ⋆ F) m) :
    (dynBufArgPred R h (h, p, 0#64, capW, ())
      { buf := p, cap := capW.toNat, bufCap := bufCap, xs := [] } ⋆ F) m := by
  have hmPay : (DynBufPayload R
      { buf := p, cap := capW.toNat, bufCap := bufCap, xs := [] } ⋆ F) m :=
    DynBufPayload.of_zero_bytes_frame R hne hm
  dsimp only [dynBufArgPred]
  rw [sep_assoc, pureSep_sep_l]
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, hmPay⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem extract_dynBufArgPred {α : Type} {R : BytesRep α} {h : BitVec 64}
    {vs : Tup Val [i64, i64, i64, i64]} {st : DynBufState α}
    {A B : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ dynBufArgPred R h vs st ⋆ B) m) :
    (vs.1 = h ∧ vs.2.1 = st.buf ∧ vs.2.2.1 = BitVec.ofNat 64 st.xs.length ∧
      vs.2.2.2.1 = BitVec.ofNat 64 st.cap) ∧
    (A ⋆ DynBufPayload R st ⋆ B) m := by
  dsimp only [dynBufArgPred] at hm
  rw [← sep_assoc A, sep_comm A (pureSep _), sep_assoc (pureSep _), sep_assoc (pureSep _),
    pureSep_sep_l] at hm
  exact ⟨hm.1, hm.2⟩

private theorem discharge_dynBuf_dtor_c0_free {α : Type} (R : BytesRep α)
    {Γ : Env} {X : XPost} {Q : Post []} {poolBase h : BitVec 64} {poolCap : Nat}
    {live : LiveAllocMap} {st : DynBufState α} {R_fr : Mem 64 → Prop} {m : Mem 64}
    (hFree : Γ.Has "c0_free" c0FreeSpec)
    (hwf : DynBufWf R live st) (hne : st.buf ≠ 0#64)
    (hm : (AllocHeapInv h poolBase poolCap live ⋆ DynBufPayload R st ⋆ R_fr) m)
    (hQ : ∀ live' m',
      live' = (if st.buf = 0#64 then live else live.erase st.buf) →
      (AllocHeapInv h poolBase poolCap live' ⋆ R_fr) m' → Q () m') :
    Γ "c0_free" [i64, i64] [] (h, st.buf, ()) m Q X := by
  rw [sep_comm (AllocHeapInv h poolBase poolCap live), sep_assoc] at hm
  obtain ⟨hmReg, hlive⟩ := DynBufPayload.to_region_frame R hwf hne hm
  have hmFree : (AllocHeapInv h poolBase poolCap live ⋆ region st.buf st.bufCap ⋆ R_fr) m := by
    rw [← sep_assoc, sep_comm (region st.buf st.bufCap)] at hmReg; exact hmReg
  apply hFree (h, st.buf, ()) m Q X
  refine ⟨poolBase, poolCap, live, R_fr, ?_⟩
  simp only [hne, ↓reduceIte]
  exact ⟨st.bufCap, hlive, hmFree, fun m' hm' => hQ (live.erase st.buf) m' (by simp [hne]) hm'⟩

/-- Polymorphic move proof valid for ALL `dyn_buffer<T>` instantiations (`moveRegSpec`)! -/
theorem dynBuf_move_all_spec {α : Type} (R : BytesRep α) (Γ : Env)
    (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_u32_move_body
      (dynBufOwnedRep R h (AllocHeapInv h poolBase poolCap)).moveRegSpec := by
  intro (vh, vp, vlen, vcap, ()) m Q X ⟨live, st, R_fr, _, hm, hQ⟩
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, _⟩ := extract_dynBufArgPred hm
  dsimp only [Func.wp, db_u32_move_body]; sym => fsteps; tactic => exact hm

/-- Polymorphic destructor proof valid for ALL `dyn_buffer<T>` instantiations (`dtorValSpec`)! -/
theorem dynBuf_dtor_all_spec {α : Type} (R : BytesRep α) (Γ : Env)
    (h poolBase : BitVec 64) (poolCap : Nat) (hFree : Γ.Has "c0_free" c0FreeSpec) :
    FuncSatisfies Γ db_u32_dtor_body
      (dynBufOwnedRep R h (AllocHeapInv h poolBase poolCap)).dtorValSpec := by
  intro (vh, vp, vlen, vcap, ()) m Q X ⟨live, st, R_fr, hwf, hm, hQ⟩
  dsimp only [dynBufOwnedRep] at hwf hm hQ
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hmPay⟩ := extract_dynBufArgPred hm
  clear hm
  by_cases h0 : st.buf = 0#64
  · dsimp only [DynBufPayload] at hmPay
    simp only [h0, ↓reduceIte, sep_emp] at hmPay
    dsimp only [Func.wp, db_u32_dtor_body]
    rw [h0]
    sym =>
      fsteps
      tactic => exact hQ live m (by simp [h0]) hmPay
  · dsimp only [Func.wp, db_u32_dtor_body]
    sym =>
      fsteps
      tactic =>
        apply step_wp_call (bs := []) (Q' := fun _ m1 =>
          ∃ live', live' = (if st.buf = 0#64 then live else LiveAllocMap.erase live st.buf) ∧
            (AllocHeapInv vh poolBase poolCap live' ⋆ R_fr) m1)
        · exact discharge_dynBuf_dtor_c0_free R hFree hwf h0 hmPay
            (fun live' m1 hdrop hm1 => ⟨live', hdrop, hm1⟩)
        · intro _ m1 ⟨live', hdrop, hm1⟩
          sym =>
            fsteps
            tactic => exact hQ live' m1 hdrop hm1

local macro "prove_dynBuf_new" "(" body:ident "," rep:term "," szBv:term "," szNat:term ","
    pb:ident "," pc:ident "," hc:ident ")" : tactic =>
  `(tactic| (
    intro (h, capW, ()) m Q X ⟨live, R_fr, hm, hQ⟩; dsimp only [Func.wp, $body:ident]
    by_cases hcap0 : capW = 0#64
    · subst capW; sym => fsteps; tactic =>
        refine ⟨{ buf := 0#64, cap := 0, bufCap := 0, xs := [] }, live, rfl,
          dynBufWf_moved_empty $rep live, .inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
        have h1 := dynBufArgPred_moved_intro $rep h hm
        rwa [← sep_assoc, sep_comm (dynBufArgPred $rep h _ _)] at h1
    · have hcapPos : 0 < capW.toNat := by bv_omega
      sym => fsteps; tactic =>
        apply step_wp_call (bs := [i64]) (Q' := fun (rCall : Tup Val [i64]) m1 =>
          (rCall.1 = 0#64 ∧ (AllocHeapInv h $pb $pc live ⋆ R_fr) m1) ∨
          (∃ bufCap : Nat, rCall.1 ≠ 0#64 ∧ capW.toNat * $szNat ≤ bufCap ∧
            rCall.1.toNat + bufCap < 2 ^ 64 ∧ live rCall.1 = none ∧
            (AllocHeapInv h $pb $pc (LiveAllocMap.insert live rCall.1 bufCap) ⋆
              bytes rCall.1 (List.replicate bufCap 0) ⋆ R_fr) m1))
        · exact $hc (h, capW, $szBv, ()) m _ X ⟨$pb, $pc, live, R_fr, hm,
            fun p m1 hp => hp.elim (fun ⟨hp0, _, hm1⟩ => .inl ⟨hp0, hm1⟩)
              (fun ⟨bc, _, hne, _, hsz, _, _, _, haddr, hnone, hm1⟩ =>
                .inr ⟨bc, hne, by simpa using hsz, haddr, hnone, hm1⟩)⟩
        · intro (p, ()) m1 hpCases
          rcases hpCases with ⟨hp0, hmOom⟩ | ⟨bufCap, hne, hsz, haddr, hnone, hmOk⟩
          · change p = 0#64 at hp0; subst p; sym => fsteps; tactic =>
              refine ⟨{ buf := 0#64, cap := 0, bufCap := 0, xs := [] }, live, rfl,
                dynBufWf_moved_empty $rep live, .inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
              have h1 := dynBufArgPred_moved_intro $rep h hmOom
              rwa [← sep_assoc, sep_comm (dynBufArgPred $rep h _ _)] at h1
          · change p ≠ 0#64 at hne; change p.toNat + bufCap < 2 ^ 64 at haddr
            change live p = none at hnone; sym => fsteps; tactic =>
              refine ⟨{ buf := p, cap := capW.toNat, bufCap := bufCap, xs := [] },
                LiveAllocMap.insert live p bufCap, rfl,
                dynBufWf_of_calloc $rep live hne hcapPos capW.isLt hsz haddr,
                .inr ⟨hne, rfl, hnone, rfl⟩, ?_⟩
              have hmBytes : (bytes p (List.replicate bufCap 0) ⋆
                  (AllocHeapInv h $pb $pc (LiveAllocMap.insert live p bufCap) ⋆ R_fr)) m1 := by
                framecalc
              have h1 := dynBufArgPred_alloc_intro $rep h p capW bufCap hne hmBytes
              rwa [← sep_assoc, sep_comm (dynBufArgPred $rep h _ _)] at h1))

set_option hygiene false in
local macro "prove_dynBuf_push_sroa" "(" body:ident "," bRep:term "," rep:term ","
    szLem:ident "," pb:ident "," pc:ident ")" : tactic =>
  `(tactic| (
    intro (vh, vp, vlen, vcap, vArg, ()) m Q X ⟨live, st, v, R_fr, hwf, hm, hQ⟩
    have hv : vArg = v := pureSep_of_sep4_3 hm
    subst v
    have hm' : (AllocHeapInv vh $pb $pc live ⋆
        dynBufArgPred $bRep vh (vh, vp, vlen, vcap, ()) st ⋆
        (($rep).argPred (vArg, ()) vArg ⋆ R_fr)) m := by
      rw [sep_assoc (AllocHeapInv _ _ _ _ ⋆ _)] at hm; exact hm
    obtain ⟨⟨_, rfl, rfl, rfl⟩, hmPay⟩ := extract_dynBufArgPred hm'
    clear hm hm'
    have hlenNat := hwf.len_toNat
    have hcapNat := hwf.cap_toNat
    rcases st with ⟨sBuf, sCap, sBufCap, sXs⟩
    by_cases hlt : sXs.length < sCap
    · have hptr := hwf.slot_ptr_eq hlt
      rw [sep_comm (AllocHeapInv vh $pb $pc live), sep_assoc] at hmPay
      obtain ⟨slot, hmSlot⟩ := DynBufPayload.open_push_slot_frame $bRep hwf hlt hmPay
      clear hmPay
      simp only [$szLem:ident] at hptr hmSlot
      rw [← hptr] at hmSlot
      dsimp only [Func.wp, $body:ident]
      sym =>
        fsteps
        tactic =>
          rename_i mPost hmPost
          simp only [hlt, ↓reduceIte]
          refine ⟨hwf.push vArg hlt, ?_⟩
          have hClosed := DynBufPayload.close_push_slot_frame $bRep (v := vArg)
            (m := mPost) hwf hlt (by simp only [$szLem:ident]; rw [← hptr]; framecalc)
          change (AllocHeapInv vh $pb $pc live ⋆
            dynBufArgPred $bRep vh _ ⟨sBuf, sCap, sBufCap, sXs ++ [vArg]⟩ ⋆
            ($rep).argPred (vArg, ()) vArg ⋆ R_fr) mPost
          dsimp only [dynBufArgPred]
          rw [List.length_append, List.length_singleton, BitVec.ofNat_add sXs.length 1]
          have hPure : pureSep (vh = vh ∧ sBuf = sBuf ∧
              BitVec.ofNat 64 sXs.length + 1 = BitVec.ofNat 64 sXs.length + BitVec.ofNat 64 1 ∧
              BitVec.ofNat 64 sCap = BitVec.ofNat 64 sCap) = emp :=
            (congrArg pureSep (propext ⟨fun _ => trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩)).trans
              pureSep_true
          rw [hPure, emp_sep]; framecalc
    · dsimp only [Func.wp, $body:ident]
      sym =>
        fsteps
        tactic =>
          simp only [hlt, ↓reduceIte]
          refine ⟨hwf, ?_⟩
          change (AllocHeapInv vh $pb $pc live ⋆
            dynBufArgPred $bRep vh _ ⟨sBuf, sCap, sBufCap, sXs⟩ ⋆
            ($rep).argPred (vArg, ()) vArg ⋆ R_fr) m
          dsimp only [dynBufArgPred]
          have hPure : pureSep (vh = vh ∧ sBuf = sBuf ∧
              BitVec.ofNat 64 sXs.length = BitVec.ofNat 64 sXs.length ∧
              BitVec.ofNat 64 sCap = BitVec.ofNat 64 sCap) = emp :=
            (congrArg pureSep (propext ⟨fun _ => trivial, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩)).trans
              pureSep_true
          rw [hPure, emp_sep]; framecalc))

theorem db_u32_new_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat)
    (hCalloc : Γ.Has "c0_calloc" c0CallocSpec) :
    FuncSatisfies Γ db_u32_new_body
      (dynBufNewSpec BytesRep.u32 (allocHeapAt poolBase poolCap)) := by
  prove_dynBuf_new (db_u32_new_body, BytesRep.u32, 4#64, 4, poolBase, poolCap, hCalloc)

theorem db_u32_move_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_u32_move_body
      (dynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)).moveRegSpec :=
  dynBuf_move_all_spec BytesRep.u32 Γ h poolBase poolCap

theorem db_u32_dtor_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat)
    (hFree : Γ.Has "c0_free" c0FreeSpec) :
    FuncSatisfies Γ db_u32_dtor_body
      (dynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)).dtorValSpec :=
  dynBuf_dtor_all_spec BytesRep.u32 Γ h poolBase poolCap hFree

theorem db_u32_push_sroa_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_u32_push_sroa_body
      (dynBufPushSroaSpec BytesRep.u32 (allocHeapAt poolBase poolCap)) := by
  prove_dynBuf_push_sroa (db_u32_push_sroa_body, BytesRep.u32, Rep.u32, bytesRep_u32_size,
    poolBase, poolCap)

set_option hygiene false in
local macro "prove_dynBuf_push_ptr_core" "(" body:ident "," bRep:term "," elemTy:term ","
    rep:term "," vTup:term "," vVal:term "," szLem:ident "," postRw:tactic ")" : tactic =>
  `(tactic| (
    have hlenNat := hwf.len_toNat; have hcapNat := hwf.cap_toNat
    rcases st with ⟨sBuf, sCap, sBufCap, sXs⟩
    dsimp only [dynBufOwnedRep, dynBufAtPtr, dynBufHdrCells] at hm
    by_cases hlt : sXs.length < sCap
    · have hptr := hwf.slot_ptr_eq hlt
      have hmPayFirst : (DynBufPayload $bRep ⟨sBuf, sCap, sBufCap, sXs⟩ ⋆
          (AllocHeapInv h poolBase poolCap live ⋆
            dynBufHdrCells h pBuf (⟨sBuf, sCap, sBufCap, sXs⟩ : DynBufState $elemTy) ⋆
            ($rep).argPred $vTup $vVal ⋆ R_fr)) m := by
        dsimp only [dynBufHdrCells]; framecalc
      clear hm
      obtain ⟨slot, hmSlot⟩ := DynBufPayload.open_push_slot_frame $bRep hwf hlt hmPayFirst
      clear hmPayFirst; simp only [$szLem:ident] at hptr hmSlot
      rw [← hptr] at hmSlot; dsimp only [dynBufHdrCells, Func.wp, $body:ident] at hmSlot ⊢
      sym =>
        fsteps
        tactic =>
          rename_i mPost hmPost; $postRw
          simp only [hlt, decide_true, ↓reduceIte, true_and]; refine ⟨hwf.push $vVal hlt, ?_⟩
          have hClosed := DynBufPayload.close_push_slot_frame $bRep (v := ($vVal : $elemTy))
            (m := mPost) hwf hlt (by simp only [$szLem:ident]; rw [← hptr]; framecalc)
          dsimp only [dynBufOwnedRep, dynBufAtPtr, dynBufHdrCells]
          rw [List.length_append, List.length_singleton, BitVec.ofNat_add sXs.length 1]; framecalc
    · dsimp only [Func.wp, $body:ident]
      sym => fsteps; tactic =>
        simp only [hlt, decide_false, ↓reduceIte, true_and]; refine ⟨hwf, ?_⟩
        dsimp only [dynBufOwnedRep, dynBufAtPtr, dynBufHdrCells]; framecalc))

private theorem buf_ne_zero_of_idx {α : Type} {R : BytesRep α} {live : LiveAllocMap}
    {st : DynBufState α} {k : Nat} (hwf : DynBufWf R live st) (hk : k < st.xs.length) :
    st.buf ≠ 0#64 := fun h0 => by
  rcases hwf with ⟨_, _, hif⟩; simp only [h0, ↓reduceIte] at hif; rw [hif.2.2] at hk
  exact Nat.not_lt_zero k hk

set_option hygiene false in
local macro "prove_dynBuf_get_ptr" "(" body:ident "," extraSimp:tactic ")" : tactic =>
  `(tactic| (
    intro (pBuf, idx, ()) m Q X ⟨live, st, R_fr, hwf, hi, hm, hQ⟩
    change idx.toNat < st.xs.length at hi; have hne := buf_ne_zero_of_idx hwf hi
    dsimp only [dynBufOwnedRep, dynBufAtPtr, dynBufHdrCells, DynBufPayload] at hm
    simp only [hne, ↓reduceIte] at hm; dsimp only [Func.wp, $body:ident]
    sym => fsteps; tactic =>
      refine ⟨st.xs[idx.toNat]'hi, ?_⟩; simp only [List.getElem?_eq_getElem hi]; $extraSimp
      dsimp only [dynBufOwnedRep, dynBufAtPtr, dynBufHdrCells, DynBufPayload]
      simp only [hne, ↓reduceIte]; framecalc))

theorem db_u32_push_ptr_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_u32_push_ptr_body
      (dynBufPushPtrSpec BytesRep.u32 h (AllocHeapInv h poolBase poolCap)) := by
  intro (pBuf, vArg, ()) m Q X ⟨live, st, v, R_fr, hwf, hm, hQ⟩
  have hv : vArg = v := pureSep_of_sep4_3 hm; subst v
  prove_dynBuf_push_ptr_core (db_u32_push_ptr_body, BytesRep.u32, BitVec 32, Rep.u32,
    (vArg, ()), vArg, bytesRep_u32_size, skip)

theorem db_u32_get_ptr_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_u32_get_ptr_body
      (dynBufGetPtrSpec BytesRep.u32 h (AllocHeapInv h poolBase poolCap)) := by
  prove_dynBuf_get_ptr (db_u32_get_ptr_body, skip)

theorem db_u64_new_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat)
    (hCalloc : Γ.Has "c0_calloc" c0CallocSpec) :
    FuncSatisfies Γ db_u64_new_body
      (dynBufNewSpec BytesRep.u64 (allocHeapAt poolBase poolCap)) := by
  prove_dynBuf_new (db_u64_new_body, BytesRep.u64, 8#64, 8, poolBase, poolCap, hCalloc)

theorem db_u64_move_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_u64_move_body
      (dynBufOwnedRep BytesRep.u64 h (AllocHeapInv h poolBase poolCap)).moveRegSpec :=
  dynBuf_move_all_spec BytesRep.u64 Γ h poolBase poolCap

theorem db_u64_dtor_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat)
    (hFree : Γ.Has "c0_free" c0FreeSpec) :
    FuncSatisfies Γ db_u64_dtor_body
      (dynBufOwnedRep BytesRep.u64 h (AllocHeapInv h poolBase poolCap)).dtorValSpec :=
  dynBuf_dtor_all_spec BytesRep.u64 Γ h poolBase poolCap hFree

theorem db_u64_push_sroa_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_u64_push_sroa_body
      (dynBufPushSroaSpec BytesRep.u64 (allocHeapAt poolBase poolCap)) := by
  prove_dynBuf_push_sroa (db_u64_push_sroa_body, BytesRep.u64, Rep.u64, bytesRep_u64_size,
    poolBase, poolCap)

theorem db_triple_new_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat)
    (hCalloc : Γ.Has "c0_calloc" c0CallocSpec) :
    FuncSatisfies Γ db_triple_new_body
      (dynBufNewSpec TripleU32.bytesRep (allocHeapAt poolBase poolCap)) := by
  prove_dynBuf_new (db_triple_new_body, TripleU32.bytesRep, 12#64, 12, poolBase, poolCap, hCalloc)

theorem db_triple_dtor_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat)
    (hFree : Γ.Has "c0_free" c0FreeSpec) :
    FuncSatisfies Γ db_triple_dtor_body
      (dynBufOwnedRep TripleU32.bytesRep h (AllocHeapInv h poolBase poolCap)).dtorValSpec :=
  dynBuf_dtor_all_spec TripleU32.bytesRep Γ h poolBase poolCap hFree

theorem db_triple_push_ptr_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_triple_push_ptr_body
      (dynBufPushPtrSpec TripleU32.bytesRep h (AllocHeapInv h poolBase poolCap)) := by
  intro (pBuf, va, vb, vc, ()) m Q X ⟨live, st, tr, R_fr, hwf, hm, hQ⟩
  have htrRegs : (va, vb, vc, ()) = TripleU32.toRegs tr := pureSep_of_sep4_3 hm
  have htr : ({ a := va, b := vb, c := vc } : TripleU32) = tr := by
    cases tr; simp [TripleU32.toRegs] at htrRegs; obtain ⟨rfl, rfl, rfl⟩ := htrRegs; rfl
  subst tr
  prove_dynBuf_push_ptr_core (db_triple_push_ptr_body, TripleU32.bytesRep, TripleU32,
    TripleU32.rep, (va, vb, vc, ()), ⟨va, vb, vc⟩, TripleU32.bytesRep_size, skip)

theorem db_triple_get_ptr_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_triple_get_ptr_body
      (dynBufGetPtrSpec TripleU32.bytesRep h (AllocHeapInv h poolBase poolCap)) := by
  prove_dynBuf_get_ptr (db_triple_get_ptr_body, simp only [TripleU32.toRegs])

theorem db_chunk_new_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat)
    (hCalloc : Γ.Has "c0_calloc" c0CallocSpec) :
    FuncSatisfies Γ db_chunk_new_body
      (dynBufNewSpec Chunk24.bytesRep (allocHeapAt poolBase poolCap)) := by
  prove_dynBuf_new (db_chunk_new_body, Chunk24.bytesRep, 24#64, 24, poolBase, poolCap, hCalloc)

theorem db_chunk_dtor_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat)
    (hFree : Γ.Has "c0_free" c0FreeSpec) :
    FuncSatisfies Γ db_chunk_dtor_body
      (dynBufOwnedRep Chunk24.bytesRep h (AllocHeapInv h poolBase poolCap)).dtorValSpec :=
  dynBuf_dtor_all_spec Chunk24.bytesRep Γ h poolBase poolCap hFree

private theorem chunk24_copy_overwrite (old src : Chunk24) :
    { words := ((old.words.set 0 (src.words.get 0)).set 1 (src.words.get 1)).set 2
        (src.words.get 2) : Chunk24 } = src := by
  rcases src with ⟨⟨ws, hlen⟩⟩
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try (simp at hlen; done)
  rcases old with ⟨⟨ows, ohlen⟩⟩
  rcases ows with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> try (simp at ohlen; done)
  rfl

theorem db_chunk_push_ptr_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_chunk_push_ptr_body
      (dynBufPushPtrSpec Chunk24.bytesRep h (AllocHeapInv h poolBase poolCap)) := by
  intro (pBuf, pSrc, ()) m Q X ⟨live, st, chk, R_fr, hwf, hm, hQ⟩
  prove_dynBuf_push_ptr_core (db_chunk_push_ptr_body, Chunk24.bytesRep, Chunk24, Chunk24.rep,
    (pSrc, ()), chk, Chunk24.bytesRep_size, rw [chunk24_copy_overwrite slot chk] at *)

theorem db_chunk_get_out_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ db_chunk_get_out_body
      (dynBufGetPtrSpec Chunk24.bytesRep h (AllocHeapInv h poolBase poolCap)) := by
  intro (pBuf, idx, pOut, ()) m Q X ⟨live, st, R_fr, hwf, hi, hm, hQ⟩
  change idx.toNat < st.xs.length at hi
  have hne : st.buf ≠ 0#64 := buf_ne_zero_of_idx hwf hi
  dsimp only [dynBufOwnedRep, dynBufAtPtr, dynBufHdrCells, DynBufPayload] at hm
  simp only [hne, ↓reduceIte, Chunk24.bytesRep_size] at hm
  have hmReg : (region pOut 24 ⋆ (AllocHeapInv h poolBase poolCap live ⋆
      dynBufHdrCells h pBuf st ⋆
      (arrayBy Chunk24.rep st.buf st.xs ⋆
        region (st.buf + BitVec.ofNat 64 (24 * st.xs.length))
          (st.bufCap - 24 * st.xs.length)) ⋆ R_fr)) m := by
    dsimp only [dynBufHdrCells]; framecalc
  clear hm
  obtain ⟨oldOut, hmOpen⟩ := Chunk24.bytesRep.of_region_frame hmReg
  clear hmReg
  dsimp only [dynBufHdrCells] at hmOpen
  dsimp only [Func.wp, db_chunk_get_out_body]
  sym =>
    fsteps
    tactic =>
      rw [chunk24_copy_overwrite oldOut (st.xs[idx.toNat]'hi)] at *
      refine ⟨st.xs[idx.toNat]'hi, ?_⟩
      simp only [List.getElem?_eq_getElem hi, Chunk24.rep_outPtrOf_eq]
      dsimp only [dynBufOwnedRep, dynBufAtPtr, dynBufHdrCells, DynBufPayload]
      simp only [hne, ↓reduceIte, Chunk24.bytesRep_size]
      framecalc

/-! #### 5.2.4 End-to-End 0-Leak Scope Lifecycle (`dyn_buf_sum_moved_u32`) -/

def dynBufSumMovedSpec (poolBase : BitVec 64) (poolCap : Nat) :
    Spec [i64, i32, i32, i32, i64] [] :=
  fun (h, x, y, z, pAcc, ()) m Q _ =>
    ∃ (live : LiveAllocMap) (acc₀ : BitVec 32) (R_fr : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ cell (t := i32) pAcc acc₀ ⋆ R_fr) m ∧
      ∀ m',
        ((MayOom h poolBase poolCap live 16 ∧
            (AllocHeapInv h poolBase poolCap live ⋆ cell (t := i32) pAcc acc₀ ⋆ R_fr) m') ∨
         (AllocHeapInv h poolBase poolCap live ⋆
            cell (t := i32) pAcc (acc₀ + x + y + z) ⋆ R_fr) m') →
        Q () m'

/-- End-to-end C++0 RAII + Move + Higher-Order `for_each_fn` verification:
`dyn_buffer<u32> b1(h, 4)` → `push(x, y, z)` → `b2 = std::move(b1)` (suppressing `b1` dtor) →
`for_each_fn(b2.as_span(), Adder(pAcc))` → scope-exit `~dyn_buffer()` (`c0_free`), proving
`(live.insert p cap).erase p = live` (`0` memory leak on both OOM and allocation success!). -/
theorem dyn_buf_sum_moved_u32_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat)
    (hCalloc : Γ.Has "c0_calloc" c0CallocSpec) (hFree : Γ.Has "c0_free" c0FreeSpec) :
    FuncSatisfies Γ dyn_buf_sum_moved_u32_body (dynBufSumMovedSpec poolBase poolCap) := by
  intro (h, x, y, z, pAcc, ()) m Q X ⟨live, acc₀, R_fr, hm, hQ⟩
  dsimp only [Func.wp, dyn_buf_sum_moved_u32_body]
  sym =>
    fsteps
    tactic =>
      have hmCall : (AllocHeapInv h poolBase poolCap live ⋆
          (cell (t := i32) pAcc acc₀ ⋆ R_fr)) m := by rw [← sep_assoc]; exact hm
      apply step_wp_call (bs := [i64]) (Q' := fun (rCall : Tup Val [i64]) m1 =>
        (rCall.1 = 0#64 ∧ MayOom h poolBase poolCap live 16 ∧
          (AllocHeapInv h poolBase poolCap live ⋆ cell (t := i32) pAcc acc₀ ⋆ R_fr) m1) ∨
        (∃ bufCap : Nat, rCall.1 ≠ 0#64 ∧ 16 ≤ bufCap ∧
          rCall.1.toNat + bufCap < 2 ^ 64 ∧ live rCall.1 = none ∧
          (AllocHeapInv h poolBase poolCap (LiveAllocMap.insert live rCall.1 bufCap) ⋆
            bytes rCall.1 (List.replicate bufCap 0) ⋆ cell (t := i32) pAcc acc₀ ⋆ R_fr) m1))
      · exact hCalloc (h, 4#64, 4#64, ()) m _ X
          ⟨poolBase, poolCap, live, cell (t := i32) pAcc acc₀ ⋆ R_fr, hmCall,
            fun p m1 hp => hp.elim
              (fun ⟨hp0, hOomOr, hm1⟩ => .inl ⟨hp0,
                hOomOr.elim (fun h2 => absurd h2 (by decide)) id, by rwa [← sep_assoc] at hm1⟩)
              (fun ⟨bc, _, hne, _, hsz, _, _, _, haddr, hnone, hm1⟩ => .inr ⟨bc, hne,
                by simpa using hsz, haddr, hnone, by rw [← sep_assoc] at hm1; exact hm1⟩)⟩
      · intro (p, ()) m1 hpCases
        rcases hpCases with ⟨hp0, hOom, hmOom⟩ | ⟨bufCap, hne, h16, haddr, hnone, hmOk⟩
        · change p = 0#64 at hp0; subst p; sym => fsteps; tactic =>
            fwhile (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => 0 - i.toNat)
              (inv := fun i => i = 0#64) (mem := fun _ => emp)
              (R := AllocHeapInv h poolBase poolCap live ⋆ cell (t := i32) pAcc acc₀ ⋆ R_fr)
            · rename_i J hJ; simp only [wp]; apply hJ 0#64 m1 rfl; framecalc
            · rename_i i ml hiEq hml _; subst hiEq
              sym => fsteps; tactic => exact .inl ⟨hOom, by framecalc⟩
        · change p ≠ 0#64 at hne; change p.toNat + bufCap < 2 ^ 64 at haddr
          change live p = none at hnone
          have hRegSplit : (region p 12 ⋆ (region (p + 12#64) (bufCap - 12) ⋆
              AllocHeapInv h poolBase poolCap (LiveAllocMap.insert live p bufCap) ⋆
              cell (t := i32) pAcc acc₀ ⋆ R_fr)) m1 := by framecalc
          clear hmOk
          obtain ⟨ws0, hlen0, hArr0⟩ := region_to_arrayBy_frame BytesRep.u32 3 (by decide) hRegSplit
          clear hRegSplit
          rcases ws0 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩ <;> try (simp at hlen0; done)
          dsimp only [arrayBy, BytesRep.u32, BytesRep.scalar, Ty.bytes] at hArr0
          simp only [BitVec.add_assoc, sep_emp] at hArr0
          sym =>
            fsteps
            tactic =>
              fwhile (proj := fun i : BitVec 64 => (i, ())) (μ := fun i => 3 - i.toNat)
                (inv := fun i => i.toNat ≤ 3)
                (mem := fun i => cell (t := i32) pAcc
                  (([x, y, z].take i.toNat).foldl (· + ·) acc₀))
                (R := arrayBy Rep.u32 p [x, y, z] ⋆ region (p + 12#64) (bufCap - 12) ⋆
                  AllocHeapInv h poolBase poolCap (LiveAllocMap.insert live p bufCap) ⋆ R_fr)
              · rename_i J hJ; simp only [wp]; apply hJ 0#64 _ (Nat.zero_le 3); dsimp only [arrayBy]
                simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.foldl_nil,
                  show Rep.u32.size = 4 from rfl, BitVec.add_assoc, sep_emp]; framecalc
              · rename_i i ml hiLe hml _
                sym =>
                  fsteps
                  · tactic => c0_grind
                  · tactic => c0_grind
                  · tactic =>
                      have hiLt : i.toNat < ([x, y, z] : List (BitVec 32)).length := by
                        dsimp only [List.length]; c0_grind
                      have hi1 : (i + BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1)).toNat =
                          i.toNat + 1 := by c0_grind
                      rw [hi1, List.take_succ_eq_append_getElem hiLt, List.foldl_append,
                        List.foldl_cons, List.foldl_nil]; framecalc
                  · tactic =>
                      have heq : i.toNat = 3 := by c0_grind
                      rw [heq] at hml; dsimp only [List.take, List.foldl] at hml
                      have hwf3 : DynBufWf BytesRep.u32 (LiveAllocMap.insert live p bufCap)
                          ⟨p, 4, bufCap, [x, y, z]⟩ := by
                        dsimp only [DynBufWf, List.length]; refine ⟨by decide, by decide, ?_⟩
                        simp only [hne, ↓reduceIte, LiveAllocMap.insert_self]
                        exact ⟨by decide, h16, haddr, trivial⟩
                      have hmPay3 : (AllocHeapInv h poolBase poolCap
                            (LiveAllocMap.insert live p bufCap) ⋆
                          DynBufPayload BytesRep.u32 ⟨p, 4, bufCap, [x, y, z]⟩ ⋆
                          (cell (t := i32) pAcc (acc₀ + x + y + z) ⋆ R_fr)) ml := by
                        dsimp only [DynBufPayload, List.length]
                        simp only [hne, ↓reduceIte, bytesRep_u32_size]; framecalc
                      apply step_wp_call (bs := []) (Q' := fun _ m2 =>
                        (AllocHeapInv h poolBase poolCap live ⋆
                          (cell (t := i32) pAcc (acc₀ + x + y + z) ⋆ R_fr)) m2)
                      · exact discharge_dynBuf_dtor_c0_free BytesRep.u32 hFree hwf3 hne hmPay3
                          (fun live' m2 hdrop hm2 => by
                            simp only [hne, ↓reduceIte] at hdrop
                            rwa [hdrop.trans (LiveAllocMap.erase_insert_of_none hnone)] at hm2)
                      · intro _ m2 hm2; sym => fsteps; tactic => exact .inr (by framecalc)

/-! ### 5.3 48-Byte `.memOnly` `MemDynBuf<u32>` (`movePtrSpec`, `dtorMemSpec`, `RaiiStack` LIFO) -/

def mdbU32InitSpec (poolBase : BitVec 64) (poolCap : Nat) :
    Spec [i64, i64, i64, i64, i64] [] :=
  fun (p, h, capW, t0, t1, ()) m Q _ =>
    ∃ (live : LiveAllocMap) (R_fr : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ region p 48 ⋆ R_fr) m ∧
      ∀ m',
        (∃ (st : MemDynBufState (BitVec 32)) (live' : LiveAllocMap),
          st.tag0 = t0 ∧ st.tag1 = t1 ∧ st.core.xs = [] ∧
          DynBufWf BytesRep.u32 live' st.core ∧
          ((st.core.buf = 0#64 ∧ st.core.cap = 0 ∧ st.core.bufCap = 0 ∧ live' = live) ∨
           (st.core.buf ≠ 0#64 ∧ st.core.cap = capW.toNat ∧ live st.core.buf = none ∧
            live' = live.insert st.core.buf st.core.bufCap)) ∧
          (AllocHeapInv h poolBase poolCap live' ⋆
            (memDynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)).rep.atPtr p st ⋆
            R_fr) m') →
        Q () m'

theorem mdb_u32_init_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat)
    (hCalloc : Γ.Has "c0_calloc" c0CallocSpec) :
    FuncSatisfies Γ mdb_u32_init_body (mdbU32InitSpec poolBase poolCap) := by
  intro (p, h, capW, t0, t1, ()) m Q X ⟨live, R_fr, hm, hQ⟩
  have hmReg : (region p 48 ⋆ (AllocHeapInv h poolBase poolCap live ⋆ R_fr)) m := by framecalc
  clear hm
  obtain ⟨w0, w1, w2, w3, w4, w5, hmCells⟩ := region48_open_cells6_frame hmReg
  clear hmReg
  dsimp only [Func.wp, mdb_u32_init_body]
  by_cases hcap0 : capW = 0#64
  · subst capW
    sym =>
      fsteps
      tactic =>
        refine ⟨⟨⟨0#64, 0, 0, []⟩, t0, t1⟩, live, rfl, rfl, rfl,
          dynBufWf_moved_empty BytesRep.u32 live, .inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
        dsimp only [memDynBufOwnedRep, memDynBufAtPtr, memDynBufHdrCells, dynBufHdrCells,
          DynBufPayload, List.length]
        simp only [↓reduceIte]; framecalc
  · have hcapPos : 0 < capW.toNat := by bv_omega
    sym =>
      fsteps
      tactic =>
        rename_i mPreCall hmPreCall
        have hmCall : (AllocHeapInv h poolBase poolCap live ⋆
            (cell64 p h ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
              cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) t0 ⋆
              cell64 (p + 40#64) t1 ⋆ R_fr)) mPreCall := by framecalc
        clear hmPreCall
        apply step_wp_call (bs := [i64]) (Q' := fun (rCall : Tup Val [i64]) m1 =>
          (rCall.1 = 0#64 ∧
            (AllocHeapInv h poolBase poolCap live ⋆
              (cell64 p h ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
                cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) t0 ⋆
                cell64 (p + 40#64) t1 ⋆ R_fr)) m1) ∨
          (∃ bufCap : Nat, rCall.1 ≠ 0#64 ∧ capW.toNat * 4 ≤ bufCap ∧
            rCall.1.toNat + bufCap < 2 ^ 64 ∧ live rCall.1 = none ∧
            (AllocHeapInv h poolBase poolCap (LiveAllocMap.insert live rCall.1 bufCap) ⋆
              bytes rCall.1 (List.replicate bufCap 0) ⋆
              (cell64 p h ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
                cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) t0 ⋆
                cell64 (p + 40#64) t1 ⋆ R_fr)) m1))
        · exact hCalloc (h, capW, 4#64, ()) mPreCall _ X
            ⟨poolBase, poolCap, live, _, hmCall,
              fun d m1 hd => hd.elim (fun ⟨hd0, _, hm1⟩ => .inl ⟨hd0, hm1⟩)
                (fun ⟨bc, _, hne, _, hsz, _, _, _, haddr, hnone, hm1⟩ =>
                  .inr ⟨bc, hne, by simpa using hsz, haddr, hnone, hm1⟩)⟩
        · intro (d, ()) m1 hdCases
          rcases hdCases with ⟨hd0, hmOom⟩ | ⟨bufCap, hne, hsz, haddr, hnone, hmOk⟩
          · change d = 0#64 at hd0
            subst d
            sym =>
              fsteps
              tactic =>
                refine ⟨⟨⟨0#64, 0, 0, []⟩, t0, t1⟩, live, rfl, rfl, rfl,
                  dynBufWf_moved_empty BytesRep.u32 live, .inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
                dsimp only [memDynBufOwnedRep, memDynBufAtPtr, memDynBufHdrCells, dynBufHdrCells,
                  DynBufPayload, List.length]
                simp only [↓reduceIte]; framecalc
          · change d ≠ 0#64 at hne
            change d.toNat + bufCap < 2 ^ 64 at haddr
            change live d = none at hnone
            have hmPay : (DynBufPayload BytesRep.u32 ⟨d, capW.toNat, bufCap, []⟩ ⋆
                (AllocHeapInv h poolBase poolCap (LiveAllocMap.insert live d bufCap) ⋆
                  cell64 p h ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
                  cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) t0 ⋆
                  cell64 (p + 40#64) t1 ⋆ R_fr)) m1 :=
              DynBufPayload.of_zero_bytes_frame BytesRep.u32 hne (by framecalc)
            clear hmOk
            sym =>
              fsteps
              tactic =>
                refine ⟨⟨⟨d, capW.toNat, bufCap, []⟩, t0, t1⟩, LiveAllocMap.insert live d bufCap,
                  rfl, rfl, rfl,
                  dynBufWf_of_calloc BytesRep.u32 live hne hcapPos capW.isLt hsz haddr,
                  .inr ⟨hne, rfl, hnone, rfl⟩, ?_⟩
                dsimp only [memDynBufOwnedRep, memDynBufAtPtr, memDynBufHdrCells, dynBufHdrCells,
                  List.length]
                rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                framecalc

/-- `.memOnly` in-place relocation `OwnedRep.movePtrSpec` verification! -/
theorem mdb_u32_move_into_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat) :
    FuncSatisfies Γ mdb_u32_move_into_body
      (memDynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)).movePtrSpec := by
  intro (pDst, pSrc, ()) m Q X ⟨live, st, R_fr, _, hm, hQ⟩
  dsimp only [memDynBufOwnedRep, memDynBufAtPtr, memDynBufHdrCells, dynBufHdrCells] at hm
  have hmReg : (region pDst 48 ⋆ (AllocHeapInv h poolBase poolCap live ⋆
      (cell64 pSrc h ⋆ cell64 (pSrc + 8#64) st.core.buf ⋆
        cell64 (pSrc + 16#64) (BitVec.ofNat 64 st.core.xs.length) ⋆
        cell64 (pSrc + 24#64) (BitVec.ofNat 64 st.core.cap) ⋆
        cell64 (pSrc + 32#64) st.tag0 ⋆ cell64 (pSrc + 40#64) st.tag1) ⋆
      DynBufPayload BytesRep.u32 st.core ⋆ R_fr)) m := by framecalc
  clear hm
  obtain ⟨w0, w1, w2, w3, w4, w5, hmCells⟩ := region48_open_cells6_frame hmReg
  clear hmReg
  dsimp only [Func.wp, mdb_u32_move_into_body]
  sym =>
    fsteps
    tactic =>
      apply hQ ⟨⟨0#64, 0, 0, []⟩, st.tag0, st.tag1⟩ _ ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [memDynBufOwnedRep, memDynBufAtPtr, memDynBufHdrCells, dynBufHdrCells]
      have hMovedPay : DynBufPayload BytesRep.u32 (⟨0#64, 0, 0, []⟩ : DynBufState (BitVec 32)) =
          emp := rfl
      rw [hMovedPay]
      framecalc

/-- `.memOnly` in-place pointer destructor `OwnedRep.dtorMemSpec` verification (frees backing
allocation via `c0_free` and decays `atPtr p st` back into raw `region p 48`)! -/
theorem mdb_u32_dtor_mem_spec (Γ : Env) (h poolBase : BitVec 64) (poolCap : Nat)
    (hFree : Γ.Has "c0_free" c0FreeSpec) :
    FuncSatisfies Γ mdb_u32_dtor_mem_body
      (memDynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)).dtorMemSpec := by
  intro (p, ()) m Q X ⟨live, st, R_fr, hwf, hm, hQ⟩
  dsimp only [memDynBufOwnedRep, memDynBufAtPtr, memDynBufHdrCells, dynBufHdrCells] at hwf hm hQ
  by_cases h0 : st.core.buf = 0#64
  · have hm0 : (DynBufPayload BytesRep.u32 st.core) = emp := by
      dsimp only [DynBufPayload]; simp [h0]
    rw [hm0, h0] at hm
    dsimp only [Func.wp, mdb_u32_dtor_mem_body]
    sym =>
      fsteps
      tactic =>
        apply hQ live m (by simp [h0])
        have hCells : ((cell64 p h ⋆ cell64 (p + 8#64) 0#64 ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 st.core.xs.length) ⋆
            cell64 (p + 24#64) (BitVec.ofNat 64 st.core.cap) ⋆
            cell64 (p + 32#64) st.tag0 ⋆ cell64 (p + 40#64) st.tag1) ⋆
            (AllocHeapInv h poolBase poolCap live ⋆ R_fr)) m := by framecalc
        have hReg := cells6_to_region48_frame hCells
        framecalc using hReg
  · dsimp only [Func.wp, mdb_u32_dtor_mem_body]
    sym =>
      fsteps
      tactic =>
        have hmFreePre : (AllocHeapInv h poolBase poolCap live ⋆
            DynBufPayload BytesRep.u32 st.core ⋆
            ((cell64 p h ⋆ cell64 (p + 8#64) st.core.buf ⋆
              cell64 (p + 16#64) (BitVec.ofNat 64 st.core.xs.length) ⋆
              cell64 (p + 24#64) (BitVec.ofNat 64 st.core.cap) ⋆
              cell64 (p + 32#64) st.tag0 ⋆ cell64 (p + 40#64) st.tag1) ⋆ R_fr)) m := by
          framecalc
        apply step_wp_call (bs := []) (Q' := fun _ m1 =>
          ∃ live',
            live' = (if st.core.buf = 0#64 then live else LiveAllocMap.erase live st.core.buf) ∧
            (AllocHeapInv h poolBase poolCap live' ⋆
              ((cell64 p h ⋆ cell64 (p + 8#64) st.core.buf ⋆
                cell64 (p + 16#64) (BitVec.ofNat 64 st.core.xs.length) ⋆
                cell64 (p + 24#64) (BitVec.ofNat 64 st.core.cap) ⋆
                cell64 (p + 32#64) st.tag0 ⋆ cell64 (p + 40#64) st.tag1) ⋆ R_fr)) m1)
        · exact discharge_dynBuf_dtor_c0_free BytesRep.u32 hFree hwf h0 hmFreePre
            (fun live' m1 hdrop hm1 => ⟨live', hdrop, hm1⟩)
        · intro _ m1 ⟨live', hdrop, hm1⟩
          sym =>
            fsteps
            tactic =>
              rename_i m2 hm2
              apply hQ live' m2 hdrop
              have hCells : ((cell64 p h ⋆ cell64 (p + 8#64) 0#64 ⋆
                  cell64 (p + 16#64) (BitVec.ofNat 64 st.core.xs.length) ⋆
                  cell64 (p + 24#64) (BitVec.ofNat 64 st.core.cap) ⋆
                  cell64 (p + 32#64) st.tag0 ⋆ cell64 (p + 40#64) st.tag1) ⋆
                  (AllocHeapInv h poolBase poolCap live' ⋆ R_fr)) m2 := by framecalc
              have hReg := cells6_to_region48_frame hCells
              framecalc using hReg

def mdbRelocateZeroLeakSpec (poolBase : BitVec 64) (poolCap : Nat) :
    Spec [i64, i64, i64, i64, i64] [] :=
  fun (slot1, slot2, h, _t0, _t1, ()) m Q _ =>
    ∃ (live : LiveAllocMap) (R_fr : Mem 64 → Prop),
      (AllocHeapInv h poolBase poolCap live ⋆ region slot1 48 ⋆ region slot2 48 ⋆ R_fr) m ∧
      ∀ m',
        (AllocHeapInv h poolBase poolCap live ⋆ region slot1 48 ⋆ region slot2 48 ⋆ R_fr) m' →
        Q () m'

/-- Modular `.memOnly` relocation + 2-slot `RaiiStack` LIFO teardown (`init → move_into →
dtor_mem(slot1) → dtor_mem(slot2)`), proving both 48B slots decay back to raw `region`s and
`live' = live` (`0` memory leak)! -/
theorem mdb_u32_relocate_zero_leak_spec (Γ : Env) (poolBase : BitVec 64) (poolCap : Nat)
    (hInit : Γ.Has "mdb_u32_init" (mdbU32InitSpec poolBase poolCap))
    (hMove : ∀ h, Γ.Has "mdb_u32_move_into"
      (memDynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)).movePtrSpec)
    (hDtor : ∀ h, Γ.Has "mdb_u32_dtor_mem"
      (memDynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)).dtorMemSpec) :
    FuncSatisfies Γ mdb_u32_relocate_zero_leak_body
      (mdbRelocateZeroLeakSpec poolBase poolCap) := by
  intro (slot1, slot2, h, t0, t1, ()) m Q X ⟨live, R_fr, hm, hQ⟩
  let O := memDynBufOwnedRep BytesRep.u32 h (AllocHeapInv h poolBase poolCap)
  dsimp only [Func.wp, mdb_u32_relocate_zero_leak_body]
  apply step_wp_call (Q' := fun _ m1 =>
    ∃ (st : MemDynBufState (BitVec 32)) (live₁ : LiveAllocMap),
      DynBufWf BytesRep.u32 live₁ st.core ∧
      ((st.core.buf = 0#64 ∧ live₁ = live) ∨
       (st.core.buf ≠ 0#64 ∧ live st.core.buf = none ∧
        live₁ = live.insert st.core.buf st.core.bufCap)) ∧
      (AllocHeapInv h poolBase poolCap live₁ ⋆ O.rep.atPtr slot1 st ⋆
        (region slot2 48 ⋆ R_fr)) m1)
  · exact hInit (slot1, h, 4#64, t0, t1, ()) m _ X
      ⟨live, region slot2 48 ⋆ R_fr, by framecalc,
        fun m1 ⟨st, live₁, _, _, _, hwf, hCases, hm1⟩ =>
          ⟨st, live₁, hwf, hCases.elim (fun ⟨hb0, _, _, hl⟩ => .inl ⟨hb0, hl⟩)
            (fun ⟨hne, _, hnone, hl⟩ => .inr ⟨hne, hnone, hl⟩), hm1⟩⟩
  · intro _ m1 ⟨st, live₁, hwf, hCases, hm1⟩
    apply step_wp_call (Q' := fun _ m2 =>
      ∃ stMoved, O.movedVal stMoved ∧
        (AllocHeapInv h poolBase poolCap live₁ ⋆ O.rep.atPtr slot2 st ⋆
          O.rep.atPtr slot1 stMoved ⋆ R_fr) m2)
    · exact hMove h (slot2, slot1, ()) m1 _ X
        ⟨live₁, st, R_fr, hwf, by dsimp only [O, memDynBufOwnedRep] at hm1 ⊢; framecalc,
          fun stMoved m2 hmMoved hm2 => ⟨stMoved, hmMoved, hm2⟩⟩
    · intro _ m2 ⟨stMoved, hmMoved, hm2⟩
      apply step_wp_call (Q' := fun _ m3 =>
        (AllocHeapInv h poolBase poolCap live₁ ⋆ region slot1 48 ⋆
          (O.rep.atPtr slot2 st ⋆ R_fr)) m3)
      · exact hDtor h (slot1, ()) m2 _ X
          ⟨live₁, stMoved, O.rep.atPtr slot2 st ⋆ R_fr, O.wf_moved live₁ stMoved hmMoved,
            by dsimp only [O, memDynBufOwnedRep] at hm2 ⊢; framecalc,
            fun live₂ m3 hdrop₁ hm3 => by
              have hl₂ : live₂ = live₁ := by
                dsimp only [O, memDynBufOwnedRep] at hdrop₁ hmMoved
                rw [hmMoved.1] at hdrop₁; simpa using hdrop₁
              dsimp only [O, memDynBufOwnedRep] at hm3
              rwa [hl₂] at hm3⟩
      · intro _ m3 hm3
        apply step_wp_call (bs := []) (Q' := fun _ m4 =>
          (AllocHeapInv h poolBase poolCap live ⋆ region slot2 48 ⋆
            (region slot1 48 ⋆ R_fr)) m4)
        · exact hDtor h (slot2, ()) m3 _ X
            ⟨live₁, st, region slot1 48 ⋆ R_fr, hwf,
              by dsimp only [O, memDynBufOwnedRep] at hm3 ⊢; framecalc,
              fun live₃ m4 hdrop₂ hm4 => by
                have hUnwind := RaiiStack.unwind_two_lifo O O st stMoved
                  (O.rep.atPtr slot2 st) (O.rep.atPtr slot1 stMoved)
                  (O.drop_moved_noop live₁ stMoved hmMoved) hdrop₂
                have _ := hUnwind
                have hl₃ : live₃ = live := by
                  dsimp only [O, memDynBufOwnedRep] at hdrop₂
                  rcases hCases with ⟨hb0, rfl⟩ | ⟨hne, hnone, rfl⟩
                  · simp [hb0] at hdrop₂; exact hdrop₂
                  · simp only [hne, ↓reduceIte] at hdrop₂
                    have hErase := LiveAllocMap.erase_insert_of_none hnone
                      (cap := st.core.bufCap)
                    exact hdrop₂.trans hErase
                dsimp only [O, memDynBufOwnedRep] at hm4
                rwa [hl₃] at hm4⟩
        · intro _ m4 hm4
          sym =>
            fsteps
            tactic => framecalc

/-! ## 6. Closed Whole-Module `SegCert` + `ModuleOk` (`c0AllocMod` + `REP-POLY-3`, `0` Externs) -/

private def e_cmp_u32_lt : SpecEntry :=
  { name := "cmp_u32_lt", as := [i8, i32, i32], rs := [.bool], spec := CmpSpec.u32Lt.cmpSpec }
private def e_cmp_u64_lt : SpecEntry :=
  { name := "cmp_u64_lt", as := [i8, i64, i64], rs := [.bool], spec := CmpSpec.u64Lt.cmpSpec }
private def e_ext_adder_cb : SpecEntry :=
  { name := "ext_adder_cb", as := [i64, i32], rs := []
    spec := Spec.iUnion fun pAcc => (adderFunctor pAcc).constVoidSpec }
private def e_for_each_u32_modular : SpecEntry :=
  { name := "for_each_u32_modular", as := [i64, i64, i64], rs := []
    spec := Spec.iUnion fun pAcc => forEachConstSpec (adderFunctor pAcc) }
private def e_fe_u32_adder : SpecEntry :=
  { name := "fe_u32_adder", as := [i64, i64, i64], rs := []
    spec := Spec.iUnion fun pAcc => forEachConstSpec (adderFunctor pAcc) }
private noncomputable def e_fe_triple_mixer : SpecEntry :=
  { name := "fe_triple_mixer", as := [i64, i64, i64], rs := []
    spec := Spec.iUnion fun pAcc => forEachConstSpec (tripleMixerFunctor pAcc) }
private noncomputable def e_fe_chunk_w0_adder : SpecEntry :=
  { name := "fe_chunk_w0_adder", as := [i64, i64, i64], rs := []
    spec := Spec.iUnion fun pAcc => forEachConstSpec (chunkW0AdderFunctor pAcc) }
private noncomputable def e_fe_u32_stats_ref : SpecEntry :=
  { name := "fe_u32_stats_ref", as := [i64, i64, i64], rs := []
    spec := forEachRefSpec statsFunctor }
private noncomputable def e_map_u32_compose : SpecEntry :=
  { name := "map_u32_compose", as := [i64, i64, i64, i32, i32], rs := []
    spec := mapSpanConstSpec BytesRep.u32 composeFunctor }
private noncomputable def e_apply_poly_pack3 : SpecEntry :=
  { name := "apply_poly_pack3", as := [i64, i32, i64, i32], rs := []
    spec := applyAllRefSpec PolyAcc.rep (fun (_ : Unit) => emp) polyAccStep polyPack3 }
private def e_db_u32_new : SpecEntry :=
  { name := "db_u32_new", as := [i64, i64], rs := [i64, i64, i64, i64]
    spec := Spec.iUnion fun g : BitVec 64 × Nat =>
      dynBufNewSpec BytesRep.u32 (allocHeapAt g.1 g.2) }
private def e_db_u32_move : SpecEntry :=
  { name := "db_u32_move", as := [i64, i64, i64, i64], rs := [i64, i64, i64, i64]
    spec := Spec.iUnion fun g : BitVec 64 × BitVec 64 × Nat =>
      (dynBufOwnedRep BytesRep.u32 g.1 (AllocHeapInv g.1 g.2.1 g.2.2)).moveRegSpec }
private def e_db_u32_dtor : SpecEntry :=
  { name := "db_u32_dtor", as := [i64, i64, i64, i64], rs := []
    spec := Spec.iUnion fun g : BitVec 64 × BitVec 64 × Nat =>
      (dynBufOwnedRep BytesRep.u32 g.1 (AllocHeapInv g.1 g.2.1 g.2.2)).dtorValSpec }
private def e_db_u64_new : SpecEntry :=
  { name := "db_u64_new", as := [i64, i64], rs := [i64, i64, i64, i64]
    spec := Spec.iUnion fun g : BitVec 64 × Nat =>
      dynBufNewSpec BytesRep.u64 (allocHeapAt g.1 g.2) }
private def e_db_u64_move : SpecEntry :=
  { name := "db_u64_move", as := [i64, i64, i64, i64], rs := [i64, i64, i64, i64]
    spec := Spec.iUnion fun g : BitVec 64 × BitVec 64 × Nat =>
      (dynBufOwnedRep BytesRep.u64 g.1 (AllocHeapInv g.1 g.2.1 g.2.2)).moveRegSpec }
private def e_db_u64_dtor : SpecEntry :=
  { name := "db_u64_dtor", as := [i64, i64, i64, i64], rs := []
    spec := Spec.iUnion fun g : BitVec 64 × BitVec 64 × Nat =>
      (dynBufOwnedRep BytesRep.u64 g.1 (AllocHeapInv g.1 g.2.1 g.2.2)).dtorValSpec }
private def e_dyn_buf_sum_moved_u32 : SpecEntry :=
  { name := "dyn_buf_sum_moved_u32", as := [i64, i32, i32, i32, i64], rs := []
    spec := Spec.iUnion fun g : BitVec 64 × Nat => dynBufSumMovedSpec g.1 g.2 }
private def e_mdb_u32_init : SpecEntry :=
  { name := "mdb_u32_init", as := [i64, i64, i64, i64, i64], rs := []
    spec := Spec.iUnion fun g : BitVec 64 × Nat => mdbU32InitSpec g.1 g.2 }
private def e_mdb_u32_move_into : SpecEntry :=
  { name := "mdb_u32_move_into", as := [i64, i64], rs := []
    spec := Spec.iUnion fun g : BitVec 64 × BitVec 64 × Nat =>
      (memDynBufOwnedRep BytesRep.u32 g.1 (AllocHeapInv g.1 g.2.1 g.2.2)).movePtrSpec }
private def e_mdb_u32_dtor_mem : SpecEntry :=
  { name := "mdb_u32_dtor_mem", as := [i64], rs := []
    spec := Spec.iUnion fun g : BitVec 64 × BitVec 64 × Nat =>
      (memDynBufOwnedRep BytesRep.u32 g.1 (AllocHeapInv g.1 g.2.1 g.2.2)).dtorMemSpec }
private def e_mdb_u32_relocate_zero_leak : SpecEntry :=
  { name := "mdb_u32_relocate_zero_leak", as := [i64, i64, i64, i64, i64], rs := []
    spec := Spec.iUnion fun g : BitVec 64 × Nat => mdbRelocateZeroLeakSpec g.1 g.2 }

def rep3VerifiedFns : List Fn :=
  [ cmp_u32_lt, cmp_u64_lt, ext_adder_cb, for_each_u32_modular
  , fe_u32_adder, fe_triple_mixer, fe_chunk_w0_adder
  , fe_u32_stats_ref, map_u32_compose, apply_poly_pack3
  , db_u32_new, db_u32_move, db_u32_dtor, db_u64_new, db_u64_move, db_u64_dtor
  , dyn_buf_sum_moved_u32
  , mdb_u32_init, mdb_u32_move_into, mdb_u32_dtor_mem, mdb_u32_relocate_zero_leak ]

noncomputable def rep3VerifiedSpecs : List SpecEntry :=
  [ e_cmp_u32_lt, e_cmp_u64_lt, e_ext_adder_cb, e_for_each_u32_modular
  , e_fe_u32_adder, e_fe_triple_mixer, e_fe_chunk_w0_adder
  , e_fe_u32_stats_ref, e_map_u32_compose, e_apply_poly_pack3
  , e_db_u32_new, e_db_u32_move, e_db_u32_dtor, e_db_u64_new, e_db_u64_move, e_db_u64_dtor
  , e_dyn_buf_sum_moved_u32
  , e_mdb_u32_init, e_mdb_u32_move_into, e_mdb_u32_dtor_mem, e_mdb_u32_relocate_zero_leak ]

def rep3ClosedMod : LeanQbe.T.Module :=
  { fns := c0AllocMod.fns ++ rep3VerifiedFns, externs := [], exits := [] }

noncomputable abbrev rep3ClosedEnv : Env :=
  Env.ofTable (allocSpecs ++ rep3VerifiedSpecs)

theorem rep3VerifiedSpecs_sigs :
    rep3VerifiedSpecs.map SpecEntry.sig = rep3VerifiedFns.map Fn.sig := rfl

theorem rep3ClosedMod_checkAcyclic : rep3ClosedMod.checkAcyclic = true := by decide

theorem rep3VerifiedFns_allFns_wf : AllFns Fn.Wf rep3VerifiedFns := by
  have m : ∀ {f : Fn}, f ∈ rep3_pilot_mod_fns → f.Wf := fun hf => rep3_pilot_mod_fns_wf _ hf
  dsimp only [AllFns, rep3VerifiedFns]
  repeat refine ⟨m (by simp [rep3_pilot_mod_fns]), ?_⟩
  exact trivial

theorem rep3SegCert : SegCert allocSpecs rep3VerifiedFns rep3VerifiedSpecs := by
  intro Γ hAlloc hOwn
  have hSlab := hAlloc.right
  have hCalloc := has_c0_calloc hSlab
  have hFree := has_c0_free hSlab
  have hExtCbAll := hOwn.has (e := e_ext_adder_cb) (by simp [rep3VerifiedSpecs])
    (Spec.XFree.iUnion fun _ => by xfree)
  have hMdbInitAll := hOwn.has (e := e_mdb_u32_init) (by simp [rep3VerifiedSpecs])
    (Spec.XFree.iUnion fun _ => by xfree)
  have hMdbMoveAll := hOwn.has (e := e_mdb_u32_move_into) (by simp [rep3VerifiedSpecs])
    (Spec.XFree.iUnion fun _ => by xfree)
  have hMdbDtorAll := hOwn.has (e := e_mdb_u32_dtor_mem) (by simp [rep3VerifiedSpecs])
    (Spec.XFree.iUnion fun _ => by xfree)
  simp only [TableImpl, rep3VerifiedFns, rep3VerifiedSpecs]
  refine ⟨⟨⟨rfl, rfl, rfl⟩, cmp_u32_lt_spec Γ⟩, ⟨⟨rfl, rfl, rfl⟩, cmp_u64_lt_spec Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun pAcc => ext_adder_cb_spec Γ pAcc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun pAcc =>
      for_each_u32_modular_spec Γ pAcc (fun xs m Q X hs => hExtCbAll xs m Q X ⟨pAcc, hs⟩))⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun pAcc => fe_u32_adder_spec Γ pAcc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun pAcc => fe_triple_mixer_spec Γ pAcc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun pAcc => fe_chunk_w0_adder_spec Γ pAcc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, fe_u32_stats_ref_spec Γ⟩, ⟨⟨rfl, rfl, rfl⟩, map_u32_compose_spec Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, apply_poly_pack3_spec Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => db_u32_new_spec Γ g.1 g.2 hCalloc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => db_u32_move_spec Γ g.1 g.2.1 g.2.2)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => db_u32_dtor_spec Γ g.1 g.2.1 g.2.2 hFree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => db_u64_new_spec Γ g.1 g.2 hCalloc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => db_u64_move_spec Γ g.1 g.2.1 g.2.2)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => db_u64_dtor_spec Γ g.1 g.2.1 g.2.2 hFree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g =>
      dyn_buf_sum_moved_u32_spec Γ g.1 g.2 hCalloc hFree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => mdb_u32_init_spec Γ g.1 g.2 hCalloc)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g => mdb_u32_move_into_spec Γ g.1 g.2.1 g.2.2)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g =>
      mdb_u32_dtor_mem_spec Γ g.1 g.2.1 g.2.2 hFree)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_iUnion (fun g =>
      mdb_u32_relocate_zero_leak_spec Γ g.1 g.2
        (fun xs m Q X hs => hMdbInitAll xs m Q X ⟨g, hs⟩)
        (fun h xs m Q X hs => hMdbMoveAll xs m Q X ⟨(h, g.1, g.2), hs⟩)
        (fun h xs m Q X hs => hMdbDtorAll xs m Q X ⟨(h, g.1, g.2), hs⟩))⟩,
    trivial⟩

/-- Closed 48-function `ModuleOk` (`27` `C0Alloc` + `21` `REP-POLY-3` verified C++0 functions,
`0` externs, `0` exits, `<= std3`)! -/
theorem rep3ClosedMod_moduleOk : ModuleOk rep3ClosedEnv rep3ClosedMod :=
  ModuleOk.ofCanonicalSigs rep3ClosedMod_checkAcyclic
    (AllFns.append c0AllocMod_allFns_wf rep3VerifiedFns_allFns_wf) rfl
    (fun Γ hAll => TableImpl.append_sigs (c0AllocCert Γ (Env.Sat.nil Γ) hAll.left)
      allocSpecs_sigs (rep3SegCert Γ hAll.left hAll.right))

/-! ## 7. `#assert_std3` & Comprehensive `AxiomAudit` (`<= std3`) -/

/-- Exported headline witness chaining all `REP-POLY-3` theorems for `audit_axioms`
(`level := .exported`) while preserving 100% private imports per M6. -/
public theorem rep_poly_3_functor_owned_pilot_std3 : True :=
  let _ := @rep3_pilot_mod_all_wf; let _ := @cmp_u32_lt_spec; let _ := @cmp_u64_lt_spec
  let _ := @composeFunctor_isConst; let _ := @composeFunctor_step_iff
  let _ := @eval_compose_u32_spec; let _ := @eval_chunk_scale_out_spec
  let _ := @adderFunctor_isConst; let _ := @adderFunctor_foldRel_iff; let _ := @ext_adder_cb_spec
  let _ := @for_each_u32_modular_spec; let _ := @fe_u32_adder_spec
  let _ := @boundedAdderFunctor_isConst; let _ := @fe_u32_bounded_spec
  let _ := @boxAdderFunctor_foldRel_iff; let _ := @fe_box_adder_spec
  let _ := @tripleMixerFunctor_foldRel_iff; let _ := @fe_triple_mixer_spec
  let _ := @chunkW0AdderFunctor_foldRel_iff; let _ := @fe_chunk_w0_adder_spec
  let _ := @statsFunctor_foldRel_iff; let _ := @stats_step_sroa_spec; let _ := @stats_step_ref_spec
  let _ := @fe_u32_stats_ref_spec; let _ := @map_u32_compose_spec; let _ := @apply_poly_pack3_spec
  let _ := @pod_and_dropArray_laws; let _ := @sc_move_spec; let _ := @sc_dtor_spec
  let _ := @sc_cond_move_scope_wp; let _ := @dynBuf_move_all_spec; let _ := @dynBuf_dtor_all_spec
  let _ := @db_u32_new_spec; let _ := @db_u32_move_spec; let _ := @db_u32_dtor_spec
  let _ := @db_u32_push_sroa_spec; let _ := @db_u32_push_ptr_spec; let _ := @db_u32_get_ptr_spec
  let _ := @db_u64_new_spec; let _ := @db_u64_move_spec; let _ := @db_u64_dtor_spec
  let _ := @db_u64_push_sroa_spec; let _ := @db_triple_new_spec; let _ := @db_triple_dtor_spec
  let _ := @db_triple_push_ptr_spec; let _ := @db_triple_get_ptr_spec
  let _ := @db_chunk_new_spec; let _ := @db_chunk_dtor_spec; let _ := @db_chunk_push_ptr_spec
  let _ := @db_chunk_get_out_spec; let _ := @dyn_buf_sum_moved_u32_spec
  let _ := @mdb_u32_init_spec; let _ := @mdb_u32_move_into_spec; let _ := @mdb_u32_dtor_mem_spec
  let _ := @mdb_u32_relocate_zero_leak_spec; let _ := @rep3SegCert; let _ := @rep3ClosedMod_moduleOk
  trivial

#assert_std3 eval_compose_u32_spec
#assert_std3 eval_chunk_scale_out_spec
#assert_std3 for_each_u32_modular_spec
#assert_std3 fe_u32_adder_spec
#assert_std3 fe_u32_bounded_spec
#assert_std3 fe_box_adder_spec
#assert_std3 fe_triple_mixer_spec
#assert_std3 fe_chunk_w0_adder_spec
#assert_std3 fe_u32_stats_ref_spec
#assert_std3 map_u32_compose_spec
#assert_std3 apply_poly_pack3_spec
#assert_std3 sc_cond_move_scope_wp
#assert_std3 db_u32_new_spec
#assert_std3 db_u32_dtor_spec
#assert_std3 db_u32_push_sroa_spec
#assert_std3 db_triple_push_ptr_spec
#assert_std3 db_chunk_push_ptr_spec
#assert_std3 dyn_buf_sum_moved_u32_spec
#assert_std3 mdb_u32_move_into_spec
#assert_std3 mdb_u32_dtor_mem_spec
#assert_std3 mdb_u32_relocate_zero_leak_spec
#assert_std3 rep3ClosedMod_moduleOk
#assert_std3 rep_poly_3_functor_owned_pilot_std3

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

private meta def allRepPoly3Theorems : List Name :=
  [ ``FunctorSpec.ofConst_isConst, ``FunctorSpec.ofConstPre_isConst, ``FunctorSpec.ofPure_isConst
  , ``FunctorSpec.ofPure_step_iff, ``FunctorSpec.ofMutPure_step_iff, ``FunctorSpec.comp_isConst
  , ``FunctorSpec.adaptFun_isConst, ``FunctorSpec.comp_ofPure_step_iff, ``FunctorSpec.seqPre_at
  , ``FoldRel.append, ``FoldRel.snoc, ``FoldRel.take_zero, ``FoldRel.take_succ
  , ``FoldRel.void_to_any, ``FoldRel.const_eq, ``FoldRel.det_const_iff, ``FoldRel.det_mut_iff
  , ``MapRel.length_eq, ``MapRel.append, ``MapRel.snoc, ``MapRel.take_succ, ``MapRel.to_foldAny
  , ``MapRel.det_const_iff, ``bv_ult_irrefl, ``bv_ult_asym, ``bv_ult_trans, ``bv_ult_trans_equiv
  , ``wf_moved_dynBuf, ``drop_moved_dynBuf, ``wf_moved_scopedCounter, ``drop_moved_scopedCounter
  , ``LiveAllocMap.insert_self, ``LiveAllocMap.insert_ne, ``LiveAllocMap.erase_self
  , ``LiveAllocMap.erase_ne, ``LiveAllocMap.erase_insert_of_none
  , ``LiveAllocMap.erase_two_lifo_of_none, ``OwnedRep.condOwned_true, ``OwnedRep.condOwned_false
  , ``OwnedRep.condDropRel_true, ``OwnedRep.condDropRel_false, ``RaiiStack.wf_of_allMoved
  , ``RaiiStack.unwind_allMoved_refl, ``RaiiStack.unwind_two_lifo, ``DropSeqRel.append
  , ``DropSeqRel.allMoved_refl, ``OwnedRep.dropArrayRel_nil, ``OwnedRep.dropArrayRel_snoc
  , ``OwnedRep.dropArrayRel_allMoved_refl, ``DynBufWf.buf_ne_zero_of_lt, ``DynBufWf.len_toNat
  , ``DynBufWf.cap_toNat, ``DynBufWf.fits, ``DynBufWf.fits_xs, ``DynBufWf.slot_ptr_eq
  , ``DynBufWf.push, ``DynBufPayload.of_zero_bytes, ``DynBufPayload.of_zero_bytes_frame
  , ``DynBufPayload.to_region, ``DynBufPayload.to_region_frame, ``DynBufPayload.open_push_slot_frame
  , ``DynBufPayload.close_push_slot_frame, ``region48_open_cells6_frame, ``cells6_to_region48_frame
  , ``rep3_pilot_mod_all_wf, ``cmp_u32_lt_spec, ``cmp_u64_lt_spec, ``composeFunctor_isConst
  , ``composeFunctor_step_iff, ``eval_compose_u32_spec, ``eval_chunk_scale_out_spec
  , ``adderFunctor_isConst, ``adderFunctor_foldRel_iff, ``ext_adder_cb_spec
  , ``for_each_u32_modular_spec, ``fe_u32_adder_spec, ``boundedAdderFunctor_isConst
  , ``fe_u32_bounded_spec, ``boxAdderFunctor_foldRel_iff, ``fe_box_adder_spec
  , ``tripleMixerFunctor_foldRel_iff, ``fe_triple_mixer_spec, ``chunkW0AdderFunctor_foldRel_iff
  , ``fe_chunk_w0_adder_spec, ``statsFunctor_foldRel_iff, ``stats_step_sroa_spec
  , ``stats_step_ref_spec, ``fe_u32_stats_ref_spec, ``map_u32_compose_spec, ``apply_poly_pack3_spec
  , ``pod_and_dropArray_laws, ``sc_move_spec, ``sc_dtor_spec, ``sc_cond_move_scope_wp
  , ``dynBuf_move_all_spec, ``dynBuf_dtor_all_spec, ``db_u32_new_spec, ``db_u32_move_spec
  , ``db_u32_dtor_spec, ``db_u32_push_sroa_spec, ``db_u32_push_ptr_spec, ``db_u32_get_ptr_spec
  , ``db_u64_new_spec, ``db_u64_move_spec, ``db_u64_dtor_spec, ``db_u64_push_sroa_spec
  , ``db_triple_new_spec, ``db_triple_dtor_spec, ``db_triple_push_ptr_spec, ``db_triple_get_ptr_spec
  , ``db_chunk_new_spec, ``db_chunk_dtor_spec, ``db_chunk_push_ptr_spec, ``db_chunk_get_out_spec
  , ``dyn_buf_sum_moved_u32_spec, ``mdb_u32_init_spec, ``mdb_u32_move_into_spec
  , ``mdb_u32_dtor_mem_spec, ``mdb_u32_relocate_zero_leak_spec, ``rep3SegCert
  , ``rep3ClosedMod_moduleOk, ``rep_poly_3_functor_owned_pilot_std3 ]

#eval show MetaM Unit from do
  checkAllowedAxioms allRepPoly3Theorems
  checkDeclsStd3 allRepPoly3Theorems

end

end LeanQbeTest.T.RepPolyFunctorOwnedPilotTest
