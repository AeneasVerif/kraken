/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FlatInterpRo
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.EntryRo
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Hourly Audit R89 C++0 `MoveSem` / `ConstRef` / `StdTypes` / `BoringContainers` Regression Suite

Comprehensive 3-way runtime parity (`FlatInterp`, unfused & fused `FastInterp.RB64`, and `PrintC`
C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` linked with `C0Alloc`),
fail-closed compile-time negative guards, and `#assert_std3` axiom audit closing ALL Audit R89
MoveSem findings (`P0-1..P0-9`, `P1-5..P1-6`, `P2-3..P2-7`):
- `[P0-1]`: `cpp0::function_ref` handled across `MoveSemHelpers` + `__mvin` thunk params in
  `FnEraseLower` (0 double/triple-free, UAM/const/ternary/lvalue copy-assign enforced).
- `[P0-2]`: `span<T>` element lvalues (`__cpp_span_idx`/`__cpp_span_at`) handled across
  `MoveSemHelpers`/`MoveSem`/`ConstRef` (0 double-free, self-move `&dref != &sref`, const/ternary).
- `[P0-3]`: Same-expression read-before-move sequencing conflict detection (`*p + consume(move(p))`,
  `take_two(*p, move(p))`, `p.id() + consume(move(p))`, `*p = consume(move(p))`, field/span alias).
- `[P0-4]`: `optional<T>`, `expected<T, E>`, `std::min`, `std::max`, `std::clamp` reject bitwise
  copy of `<= 8B` move-only / RAII classes.
- `[P0-5]`: Shadowing `T x = std::move(x);` stages outer `x` & `mkMarkDead` before inner decl.
- `[P0-6]`: `ConstRef` propagates `aVal.isConst` on `.array`; `Array<T>` adds `__cat_ptr`/
  `__cback_ptr`; `MoveSem` rejects `const T &&` params/locals for move-sensitive classes.
- `[P0-7]`: Inlined move-ctor / move-assign refreshes `addrTakenLocals` before recursive lowering.
- `[P0-8]`: `const RH & r = std::move(m_h);` in non-const `.sroa` method strips `.stdMove` and
  freezes `this->m_h` regardless of ABI.
- `[P0-9]`: NRVO `return std::move(p);` / `return p;` zeroes `addrTaken` `p` before scope unwind.
- `[P1-5]`: Discarded / unbound RAII returns (`MakeUnique`, `T &&`, methods, `function_ref`) free.
- `[P1-6]`: Prvalue field move evaluates base once and cleans up remaining fields; `__sroa` ctor
  `retTy` resolved via `findCtorByMangled` in `inferMoveExprTyIn`.
- `[P2-3..P2-6]`: `moveHooks` tracks `addrTakenLocals`, rejects `.memOnly` `T &&` params and
  `private:` destructors, and scans `(*this).m()` in `exprHasMethodOnThisOrParam`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR89MoveSemTest

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src.Slab

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: generic frontend soundness test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SoundnessR89MoveSemTest leaked arch imports: {arch.toList}"

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def runFlatOn (m : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 800000) :
    IO (Tup Val retTys × Mem 64) :=
  match LeanQbe.T.interpModuleRoFullAuto m fuel fn argTys retTys args m0
      (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-! ## 1. Stackalloc-Free Positive Module (`FlatInterp`, `FastInterp.RB64`, & `PrintC` ASan) -/

cpp0_decl! (wf := true, prune_inline := true) r89_fast_mod "
struct Audit {
  u32 live;
  u32 moves;
  u32 assigns;
  u32 dtors;
};

class TrackHandle {
private:
  Audit * m_aud;
  u32 m_id;
public:
  inline TrackHandle() : m_aud(nullptr), m_id(0u) {}
  inline TrackHandle(Audit * a, u32 id) : m_aud(a), m_id(id) {
    if (m_aud != nullptr) { m_aud->live += 1u; }
  }
  TrackHandle(const TrackHandle &) = delete;
  TrackHandle & operator=(const TrackHandle &) = delete;
  inline TrackHandle(TrackHandle && o) : m_aud(o.m_aud), m_id(o.m_id) {
    if (m_aud != nullptr) { m_aud->moves += 1u; }
    o.m_aud = nullptr;
    o.m_id = 0u;
  }
  inline TrackHandle & operator=(TrackHandle && o) {
    if (this != &o) {
      if (m_aud != nullptr) {
        m_aud->live -= 1u;
        m_aud->dtors += 1u;
      }
      m_aud = o.m_aud;
      m_id = o.m_id;
      if (m_aud != nullptr) { m_aud->assigns += 1u; }
      o.m_aud = nullptr;
      o.m_id = 0u;
    }
    return *this;
  }
  inline ~TrackHandle() {
    if (m_aud != nullptr) {
      m_aud->live -= 1u;
      m_aud->dtors += 1u;
    }
  }
  inline u32 id(void) const { return m_id; }
};

class RegHandle {
private:
  u32 * m_dtors;
public:
  inline RegHandle() : m_dtors(nullptr) {}
  inline RegHandle(u32 * d) : m_dtors(d) {}
  RegHandle(const RegHandle &) = delete;
  RegHandle & operator=(const RegHandle &) = delete;
  inline RegHandle(RegHandle && o) : m_dtors(o.m_dtors) {
    o.m_dtors = nullptr;
  }
  inline RegHandle & operator=(RegHandle && o) {
    if (this != &o) {
      if (m_dtors != nullptr) { *m_dtors += 1u; }
      m_dtors = o.m_dtors;
      o.m_dtors = nullptr;
    }
    return *this;
  }
  inline ~RegHandle() {
    if (m_dtors != nullptr) { *m_dtors += 1u; }
  }
  inline bool alive(void) const { return m_dtors != nullptr; }
};

struct DualAssign {
  u32 * m_moves;
  u32 m_val;
  inline DualAssign() : m_moves(nullptr), m_val(0u) {}
  inline DualAssign(u32 * m, u32 v) : m_moves(m), m_val(v) {}
  inline DualAssign(const DualAssign & o) : m_moves(o.m_moves), m_val(o.m_val) {}
  DualAssign & operator=(const DualAssign &) = default;
  inline DualAssign(DualAssign && o) : m_moves(o.m_moves), m_val(o.m_val) {
    if (m_moves != nullptr) { *m_moves += 1u; }
  }
  inline DualAssign & operator=(DualAssign && o) {
    if (this != &o) {
      m_moves = o.m_moves;
      m_val = o.m_val;
      if (m_moves != nullptr) { *m_moves += 1u; }
    }
    return *this;
  }
};

struct UptrBox {
  UniquePtr<u32> m_p;
  inline UptrBox() : m_p() {}
  inline UptrBox(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
};

// [P0-2] span<T> element lvalue moves, self-move guard, copy-assign, and field moves
extern \"C\" u32 test_r89_p02_span_moves(void * heap, Audit * a,
    RegHandle * rbuf, TrackHandle * tbuf, void * ubuf_raw,
    DualAssign * dbuf, UptrBox * bbox, u32 * dcnt) {
  UniquePtr<u32> * ubuf = reinterpret_cast<UniquePtr<u32> *>(ubuf_raw);
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  dcnt[0] = 0u;
  dcnt[1] = 0u;
  u32 acc = 0u;

  // 1. span<RegHandle>: move zeroes sp[0], single destruction
  RegHandle::init(&rbuf[0], &dcnt[0]);
  RegHandle::init(&rbuf[1], &dcnt[0]);
  span<RegHandle> rsp(rbuf, 2ULL);
  {
    RegHandle u = std::move(rsp[0]);
    if (rsp[0].alive() || !u.alive()) { return 1001u; }
    // Self-move on span element MUST be a no-op (no dtor!)
    rsp[1] = std::move(rsp[1]);
    if (!rsp[1].alive() || dcnt[0] != 0u) { return 1002u; }
    acc += 10u;
  }
  if (dcnt[0] != 1u) { return 1003u; }
  RegHandle::destroy(&rbuf[0]);
  RegHandle::destroy(&rbuf[1]);
  if (dcnt[0] != 2u) { return 1004u; }

  // 2. span<TrackHandle>: sp.at(0) move + sp[1] self-move guard (0 moves/assigns!)
  TrackHandle::init(&tbuf[0], a, 17u);
  TrackHandle::init(&tbuf[1], a, 23u);
  span<TrackHandle> tsp(tbuf, 2ULL);
  {
    TrackHandle th = std::move(tsp.at(0ULL));
    if (th.id() != 17u || tsp[0].id() != 0u) { return 1005u; }
    u32 mv_before = a->moves;
    u32 as_before = a->assigns;
    tsp[1] = std::move(tsp[1]);
    if (tsp[1].id() != 23u || a->moves != mv_before || a->assigns != as_before) {
      return 1006u;
    }
    acc += th.id() + tsp[1].id(); // +40
  }
  TrackHandle::destroy(&tbuf[0]);
  TrackHandle::destroy(&tbuf[1]);
  if (a->live != 0u || a->dtors != 2u) { return 1007u; }

  // 3. span<UniquePtr<u32>>: front() and back() moves zero slots (0 double-free, 0 leak)
  ubuf[0] = MakeUnique<u32>(heap, 31u);
  ubuf[1] = MakeUnique<u32>(heap, 29u);
  span<UniquePtr<u32>> usp(ubuf, 2ULL);
  {
    UniquePtr<u32> p0 = std::move(usp.front());
    UniquePtr<u32> p1 = std::move(usp.back());
    if (usp[0] != nullptr || usp[1] != nullptr) { return 1008u; }
    acc += *p0 + *p1; // +60
  }
  ubuf[0].reset();
  ubuf[1].reset();

  // 4. DualAssign lvalue copy-assign from span element does NOT invoke operator=(T &&)!
  dbuf[0] = DualAssign(&dcnt[1], 11u);
  span<DualAssign> dsp(dbuf, 1ULL);
  DualAssign dst_da(&dcnt[1], 0u);
  dcnt[1] = 0u;
  dst_da = dsp[0];
  if (dst_da.m_val != 11u || dcnt[1] != 0u) { return 1009u; }
  acc += dst_da.m_val; // +11

  // 5. span<UptrBox> field move & field self-move
  UptrBox::init(&bbox[0], heap, 19u);
  span<UptrBox> bsp(bbox, 1ULL);
  bsp[0].m_p = std::move(bsp[0].m_p);
  if (bsp[0].m_p == nullptr || *(bsp[0].m_p) != 19u) { return 1010u; }
  {
    UniquePtr<u32> stolen = std::move(bsp[0].m_p);
    if (bsp[0].m_p != nullptr || *stolen != 19u) { return 1011u; }
    acc += *stolen; // +19
  }
  UptrBox::destroy(&bbox[0]);
  return acc; // 10 + 40 + 60 + 11 + 19 = 140
}

// [P0-5] Shadowing direct move-construction `T x = std::move(x);`
extern \"C\" u32 test_r89_p05_shadow_self_move(void * heap, Audit * a) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  u32 acc = 0u;
  {
    UniquePtr<u32> x = MakeUnique<u32>(heap, 42u);
    {
      UniquePtr<u32> x = std::move(x);
      if (x == nullptr || *x != 42u) { return 2001u; }
      {
        UniquePtr<u32> x(std::move(x));
        if (x == nullptr || *x != 42u) { return 2002u; }
        acc += *x;
      }
    }
  }
  {
    TrackHandle h(a, 33u);
    {
      TrackHandle h = std::move(h);
      if (h.id() != 33u || a->moves != 1u || a->live != 1u) { return 2003u; }
      acc += h.id();
    }
    if (a->live != 0u || a->dtors != 1u) { return 2004u; }
  }
  if (a->live != 0u || a->dtors != 1u) { return 2005u; }
  return acc; // 42 + 33 = 75
}

// [P0-6] Positive const Array<UniquePtr<u32>> reads (stackalloc-free SROA)
static u32 read_const_arr(const Array<UniquePtr<u32>> & ca) {
  return *(ca[0]) + *(ca.front()) + *(ca.back());
}

extern \"C\" u32 test_r89_p06_const_array_reads(void * heap, void * arr_raw) {
  Array<UniquePtr<u32>> * arr = reinterpret_cast<Array<UniquePtr<u32>> *>(arr_raw);
  if (!arr->Init(heap, 2ULL)) { return 3001u; }
  (*arr)[0] = MakeUnique<u32>(heap, 10u);
  (*arr)[1] = MakeUnique<u32>(heap, 25u);
  u32 out = read_const_arr(*arr); // 10 + 10 + 25 = 45
  arr->Reset();
  return out;
}

// [P0-8] Positive non-const `.sroa` method reading `const RH & r = std::move(m_h);`
class SroaConstRefOk {
private:
  RegHandle m_h;
  u32 m_tag;
public:
  inline SroaConstRefOk(u32 * d, u32 tag) : m_h(d), m_tag(tag) {}
  inline u32 probe(void) {
    const RegHandle & r = std::move(m_h);
    return r.alive() ? m_tag : 0u;
  }
};

extern \"C\" u32 test_r89_p08_sroa_const_ref_ok(u32 * dcnt, SroaConstRefOk * heap_box) {
  *dcnt = 0u;
  u32 out = 0u;
  {
    SroaConstRefOk local_b(dcnt, 21u);
    out += local_b.probe();
  }
  if (*dcnt != 1u) { return 4001u; }
  SroaConstRefOk::init(heap_box, dcnt, 29u);
  out += heap_box->probe();
  SroaConstRefOk::destroy(heap_box);
  if (*dcnt != 2u) { return 4002u; }
  return out; // 21 + 29 = 50
}

// [P1-5] Discarded / unbound RAII function returns (`MakeUnique`, `T &&`, methods) -> 0 leaks!
static UniquePtr<u32> && steal_uptr_rr(UniquePtr<u32> & r) {
  return std::move(r);
}

struct UptrFactory {
  u32 m_bias;
  inline UptrFactory(u32 b) : m_bias(b) {}
  inline UniquePtr<u32> make_one(void * h, u32 v) const {
    return MakeUnique<u32>(h, v + m_bias);
  }
};

extern \"C\" u32 test_r89_p15_discarded_raii(void * heap, void * slot_raw) {
  UniquePtr<u32> * slot = reinterpret_cast<UniquePtr<u32> *>(slot_raw);
  MakeUnique<u32>(heap, 100u);
  std::move(MakeUnique<u32>(heap, 200u));
  u32 v = *MakeUnique<u32>(heap, 19u);
  UptrFactory fac(5u);
  fac.make_one(heap, 30u);
  v += *fac.make_one(heap, 11u); // +16
  slot[0] = MakeUnique<u32>(heap, 77u);
  steal_uptr_rr(slot[0]);
  if (slot[0] != nullptr) { return 5001u; }
  slot[1] = MakeUnique<u32>(heap, 25u);
  v += *steal_uptr_rr(slot[1]); // +25
  if (slot[1] != nullptr) { return 5002u; }
  slot[0].reset();
  slot[1].reset();
  return v; // 19 + 16 + 25 = 60
}

// [P1-6] Prvalue field move evaluates base ONCE, moves & zeroes m_p, destroys m_q (0 leak, 0 DF)
struct PairBox {
  UniquePtr<u32> m_p;
  UniquePtr<u32> m_q;
  inline PairBox(void * h, u32 vp, u32 vq)
      : m_p(MakeUnique<u32>(h, vp)), m_q(MakeUnique<u32>(h, vq)) {}
};

static PairBox make_pair_box(void * h, u32 vp, u32 vq, u32 * calls) {
  *calls += 1u;
  return PairBox(h, vp, vq);
}

static u32 consume_uptr_val(UniquePtr<u32> p) {
  return *p;
}

extern \"C\" u32 test_r89_p16_prval_field_move(void * heap, u32 * calls) {
  *calls = 0u;
  u32 acc = 0u;
  {
    UniquePtr<u32> u1 = std::move(make_pair_box(heap, 11u, 99u, calls).m_p);
    if (*calls != 1u || *u1 != 11u) { return 6001u; }
    UniquePtr<u32> u2 = make_pair_box(heap, 13u, 88u, calls).m_p;
    if (*calls != 2u || *u2 != 13u) { return 6002u; }
    acc += consume_uptr_val(std::move(make_pair_box(heap, 17u, 77u, calls).m_p));
    if (*calls != 3u) { return 6003u; }
    u1 = std::move(make_pair_box(heap, 19u, 66u, calls).m_p);
    if (*calls != 4u || *u1 != 19u) { return 6004u; }
    acc += *u1 + *u2; // 17 + 19 + 13 = 49
  }
  return acc; // 49
}

// [P2-5] `(*this).clear()` method call inside `.regHandle` move constructor staged properly
class DerefThisReg {
private:
  u32 * m_d;
public:
  inline DerefThisReg() : m_d(nullptr) {}
  inline DerefThisReg(u32 * d) : m_d(d) {}
  DerefThisReg(const DerefThisReg &) = delete;
  DerefThisReg & operator=(const DerefThisReg &) = delete;
  inline void set_ptr(u32 * p) { m_d = p; }
  inline u32 * take(void) { u32 * r = m_d; m_d = nullptr; return r; }
  inline DerefThisReg(DerefThisReg && o) : m_d(nullptr) {
    (*this).set_ptr(o.take());
  }
  inline ~DerefThisReg() { if (m_d != nullptr) { *m_d += 1u; } }
  inline bool alive(void) const { return m_d != nullptr; }
};

struct DerefThisPair {
  DerefThisReg a;
  DerefThisReg b;
  inline DerefThisPair(u32 * d1, u32 * d2) : a(d1), b(d2) {}
  DerefThisPair(const DerefThisPair &) = delete;
  DerefThisPair(DerefThisPair &&) = default;
};

extern \"C\" u32 test_r89_p25_deref_this_ctor(u32 * d1, u32 * d2) {
  *d1 = 0u; *d2 = 0u;
  {
    DerefThisPair p1(d1, d2);
    DerefThisPair p2 = std::move(p1);
    if (!p2.a.alive() || !p2.b.alive()) { return 7001u; }
  }
  if (*d1 != 1u || *d2 != 1u) { return 7002u; }
  return 37u;
}
"

private def r89FastFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r89_fast_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r89FastFullMod.checkAcyclic == true
#guard r89_fast_mod_fns.all Fn.noStackAlloc == true
#guard (PrintC.ppTModule r89FastFullMod).isOk
#guard (PrintC.ppTHeader r89FastFullMod).isOk

-- 1.1 `FlatInterp` parity on `r89FastFullMod` + C0Heap 0-leak / 0-double-free checks
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let ((h, ()), mh0) ← runFlatOn r89FastFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r89Fast c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((r02, ()), m1) ← runFlatOn r89FastFullMod "test_r89_p02_span_moves"
    [i64, i64, i64, i64, i64, i64, i64, i64] [i32]
    (h, sc, sc + 64#64, sc + 128#64, sc + 192#64, sc + 256#64, sc + 320#64, sc + 384#64, ()) mh0
  assertEqIO r02 140#32 "FlatInterp P0-2 span_moves"
  assertEqIO (loadVal m1 i64 (h + 56#64)) (some 0#64) "P0-2 live_allocs == 0"

  let ((r05, ()), m2) ← runFlatOn r89FastFullMod "test_r89_p05_shadow_self_move"
    [i64, i64] [i32] (h, sc, ()) m1
  assertEqIO r05 75#32 "FlatInterp P0-5 shadow_self_move"
  assertEqIO (loadVal m2 i64 (h + 56#64)) (some 0#64) "P0-5 live_allocs == 0"

  let ((r06, ()), m3) ← runFlatOn r89FastFullMod "test_r89_p06_const_array_reads"
    [i64, i64] [i32] (h, sc + 448#64, ()) m2
  assertEqIO r06 45#32 "FlatInterp P0-6 const_array_reads"
  assertEqIO (loadVal m3 i64 (h + 56#64)) (some 0#64) "P0-6 live_allocs == 0"

  let ((r08, ()), m4) ← runFlatOn r89FastFullMod "test_r89_p08_sroa_const_ref_ok"
    [i64, i64] [i32] (sc + 384#64, sc + 400#64, ()) m3
  assertEqIO r08 50#32 "FlatInterp P0-8 sroa_const_ref_ok"

  let ((r15, ()), m5) ← runFlatOn r89FastFullMod "test_r89_p15_discarded_raii"
    [i64, i64] [i32] (h, sc + 512#64, ()) m4
  assertEqIO r15 60#32 "FlatInterp P1-5 discarded_raii"
  assertEqIO (loadVal m5 i64 (h + 56#64)) (some 0#64) "P1-5 live_allocs == 0"

  let ((r16, ()), m6) ← runFlatOn r89FastFullMod "test_r89_p16_prval_field_move"
    [i64, i64] [i32] (h, sc + 384#64, ()) m5
  assertEqIO r16 49#32 "FlatInterp P1-6 prval_field_move"
  assertEqIO (loadVal m6 i64 (h + 56#64)) (some 0#64) "P1-6 live_allocs == 0"

  let ((r25, ()), m7) ← runFlatOn r89FastFullMod "test_r89_p25_deref_this_ctor"
    [i64, i64] [i32] (sc + 384#64, sc + 392#64, ()) m6
  assertEqIO r25 37#32 "FlatInterp P2-5 deref_this_ctor"
  assertEqIO (loadVal m7 i64 (h + 56#64)) (some 0#64) "r89Fast live_allocs == 0"
  assertEqIO (loadVal m7 i64 (h + 64#64)) (some 0#64) "r89Fast live_bytes == 0"
  assertEqIO (loadVal m7 i32 (h + 76#64)) free0 "r89Fast free_pages restored"

-- 1.2 Unfused & Fused `FastInterp.RB64` parity on `r89FastFullMod`
private def runR89FastSuite (fused : Bool) : IO Unit := do
  let prog ← match FastInterp.RB64.compileModuleRoOpt r89FastFullMod
      0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp compile failed (fused={fused})")
  let (roBA, _, _) ← match FastInterp.materializeRodataBytes r89FastFullMod 0x1000_0000 with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"materializeRodataBytes: {e}")
  let run1 (fn : Sym) (args : List UInt64) (m : Mem 64) : IO (UInt64 × Mem 64) :=
    match FastInterp.AVM.run prog 800000 (FastInterp.AVM.init prog fn args m) with
    | .done [r] m' => pure (r, m')
    | .done _ _ => throw (IO.userError s!"FastInterp {fn}: bad arity")
    | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
    | .trap => throw (IO.userError s!"FastInterp {fn}: trap")
  let poolCap : Nat := 65536
  let sc : UInt64 := poolCap.toUInt64
  let m0 := (roBA.data.toList.At 0x1000_0000#64).union (zeroMemRegion 0#64 (poolCap + 1024))
  let (h, m1) ← run1 "c0_heap_init" [0, poolCap.toUInt64] m0
  let (r02, m2) ← run1 "test_r89_p02_span_moves"
    [h, sc, sc + 64, sc + 128, sc + 192, sc + 256, sc + 320, sc + 384] m1
  assertEqIO r02.toUInt32 140 s!"FastInterp(fused={fused}) P0-2"
  let (r05, m3) ← run1 "test_r89_p05_shadow_self_move" [h, sc] m2
  assertEqIO r05.toUInt32 75 s!"FastInterp(fused={fused}) P0-5"
  let (r06, m4) ← run1 "test_r89_p06_const_array_reads" [h, sc + 448] m3
  assertEqIO r06.toUInt32 45 s!"FastInterp(fused={fused}) P0-6"
  let (r08, m5) ← run1 "test_r89_p08_sroa_const_ref_ok" [sc + 384, sc + 400] m4
  assertEqIO r08.toUInt32 50 s!"FastInterp(fused={fused}) P0-8"
  let (r15, m6) ← run1 "test_r89_p15_discarded_raii" [h, sc + 512] m5
  assertEqIO r15.toUInt32 60 s!"FastInterp(fused={fused}) P1-5"
  let (r16, m7) ← run1 "test_r89_p16_prval_field_move" [h, sc + 384] m6
  assertEqIO r16.toUInt32 49 s!"FastInterp(fused={fused}) P1-6"
  let (r25, _) ← run1 "test_r89_p25_deref_this_ctor" [sc + 384, sc + 392] m7
  assertEqIO r25.toUInt32 37 s!"FastInterp(fused={fused}) P2-5"

#eval runR89FastSuite false
#eval runR89FastSuite true

/-! ## 2. StackAlloc & `function_ref` Positive Module (`P0-1`, `P0-5`, `P0-7`, `P0-9`, `P2-3`) -/

cpp0_decl! (wf := true, prune_inline := true) r89_stack_mod "
struct Audit {
  u32 live;
  u32 moves;
  u32 assigns;
  u32 dtors;
};

class TrackHandle {
private:
  Audit * m_aud;
  u32 m_id;
public:
  inline TrackHandle() : m_aud(nullptr), m_id(0u) {}
  inline TrackHandle(Audit * a, u32 id) : m_aud(a), m_id(id) {
    if (m_aud != nullptr) { m_aud->live += 1u; }
  }
  TrackHandle(const TrackHandle &) = delete;
  TrackHandle & operator=(const TrackHandle &) = delete;
  inline TrackHandle(TrackHandle && o) : m_aud(o.m_aud), m_id(o.m_id) {
    if (m_aud != nullptr) { m_aud->moves += 1u; }
    o.m_aud = nullptr;
    o.m_id = 0u;
  }
  inline TrackHandle & operator=(TrackHandle && o) {
    if (this != &o) {
      if (m_aud != nullptr) {
        m_aud->live -= 1u;
        m_aud->dtors += 1u;
      }
      m_aud = o.m_aud;
      m_id = o.m_id;
      if (m_aud != nullptr) { m_aud->assigns += 1u; }
      o.m_aud = nullptr;
      o.m_id = 0u;
    }
    return *this;
  }
  inline ~TrackHandle() {
    if (m_aud != nullptr) {
      m_aud->live -= 1u;
      m_aud->dtors += 1u;
    }
  }
  inline u32 id(void) const { return m_id; }
};

// 32B .memOnly RAII class (fixed array forces .memOnly) for P0-5 shadowing move
class MemTrack {
private:
  Audit * m_aud;
  u64 m_arr[2];
  u32 m_id;
public:
  inline MemTrack() : m_aud(nullptr), m_id(0u) { m_arr[0] = 0ULL; m_arr[1] = 0ULL; }
  inline MemTrack(Audit * a, u32 id) : m_aud(a), m_id(id) {
    m_arr[0] = 1ULL; m_arr[1] = 2ULL;
    if (m_aud != nullptr) { m_aud->live += 1u; }
  }
  MemTrack(const MemTrack &) = delete;
  MemTrack & operator=(const MemTrack &) = delete;
  inline MemTrack(MemTrack && o) : m_aud(o.m_aud), m_id(o.m_id) {
    m_arr[0] = o.m_arr[0]; m_arr[1] = o.m_arr[1];
    if (m_aud != nullptr) { m_aud->moves += 1u; }
    o.m_aud = nullptr;
    o.m_id = 0u;
  }
  inline MemTrack & operator=(MemTrack && o) {
    if (this != &o) {
      if (m_aud != nullptr) { m_aud->live -= 1u; m_aud->dtors += 1u; }
      m_aud = o.m_aud;
      m_id = o.m_id;
      m_arr[0] = o.m_arr[0]; m_arr[1] = o.m_arr[1];
      if (m_aud != nullptr) { m_aud->assigns += 1u; }
      o.m_aud = nullptr;
      o.m_id = 0u;
    }
    return *this;
  }
  inline ~MemTrack() {
    if (m_aud != nullptr) { m_aud->live -= 1u; m_aud->dtors += 1u; }
  }
  inline u32 id(void) const { return m_id; }
};

struct UptrBox {
  UniquePtr<u32> m_p;
  inline UptrBox() : m_p() {}
  inline UptrBox(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
};

struct DualAssign {
  u32 * m_moves;
  u32 m_val;
  inline DualAssign() : m_moves(nullptr), m_val(0u) {}
  inline DualAssign(u32 * m, u32 v) : m_moves(m), m_val(v) {}
  inline DualAssign(const DualAssign & o) : m_moves(o.m_moves), m_val(o.m_val) {}
  DualAssign & operator=(const DualAssign &) = default;
  inline DualAssign(DualAssign && o) : m_moves(o.m_moves), m_val(o.m_val) {
    if (m_moves != nullptr) { *m_moves += 1u; }
  }
  inline DualAssign & operator=(DualAssign && o) {
    if (this != &o) {
      m_moves = o.m_moves;
      m_val = o.m_val;
      if (m_moves != nullptr) { *m_moves += 1u; }
    }
    return *this;
  }
};

// [P0-1] cpp0::function_ref by-value RAII, T&& param, T& return, discarded RAII return, DualAssign
static u32 fnref_consume_uptr(UniquePtr<u32> p) {
  return *p;
}

static u32 fnref_consume_rr(UniquePtr<u32> && p) {
  return *p;
}

static UniquePtr<u32> & fnref_get_slot(UptrBox * ub) {
  return ub->m_p;
}

static UniquePtr<u32> fnref_make_uptr(void * h) {
  return MakeUnique<u32>(h, 88u);
}

static DualAssign & fnref_get_da(DualAssign * p) {
  return *p;
}

static u32 invoke_val_cb(cpp0::function_ref<u32(UniquePtr<u32>)> cb, UniquePtr<u32> p) {
  return cb(std::move(p));
}

static u32 invoke_rr_cb(cpp0::function_ref<u32(UniquePtr<u32> &&)> cb, UniquePtr<u32> p) {
  return cb(std::move(p));
}

extern \"C\" u32 test_r89_p01_fnref_moves(void * heap, UptrBox * ub,
    DualAssign * da_slot, u32 * da_moves) {
  *da_moves = 0u;
  u32 acc = 0u;
  // 1. Static function target taking by-value UniquePtr (0 double/triple-free!)
  acc += invoke_val_cb(fnref_consume_uptr, MakeUnique<u32>(heap, 15u));
  // 2. Capturing lambda taking by-value UniquePtr (0 double/triple-free!)
  u32 bias = 5u;
  auto lam = [bias](UniquePtr<u32> p) { return *p + bias; };
  acc += invoke_val_cb(lam, MakeUnique<u32>(heap, 20u)); // +25
  // 3. function_ref taking UniquePtr &&
  acc += invoke_rr_cb(fnref_consume_rr, MakeUnique<u32>(heap, 12u)); // +12
  // 4. function_ref returning UniquePtr<u32> & -> std::move zeroes ub->m_p!
  UptrBox::init(ub, heap, 31u);
  cpp0::function_ref<UniquePtr<u32> &(UptrBox *)> ref_cb = fnref_get_slot;
  {
    UniquePtr<u32> stolen = std::move(ref_cb(ub));
    if (ub->m_p != nullptr || *stolen != 31u) {
      UptrBox::destroy(ub);
      return 1101u;
    }
    acc += *stolen; // +31
  }
  UptrBox::destroy(ub);
  // 5. Discarded RAII return from function_ref<UniquePtr<u32>(void *)> -> 0 leak!
  cpp0::function_ref<UniquePtr<u32>(void *)> mk_cb = fnref_make_uptr;
  mk_cb(heap);
  // 6. function_ref returning DualAssign & -> copy-assign (moves == 0!)
  *da_slot = DualAssign(da_moves, 17u);
  cpp0::function_ref<DualAssign &(DualAssign *)> da_cb = fnref_get_da;
  DualAssign dst_da(da_moves, 0u);
  *da_moves = 0u;
  dst_da = da_cb(da_slot);
  if (dst_da.m_val != 17u || *da_moves != 0u) { return 1102u; }
  acc += dst_da.m_val; // +17
  return acc; // 15 + 25 + 12 + 31 + 17 = 100
}

// [P0-6] Positive const-method array-member read (`m_arr[0]` on `.memOnly` local)
struct ConstArrReader {
  UniquePtr<u32> m_arr[2];
  inline ConstArrReader(void * h) {
    m_arr[0] = MakeUnique<u32>(h, 13u);
    m_arr[1] = MakeUnique<u32>(h, 17u);
  }
  inline u32 sum(void) const {
    return *(m_arr[0]) + *(m_arr[1]);
  }
};

extern \"C\" u32 test_r89_p06_const_member_arr(void * heap) {
  ConstArrReader cr(heap);
  return cr.sum(); // 30
}

// [P0-5] Shadowing direct move-construction on 32B .memOnly class
extern \"C\" u32 test_r89_p05_memonly_shadow(Audit * a) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  u32 out = 0u;
  {
    MemTrack x(a, 51u);
    {
      MemTrack x = std::move(x);
      if (x.id() != 51u || a->moves != 1u || a->live != 1u) { return 2101u; }
      out = x.id();
    }
    if (a->live != 0u || a->dtors != 1u) { return 2102u; }
  }
  if (a->live != 0u || a->dtors != 1u) { return 2103u; }
  return out; // 51
}

// [P0-7] Inlined move constructor with `TrackHandle & alias = tmp; tmp = std::move(alias);`
struct SelfAliasWrap {
  TrackHandle m_h;
  inline SelfAliasWrap() : m_h() {}
  inline SelfAliasWrap(Audit * a, u32 id) : m_h(a, id) {}
  SelfAliasWrap(const SelfAliasWrap &) = delete;
  SelfAliasWrap & operator=(const SelfAliasWrap &) = delete;
  inline SelfAliasWrap(SelfAliasWrap && o) {
    TrackHandle tmp = std::move(o.m_h);
    TrackHandle & alias = tmp;
    tmp = std::move(alias);
    m_h = std::move(tmp);
  }
};

struct SroaHeapSelf {
  UniquePtr<u32> m_p;
  inline SroaHeapSelf() : m_p() {}
  inline SroaHeapSelf(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline void take_from(UniquePtr<u32> & alias) {
    m_p = std::move(alias);
  }
  inline void self_direct(void) {
    m_p = std::move(m_p);
  }
};

extern \"C\" u32 test_r89_p07_inlined_ctor_self_alias(void * heap, Audit * a, SroaHeapSelf * sb) {
  a->live = 0u; a->moves = 0u; a->assigns = 0u; a->dtors = 0u;
  u32 acc = 0u;
  {
    SelfAliasWrap w1(a, 63u);
    SelfAliasWrap w2 = std::move(w1);
    if (w2.m_h.id() != 63u || a->live != 1u || a->dtors != 0u) { return 7101u; }
    acc += w2.m_h.id();
  }
  if (a->live != 0u || a->dtors != 1u) { return 7102u; }
  SroaHeapSelf::init(sb, heap, 27u);
  sb->take_from(sb->m_p);
  sb->self_direct();
  if (sb->m_p == nullptr || *(sb->m_p) != 27u) {
    SroaHeapSelf::destroy(sb);
    return 7103u;
  }
  acc += *(sb->m_p);
  SroaHeapSelf::destroy(sb);
  return acc; // 63 + 27 = 90
}

// [P0-9] NRVO `return std::move(p);` & `return p;` with `addrTaken` `p` + `Resetter r(&p)`!
struct UptrResetter {
  UniquePtr<u32> * m_p;
  u32 * m_was_null;
  inline UptrResetter(UniquePtr<u32> * p, u32 * wn) : m_p(p), m_was_null(wn) {}
  inline ~UptrResetter() {
    if (*m_p == nullptr) { *m_was_null += 1u; }
    m_p->reset();
  }
};

static UniquePtr<u32> make_ret_explicit_move(void * h, u32 v, u32 * was_null) {
  UniquePtr<u32> p = MakeUnique<u32>(h, v);
  UptrResetter r(&p, was_null);
  return std::move(p);
}

static UniquePtr<u32> make_ret_implicit_nrvo(void * h, u32 v, u32 * was_null) {
  UniquePtr<u32> p = MakeUnique<u32>(h, v);
  UptrResetter r(&p, was_null);
  return p;
}

extern \"C\" u32 test_r89_p09_nrvo_addrtaken(void * heap, u32 * was_null) {
  *was_null = 0u;
  u32 acc = 0u;
  {
    UniquePtr<u32> a = make_ret_explicit_move(heap, 41u, was_null);
    if (*was_null != 1u || a == nullptr || *a != 41u) { return 9101u; }
    UniquePtr<u32> b = make_ret_implicit_nrvo(heap, 59u, was_null);
    if (*was_null != 2u || b == nullptr || *b != 59u) { return 9102u; }
    // [P2-3] Taking `&c` and `UniquePtr<u32> & rc = c` after move-init decl works cleanly!
    UniquePtr<u32> c = std::move(a);
    UniquePtr<u32> * pc = &c;
    UniquePtr<u32> & rc = c;
    acc = *(*pc) + *rc + *b; // 41 + 41 + 59 = 141
  }
  return acc; // 141
}

// [R132 P0/P1] Positive `this`/`m_field`/`*this` move+reinit, move-ctor/assign & 9-hop ptr
class R132PairHolder {
public:
  UniquePtr<u32> m_a;
  UniquePtr<u32> m_b;
  u64 m_pad[2];
  inline R132PairHolder(void * h, u32 a, u32 b)
      : m_a(MakeUnique<u32>(h, a)), m_b(MakeUnique<u32>(h, b)) {
    m_pad[0] = 0ULL; m_pad[1] = 0ULL;
  }
  R132PairHolder(const R132PairHolder &) = delete;
  R132PairHolder & operator=(const R132PairHolder &) = delete;
  inline R132PairHolder(R132PairHolder && o)
      : m_a(std::move(o.m_a)), m_b(std::move(o.m_b)) {
    m_pad[0] = o.m_pad[0]; m_pad[1] = o.m_pad[1];
  }
  inline R132PairHolder & operator=(R132PairHolder && o) {
    if (this != &o) {
      m_a = std::move(o.m_a);
      m_b = std::move(o.m_b);
      m_pad[0] = o.m_pad[0]; m_pad[1] = o.m_pad[1];
    }
    return *this;
  }
  inline u32 take_reinit_read(void * h, u32 nv) {
    UniquePtr<u32> old = std::move(m_a);
    u32 acc = *old + *m_b;
    this->m_a = MakeUnique<u32>(h, nv);
    (*this).m_a = std::move((*this).m_a);
    m_a = std::move(m_a);
    return acc + *m_a;
  }
  inline u32 steal_this_reinit(R132PairHolder & other) {
    R132PairHolder tmp = std::move(*this);
    *this = std::move(other);
    return *(tmp.m_a) + *m_a + *m_b;
  }
};

extern \"C\" u32 test_r132_this_and_deep_ptr(void * heap) {
  u32 acc = 0u;
  {
    R132PairHolder ph1(heap, 10u, 20u);
    acc += ph1.take_reinit_read(heap, 30u); // 10 + 20 + 30 = 60
    R132PairHolder ph2(heap, 40u, 50u);
    acc += ph1.steal_this_reinit(ph2); // 30 + 40 + 50 = 120
  }
  {
    UniquePtr<u32> x = MakeUnique<u32>(heap, 42u);
    UniquePtr<u32> z = MakeUnique<u32>(heap, 7u);
    UniquePtr<u32> * pz = &z;
    UniquePtr<u32> * p0 = &x;
    UniquePtr<u32> * p1 = p0;
    UniquePtr<u32> * p2 = p1;
    UniquePtr<u32> * p3 = p2;
    UniquePtr<u32> * p4 = p3;
    UniquePtr<u32> * p5 = p4;
    UniquePtr<u32> * p6 = p5;
    UniquePtr<u32> * p7 = p6;
    UniquePtr<u32> * p8 = p7;
    UniquePtr<u32> y = std::move(*p8);
    acc += *y + *(*pz); // 42 + 7 = 49
  }
  return acc; // 60 + 120 + 49 = 229
}
"

private def r89StackFullMod : LeanQbe.T.Module :=
  let fns := c0AllocMod.fns ++ r89_stack_mod_fns
  { fns := topoSortFns fns.length [] fns
    externs := []
    exits := ["c0_abort"] }

#guard r89StackFullMod.checkAcyclic == true
#guard (PrintC.ppTModule r89StackFullMod).isOk
#guard (PrintC.ppTHeader r89StackFullMod).isOk

-- 2.1 `FlatInterp` parity on `r89StackFullMod` + C0Heap 0-leak / 0-double-free checks
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let sc : BitVec 64 := BitVec.ofNat 64 poolCap
  let m0 := zeroMemRegion 0#64 (poolCap + 1024)
  let ((h, ()), mh0) ← runFlatOn r89StackFullMod "c0_heap_init" [i64, i64] [i64]
    (0#64, BitVec.ofNat 64 poolCap, ()) m0
  assertEqIO (h != 0#64) true "r89Stack c0_heap_init"
  let free0 := loadVal mh0 i32 (h + 76#64)

  let ((r01, ()), m1) ← runFlatOn r89StackFullMod "test_r89_p01_fnref_moves"
    [i64, i64, i64, i64] [i32] (h, sc + 64#64, sc + 128#64, sc + 300#64, ()) mh0
  assertEqIO r01 100#32 "FlatInterp P0-1 fnref_moves"
  assertEqIO (loadVal m1 i64 (h + 56#64)) (some 0#64) "P0-1 live_allocs == 0"

  let ((r06m, ()), m1b) ← runFlatOn r89StackFullMod "test_r89_p06_const_member_arr"
    [i64] [i32] (h, ()) m1
  assertEqIO r06m 30#32 "FlatInterp P0-6 const_member_arr"
  assertEqIO (loadVal m1b i64 (h + 56#64)) (some 0#64) "P0-6m live_allocs == 0"

  let ((r05m, ()), m2) ← runFlatOn r89StackFullMod "test_r89_p05_memonly_shadow"
    [i64] [i32] (sc, ()) m1b
  assertEqIO r05m 51#32 "FlatInterp P0-5 memonly_shadow"

  let ((r07, ()), m3) ← runFlatOn r89StackFullMod "test_r89_p07_inlined_ctor_self_alias"
    [i64, i64, i64] [i32] (h, sc, sc + 192#64, ()) m2
  assertEqIO r07 90#32 "FlatInterp P0-7 inlined_ctor_self_alias"
  assertEqIO (loadVal m3 i64 (h + 56#64)) (some 0#64) "P0-7 live_allocs == 0"

  let ((r09, ()), m4) ← runFlatOn r89StackFullMod "test_r89_p09_nrvo_addrtaken"
    [i64, i64] [i32] (h, sc + 256#64, ()) m3
  assertEqIO r09 141#32 "FlatInterp P0-9 nrvo_addrtaken"
  let ((r132, ()), m5) ← runFlatOn r89StackFullMod "test_r132_this_and_deep_ptr"
    [i64] [i32] (h, ()) m4
  assertEqIO r132 229#32 "FlatInterp R132 this_and_deep_ptr"
  assertEqIO (loadVal m5 i64 (h + 56#64)) (some 0#64) "r89Stack live_allocs == 0"
  assertEqIO (loadVal m5 i64 (h + 64#64)) (some 0#64) "r89Stack live_bytes == 0"
  assertEqIO (loadVal m5 i32 (h + 76#64)) free0 "r89Stack free_pages restored"

-- 2.2 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def r89AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r89_fast.h\"\n" ++
  "#include \"r89_stack.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  size_t pool_sz = 128u * 1024u;\n" ++
  "  uint8_t * pool = (uint8_t *)calloc(1u, pool_sz);\n" ++
  "  ASSERT(pool != NULL);\n" ++
  "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)pool_sz);\n" ++
  "  ASSERT(h != 0ULL);\n" ++
  "  uint32_t free0 = *(const uint32_t *)(uintptr_t)(h + 76ULL);\n" ++
  "  uint8_t scratch[1024];\n" ++
  "  memset(scratch, 0, sizeof(scratch));\n" ++
  "  uint64_t sc = (uint64_t)(uintptr_t)scratch;\n" ++
  "  for (unsigned it = 0u; it < 200u; it++) {\n" ++
  "    ASSERT(test_r89_p02_span_moves(h, sc, sc + 64ULL, sc + 128ULL, sc + 192ULL,\n" ++
  "                                   sc + 256ULL, sc + 320ULL, sc + 384ULL) == 140u);\n" ++
  "    ASSERT(test_r89_p05_shadow_self_move(h, sc) == 75u);\n" ++
  "    ASSERT(test_r89_p06_const_array_reads(h, sc + 448ULL) == 45u);\n" ++
  "    ASSERT(test_r89_p06_const_member_arr(h) == 30u);\n" ++
  "    ASSERT(test_r89_p08_sroa_const_ref_ok(sc + 384ULL, sc + 400ULL) == 50u);\n" ++
  "    ASSERT(test_r89_p15_discarded_raii(h, sc + 512ULL) == 60u);\n" ++
  "    ASSERT(test_r89_p16_prval_field_move(h, sc + 384ULL) == 49u);\n" ++
  "    ASSERT(test_r89_p25_deref_this_ctor(sc + 384ULL, sc + 392ULL) == 37u);\n" ++
  "    ASSERT(test_r89_p01_fnref_moves(h, sc + 64ULL, sc + 128ULL, sc + 300ULL) == 100u);\n" ++
  "    ASSERT(test_r89_p05_memonly_shadow(sc) == 51u);\n" ++
  "    ASSERT(test_r89_p07_inlined_ctor_self_alias(h, sc, sc + 192ULL) == 90u);\n" ++
  "    ASSERT(test_r89_p09_nrvo_addrtaken(h, sc + 256ULL) == 141u);\n" ++
  "    ASSERT(test_r132_this_and_deep_ptr(h) == 229u);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"R89_MOVESEM_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let fastC ← match PrintC.ppTModule r89FastFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let fastH ← match PrintC.ppTHeader r89FastFullMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackOnlyMod : LeanQbe.T.Module := {
    fns := r89_stack_mod_fns
    externs := c0AllocMod.fns.map fun f => { name := f.name, as := f.as, rs := f.rs }
    exits := ["c0_abort"]
  }
  let stackC ← match PrintC.ppTModule stackOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stackH ← match PrintC.ppTHeader stackOnlyMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r89_movesem_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r89_fast.h") fastH
    IO.FS.writeFile (dir / "r89_fast.c") fastC
    IO.FS.writeFile (dir / "r89_stack.h") stackH
    IO.FS.writeFile (dir / "r89_stack.c") stackC
    IO.FS.writeFile (dir / "driver.c") r89AsanDriver
    let bin := dir / "r89_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r89_fast.c").toString, (dir / "r89_stack.c").toString
       , (dir / "driver.c").toString, "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R89_MOVESEM_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 3. Fail-Closed Compile-Time Negative Guards (ALL Audit R89 P0/P1/P2 Findings) -/

section NegativeGuards

-- [P0-1] UAM after `cb(std::move(p))` on `cpp0::function_ref<u32(UniquePtr<u32>)>` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(cpp0::function_ref<u32(UniquePtr<u32>)> cb, void * h) {
  auto p = MakeUnique<u32>(h, 7u);
  u32 v = cb(std::move(p));
  return v + *p;
}
") "moved-from variable 'p'"

-- [P0-1] Passing lvalue `p` to by-value move-only `function_ref` param REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(cpp0::function_ref<u32(UniquePtr<u32>)> cb, void * h) {
  auto p = MakeUnique<u32>(h, 7u);
  return cb(p);
}
") "copy"

-- [P0-1] Moving from `cpp0::function_ref<const UniquePtr<u32> &()>` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(cpp0::function_ref<const UniquePtr<u32> &()> cb) {
  UniquePtr<u32> u = std::move(cb());
  return *u;
}
") "const"

-- [P0-1] Ternary `cond ? cb(b1) : cb(b2)` on `function_ref<UniquePtr<u32> &(...)>` REJECTED!
#guard errHas (compileCpp0ToC0 "
struct B { UniquePtr<u32> p; };
u32 bad(cpp0::function_ref<UniquePtr<u32> &(B *)> cb, B * b1, B * b2, bool cond) {
  auto u = std::move(cond ? cb(b1) : cb(b2));
  return *u;
}
") "ternary '?:' on move-only/RAII class"

-- [P0-1] `cpp0::function_ref<u32(const UniquePtr<u32> &&)>` REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad(cpp0::function_ref<u32(const UniquePtr<u32> &&)> cb, void * h) {
  auto p = MakeUnique<u32>(h, 1u);
  return cb(std::move(p));
}
") "const"

-- [P0-2] Moving from `span<const RegHandle>` via `sp[0]` and `sp.at(0)` REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(span<const RH> sp) {
  RH u = std::move(sp[0]);
}
") "const"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(span<const RH> sp) {
  RH u = std::move(sp.at(0ULL));
}
") "const"

-- [P0-2] Ternary `cond ? sp[0] : sp[1]` on `span<RegHandle>` REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(span<RH> sp, bool cond) {
  RH u = std::move(cond ? sp[0] : sp[1]);
}
") "ternary '?:' on move-only/RAII class"

-- [P0-2] Passing `span<RH>` lvalue `sp[0]` by value into move-only param REJECTED!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void take(RH h) {}
void bad(span<RH> sp) {
  take(sp[0]);
}
") "copy"

-- [P0-3] Expression-level read + later `std::move` hoisting conflicts ALL REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(void * h) {
  auto p = MakeUnique<u32>(h, 9u);
  return *p + consume(std::move(p));
}
") "same expression"

#guard errHas (compileCpp0ToC0 "
u32 take_two(u32 v, UniquePtr<u32> p) { return v + *p; }
u32 bad(void * h) {
  auto p = MakeUnique<u32>(h, 9u);
  return take_two(*p, std::move(p));
}
") "same expression"

#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H(u32 v) : x(v) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
  u32 id() const { return x; }
};
u32 consume(H h) { return h.id(); }
u32 bad(void) {
  H p(5u);
  return p.id() + consume(std::move(p));
}
") "same expression"

#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
void bad(void * h) {
  auto p = MakeUnique<u32>(h, 9u);
  *p = consume(std::move(p));
}
") "same assignment"

#guard errHas (compileCpp0ToC0 "
struct H {
  u32 x;
  H(u32 v) : x(v) {}
  H(const H &) = delete;
  H(H && o) : x(o.x) { o.x = 0u; }
  u32 add(u32 y) const { return x + y; }
};
u32 consume(H h) { return h.x; }
u32 bad(void) {
  H p(5u);
  return p.add(consume(std::move(p)));
}
") "same expression"

#guard errHas (compileCpp0ToC0 "
struct Box { UniquePtr<u32> m_p; };
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(void * h) {
  Box b;
  b.m_p = MakeUnique<u32>(h, 9u);
  return *(b.m_p) + consume(std::move(b.m_p));
}
") "same expression"

#guard errHas (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
u32 bad(span<UniquePtr<u32>> sp) {
  return *(sp[0]) + consume(std::move(sp[0]));
}
") "same expression"

-- [P0-4] `optional<T>`, `expected<T, E>`, `std::min`/`max`/`clamp` on non-regHandle move-only
-- REJECTED! (8B `.regHandle` RAII `optional<T>`/`expected<T, E>` is supported by `C0PP-M4c`;
-- 16B `.sroa` move-only RAII remains strictly rejected.)
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
  u64 tag;
public:
  RH(u32 * x) : p(x), tag(0ULL) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p), tag(o.tag) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  RH h(p);
  auto o = optional<RH>::some(std::move(h));
}
") "non-copyable"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
  u64 tag;
public:
  RH(u32 * x) : p(x), tag(0ULL) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p), tag(o.tag) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  RH h(p);
  auto e = expected<RH, u32>::ok(std::move(h));
}
") "non-copyable"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
};
void bad(u32 * p) {
  RH h(p);
  auto e = expected<u32, RH>::err(std::move(h));
}
") "non-copyable"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
  bool operator<(const RH & o) const { return p < o.p; }
};
void bad(u32 * p1, u32 * p2) {
  RH a(p1);
  RH b(p2);
  RH c = std::min(a, b);
}
") "cannot copy move-only/RAII class"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
  bool operator<(const RH & o) const { return p < o.p; }
};
void bad(u32 * p1, u32 * p2, u32 * p3) {
  RH a(p1);
  RH b(p2);
  RH c(p3);
  RH d = std::clamp(a, b, c);
}
") "cannot copy move-only/RAII class"

-- [P0-5] Using outer `x` AFTER `{ UniquePtr<u32> x = std::move(x); }` REJECTED as UAM!
#guard errHas (compileCpp0ToC0 "
u32 bad(void * h) {
  UniquePtr<u32> x = MakeUnique<u32>(h, 42u);
  {
    UniquePtr<u32> x = std::move(x);
  }
  return *x;
}
") "moved-from variable 'x'"

-- [P0-6] `const` array subscript & decay + `const Array<T> &` + `const T &&` ALL REJECTED!
#guard errHas (compileCpp0ToC0 "
struct ConstArrBox {
  UniquePtr<u32> m_arr[2];
  ConstArrBox(void * h) { m_arr[0] = MakeUnique<u32>(h, 1u); }
  void steal(void) const {
    UniquePtr<u32> & r = m_arr[0];
    auto s = std::move(r);
  }
};
") "const"

#guard errHas (compileCpp0ToC0 "
struct ConstArrBox {
  UniquePtr<u32> m_arr[2];
  ConstArrBox(void * h) { m_arr[0] = MakeUnique<u32>(h, 1u); }
  void leak_ptr(void) const {
    UniquePtr<u32> * p = m_arr;
    (void)p;
  }
};
") "const"

#guard errHas (compileCpp0ToC0 "
void bad(const Array<UniquePtr<u32>> & ca) {
  auto s = std::move(ca[0]);
}
") "const"

#guard errHas (compileCpp0ToC0 "
void bad(const Array<UniquePtr<u32>> & ca) {
  UniquePtr<u32> & r = ca[0];
  auto s = std::move(r);
}
") "const"

#guard errHas (compileCpp0ToC0 "
void bad(const UniquePtr<u32> && p) {}
") "const"

#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  auto p = MakeUnique<u32>(h, 1u);
  const UniquePtr<u32> && rr = std::move(p);
}
") "const"

-- [P0-8] `const RH & r = std::move(m_h);` in non-const `.sroa` method MUST freeze `m_h`!
#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH() : p(nullptr) {}
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  RH & operator=(RH && o) { p = o.p; o.p = nullptr; return *this; }
  ~RH() { if (p) *p += 1u; }
  bool ok() const { return p != nullptr; }
};
class SroaBox {
  RH m_h;
  u32 m_tag;
public:
  SroaBox(u32 * p) : m_h(p), m_tag(1u) {}
  bool bad(void) {
    const RH & r = std::move(m_h);
    m_h = RH();
    return r.ok();
  }
};
") "alias"

#guard errHas (compileCpp0ToC0 "
class RH {
  u32 * p;
public:
  RH() : p(nullptr) {}
  RH(u32 * x) : p(x) {}
  RH(const RH &) = delete;
  RH(RH && o) : p(o.p) { o.p = nullptr; }
  ~RH() { if (p) *p += 1u; }
  bool ok() const { return p != nullptr; }
};
class SroaBox {
  RH m_h;
  u32 m_tag;
public:
  SroaBox(u32 * p) : m_h(p), m_tag(1u) {}
  bool bad(void) {
    const auto & r = std::move(m_h);
    RH stolen = std::move(m_h);
    return r.ok() && stolen.ok();
  }
};
") "alias"

-- [P1-6] `__sroa` ctor temporaries in ternary & cast REJECTED!
#guard errHas (compileCpp0ToC0 "
struct PairH {
  u32 * p;
  u32 id;
  PairH(u32 * x, u32 i) : p(x), id(i) {}
  PairH(const PairH &) = delete;
  PairH(PairH && o) : p(o.p), id(o.id) { o.p = nullptr; }
  ~PairH() { if (p) *p += 1u; }
};
void bad(u32 * p, bool cond) {
  auto x = cond ? PairH(p, 1u) : PairH(p, 2u);
}
") "ternary '?:' on move-only/RAII class"

#guard errHas (compileCpp0ToC0 "
struct PairH {
  u32 * p;
  u32 id;
  PairH(u32 * x, u32 i) : p(x), id(i) {}
  PairH(const PairH &) = delete;
  PairH(PairH && o) : p(o.p), id(o.id) { o.p = nullptr; }
  ~PairH() { if (p) *p += 1u; }
};
u64 bad(u32 * p) {
  return (u64)PairH(p, 1u);
}
") "cannot cast move-only/RAII class"

-- [P2-4] `.memOnly` `T &&` parameter on regular function REJECTED up-front!
#guard errHas (compileCpp0ToC0 "
struct BigMem {
  u64 arr[4];
  BigMem() { arr[0] = 0ULL; }
  BigMem(const BigMem &) = delete;
  BigMem(BigMem && o) { arr[0] = o.arr[0]; o.arr[0] = 0ULL; }
};
void bad(BigMem && x) {}
") "non-SROA class"

-- [P2-6] Local move-init decl of class with `private:` destructor REJECTED!
#guard errHas (compileCpp0ToC0 "
class PrivDtor {
  u32 x;
  ~PrivDtor() { x = 0u; }
public:
  PrivDtor(u32 v) : x(v) {}
  PrivDtor(const PrivDtor &) = delete;
  PrivDtor(PrivDtor && o) : x(o.x) { o.x = 0u; }
};
void bad(PrivDtor & y) {
  PrivDtor x = std::move(y);
}
") "private"

-- [R132 P0] `std::move(m_p)` / `std::move(this->m_p)` / `std::move(*this)` UAM & double-move
#guard errHas (compileCpp0ToC0 "
class Holder {
public:
  UniquePtr<u32> m_p;
  inline Holder(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline u32 bad_uam(void) {
    UniquePtr<u32> stolen = std::move(m_p);
    return *m_p + *stolen;
  }
};
") "moved-from variable 'this->m_p'"

#guard errHas (compileCpp0ToC0 "
class Holder {
public:
  UniquePtr<u32> m_p;
  inline Holder(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline u32 bad_double(void) {
    UniquePtr<u32> a = std::move(this->m_p);
    UniquePtr<u32> b = std::move(this->m_p);
    return *a + *b;
  }
};
") "moved-from variable 'this->m_p'"

#guard errHas (compileCpp0ToC0 "
class Holder {
public:
  UniquePtr<u32> m_p;
  inline Holder(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline u32 bad_this_uam(void) {
    Holder copy = std::move(*this);
    return *m_p + *(copy.m_p);
  }
};
") "moved-from variable 'this'"

#guard errHas (compileCpp0ToC0 "
class Holder {
public:
  UniquePtr<u32> m_p;
  inline Holder(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline u32 bad_deref_this_field(void) {
    UniquePtr<u32> s = std::move((*this).m_p);
    return *m_p + *s;
  }
};
") "moved-from variable 'this->m_p'"

#guard errHas (compileCpp0ToC0 "
class Holder {
public:
  UniquePtr<u32> m_p;
  inline Holder(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline u32 bad_ref_to_field(void) {
    UniquePtr<u32> & r = m_p;
    UniquePtr<u32> s = std::move(r);
    return *m_p + *s;
  }
};
") "moved-from"

#guard errHas (compileCpp0ToC0 "
struct Base {
  UniquePtr<u32> m_p;
  inline Base(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
};
struct Derived : public Base {
  inline Derived(void * h, u32 v) : Base(h, v) {}
  inline u32 bad_inherited(void) {
    UniquePtr<u32> s = std::move(m_p);
    return *m_p + *s;
  }
};
") "moved-from"

#guard errHas (compileCpp0ToC0 "
struct ArrHolder {
  UniquePtr<u32> m_arr[2];
  inline ArrHolder(void * h) {
    m_arr[0] = MakeUnique<u32>(h, 1u);
    m_arr[1] = MakeUnique<u32>(h, 2u);
  }
  inline u32 bad_arr(void) {
    UniquePtr<u32> s = std::move(m_arr[0]);
    return *(m_arr[0]) + *s;
  }
};
") "moved-from"

-- [R132 P1] 9-hop pointer chain & deep struct/pointer-to-pointer chains REJECTED!
#guard errHas (compileCpp0ToC0 "
u32 bad_deep_ptr(void * heap) {
  UniquePtr<u32> x = MakeUnique<u32>(heap, 42u);
  UniquePtr<u32> * p0 = &x;
  UniquePtr<u32> * p1 = p0;
  UniquePtr<u32> * p2 = p1;
  UniquePtr<u32> * p3 = p2;
  UniquePtr<u32> * p4 = p3;
  UniquePtr<u32> * p5 = p4;
  UniquePtr<u32> * p6 = p5;
  UniquePtr<u32> * p7 = p6;
  UniquePtr<u32> * p8 = p7;
  UniquePtr<u32> y = std::move(*p8);
  return *x + *y;
}
") "moved-from"

#guard errHas (compileCpp0ToC0 "
u32 bad_deep_pp(void * heap) {
  UniquePtr<u32> x = MakeUnique<u32>(heap, 42u);
  UniquePtr<u32> * p0 = &x;
  UniquePtr<u32> ** p1 = &p0;
  UniquePtr<u32> *** p2 = &p1;
  UniquePtr<u32> **** p3 = &p2;
  UniquePtr<u32> ***** p4 = &p3;
  UniquePtr<u32> ****** p5 = &p4;
  UniquePtr<u32> ******* p6 = &p5;
  UniquePtr<u32> ******** p7 = &p6;
  UniquePtr<u32> ********* p8 = &p7;
  UniquePtr<u32> y = std::move(*********p8);
  return *x + *y;
}
") "moved-from"

#guard errHas (compileCpp0ToC0 "
struct L7 { UniquePtr<u32> p; };
struct L6 { L7 f7; };
struct L5 { L6 f6; };
struct L4 { L5 f5; };
struct L3 { L4 f4; };
struct L2 { L3 f3; };
struct L1 { L2 f2; };
u32 bad_deep_struct_ptr(void * heap) {
  L1 s;
  s.f2.f3.f4.f5.f6.f7.p = MakeUnique<u32>(heap, 42u);
  L1 * ptr = &s;
  UniquePtr<u32> y = std::move(ptr->f2.f3.f4.f5.f6.f7.p);
  return *(s.f2.f3.f4.f5.f6.f7.p) + *y;
}
") "moved-from"

private def r132DeepPtrAm : MoveAliasMap := {
  ptrAliases := ({} : Std.HashMap String (List MoveConflictKey))
    |>.insert "p8" [.derefElem "p7" (some 0) []]
    |>.insert "p7" [.derefElem "p6" (some 0) []]
    |>.insert "p6" [.derefElem "p5" (some 0) []]
    |>.insert "p5" [.derefElem "p4" (some 0) []]
    |>.insert "p4" [.derefElem "p3" (some 0) []]
    |>.insert "p3" [.derefElem "p2" (some 0) []]
    |>.insert "p2" [.derefElem "p1" (some 0) []]
    |>.insert "p1" [.derefElem "p0" (some 0) []]
    |>.insert "p0" [.wholeVar "x"]
}

#guard
  let (ks8, w8) := expandConflictKeyWithWidened r132DeepPtrAm (.derefElem "p8" (some 0) [])
    (fuel := 8) (includeCap := false)
  let (ksDef, wDef) := expandConflictKeyWithWidened r132DeepPtrAm (.derefElem "p8" (some 0) [])
    (includeCap := false)
  w8 && !ks8.contains (.wholeVar "x") && !wDef && ksDef.contains (.wholeVar "x")

-- Direct `checkMoveBody` guard verifying `widened = true` (diamond ptrAliases) conservatively
-- marks `addrTaken` `x` moved via `markUnknownAddrTakenMoved` even when `derefRootMayBeUnknown`
-- is `false` on `p1`.
private def r132WidenedMoveBodyCheck : Except String Unit :=
  let upTy := QualType.plain (.uniquePtr (QualType.plain .u32))
  let ptrUpTy := QualType.plain (.ptr upTy)
  let body : List CppStmt := [
    .decl upTy "x" .zeroInit,
    .decl upTy "d" .zeroInit,
    .decl ptrUpTy "p0" (.expr (.unary .addrOf (.var "x"))),
    .decl ptrUpTy "p1" (.expr (.var "p0")),
    .ifStmt (.boolLit true)
      (.assign (.var "p1") none (.binary .add (.var "p0") (.intLit 1 .ll true))) none,
    .decl upTy "y" (.expr (.stdMove (.unary .deref (.var "p1")))),
    .retStmt [.binary .add (.unary .deref (.var "x")) (.unary .deref (.var "y"))]
  ]
  checkMoveBody {} [] body none (QualType.plain .u32)

#guard errHas r132WidenedMoveBodyCheck "moved-from"

-- [R133 P1] `(u64)this` / `(Holder *)addr` aliasing MUST mark `__this__` in `addrTakenLocals`
#guard errHas (compileCpp0ToC0 "
class Holder {
public:
  UniquePtr<u32> m_p;
  inline Holder(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline u32 bad_u64_alias(void) {
    u64 addr = (u64)this;
    Holder * p = (Holder *)addr;
    UniquePtr<u32> s = std::move(p->m_p);
    return *m_p + *s;
  }
};
") "moved-from"

#guard errHas (compileCpp0ToC0 "
class Holder {
public:
  UniquePtr<u32> m_p;
  inline Holder(void * h, u32 v) : m_p(MakeUnique<u32>(h, v)) {}
  inline u32 bad_u64_alias_read(void) {
    u64 addr = (u64)this;
    Holder * p = (Holder *)addr;
    UniquePtr<u32> s = std::move(m_p);
    return *(p->m_p) + *s;
  }
};
") "moved-from"

-- [R133 P2] `expandArrowFieldDerefKeys` propagates inner `widened` flag & `MoveSemCheck` uses it
private def r133ArrowFieldAm : MoveAliasMap := {
  ptrAliases := ({} : Std.HashMap String (List MoveConflictKey))
    |>.insert "pbp" [.wholeVar "b"]
    |>.insert "b.p" [.fieldPath "q" ["f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8"]]
}

#guard
  match expandArrowFieldDerefKeys {} r133ArrowFieldAm (.arrow (.var "pbp") "p") ["m_p"] with
  | some (_, w) => w
  | none => false

private def r133ArrowFieldSym : SymbolTable :=
  let upTy := QualType.plain (.structTag ["Up"] false)
  let l8Ty := QualType.plain (.structTag ["L8"] false)
  let ptrL8Ty := QualType.plain (.ptr l8Ty)
  let clsMap : Std.HashMap String ClassInfo :=
    ({} : Std.HashMap String ClassInfo)
      |>.insert "Up" { canonName := "Up", isMoveOnly := true, hasMoveCtor := true }
      |>.insert "L8" { canonName := "L8", fields := [{ name := "m_p", ty := upTy }] }
      |>.insert "L7" { canonName := "L7", fields := [{ name := "f8", ty := l8Ty }] }
      |>.insert "L6" {
        canonName := "L6"
        fields := [{ name := "f7", ty := QualType.plain (.structTag ["L7"] false) }]
      }
      |>.insert "L5" {
        canonName := "L5"
        fields := [{ name := "f6", ty := QualType.plain (.structTag ["L6"] false) }]
      }
      |>.insert "L4" {
        canonName := "L4"
        fields := [{ name := "f5", ty := QualType.plain (.structTag ["L5"] false) }]
      }
      |>.insert "L3" {
        canonName := "L3"
        fields := [{ name := "f4", ty := QualType.plain (.structTag ["L4"] false) }]
      }
      |>.insert "L2" {
        canonName := "L2"
        fields := [{ name := "f3", ty := QualType.plain (.structTag ["L3"] false) }]
      }
      |>.insert "L1" {
        canonName := "L1"
        fields := [{ name := "f2", ty := QualType.plain (.structTag ["L2"] false) }]
      }
      |>.insert "Root" {
        canonName := "Root"
        fields := [{ name := "f1", ty := QualType.plain (.structTag ["L1"] false) }]
      }
      |>.insert "Box" { canonName := "Box", fields := [{ name := "p", ty := ptrL8Ty }] }
  { classes := clsMap }

private def r133ArrowFieldWidenedMoveBody : Except String Unit :=
  let upTy := QualType.plain (.structTag ["Up"] false)
  let l8Ty := QualType.plain (.structTag ["L8"] false)
  let boxTy := QualType.plain (.structTag ["Box"] false)
  let ptrBoxTy := QualType.plain (.ptr boxTy)
  let rootTy := QualType.plain (.structTag ["Root"] false)
  let qChain : CppExpr :=
    .field (.field (.field (.field (.field (.field (.field (.field
      (.var "q") "f1") "f2") "f3") "f4") "f5") "f6") "f7") "f8"
  let body : List CppStmt := [
    .decl rootTy "q" .zeroInit,
    .decl upTy "z" .zeroInit,
    .decl (QualType.plain (.ptr upTy)) "pz" (.expr (.unary .addrOf (.var "z"))),
    .decl boxTy "b" .zeroInit,
    .assign (.dot (.var "b") "p") none (.unary .addrOf qChain),
    .decl ptrBoxTy "pbp" (.expr (.unary .addrOf (.var "b"))),
    .decl upTy "y" (.expr (.stdMove (.field (.cast l8Ty (.arrow (.var "pbp") "p")) "m_p"))),
    .retStmt [.var "z"]
  ]
  checkMoveBody r133ArrowFieldSym [] body none upTy

#guard errHas r133ArrowFieldWidenedMoveBody "moved-from"

-- [R134 P3] `.field` plain read path also checks `expandArrowFieldDerefKeys` when
-- `exprAccessKey?` returns `none`
private def r134ArrowFieldReadWidenedBody (moveZ : Bool) : Except String Unit :=
  let upTy := QualType.plain (.structTag ["Up"] false)
  let l8Ty := QualType.plain (.structTag ["L8"] false)
  let boxTy := QualType.plain (.structTag ["Box"] false)
  let ptrBoxTy := QualType.plain (.ptr boxTy)
  let rootTy := QualType.plain (.structTag ["Root"] false)
  let qChain : CppExpr :=
    .field (.field (.field (.field (.field (.field (.field (.field
      (.var "q") "f1") "f2") "f3") "f4") "f5") "f6") "f7") "f8"
  let moveStmts : List CppStmt :=
    if moveZ then [.decl upTy "mz" (.expr (.stdMove (.var "z")))] else []
  let body : List CppStmt := [
    .decl rootTy "q" .zeroInit,
    .decl upTy "z" .zeroInit,
    .decl (QualType.plain (.ptr upTy)) "pz" (.expr (.unary .addrOf (.var "z"))),
    .decl boxTy "b" .zeroInit,
    .assign (.dot (.var "b") "p") none (.unary .addrOf qChain),
    .decl ptrBoxTy "pbp" (.expr (.unary .addrOf (.var "b")))
  ] ++ moveStmts ++ [
    .decl upTy "y" (.expr (.field (.cast l8Ty (.arrow (.var "pbp") "p")) "m_p")),
    .retStmt [.var "y"]
  ]
  checkMoveBody r133ArrowFieldSym [] body none upTy

#guard errHas (r134ArrowFieldReadWidenedBody true) "moved-from"
#guard (r134ArrowFieldReadWidenedBody false).isOk

end NegativeGuards

/-! ## 4. `<= std3` Axiom Audit Gate -/

theorem r89_movesem_wf_std3 :
    (∀ f ∈ r89_fast_mod_fns, f.Wf) ∧ (∀ f ∈ r89_stack_mod_fns, f.Wf) :=
  ⟨r89_fast_mod_fns_wf, r89_stack_mod_fns_wf⟩

#assert_std3 r89_movesem_wf_std3

end LeanQbeTest.T.SoundnessR89MoveSemTest
