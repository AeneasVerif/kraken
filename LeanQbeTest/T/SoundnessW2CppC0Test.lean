/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Lower
import LeanQbe.T.Frontend.C0.Elab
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
meta import LeanQbe.T.Frontend.C0.Parser
meta import LeanQbe.T.Frontend.C0.Lower
meta import LeanQbe.T.Frontend.C0.Elab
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
# Wave-2 P0 C0 & C++0 Soundness Regression Suite (`SoundnessW2CppC0Test`)

M6 private-import leaf test verifying closure of all 12 Wave-2 C0 and C++0 P0 soundness findings:
1. C0 P0-1 (`C0/Lower.lean`): `continue` inside shadowed inner block / `switch` of `for` loop pops
   inner scope before executing `step`.
2. C0 P0-2 (`C0/Syntax.lean`, `C0/Lower.lean`): C99 typed constant expression evaluation (`.cast`,
   unsigned `~0u >> 31`, `(0u - 1u) < 0u`, `constTable` constant index folding, `switch` `case`).
3. C++0 P0-1 (`ClassRaiiLower.lean`, `ConstRef.lean`): `__cval` `hasMutableReinterpret` ABI parity
   and whole-TU `populateAliasReinterpretInfo` across namespaces, methods, ctors, dtors, and ops.
4. C++0 P0-2 (`ConstRef.lean`): `writableCapsOfQual` through `u32 * const *`, `const Wrap &`,
   `const span<u32> &`, and `const UniquePtr<u32> &`.
5. C++0 P0-3 (`ConstRef.lean`, `ClassRaii.lean`, `Cpp/Lower.lean`): `const T &` to `this->field`
   inside `.sroaThis` / `.regThis` non-const methods & constructors freezes `this->field`.
6. C++0 P0-4 (`ClassRaii.lean`, `MoveSem.lean`): By-value RAII parameters (named, unnamed, moved,
   conditionally moved, and `compileCpp0ClassRaii`) destroyed once in callee.
7. C++0 P0-5 (`ClassRaiiLower.lean`): `synthesizeHelper` `flattenSroaParamList` &
   `flattenSroaRetQual` across `ctorVal`, `ctorSroa`, `ctorMem`, `methodVal`, and `methodSroa`.
8. C++0 P0-6 (`ConstRef.lean`, `MoveSem.lean`, `BoringContainers.lean`, `OverloadStd.lean`):
   Move-only/RAII copy rejection across all lvalues & complete lvalue move-assignment / `std::move`.
9. C++0 P0-7 (`MoveSem.lean`): `checkMoveUseAfterMove` & `pruneMovedDtors` fixpoint across `goto`
   labels and `switch` arm fallthrough.
10. C++0 P0-8 (`BoringContainers.lean`): Nested `UniquePtr<UniquePtr<T>>`, `Array<UniquePtr<T>>`,
    and `UniquePtr<OuterWithSubobjDtor>` child initialization and destruction.
11. C++0 P0-9 (`ConstEval.lean`, `Cxx17Sugar.lean`, `Mangle.lean`): `constexpr` `for`-loop `break`
    mutation preservation and typed unsigned `~` / `>>` / `<`.
12. C++0 P0-10 (`MonoTemplates.lean`, `MonoState.lean`): Collision-free instantiation of same-arg
    overloaded function templates, member templates, and overload-specific explicit specializations.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.SoundnessW2CppC0Test

open _root_.Std
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

private def errHasAny {α : Type} (res : Except String α) (needles : List String) : Bool :=
  match res with
  | .error msg => needles.any (strHas msg)
  | .ok _ => false

private def compileC0Source (src : String) : Except String LModule := do
  let tu ← parseC0 src
  lowerTranslationUnit tu

-- Architecture-isolation guard: generic frontend soundness test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SoundnessW2CppC0Test leaked arch imports: {arch.toList}"

/-! ## 1. C0 Regression Module + Canary-Checked Bump Allocator (`c0_w2_mod`) -/

c0_decl! (wf := true, prune_inline := true) c0_w2_mod "
struct TrackHeap {
  u64 next_addr;
  u64 alloc_cnt;
  u64 free_cnt;
};

u64 c0_calloc(void * raw_h, u64 count, u64 elem_size) {
  struct TrackHeap * h = (struct TrackHeap *)raw_h;
  u64 bytes = count * elem_size;
  u64 aligned = (bytes + 7ULL) & ~7ULL;
  if (aligned == 0ULL) {
    aligned = 8ULL;
  }
  u64 hdr = h->next_addr;
  u64 payload = hdr + 8ULL;
  h->next_addr = payload + aligned;
  h->alloc_cnt = h->alloc_cnt + 1ULL;
  *(u64 *)hdr = 0xABCD1234ULL;
  for (u64 k = 0ULL; k < aligned; k = k + 1ULL) {
    *((u8 *)payload + k) = (u8)0;
  }
  return payload;
}

void c0_free(void * raw_h, u64 p) {
  struct TrackHeap * h = (struct TrackHeap *)raw_h;
  check(p >= 8ULL);
  u64 * hdr = (u64 *)(p - 8ULL);
  check(*hdr == 0xABCD1234ULL);
  *hdr = 0xDEADDEADULL;
  h->free_cnt = h->free_cnt + 1ULL;
}

// C0 P0-2: Typed constant evaluation (casts, unsigned ~0u >> 31, unsigned wrap <, constTable)
static const u32 kC0Tbl[4] = { 10u, 20u, 30u, 777u };

_Static_assert(((~0u >> 31) + 2) == 3, \"~0u >> 31 logical shift\");
_Static_assert((u8)-1 == 255, \"u8 cast wrap\");
_Static_assert((i8)255 == -1, \"i8 cast wrap\");
_Static_assert((u32)-1 == 4294967295u, \"u32 cast wrap\");
_Static_assert(!((0u - 1u) < 0u), \"unsigned wrap lt\");
_Static_assert(((1 ? -1 : 0u) >> 31) == 1u, \"ternary common unsigned type\");

u32 c0_const_tbl_fold(void) {
  return kC0Tbl[(~0u >> 31) + 2];
}

u32 c0_const_tbl_and_switch(u64 x) {
  u32 base = kC0Tbl[(~0u >> 31) + 2];
  u32 tag = 0u;
  switch (x) {
    case (u32)-1:
      tag = 42u;
      break;
    case ~0ULL:
      tag = 99u;
      break;
    default:
      tag = 5u;
      break;
  }
  return base + tag;
}

// C0 P0-1: `continue` inside shadowed inner block and switch arm of `for` loop
u64 c0_shadow_for_cont(u64 n) {
  u64 acc = 0ULL;
  for (u64 i = 0ULL; i < n; i++) {
    u64 i = 100ULL;
    if (i > 50ULL) {
      acc += 7ULL;
      continue;
    }
    acc += 999ULL;
  }
  return acc;
}

u64 c0_shadow_for_switch_nested(u64 n) {
  u64 acc = 0ULL;
  for (u64 i = 0ULL; i < n; i++) {
    switch (i & 1ULL) {
      case 0: {
        u64 i = 500ULL;
        acc += i / 100ULL;
        continue;
      }
      default:
        break;
    }
    for (u64 j = 0ULL; j < 2ULL; j++) {
      u64 j = 77ULL;
      if (j == 77ULL) {
        acc += 3ULL;
        continue;
      }
    }
  }
  return acc;
}
"

/-! ## 2. C++0 Wave-2 Soundness Regression Module (`cpp_w2_mod`) -/

cpp0_decl! (wf := true, prune_inline := true) cpp_w2_mod "
extern \"C\" {
  u64 c0_calloc(void * h, u64 count, u64 elem_size);
  void c0_free(void * h, u64 p);
}

namespace w2 {

// P0-9: constexpr for-loop break mutation preservation & unsigned ~ / >> / <
constexpr u32 sum_to_break(u32 k) {
  u32 acc = 0u;
  for (u32 i = 1u; i <= 10u; i++) {
    acc += i;
    if (i == k) {
      break;
    }
  }
  return acc;
}

constexpr u32 ce_ushr(void) {
  return (~0u) >> 1;
}

constexpr bool ce_uwrap_lt(void) {
  u32 z = 0u;
  z -= 1u;
  return z < 0u;
}

template<u32 V>
struct NttpPin {
  static constexpr u32 VAL = V;
};

static_assert(sum_to_break(3u) == 6u, \"constexpr for break preserves acc\");
static_assert(NttpPin<sum_to_break(4u)>::VAL == 10u, \"ConstEval for break NTTP\");
static_assert(ce_ushr() == 2147483647u, \"Cxx17Sugar unsigned bitnot shr\");
static_assert(NttpPin<ce_ushr()>::VAL == 2147483647u, \"ConstEval unsigned bitnot shr\");
static_assert(!ce_uwrap_lt(), \"constexpr unsigned wrap lt\");
static_assert(!((0u - 1u) < 0u), \"top-level unsigned wrap lt\");

static constexpr u32 PIN_SUM3 = sum_to_break(3u);
static constexpr u32 PIN_USHR = ce_ushr();

u32 get_constexpr_pins(void) {
  return PIN_SUM3 + NttpPin<sum_to_break(4u)>::VAL +
         (PIN_USHR == 0x7FFFFFFFu ? 100u : 0u);
}

// C0 P0-1 via C++0 lowering: shadowed inner variable + continue in for loop
u64 cpp_shadow_for_cont(u64 n) {
  u64 acc = 0ULL;
  for (u64 i = 0ULL; i < n; i++) {
    u64 i = 99ULL;
    if (i == 99ULL) {
      acc += 11ULL;
      continue;
    }
  }
  return acc;
}

// P0-1: __cval hasMutableReinterpret ABI + whole-TU populateAliasReinterpretInfo propagation
namespace dirty_ns {
  inline void poke_addr(u64 raw_addr, u32 val) {
    u32 * p = reinterpret_cast<u32 *>(raw_addr);
    *p = val;
  }

  u32 ns_caller(const u32 & r, u64 raw_addr) {
    poke_addr(raw_addr, 66u);
    return r;
  }
}

struct DirtyHelper {
  u32 tag;
  inline void mut_poke(u64 raw_addr, u32 val) const {
    *reinterpret_cast<u32 *>(raw_addr) = val;
  }
};

struct CValDirtyBox {
  u32 seed;
  inline u32 read_via_cval(const u32 & r, u64 raw_addr) const {
    DirtyHelper dh = {0};
    dh.mut_poke(raw_addr, 88u);
    return r + seed;
  }
};

struct DirtyDtor {
  u64 addr;
  inline DirtyDtor(u64 a) : addr(a) {}
  inline ~DirtyDtor() {
    *reinterpret_cast<u32 *>(addr) = 73u;
  }
};

u32 caller_with_dirty_ctor(const u32 & r, u64 raw_addr) {
  {
    DirtyDtor dd(raw_addr);
  }
  return r;
}

u32 test_cval_and_dirty_prop(u32 * buf) {
  u64 raw = reinterpret_cast<u64>(buf);
  *buf = 10u;
  CValDirtyBox local_box = {0};
  local_box.seed = 2u;
  u32 a = local_box.read_via_cval(*buf, raw); // 88 + 2 = 90
  *buf = 10u;
  u32 b = dirty_ns::ns_caller(*buf, raw);     // 66
  *buf = 10u;
  u32 c = caller_with_dirty_ctor(*buf, raw);  // 73
  return a * 10000u + b * 100u + c;
}

// P0-2: writableCapsOfQual through const *, const Wrap &, const span<u32> &, const UniquePtr<u32> &
u32 alias_ptr_const_ptr(const u32 & r, u32 * const * pp) {
  **pp = 51u;
  return r;
}

struct PtrWrap {
  u32 * p;
};

u32 alias_const_wrap(const u32 & r, const PtrWrap & w) {
  *w.p = 52u;
  return r;
}

u32 alias_const_span(const u32 & r, const span<u32> & sp) {
  sp[0ULL] = 53u;
  return r;
}

u32 alias_const_uptr(const u32 & r, const UniquePtr<u32> & up) {
  *up = 54u;
  return r;
}

u32 test_writable_caps(void * heap, u32 * slot, u32 ** pp_slot, UniquePtr<u32> * up_slot) {
  *slot = 1u;
  *pp_slot = slot;
  u32 a = alias_ptr_const_ptr(*slot, pp_slot);
  *slot = 2u;
  PtrWrap pw = {0};
  pw.p = slot;
  u32 b = alias_const_wrap(*slot, pw);
  *slot = 3u;
  auto sp = MakeSpan(slot, 1ULL);
  u32 c = alias_const_span(*slot, sp);
  *up_slot = MakeUnique<u32>(heap, 4u);
  u32 d = alias_const_uptr(**up_slot, *up_slot);
  *up_slot = UniquePtr<u32>();
  return a * 1000000u + b * 10000u + c * 100u + d;
}

// P0-3 positive counterpart: >7-field .memOnly struct CAN mutate this->a under const u64 & r = a
struct BigMem8 {
  u64 a; u64 b; u64 c; u64 d; u64 e; u64 f; u64 g; u64 h;
  u64 mutate_mem_this(void) {
    a = 10ULL;
    const u64 & r = a;
    a = 99ULL;
    return r;
  }
};

u64 test_memonly_this_alias(BigMem8 * bm) {
  return bm->mutate_mem_this();
}

// P0-5: synthesizeHelper flattenSroaParamList & flattenSroaRetQual across ctor/method helpers
struct Pair16 {
  u64 a;
  u64 b;
  inline Pair16(u64 x = 0ULL, u64 y = 0ULL) : a(x), b(y) {}
  inline Pair16(Pair16 && o) : a(o.a), b(o.b) {
    o.a = 0ULL;
    o.b = 0ULL;
  }
  inline Pair16 add_const(Pair16 other) const {
    return Pair16(a + other.a, b + other.b);
  }
  inline Pair16 add_mut(Pair16 delta) {
    a += delta.a;
    b += delta.b;
    return Pair16(a, b);
  }
};

struct RegAcc {
  u64 sum;
  inline RegAcc(Pair16 p) : sum(p.a + p.b) {}
  inline Pair16 bump_and_split(Pair16 p) {
    sum += p.a + p.b;
    return Pair16(sum, p.b + 1ULL);
  }
};

struct SroaHolder {
  u64 k;
  u64 v;
  inline SroaHolder(Pair16 p, u64 scale) : k(p.a * scale), v(p.b * scale) {}
};

struct MemHolder {
  u64 f0; u64 f1; u64 f2; u64 f3; u64 f4; u64 f5; u64 f6; u64 f7;
  inline MemHolder(Pair16 p)
      : f0(p.a), f1(p.b), f2(0), f3(0), f4(0), f5(0), f6(0), f7(p.a + p.b) {}
};

u64 test_sroa_helper_flattening(MemHolder * mh) {
  RegAcc ra(Pair16(3ULL, 4ULL));                 // ctorVal w/ SROA param (sum = 7)
  Pair16 r1 = ra.bump_and_split(Pair16(10ULL, 20ULL)); // methodVal w/ SROA param & ret ({37,21})
  SroaHolder sh(std::move(r1), 2ULL);            // ctorSroa w/ SROA param (k=74, v=42)
  Pair16 base(3ULL, 4ULL);
  Pair16 p3 = base.add_const(Pair16(10ULL, 20ULL)); // const methodSroa ({13, 24})
  Pair16 p4 = p3.add_mut(Pair16(1ULL, 2ULL));    // mut methodSroa w/ SROA param & ret ({14, 26})
  u64 p4sum = p4.a + p4.b;
  MemHolder::init(mh, std::move(p4));            // ctorMem w/ SROA param (f7 = 40)
  return ra.sum + sh.k + sh.v + p4sum + mh->f7;  // 37 + 74 + 42 + 40 + 40 = 233
}

// Tracked move-only RAII handle & counter object for P0-4, P0-6, P0-7, P0-8
class TrackHandle {
private:
  u32 * m_dtors;
  u32 m_id;
public:
  inline TrackHandle() : m_dtors(nullptr), m_id(0u) {}
  inline TrackHandle(u32 * dtors, u32 id) : m_dtors(dtors), m_id(id) {}
  TrackHandle(const TrackHandle &) = delete;
  TrackHandle & operator=(const TrackHandle &) = delete;
  inline TrackHandle(TrackHandle && o) : m_dtors(o.m_dtors), m_id(o.m_id) {
    o.m_dtors = nullptr;
    o.m_id = 0u;
  }
  inline TrackHandle & operator=(TrackHandle && o) {
    if (this != &o) {
      if (m_dtors != nullptr) {
        *m_dtors += 1u;
      }
      m_dtors = o.m_dtors;
      m_id = o.m_id;
      o.m_dtors = nullptr;
      o.m_id = 0u;
    }
    return *this;
  }
  inline ~TrackHandle() {
    if (m_dtors != nullptr) {
      *m_dtors += 1u;
    }
  }
  inline u32 id(void) const { return m_id; }
};

// P0-4: By-value RAII parameters (named, unnamed, conditionally moved)
u32 sink_named_raii(TrackHandle h) {
  return h.id();
}

void sink_unused_uptr(UniquePtr<TrackHandle> up) {}

u32 cond_take_param(TrackHandle h, bool take, TrackHandle * out) {
  if (take) {
    *out = std::move(h);
    return 1u;
  }
  return h.id();
}

u32 test_byval_raii_params(void * heap, u32 * dtors, TrackHandle * slot) {
  *dtors = 0u;
  TrackHandle h1(dtors, 10u);
  u32 s1 = sink_named_raii(std::move(h1));              // dtors = 1
  u32 s2 = sink_named_raii(TrackHandle(dtors, 11u));    // dtors = 2
  if (s1 + s2 != 21u) {
    return 998u;
  }
  auto up = MakeUnique<TrackHandle>(heap);
  TrackHandle::init(up.get(), dtors, 12u);
  sink_unused_uptr(std::move(up));             // dtors = 3, heap freed!
  TrackHandle::init(slot);
  u32 r1 = cond_take_param(TrackHandle(dtors, 20u), true, slot);  // moved into *slot: dtors = 3
  u32 r2 = cond_take_param(TrackHandle(dtors, 30u), false, slot); // destroyed in callee: dtors=4
  if (r1 != 1u || r2 != 30u || slot->id() != 20u) {
    return 999u;
  }
  *slot = TrackHandle(); // destroys 20u in *slot -> dtors = 5
  return *dtors;
}

// P0-6: Complete MoveSem lvalue move-assignment (*p, p->f, arr[i++], T& ref, std::move(*p))
struct HandleBox {
  TrackHandle h;
};

static inline TrackHandle * next_handle_slot(TrackHandle * base, u32 * idx_calls) {
  u32 k = *idx_calls;
  *idx_calls = k + 1u;
  return &base[k];
}

u32 test_lval_move_assign(void * heap, TrackHandle * slots, HandleBox * hbox,
    u32 * dtors, u32 * idx_calls) {
  *dtors = 0u;
  *idx_calls = 0u;
  TrackHandle::init(&slots[0], dtors, 1u);
  TrackHandle::init(&slots[1], dtors, 2u);
  TrackHandle::init(&hbox->h, dtors, 3u);

  // 1. `*next_handle_slot(...) = std::move(u)`: side effect runs ONCE, old slots[0] destroyed!
  TrackHandle u1(dtors, 10u);
  *next_handle_slot(slots, idx_calls) = std::move(u1); // dtors = 1, idx_calls = 1

  // 2. `hbox->h = std::move(u2)`: old hbox->h destroyed!
  TrackHandle u2(dtors, 20u);
  hbox->h = std::move(u2); // dtors = 2

  // 3. `TrackHandle & ref = slots[1]; ref = std::move(u3);`: old slots[1] destroyed!
  TrackHandle & ref = slots[1];
  TrackHandle u3(dtors, 30u);
  ref = std::move(u3); // dtors = 3

  // 4. Self-move `*p = std::move(*p)` is alias-safe!
  slots[0] = std::move(slots[0]); // dtors still 3, slots[0].id() == 10

  // 5. `Array<TrackHandle>` element move-assign + `std::move(arr[0])` extraction
  u32 extracted_id = 0u;
  {
    Array<TrackHandle> arr;
    if (!arr.Init(heap, 2ULL)) {
      return 999u;
    }
    arr[0ULL] = TrackHandle(dtors, 40u);
    arr[1ULL] = TrackHandle(dtors, 50u);
    arr[0ULL] = TrackHandle(dtors, 41u); // destroys 40u -> dtors = 4
    TrackHandle ext = std::move(arr[1ULL]); // zeros arr[1ULL]!
    extracted_id = ext.id() + arr[0ULL].id(); // 50 + 41 = 91
  } // destroys ext (50u) + arr[0] (41u), arr[1] is zeroed -> dtors = 6

  u32 live_ids = slots[0].id() + slots[1].id() + hbox->h.id(); // 10 + 30 + 20 = 60
  slots[0] = TrackHandle();
  slots[1] = TrackHandle();
  hbox->h = TrackHandle(); // destroys 3 live slots -> dtors = 9
  return (*dtors) * 10000u + (*idx_calls) * 1000u + extracted_id * 10u +
         (live_ids == 60u ? 1u : 0u);
}

// P0-7: MoveSem goto & switch-fallthrough soundness (0 double-free, 0 leak)
u32 goto_move_then_jump(u32 * dtors, bool cond) {
  TrackHandle u(dtors, 1u);
  u32 acc = 0u;
  if (cond) {
    TrackHandle u2 = std::move(u);
    acc = u2.id();
    goto done;
  }
  return 10u;
done:
  return 19u + acc;
}

u32 goto_jump_over_move(u32 * dtors, bool cond) {
  TrackHandle u(dtors, 2u);
  u32 acc = 30u;
  if (cond) {
    goto done;
  }
  {
    TrackHandle u2 = std::move(u);
    acc = 28u + u2.id();
  }
done:
  return acc;
}

u32 switch_fallthrough_move(u32 * dtors, u32 k) {
  TrackHandle u(dtors, 3u);
  u32 out = 0u;
  switch (k) {
    case 0u: {
      TrackHandle u2 = std::move(u);
      out = u2.id();
    }
    fallthrough;
    case 1u:
      out += 10u;
      break;
    default:
      out = u.id() + 20u;
      break;
  }
  return out;
}

u32 test_goto_and_switch_moves(u32 * dtors) {
  *dtors = 0u;
  u32 a = goto_move_then_jump(dtors, true);   // +1 dtor
  u32 b = goto_move_then_jump(dtors, false);  // +1 dtor
  u32 c = goto_jump_over_move(dtors, true);   // +1 dtor (was leaked before fix!)
  u32 d = goto_jump_over_move(dtors, false);  // +1 dtor
  u32 e0 = switch_fallthrough_move(dtors, 0u); // 13, +1 dtor
  u32 e1 = switch_fallthrough_move(dtors, 1u); // 10, +1 dtor
  u32 e2 = switch_fallthrough_move(dtors, 2u); // 23, +1 dtor
  // total dtors = 7; sum = 20 + 10 + 30 + 30 + 13 + 10 + 23 = 136
  return (*dtors) * 1000u + (a + b + c + d + e0 + e1 + e2);
}

// P0-8: BoringContainers nested UniquePtr<UniquePtr<T>>, Array<UniquePtr<T>>,
// and UniquePtr<OuterWithSubobjDtor>
class AutoTick {
private:
  u32 * m_ticks;
public:
  inline AutoTick() : m_ticks(nullptr) {}
  inline void arm(u32 * t) { m_ticks = t; }
  inline ~AutoTick() {
    if (m_ticks != nullptr) {
      *m_ticks += 1u;
    }
  }
};

struct OuterWithSubDtor {
  AutoTick sub;
  u32 payload;
};

u32 test_nested_boring_containers(void * heap, u32 * ticks) {
  *ticks = 0u;
  // 1. UniquePtr<UniquePtr<AutoTick>>
  {
    auto outer = MakeUnique<UniquePtr<AutoTick>>(heap);
    auto inner = MakeUnique<AutoTick>(heap);
    inner->arm(ticks);
    *outer = std::move(inner);
  } // destroys AutoTick (+1) and frees both inner & outer blocks!
  u32 after_nested_uptr = *ticks; // 1

  // 2. Array<UniquePtr<AutoTick>>
  {
    Array<UniquePtr<AutoTick>> arr;
    if (!arr.Init(heap, 3ULL)) {
      return 999u;
    }
    for (u64 i = 0ULL; i < 3ULL; i++) {
      auto item = MakeUnique<AutoTick>(heap);
      item->arm(ticks);
      arr[i] = std::move(item);
    }
  } // destroys all 3 AutoTicks (+3) and frees 3 items + array buffer!
  u32 after_arr_uptr = *ticks; // 4

  // 3. UniquePtr<OuterWithSubDtor> (no explicit ~OuterWithSubDtor, only hasSubobjDtor!)
  u32 pay = 0u;
  {
    auto uo = MakeUnique<OuterWithSubDtor>(heap);
    uo->sub.arm(ticks);
    uo->payload = 77u;
    pay = uo->payload;
  } // runs OuterWithSubDtor::destroy -> ~AutoTick (+1) and frees block!
  return after_nested_uptr * 10000u + after_arr_uptr * 1000u + (*ticks) * 100u + pay;
}

// P0-10: Overloaded function templates & member templates with identical canonArgs
template<typename T>
u32 ov_pick(T * p) {
  return *p + 100u;
}

template<typename T>
u32 ov_pick(T x) {
  return x + 1u;
}

template<typename T>
u32 ov_pick(T x, T y) {
  return x + y + 200u;
}

// Mutually recursive overloaded function templates (tests `inProgress` non-collision!)
template<typename T>
u32 peel_or_inc(T x) {
  return x + 5u;
}

template<typename T>
u32 peel_or_inc(T * p) {
  return peel_or_inc(*p) + 30u;
}

// Explicit specialization targeting ONLY the pointer overload `spec_ov(T *)`
template<typename T>
u32 spec_ov(T x) {
  return x + 2u;
}

template<typename T>
u32 spec_ov(T * p) {
  return *p + 20u;
}

template<>
u32 spec_ov<u32>(u32 * p) {
  return *p + 500u;
}

struct MemTmplOv {
  u32 base;
  template<typename T>
  inline u32 apply(T * p) const { return base + *p + 40u; }
  template<typename T>
  inline u32 apply(T x) const { return base + x + 4u; }
};

template<typename U>
struct ClsTmplMemOv {
  U scale;
  template<typename T>
  inline u32 run(T * p) const { return static_cast<u32>(scale) * (*p) + 80u; }
  template<typename T>
  inline u32 run(T x) const { return static_cast<u32>(scale) * x + 8u; }
};

u32 test_overloaded_fn_templates(u32 * slot) {
  *slot = 7u;
  u32 a1 = ov_pick(slot);             // 107
  u32 a2 = ov_pick(7u);               // 8
  u32 a3 = ov_pick(7u, 3u);           // 210
  u32 a4 = ov_pick<u32>(slot);        // 107
  u32 a5 = ov_pick<u32>(9u);          // 10
  u32 r1 = peel_or_inc(slot);         // (7 + 5) + 30 = 42
  u32 s1 = spec_ov(slot);             // 507 (specialized ptr overload)
  u32 s2 = spec_ov(7u);               // 9   (primary value overload unaffected!)
  MemTmplOv mo = {0};
  mo.base = 10u;
  u32 m1 = mo.apply(slot);            // 57
  u32 m2 = mo.apply(7u);              // 21
  ClsTmplMemOv<u32> co = {0};
  co.scale = 2u;
  u32 c1 = co.run(slot);              // 94
  u32 c2 = co.run(7u);                // 22
  return a1 + a2 + a3 + a4 + a5 + r1 + s1 + s2 + m1 + m2 + c1 + c2;
}

} // namespace w2
"

/-! ## 3. Fail-Closed Non-Movable By-Value RAII Parameter Guard (`compileCpp0ClassRaii`) -/

#guard errHas (compileCpp0ClassRaii "
class Guard8 {
  u32 * m_p;
public:
  inline Guard8(u32 * p) : m_p(p) { *m_p = 99u; }
  inline ~Guard8() { *m_p = 5u; }
};
void sink_guard(Guard8 g) {}
") "non-copyable"

/-! ## 4. Compile-Time & Execution Parity Checks (`FlatInterp` + `FastInterp` + Zero-Leak Heap) -/

private def w2Mod : LeanQbe.T.Module :=
  { fns := c0_w2_mod_fns ++ cpp_w2_mod_fns, externs := [], exits := ["c0_abort"] }

#guard (PrintC.ppTModule w2Mod).isOk

private def zeroMem (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At 0#64

private def writeBytes (m : Mem 64) (addr : BitVec 64) (bs : List UInt8) : Mem 64 :=
  bs.zipIdx.foldl (fun acc (b, i) => acc.insert (addr + BitVec.ofNat 64 i) b) m

private def writeU32 (m : Mem 64) (addr : BitVec 64) (v : BitVec 32) : Mem 64 :=
  let bs := (List.range 4).map fun i => UInt8.ofNat ((v.toNat >>> (8 * i)) &&& 0xFF)
  writeBytes m addr bs

private def writeU64 (m : Mem 64) (addr : BitVec 64) (v : BitVec 64) : Mem 64 :=
  let bs := (List.range 8).map fun i => UInt8.ofNat ((v.toNat >>> (8 * i)) &&& 0xFF)
  writeBytes m addr bs

private def initHeapMem (totalBytes : Nat := 2048) (heapHdr : BitVec 64 := 64#64)
    (arenaStart : BitVec 64 := 512#64) : Mem 64 :=
  let m := zeroMem totalBytes
  let m := writeU64 m heapHdr arenaStart
  let m := writeU64 m (heapHdr + 8#64) 0#64
  writeU64 m (heapHdr + 16#64) 0#64

private def runFlat {argTys retTys : List Ty} (fn : Sym) (args : Tup Val argTys)
    (m0 : Mem 64) : IO (Tup Val retTys × Mem 64) :=
  match interpModule w2Mod 600000 fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterp {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterp {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterp {fn}: exit {f}")

private def runFast1 (fused : Bool) (fn : Sym) (args : List UInt64) (m0 : Mem 64) :
    IO (UInt64 × Mem 64) := do
  let prog0 ← match FastInterp.compile w2Mod with
    | .ok p => pure p
    | .error _ => throw (IO.userError s!"FastInterp compile failed on {fn}")
  let prog := if fused then FastInterp.fuse prog0 else prog0
  match FastInterp.AVM.run prog 600000 (FastInterp.AVM.init prog fn args m0) with
  | .done [r] m' => pure (r, m')
  | .done _ _ => throw (IO.userError s!"FastInterp {fn}: unexpected return arity")
  | .outOfFuel => throw (IO.userError s!"FastInterp {fn}: outOfFuel")
  | .trap => throw (IO.userError s!"FastInterp {fn}: trap")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def assertZeroHeapLeaks (m : Mem 64) (heapHdr : BitVec 64) (expectedAllocs : BitVec 64)
    (msg : String) : IO Unit := do
  let allocs := loadVal m i64 (heapHdr + 8#64)
  let frees := loadVal m i64 (heapHdr + 16#64)
  assertEqIO allocs (some expectedAllocs) s!"{msg} alloc_cnt"
  assertEqIO frees (some expectedAllocs) s!"{msg} free_cnt (0 leaks)"

#eval show IO Unit from do
  let m0 := initHeapMem 2048 64#64 512#64

  -- 1. C0 P0-2: const table `kC0Tbl[(~0u >> 31) + 2]` == 777 & `case (u32)-1:` vs `case ~0ULL:`
  let ((rSw32, ()), _) ← runFlat (argTys := [i64]) (retTys := [i32])
    "c0_const_tbl_and_switch" (0xFFFFFFFF#64, ()) m0
  assertEqIO rSw32 819#32 "c0_const_tbl_and_switch((u32)-1)"
  let ((rSw64, ()), _) ← runFlat (argTys := [i64]) (retTys := [i32])
    "c0_const_tbl_and_switch" (0xFFFFFFFFFFFFFFFF#64, ()) m0
  assertEqIO rSw64 876#32 "c0_const_tbl_and_switch(~0ULL)"

  -- 2. C0 P0-1 & C++0: shadowed inner local + continue in for loop
  let ((rForC0, ()), _) ← runFlat (argTys := [i64]) (retTys := [i64])
    "c0_shadow_for_cont" (5#64, ()) m0
  assertEqIO rForC0 35#64 "c0_shadow_for_cont(5)"
  let ((rForSw, ()), _) ← runFlat (argTys := [i64]) (retTys := [i64])
    "c0_shadow_for_switch_nested" (4#64, ()) m0
  -- i=0 -> +5, i=1 -> +6, i=2 -> +5, i=3 -> +6 => 22
  assertEqIO rForSw 22#64 "c0_shadow_for_switch_nested(4)"
  let ((rForCpp, ()), _) ← runFlat (argTys := [i64]) (retTys := [i64])
    "w2__cpp_shadow_for_cont" (4#64, ()) m0
  assertEqIO rForCpp 44#64 "w2__cpp_shadow_for_cont(4)"

  -- 3. C++0 P0-9: constexpr for-loop break & unsigned ~ / >> / <
  let ((rCe, ()), _) ← runFlat (argTys := []) (retTys := [i32])
    "w2__get_constexpr_pins" () m0
  assertEqIO rCe 116#32 "w2__get_constexpr_pins"

  -- 4. C++0 P0-1: __cval dirty ABI + populateAliasReinterpretInfo whole-TU propagation
  let ((rDirty, ()), _) ← runFlat (argTys := [i64]) (retTys := [i32])
    "w2__test_cval_and_dirty_prop" (128#64, ()) m0
  -- 90 * 10000 + 66 * 100 + 73 = 906673
  assertEqIO rDirty 906673#32 "w2__test_cval_and_dirty_prop"

  -- 5. C++0 P0-2: writableCapsOfQual through const *, const Wrap &, const span &, const UniquePtr &
  let ((rCaps, ()), mCaps) ← runFlat (argTys := [i64, i64, i64, i64]) (retTys := [i32])
    "w2__test_writable_caps" (64#64, 128#64, 136#64, 160#64, ()) m0
  assertEqIO rCaps 51525354#32 "w2__test_writable_caps"
  assertZeroHeapLeaks mCaps 64#64 1#64 "w2__test_writable_caps"

  -- 6. C++0 P0-3 positive .memOnly counterpart
  let ((rMemThis, ()), _) ← runFlat (argTys := [i64]) (retTys := [i64])
    "w2__test_memonly_this_alias" (128#64, ()) m0
  assertEqIO rMemThis 99#64 "w2__test_memonly_this_alias"

  -- 7. C++0 P0-5: synthesizeHelper SROA param/ret flattening
  let ((rSroaH, ()), _) ← runFlat (argTys := [i64]) (retTys := [i64])
    "w2__test_sroa_helper_flattening" (128#64, ()) m0
  assertEqIO rSroaH 233#64 "w2__test_sroa_helper_flattening"

  -- 8. C++0 P0-4: by-value RAII parameters (named, unnamed UniquePtr, conditional move)
  let ((rByVal, ()), mByVal) ← runFlat (argTys := [i64, i64, i64]) (retTys := [i32])
    "w2__test_byval_raii_params" (64#64, 128#64, 160#64, ()) m0
  assertEqIO rByVal 5#32 "w2__test_byval_raii_params"
  assertZeroHeapLeaks mByVal 64#64 1#64 "w2__test_byval_raii_params"

  -- 9. C++0 P0-6: lvalue move-assignment (*p, p->f, T& ref, Array[i], std::move(arr[i]), self-move)
  let ((rLvMv, ()), mLvMv) ← runFlat (argTys := [i64, i64, i64, i64, i64]) (retTys := [i32])
    "w2__test_lval_move_assign" (64#64, 128#64, 192#64, 256#64, 264#64, ()) m0
  -- dtors=9, idx_calls=1, extracted_id=91, ok=1 -> 90000 + 1000 + 910 + 1 = 91911
  assertEqIO rLvMv 91911#32 "w2__test_lval_move_assign"
  assertZeroHeapLeaks mLvMv 64#64 1#64 "w2__test_lval_move_assign"

  -- 10. C++0 P0-7: MoveSem goto & switch fallthrough
  let ((rGotoSw, ()), _) ← runFlat (argTys := [i64]) (retTys := [i32])
    "w2__test_goto_and_switch_moves" (128#64, ()) m0
  assertEqIO rGotoSw 7136#32 "w2__test_goto_and_switch_moves"

  -- 11. C++0 P0-8: BoringContainers nested UniquePtr, Array<UniquePtr<T>>, & subobj dtor
  let ((rNested, ()), mNested) ← runFlat (argTys := [i64, i64]) (retTys := [i32])
    "w2__test_nested_boring_containers" (64#64, 128#64, ()) m0
  -- 1*10000 + 4*1000 + 5*100 + 77 = 14577; total heap allocations = 2 + 4 + 1 = 7, frees = 7!
  assertEqIO rNested 14577#32 "w2__test_nested_boring_containers"
  assertZeroHeapLeaks mNested 64#64 7#64 "w2__test_nested_boring_containers"

  -- 12. C++0 P0-10: Overloaded function & member templates with identical canonArgs
  let ((rOvTmpl, ()), _) ← runFlat (argTys := [i64]) (retTys := [i32])
    "w2__test_overloaded_fn_templates" (128#64, ()) m0
  -- 107 + 8 + 210 + 107 + 10 + 42 + 507 + 9 + 57 + 21 + 94 + 22 = 1194
  assertEqIO rOvTmpl 1194#32 "w2__test_overloaded_fn_templates"

  -- FastInterp unfused + fused parity across all Wave-2 regression entry points
  for fused in [false, true] do
    let (fSw, _) ← runFast1 fused "c0_const_tbl_and_switch" [0xFFFFFFFF] m0
    assertEqIO fSw.toUInt32 819 s!"FastInterp(fused={fused}) c0_const_tbl_and_switch"
    let (fFor, _) ← runFast1 fused "c0_shadow_for_cont" [5] m0
    assertEqIO fFor 35 s!"FastInterp(fused={fused}) c0_shadow_for_cont"
    let (fDirty, _) ← runFast1 fused "w2__test_cval_and_dirty_prop" [128] m0
    assertEqIO fDirty.toUInt32 906673 s!"FastInterp(fused={fused}) w2__test_cval_and_dirty_prop"
    let (fCaps, fmCaps) ← runFast1 fused "w2__test_writable_caps" [64, 128, 136, 160] m0
    assertEqIO fCaps.toUInt32 51525354 s!"FastInterp(fused={fused}) w2__test_writable_caps"
    assertZeroHeapLeaks fmCaps 64#64 1#64 s!"FastInterp(fused={fused}) w2__test_writable_caps"
    let (fSroa, _) ← runFast1 fused "w2__test_sroa_helper_flattening" [128] m0
    assertEqIO fSroa 233 s!"FastInterp(fused={fused}) w2__test_sroa_helper_flattening"
    let (fBv, fmBv) ← runFast1 fused "w2__test_byval_raii_params" [64, 128, 160] m0
    assertEqIO fBv.toUInt32 5 s!"FastInterp(fused={fused}) w2__test_byval_raii_params"
    assertZeroHeapLeaks fmBv 64#64 1#64 s!"FastInterp(fused={fused}) w2__test_byval_raii_params"
    let (fLv, fmLv) ← runFast1 fused "w2__test_lval_move_assign" [64, 128, 192, 256, 264] m0
    assertEqIO fLv.toUInt32 91911 s!"FastInterp(fused={fused}) w2__test_lval_move_assign"
    assertZeroHeapLeaks fmLv 64#64 1#64 s!"FastInterp(fused={fused}) w2__test_lval_move_assign"
    let (fGs, _) ← runFast1 fused "w2__test_goto_and_switch_moves" [128] m0
    assertEqIO fGs.toUInt32 7136 s!"FastInterp(fused={fused}) w2__test_goto_and_switch_moves"
    let (fNb, fmNb) ← runFast1 fused "w2__test_nested_boring_containers" [64, 128] m0
    assertEqIO fNb.toUInt32 14577 s!"FastInterp(fused={fused}) w2__test_nested_boring_containers"
    assertZeroHeapLeaks fmNb 64#64 7#64 s!"FastInterp(fused={fused}) nested_boring_containers"
    let (fOv, _) ← runFast1 fused "w2__test_overloaded_fn_templates" [128] m0
    assertEqIO fOv.toUInt32 1194 s!"FastInterp(fused={fused}) w2__test_overloaded_fn_templates"

/-! ## 5. Fail-Closed Adversarial Negative Soundness Tests (`errHas`) -/

section NegativeSoundnessTests

-- C0 P0-2: `(0u - 1u) < 0u` is FALSE (0xFFFFFFFFu < 0u == 0), so _Static_assert rejects it!
#guard errHas (compileC0Source "
_Static_assert((0u - 1u) < 0u, \"unsigned wrap must not be negative\");
u32 f(void) { return 0u; }
") "static assertion failed"

-- C0 P0-2: `case (u32)-1:` and `case 0xFFFFFFFFULL:` collide in a 64-bit switch (both 0xFFFFFFFF)!
#guard errHas (compileC0Source "
u32 f(u64 x) {
  switch (x) {
    case (u32)-1: return 1u;
    case 4294967295ULL: return 2u;
    default: return 0u;
  }
}
") "duplicate case value"

-- C++0 P0-1: Passing non-memory rvalue to `__cval` method promoted by `reinterpret_cast` fails!
#guard errHasAny (compileCpp0ToC0 "
struct Box {
  u32 s;
  u32 read_dirty(const u32 & r, u64 a) const {
    *reinterpret_cast<u32 *>(a) = 9u;
    return r + s;
  }
};
u32 bad(u64 a) {
  Box b = {0};
  b.s = 1u;
  return b.read_dirty(42u, a);
}
") ["non-memory", "no matching overload"]

-- C++0 P0-1: Unqualified call inside namespace to dirty helper promotes caller's `const u32 &`!
#guard errHasAny (compileCpp0ToC0 "
namespace ns {
  void poke(u64 a) { *reinterpret_cast<u32 *>(a) = 7u; }
  u32 caller(const u32 & r, u64 a) { poke(a); return r; }
}
u32 bad(u64 a) { return ns::caller(42u, a); }
") ["non-memory", "no matching overload"]

-- C++0 P0-2: `u32 * const *` / `const Wrap &` / `const span<u32> &` promote `const u32 &` to mem!
#guard errHas (compileCpp0ToC0 "
u32 f(const u32 & r, u32 * const * pp) { **pp = 1u; return r; }
u32 bad(u32 * const * pp) { return f(42u, pp); }
") "no matching overload"

#guard errHas (compileCpp0ToC0 "
struct W { u32 * p; };
u32 f(const u32 & r, const W & w) { *w.p = 1u; return r; }
u32 bad(const W & w) { return f(42u, w); }
") "no matching overload"

#guard errHas (compileCpp0ToC0 "
u32 f(const u32 & r, const span<u32> & sp) { sp[0] = 1u; return r; }
u32 bad(const span<u32> & sp) { return f(42u, sp); }
") "no matching overload"

-- C++0 P0-3: Mutating `this->field` while `const T &` aliases it inside `.sroa` / `.regHandle`!
#guard errHas (compileCpp0ToC0 "
struct Pair16 {
  u64 a; u64 b;
  u64 test(void) { const u64 & r = a; a = 99ULL; return r; }
};
") "while const reference 'r' aliases it"

#guard errHas (compileCpp0ToC0 "
struct Pair16 {
  u64 a; u64 b;
  u64 test(void) { const u64 & r = this->a; this->a = 99ULL; return r; }
};
") "while const reference 'r' aliases it"

#guard errHas (compileCpp0ToC0 "
struct RegBox {
  u32 x;
  void set_x(u32 v) { x = v; }
  u32 test(void) { const u32 & r = x; set_x(9u); return r; }
};
") "while const reference 'r' aliases it"

#guard errHas (compileCpp0ToC0 "
struct PairCtor {
  u64 a; u64 b;
  PairCtor(u64 v) : a(v), b(0ULL) { const u64 & r = a; a = r + 1ULL; }
};
") "while const reference 'r' aliases it"

-- C++0 P0-6: Copy-assigning move-only/RAII objects through `*p`, `p->f`, `arr[0]`, `sp[0]`, `T&`!
#guard errHas (compileCpp0ToC0 "
void bad(UniquePtr<u32> * p, UniquePtr<u32> & u) { *p = u; }
") "cannot copy-assign move-only type"

#guard errHas (compileCpp0ToC0 "
struct S { UniquePtr<u32> f; };
void bad(S * p, UniquePtr<u32> & u) { p->f = u; }
") "cannot copy-assign move-only type"

#guard errHas (compileCpp0ToC0 "
void bad(Array<UniquePtr<u32>> & arr, UniquePtr<u32> & u) { arr[0] = u; }
") "cannot copy-assign move-only type"

#guard errHas (compileCpp0ToC0 "
void bad(span<UniquePtr<u32>> sp, UniquePtr<u32> & u) { sp[0] = u; }
") "cannot copy-assign move-only type"

#guard errHas (compileCpp0ToC0 "
void bad(UniquePtr<u32> * p, UniquePtr<u32> & u) {
  UniquePtr<u32> & r = *p;
  r = u;
}
") "cannot copy-assign move-only type"

#guard errHas (compileCpp0ToC0 "
void bad(UniquePtr<UniquePtr<u32>> & out, UniquePtr<u32> & u) { *out = u; }
") "cannot copy-assign move-only type"

-- C++0 P0-7: Use-after-move across `goto` (after dead `return`) and `switch` arm fallthrough!
#guard errHas (compileCpp0ToC0 "
u32 bad(UniquePtr<u32> u, bool c) {
  if (c) {
    auto u2 = std::move(u);
    goto done;
  }
  return 1u;
done:
  return *u;
}
") "moved-from variable 'u'"

#guard errHas (compileCpp0ToC0 "
u32 bad(UniquePtr<u32> u, bool c) {
  if (c) { goto done; }
  { auto u2 = std::move(u); }
done:
  return *u;
}
") "moved-from variable 'u'"

#guard errHas (compileCpp0ToC0 "
u32 bad(UniquePtr<u32> u, u32 k) {
  switch (k) {
    case 0u: {
      auto u2 = std::move(u);
    }
    fallthrough;
    case 1u:
      return *u;
    default:
      return 0u;
  }
}
") "moved-from variable 'u'"

end NegativeSoundnessTests

/-! ## 6. Formal `FrameCalc` Soundness WP Proofs (`<= std3`) -/

section WpProofs

theorem c0_shadow_for_cont_wp (Γ : Env) (X : XPost) (n : BitVec 64) (m : Mem 64) :
    Func.wp Γ c0_shadow_for_cont_body (n, ()) m
      (fun r m' => r.1 = n * 7#64 ∧ m' = m) X := by
  dsimp only [Func.wp, c0_shadow_for_cont_body]
  refine wp_loop_group
    (fun rem (acc, i, ()) m' =>
      i.toNat ≤ n.toNat ∧ rem = n.toNat - i.toNat ∧ acc = i * 7#64 ∧ m' = m)
    ?_ (fun J hJ => ?_)
  · intro J rem ⟨acc, i, ⟨⟩⟩ m' hlt ⟨hile, hrem, hacc, hm'⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hult => ?_, fun hnult => ?_⟩
    · have hiNat : i.toNat < n.toNat := by simpa [BitVec.ult] using hult
      have hiSucc : (i + 1#64).toNat = i.toNat + 1 := by
        have hlt2 : i.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hiNat n.isLt
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt hlt2]
      refine ⟨fun _ => ?_, fun hbad => by cases hbad⟩
      show J (acc + 7#64, i + 1#64, ()) m'
      refine hlt (n.toNat - (i + 1#64).toNat) (acc + 7#64, i + 1#64, ()) m' (by omega) ?_
      refine ⟨by omega, rfl, ?_, hm'⟩
      rw [hacc]; grind
    · have hnot : ¬ (i.toNat < n.toNat) := by simpa [BitVec.ult] using hnult
      have hieq : i = n := BitVec.eq_of_toNat_eq (by omega)
      exact ⟨by rw [hacc, hieq], hm'⟩
  · wp_unfold
    exact hJ n.toNat (0#64, 0#64, ()) m ⟨Nat.zero_le _, by simp, by simp, rfl⟩

theorem c0_const_tbl_fold_wp (Γ : Env) (X : XPost) (m : Mem 64) :
    Func.wp Γ c0_const_tbl_fold_body () m
      (fun r m' => r.1 = 777#32 ∧ m' = m) X := by
  dsimp only [Func.wp, c0_const_tbl_fold_body]
  sym =>
    fsteps
    framecalc

theorem alias_ptr_const_ptr_wp (Γ : Env) (X : XPost) (p pp : BitVec 64) (v0 : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (cell (t := i32) p v0 ⋆ cell (t := i64) pp p ⋆ R) m) :
    Func.wp Γ w2__alias_ptr_const_ptr_body (p, pp, ()) m
      (fun r m' =>
        r.1 = 51#32 ∧ (cell (t := i32) p 51#32 ⋆ cell (t := i64) pp p ⋆ R) m') X := by
  dsimp only [Func.wp, w2__alias_ptr_const_ptr_body]
  sym =>
    fsteps
    framecalc

theorem get_constexpr_pins_wp (Γ : Env) (X : XPost) (m : Mem 64) :
    Func.wp Γ w2__get_constexpr_pins_body () m
      (fun r m' => r.1 = 116#32 ∧ m' = m) X := by
  dsimp only [Func.wp, w2__get_constexpr_pins_body]
  sym =>
    fsteps
    framecalc

end WpProofs

#assert_std3 c0_const_tbl_fold_wf
#assert_std3 c0_const_tbl_and_switch_wf
#assert_std3 c0_shadow_for_cont_wf
#assert_std3 c0_shadow_for_switch_nested_wf
#assert_std3 cpp_w2_mod_fns_wf
#assert_std3 c0_shadow_for_cont_wp
#assert_std3 c0_const_tbl_fold_wp
#assert_std3 alias_ptr_const_ptr_wp
#assert_std3 get_constexpr_pins_wp

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``c0_const_tbl_fold_wf
    , ``c0_const_tbl_and_switch_wf
    , ``c0_shadow_for_cont_wf
    , ``c0_shadow_for_switch_nested_wf
    , ``cpp_w2_mod_fns_wf
    , ``c0_shadow_for_cont_wp
    , ``c0_const_tbl_fold_wp
    , ``alias_ptr_const_ptr_wp
    , ``get_constexpr_pins_wp
    ]

end

end LeanQbeTest.T.SoundnessW2CppC0Test
