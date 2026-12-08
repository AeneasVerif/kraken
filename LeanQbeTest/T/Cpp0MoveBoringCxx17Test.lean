/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Std.Alloc.Src.PageBuddy
import LeanQbe.T.Std.Alloc.Src.Slab
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Native.Std3Guard
meta import Lean.Elab.Command
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Std.Alloc.Src.PageBuddy
meta import LeanQbe.T.Std.Alloc.Src.Slab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# C++0 Move Semantics, BoringSSL Containers & C++17 Ergonomics (`Cpp0MoveBoringCxx17Test`)

Comprehensive verification of `MoveSem.lean`, `BoringContainers.lean`, and `Cxx17Sugar.lean`:
1. Architecture-isolation guard (`0` X64/Arm64 imports, all private imports per M6).
2. Move semantics (`T &&`, `std::move`, `= delete` copy ctor/assign, explicit move ctor & move
   assign with `if (this != &other)`, reassignment-after-move, conditional move-out, return-by-move,
   and `T &&` vs `const T &` overload resolution).
3. BoringSSL-style TLS 1.3 mini-pipeline combining `namespace { }`, `constexpr` functions +
   `if constexpr` dead-branch pruning, nested `Transcript::State`, `using Base::Base`,
   `UniquePtr<Transcript::State>`, `Array<u8>`, `InplaceVector<u32, 8>`, and `MakeConstSpan`.
4. Compile-time negative diagnostic tests (`errHas`): use-after-move (direct, double move,
   conditional branch, loop back-edge, `Array`, `InplaceVector`), copying move-only `UniquePtr` /
   `Array` / user move-only class, lvalue binding to `T &&`, moving from `const`, failing
   `static_assert(false, ...)` in function and class bodies, and non-constant `if constexpr`.
5. End-to-end execution parity across `FlatInterp`, unfused & fused `FastInterp`, and `PrintC`
   C99 compiled with `gcc -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined` linked
   against verified `C0Alloc` (`0` leaks, `0` double-frees!).
6. Formal `FrameCalc` WP proofs (`<= std3`) + `#assert_std3` + `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0MoveBoringCxx17Test

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Std.Alloc.Src.Slab
open scoped LeanQbe.T.FC

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: generic frontend & container tests import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Cpp0MoveBoringCxx17Test leaked arch imports: {arch.toList}"

/-! ## 1. Elaborated Move Semantics + BoringSSL TLS 1.3 Mini-Pipeline (`tls13_mod`) -/

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) tls13_mod
    [MoveAudit, bssl__Transcript__State, bssl__Transcript] "
struct MoveAudit {
  u32 live_handles;
  u32 move_ctors;
  u32 move_assigns;
  u32 dtor_runs;
};

namespace {

constexpr u32 tls13_mask_bits(u32 bits) {
  u32 acc = 1u;
  for (u32 i = 0u; i < bits; i++) {
    acc = acc << 1u;
  }
  return acc - 1u;
}

constexpr u32 tls13_max_groups(u32 scale) {
  return scale * 4u;
}

constexpr u64 tls13_fnv_prime(void) {
  return 1099511628211ULL;
}

constexpr bool kEnableChaChaMix = true;
constexpr bool kEnableLegacySsl3 = false;

static_assert(tls13_mask_bits(4u) == 15u, \"constexpr 4-bit mask\");
static_assert(tls13_max_groups(2u) == 8u, \"constexpr group capacity\");

u64 mix_cipher_tag(u64 digest, u32 suite, u32 group) {
  return (digest ^ (static_cast<u64>(suite) << 16ULL)) + static_cast<u64>(group);
}

} // anonymous namespace

class KeyLease {
private:
  MoveAudit * m_audit;
  u64 m_secret;

public:
  inline KeyLease(MoveAudit * a, u64 secret) : m_audit(a), m_secret(secret) {
    if (m_audit != nullptr) {
      m_audit->live_handles += 1u;
    }
  }

  KeyLease(const KeyLease &) = delete;
  KeyLease & operator=(const KeyLease &) = delete;

  inline KeyLease(KeyLease && other) : m_audit(other.m_audit), m_secret(other.m_secret) {
    if (m_audit != nullptr) {
      m_audit->move_ctors += 1u;
    }
    other.m_audit = nullptr;
    other.m_secret = 0ULL;
  }

  inline KeyLease & operator=(KeyLease && other) {
    if (this != &other) {
      if (m_audit != nullptr) {
        m_audit->live_handles -= 1u;
        m_audit->dtor_runs += 1u;
      }
      m_audit = other.m_audit;
      m_secret = other.m_secret;
      if (m_audit != nullptr) {
        m_audit->move_assigns += 1u;
      }
      other.m_audit = nullptr;
      other.m_secret = 0ULL;
    }
    return *this;
  }

  inline ~KeyLease() {
    if (m_audit != nullptr) {
      m_audit->live_handles -= 1u;
      m_audit->dtor_runs += 1u;
    }
  }

  inline u64 secret(void) const { return m_secret; }
};

static inline u32 classify_ref(const u64 & v) {
  return static_cast<u32>(v & 0xFFULL) + 100u;
}

static inline u32 classify_ref(u64 && v) {
  return static_cast<u32>(v & 0xFFULL) + 200u;
}

u64 consume_lease(KeyLease && lease) {
  KeyLease owned = std::move(lease);
  return owned.secret() + 7ULL;
}

static inline KeyLease make_rotated_lease(MoveAudit * audit, u64 seed) {
  KeyLease k(audit, seed ^ 0xA5ULL);
  return std::move(k);
}

extern \"C\" u64 exercise_move_semantics(MoveAudit * audit, u64 s1, u64 s2, bool take_early) {
  static_assert(sizeof(MoveAudit) == 16, \"MoveAudit layout\");
  KeyLease a = make_rotated_lease(audit, s1);
  KeyLease b(std::move(a));
  // Reassign moved-from `a` so `a` becomes live again!
  a = KeyLease(audit, s2);
  // Move-assign `a` into `b` (releases `b`'s first handle, transfers `a`'s handle)
  b = std::move(a);

  u64 probe = 5ULL;
  u64 probe_mv = 6ULL;
  u64 tag_bonus = static_cast<u64>(classify_ref(probe) + classify_ref(std::move(probe_mv)));

  u64 out = tag_bonus;
  if (take_early) {
    out += consume_lease(std::move(b));
  } else {
    out += b.secret();
  }
  return out;
}

namespace bssl {

struct TranscriptBase {
  u64 seed_hash;
  u32 msg_count;

  inline TranscriptBase(u64 seed, u32 init_cnt = 0u)
      : seed_hash(seed), msg_count(init_cnt) {}

  inline u64 current_hash(void) const { return seed_hash; }
};

class Transcript : public TranscriptBase {
public:
  using TranscriptBase::TranscriptBase;
  using Word = u64;

  static constexpr u32 kTls13WireVer = 0x0304u;
  static_assert(kTls13WireVer == 0x0304u && tls13_mask_bits(8u) == 255u,
                \"TLS 1.3 class static_assert\");

  struct State {
    Word running_hash;
    u32 epoch;
    u32 selected_group;
  };

  u32 cipher_suite = 0x1301u;

  Word fold_bytes(span<const u8> payload) {
    Word h = seed_hash;
    for (auto b : payload) {
      h = (h ^ static_cast<u64>(b)) * tls13_fnv_prime();
    }
    seed_hash = h;
    msg_count += 1u;
    return h;
  }
};

static inline UniquePtr<Transcript::State> init_handshake_state(
    void * heap, Transcript::Word digest, u32 group) {
  auto st = MakeUnique<Transcript::State>(heap);
  if (!st) {
    return st;
  }
  st->running_hash = digest;
  st->epoch = 1u;
  st->selected_group = group;
  return std::move(st);
}

static inline u64 finalize_handshake_state(UniquePtr<Transcript::State> && st, u32 msgs) {
  UniquePtr<Transcript::State> owned = std::move(st);
  if (!owned) {
    return 0ULL;
  }
  return owned->running_hash +
         (static_cast<u64>(owned->epoch) << 32ULL) +
         static_cast<u64>(owned->selected_group) +
         static_cast<u64>(msgs);
}

extern \"C\" u64 bssl_tls13_mini_handshake(void * heap, const u8 * client_hello,
                                           u64 hello_len, bool abort_early) {
  static_assert(sizeof(Transcript::State) == 16, \"Transcript::State must be 16 bytes\");

  // 1. Fixed-capacity zero-heap InplaceVector<u32, 8> for TLS 1.3 key-share groups
  InplaceVector<u32, tls13_max_groups(2u)> groups;
  if (!groups.TryPushBack(0x9999u)) {
    return 0ULL;
  }
  groups.clear();
  if (!groups.empty()) {
    return 0ULL;
  }
  if (!groups.TryPushBack(0x001Du) || !groups.TryPushBack(0x0017u) ||
      !groups.TryPushBack(0x0018u)) {
    return 0ULL;
  }
  if (groups.size() != 3ULL) {
    return 0ULL;
  }
  u32 chosen_group = groups[0ULL];

  // 2. Inherited constructor `Transcript(u64 seed, u32 init_cnt = 0u)` via `using Base::Base`
  Transcript tr(14695981039346656037ULL);

  // 3. Move-only `Array<u8>` allocated on verified `C0Alloc` heap
  Array<u8> record(heap);
  if (!record.Init(hello_len + 4ULL)) {
    return 0ULL;
  }
  record[0ULL] = 1u; // TLS HandshakeType::client_hello
  record[1ULL] = 0u;
  record[2ULL] = static_cast<u8>((hello_len >> 8ULL) & 255ULL);
  record[3ULL] = static_cast<u8>(hello_len & 255ULL);

  auto in_sp = MakeConstSpan(client_hello, hello_len);
  for (u64 i = 0ULL; i < in_sp.size(); i++) {
    record[4ULL + i] = in_sp[i];
  }

  // Move `Array<u8>` ownership into `owned_rec` (`record` destructor suppressed!)
  Array<u8> owned_rec = std::move(record);
  auto payload_sp = MakeConstSpan(owned_rec).subspan(4ULL, hello_len);
  Transcript::Word digest = tr.fold_bytes(payload_sp);

  // 4. Move-only `UniquePtr<Transcript::State>` returned by move
  UniquePtr<Transcript::State> st = init_handshake_state(heap, digest, chosen_group);
  if (!st) {
    return 0ULL;
  }

  // 5. `if constexpr` compile-time dead-branch pruning (dead branch is NOT typechecked!)
  if constexpr (kEnableChaChaMix) {
    st->running_hash = mix_cipher_tag(st->running_hash, tr.cipher_suite, chosen_group);
    st->epoch = 2u;
  } else {
    undeclared_dead_tls12_only_call(st);
  }

  if constexpr (kEnableLegacySsl3) {
    another_undeclared_ssl3_symbol(123);
  }

  // 6. Conditional move-out vs normal completion (0 leaks, 0 double-frees on BOTH paths!)
  u64 out = 0ULL;
  if (abort_early) {
    u64 early_tag = finalize_handshake_state(std::move(st), 0u);
    out = early_tag ^ 0xBAD0ULL;
  } else {
    out = finalize_handshake_state(std::move(st), tr.msg_count) + owned_rec.size();
  }
  return out;
}

} // namespace bssl
"

-- Verify record layouts & internal static linkage of anonymous-namespace symbols
example : MoveAudit.sizeof = 16 := rfl
example : bssl__Transcript__State.sizeof = 16 := rfl
example : bssl__Transcript.sizeof = 16 := rfl

-- `mix_cipher_tag` inside `namespace { }` was emitted with TU-internal mangled prefix `anon_tu0_`
#guard tls13_mod_fns.any fun f =>
  f.name.startsWith "anon_tu0_" && strHas f.name "__mix_cipher_tag"

/-! ## 2. Additional Positive Multi-TU `namespace { }`, Container & Move Tests -/

section AdditionalPositiveTests

-- 2.1 Multi-TU linking with identically-named `namespace { }` helpers & structs (ZERO collision!)
#guard match compileCpp0MultiToTFlatFns [
  ("namespace { struct Scratch { u64 a; }; constexpr u64 kBias() { return 10ULL; } " ++
   "u64 local_fn(u64 x) { Scratch s = {0}; s.a = x + kBias(); return s.a; } } " ++
   "u64 tu0_api(u64 x) { return local_fn(x); }", {}),
  ("namespace { struct Scratch { u32 a; u32 b; }; constexpr u64 kBias() { return 20ULL; } " ++
   "u64 local_fn(u64 x) { Scratch s = {0}; s.a = static_cast<u32>(x); return x + kBias(); } } " ++
   "extern \"C\" u64 tu1_entry(u64 x); u64 tu0_api(u64 x); " ++
   "extern \"C\" u64 tu1_entry(u64 x) { return tu0_api(x) + local_fn(x); }", {})
] (pruneInline := true) with
  | .ok tfs => tfs.any (·.name == "tu0_api") && tfs.any (·.name == "tu1_entry")
  | .error _ => false

-- 2.2 Memory-backed `InplaceVector<u32, 4>` inside a struct (`data()`, `MakeConstSpan()`, overflow)
#guard (lowerCpp0ToLModule "
struct Frame {
  InplaceVector<u32, 4> items;
  u64 tag;
};
u64 run_frame(Frame & f) {
  f.items.clear();
  if (!f.items.TryPushBack(10u) || !f.items.TryPushBack(20u) ||
      !f.items.TryPushBack(30u) || !f.items.TryPushBack(40u)) {
    return 0ULL;
  }
  // 5th push on capacity-4 InplaceVector returns false without trapping!
  if (f.items.TryPushBack(50u)) {
    return 0ULL;
  }
  u32 * p = f.items.data();
  p[1ULL] = 25u;
  auto sp = MakeConstSpan(f.items).first(3ULL);
  u64 sum = 0ULL;
  for (auto v : sp) {
    sum += static_cast<u64>(v);
  }
  return sum;
}
" (pruneInline := true)).isOk

-- 2.3 `UniquePtr` `release()`, `reset()`, `== nullptr`, `!= nullptr`, `p = nullptr`, early-return
-- path-sensitive move check (`if (err) { sink(std::move(p)); return 0; } return *p;`)!
#guard (lowerCpp0ToLModule "
void sink_uptr(UniquePtr<u64> p) {
  if (p != nullptr) {
    *p += 1ULL;
  }
}
u64 path_sensitive_move(void * h, bool bail) {
  auto p = MakeUnique<u64>(h, 99ULL);
  if (p == nullptr) {
    return 0ULL;
  }
  if (bail) {
    sink_uptr(std::move(p));
    return 1ULL;
  }
  // `bail` branch returned, so `p` is statically still LIVE here!
  u64 val = *p;
  u64 * raw = p.release();
  p.reset(h, raw);
  p = nullptr;
  return val;
}
" (pruneInline := true)).isOk

-- 2.4 Aggregate struct containing `UniquePtr<u32>` and `Array<u8>` gets implicit memberwise move!
#guard (lowerCpp0ToLModule "
struct PacketBundle {
  UniquePtr<u32> hdr_id;
  Array<u8> body;
};
PacketBundle make_bundle(void * h) {
  PacketBundle b;
  b.hdr_id = MakeUnique<u32>(h, 7u);
  if (!b.body.Init(h, 8ULL)) {
    return b;
  }
  return b;
}
u64 use_bundle(void * h) {
  PacketBundle b1 = make_bundle(h);
  PacketBundle b2 = std::move(b1);
  return b2.body.size() + static_cast<u64>(*b2.hdr_id);
}
" (pruneInline := true)).isOk

-- 2.5 `switch` with `constexpr` helper function in `case` labels + `: Base(args...)` chaining
#guard (lowerCpp0ToLModule "
constexpr u32 make_code(u32 hi, u32 lo) {
  return (hi << 8u) | lo;
}
struct HdrBase {
  u32 ver;
  HdrBase(u32 v) : ver(v) {}
};
struct TlsHdr : public HdrBase {
  u32 len;
  TlsHdr(u32 v, u32 n) : HdrBase(v), len(n) {}
};
u32 decode(u32 code) {
  TlsHdr h(make_code(3u, 4u), 64u);
  switch (code) {
    case make_code(3u, 4u):
      return h.ver + h.len;
    case make_code(3u, 3u):
      return 12u;
    default:
      return 0u;
  }
}
" (pruneInline := true)).isOk

end AdditionalPositiveTests

/-! ## 3. Fail-Closed Compile-Time Negative Tests (`#guard errHas ...`) -/

section NegativeCompileTimeTests

-- 3.1 Direct use-after-move on user move-only class REJECTED
#guard errHas (compileCpp0ToC0 "
class Box {
  u64 m_v;
public:
  Box(u64 v) : m_v(v) {}
  Box(const Box &) = delete;
  Box(Box && o) : m_v(o.m_v) { o.m_v = 0ULL; }
  u64 get() const { return m_v; }
};
u64 bad(void) {
  Box a(42ULL);
  Box b(std::move(a));
  return a.get() + b.get();
}
") "moved-from variable 'a'"

-- 3.2 Double `std::move` on `UniquePtr<u32>` REJECTED
#guard errHas (compileCpp0ToC0 "
void sink(UniquePtr<u32> && p) {}
void bad(void * h) {
  auto p = MakeUnique<u32>(h, 1u);
  sink(std::move(p));
  sink(std::move(p));
}
") "moved-from variable 'p'"

-- 3.3 Use after conditional move-out (`if (cond) sink(std::move(p)); *p`) REJECTED
#guard errHas (compileCpp0ToC0 "
void sink(UniquePtr<u32> && p) {}
u32 bad(void * h, bool cond) {
  auto p = MakeUnique<u32>(h, 5u);
  if (cond) {
    sink(std::move(p));
  }
  return *p;
}
") "potentially moved-from variable 'p'"

-- 3.4 Moving outer variable inside loop without reassignment before back-edge REJECTED
#guard errHas (compileCpp0ToC0 "
void sink(UniquePtr<u32> p) {}
void bad(void * h, u32 n) {
  auto p = MakeUnique<u32>(h, 1u);
  for (u32 i = 0u; i < n; i++) {
    sink(std::move(p));
  }
}
") "moved-from variable 'p'"

-- 3.5 Use-after-move on `Array<u8>` REJECTED
#guard errHas (compileCpp0ToC0 "
u64 bad(void * h) {
  Array<u8> a(h);
  Array<u8> b = std::move(a);
  return a.size() + b.size();
}
") "moved-from variable 'a'"

-- 3.6 Use-after-move on stack-local `InplaceVector<u32, 4>` REJECTED
#guard errHas (compileCpp0ToC0 "
u64 bad(void) {
  InplaceVector<u32, 4> v1;
  v1.TryPushBack(7u);
  InplaceVector<u32, 4> v2 = std::move(v1);
  return v1.size() + v2.size();
}
") "moved-from variable 'v1'"

-- 3.7 Copying move-only `UniquePtr<T>` (copy-init, `auto`, copy-assign, pass-by-value) REJECTED
#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = a;
}
") "cannot copy move-only"

#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  auto a = MakeUnique<u32>(h, 1u);
  auto b = a;
}
") "cannot copy move-only"

#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b;
  b = a;
}
") "cannot copy-assign move-only"

#guard errHas (compileCpp0ToC0 "
void take_val(UniquePtr<u32> p) {}
void bad(void * h) {
  auto a = MakeUnique<u32>(h, 1u);
  take_val(a);
}
") "move-only"

-- 3.8 Copying move-only `Array<T>` (copy-init & copy-assign) REJECTED
#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  Array<u8> a(h);
  Array<u8> b = a;
}
") "cannot copy move-only"

#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  Array<u8> a(h);
  Array<u8> b(h);
  b = a;
}
") "cannot copy-assign move-only"

-- 3.9 Binding `T &&` to lvalue without `std::move` & moving from `const` REJECTED
#guard errHas (compileCpp0ToC0 "
void take_rv(u64 && x) {}
void bad(void) {
  u64 v = 10ULL;
  take_rv(v);
}
") "u64 &&"

#guard errHas (compileCpp0ToC0 "
void bad(void * h) {
  const UniquePtr<u32> a = MakeUnique<u32>(h, 1u);
  UniquePtr<u32> b = std::move(a);
}
") "const"

-- 3.10 Failing `static_assert(false, ...)` in function body & class body REJECTED at compile time!
#guard errHas (compileCpp0ToC0 "
u32 bad(void) {
  static_assert(false, \"fn body static_assert failed\");
  return 0u;
}
") "static assertion failed: \"fn body static_assert failed\""

#guard errHas (compileCpp0ToC0 "
class BadCfg {
  static constexpr u32 kSize = 3u;
  static_assert(kSize == 4u, \"class body static_assert failed\");
public:
  u32 x;
};
") "static assertion failed: \"class body static_assert failed\""

#guard errHas (compileCpp0ToC0 "
constexpr u32 dbl(u32 x) { return x * 2u; }
u32 bad(void) {
  static_assert(dbl(5u) == 11u, \"constexpr static_assert failed\");
  return 0u;
}
") "static assertion failed: \"constexpr static_assert failed\""

-- 3.11 Non-constant runtime condition in `if constexpr` REJECTED at compile time!
#guard errHas (compileCpp0ToC0 "
u32 bad(u32 runtime_x) {
  if constexpr (runtime_x > 0u) {
    return 1u;
  }
  return 0u;
}
") "if constexpr"

end NegativeCompileTimeTests

/-! ## 4. Closed Module Linking `C0Alloc` + `tls13_mod`, `FlatInterp`, `FastInterp` & C99 ASan -/

private def topoSortFns : Nat → List Fn → List Fn → List Fn
  | 0, done, rem => done ++ rem
  | _, done, [] => done
  | k + 1, done, rem =>
    let sigs := done.map Fn.sig
    let (ready, wait) := rem.partition fun f => f.checkCallsOk sigs ["c0_abort"]
    if ready.isEmpty then done ++ rem
    else topoSortFns k (done ++ ready) wait

private def allTls13Fns : List Fn := c0AllocMod.fns ++ tls13_mod_fns

private def tls13FullMod : LeanQbe.T.Module :=
  { fns := topoSortFns allTls13Fns.length [] allTls13Fns
    externs := []
    exits := ["c0_abort"] }

#guard tls13FullMod.checkAcyclic == true
#guard tls13FullMod.externs.isEmpty
#guard tls13FullMod.exits == ["c0_abort"]
#guard (PrintC.ppTModule tls13FullMod).isOk
#guard (PrintC.ppTHeader tls13FullMod).isOk

/-- Pure Lean reference computation matching `bssl_tls13_mini_handshake` bit-for-bit. -/
private def fnv1aBytesSpec (seed : BitVec 64) (bs : List UInt8) : BitVec 64 :=
  bs.foldl (fun h b => (h ^^^ BitVec.ofNat 64 b.toNat) * 1099511628211#64) seed

private def expectedTls13Handshake (bs : List UInt8) (abortEarly : Bool) : BitVec 64 :=
  let digest := fnv1aBytesSpec 14695981039346656037#64 bs
  let mixed := (digest ^^^ (0x1301#64 <<< 16)) + 0x001D#64
  if abortEarly then
    let earlyTag := mixed + (2#64 <<< 32) + 0x001D#64
    earlyTag ^^^ 0xBAD0#64
  else
    let fullTag := mixed + (2#64 <<< 32) + 0x001D#64 + 1#64
    fullTag + BitVec.ofNat 64 (bs.length + 4)

private def expectedMoveSemanticsOut (_s1 s2 : BitVec 64) (takeEarly : Bool) : BitVec 64 :=
  -- `classify_ref(5)` = 105, `classify_ref(std::move(6))` = 206 -> bonus = 311
  let bonus : BitVec 64 := 311#64
  if takeEarly then bonus + (s2 + 7#64) else bonus + s2

private def zeroMemRegion (base : BitVec 64) (len : Nat) : Mem 64 :=
  (List.replicate len (0 : UInt8)).At base

private def writeBytesAt (m : Mem 64) (addr : BitVec 64) (bs : List UInt8) : Mem 64 :=
  bs.zipIdx.foldl (fun acc (b, i) => acc.insert (addr + BitVec.ofNat 64 i) b) m

private def runFlatCall (mMod : LeanQbe.T.Module) (fn : Sym) (argTys retTys : List Ty)
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 600000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModule mMod fuel fn argTys retTys args m0 with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"{fn}: ub")
  | .outOfFuel => throw (IO.userError s!"{fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"{fn}: exit {f}")

private def assertEq {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def sampleHello : List UInt8 :=
  [0x13, 0x01, 0x00, 0x1D, 0xAA, 0x55, 0xDE, 0xAD, 0xBE, 0xEF]

-- 4.1 `FlatInterp` end-to-end verification (including `C0Heap` 0-leak / 0-double-free audit!)
#eval show IO Unit from do
  let poolCap : Nat := 65536
  let auditAddr : BitVec 64 := BitVec.ofNat 64 poolCap
  let helloAddr : BitVec 64 := BitVec.ofNat 64 (poolCap + 64)
  let m0 := writeBytesAt (zeroMemRegion 0#64 (poolCap + 256)) helloAddr sampleHello

  -- Test `exercise_move_semantics` on BOTH `take_early = false` and `take_early = true`
  let ((mvNorm, ()), m1) ← runFlatCall tls13FullMod "exercise_move_semantics"
    [i64, i64, i64, .bool] [i64] (auditAddr, 0x1100#64, 0x2200#64, false, ()) m0
  assertEq mvNorm (expectedMoveSemanticsOut 0x1100#64 0x2200#64 false) "FlatInterp move normal"
  assertEq (loadVal m1 i32 auditAddr) (some 0#32) "live_handles == 0 (normal)"
  assertEq (loadVal m1 i32 (auditAddr + 4#64)) (some 1#32) "move_ctors == 1 (normal)"
  assertEq (loadVal m1 i32 (auditAddr + 8#64)) (some 2#32) "move_assigns == 2 (normal)"
  assertEq (loadVal m1 i32 (auditAddr + 12#64)) (some 2#32) "dtor_runs == 2 (normal)"

  let m1z := writeBytesAt m1 auditAddr (List.replicate 16 0)
  let ((mvEarly, ()), m2) ← runFlatCall tls13FullMod "exercise_move_semantics"
    [i64, i64, i64, .bool] [i64] (auditAddr, 0x1100#64, 0x3300#64, true, ()) m1z
  assertEq mvEarly (expectedMoveSemanticsOut 0x1100#64 0x3300#64 true) "FlatInterp move early"
  assertEq (loadVal m2 i32 auditAddr) (some 0#32) "live_handles == 0 (early move-out)"
  assertEq (loadVal m2 i32 (auditAddr + 4#64)) (some 3#32) "move_ctors == 3 (early move-out)"
  assertEq (loadVal m2 i32 (auditAddr + 8#64)) (some 2#32) "move_assigns == 2 (early move-out)"
  assertEq (loadVal m2 i32 (auditAddr + 12#64)) (some 2#32) "dtor_runs == 2 (0 double-destroy!)"

  -- Initialize verified `C0Alloc` heap at base 0
  let ((hAddr, ()), mh0) ← runFlatCall tls13FullMod "c0_heap_init"
    [i64, i64] [i64] (0#64, BitVec.ofNat 64 poolCap, ()) m2
  assertEq (hAddr != 0#64) true "c0_heap_init succeeded"
  let free0 := loadVal mh0 i32 (hAddr + 76#64)

  -- Run TLS 1.3 handshake (normal completion)
  let ((hsOk, ()), mh1) ← runFlatCall tls13FullMod "bssl_tls13_mini_handshake"
    [i64, i64, i64, .bool] [i64]
    (hAddr, helloAddr, BitVec.ofNat 64 sampleHello.length, false, ()) mh0
  assertEq hsOk (expectedTls13Handshake sampleHello false) "FlatInterp TLS 1.3 handshake ok"
  assertEq (loadVal mh1 i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0 after ok"
  assertEq (loadVal mh1 i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0 after ok"
  assertEq (loadVal mh1 i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored after ok"

  -- Run TLS 1.3 handshake (conditional early-abort move path)
  let ((hsAbort, ()), mh2) ← runFlatCall tls13FullMod "bssl_tls13_mini_handshake"
    [i64, i64, i64, .bool] [i64]
    (hAddr, helloAddr, BitVec.ofNat 64 sampleHello.length, true, ()) mh1
  assertEq hsAbort (expectedTls13Handshake sampleHello true) "FlatInterp TLS 1.3 handshake abort"
  assertEq (loadVal mh2 i64 (hAddr + 56#64)) (some 0#64) "C0Heap live_allocs == 0 after abort"
  assertEq (loadVal mh2 i64 (hAddr + 64#64)) (some 0#64) "C0Heap live_bytes == 0 after abort"
  assertEq (loadVal mh2 i32 (hAddr + 76#64)) free0 "C0Heap free_pages restored after abort"

-- 4.2 Unfused & Fused `FastInterp` VM execution parity (including `C0Heap` zero-leak check!)
private def leToU32 (m : Mem 64) (addr : Nat) : BitVec 32 :=
  BitVec.ofNat 32 <| (List.range 4).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def leToU64 (m : Mem 64) (addr : Nat) : BitVec 64 :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i =>
    let b := (m.get? (BitVec.ofNat 64 (addr + i))).getD 0
    acc ||| (b.toNat <<< (8 * i))) 0

private def runFastInterpPipeline (fused : Bool) : Option (Bool × BitVec 64 × BitVec 64) := do
  let prog0 ← (FastInterp.compile tls13FullMod).toOption
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let poolCap : Nat := 65536
  let helloOff : Nat := poolCap + 64
  let m0 : Mem 64 :=
    ((List.replicate (poolCap + 64) (0 : UInt8)) ++ sampleHello ++ List.replicate 64 0).At 0#64
  let stInit := FastInterp.AVM.init prog "c0_heap_init" [0, poolCap.toUInt64] m0
  let (hU64, m1) ← match FastInterp.AVM.run prog 500000 stInit with
    | .done [h] m' => some (h, m')
    | _ => none
  let hNat := hU64.toNat
  let free0 := leToU32 m1 (hNat + 76)
  let stOk := FastInterp.AVM.init prog "bssl_tls13_mini_handshake"
    [hU64, helloOff.toUInt64, sampleHello.length.toUInt64, 0] m1
  let (rOk, m2) ← match FastInterp.AVM.run prog 500000 stOk with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let stAb := FastInterp.AVM.init prog "bssl_tls13_mini_handshake"
    [hU64, helloOff.toUInt64, sampleHello.length.toUInt64, 1] m2
  let (rAb, m3) ← match FastInterp.AVM.run prog 500000 stAb with
    | .done [r] m' => some (BitVec.ofNat 64 r.toNat, m')
    | _ => none
  let cleanHeap :=
    leToU64 m3 (hNat + 56) == 0#64 &&
    leToU64 m3 (hNat + 64) == 0#64 &&
    leToU32 m3 (hNat + 76) == free0
  some (cleanHeap, rOk, rAb)

#guard runFastInterpPipeline false ==
  some (true, expectedTls13Handshake sampleHello false, expectedTls13Handshake sampleHello true)

#guard runFastInterpPipeline true ==
  some (true, expectedTls13Handshake sampleHello false, expectedTls13Handshake sampleHello true)

-- 4.3 `PrintC` C99 + `gcc -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined` stress test!
private def expectOk {α : Type} (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

private def c99AsanDriver (expOk expAbort expMvNorm expMvEarly : Nat) : String :=
  "#include <stdio.h>\n" ++
  "#include <stdlib.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <stdbool.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"tls13_c0.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "struct MoveAuditHost {\n" ++
  "  uint32_t live_handles;\n" ++
  "  uint32_t move_ctors;\n" ++
  "  uint32_t move_assigns;\n" ++
  "  uint32_t dtor_runs;\n" ++
  "};\n\n" ++
  "int main(void) {\n" ++
  "  static const uint8_t hello[10] = {\n" ++
  "    0x13, 0x01, 0x00, 0x1D, 0xAA, 0x55, 0xDE, 0xAD, 0xBE, 0xEF\n" ++
  "  };\n" ++
  "  struct MoveAuditHost aud;\n" ++
  "  memset(&aud, 0, sizeof(aud));\n" ++
  "  uint64_t mv0 = exercise_move_semantics(\n" ++
  "      (uint64_t)(uintptr_t)&aud, 0x1100ULL, 0x2200ULL, false);\n" ++
  s!"  ASSERT(mv0 == {expMvNorm}ULL);\n" ++
  "  ASSERT(aud.live_handles == 0u && aud.move_ctors == 1u &&\n" ++
  "         aud.move_assigns == 2u && aud.dtor_runs == 2u);\n" ++
  "  memset(&aud, 0, sizeof(aud));\n" ++
  "  uint64_t mv1 = exercise_move_semantics(\n" ++
  "      (uint64_t)(uintptr_t)&aud, 0x1100ULL, 0x3300ULL, true);\n" ++
  s!"  ASSERT(mv1 == {expMvEarly}ULL);\n" ++
  "  ASSERT(aud.live_handles == 0u && aud.move_ctors == 3u &&\n" ++
  "         aud.move_assigns == 2u && aud.dtor_runs == 2u);\n\n" ++
  "  size_t pool_sz = 256u * 1024u;\n" ++
  "  uint8_t * pool = (uint8_t *)calloc(1u, pool_sz);\n" ++
  "  ASSERT(pool != NULL);\n" ++
  "  uint64_t h = c0_heap_init((uint64_t)(uintptr_t)pool, (uint64_t)pool_sz);\n" ++
  "  ASSERT(h != 0ULL);\n" ++
  "  uint32_t free0 = *(const uint32_t *)(uintptr_t)(h + 76ULL);\n" ++
  "  for (unsigned iter = 0u; iter < 500u; iter++) {\n" ++
  "    uint64_t r_ok = bssl_tls13_mini_handshake(\n" ++
  "        h, (uint64_t)(uintptr_t)hello, 10ULL, false);\n" ++
  s!"    ASSERT(r_ok == {expOk}ULL);\n" ++
  "    uint64_t r_ab = bssl_tls13_mini_handshake(\n" ++
  "        h, (uint64_t)(uintptr_t)hello, 10ULL, true);\n" ++
  s!"    ASSERT(r_ab == {expAbort}ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 56ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint64_t *)(uintptr_t)(h + 64ULL) == 0ULL);\n" ++
  "    ASSERT(*(const uint32_t *)(uintptr_t)(h + 76ULL) == free0);\n" ++
  "  }\n" ++
  "  free(pool);\n" ++
  "  printf(\"TLS13_MOVE_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let cSrc ← expectOk (PrintC.ppTModule tls13FullMod)
  let hSrc ← expectOk (PrintC.ppTHeader tls13FullMod)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_move_boring_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "tls13_c0.h"
    let cFile := dir / "tls13_c0.c"
    let drvFile := dir / "driver.c"
    let binFile := dir / "tls13_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    let drvSrc := c99AsanDriver
      (expectedTls13Handshake sampleHello false).toNat
      (expectedTls13Handshake sampleHello true).toNat
      (expectedMoveSemanticsOut 0x1100#64 0x2200#64 false).toNat
      (expectedMoveSemanticsOut 0x1100#64 0x3300#64 true).toNat
    IO.FS.writeFile drvFile drvSrc
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , cFile.toString, drvFile.toString, "-o", binFile.toString ]
    let out ← runCmdChecked binFile.toString #[]
    if !out.trimAscii.toString.endsWith "TLS13_MOVE_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected C99 ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. Formal `FrameCalc` WP Proofs (`<= std3`) & `#assert_std3` -/

theorem tls13_mod_all_wf : ∀ f ∈ tls13_mod_fns, f.Wf :=
  tls13_mod_fns_wf

theorem move_audit_bij (a : MoveAudit) :
    MoveAudit.fromBytes a.toBytes = a :=
  MoveAudit.fromBytes_toBytes a

theorem transcript_state_bij (s : bssl__Transcript__State) :
    bssl__Transcript__State.fromBytes s.toBytes = s :=
  bssl__Transcript__State.fromBytes_toBytes s

/-- Formal `FrameCalc` WP proof of `consume_lease(KeyLease && lease)`:
proves taking ownership via `KeyLease &&` + `KeyLease owned = std::move(lease)` decrements
`live_handles` and increments `dtor_runs` by `1` on scope exit when `pAudit ≠ 0`! -/
theorem consume_lease_wp (Γ : Env) (X : XPost) (pAudit secret : BitVec 64)
    (hp : pAudit ≠ 0#64) (aud : MoveAudit) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (aud.At pAudit) ⋆ R) m) :
    Func.wp Γ consume_lease_body (pAudit, secret, ()) m
      (fun r m' =>
        let aud' : MoveAudit := {
          aud with
          live_handles := aud.live_handles - 1#32
          move_ctors := aud.move_ctors + 1#32
          dtor_runs := aud.dtor_runs + 1#32
        }
        r.1 = secret + 7#64 ∧ (Eq (aud'.At pAudit) ⋆ R) m') X := by
  dsimp only [Func.wp, consume_lease_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try contradiction
        framecalc

private theorem exercise_move_semantics_false_wp (Γ : Env) (X : XPost) (pAudit s1 s2 : BitVec 64)
    (hp : pAudit ≠ 0#64) (aud : MoveAudit) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (aud.At pAudit) ⋆ R) m) :
    Func.wp Γ exercise_move_semantics_body (pAudit, s1, s2, false, ()) m
      (fun r m' =>
        r.1 = expectedMoveSemanticsOut s1 s2 false ∧
        (Eq ({ aud with
               live_handles := aud.live_handles
               move_ctors := aud.move_ctors + 1#32
               move_assigns := aud.move_assigns + 2#32
               dtor_runs := aud.dtor_runs + 2#32 : MoveAudit }.At pAudit) ⋆ R) m') X := by
  dsimp only [Func.wp, exercise_move_semantics_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try contradiction
        refine ⟨rfl, ?_⟩
        rename_i hmem
        dsimp only at hmem
        have hcancel : aud.live_handles + 1#32 + 1#32 - 1#32 - 1#32 = aud.live_handles := by
          bv_omega
        have hma : aud.move_assigns + 1#32 + 1#32 = aud.move_assigns + 2#32 := by bv_omega
        have hdtor : aud.dtor_runs + 1#32 + 1#32 = aud.dtor_runs + 2#32 := by bv_omega
        rw [hcancel, hma, hdtor] at hmem
        exact hmem

private theorem exercise_move_semantics_true_wp (Γ : Env) (X : XPost) (pAudit s1 s2 : BitVec 64)
    (hp : pAudit ≠ 0#64) (aud : MoveAudit) (R : Mem 64 → Prop) (m : Mem 64)
    (hConsume : ∀ (cur : MoveAudit) sec m0 (Q : Tup Val [i64] → Mem 64 → Prop),
      (Eq (cur.At pAudit) ⋆ R) m0 →
      (∀ r m1,
        r.1 = sec + 7#64 ∧
        (Eq ({ cur with
               live_handles := cur.live_handles - 1#32
               move_ctors := cur.move_ctors + 1#32
               dtor_runs := cur.dtor_runs + 1#32 : MoveAudit }.At pAudit) ⋆ R) m1 →
        Q r m1) →
      Γ "consume_lease" [i64, i64] [i64] (pAudit, sec, ()) m0 Q X)
    (hm : (Eq (aud.At pAudit) ⋆ R) m) :
    Func.wp Γ exercise_move_semantics_body (pAudit, s1, s2, true, ()) m
      (fun r m' =>
        r.1 = expectedMoveSemanticsOut s1 s2 true ∧
        (Eq ({ aud with
               live_handles := aud.live_handles
               move_ctors := aud.move_ctors + 3#32
               move_assigns := aud.move_assigns + 2#32
               dtor_runs := aud.dtor_runs + 2#32 : MoveAudit }.At pAudit) ⋆ R) m') X := by
  dsimp only [Func.wp, exercise_move_semantics_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try contradiction
        rename_i hmem
        dsimp only at hmem
        refine ⟨_, X, hConsume _ s2 _ _ hmem (fun r m1 h => h), ?_, fun _ _ _ _ h => h⟩
        intro rCons m1 ⟨hrCons, hm1⟩
        dsimp only at hm1 ⊢
        sym =>
          fsteps
          all_goals
            tactic =>
              try contradiction
              rw [hrCons]
              refine ⟨rfl, ?_⟩
              have hcancel :
                  aud.live_handles + 1#32 + 1#32 - 1#32 - 1#32 = aud.live_handles := by
                bv_omega
              have hmc : aud.move_ctors + 1#32 + 1#32 + 1#32 = aud.move_ctors + 3#32 := by bv_omega
              have hma : aud.move_assigns + 1#32 + 1#32 = aud.move_assigns + 2#32 := by bv_omega
              have hdtor : aud.dtor_runs + 1#32 + 1#32 = aud.dtor_runs + 2#32 := by bv_omega
              rw [hcancel, hmc, hma, hdtor] at hm1
              exact hm1

/-- Formal `FrameCalc` WP proof of `exercise_move_semantics` across BOTH `take_early = false` and
`take_early = true` paths: proves at QBE IR level (`<= std3`) that return-by-move, move
construction, reassignment-after-move, move assignment, and conditional move-out preserve
`live_handles` identically (`0` net handle leak and `0` double-destroy on BOTH paths!)! -/
theorem exercise_move_semantics_wp (Γ : Env) (X : XPost) (pAudit s1 s2 : BitVec 64)
    (takeEarly : Bool) (hp : pAudit ≠ 0#64) (aud : MoveAudit)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hConsume : ∀ (cur : MoveAudit) sec m0 (Q : Tup Val [i64] → Mem 64 → Prop),
      (Eq (cur.At pAudit) ⋆ R) m0 →
      (∀ r m1,
        r.1 = sec + 7#64 ∧
        (Eq ({ cur with
               live_handles := cur.live_handles - 1#32
               move_ctors := cur.move_ctors + 1#32
               dtor_runs := cur.dtor_runs + 1#32 : MoveAudit }.At pAudit) ⋆ R) m1 →
        Q r m1) →
      Γ "consume_lease" [i64, i64] [i64] (pAudit, sec, ()) m0 Q X)
    (hm : (Eq (aud.At pAudit) ⋆ R) m) :
    Func.wp Γ exercise_move_semantics_body (pAudit, s1, s2, takeEarly, ()) m
      (fun r m' =>
        let mcDelta : BitVec 32 := if takeEarly then 3#32 else 1#32
        r.1 = expectedMoveSemanticsOut s1 s2 takeEarly ∧
        (Eq ({ aud with
               live_handles := aud.live_handles
               move_ctors := aud.move_ctors + mcDelta
               move_assigns := aud.move_assigns + 2#32
               dtor_runs := aud.dtor_runs + 2#32 : MoveAudit }.At pAudit) ⋆ R) m') X := by
  cases takeEarly with
  | false => exact exercise_move_semantics_false_wp Γ X pAudit s1 s2 hp aud R m hm
  | true => exact exercise_move_semantics_true_wp Γ X pAudit s1 s2 hp aud R m hConsume hm

/-- Pure prefix specification for `bssl::Transcript::fold_bytes(span<const u8>)`. -/
def fnvPrefix (seed : BitVec 64) (bs : List (BitVec 8)) (k : Nat) : BitVec 64 :=
  (bs.take k).foldl (fun h b => (h ^^^ b.setWidth 64) * 1099511628211#64) seed

private theorem fnvPrefix_succ {seed : BitVec 64} {bs : List (BitVec 8)} {k : Nat}
    (hk : k < bs.length) :
    fnvPrefix seed bs (k + 1) =
      (fnvPrefix seed bs k ^^^ (bs[k]'hk).setWidth 64) * 1099511628211#64 := by
  simp only [fnvPrefix, List.take_succ_eq_append_getElem hk, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- Formal `FrameCalc` + `fwhile` WP proof of `bssl::Transcript::fold_bytes` (inheriting
`seed_hash` and `msg_count` via `using TranscriptBase::TranscriptBase` + `constexpr` FNV prime +
range-`for` over `span<const u8>`): proves input bytes are preserved untouched and `Transcript`
is updated to exact `fnvPrefix`! -/
theorem transcript_fold_bytes_wp (Γ : Env) (X : XPost) (pTr pData len : BitVec 64)
    (tr : bssl__Transcript) (bs : List (BitVec 8)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : len.toNat = bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (Eq (tr.At pTr) ⋆ array (t := i8) pData bs ⋆ R) m) :
    Func.wp Γ bssl__Transcript__fold_bytes_body (pTr, pData, len, ()) m
      (fun r m' =>
        let hOut := fnvPrefix tr.seed_hash bs bs.length
        let tr' : bssl__Transcript := {
          tr with seed_hash := hOut, msg_count := tr.msg_count + 1#32
        }
        r.1 = hOut ∧ (Eq (tr'.At pTr) ⋆ array (t := i8) pData bs ⋆ R) m') X := by
  dsimp only [Func.wp, bssl__Transcript__fold_bytes_body]
  sym =>
    fsteps
    tactic =>
      fwhile
        (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
        (μ := fun st => len.toNat - st.2.toNat)
        (inv := fun st =>
          st.2.toNat ≤ len.toNat ∧ st.1 = fnvPrefix tr.seed_hash bs st.2.toNat)
      · rename_i J hJ
        exact hJ (tr.seed_hash, 0#64) ⟨Nat.zero_le _, rfl⟩
      · rename_i J st _ _ hi2
        sym =>
          fsteps
          · tactic =>
              fjump
              · c0_grind
              · have hsucc := fnvPrefix_succ (seed := tr.seed_hash) (bs := bs)
                  (k := st.2.toNat) (by omega)
                c0_grind
          · tactic =>
              have heq : st.2.toNat = bs.length := by omega
              have hfin : st.1 = fnvPrefix tr.seed_hash bs bs.length :=
                hi2.trans (congrArg (fnvPrefix tr.seed_hash bs) heq)
              rw [hfin]
              refine ⟨rfl, ?_⟩
              framecalc

#assert_std3 tls13_mod_all_wf
#assert_std3 move_audit_bij
#assert_std3 transcript_state_bij
#assert_std3 consume_lease_wp
#assert_std3 exercise_move_semantics_wp
#assert_std3 transcript_fold_bytes_wp

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``tls13_mod_all_wf
    , ``move_audit_bij
    , ``transcript_state_bij
    , ``consume_lease_wp
    , ``exercise_move_semantics_wp
    , ``transcript_fold_bytes_wp
    ]

end

end LeanQbeTest.T.Cpp0MoveBoringCxx17Test
