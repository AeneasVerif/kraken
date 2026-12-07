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
import LeanQbe.T.Frontend.C0.Cpp.Syntax
import LeanQbe.T.Frontend.C0.Cpp.Lexer
import LeanQbe.T.Frontend.C0.Cpp.Parser
import LeanQbe.T.Frontend.C0.Cpp.EmitC0
import LeanQbe.T.Frontend.C0.Cpp.Mangle
import LeanQbe.T.Frontend.C0.Cpp.ConstRef
import LeanQbe.T.Frontend.C0.Cpp.ElabCore
import LeanQbe.T.Frontend.C0.Cpp.CoreElab
import LeanQbe.T.Frontend.C0.Cpp.StdTypes
import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
import LeanQbe.T.PrintC
meta import Lean.Elab.Command
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.CoreElab
meta import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
meta import LeanQbe.T.PrintC
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# C++0 PR-CPP-3 Overload, Operator, `optional`/`expected`/`span`, `TRY` & Range-`for` Test Suite

End-to-end verification of PR-CPP-3 (`StdTypes.lean`, `OverloadStd.lean`, `cpp0.h`):
1. Positive Tier-1 features:
   - Static function overloading (multi-arity & multi-type, 2-rank deterministic resolution,
     trailing default arguments, clean singleton mangling vs prefix-free overloaded mangling).
   - Value operator overloading (`Vec2 + Vec2`, unary `-Vec2`, `Handle == / != / <`,
     contextual `explicit operator bool() const`, `BufWriter << u64 << Handle`, `operator[]`).
   - Monomorphized SROA value templates:
     * `optional<T>` (`some`, `none`, `std::nullopt`, `has_value`, lazy short-circuit-safe
       `.value()`, `value_unchecked`, `*opt`, `value_or`, `if (opt)`, `==`/`!=`).
     * `expected<T, E>` & `expected<void, E>` (`ok`, `err`, `is_ok`, `is_err`, `value`, `error`,
       `value_or`, chained `TRY(...)` and `TRY_VOID(...)` propagation).
     * `span<T>` & `span<const T>` (`data`, `size`, `empty`, `[]`, lazy `.at()`, `.subspan()`,
       `span<T> -> span<const T>` qualification, and range-based `for` by value, `const &`, `&`,
       plus fixed-size `T[N]` tables & struct arrays).
     * `std::find`, `std::min`, `std::max`, `std::clamp`, `std::swap` (including `std::find` over
       custom `Handle` class via `operator==`, and nested `optional<span<const u32>>`).
2. Fail-closed negative `errHas` tests covering every ambiguity, ABI, `const`, and `TRY` rule.
3. Formal proofs (`<= std3`):
   - `Func.Wf` via `c0_wf_of_denote` (`ovstd_mod_all_wf`).
   - FrameCalc WP proofs (`fsteps`, `fwhile` over range-`for` on `span<const u32>` summing an
     `array (t := i32)` in memory; short-circuit `optional::value()` safety; `expected` + `TRY`
     propagation; `BufWriter <<` memory framing; static overload + default-arg resolution).
   - `AxiomAudit.checkAllowedAxioms` (`<= std3`) and `PrintC.ppTModule` / `PrintC.ppTHeader`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0OverloadStdTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def errHas {α : Type} (res : Except String α) (needle : String) : Bool :=
  match res with
  | .error msg => strHas msg needle
  | .ok _ => false

-- Architecture-isolation guard: generic frontend & tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Cpp0OverloadStdTest leaked arch imports: {arch.toList}"

/-! ## 1. Elaborated & Verified PR-CPP-3 Showcase Module (`ovstd_mod`) -/

#eval show Lean.Elab.Command.CommandElabM Unit from
  elabCpp0DeclAndRecordBytesWith (fun s h => compileCpp0OverloadStd s h)
    (some `ovstd_mod) (some ["BufWriter", "Vec2", "Handle"]) "
struct Vec2 {
  i32 x;
  i32 y;
};

static inline Vec2 operator+(Vec2 const & a, Vec2 const & b) {
  Vec2 r = {0};
  r.x = a.x + b.x;
  r.y = a.y + b.y;
  return r;
}

static inline Vec2 operator-(Vec2 const & a) {
  Vec2 r = {0};
  r.x = -a.x;
  r.y = -a.y;
  return r;
}

class Handle {
public:
  u64 raw;
  inline bool operator==(Handle const & other) const { return raw == other.raw; }
  inline bool operator!=(Handle const & other) const { return raw != other.raw; }
  inline bool operator<(Handle const & other) const { return raw < other.raw; }
  explicit inline operator bool() const { return raw != 0ULL; }
};

struct BufWriter {
  u64 acc;
  u64 count;
};

static inline BufWriter & operator<<(BufWriter & out, u64 v) {
  out.acc = out.acc * 131ULL + v;
  out.count += 1ULL;
  return out;
}

static inline BufWriter & operator<<(BufWriter & out, Handle const & h) {
  return (out << h.raw);
}

namespace math {
  // Singleton function keeps clean un-suffixed mangled stem `math__clean_singleton`
  u64 clean_singleton(u64 x) {
    return x + 1ULL;
  }

  // Overloaded set with trailing default argument + distinct arity/types
  u64 combine(u32 a, u32 b = 10u) {
    return static_cast<u64>(a + b);
  }

  u64 combine(u64 a, u64 b) {
    return a + b + 100ULL;
  }

  u64 combine(u64 a, u64 b, u64 c) {
    return a + b + c + 1000ULL;
  }

  u64 exercise_overloads(u32 x, u64 y) {
    u64 r1 = combine(x);
    u64 r2 = combine(x, 4u);
    u64 r3 = combine(y, 5ULL);
    u64 r4 = combine(y, 1ULL, 2ULL);
    return r1 + r2 + r3 + r4;
  }
}

namespace alg {
  enum class ParseErr : u32 {
    OK = 0,
    DIV_ZERO = 1,
    ODD_VAL = 2
  };

  static inline optional<u64> safe_div(u64 a, u64 b) {
    if (b == 0ULL) {
      return std::nullopt;
    }
    return optional<u64>::some(a / b);
  }

  // Exercises short-circuit `!q.has_value() || q.value() == 0ULL` (must NEVER trap on b == 0!)
  u64 eval_opt_short_circuit(u64 a, u64 b) {
    auto q = safe_div(a, b);
    if (!q.has_value() || q.value() == 0ULL) {
      return q.value_or(77ULL);
    }
    return *q + 1ULL;
  }

  static inline expected<u64, ParseErr> checked_quot(u64 a, u64 b) {
    if (b == 0ULL) {
      return expected<u64, ParseErr>::err(ParseErr::DIV_ZERO);
    }
    return expected<u64, ParseErr>::ok(a / b);
  }

  static inline expected<void, ParseErr> require_even(u64 v) {
    if ((v & 1ULL) != 0ULL) {
      return expected<void, ParseErr>::err(ParseErr::ODD_VAL);
    }
    return expected<void, ParseErr>::ok();
  }

  expected<u64, ParseErr> run_try_chain(u64 a, u64 b) {
    TRY(auto q, checked_quot(a, b));
    TRY_VOID(require_even(q));
    return expected<u64, ParseErr>::ok(q + 5ULL);
  }

  // Canonical range-based `for` over `span<const u32>` for `fwhile` WP verification!
  u64 sum_span_u32(span<const u32> sp) {
    u64 sum = 0ULL;
    for (auto x : sp) {
      sum += static_cast<u64>(x);
    }
    return sum;
  }

  // Mutable range-based `for` (`auto &`), `subspan`, `at`, `std::find`/`min`/`max`/`clamp`/`swap`
  u64 transform_and_query(u32 * buf, u64 n, u32 needle) {
    span<u32> sp_mut(buf, n);
    for (auto & elem : sp_mut) {
      elem = std::clamp(elem, 2u, 100u);
    }
    span<const u32> sp = sp_mut;
    if (!sp.empty() && sp.at(0ULL) > 50u) {
      auto sub = sp.subspan(0ULL, 1ULL);
      u32 lo = std::min(sub[0ULL], 60u);
      u32 hi = std::max(sub[0ULL], 60u);
      std::swap(lo, hi);
      return static_cast<u64>(lo - hi);
    }
    auto idx = std::find(sp, needle);
    if (idx) {
      return idx.value();
    }
    return 999ULL;
  }

  void buf_stream_pair(BufWriter & out, Handle const & h, u64 extra) {
    if (h) {
      out << h << extra;
    } else {
      out << extra;
    }
  }

  i32 vec2_checksum(Vec2 const & a, Vec2 const & b) {
    Vec2 s = a + (-b);
    return s.x + s.y;
  }
}
" (emitWf := true) (pruneInline := true)

-- Verify layout sizes, deterministic mangling, and SROA multi-register signatures!
example : Vec2.sizeof = 8 := rfl
example : Handle.sizeof = 8 := rfl
example : BufWriter.sizeof = 16 := rfl

-- Singleton keeps clean stem; overloaded functions receive deterministic parameter tags!
#guard math__clean_singleton.name == "math__clean_singleton"
#guard math__combine__u32_u32.name == "math__combine__u32_u32"
#guard math__combine__u64_u64.name == "math__combine__u64_u64"
#guard math__combine__u64_u64_u64.name == "math__combine__u64_u64_u64"

-- `expected<u64, ParseErr>` lowers to 3-register tuple `[bool, i64, i32]`!
#guard alg__run_try_chain.as == [i64, i64]
#guard alg__run_try_chain.rs == [.bool, i64, i32]

-- `span<const u32>` lowers to 2-register tuple `[i64, i64]` (`(const u32 *, u64)`)!
#guard alg__sum_span_u32.as == [i64, i64]
#guard alg__sum_span_u32.rs == [i64]

theorem buf_writer_bij {bw : BufWriter} :
    BufWriter.fromBytes (BufWriter.toBytes bw) = bw :=
  BufWriter.fromBytes_toBytes bw

theorem vec2_bij {v : Vec2} :
    Vec2.fromBytes (Vec2.toBytes v) = v :=
  Vec2.fromBytes_toBytes v

theorem handle_bij {h : Handle} :
    Handle.fromBytes (Handle.toBytes h) = h :=
  Handle.fromBytes_toBytes h

theorem ovstd_mod_all_wf : ∀ f ∈ ovstd_mod_fns, f.Wf := ovstd_mod_fns_wf

/-! ## 2. FrameCalc WP Proofs (`fwhile` over Range-`for`, Short-Circuit `optional`, `TRY`) -/

/-- Pure specification summing the first `k` 32-bit unsigned elements into a 64-bit accumulator. -/
def sumPrefixU32 (xs : List (BitVec 32)) (k : Nat) : BitVec 64 :=
  (xs.take k).foldl (fun acc x => acc + x.setWidth 64) 0#64

theorem sumPrefixU32_zero (xs : List (BitVec 32)) :
    sumPrefixU32 xs 0 = 0#64 := rfl

theorem sumPrefixU32_succ {xs : List (BitVec 32)} {k : Nat} (hk : k < xs.length) :
    sumPrefixU32 xs (k + 1) = sumPrefixU32 xs k + (xs[k]'hk).setWidth 64 := by
  unfold sumPrefixU32
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

/-- Formal FrameCalc + `fwhile` WP proof of range-based `for (auto x : sp)` over `span<const u32>`:
proves `array (t := i32) ptr xs` is preserved untouched and the exact 64-bit sum is returned! -/
theorem sum_span_u32_wp (Γ : Env) (X : XPost) (ptr len : BitVec 64)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : len.toNat = xs.length) (hfit : 4 * xs.length ≤ 2 ^ 64)
    (hm : (array (t := i32) ptr xs ⋆ R) m) :
    Func.wp Γ alg__sum_span_u32_body (ptr, len, ()) m
      (fun r m' => r.1 = sumPrefixU32 xs xs.length ∧ (array (t := i32) ptr xs ⋆ R) m') X := by
  dsimp only [Func.wp, alg__sum_span_u32_body]
  fwhile
    (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (μ := fun st => len.toNat - st.2.toNat)
    (inv := fun st => st.2.toNat ≤ len.toNat ∧ st.1 = sumPrefixU32 xs st.2.toNat)
  · rename_i J hJ
    exact hJ (0#64, 0#64) ⟨Nat.zero_le _, rfl⟩
  · rename_i J st _ _ hi2
    sym =>
      fsteps
      · tactic =>
          fjump
          · c0_grind
          · have hsucc := sumPrefixU32_succ (xs := xs) (k := st.2.toNat) (by omega)
            c0_grind
      · tactic =>
          have heq : st.2.toNat = xs.length := by omega
          exact ⟨hi2.trans (congrArg (sumPrefixU32 xs) heq), hm⟩

/-- Short-circuit safety WP proof for `optional<u64>::value()`: when `b = 0`, `safe_div(a, 0)`
returns `std::nullopt`, `!q.has_value() || q.value() == 0` short-circuits BEFORE `check(h)`,
and `eval_opt_short_circuit` terminates normally returning `77` for ANY `X : XPost`! -/
theorem eval_opt_short_circuit_div_zero_wp (Γ : Env) (X : XPost) (a : BitVec 64) (m : Mem 64) :
    Func.wp Γ alg__eval_opt_short_circuit_body (a, 0#64, ()) m
      (fun r m' => r.1 = 77#64 ∧ m' = m) X := by
  dsimp only [Func.wp, alg__eval_opt_short_circuit_body]
  sym =>
    fsteps
    framecalc

/-- Non-zero divisor WP proof for `optional<u64>` (`some`, `has_value`, `.value()`, `*q`). -/
theorem eval_opt_short_circuit_nonzero_wp (Γ : Env) (X : XPost) (a b : BitVec 64)
    (hb : b ≠ 0#64) (m : Mem 64) :
    Func.wp Γ alg__eval_opt_short_circuit_body (a, b, ()) m
      (fun r m' =>
        r.1 = (if a / b = 0#64 then 0#64 else (a / b) + 1#64) ∧ m' = m) X := by
  dsimp only [Func.wp, alg__eval_opt_short_circuit_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try contradiction
        simp_all
        try framecalc

/-- Chained `TRY` + `TRY_VOID` WP proof on `expected<u64, ParseErr>`:
verifies all 3 outcome branches (`DIV_ZERO = 1`, `ODD_VAL = 2`, and `ok(a / b + 5)`). -/
theorem run_try_chain_div_zero_wp (Γ : Env) (X : XPost) (a : BitVec 64) (m : Mem 64) :
    Func.wp Γ alg__run_try_chain_body (a, 0#64, ()) m
      (fun r m' => r.1 = false ∧ r.2.2.1 = 1#32 ∧ m' = m) X := by
  dsimp only [Func.wp, alg__run_try_chain_body]
  sym =>
    fsteps
    framecalc

theorem run_try_chain_odd_wp (Γ : Env) (X : XPost) (a b : BitVec 64)
    (hb : b ≠ 0#64) (hodd : ((a / b) &&& 1#64) ≠ 0#64) (m : Mem 64) :
    Func.wp Γ alg__run_try_chain_body (a, b, ()) m
      (fun r m' => r.1 = false ∧ r.2.2.1 = 2#32 ∧ m' = m) X := by
  dsimp only [Func.wp, alg__run_try_chain_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try contradiction
        simp_all
        try framecalc

theorem run_try_chain_ok_wp (Γ : Env) (X : XPost) (a b : BitVec 64)
    (hb : b ≠ 0#64) (heven : ((a / b) &&& 1#64) = 0#64) (m : Mem 64) :
    Func.wp Γ alg__run_try_chain_body (a, b, ()) m
      (fun r m' => r.1 = true ∧ r.2.1 = (a / b) + 5#64 ∧ m' = m) X := by
  dsimp only [Func.wp, alg__run_try_chain_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try contradiction
        simp_all
        try framecalc

/-- Overloaded `BufWriter & operator<<` + contextual `Handle::operator bool()` WP proof! -/
theorem buf_stream_pair_nonzero_wp (Γ : Env) (X : XPost) (p h extra : BitVec 64)
    (hh : h ≠ 0#64) (bw : BufWriter) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (bw.At p) ⋆ R) m) :
    Func.wp Γ alg__buf_stream_pair_body (p, h, extra, ()) m
      (fun _ m' =>
        let bw' : BufWriter := {
          acc := (bw.acc * 131#64 + h) * 131#64 + extra
          count := bw.count + 1#64 + 1#64
        }
        (Eq (bw'.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, alg__buf_stream_pair_body]
  sym =>
    fsteps
    all_goals
      tactic =>
        try contradiction
        framecalc

/-- Falsy `Handle` (`h = 0`) WP proof on `buf_stream_pair`: streams only `extra`! -/
theorem buf_stream_pair_zero_wp (Γ : Env) (X : XPost) (p extra : BitVec 64)
    (bw : BufWriter) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (bw.At p) ⋆ R) m) :
    Func.wp Γ alg__buf_stream_pair_body (p, 0#64, extra, ()) m
      (fun _ m' =>
        let bw' : BufWriter := { acc := bw.acc * 131#64 + extra, count := bw.count + 1#64 }
        (Eq (bw'.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, alg__buf_stream_pair_body]
  sym =>
    fsteps
    framecalc

/-- Overloaded `math::combine(u32, u32)` WP proof! -/
theorem combine_u32_wp (Γ : Env) (X : XPost) (a b : BitVec 32) (m : Mem 64) :
    Func.wp Γ math__combine__u32_u32_body (a, b, ()) m
      (fun r m' => r.1 = (a + b).setWidth 64 ∧ m' = m) X := by
  dsimp only [Func.wp, math__combine__u32_u32_body]
  sym =>
    fsteps
    framecalc

/-- Clean singleton function WP proof! -/
theorem clean_singleton_wp (Γ : Env) (X : XPost) (x : BitVec 64) (m : Mem 64) :
    Func.wp Γ math__clean_singleton_body (x, ()) m
      (fun r m' => r.1 = x + 1#64 ∧ m' = m) X := by
  dsimp only [Func.wp, math__clean_singleton_body]
  sym =>
    fsteps
    framecalc

/-! ## 3. `PrintC.ppTModule` & `PrintC.ppTHeader` Emission Checks -/

private def ovstdC99Res : Except String String :=
  PrintC.ppTModule ovstd_mod_module

private def ovstdHdrRes : Except String String :=
  PrintC.ppTHeader ovstd_mod_module

#guard ovstdC99Res.isOk
#guard ovstdHdrRes.isOk
#guard match ovstdC99Res with
  | .ok s =>
    strHas s "math__clean_singleton" &&
    strHas s "math__combine__u32_u32" &&
    strHas s "math__combine__u64_u64" &&
    strHas s "alg__run_try_chain" &&
    strHas s "alg__sum_span_u32"
  | .error _ => false
#guard match ovstdHdrRes with
  | .ok s => strHas s "extern \"C\"" && strHas s "alg__sum_span_u32"
  | .error _ => false

/-! ## 4. Additional Positive Feature Tests (Overloads, Operators, Nested Templates, `std::*`) -/

section PositiveOverloadStdTests

-- 4.1 Rank-0 vs Rank-1 overload resolution: pointer constness (`T*` vs `const T*`), `T* -> void*`,
-- and `span<u32> -> span<const u32>`
#guard (compileCpp0OverloadStd "
u32 pick_ptr(u32 * p) { return (p == nullptr) ? 0u : 1u; }
u32 pick_ptr(const u32 * p) { return (p == nullptr) ? 0u : 2u; }
u32 pick_void(void * p) { return (p == nullptr) ? 10u : 20u; }

u32 test_ptrs(u32 * mp, const u32 * cp) {
  return pick_ptr(mp) + pick_ptr(cp) + pick_void(mp) + pick_void(nullptr);
}
").isOk

-- 4.2 Nested value template `optional<span<const u32>>` (`>>` token splitting + 3-register SROA!)
#guard (lowerCpp0OverloadStdToLModule "
optional<span<const u32>> slice_if_nonempty(span<const u32> sp) {
  if (sp.empty()) {
    return std::nullopt;
  }
  return optional<span<const u32>>::some(sp.subspan(0ULL, 1ULL));
}
u32 first_or_zero(span<const u32> sp) {
  auto opt_sub = slice_if_nonempty(sp);
  if (opt_sub) {
    auto inner = opt_sub.value();
    return inner.at(0ULL);
  }
  return 0u;
}
" (pruneInline := true)).isOk

-- 4.3 Range-based `for` over `static const` lookup table AND struct member fixed array `u32 arr[4]`
#guard (lowerCpp0OverloadStdToLModule "
static const u32 kPrimes[4] = {2u, 3u, 5u, 7u};
struct Packet {
  u32 lanes[4];
  u64 tag;
};
u64 sum_both(Packet & pkt) {
  for (auto & lane : pkt.lanes) {
    lane += 1u;
  }
  u64 acc = 0ULL;
  for (const auto & p : kPrimes) {
    acc += static_cast<u64>(p);
  }
  for (auto v : pkt.lanes) {
    acc += static_cast<u64>(v);
  }
  return acc;
}
" (pruneInline := true)).isOk

-- 4.4 `std::find` over custom `Handle` via `Handle::operator==`, plus `optional == optional`
#guard (lowerCpp0OverloadStdToLModule "
struct Handle {
  u64 raw;
  bool operator==(Handle const & o) const { return raw == o.raw; }
};
bool same_lookup(span<const Handle> sp, Handle target) {
  auto a = std::find(sp, target);
  auto b = optional<u64>::some(0ULL);
  std::swap(a, b);
  return (a == b) || (b != std::nullopt);
}
" (pruneInline := true)).isOk

-- 4.5 Member `operator[]` returning `u32 &` for indexed reads & writes + all arithmetic/bitwise ops
#guard (lowerCpp0OverloadStdToLModule "
struct Ring4 {
  u32 slots[4];
  u64 mask_pad;
  u32 & operator[](u64 idx) { return slots[idx & 3ULL]; }
};
struct Bits {
  u64 w;
  Bits operator|(Bits const & o) const { Bits r = {0}; r.w = w | o.w; return r; }
  Bits operator&(Bits const & o) const { Bits r = {0}; r.w = w & o.w; return r; }
  Bits operator^(Bits const & o) const { Bits r = {0}; r.w = w ^ o.w; return r; }
  Bits operator~(void) const { Bits r = {0}; r.w = ~w; return r; }
};
u64 test_ops(Ring4 & r, Bits a, Bits b) {
  r[0ULL] = 10u;
  r[0ULL] += 5u;
  r[0ULL]++;
  Bits c = (~a & b) | (a ^ b);
  return c.w + static_cast<u64>(r[0ULL]);
}
" (pruneInline := true)).isOk

-- 4.6 Struct containing `optional<u64>` and `expected<u32, u32>` fields + C0 round-trip parse!
#guard match compileCpp0OverloadStdToC0Str "
struct CacheSlot {
  u64 key;
  optional<u64> cached;
  expected<u32, u32> status;
};
u64 update_slot(CacheSlot * slot, u64 v) {
  slot->cached = optional<u64>::some(v);
  slot->status = expected<u32, u32>::ok(1u);
  auto c = slot->cached;
  return c.value_or(0ULL);
}
" with
  | .ok c0Src => (parseC0 c0Src).isOk
  | .error _ => false

-- 4.7 `const optional<u64> &` and `const span<const u32> &` register-tuple reference parameters
#guard (lowerCpp0OverloadStdToLModule "
u64 read_opt_cref(const optional<u64> & o, span<const u32> const & sp) {
  if (o && !sp.empty()) {
    return o.value() + static_cast<u64>(sp[0ULL]);
  }
  return 0ULL;
}
u64 caller(const u32 * p, u64 n) {
  return read_opt_cref(optional<u64>::some(10ULL), span<const u32>(p, n)) +
         read_opt_cref(std::nullopt, span<const u32>(p, n));
}
" (pruneInline := true)).isOk

end PositiveOverloadStdTests

/-! ## 5. Fail-Closed Negative Diagnostic Tests (`errHas`) -/

section NegativeOverloadStdTests

-- 5.1 Ambiguous Rank-1 conversion overload (`i32 -> u32` vs `i32 -> u64`)
#guard errHas (compileCpp0OverloadStd "
u64 f(u32 x) { return x; }
u64 f(u64 x) { return x; }
u64 bad(void) { return f(10); }
") "ambiguous overload"

-- 5.2 Ambiguous `nullptr` conversion (`nullptr -> u32 *` vs `nullptr -> u64 *`)
#guard errHas (compileCpp0OverloadStd "
u32 f(u32 * p) { return p == nullptr ? 0u : 1u; }
u32 f(u64 * p) { return p == nullptr ? 0u : 2u; }
u32 bad(void) { return f(nullptr); }
") "ambiguous overload"

-- 5.3 Ambiguous Rank-0 exact overload caused by trailing default argument
#guard errHas (compileCpp0OverloadStd "
u32 f(u32 x) { return x; }
u32 f(u32 x, u32 y = 1u) { return x + y; }
u32 bad(void) { return f(5u); }
") "ambiguous overload"

-- 5.4 Missing overload (`no matching overload`)
#guard errHas (compileCpp0OverloadStd "
u32 f(u32 x) { return x; }
u32 f(u64 x) { return static_cast<u32>(x); }
u32 bad(u32 * p) { return f(p); }
") "no matching overload"

-- 5.5 Non-trailing default argument
#guard errHas (compileCpp0OverloadStd "
u32 bad(u32 a = 1u, u32 b) { return a + b; }
") "non-trailing default argument"

-- 5.6 Conflicting return types on identical parameter list
#guard errHas (compileCpp0OverloadStd "
u32 f(u32 x);
u64 f(u32 x) { return x; }
") "conflicting return types"

-- 5.7 Overloading `extern "C"` functions
#guard errHas (compileCpp0OverloadStd "
extern \"C\" u32 ext_fn(u32 x) { return x; }
extern \"C\" u64 ext_fn(u64 x) { return x; }
") "cannot be overloaded"

-- 5.8 Forbidden short-circuit & comma operator overloads (`&&`, `||`, `,`)
#guard errHas (compileCpp0OverloadStd "
struct B { u32 v; };
bool operator&&(B a, B b) { return a.v != 0u && b.v != 0u; }
") "forbids overloading short-circuiting operator '&&'"

#guard errHas (compileCpp0OverloadStd "
struct B { u32 v; };
bool operator||(B a, B b) { return a.v != 0u || b.v != 0u; }
") "forbids overloading short-circuiting operator '||'"

#guard errHas (compileCpp0OverloadStd "
struct B { u32 v; };
B operator,(B a, B b) { return b; }
") "forbids overloading comma operator ','"

-- 5.9 Operator overload on purely built-in scalar types / default args on operator / private op
#guard errHas (compileCpp0OverloadStd "
u32 operator+(u32 a, u32 b) { return a + b; }
") "must have at least one class/struct or enum parameter"

#guard errHas (compileCpp0OverloadStd "
struct V { u32 x; };
V operator+(V a, u32 b = 1u) { V r = {0}; r.x = a.x + b; return r; }
") "cannot have default arguments"

#guard errHas (compileCpp0OverloadStd "
class Secret {
  u64 v;
  bool operator==(Secret const & o) const { return v == o.v; }
};
bool bad(Secret a, Secret b) { return a == b; }
") "private operator"

-- 5.10 `optional<f64>`, `expected<f64, u32>`, `optional<void>`, `optional<BigStruct>` ABI checks
#guard errHas (compileCpp0OverloadStd "
optional<f64> bad(f64 x) { return optional<f64>::some(x); }
") "f64"

#guard errHas (compileCpp0OverloadStd "
expected<f64, u32> bad(f64 x) { return expected<f64, u32>::ok(x); }
") "f64"

#guard errHas (compileCpp0OverloadStd "
expected<u32, f64> bad(f64 e) { return expected<u32, f64>::err(e); }
") "f64"

#guard errHas (compileCpp0OverloadStd "
void bad(void) { optional<void> o; }
") "optional<void>"

#guard errHas (compileCpp0OverloadStd "
struct Big { u64 a; u64 b; };
optional<Big> bad(void) { return std::nullopt; }
") ">8B aggregate"

#guard errHas (compileCpp0OverloadStd "
void bad(void) { auto x = std::nullopt; }
") "cannot deduce 'auto' from 'std::nullopt'"

-- 5.11 `span<const T>` immutability & const-qualification soundness
#guard errHas (compileCpp0OverloadStd "
void bad(span<const u32> sp) { sp[0ULL] = 1u; }
") "read-only"

#guard errHas (compileCpp0OverloadStd "
void bad(span<const u32> sp) { for (u32 & x : sp) { x = 1u; } }
") "cannot bind non-const reference 'T &' to const object"

#guard errHas (compileCpp0OverloadStd "
span<u32> bad(span<const u32> sp) { return sp; }
") "expected 'span<u32>'"

-- 5.12 `TRY` / `TRY_VOID` in non-`expected` function or with mismatched error type `E`
#guard errHas (compileCpp0OverloadStd "
expected<u64, u32> step(u64 x) { return expected<u64, u32>::ok(x); }
u64 bad(u64 x) {
  TRY(auto v, step(x));
  return v;
}
") "'TRY' is only valid inside a function returning 'expected<T, E>'"

#guard errHas (compileCpp0OverloadStd "
expected<void, u32> step(void) { return expected<void, u32>::ok(); }
optional<u64> bad(void) {
  TRY_VOID(step());
  return optional<u64>::some(1ULL);
}
") "'TRY_VOID' is only valid inside a function returning 'expected<T, E>'"

#guard errHas (compileCpp0OverloadStd "
enum class ErrA : u32 { E1 = 1 };
enum class ErrB : u32 { E2 = 2 };
expected<u64, ErrA> step(void) { return expected<u64, ErrA>::err(ErrA::E1); }
expected<u64, ErrB> bad(void) {
  TRY(auto v, step());
  return expected<u64, ErrB>::ok(v);
}
") "'TRY' error type mismatch"

#guard errHas (compileCpp0OverloadStd "
expected<u64, u32> step(void) { return expected<u64, u32>::err(1u); }
expected<u64, u16> bad(void) {
  TRY(auto v, step());
  return expected<u64, u16>::ok(v);
}
") "'TRY' error type mismatch"

#guard errHas (compileCpp0OverloadStd "
expected<u64, u32> bad(u64 x) {
  TRY(auto v, x);
  return expected<u64, u32>::ok(v);
}
") "'TRY' operand must have type 'expected<T, E>'"

-- 5.13 Range-`for` on raw pointer & `std::min` / `std::swap` type/const mismatches
#guard errHas (compileCpp0OverloadStd "
u64 bad(const u32 * p) {
  u64 s = 0ULL;
  for (auto x : p) { s += x; }
  return s;
}
") "range-based 'for' requires 'span<T>' or fixed-size array 'T[N]'"

#guard errHas (compileCpp0OverloadStd "
u64 bad(u32 a, u64 b) { return std::min(a, b); }
") "std::min requires matching argument types"

#guard errHas (compileCpp0OverloadStd "
void bad(u32 a, u64 b) { std::swap(a, b); }
") "std::swap requires identical operand types"

#guard errHas (compileCpp0OverloadStd "
void bad(void) { const u32 a = 1u; u32 b = 2u; std::swap(a, b); }
") "cannot modify const variable 'a'"

end NegativeOverloadStdTests

/-! ## 6. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``ovstd_mod_all_wf
    , ``math__clean_singleton_wf
    , ``math__combine__u32_u32_wf
    , ``math__combine__u64_u64_wf
    , ``math__combine__u64_u64_u64_wf
    , ``math__exercise_overloads_wf
    , ``alg__eval_opt_short_circuit_wf
    , ``alg__run_try_chain_wf
    , ``alg__sum_span_u32_wf
    , ``alg__transform_and_query_wf
    , ``alg__buf_stream_pair_wf
    , ``alg__vec2_checksum_wf
    , ``buf_writer_bij
    , ``vec2_bij
    , ``handle_bij
    , ``sumPrefixU32_zero
    , ``sumPrefixU32_succ
    , ``sum_span_u32_wp
    , ``eval_opt_short_circuit_div_zero_wp
    , ``eval_opt_short_circuit_nonzero_wp
    , ``run_try_chain_div_zero_wp
    , ``run_try_chain_odd_wp
    , ``run_try_chain_ok_wp
    , ``buf_stream_pair_nonzero_wp
    , ``buf_stream_pair_zero_wp
    , ``combine_u32_wp
    , ``clean_singleton_wp
    ]

end

end LeanQbeTest.T.Cpp0OverloadStdTest
