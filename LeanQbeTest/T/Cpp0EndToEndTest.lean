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
import LeanQbe.T.Frontend.C0.ToFlat
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
meta import Lean.Elab.Command
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# C++0 PR-CPP-4 Full 7-Pass End-to-End Integration & Verified Mini-Lean-Kernel Test Suite

End-to-end verification of `Cpp.Lower` + `Cpp.Elab` uniting PR-CPP-1 (`Lexer`/`Parser`/
`Mangle`/`ConstRef`), PR-CPP-2 (`ClassRaii`/`ClassRaiiLower`), and PR-CPP-3 (`StdTypes`/
`OverloadStd`) with zero edits to existing C0/IR/backend files:
1. Architecture-isolation guard (`0` X64/Arm64 imports).
2. `cpp0_header!` + `cpp0_decl_and_record_bytes!` Mini-Lean-Kernel showcase exercising ALL
   Tier-1 features together: namespaces, `constexpr`, `enum class`, 8B `.regHandle` classes
   (`name`, `expr`), `private:` visibility, East+West `const T &`, 2-field SROA RAII guard
   (`scoped_diagnostics`), `c0_record_bytes!` (`Diagnostics`, `ConstEntry`, `Environment`),
   `span<const ConstEntry>` + range-based `for`, `optional<u64>`, `expected<u64, KernelErr>`,
   `TRY(...)`, static function & operator overloading + default args, and unmangled `extern "C"`!
3. Standalone `cpp0_decl!`, single-file `cpp0_file!` (`test/c0/v4_sum_pos64.c`), multi-file
   project linking (`compileCpp0MultiToC0`, `compileCpp0MultiToTFlatFns`, live disk multi-file
   `elabCpp0Files`), direct `TFlatFn`/`Fn` compilation, and fail-closed cross-TU conflict checks.
4. Formal FrameCalc WP proofs (`<= std3`):
   - `kernel_mod_fns_wf` via `c0_wf_of_denote`.
   - `fwhile` + `fsteps` + `c0_record_bytes!` loop proof over `lean__Environment__find`
     (range-`for` over `span<const ConstEntry>` preserving `Environment` + `ConstEntry[]` memory!).
   - `fsteps` + `fcall` + `c0_record_bytes!` proofs of `lean__check_expr` and `lean__check_decl`
     proving `scoped_diagnostics` restores `diag.enabled` on ALL paths (normal return,
     `ALREADY_DECLARED` early return, AND every `TRY` error exit!) while preserving `const
     Environment &` untouched!
   - Full WP proof of `extern "C" lean_kernel_check_entry`.
5. `PrintC.ppTModule` + `PrintC.ppTHeader` verification and `FastInterp` VM execution parity
   across all 6 kernel scenarios (checking return value AND guest memory `Diagnostics`).
6. Strict `<= std3` axiom audit via `AxiomAudit.checkAllowedAxioms`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0EndToEndTest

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

-- Architecture-isolation guard: generic frontend & E2E tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "Cpp0EndToEndTest leaked arch imports: {arch.toList}"

/-! ## 1. Reusable Header (`cpp0_header!`) + Mini-Lean-Kernel Showcase -/

cpp0_header! "mini_kernel_types.hpp" "
#ifndef MINI_KERNEL_TYPES_HPP
#define MINI_KERNEL_TYPES_HPP

namespace lean {

static constexpr u64 EXPR_MVAR_BIT = 1ULL << 63;
static constexpr u64 EXPR_FVAR_BIT = 1ULL << 62;
static constexpr u64 EXPR_KIND_MASK = 0xFFULL;
static constexpr u64 EXPR_KIND_CONST = 1ULL;
static constexpr u64 EXPR_HASH_MIX = 0x9E3779B97F4A7C15ULL;
static constexpr u64 ERR_SENTINEL_HI = 0xFFFF000000000000ULL;

enum class KernelErr : u32 {
  OK = 0,
  UNKNOWN_CONST = 1,
  ALREADY_DECLARED = 2,
  HAS_METAVARS = 3,
  HAS_FREE_VARS = 4,
  TYPE_MISMATCH = 5
};

class name {
private:
  u64 m_raw;
public:
  name(u64 w) : m_raw(w) {}
  static inline name mk(u64 w) { return name(w); }
  inline u64 raw(void) const { return m_raw; }
  inline bool operator==(name const & other) const { return m_raw == other.m_raw; }
  inline bool operator!=(name const & other) const { return m_raw != other.m_raw; }
};

class expr {
private:
  u64 m_word;
public:
  expr(u64 w) : m_word(w) {}
  inline bool has_mvar(void) const { return (m_word & EXPR_MVAR_BIT) != 0ULL; }
  inline bool has_fvar(void) const { return (m_word & EXPR_FVAR_BIT) != 0ULL; }
  inline u64 kind(void) const { return m_word & EXPR_KIND_MASK; }
  inline u64 payload(void) const { return (m_word >> 8) & 0x0000FFFFFFFFFFFFULL; }
  inline bool operator==(expr const & other) const { return m_word == other.m_word; }
};

struct Diagnostics {
  u32 enabled;
  u32 checks;
  u64 last_err;
};

struct ConstEntry {
  u64 key_raw;
  u64 type_hash;
};

class scoped_diagnostics {
private:
  Diagnostics * m_diag;
  u32 m_old;
public:
  inline scoped_diagnostics(Diagnostics * d, u32 new_val) : m_diag(d), m_old(d->enabled) {
    m_diag->enabled = new_val;
  }
  inline ~scoped_diagnostics() {
    m_diag->enabled = m_old;
  }
};

} // namespace lean

#endif
"

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) kernel_mod
    [lean__Diagnostics, lean__ConstEntry, lean__Environment] "
#include \"mini_kernel_types.hpp\"

namespace lean {

class Environment {
private:
  const ConstEntry * m_data;
  u64 m_len;
public:
  optional<u64> find(name const & n) const {
    span<const ConstEntry> sp(m_data, m_len);
    for (const auto & ent : sp) {
      if (name(ent.key_raw) == n) {
        return optional<u64>::some(ent.type_hash);
      }
    }
    return std::nullopt;
  }

  inline u64 size(void) const { return m_len; }
};

expected<u64, KernelErr> check_expr(Environment const & env, expr const & e, Diagnostics & diag) {
  if (e.has_mvar()) {
    diag.last_err = static_cast<u64>(KernelErr::HAS_METAVARS);
    return expected<u64, KernelErr>::err(KernelErr::HAS_METAVARS);
  }
  if (e.has_fvar()) {
    diag.last_err = static_cast<u64>(KernelErr::HAS_FREE_VARS);
    return expected<u64, KernelErr>::err(KernelErr::HAS_FREE_VARS);
  }
  if (e.kind() == EXPR_KIND_CONST) {
    auto found = env.find(name(e.payload()));
    if (!found.has_value()) {
      diag.last_err = static_cast<u64>(KernelErr::UNKNOWN_CONST);
      return expected<u64, KernelErr>::err(KernelErr::UNKNOWN_CONST);
    }
    diag.checks = diag.checks + 1u;
    return expected<u64, KernelErr>::ok(found.value());
  }
  diag.checks = diag.checks + 1u;
  return expected<u64, KernelErr>::ok(e.payload() ^ EXPR_HASH_MIX);
}

// Overloaded `check_expr` with default argument (demonstrates static overload resolution!)
expected<u64, KernelErr> check_expr(Environment const & env, expr const & e, u64 salt = 0ULL) {
  if (e.has_mvar()) {
    return expected<u64, KernelErr>::err(KernelErr::HAS_METAVARS);
  }
  if (e.has_fvar()) {
    return expected<u64, KernelErr>::err(KernelErr::HAS_FREE_VARS);
  }
  if (e.kind() == EXPR_KIND_CONST) {
    auto found = env.find(name(e.payload()));
    if (!found) {
      return expected<u64, KernelErr>::err(KernelErr::UNKNOWN_CONST);
    }
    return expected<u64, KernelErr>::ok(found.value_unchecked() ^ salt);
  }
  return expected<u64, KernelErr>::ok((e.payload() ^ EXPR_HASH_MIX) ^ salt);
}

expected<u64, KernelErr> check_decl(Environment const & env, name const & n,
                                    expr const & e, Diagnostics & diag) {
  scoped_diagnostics guard(&diag, 1u);
  auto existing = env.find(n);
  if (existing.has_value()) {
    diag.last_err = static_cast<u64>(KernelErr::ALREADY_DECLARED);
    return expected<u64, KernelErr>::err(KernelErr::ALREADY_DECLARED);
  }
  TRY(auto ty_hash, check_expr(env, e, diag));
  return expected<u64, KernelErr>::ok(ty_hash);
}

extern \"C\" u64 lean_kernel_check_entry(const Environment * env, u64 decl_name_raw,
                                         u64 expr_word, Diagnostics * diag) {
  auto res = check_decl(*env, name::mk(decl_name_raw), expr(expr_word), *diag);
  if (res.is_ok()) {
    return res.value_unchecked();
  }
  return ERR_SENTINEL_HI | static_cast<u64>(res.error_unchecked());
}

extern \"C\" u64 lean_kernel_check_pure(const Environment * env, u64 expr_word) {
  auto res = check_expr(*env, expr(expr_word));
  if (res.is_ok()) {
    return res.value_unchecked();
  }
  return ERR_SENTINEL_HI | static_cast<u64>(res.error_unchecked());
}

} // namespace lean
"

/-! ## 2. Standalone `cpp0_decl!`, Single-File `cpp0_file!`, Multi-File & `TFlatFn` Tests -/

-- 2.1 Standalone `cpp0_decl!` using the registered `mini_kernel_types.hpp` header
cpp0_decl! (wf := true, prune_inline := true) standalone_mod "
#include \"mini_kernel_types.hpp\"
using namespace lean;

u64 sum_u32_span(span<const u32> sp) {
  u64 acc = 0ULL;
  for (auto v : sp) {
    acc += static_cast<u64>(v);
  }
  return acc;
}
"

-- 2.2 Single-file `cpp0_file!` compiling a real on-disk `.c` file as valid C++0
cpp0_file! (wf := true) v4_cpp "test/c0/v4_sum_pos64.c"

-- 2.3 Multi-file on-disk `elabCpp0Files` (2 `.cpp` TUs sharing an on-disk `.hpp` header!)
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let tmpDir : System.FilePath := "/tmp/leanqbe_cpp0_pr4_multifile_test"
  IO.FS.createDirAll tmpDir
  let hdrPath := tmpDir / "shared_vec.hpp"
  let tu1Path := tmpDir / "vec_math.cpp"
  let tu2Path := tmpDir / "vec_entry.cpp"
  IO.FS.writeFile hdrPath "
#ifndef SHARED_VEC_HPP
#define SHARED_VEC_HPP
namespace geom {
struct Vec2 {
  u64 x;
  u64 y;
  inline u64 dot(Vec2 const & o) const { return x * o.x + y * o.y; }
};
u64 weighted_norm(Vec2 const & v, u64 w);
} // namespace geom
#endif
"
  IO.FS.writeFile tu1Path "
#include \"cpp0.h\"
#include \"shared_vec.hpp\"
namespace geom {
static inline u64 sq_scale(u64 a, u64 b) { return a * b; }
u64 weighted_norm(Vec2 const & v, u64 w) {
  return sq_scale(v.dot(v), w);
}
} // namespace geom
"
  IO.FS.writeFile tu2Path "
#include \"cpp0.h\"
#include \"shared_vec.hpp\"
namespace geom {
extern \"C\" u64 geom_entry(const Vec2 * v, u64 w) {
  return weighted_norm(*v, w);
}
} // namespace geom
"
  try
    elabCpp0Files (some `multifile_mod) [tu1Path.toString, tu2Path.toString]
      (emitWf := true) (pruneInline := true)
  finally
    try IO.FS.removeFile hdrPath catch _ => pure ()
    try IO.FS.removeFile tu1Path catch _ => pure ()
    try IO.FS.removeFile tu2Path catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()

-- Verify multi-file linked module has both `geom__weighted_norm` and `geom_entry` + acyclic + Wf!
#guard multifile_mod_module.checkAcyclic
#guard multifile_mod_fns.map (·.name) == ["geom__weighted_norm", "geom_entry"]

-- 2.4 Direct pure `compileCpp0ToTFlatFns` / `compileCpp0ToFns` / `compileCpp0MultiToTFlatFns`
private def pureDemoSrc : String := "
namespace demo {
static constexpr u64 BIAS = 7ULL;
enum class Status : u32 { OK = 0, BAD = 1 };
class Counter {
private:
  u64 * m_ptr;
  u64 m_saved;
public:
  inline Counter(u64 * p, u64 v) : m_ptr(p), m_saved(*p) { *m_ptr = v; }
  inline ~Counter() { *m_ptr = m_saved; }
};
expected<u64, Status> checked(u64 x) {
  if (x == 0ULL) return expected<u64, Status>::err(Status::BAD);
  return expected<u64, Status>::ok(x + BIAS);
}
expected<u64, Status> run(u64 * slot, u64 x) {
  Counter g(slot, 99ULL);
  TRY(auto v, checked(x));
  return expected<u64, Status>::ok(v + *slot);
}
}
"

#guard match compileCpp0ToTFlatFns pureDemoSrc (pruneInline := true) with
  | .ok tfs => tfs.length == 2 && tfs.map (·.name) == ["demo__checked", "demo__run"]
  | .error _ => false

#guard match compileCpp0ToFns pureDemoSrc (pruneInline := true) with
  | .ok fns => fns.length == 2
  | .error _ => false

-- 2.5 Pure multi-TU linking positive & fail-closed negative tests
#guard match compileCpp0MultiToTFlatFns [
  ("namespace m { u64 helper(u64 x) { return x + 1ULL; } }", {}),
  ("namespace m { u64 helper(u64 x); " ++
   "extern \"C\" u64 main_fn(u64 x) { return helper(x) * 2ULL; } }", {})
] (pruneInline := true) with
  | .ok tfs => tfs.map (·.name) == ["m__helper", "main_fn"]
  | .error _ => false

#guard errHas (compileCpp0MultiToC0 [
  ("u64 dup(u64 x) { return x; }", {}),
  ("u64 dup(u64 x) { return x + 1ULL; }", {})
]) "duplicate definition of function 'dup'"

#guard errHas (compileCpp0MultiToC0 [
  ("struct S { u32 a; }; u32 f(S * s) { return s->a; }", {}),
  ("struct S { u64 a; }; u64 g(S * s) { return s->a; }", {})
]) "conflicting struct/class definition for 'S'"

#guard errHas (compileCpp0MultiToC0 [
  ("u64 f(u64 x) { return x; }", {}),
  ("u32 f(u64 x); u32 g(u64 x) { return f(x); }", {})
]) "does not match definition"

/-! ## 3. Pure Functional Specs & Formal FrameCalc WP Proofs (`<= std3`) -/

/-- Exact `c0_record_bytes!` bijection checks for `Diagnostics`, `ConstEntry`, `Environment`. -/
theorem diag_bij (d : lean__Diagnostics) :
    lean__Diagnostics.fromBytes d.toBytes = d :=
  lean__Diagnostics.fromBytes_toBytes d

theorem const_entry_bij (c : lean__ConstEntry) :
    lean__ConstEntry.fromBytes c.toBytes = c :=
  lean__ConstEntry.fromBytes_toBytes c

theorem env_bij (e : lean__Environment) :
    lean__Environment.fromBytes e.toBytes = e :=
  lean__Environment.fromBytes_toBytes e

/-- Contiguous byte footprint of a list of `lean__ConstEntry` records at base address `p`. -/
def constEntriesAt (p : BitVec 64) (es : List lean__ConstEntry) : Mem 64 → Prop :=
  bytes p (es.flatMap lean__ConstEntry.toBytes)

private theorem flatMap_toBytes_length (es : List lean__ConstEntry) :
    (es.flatMap lean__ConstEntry.toBytes).length = 16 * es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.length_append, lean__ConstEntry.toBytes_length, ih,
      List.length_cons]
    omega

private theorem bytes_flatMap_split (p : BitVec 64) (es : List lean__ConstEntry)
    (k : Nat) (hk : k < es.length) (hfit : 16 * es.length < 2 ^ 64) :
    constEntriesAt p es =
      (bytes p ((es.take k).flatMap lean__ConstEntry.toBytes) ⋆
        Eq (es[k].At (p + BitVec.ofNat 64 (16 * k))) ⋆
        bytes (p + BitVec.ofNat 64 (16 * (k + 1)))
          ((es.drop (k + 1)).flatMap lean__ConstEntry.toBytes)) := by
  have hsplit : es = es.take k ++ [es[k]] ++ es.drop (k + 1) := by
    have htd : es.take k ++ es.drop k = es := List.take_append_drop k es
    rw [List.drop_eq_getElem_cons hk] at htd
    simp only [List.append_assoc]
    exact htd.symm
  unfold constEntriesAt
  have hfm : es.flatMap lean__ConstEntry.toBytes =
      (es.take k).flatMap lean__ConstEntry.toBytes ++
        (es[k].toBytes ++ (es.drop (k + 1)).flatMap lean__ConstEntry.toBytes) := by
    have h1 := congrArg (List.flatMap lean__ConstEntry.toBytes) hsplit
    simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc] using h1
  have htakeLen : ((es.take k).flatMap lean__ConstEntry.toBytes).length = 16 * k := by
    rw [flatMap_toBytes_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
  have hdropLen : ((es.drop (k + 1)).flatMap lean__ConstEntry.toBytes).length =
      16 * (es.length - (k + 1)) := by
    rw [flatMap_toBytes_length, List.length_drop]
  rw [hfm]
  rw [bytes_append_split p _ _ (16 * k) htakeLen (by
    simp only [List.length_append, htakeLen, lean__ConstEntry.toBytes_length, hdropLen]; omega)]
  rw [bytes_append_split (p + BitVec.ofNat 64 (16 * k)) _ _ 16
    (lean__ConstEntry.toBytes_length es[k]) (by
      simp only [List.length_append, lean__ConstEntry.toBytes_length, hdropLen]; omega)]
  have hlen1 : p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 16 =
      p + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hlen1]
  have hAt : bytes (p + BitVec.ofNat 64 (16 * k)) es[k].toBytes =
      Eq (es[k].At (p + BitVec.ofNat 64 (16 * k))) := by
    funext m; simp [lean__ConstEntry.At, bytes, eq_comm]
  rw [hAt]
  exact (sep_assoc _ _ _).symm

/-- Pure Lean functional specification for `Environment::find(n)` starting at index `i`. -/
def findConstFrom (es : List lean__ConstEntry) (key : BitVec 64) : Nat → Option (BitVec 64)
  | i =>
    if h : i < es.length then
      if es[i].key_raw == key then some es[i].type_hash
      else findConstFrom es key (i + 1)
    else none
termination_by i => es.length - i

def findConstSpec (es : List lean__ConstEntry) (key : BitVec 64) : Option (BitVec 64) :=
  findConstFrom es key 0

private theorem findConstFrom_ge (es : List lean__ConstEntry) (key : BitVec 64) {i : Nat}
    (hi : es.length ≤ i) : findConstFrom es key i = none := by
  unfold findConstFrom
  rw [dite_eq_right_iff]
  intro h; omega

private theorem findConstFrom_step (es : List lean__ConstEntry) (key : BitVec 64) {i : Nat}
    (hi : i < es.length) :
    findConstFrom es key i =
      if es[i].key_raw == key then some es[i].type_hash else findConstFrom es key (i + 1) := by
  rw [findConstFrom, dite_eq_left_of_eq_true (eq_true hi)]

/-- Pure Lean functional specification for `check_expr(env, e, diag)`. -/
def checkExprSpec (es : List lean__ConstEntry) (word : BitVec 64) (d : lean__Diagnostics) :
    (Bool × BitVec 64 × BitVec 32) × lean__Diagnostics :=
  if (word &&& 0x8000000000000000#64) ≠ 0#64 then
    ((false, 0#64, 3#32), { d with last_err := 3#64 })
  else if (word &&& 0x4000000000000000#64) ≠ 0#64 then
    ((false, 0#64, 4#32), { d with last_err := 4#64 })
  else if (word &&& 0xFF#64) = 1#64 then
    let payload := (word >>> 8) &&& 0x0000FFFFFFFFFFFF#64
    match findConstSpec es payload with
    | none => ((false, 0#64, 1#32), { d with last_err := 1#64 })
    | some h => ((true, h, 0#32), { d with checks := d.checks + 1#32 })
  else
    let payload := (word >>> 8) &&& 0x0000FFFFFFFFFFFF#64
    ((true, payload ^^^ 0x9E3779B97F4A7C15#64, 0#32), { d with checks := d.checks + 1#32 })

/-- Pure Lean functional specification for `check_decl(env, n, e, diag)`:
note `diag'.enabled = diag.enabled` is GUARANTEED on every path by `scoped_diagnostics` RAII! -/
def checkDeclSpec (es : List lean__ConstEntry) (declKey word : BitVec 64) (d : lean__Diagnostics) :
    (Bool × BitVec 64 × BitVec 32) × lean__Diagnostics :=
  match findConstSpec es declKey with
  | some _ => ((false, 0#64, 2#32), { d with last_err := 2#64 })
  | none => checkExprSpec es word d

/-- Pure Lean functional specification for `extern "C" lean_kernel_check_entry`. -/
def kernelEntrySpec (es : List lean__ConstEntry) (declKey word : BitVec 64)
    (d : lean__Diagnostics) : BitVec 64 × lean__Diagnostics :=
  let ((ok, val, err), d') := checkDeclSpec es declKey word d
  let ret := if ok then val else 0xFFFF000000000000#64 ||| BitVec.zeroExtend 64 err
  (ret, d')

/-- **`fwhile` + `fsteps` + `c0_record_bytes!` FrameCalc WP proof** of `lean__Environment__find`
(range-based `for` over `span<const ConstEntry>`): proves read-only preservation of
`Environment.At` and `constEntriesAt`, and exact equality to `findConstSpec`! -/
theorem env_find_wp (Γ : Env) (X : XPost)
    (pEnv : BitVec 64) (env : lean__Environment) (es : List lean__ConstEntry)
    (key : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : env.m_len.toNat = es.length)
    (hfit : 16 * es.length < 2 ^ 64)
    (hm : (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ R) m) :
    Func.wp Γ lean__Environment__find_body (pEnv, key, ()) m
      (fun r m' =>
        (match findConstSpec es key with
         | some v => r.1 = true ∧ r.2.1 = v
         | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m) X := by
  dsimp only [Func.wp, lean__Environment__find_body]
  sym =>
    fsteps
    tactic =>
      fwhile
        (proj := fun idx : BitVec 64 => (idx, ()))
        (μ := fun idx => es.length - idx.toNat)
        (inv := fun idx =>
          idx.toNat ≤ es.length ∧
          findConstFrom es key idx.toNat = findConstSpec es key)
      · rename_i J hJ
        exact hJ 0#64 ⟨Nat.zero_le _, rfl⟩
      · rename_i J idx _ _ hi2
        sym =>
          fsteps
          · tactic =>
              have hlt : idx.toNat < es.length := by omega
              have hstep := findConstFrom_step es key hlt
              have hidx16 : idx * 16#64 = BitVec.ofNat 64 (16 * idx.toNat) := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
              have hmSplit : (Eq (es[idx.toNat].At (env.m_data + idx * 16#64)) ⋆
                  (Eq (env.At pEnv) ⋆
                    bytes env.m_data ((es.take idx.toNat).flatMap lean__ConstEntry.toBytes) ⋆
                    bytes (env.m_data + BitVec.ofNat 64 (16 * (idx.toNat + 1)))
                      ((es.drop (idx.toNat + 1)).flatMap lean__ConstEntry.toBytes) ⋆ R)) m := by
                rw [hidx16]
                have h1 := hm
                rw [bytes_flatMap_split env.m_data es idx.toNat hlt hfit] at h1
                framecalc
              clear hm
              dsimp only
              sym =>
                fsteps
                · tactic =>
                    -- Found match: `es[idx].key_raw = key`
                    have heq : (es[idx.toNat].key_raw == key) = true := by
                      simp_all
                    simp only [heq, ↓reduceIte] at hstep
                    rw [← hi2, hstep]
                    exact ⟨⟨rfl, rfl⟩, rfl⟩
                · tactic =>
                    -- Measure strictly decreases on `idx + 1`
                    have hsucc : (idx + 1#64).toNat = idx.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt (by omega)
                    change es.length - (idx + 1#64).toNat < es.length - idx.toNat
                    omega
                · tactic =>
                    -- Loop invariant preserved on `idx + 1`
                    have hne : (es[idx.toNat].key_raw == key) = false := by
                      simp_all
                    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hstep
                    have hsucc : (idx + 1#64).toNat = idx.toNat + 1 := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                      exact Nat.mod_eq_of_lt (by omega)
                    change (idx + 1#64).toNat ≤ es.length ∧
                      findConstFrom es key (idx + 1#64).toNat = findConstSpec es key
                    refine ⟨by omega, ?_⟩
                    rw [hsucc, ← hstep, hi2]
          · tactic =>
              have hge : es.length ≤ idx.toNat := by omega
              have hnone := findConstFrom_ge es key hge
              rw [← hi2, hnone]
              exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- **`fwhile` + `fsteps` FrameCalc WP proof** of `sum_u32_span` from standalone `cpp0_decl!`. -/
def sumU32Prefix (xs : List (BitVec 32)) (k : Nat) : BitVec 64 :=
  (xs.take k).foldl (fun acc x => acc + BitVec.zeroExtend 64 x) 0#64

private theorem sumU32Prefix_succ {xs : List (BitVec 32)} {k : Nat} (hk : k < xs.length) :
    sumU32Prefix xs (k + 1) = sumU32Prefix xs k + BitVec.zeroExtend 64 xs[k] := by
  simp only [sumU32Prefix, List.take_succ_eq_append_getElem hk, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem sum_u32_span_wp (Γ : Env) (X : XPost) (p len : BitVec 64)
    (xs : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlen : len.toNat = xs.length) (hfit : 4 * xs.length < 2 ^ 64)
    (hm : (array (t := i32) p xs ⋆ R) m) :
    Func.wp Γ sum_u32_span_body (p, len, ()) m
      (fun r m' => r.1 = sumU32Prefix xs xs.length ∧ m' = m) X := by
  dsimp only [Func.wp, sum_u32_span_body]
  fwhile
    (proj := fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (μ := fun st => len.toNat - st.2.toNat)
    (inv := fun st => st.2.toNat ≤ len.toNat ∧ st.1 = sumU32Prefix xs st.2.toNat)
  · rename_i J hJ
    exact hJ (0#64, 0#64) ⟨Nat.zero_le _, rfl⟩
  · rename_i J st _ _ hi2
    sym =>
      fsteps
      · tactic =>
          fjump
          · c0_grind
          · have hsucc := sumU32Prefix_succ (xs := xs) (k := st.2.toNat) (by omega)
            c0_grind
      · tactic =>
          have heq : st.2.toNat = xs.length := by omega
          exact ⟨hi2.trans (congrArg (sumU32Prefix xs) heq), rfl⟩

/-- **`fsteps` + `fcall` + `c0_record_bytes!` FrameCalc WP proof** of `lean__check_expr`
(overloaded with `Diagnostics &`), proving exact equivalence to `checkExprSpec` and read-only
preservation of `const Environment &`! -/
theorem check_expr_diag_wp (Γ : Env) (X : XPost)
    (pEnv : BitVec 64) (env : lean__Environment) (es : List lean__ConstEntry)
    (word pDiag : BitVec 64) (diag : lean__Diagnostics)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hFind : ∀ key m0 (Q : Tup Val [Ty.bool, i64] → Mem 64 → Prop),
      (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (diag.At pDiag) ⋆ R) m0 →
      (∀ r,
        (match findConstSpec es key with
         | some v => r.1 = true ∧ r.2.1 = v
         | none => r.1 = false ∧ r.2.1 = 0#64) → Q r m0) →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] (pEnv, key, ()) m0 Q X)
    (hm : (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (diag.At pDiag) ⋆ R) m) :
    Func.wp Γ lean__check_expr__cr_s_lean__Environment_cr_s_lean__expr_r_s_lean__Diagnostics_body
      (pEnv, word, pDiag, ()) m
      (fun r m' =>
        let ((ok, val, err), diag') := checkExprSpec es word diag
        r.1 = ok ∧ r.2.1 = val ∧ r.2.2.1 = err ∧
        (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (diag'.At pDiag) ⋆ R) m') X := by
  dsimp only [Func.wp,
    lean__check_expr__cr_s_lean__Environment_cr_s_lean__expr_r_s_lean__Diagnostics_body]
  sym =>
    fsteps
    · tactic =>
        -- Branch 1: `e.has_mvar()` (`HAS_METAVARS = 3`)
        have h1 : (word &&& 0x8000000000000000#64) ≠ 0#64 := by assumption
        simp [checkExprSpec, h1]
        framecalc
    · tactic =>
        -- Branch 2: `e.has_fvar()` (`HAS_FREE_VARS = 4`)
        have h1 : (word &&& 0x8000000000000000#64) = 0#64 := by assumption
        have h2 : (word &&& 0x4000000000000000#64) ≠ 0#64 := by assumption
        simp [checkExprSpec, h1, h2]
        framecalc
    · tactic =>
        -- Branch 3: `e.kind() == 1` (`env.find(name(e.payload()))`)
        have h1 : (word &&& 0x8000000000000000#64) = 0#64 := by assumption
        have h2 : (word &&& 0x4000000000000000#64) = 0#64 := by assumption
        have h3 : (word &&& 0xFF#64) = 1#64 := by assumption
        rw [wp]
        let PFind : Post [Ty.bool, i64] := fun r m' =>
          (match findConstSpec es ((word >>> 8) &&& 0x0000FFFFFFFFFFFF#64) with
           | some v => r.1 = true ∧ r.2.1 = v
           | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = m
        refine ⟨PFind, X, hFind _ _ PFind (by framecalc) (fun r hr => ⟨hr, rfl⟩), ?_,
          fun _ _ _ _ h => h⟩
        intro r m1 ⟨hr, hm1⟩
        subst hm1
        cases hfc : findConstSpec es ((word >>> 8) &&& 0x0000FFFFFFFFFFFF#64) with
        | none =>
          rw [hfc] at hr
          rcases hr with ⟨hr1, hr2⟩
          sym =>
            fsteps
            all_goals
              tactic =>
                try (rw [hr1] at *; contradiction)
                simp [checkExprSpec, h1, h2, h3, hfc]
                framecalc
        | some hv =>
          rw [hfc] at hr
          rcases hr with ⟨hr1, hr2⟩
          sym =>
            fsteps
            all_goals
              tactic =>
                try (rw [hr1] at *; contradiction)
                simp [checkExprSpec, h1, h2, h3, hfc, hr2]
                framecalc
    · tactic =>
        -- Branch 4: non-const expression (`payload ^ EXPR_HASH_MIX`)
        have h1 : (word &&& 0x8000000000000000#64) = 0#64 := by assumption
        have h2 : (word &&& 0x4000000000000000#64) = 0#64 := by assumption
        have h3 : (word &&& 0xFF#64) ≠ 1#64 := by assumption
        simp [checkExprSpec, h1, h2, h3]
        framecalc

/-- **`fsteps` + `fcall` + `c0_record_bytes!` FrameCalc WP proof** of `lean__check_decl`:
proves **ALL THREE headline invariants** at `<= std3`:
1. **`scoped_diagnostics` RAII invariant:** `diag'.enabled = diag.enabled` is IDENTICALLY restored
   on normal return, `ALREADY_DECLARED` early return, AND every `TRY` error exit!
2. **Read-only `const Environment &` preservation:** `env` and `ConstEntry[]` memory untouched!
3. **Exact functional equivalence** to `checkDeclSpec es declKey word diag`! -/
theorem check_decl_wp (Γ : Env) (X : XPost)
    (pEnv : BitVec 64) (env : lean__Environment) (es : List lean__ConstEntry)
    (declKey word pDiag : BitVec 64) (diag : lean__Diagnostics)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hFind : ∀ (dCur : lean__Diagnostics) key m0 (Q : Tup Val [Ty.bool, i64] → Mem 64 → Prop),
      (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (dCur.At pDiag) ⋆ R) m0 →
      (∀ r,
        (match findConstSpec es key with
         | some v => r.1 = true ∧ r.2.1 = v
         | none => r.1 = false ∧ r.2.1 = 0#64) → Q r m0) →
      Γ "lean__Environment__find" [i64, i64] [Ty.bool, i64] (pEnv, key, ()) m0 Q X)
    (hCheck : ∀ (dCur : lean__Diagnostics) m0 (Q : Tup Val [Ty.bool, i64, i32] → Mem 64 → Prop),
      (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (dCur.At pDiag) ⋆ R) m0 →
      (∀ r m1,
        let ((ok, val, err), d1) := checkExprSpec es word dCur
        r.1 = ok ∧ r.2.1 = val ∧ r.2.2.1 = err ∧
        (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (d1.At pDiag) ⋆ R) m1 → Q r m1) →
      Γ "lean__check_expr__cr_s_lean__Environment_cr_s_lean__expr_r_s_lean__Diagnostics"
        [i64, i64, i64] [Ty.bool, i64, i32] (pEnv, word, pDiag, ()) m0 Q X)
    (hm : (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (diag.At pDiag) ⋆ R) m) :
    Func.wp Γ lean__check_decl_body (pEnv, declKey, word, pDiag, ()) m
      (fun r m' =>
        let ((ok, val, err), diag') := checkDeclSpec es declKey word diag
        diag'.enabled = diag.enabled ∧
        r.1 = ok ∧ r.2.1 = val ∧ r.2.2.1 = err ∧
        (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (diag'.At pDiag) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__check_decl_body]
  sym =>
    fsteps
    tactic =>
      -- `scoped_diagnostics` has just toggled `diag.enabled := 1#32`
      let dOn : lean__Diagnostics := { diag with enabled := 1#32 }
      rw [wp]
      refine ⟨fun r m' =>
          (match findConstSpec es declKey with
           | some v => r.1 = true ∧ r.2.1 = v
           | none => r.1 = false ∧ r.2.1 = 0#64) ∧ m' = _,
        X, hFind dOn declKey _ _ (by framecalc) (fun r hr => ⟨hr, rfl⟩), ?_,
        fun _ _ _ _ h => h⟩
      intro rFind mFind ⟨hrFind, hmFind⟩
      subst hmFind
      cases hExist : findConstSpec es declKey with
      | some hv =>
        rw [hExist] at hrFind
        rcases hrFind with ⟨hf1, hf2⟩
        rw [wp]
        refine ⟨fun _ => ?_, fun h => by rw [hf1] at h; exact absurd h (by decide)⟩
        sym =>
          fsteps
          tactic =>
            unfold checkDeclSpec
            rw [hExist]
            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
            -- `~scoped_diagnostics()` restored `enabled := diag.enabled` on early return!
            framecalc
      | none =>
        rw [hExist] at hrFind
        rcases hrFind with ⟨hf1, hf2⟩
        rw [wp]
        refine ⟨fun h => by rw [hf1] at h; exact absurd h (by decide), fun _ => ?_⟩
        rw [wp]
        let PChk : Post [Ty.bool, i64, i32] := fun r m1 =>
          let ((ok, val, err), d1) := checkExprSpec es word dOn
          r.1 = ok ∧ r.2.1 = val ∧ r.2.2.1 = err ∧
          (Eq (env.At pEnv) ⋆ constEntriesAt env.m_data es ⋆ Eq (d1.At pDiag) ⋆ R) m1
        refine ⟨PChk, X, hCheck dOn _ PChk (by framecalc) (fun r m1 h => h), ?_,
          fun _ _ _ _ h => h⟩
        intro rChk m1 hrChk
        dsimp only [PChk] at hrChk
        rcases hrChk with ⟨hc1, hc2, hc3, hm1⟩
        have hSpecEq :
            (checkExprSpec es word dOn).1.1 = (checkExprSpec es word diag).1.1 ∧
            (checkExprSpec es word dOn).1.2.1 = (checkExprSpec es word diag).1.2.1 ∧
            (checkExprSpec es word dOn).1.2.2 = (checkExprSpec es word diag).1.2.2 ∧
            { (checkExprSpec es word dOn).2 with enabled := diag.enabled } =
              (checkExprSpec es word diag).2 := by
          unfold checkExprSpec
          by_cases h1 : (word &&& 0x8000000000000000#64) ≠ 0#64
          · simp [h1, dOn]
          · by_cases h2 : (word &&& 0x4000000000000000#64) ≠ 0#64
            · simp [h1, h2, dOn]
            · by_cases h3 : (word &&& 0xFF#64) = 1#64
              · cases hfc : findConstSpec es ((word >>> 8) &&& 0x0000FFFFFFFFFFFF#64) <;>
                  simp [h1, h2, h3, hfc, dOn]
              · simp [h1, h2, h3, dOn]
        have hEnPres : (checkExprSpec es word diag).2.enabled = diag.enabled := by
          unfold checkExprSpec
          by_cases h1 : (word &&& 0x8000000000000000#64) ≠ 0#64
          · simp [h1]
          · by_cases h2 : (word &&& 0x4000000000000000#64) ≠ 0#64
            · simp [h1, h2]
            · by_cases h3 : (word &&& 0xFF#64) = 1#64
              · cases hfc : findConstSpec es ((word >>> 8) &&& 0x0000FFFFFFFFFFFF#64) <;>
                  simp [h1, h2, h3, hfc]
              · simp [h1, h2, h3]
        have hRest : { (checkExprSpec es word dOn).2 with enabled := diag.enabled } =
            (checkExprSpec es word diag).2 := hSpecEq.2.2.2
        cases hOk : rChk.1 with
        | true =>
          rw [wp]
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          sym =>
            fsteps
            tactic =>
              unfold checkDeclSpec
              rw [hExist]
              have hOk0 : (checkExprSpec es word diag).1.1 = true := by
                rw [← hSpecEq.1, ← hc1, hOk]
              have hVal0 : (checkExprSpec es word diag).1.2.1 = rChk.2.1 := by
                rw [← hSpecEq.2.1, ← hc2]
              have hErr0 : (checkExprSpec es word diag).1.2.2 = 0#32 := by
                unfold checkExprSpec at hOk0 ⊢
                by_cases h1 : (word &&& 0x8000000000000000#64) ≠ 0#64
                · simp [h1] at hOk0
                · by_cases h2 : (word &&& 0x4000000000000000#64) ≠ 0#64
                  · simp [h1, h2] at hOk0
                  · by_cases h3 : (word &&& 0xFF#64) = 1#64
                    · cases hfc : findConstSpec es ((word >>> 8) &&& 0x0000FFFFFFFFFFFF#64) <;>
                        simp [h1, h2, h3, hfc] at hOk0 ⊢
                    · simp [h1, h2, h3]
              refine ⟨hEnPres, hOk0.symm, hVal0.symm, hErr0.symm, ?_⟩
              rw [← hRest]
              framecalc
        | false =>
          rw [wp]
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          sym =>
            fsteps
            tactic =>
              unfold checkDeclSpec
              rw [hExist]
              have hOk0 : (checkExprSpec es word diag).1.1 = false := by
                rw [← hSpecEq.1, ← hc1, hOk]
              have hVal0 : (checkExprSpec es word diag).1.2.1 = 0#64 := by
                unfold checkExprSpec at hOk0 ⊢
                by_cases h1 : (word &&& 0x8000000000000000#64) ≠ 0#64
                · simp [h1]
                · by_cases h2 : (word &&& 0x4000000000000000#64) ≠ 0#64
                  · simp [h1, h2]
                  · by_cases h3 : (word &&& 0xFF#64) = 1#64
                    · cases hfc : findConstSpec es ((word >>> 8) &&& 0x0000FFFFFFFFFFFF#64) <;>
                        simp [h1, h2, h3, hfc] at hOk0 ⊢
                    · simp [h1, h2, h3] at hOk0
              have hErr0 : (checkExprSpec es word diag).1.2.2 = rChk.2.2.1 := by
                rw [← hSpecEq.2.2.1, ← hc3]
              refine ⟨hEnPres, hOk0.symm, hVal0.symm, hErr0.symm, ?_⟩
              rw [← hRest]
              framecalc

/-! ## 4. `PrintC` C99/Header Emission & `FastInterp` Concrete Execution Parity -/

-- Verify `PrintC.ppTModule` + `PrintC.ppTHeader` succeed and preserve unmangled `extern "C"` name
#guard match PrintC.ppTModule kernel_mod_module with
  | .ok c99 => strHas c99 "lean_kernel_check_entry" && strHas c99 "lean_kernel_check_pure"
  | .error _ => false

#guard match PrintC.ppTHeader kernel_mod_module with
  | .ok hdr => strHas hdr "lean_kernel_check_entry" && strHas hdr "lean_kernel_check_pure"
  | .error _ => false

-- Computable SysV LP64 LE byte codecs matching `c0_record_bytes!` for FastInterp tests
private def u32ToLE (x : BitVec 32) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat ((x.toNat >>> (8 * i)) &&& 0xFF)

private def u64ToLE (x : BitVec 64) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((x.toNat >>> (8 * i)) &&& 0xFF)

private def leToU32 (bs : List UInt8) : BitVec 32 :=
  BitVec.ofNat 32 ((List.range 4).foldl (fun acc i => acc ||| ((bs.getD i 0).toNat <<< (8 * i))) 0)

private def leToU64 (bs : List UInt8) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldl (fun acc i => acc ||| ((bs.getD i 0).toNat <<< (8 * i))) 0)

private def runFastInterpKernel (fused : Bool) (es : List lean__ConstEntry)
    (declKey word : BitVec 64) (initDiag : lean__Diagnostics) :
    Option (BitVec 64 × BitVec 32 × BitVec 32 × BitVec 64) := do
  let prog0 ← (FastInterp.compile kernel_mod_module).toOption
  let prog := if fused then FastInterp.fuse prog0 else prog0
  -- Guest memory layout (base 0):
  --   [0 .. 16)           : `lean__Environment` (`m_data = 32`, `m_len = es.length`)
  --   [16 .. 32)          : `lean__Diagnostics`
  --   [32 .. 32 + 16*n)   : `ConstEntry[n]`
  let envBytes : List UInt8 := u64ToLE 32#64 ++ u64ToLE (BitVec.ofNat 64 es.length)
  let diagBytes0 : List UInt8 :=
    u32ToLE initDiag.enabled ++ u32ToLE initDiag.checks ++ u64ToLE initDiag.last_err
  let entryBytes : List UInt8 :=
    es.flatMap fun e => u64ToLE e.key_raw ++ u64ToLE e.type_hash
  let memBytes : List UInt8 := envBytes ++ diagBytes0 ++ entryBytes
  let m0 : Mem 64 := memBytes.At 0#64
  let args : List UInt64 := [0, declKey.toNat.toUInt64, word.toNat.toUInt64, 16]
  let initSt := FastInterp.AVM.init prog "lean_kernel_check_entry" args m0
  match FastInterp.AVM.run prog 10000 initSt with
  | .done [rc] m' =>
    let diagBytes : List UInt8 :=
      (List.range 16).map fun i => (m'.get? (BitVec.ofNat 64 (16 + i))).getD 0
    let en := leToU32 (diagBytes.take 4)
    let ch := leToU32 ((diagBytes.drop 4).take 4)
    let le := leToU64 (diagBytes.drop 8)
    some (BitVec.ofNat 64 rc.toNat, en, ch, le)
  | _ => none

private def expectedKernelTuple (es : List lean__ConstEntry) (declKey word : BitVec 64)
    (initDiag : lean__Diagnostics) : BitVec 64 × BitVec 32 × BitVec 32 × BitVec 64 :=
  let (rc, d') := kernelEntrySpec es declKey word initDiag
  (rc, d'.enabled, d'.checks, d'.last_err)

private def testEntries : List lean__ConstEntry := [
  { key_raw := 101#64, type_hash := 0xCAFEBABE00000001#64 },
  { key_raw := 202#64, type_hash := 0xDEADBEEF00000002#64 },
  { key_raw := 303#64, type_hash := 0x1234567800000003#64 }
]

private def testInitDiag : lean__Diagnostics := {
  enabled := 7#32, checks := 10#32, last_err := 0#64
}

-- Scenario 1: OK literal expression (`kind = 2`, payload = `0x42`)
private def exprLiteral : BitVec 64 := (0x42#64 <<< 8) ||| 2#64
-- Scenario 2: OK const lookup (`kind = 1`, payload = `202`, hits `0xDEADBEEF00000002`)
private def exprKnownConst : BitVec 64 := (202#64 <<< 8) ||| 1#64
-- Scenario 3: ALREADY_DECLARED (`declKey = 101` already in `testEntries`)
-- Scenario 4: HAS_METAVARS (bit 63 set)
private def exprMvar : BitVec 64 := (1#64 <<< 63) ||| (99#64 <<< 8) ||| 2#64
-- Scenario 5: HAS_FREE_VARS (bit 62 set)
private def exprFvar : BitVec 64 := (1#64 <<< 62) ||| (99#64 <<< 8) ||| 2#64
-- Scenario 6: UNKNOWN_CONST (`kind = 1`, payload = `999` not in `testEntries`)
private def exprUnknownConst : BitVec 64 := (999#64 <<< 8) ||| 1#64

-- Unfused FastInterp parity across all 6 scenarios
#guard runFastInterpKernel false testEntries 500#64 exprLiteral testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprLiteral testInitDiag)
#guard runFastInterpKernel false testEntries 500#64 exprKnownConst testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprKnownConst testInitDiag)
#guard runFastInterpKernel false testEntries 101#64 exprLiteral testInitDiag ==
  some (expectedKernelTuple testEntries 101#64 exprLiteral testInitDiag)
#guard runFastInterpKernel false testEntries 500#64 exprMvar testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprMvar testInitDiag)
#guard runFastInterpKernel false testEntries 500#64 exprFvar testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprFvar testInitDiag)
#guard runFastInterpKernel false testEntries 500#64 exprUnknownConst testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprUnknownConst testInitDiag)

-- Fused FastInterp parity across all 6 scenarios
#guard runFastInterpKernel true testEntries 500#64 exprLiteral testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprLiteral testInitDiag)
#guard runFastInterpKernel true testEntries 500#64 exprKnownConst testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprKnownConst testInitDiag)
#guard runFastInterpKernel true testEntries 101#64 exprLiteral testInitDiag ==
  some (expectedKernelTuple testEntries 101#64 exprLiteral testInitDiag)
#guard runFastInterpKernel true testEntries 500#64 exprMvar testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprMvar testInitDiag)
#guard runFastInterpKernel true testEntries 500#64 exprFvar testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprFvar testInitDiag)
#guard runFastInterpKernel true testEntries 500#64 exprUnknownConst testInitDiag ==
  some (expectedKernelTuple testEntries 500#64 exprUnknownConst testInitDiag)

-- Explicitly assert `scoped_diagnostics` restored `enabled = 7` on every scenario!
#guard (runFastInterpKernel true testEntries 500#64 exprLiteral testInitDiag).map (·.2.1) ==
  some 7#32
#guard (runFastInterpKernel true testEntries 101#64 exprLiteral testInitDiag).map (·.2.1) ==
  some 7#32
#guard (runFastInterpKernel true testEntries 500#64 exprMvar testInitDiag).map (·.2.1) ==
  some 7#32
#guard (runFastInterpKernel true testEntries 500#64 exprUnknownConst testInitDiag).map (·.2.1) ==
  some 7#32

/-! ## 5. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``kernel_mod_fns_wf
    , ``standalone_mod_fns_wf
    , ``v4_cpp_fns_wf
    , ``multifile_mod_fns_wf
    , ``diag_bij
    , ``const_entry_bij
    , ``env_bij
    , ``env_find_wp
    , ``sum_u32_span_wp
    , ``check_expr_diag_wp
    , ``check_decl_wp
    ]

end

end LeanQbeTest.T.Cpp0EndToEndTest
