/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Logic.Rep.RcOwned
import LeanQbe.T.Examples.LeanKernel.Runtime.Cert
import LeanQbe.T.PrintC
import LeanQbe.T.PrintCpp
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
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.PrintCpp
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FlatInterpRo
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.EntryRo
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem

/-!
# Audit R93 C++0 Soundness Regression Suite (`SoundnessR93Cpp0Test`)

Comprehensive 4-way differential parity (`FlatInterp`, unfused & fused `FastInterp.RB64`,
`PrintC` C99 `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, and
`PrintCpp.ppTModule`), multi-TU linking/lowering parity, `Logic/Rep/RcOwned` non-vacuity
proofs, fail-closed compile-time negative guards, and `#assert_std3` axiom audit covering
ALL 28 Audit R93 findings (`P0-1..P0-11`, `P1-5..P1-16`, `P2-9..P2-13`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessR93Cpp0Test

open _root_.Std
open LeanQbe.T
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert

private def strHas (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def isErr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

-- Architecture-isolation guard: generic frontend soundness test imports 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SoundnessR93Cpp0Test leaked arch imports: {arch.toList}"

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
    (args : Tup Val argTys) (m0 : Mem 64) (fuel : Nat := 1200000) :
    IO (Tup Val retTys × Mem 64) :=
  match interpModuleRoFullAuto m fuel fn argTys retTys args m0 (base := 0x1000_0000#64) with
  | .ok res m' => pure (res, m')
  | .ub => throw (IO.userError s!"FlatInterpRo {fn}: ub")
  | .outOfFuel => throw (IO.userError s!"FlatInterpRo {fn}: outOfFuel")
  | .exit f _ _ => throw (IO.userError s!"FlatInterpRo {fn}: exit {f}")

private def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

private def runCmdChecked (exe : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := exe, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{exe} failed (exit {out.exitCode}):\n{out.stderr}\n{out.stdout}")
  pure out.stdout

/-! ## 1. CopySem / MoveSem / ClassRaii / ConstRef Runtime Module (`r93_copy_mod`)

Covers: `P0-1`, `P0-2`, `P0-3`, `P0-4`, `P0-5` (pos), `P0-6` (pos `= delete`),
`P0-7` (pos), `P1-6`, `P1-7`, `P1-11` (pos), `P2-9`.
-/

cpp0_decl! (wf := true, prune_inline := true) r93_copy_mod "
// Shared refcount-tracking handle: `slot[0]` = live count, `slot[1]` = payload.
// Rule-of-Five copyable `.regHandle` RAII class.
class Rc {
private:
  u32 * m_slot;
public:
  inline Rc() : m_slot(nullptr) {}
  inline Rc(u32 * slot) : m_slot(slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  inline Rc(const Rc & o) : m_slot(o.m_slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  inline Rc(Rc && o) : m_slot(o.m_slot) { o.m_slot = nullptr; }
  inline Rc & operator=(const Rc & o) {
    if (this != &o) {
      if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
      m_slot = o.m_slot;
      if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
    }
    return *this;
  }
  inline Rc & operator=(Rc && o) {
    if (this != &o) {
      if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
      m_slot = o.m_slot;
      o.m_slot = nullptr;
    }
    return *this;
  }
  inline ~Rc() {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
  }
  inline u32 val(void) const { return (m_slot != nullptr) ? m_slot[1] : 0u; }
  inline u32 live(void) const { return (m_slot != nullptr) ? m_slot[0] : 0u; }
};

// Rule-of-Three copyable `.regHandle` (no move-ctor, no move-assign).
class Rc3 {
private:
  u32 * m_slot;
public:
  inline Rc3() : m_slot(nullptr) {}
  inline Rc3(u32 * slot) : m_slot(slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  inline Rc3(const Rc3 & o) : m_slot(o.m_slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  inline Rc3 & operator=(const Rc3 & o) {
    if (this != &o) {
      if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
      m_slot = o.m_slot;
      if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
    }
    return *this;
  }
  inline ~Rc3() {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
  }
  inline u32 val(void) const { return (m_slot != nullptr) ? m_slot[1] : 0u; }
};

// [P0-5] Copy-and-swap / local copy + std::move inside `operator=(const RcSwap &)`.
class RcSwap {
private:
  u32 * m_slot;
public:
  inline RcSwap() : m_slot(nullptr) {}
  inline RcSwap(u32 * slot) : m_slot(slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  inline RcSwap(const RcSwap & o) : m_slot(o.m_slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  inline RcSwap(RcSwap && o) : m_slot(o.m_slot) { o.m_slot = nullptr; }
  inline RcSwap & operator=(const RcSwap & o) {
    if (this != &o) {
      RcSwap tmp = o;
      RcSwap moved = std::move(tmp);
      if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
      m_slot = moved.m_slot;
      moved.m_slot = nullptr;
    }
    return *this;
  }
  inline ~RcSwap() {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
  }
  inline u32 val(void) const { return (m_slot != nullptr) ? m_slot[1] : 0u; }
};

// [P0-6 pos & P1-11 pos] Copyable `.regHandle` with deleted `operator=(RcNoAssign)`.
class RcNoAssign {
private:
  u32 * m_slot;
public:
  inline RcNoAssign() : m_slot(nullptr) {}
  inline RcNoAssign(u32 * slot) : m_slot(slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  inline RcNoAssign(const RcNoAssign & o) : m_slot(o.m_slot) {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] + 1u; }
  }
  RcNoAssign & operator=(RcNoAssign) = delete;
  inline ~RcNoAssign() {
    if (m_slot != nullptr) { m_slot[0] = m_slot[0] - 1u; }
  }
  inline u32 val(void) const { return (m_slot != nullptr) ? m_slot[1] : 0u; }
};

static inline Rc make_rc(u32 * slot) { return Rc(slot); }
static inline Rc3 make_rc3(u32 * slot) { return Rc3(slot); }
static inline u32 peek_rc(const Rc & r) { return r.val(); }
static inline u32 take_rc(Rc r) { return r.val() + 1u; }
static inline u32 take_noassign(RcNoAssign r) { return r.val() + 2u; }

// [P0-1] Borrowed copy temps: `peek(Rc(a))`, `Rc(a).val()`, `const Rc &r = Rc(a);`
extern \"C\" u32 test_r93_p0_1_copy_temps(u32 * s0) {
  s0[0] = 0u; s0[1] = 17u;
  u32 acc = 0u;
  {
    Rc a(s0);
    acc = acc + peek_rc(Rc(a));
    if (s0[0] != 1u) { return 101u; }
    acc = acc + Rc(a).val();
    if (s0[0] != 1u) { return 102u; }
    {
      const Rc & r = Rc(a);
      if (s0[0] != 2u) { return 103u; }
      acc = acc + r.val();
    }
    if (s0[0] != 1u) { return 104u; }
  }
  if (s0[0] != 0u) { return 105u; }
  return acc; // 51
}

// [P0-2] Borrowing `other__cpin`: `Rc x(make_rc())`, `take_rc(Rc(make_rc()))`, `a = make_rc()`,
// and member init `: m_h(Rc(make_rc()))` (Rule-of-Five, Rule-of-Three, `.memOnly`, and scalar).
struct P02Wrap {
  Rc m_h;
  inline P02Wrap(u32 * s) : m_h(Rc(make_rc(s))) {}
};

struct P02Wrap3 {
  Rc3 m_h;
  inline P02Wrap3(u32 * s) : m_h(Rc3(make_rc3(s))) {}
};

struct P02ValWrap {
  u32 v;
  inline P02ValWrap(u32 * s) : v(make_rc3(s).val()) {}
};

struct P02MemWrap3 {
  Rc3 m_h;
  u64 pad[2];
  inline P02MemWrap3(u32 * s) : m_h(Rc3(make_rc3(s))) { pad[0] = 0ULL; pad[1] = 0ULL; }
};

extern \"C\" u32 test_r93_p0_2_cpin_borrowing(u32 * s0, u32 * s1) {
  s0[0] = 0u; s0[1] = 10u;
  s1[0] = 0u; s1[1] = 20u;
  u32 acc = 0u;
  {
    Rc x(make_rc(s0));
    if (s0[0] != 1u) { return 201u; }
    acc = acc + x.val();
    acc = acc + take_rc(Rc(make_rc(s0)));
    if (s0[0] != 1u) { return 202u; }
    Rc3 y(s0);
    y = make_rc3(s1);
    if (s0[0] != 1u || s1[0] != 1u) { return 203u; }
    acc = acc + y.val();
    P02Wrap w(s1);
    if (s1[0] != 2u) { return 204u; }
    acc = acc + w.m_h.val();
    P02Wrap3 w3(s1);
    if (s1[0] != 3u) { return 206u; }
    acc = acc + w3.m_h.val();
    P02ValWrap vw(s1);
    if (s1[0] != 3u) { return 207u; }
    acc = acc + vw.v;
    P02MemWrap3 mw(s1);
    if (s1[0] != 4u) { return 208u; }
    acc = acc + mw.m_h.val();
  }
  if (s0[0] != 0u || s1[0] != 0u) { return 205u; }
  return acc; // 10 + 11 + 20 + 20 + 20 + 20 + 20 = 121
}

// [P0-3] Reassign moved-from local via copy-assign (both plain & addr-taken) + Rule-of-Three.
extern \"C\" u32 test_r93_p0_3_copy_assign_revive(u32 * s0, u32 * s1) {
  s0[0] = 0u; s0[1] = 13u;
  s1[0] = 0u; s1[1] = 29u;
  u32 acc = 0u;
  {
    Rc a(s0);
    Rc b = std::move(a);
    Rc c(s1);
    a = c;
    if (s0[0] != 1u || s1[0] != 2u) { return 301u; }
    acc = acc + a.val() + b.val();
    // Addr-taken variant
    Rc d(s0);
    Rc * pd = &d;
    Rc e = std::move(d);
    d = c;
    acc = acc + pd->val() + e.val();
  }
  if (s0[0] != 0u || s1[0] != 0u) { return 302u; }
  return acc; // (29 + 13) + (29 + 13) = 84
}

// [P0-4] `.sroa` field self-assignment `b.h = b.h;` and ref alias `rb.h = b.h;`.
struct BoxSroa {
  Rc h;
  u64 tag;
  inline BoxSroa(u32 * s, u64 t) : h(s), tag(t) {}
};

extern \"C\" u32 test_r93_p0_4_sroa_self_assign(u32 * s0) {
  s0[0] = 0u; s0[1] = 41u;
  u32 acc = 0u;
  {
    BoxSroa b(s0, 7ULL);
    b.h = b.h;
    if (s0[0] != 1u) { return 401u; }
    acc = acc + b.h.val();
    BoxSroa & rb = b;
    rb.h = b.h;
    if (s0[0] != 1u) { return 402u; }
    acc = acc + rb.h.val() + (u32)b.tag;
  }
  if (s0[0] != 0u) { return 403u; }
  return acc; // 41 + 41 + 7 = 89
}

// [P0-5 pos] Local copy + std::move inside `RcSwap::operator=(const RcSwap &)`.
extern \"C\" u32 test_r93_p0_5_copy_in_assign(u32 * s0, u32 * s1) {
  s0[0] = 0u; s0[1] = 11u;
  s1[0] = 0u; s1[1] = 33u;
  u32 acc = 0u;
  {
    RcSwap a(s0);
    RcSwap b(s1);
    a = b;
    if (s0[0] != 0u || s1[0] != 2u) { return 501u; }
    acc = a.val() + b.val();
  }
  if (s0[0] != 0u || s1[0] != 0u) { return 502u; }
  return acc; // 66
}

// [P0-7 pos] `constTables` fn-ptr `kFns[0](a)`, `(&take_rc)(a)`, `(+([](Rc r){...}))(a)`.
typedef u32 (*RcFn)(Rc);
static const RcFn kRcFns[1] = { take_rc };

extern \"C\" u32 test_r93_p0_7_fnptr_copy(u32 * s0) {
  s0[0] = 0u; s0[1] = 15u;
  u32 acc = 0u;
  {
    Rc a(s0);
    acc = acc + kRcFns[0](a);
    if (s0[0] != 1u) { return 701u; }
    acc = acc + (&take_rc)(a);
    if (s0[0] != 1u) { return 702u; }
    acc = acc + (+([](Rc r) -> u32 { return r.val() + 3u; }))(a);
    if (s0[0] != 1u) { return 703u; }
  }
  if (s0[0] != 0u) { return 704u; }
  return acc; // 16 + 16 + 18 = 50
}

// [P1-6] Ctor member-init copy `preI`/`tempsI` ordering with early `return;` and `.sroa` member.
struct PairSroa {
  u64 a;
  u64 b;
  inline PairSroa(u64 x) : a(x), b(x + 1ULL) {}
};

struct InitHolder {
  Rc h;
  PairSroa p;
  u32 v;
  inline InitHolder(u32 cond, const Rc & a, const Rc & b)
      : h((cond != 0u) ? a : b), p(5ULL), v(0u) {
    if (cond != 0u) {
      v = h.val() + 5u;
      return;
    }
    v = h.val() + 10u;
  }
};

extern \"C\" u32 test_r93_p1_6_ctor_init_order(u32 * s0, u32 * s1, u32 cond) {
  s0[0] = 0u; s0[1] = 20u;
  s1[0] = 0u; s1[1] = 30u;
  u32 out = 0u;
  {
    Rc a(s0);
    Rc b(s1);
    InitHolder ih(cond, a, b);
    if (ih.p.a != 5ULL || ih.p.b != 6ULL) { return 604u; }
    out = ih.v;
    if (cond != 0u) {
      if (s0[0] != 2u || s1[0] != 1u) { return 601u; }
    } else {
      if (s0[0] != 1u || s1[0] != 2u) { return 602u; }
    }
  }
  if (s0[0] != 0u || s1[0] != 0u) { return 603u; }
  return out; // 25 if cond != 0, 40 if cond == 0
}

// [P1-7] `const u32 &` promoted by sibling aggregate / optional / tuple mut writer.
struct MutWrap { u32 * p; };

static u32 mutate_wrap(const u32 & r, MutWrap w) {
  *w.p = 77u;
  return r;
}

static u32 mutate_opt(const u32 & r, std::optional<u32 *> op) {
  if (op.has_value()) { *op.value() = 88u; }
  return r;
}

static u32 mutate_exp(const u32 & r, expected<u32 *, u32> ep) {
  if (ep.is_ok()) { *ep.value() = 99u; }
  return r + 3u;
}

extern \"C\" u32 test_r93_p1_7_constref_sibling_alias(void) {
  u32 x = 1u;
  MutWrap w; w.p = &x;
  u32 r1 = mutate_wrap(x, w);
  optional<u32 *> op = optional<u32 *>::some(&x);
  u32 r2 = mutate_opt(x, op);
  expected<u32 *, u32> ep = expected<u32 *, u32>::ok(&x);
  u32 r3 = mutate_exp(x, ep);
  return r1 + r2 + r3; // 77 + 88 + 102 = 267
}

// [P1-11 pos] Copyable `.regHandle` without `operator=` in by-value call & ternary.
extern \"C\" u32 test_r93_p1_11_noassign_copy(u32 * s0, u32 * s1, u32 cond) {
  s0[0] = 0u; s0[1] = 19u;
  s1[0] = 0u; s1[1] = 27u;
  u32 acc = 0u;
  {
    RcNoAssign a(s0);
    RcNoAssign b(s1);
    acc = acc + take_noassign(a);
    RcNoAssign c = (cond != 0u) ? a : b;
    acc = acc + c.val();
  }
  if (s0[0] != 0u || s1[0] != 0u) { return 1101u; }
  return acc; // (19 + 2) + 19 = 40 if cond != 0, 21 + 27 = 48 if cond == 0
}

// [P2-9] Unevaluated `sizeof(take_rc(a))` & `sizeof(c ? a : b)` perform zero copies/dtors.
extern \"C\" u32 test_r93_p2_9_sizeof_uneval(u32 * s0, u32 * s1) {
  s0[0] = 0u; s0[1] = 5u;
  s1[0] = 0u; s1[1] = 9u;
  u64 sz = 0ULL;
  {
    Rc a(s0);
    Rc b(s1);
    sz = sizeof(take_rc(a)) + sizeof((s0[1] > 0u) ? a : b);
    if (s0[0] != 1u || s1[0] != 1u) { return 2901u; }
  }
  if (s0[0] != 0u || s1[0] != 0u) { return 2902u; }
  return (u32)sz; // 4 + 8 = 12
}
"

private def r93CopyMod : LeanQbe.T.Module :=
  { fns := topoSortFns r93_copy_mod_fns.length [] r93_copy_mod_fns
    externs := []
    exits := ["c0_abort"]
    rodata := r93_copy_mod_module.rodata }

#guard r93CopyMod.checkAcyclic == true
#guard (PrintC.ppTModule r93CopyMod).isOk
#guard (PrintC.ppTHeader r93CopyMod).isOk
#guard (PrintCpp.ppTModule r93CopyMod).isOk

/-! ## 2. Templates / Lookup / Constexpr / Overload Runtime Module (`r93_lang_mod`)

Covers: `P0-9`, `P0-10` (pos), `P0-11` (pos), `P1-13`, `P1-14`, `P1-16`,
`P2-11`, `P2-12` (pos), `P2-13` (pos).
-/

cpp0_decl! (wf := true, prune_inline := true) r93_lang_mod "
// [P0-9] Unqualified lookup hiding in BOTH directions.
template<typename T>
static inline u32 p09_outer_tmpl(T x) { return (u32)x + 100u; }

namespace p09_inner_a {
  static inline u32 p09_outer_tmpl(u32 x) { return x + 1u; }
  static inline u32 call_a(u32 x) { return p09_outer_tmpl(x); }
}

static inline u32 p09_outer_conc(u32 x) { return x + 200u; }

namespace p09_inner_b {
  template<typename T>
  static inline u32 p09_outer_conc(T x) { return (u32)x + 2u; }
  static inline u32 call_b(u32 x) { return p09_outer_conc(x); }
}

extern \"C\" u32 test_r93_p0_9_lookup_hiding(void) {
  return p09_inner_a::call_a(10u) + p09_inner_b::call_b(20u); // 11 + 22 = 33
}

// [P0-10 pos] Unsigned `1u << 31` is well-defined in `constexpr` / `static_assert`.
static constexpr u32 kP10HiBit = 1u << 31;
static_assert(kP10HiBit == 2147483648u, \"1u << 31\");

// [P0-11 pos] Scoped enum NTTP disambiguation & `u8`->`u32` NTTP overload skip.
enum class EA : u8 { X = 1 };
enum class EB : u8 { Y = 1 };

template<EA E>
static inline u32 pick_enum(u32 v) { return v + 10u; }
template<EB E>
static inline u32 pick_enum(u32 v) { return v + 20u; }

template<u8 N>
static inline u32 pick_num(u32 v) { return v + (u32)N; }
template<u32 N>
static inline u32 pick_num(u32 v) { return v + N + 1000u; }

extern \"C\" u32 test_r93_p0_11_nttp_typing(void) {
  return pick_enum<EA::X>(1u) + pick_enum<EB::Y>(1u) + pick_num<256>(5u); // 11 + 21 + 1261 = 1293
}

// [P1-13] Inherited base field shadows outer `constexpr` in method/ctor/member-template/lazy.
static constexpr u32 kShadowVal = 999u;

struct P13Base {
  u32 kShadowVal;
  inline P13Base(u32 v) : kShadowVal(v) {}
};

struct P13Derived : public P13Base {
  u32 extra;
  inline P13Derived(u32 v) : P13Base(v), extra(kShadowVal + 1u) {}
  inline u32 get_m(void) const { return kShadowVal; }
  template<u32 K>
  inline u32 get_tmpl(void) const {
    if constexpr (K > 0u) { return kShadowVal + K; }
    else { return 0u; }
  }
};

extern \"C\" u32 test_r93_p1_13_base_shadow_const(void) {
  P13Derived d(40u);
  return d.extra + d.get_m() + d.get_tmpl<3u>(); // 41 + 40 + 43 = 124
}

// [P1-14] Outer `using other::S;` must NOT hijack `namespace inner { struct S {}; }`.
namespace p14_other {
  struct S { u32 a; };
}
using p14_other::S;
namespace p14_inner {
  struct S { u32 b; };
  static inline u32 make_inner(u32 v) {
    S s;
    s.b = v + 5u;
    return s.b;
  }
  static inline u32 make_local_using(u32 v) {
    using p14_other::S;
    S s;
    s.a = v + 3u;
    return s.a;
  }
}

extern \"C\" u32 test_r93_p1_14_using_no_hijack(void) {
  return p14_inner::make_inner(37u) + p14_inner::make_local_using(10u); // 42 + 13 = 55
}

// [P1-16] Global-qualified `::GlobalE` enum inside namespace with local `GlobalE`.
enum class GlobalE : u32 { A = 7u, B = 13u };

namespace p16_ns {
  enum class GlobalE : u32 { A = 100u, B = 200u };
  static inline u32 read_global(void) {
    ::GlobalE g = ::GlobalE::B;
    return (u32)g + (u32)::GlobalE::A;
  }
}

extern \"C\" u32 test_r93_p1_16_global_enum(void) {
  return p16_ns::read_global(); // 13 + 7 = 20
}

// [P2-11] Template lambda param sequential shadowing of outer NTTP.
template<u32 N>
static inline u32 p211_outer(void) {
  auto lam = [](u32 a = N, u32 N = 7u) -> u32 { return a + N; };
  return lam();
}

extern \"C\" u32 test_r93_p2_11_lambda_nttp_shadow(void) {
  return p211_outer<50u>(); // 57
}

// [P2-12 pos] `f(u32 &)` / `f(u32 &&)` vs `f(const u32 &)` unambiguous.
static inline u32 p212_ov(u32 & x) { x = x + 1u; return 10u; }
static inline u32 p212_ov(const u32 & x) { return x + 20u; }
static inline u32 p212_rr(u32 && x) { return x + 30u; }
static inline u32 p212_rr(const u32 & x) { return x + 40u; }

extern \"C\" u32 test_r93_p2_12_ref_overload(void) {
  u32 m = 5u;
  const u32 c = 5u;
  u32 a = p212_ov(m);
  u32 b = p212_ov(c);
  u32 r = p212_rr(1u) + p212_rr(c);
  return a + b + m + r; // 10 + 25 + 6 + (31 + 45) = 117
}

// [P2-13 pos] `if constexpr` in ctor member-inits / fieldDefaults & `rangeFor` nested class.
struct P213Item { u32 v; };

template<bool Flag>
struct P213Cfg {
  u32 x = Flag ? 10u : 20u;
  u32 y;
  inline P213Cfg() : y(Flag ? 3u : 7u) {}
};

extern \"C\" u32 test_r93_p2_13_misc_fixes(void) {
  P213Cfg<true> c1;
  P213Cfg<false> c2;
  P213Item arr[3];
  arr[0].v = 1u; arr[1].v = 2u; arr[2].v = 3u;
  u32 sum = 0u;
  for (const P213Item & it : arr) { sum = sum + it.v; }
  return c1.x + c1.y + c2.x + c2.y + sum; // 10 + 3 + 20 + 7 + 6 = 46
}
"

private def r93LangMod : LeanQbe.T.Module :=
  { fns := topoSortFns r93_lang_mod_fns.length [] r93_lang_mod_fns
    externs := []
    exits := ["c0_abort"]
    rodata := r93_lang_mod_module.rodata }

#guard r93LangMod.checkAcyclic == true
#guard (PrintC.ppTModule r93LangMod).isOk
#guard (PrintC.ppTHeader r93LangMod).isOk
#guard (PrintCpp.ppTModule r93LangMod).isOk

/-! ## 3. Multi-TU Linking & Lowering Tests (`P0-8`, `P1-8`, `P1-9`) -/

private def r93MultiHdr : String := "
#pragma once
typedef u32 (*UnaryFn)(u32);

struct FnBox { UnaryFn f; };

inline u32 hdr_apply(UnaryFn f, u32 x) { return f(x) + 1u; }
inline u32 hdr_addr_taken(u32 x) { return x * 3u; }
static inline u32 hdr_shared_si(u32 x) { return x + 2u; }

struct TripleU32 {
  u32 lo;
  u32 hi;
  u32 tag;
};

struct MultiReg {
  u64 v;
  inline MultiReg(u64 x) : v(x) {}
  TripleU32 split(void) const;
};

struct MultiSroa {
  u32 a;
  u32 b;
  u32 c;
  inline MultiSroa(u32 x, u32 y, u32 z) : a(x), b(y), c(z) {}
  TripleU32 pair_vals(void) const;
  u32 tricky_params(u32 __sp, u32 __wr0, u32 __wp0) const;
};

u32 tu1_apply(UnaryFn f, u32 x);
u32 tu1_apply_box(FnBox b, u32 x);
u32 tu1_run_cb(cpp0::function_ref<u32(u32)> cb, u32 x);
u32 tu1_diff_si(u32 x);
u32 tu1_use_shared_hdr(u32 x);
"

private def r93MultiTu0 : String := "
#include \"r93_multi.hpp\"

static inline u32 tu_priv_si(u32 x) { return x + 10u; }
static u32 tu0_priv_fn(u32 x) { return x + 5u; }
u32 tu0_add1(u32 x) { return x + 1u; }

static const UnaryFn kTu0Table[2] = { &tu0_add1, &tu0_priv_fn };

// [P1-9] TU 0 has `static inline` while TU 1 has external `inline` of `p19_ext_fn`.
static inline u32 p19_ext_fn(u32 x) { return x + 100u; }

extern \"C\" u32 test_r93_p0_8_multi_tu_fnptr_fnref(void) {
  u32 a = tu1_apply(&tu0_add1, 10u);
  u32 b = tu1_apply(&tu0_priv_fn, 10u);
  FnBox bx; bx.f = kTu0Table[1];
  u32 c = tu1_apply_box(bx, 20u);
  u32 d = hdr_apply(&tu0_priv_fn, 3u);
  u32 bias = 7u;
  auto cap = [bias](u32 v) -> u32 { return v + bias; };
  u32 e = tu1_run_cb(cap, 10u);
  u32 f = tu1_run_cb(&tu0_priv_fn, 10u);
  UnaryFn hp = &hdr_addr_taken;
  u32 g = tu1_apply(hp, 4u);
  return a + b + c + d + e + f + g; // 11 + 15 + 25 + 9 + 17 + 15 + 12 = 104
}

extern \"C\" u32 test_r93_p1_8_multi_tu_methods(void) {
  u32 s0 = tu_priv_si(1u) + hdr_shared_si(1u) + tu1_diff_si(1u) + tu1_use_shared_hdr(1u);
  MultiReg mr(30000000001ULL);
  TripleU32 sp = mr.split();
  MultiSroa ms(4u, 6u, 0u);
  TripleU32 pv = ms.pair_vals();
  u32 tp = ms.tricky_params(1u, 2u, 3u);
  u32 p19 = p19_ext_fn(1u);
  return s0 + (sp.lo % 100u) + sp.hi + pv.lo + pv.hi + tp + p19;
}
"

private def r93MultiTu1 : String := "
#include \"r93_multi.hpp\"

static inline u32 tu_priv_si(u32 x) { return x + 20u; }

u32 tu1_apply(UnaryFn f, u32 x) { return f(x); }
u32 tu1_apply_box(FnBox b, u32 x) { return b.f(x); }
u32 tu1_run_cb(cpp0::function_ref<u32(u32)> cb, u32 x) { return cb(x); }
u32 tu1_diff_si(u32 x) { return tu_priv_si(x) + hdr_shared_si(x); }
u32 tu1_use_shared_hdr(u32 x) { return hdr_addr_taken(x) + hdr_apply(&hdr_addr_taken, x); }

TripleU32 MultiReg::split(void) const {
  TripleU32 r;
  r.lo = (u32)(v & 0xFFFFFFFFULL);
  r.hi = (u32)(v >> 32);
  r.tag = 0u;
  return r;
}

TripleU32 MultiSroa::pair_vals(void) const {
  TripleU32 r;
  r.lo = a;
  r.hi = b;
  r.tag = c;
  return r;
}

u32 MultiSroa::tricky_params(u32 __sp, u32 __wr0, u32 __wp0) const {
  return a + b + c + __sp + __wr0 + __wp0;
}

// [P1-9] Alpha-equivalent external `inline` in TU 1 must survive `pruneInline := true`
// with `isStatic == false`.
inline u32 p19_ext_fn(u32 x) { return x + 100u; }
"

private def r93MultiHeaders : Std.HashMap String String :=
  ({} : Std.HashMap String String).insert "r93_multi.hpp" r93MultiHdr

private def r93MultiUnits : List (String × Std.HashMap String String) :=
  [(r93MultiTu0, r93MultiHeaders), (r93MultiTu1, r93MultiHeaders)]

-- Verify [P1-9] linkage preservation on `p19_ext_fn` in merged C0 TU
#guard match compileCpp0MultiToC0 r93MultiUnits with
  | .ok tu =>
    tu.decls.any fun
      | .fnDef fd => fd.name == "p19_ext_fn" && !fd.isStatic
      | _ => false
  | .error _ => false

run_cmd do
  let stamp ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/r93_multitu_elab_{stamp}"
  IO.FS.createDirAll tmpDir
  let hdrPath := tmpDir / "r93_multi.hpp"
  let tu0Path := tmpDir / "tu0.cpp"
  let tu1Path := tmpDir / "tu1.cpp"
  IO.FS.writeFile hdrPath r93MultiHdr
  IO.FS.writeFile tu0Path r93MultiTu0
  IO.FS.writeFile tu1Path r93MultiTu1
  try
    elabCpp0Files (some `r93_multi_mod) [tu0Path.toString, tu1Path.toString]
      (emitWf := true) (pruneInline := true)
  finally
    try IO.FS.removeFile hdrPath catch _ => pure ()
    try IO.FS.removeFile tu0Path catch _ => pure ()
    try IO.FS.removeFile tu1Path catch _ => pure ()
    try IO.FS.removeDir tmpDir catch _ => pure ()

private def r93MultiMod : LeanQbe.T.Module :=
  { fns := topoSortFns r93_multi_mod_fns.length [] r93_multi_mod_fns
    externs := []
    exits := ["c0_abort"]
    rodata := r93_multi_mod_module.rodata }

#guard r93MultiMod.checkAcyclic == true
#guard (PrintC.ppTModule r93MultiMod).isOk
#guard (PrintC.ppTHeader r93MultiMod).isOk
#guard (PrintCpp.ppTModule r93MultiMod).isOk

/-! ## 4. 4-Way Differential Parity Driver (`FlatInterp`, `FastInterp.RB64`, `PrintC` ASan/UBSan) -/

-- Expected value of `test_r93_p1_8_multi_tu_methods`:
-- s0 = (1+10) + (1+2) + ((1+20) + (1+2)) + (3 + (3+1)) = 11 + 3 + 24 + 7 = 45
-- mr(30000000001ULL): 30000000001 = 6 * 2^32 + 4230196225 -> lo % 100 = 25, hi = 6
-- ms(4, 6): p0 = 4, p1 = 6, tp = 4 + 6 + 1 + 2 + 3 = 16
-- p19 = 1 + 100 = 101
-- total = 45 + 25 + 6 + 4 + 6 + 16 + 101 = 203
private def kP18Expected : UInt32 := 203

-- 4.1 `FlatInterp` parity on `r93CopyMod`, `r93LangMod`, and `r93MultiMod`
#eval show IO Unit from do
  let m0 := zeroMemRegion 0#64 2048
  let s0 : BitVec 64 := 64#64
  let s1 : BitVec 64 := 128#64

  let ((r01, ()), m1) ← runFlatOn r93CopyMod "test_r93_p0_1_copy_temps" [i64] [i32] (s0, ()) m0
  assertEqIO r01 51#32 "FlatInterp P0-1"
  let ((r02, ()), m2) ← runFlatOn r93CopyMod "test_r93_p0_2_cpin_borrowing"
    [i64, i64] [i32] (s0, s1, ()) m1
  assertEqIO r02 121#32 "FlatInterp P0-2"
  let ((r03, ()), m3) ← runFlatOn r93CopyMod "test_r93_p0_3_copy_assign_revive"
    [i64, i64] [i32] (s0, s1, ()) m2
  assertEqIO r03 84#32 "FlatInterp P0-3"
  let ((r04, ()), m4) ← runFlatOn r93CopyMod "test_r93_p0_4_sroa_self_assign"
    [i64] [i32] (s0, ()) m3
  assertEqIO r04 89#32 "FlatInterp P0-4"
  let ((r05, ()), m5) ← runFlatOn r93CopyMod "test_r93_p0_5_copy_in_assign"
    [i64, i64] [i32] (s0, s1, ()) m4
  assertEqIO r05 66#32 "FlatInterp P0-5"
  let ((r07, ()), m6) ← runFlatOn r93CopyMod "test_r93_p0_7_fnptr_copy"
    [i64] [i32] (s0, ()) m5
  assertEqIO r07 50#32 "FlatInterp P0-7"
  let ((r16t, ()), m7) ← runFlatOn r93CopyMod "test_r93_p1_6_ctor_init_order"
    [i64, i64, i32] [i32] (s0, s1, 1#32, ()) m6
  assertEqIO r16t 25#32 "FlatInterp P1-6 true"
  let ((r16f, ()), m8) ← runFlatOn r93CopyMod "test_r93_p1_6_ctor_init_order"
    [i64, i64, i32] [i32] (s0, s1, 0#32, ()) m7
  assertEqIO r16f 40#32 "FlatInterp P1-6 false"
  let ((r17, ()), m9) ← runFlatOn r93CopyMod "test_r93_p1_7_constref_sibling_alias"
    [] [i32] () m8
  assertEqIO r17 267#32 "FlatInterp P1-7"
  let ((r111t, ()), m10) ← runFlatOn r93CopyMod "test_r93_p1_11_noassign_copy"
    [i64, i64, i32] [i32] (s0, s1, 1#32, ()) m9
  assertEqIO r111t 40#32 "FlatInterp P1-11 true"
  let ((r111f, ()), m11) ← runFlatOn r93CopyMod "test_r93_p1_11_noassign_copy"
    [i64, i64, i32] [i32] (s0, s1, 0#32, ()) m10
  assertEqIO r111f 48#32 "FlatInterp P1-11 false"
  let ((r29, ()), _) ← runFlatOn r93CopyMod "test_r93_p2_9_sizeof_uneval"
    [i64, i64] [i32] (s0, s1, ()) m11
  assertEqIO r29 12#32 "FlatInterp P2-9"

  -- Lang module
  let ((l09, ()), _) ← runFlatOn r93LangMod "test_r93_p0_9_lookup_hiding" [] [i32] () m0
  assertEqIO l09 33#32 "FlatInterp P0-9"
  let ((l11, ()), _) ← runFlatOn r93LangMod "test_r93_p0_11_nttp_typing" [] [i32] () m0
  assertEqIO l11 1293#32 "FlatInterp P0-11"
  let ((l113, ()), _) ← runFlatOn r93LangMod "test_r93_p1_13_base_shadow_const" [] [i32] () m0
  assertEqIO l113 124#32 "FlatInterp P1-13"
  let ((l114, ()), _) ← runFlatOn r93LangMod "test_r93_p1_14_using_no_hijack" [] [i32] () m0
  assertEqIO l114 55#32 "FlatInterp P1-14"
  let ((l116, ()), _) ← runFlatOn r93LangMod "test_r93_p1_16_global_enum" [] [i32] () m0
  assertEqIO l116 20#32 "FlatInterp P1-16"
  let ((l211, ()), _) ← runFlatOn r93LangMod "test_r93_p2_11_lambda_nttp_shadow" [] [i32] () m0
  assertEqIO l211 57#32 "FlatInterp P2-11"
  let ((l212, ()), _) ← runFlatOn r93LangMod "test_r93_p2_12_ref_overload" [] [i32] () m0
  assertEqIO l212 117#32 "FlatInterp P2-12"
  let ((l213, ()), _) ← runFlatOn r93LangMod "test_r93_p2_13_misc_fixes" [] [i32] () m0
  assertEqIO l213 46#32 "FlatInterp P2-13"

  -- Multi-TU module
  let ((mp08, ()), _) ← runFlatOn r93MultiMod "test_r93_p0_8_multi_tu_fnptr_fnref" [] [i32] () m0
  assertEqIO mp08 104#32 "FlatInterp P0-8 multi-TU"
  let ((mp18, ()), _) ← runFlatOn r93MultiMod "test_r93_p1_8_multi_tu_methods" [] [i32] () m0
  assertEqIO mp18 (BitVec.ofNat 32 kP18Expected.toNat) "FlatInterp P1-8 multi-TU"
  let ((mp19, ()), _) ← runFlatOn r93MultiMod "p19_ext_fn" [i32] [i32] (5#32, ()) m0
  assertEqIO mp19 105#32 "FlatInterp P1-9 external inline"

-- 4.2 Unfused & Fused `FastInterp.RB64` parity on stackalloc-free functions across all 3 modules
private def filterNoStackAllocMod (m : LeanQbe.T.Module) : LeanQbe.T.Module :=
  let kept := m.fns.foldl (fun (acc : List Fn) (f : Fn) =>
    let sigs := acc.map Fn.sig
    if f.noStackAlloc && f.checkCallsOk sigs m.exits then acc ++ [f] else acc) []
  { m with fns := kept }

private def runFastMod (m : LeanQbe.T.Module) (fused : Bool)
    (calls : List (Sym × List UInt64 × UInt32)) : IO Unit := do
  let sub := filterNoStackAllocMod m
  let keptNames := sub.fns.map (·.name)
  let prog ← match FastInterp.RB64.compileModuleRoOpt sub
      0x1000_0000 0x2000_0000 fused fused true with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"RB64 compile failed (fused={fused}): {repr e}")
  let (roBA, _, _) ← match FastInterp.materializeRodataBytes sub 0x1000_0000 with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"materializeRodataBytes: {e}")
  let roMem := roBA.data.toList.At 0x1000_0000#64
  let mut mem := roMem.union (zeroMemRegion 0#64 2048)
  let mut ran := 0
  for (fn, args, exp) in calls do
    if keptNames.contains fn then
      match FastInterp.AVM.run prog 1200000 (FastInterp.AVM.init prog fn args mem) with
      | .done [r] m' =>
        assertEqIO r.toUInt32 exp s!"RB64(fused={fused}) {fn}"
        mem := roMem.union m'
        ran := ran + 1
      | .done _ _ => throw (IO.userError s!"RB64 {fn}: bad arity")
      | .outOfFuel => throw (IO.userError s!"RB64 {fn}: outOfFuel")
      | .trap => throw (IO.userError s!"RB64 {fn}: trap")
  if ran == 0 then
    throw (IO.userError s!"RB64(fused={fused}): expected at least 1 stackalloc-free entry")

private def r93CopyCalls : List (Sym × List UInt64 × UInt32) := [
  ("test_r93_p0_1_copy_temps", [64], 51),
  ("test_r93_p0_2_cpin_borrowing", [64, 128], 121),
  ("test_r93_p0_3_copy_assign_revive", [64, 128], 84),
  ("test_r93_p0_4_sroa_self_assign", [64], 89),
  ("test_r93_p0_5_copy_in_assign", [64, 128], 66),
  ("test_r93_p0_7_fnptr_copy", [64], 50),
  ("test_r93_p1_6_ctor_init_order", [64, 128, 1], 25),
  ("test_r93_p1_6_ctor_init_order", [64, 128, 0], 40),
  ("test_r93_p1_7_constref_sibling_alias", [], 267),
  ("test_r93_p1_11_noassign_copy", [64, 128, 1], 40),
  ("test_r93_p1_11_noassign_copy", [64, 128, 0], 48),
  ("test_r93_p2_9_sizeof_uneval", [64, 128], 12)
]

private def r93LangCalls : List (Sym × List UInt64 × UInt32) := [
  ("test_r93_p0_9_lookup_hiding", [], 33),
  ("test_r93_p0_11_nttp_typing", [], 1293),
  ("test_r93_p1_13_base_shadow_const", [], 124),
  ("test_r93_p1_14_using_no_hijack", [], 55),
  ("test_r93_p1_16_global_enum", [], 20),
  ("test_r93_p2_11_lambda_nttp_shadow", [], 57),
  ("test_r93_p2_12_ref_overload", [], 117),
  ("test_r93_p2_13_misc_fixes", [], 46)
]

private def r93MultiCalls : List (Sym × List UInt64 × UInt32) := [
  ("test_r93_p0_8_multi_tu_fnptr_fnref", [], 104),
  ("test_r93_p1_8_multi_tu_methods", [], kP18Expected),
  ("p19_ext_fn", [5], 105)
]

#eval show IO Unit from do
  for fused in [false, true] do
    runFastMod r93CopyMod fused r93CopyCalls
    runFastMod r93LangMod fused r93LangCalls
    runFastMod r93MultiMod fused r93MultiCalls

-- 4.3 `PrintC` C99 + `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`
private def r93AsanDriver : String :=
  "#include <stdio.h>\n" ++
  "#include <stdint.h>\n" ++
  "#include <string.h>\n" ++
  "#include \"r93_copy.h\"\n" ++
  "#include \"r93_lang.h\"\n" ++
  "#include \"r93_multi.h\"\n\n" ++
  "#define ASSERT(c) do { \\\n" ++
  "  if (!(c)) { fprintf(stderr, \"FAIL line %d: %s\\n\", __LINE__, #c); return 1; } \\\n" ++
  "} while (0)\n\n" ++
  "int main(void) {\n" ++
  "  uint32_t s0[4] = {0}, s1[4] = {0};\n" ++
  "  uint64_t p0 = (uint64_t)(uintptr_t)s0;\n" ++
  "  uint64_t p1 = (uint64_t)(uintptr_t)s1;\n" ++
  "  for (unsigned it = 0u; it < 50u; it++) {\n" ++
  "    ASSERT(test_r93_p0_1_copy_temps(p0) == 51u);\n" ++
  "    ASSERT(test_r93_p0_2_cpin_borrowing(p0, p1) == 121u);\n" ++
  "    ASSERT(test_r93_p0_3_copy_assign_revive(p0, p1) == 84u);\n" ++
  "    ASSERT(test_r93_p0_4_sroa_self_assign(p0) == 89u);\n" ++
  "    ASSERT(test_r93_p0_5_copy_in_assign(p0, p1) == 66u);\n" ++
  "    ASSERT(test_r93_p0_7_fnptr_copy(p0) == 50u);\n" ++
  "    ASSERT(test_r93_p1_6_ctor_init_order(p0, p1, 1u) == 25u);\n" ++
  "    ASSERT(test_r93_p1_6_ctor_init_order(p0, p1, 0u) == 40u);\n" ++
  "    ASSERT(test_r93_p1_7_constref_sibling_alias() == 267u);\n" ++
  "    ASSERT(test_r93_p1_11_noassign_copy(p0, p1, 1u) == 40u);\n" ++
  "    ASSERT(test_r93_p1_11_noassign_copy(p0, p1, 0u) == 48u);\n" ++
  "    ASSERT(test_r93_p2_9_sizeof_uneval(p0, p1) == 12u);\n" ++
  "    ASSERT(test_r93_p0_9_lookup_hiding() == 33u);\n" ++
  "    ASSERT(test_r93_p0_11_nttp_typing() == 1293u);\n" ++
  "    ASSERT(test_r93_p1_13_base_shadow_const() == 124u);\n" ++
  "    ASSERT(test_r93_p1_14_using_no_hijack() == 55u);\n" ++
  "    ASSERT(test_r93_p1_16_global_enum() == 20u);\n" ++
  "    ASSERT(test_r93_p2_11_lambda_nttp_shadow() == 57u);\n" ++
  "    ASSERT(test_r93_p2_12_ref_overload() == 117u);\n" ++
  "    ASSERT(test_r93_p2_13_misc_fixes() == 46u);\n" ++
  "    ASSERT(test_r93_p0_8_multi_tu_fnptr_fnref() == 104u);\n" ++
  "    ASSERT(test_r93_p1_8_multi_tu_methods() == 203u);\n" ++
  "    ASSERT(p19_ext_fn(5u) == 105u);\n" ++
  "  }\n" ++
  "  printf(\"R93_CPP0_ASAN_UBSAN_OK\\n\");\n" ++
  "  return 0;\n" ++
  "}\n"

#eval show IO Unit from do
  let emitPair (m : LeanQbe.T.Module) : IO (String × String) := do
    let c ← match PrintC.ppTModule m with | .ok s => pure s | .error e => throw (IO.userError e)
    let h ← match PrintC.ppTHeader m with | .ok s => pure s | .error e => throw (IO.userError e)
    pure (c, h)
  let (copyC, copyH) ← emitPair r93CopyMod
  let (langC, langH) ← emitPair r93LangMod
  let (multiC, multiH) ← emitPair r93MultiMod
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/cpp0_r93_soundness_ubsan_{stamp}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "r93_copy.h") copyH
    IO.FS.writeFile (dir / "r93_copy.c") copyC
    IO.FS.writeFile (dir / "r93_lang.h") langH
    IO.FS.writeFile (dir / "r93_lang.c") langC
    IO.FS.writeFile (dir / "r93_multi.h") multiH
    IO.FS.writeFile (dir / "r93_multi.c") multiC
    IO.FS.writeFile (dir / "driver.c") r93AsanDriver
    let bin := dir / "r93_asan"
    let _ ← runCmdChecked "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"
       , "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", dir.toString, "-I", "LeanQbe/T/Runtime"
       , (dir / "r93_copy.c").toString, (dir / "r93_lang.c").toString
       , (dir / "r93_multi.c").toString, (dir / "driver.c").toString
       , "-o", bin.toString ]
    let out ← runCmdChecked bin.toString #[]
    if !out.trimAscii.toString.endsWith "R93_CPP0_ASAN_UBSAN_OK" then
      throw (IO.userError s!"unexpected ASan/UBSan output: {out}")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

/-! ## 5. `[P1-5]` `Logic/Rep/RcOwned` Non-Vacuity Proofs (Spatial Gated Lemmas Only) -/

theorem r93_p1_5_scalar_intro {F : Mem 64 → Prop} {m : Mem 64} (hm : F m) :
    (rcObjRefArgPred (1#64, ()) 1#64 ⋆ F) m :=
  rcObjRefArgPred_scalar (p := 1#64) (by decide) hm

theorem r93_p1_5_alloc_intro {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e : RcObjEntry β} {F : Mem 64 → Prop} {m : Mem 64}
    (hp0 : p ≠ 0#64) (hSc : isTaggedScalar p = false) (hExcl : e.hdr.isExcl = true)
    (hm : (RcObjCellAt R p e ⋆ F) m) :
    (RcTrackedCellAt R p e 1 ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m :=
  rcObjRefArgPred_alloc R hp0 hSc hExcl hm

theorem r93_p1_5_persistent_intro {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e : RcObjEntry β} {F : Mem 64 → Prop} {m : Mem 64}
    (hp0 : p ≠ 0#64) (hSc : isTaggedScalar p = false) (hPers : e.hdr.isPersistent = true)
    (hm : (RcObjCellAt R p e ⋆ F) m) :
    (RcObjCellAt R p e ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m :=
  rcObjRefArgPred_persistent R hp0 hSc hPers hm

theorem r93_p1_5_share_dup {β : Type} (R : BytesRep β)
    {p : BitVec 64} {e e' : RcObjEntry β} {issued : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hInc : e'.hdr = e.hdr.incRc) (hNonPers : e.hdr.rc ≠ 0#32)
    (hNoOv : e.hdr.rc.toNat + 1 < 2 ^ 31)
    (hBudget : issued ≤ e.hdr.rc.toNat)
    (hm : (RcTrackedCellAt R p e' issued ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m) :
    (RcTrackedCellAt R p e' (issued + 1) ⋆
      rcObjRefArgPred (p, ()) p ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m :=
  rcObjRefArgPred_share_dup R hInc hNonPers hNoOv hBudget hm

theorem r93_p1_5_single_inc_dec_nonvacuous (v : BitVec 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (RcObjCellAt BytesRep.u64 16#64
      { hdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 }, val := v } ⋆ F) m)
    (X : XPost) :
    let e : RcObjEntry (BitVec 64) :=
      { hdr := { rc := 1#32, csSz := 16#16, other := 0#8, tag := 0#8 }, val := v }
    let H1 := RcObjHeap.empty.insert 16#64 e
    (rcObjRefOwnedRep (singleRcObjHeapInv BytesRep.u64 16#64)).incValSpec (16#64, ()) m
      (fun () m' => (singleRcObjHeapInv BytesRep.u64 16#64 (H1.incAt 16#64) ⋆
        rcObjRefArgPred (16#64, ()) 16#64 ⋆ F) m') X ∧
    (rcObjRefOwnedRep (singleRcObjHeapInv BytesRep.u64 16#64)).decValSpec (16#64, ()) m
      (fun () m' => (singleRcObjHeapInv BytesRep.u64 16#64 RcObjHeap.empty ⋆ F) m') X :=
  ⟨rcObjRefOwnedRep_incValSpec_nonvacuous_alloc BytesRep.u64 16#64 16#16 0#8 0#8 v
      (by decide) (by decide) hm X,
   rcObjRefOwnedRep_decValSpec_nonvacuous_alloc BytesRep.u64 16#64 16#16 0#8 0#8 v
      (by decide) (by decide) hm X⟩

theorem r93_p1_5_rcObjRefOwnedRep_inc_scalar_nonvacuous {β : Type}
    (heapInv : RcObjHeap β → Mem 64 → Prop) (H : RcObjHeap β) (n : BitVec 63)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (heapInv H ⋆ F) m) (X : XPost) :
    let p := mkTaggedScalar n
    (rcObjRefOwnedRep heapInv).incValSpec (p, ()) m
      (fun () m' => (heapInv H ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m') X :=
  rcObjRefOwnedRep_incValSpec_nonvacuous_scalar heapInv H n hm X

theorem r93_p1_5_lkTwoZoneOwnedRep_inc_scalar_nonvacuous
    (rt : BitVec 64) (H_heap : LkHeapMap) (H_persist : LkPersistMap) (n : BitVec 63)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m) (X : XPost) :
    let p := mkTaggedScalar n
    (lkTwoZoneOwnedRep rt H_persist).shareRel H_heap p H_heap ∧
    (lkTwoZoneOwnedRep rt H_persist).dropRel H_heap p H_heap ∧
    Func.wp lkRuntimeCertEnv lk_inc.body (p, ()) m
      (fun () m' => (LkTwoZoneInv rt H_heap H_persist ⋆ rcObjRefArgPred (p, ()) p ⋆ F) m') X := by
  dsimp only
  have hsc : isTaggedScalar (mkTaggedScalar n) = true := isTaggedScalar_mkTaggedScalar n
  refine ⟨(lkTwoZoneOwnedRep_scalar_noop rt H_persist H_heap hsc).1,
    (lkTwoZoneOwnedRep_scalar_noop rt H_persist H_heap hsc).2, ?_⟩
  apply lk_inc_sound
  dsimp only [lkIncSpec]
  rw [ite_eq_left (Or.inr hsc)]
  exact sep_cast (rcObjRefArgPred_scalar hsc hm) (by ac_rfl)

/-! ## 6. Fail-Closed Compile-Time Negative Guards -/

section NegativeGuards

-- [P0-5 neg] Use-after-move inside `operator=(const Rc &)`.
#guard isErr (compileCpp0ToC0 "
class RcUam {
  u32 * p;
public:
  inline RcUam(u32 * x) : p(x) {}
  inline RcUam(const RcUam & o) : p(o.p) {}
  inline RcUam(RcUam && o) : p(o.p) { o.p = nullptr; }
  inline RcUam & operator=(const RcUam & o) {
    RcUam t = o;
    RcUam u = std::move(t);
    p = t.p;
    return *this;
  }
  inline ~RcUam() {}
};
void bad(u32 * s) { RcUam a(s); RcUam b(s); a = b; }
")

-- [P0-6 neg] By-value `operator=(Rc other)` rejected fail-closed.
#guard isErr (compileCpp0ToC0 "
class RcByVal {
  u32 * p;
public:
  inline RcByVal(u32 * x) : p(x) {}
  inline RcByVal(const RcByVal & o) : p(o.p) {}
  inline RcByVal & operator=(RcByVal o) { p = o.p; return *this; }
  inline ~RcByVal() {}
};
")

-- [P0-7 neg] Move-only `UniquePtr<u32>` lvalue passed through `constTables` fn-ptr rejected.
#guard isErr (compileCpp0ToC0 "
u32 consume(UniquePtr<u32> p) { return *p; }
typedef u32 (*UpFn)(UniquePtr<u32>);
static const UpFn kUpFns[1] = { consume };
u32 bad(void * h) {
  UniquePtr<u32> up = MakeUnique<u32>(h, 1u);
  return kUpFns[0](up);
}
")

-- [P0-10 neg] Signed left-shift UB in `static_assert` / `constexpr`.
#guard isErr (compileCpp0ToC0 "static_assert(((-1) << 1) != 0, \"neg shift\");")
#guard isErr (compileCpp0ToC0 "static_assert((1 << 31) != 0, \"i32 sign shift\");")
#guard isErr (compileCpp0ToC0 "static_assert((1LL << 63) != 0LL, \"i64 sign shift\");")

-- [P0-11 neg] Narrowing / sign / enum-mismatch NTTP arguments rejected.
#guard isErr (compileCpp0ToC0 "
template<u8 N> struct Tag { static constexpr u8 v = N; };
u8 bad(void) { return Tag<256>::v; }
")
#guard isErr (compileCpp0ToC0 "
template<u8 N> struct Tag { static constexpr u8 v = N; };
u8 bad(void) { return Tag<-1>::v; }
")
#guard isErr (compileCpp0ToC0 "
template<bool B> struct Flag { static constexpr bool v = B; };
bool bad(void) { return Flag<2>::v; }
")
#guard isErr (compileCpp0ToC0 "
enum class EA : u8 { X = 1 };
enum class EB : u8 { Y = 1 };
template<EA E> struct ETag { static constexpr u8 v = (u8)E; };
u8 bad(void) { return ETag<EB::Y>::v; }
")
#guard isErr (compileCpp0ToC0 "
template<u8 N> u32 arr_len(const u32 (&a)[N]) { return (u32)N; }
u32 bad(void) { u32 big[300]; return arr_len(big); }
")

-- [P1-10 neg] 16B struct with bitfield & 16B struct with user copy-ctor member rejected for ABI16B.
#guard isErr (compileCpp0ToC0 "
struct BF16 { u64 a; u32 b : 16; u32 c : 16; };
u64 take_bf(BF16 x) { return x.a; }
")
#guard isErr (compileCpp0ToC0 "
struct InnerCC {
  u64 v;
  inline InnerCC(const InnerCC & o) : v(o.v) {}
};
struct Outer16 { InnerCC a; u64 b; };
u64 take_o(Outer16 x) { return x.b; }
")

-- [P1-11 neg] Copy-assignment `a = b;` on copyable `.regHandle` without `operator=` rejected.
#guard isErr (compileCpp0ToC0 "
class NoAsgn {
  u32 * p;
public:
  inline NoAsgn(u32 * x) : p(x) {}
  inline NoAsgn(const NoAsgn & o) : p(o.p) {}
  NoAsgn & operator=(const NoAsgn &) = delete;
  inline ~NoAsgn() {}
};
void bad(u32 * s) { NoAsgn a(s); NoAsgn b(s); a = b; }
")

-- [P1-12 neg] fn-ptr & `function_ref` 16B GPR > 6 ceiling rejected.
#guard isErr (compileCpp0ToC0 "
struct P16 { u64 a; u64 b; };
typedef u64 (*TooManyFn)(P16, P16, P16, u64);
u64 bad(TooManyFn f, P16 p) { return f(p, p, p, 1ULL); }
")
#guard isErr (compileCpp0ToC0 "
struct P16 { u64 a; u64 b; };
u64 bad(cpp0::function_ref<u64(P16, P16, P16)> f, P16 p) { return f(p, p, p); }
")

-- [P1-15 neg] Default argument referencing earlier parameter in `constexpr` function rejected.
#guard isErr (compileCpp0ToC0 "
constexpr int f(int a, int b = a) { return a + b; }
static_assert(f(1) == 2, \"bad default\");
")

-- [P2-10 neg] Bare `this` pointer inside `operator=(const Rc &)` rejected fail-closed.
#guard isErr (compileCpp0ToC0 "
class RcThis {
  u32 * p;
public:
  inline RcThis(u32 * x) : p(x) {}
  inline RcThis(const RcThis & o) : p(o.p) {}
  inline RcThis & operator=(const RcThis & o) {
    const RcThis * me = this;
    if (me != &o) { p = o.p; }
    return *this;
  }
  inline ~RcThis() {}
};
void bad(u32 * s) { RcThis a(s); RcThis b(s); a = b; }
")

-- [P2-12 neg] `template<typename T> f(T)` vs `template<typename T> f(const T &)` is ambiguous.
#guard isErr (compileCpp0ToC0 "
template<typename T> u32 amb(T x) { return x + 1u; }
template<typename T> u32 amb(const T & x) { return x + 2u; }
u32 bad(void) { u32 v = 1u; return amb(v); }
")

-- [P2-13 neg] `constexpr` unbraced `if (c) int x = 1; return x;` out-of-scope rejected.
#guard isErr (compileCpp0ToC0 "
constexpr int bad_scope(bool c) {
  if (c) int x = 1;
  return x;
}
static_assert(bad_scope(true) == 1, \"leak\");
")

end NegativeGuards

/-! ## 7. `<= std3` Axiom Audit Gate -/

theorem r93_soundness_wf_std3 :
    (∀ f ∈ r93_copy_mod_fns, f.Wf) ∧
    (∀ f ∈ r93_lang_mod_fns, f.Wf) ∧
    (∀ f ∈ r93_multi_mod_fns, f.Wf) :=
  ⟨r93_copy_mod_fns_wf, r93_lang_mod_fns_wf, r93_multi_mod_fns_wf⟩

#assert_std3 r93_soundness_wf_std3
#assert_std3 r93_p1_5_scalar_intro
#assert_std3 r93_p1_5_alloc_intro
#assert_std3 r93_p1_5_persistent_intro
#assert_std3 r93_p1_5_share_dup
#assert_std3 r93_p1_5_single_inc_dec_nonvacuous
#assert_std3 r93_p1_5_rcObjRefOwnedRep_inc_scalar_nonvacuous
#assert_std3 r93_p1_5_lkTwoZoneOwnedRep_inc_scalar_nonvacuous

end LeanQbeTest.T.SoundnessR93Cpp0Test
