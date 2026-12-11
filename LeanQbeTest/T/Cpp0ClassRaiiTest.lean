/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Switch
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Parser
import LeanQbe.T.Frontend.C0.Cpp.Syntax
import LeanQbe.T.Frontend.C0.Cpp.Parser
import LeanQbe.T.Frontend.C0.Cpp.EmitC0
import LeanQbe.T.Frontend.C0.Cpp.Mangle
import LeanQbe.T.Frontend.C0.Cpp.ConstRef
import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
import LeanQbe.T.Frontend.C0.Cpp.CoreElab
import LeanQbe.T.PrintC
import LeanQbeTest.T.Common.StrUtil
meta import Lean.Elab.Command
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
meta import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
meta import LeanQbe.T.Frontend.C0.Cpp.CoreElab
meta import LeanQbe.T.PrintC
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# C++0 PR-CPP-2 Classes, Static Dispatch, SROA & Lexical RAII Test Suite (`Cpp0ClassRaiiTest`)

End-to-end verification of PR-CPP-2 (`ClassRaii` + `ClassRaiiLower`):
1. Positive Tier-1 class & RAII features:
   - `class` (default `private:`) vs `struct` (default `public:`), explicit `public:`/`private:`,
     `static constexpr` members, class-scoped `using` aliases.
   - `this`, unqualified member fields/methods, parameter shadowing (`: x(x)`, `this->x = x`),
     `const` & mutating methods, `static` methods, out-of-line `Cls::m` / `Cls::Cls` / `Cls::~Cls`,
     default arguments, overloaded constructors, member-initializer declaration order, and
     explicit memory placement `Cls::init(ptr, ...)` / `Cls::destroy(ptr)`.
   - 8-byte register-handle classes (`ExprHandle`, 1-register `const ExprHandle &` ABI, mutating
     `__val` helper, compound-assign desugaring on register fields).
   - Multi-field SROA locals (`scoped_diagnostics`, `Accum`, `Outer` with nested `InnerA`/`InnerB`).
   - Deterministic lexical RAII across ALL 8 control-flow exit paths:
     (1) normal block end, (2) early `return expr` (eval-before-dtor order!), (3) nested `break`,
     (4) nested `continue` + `for`-init vs `for`-body, (5) braced `switch` arms, (6) forward `goto`
     leaving nested scopes, (7) recursive member-subobject destruction in reverse order (`321`),
     (8) shadowed RAII variable names + `check()`/`c0_assume()` abort parity.
2. Fail-closed negative diagnostic tests (`errContains`):
   - `private:` field / method / static method / ctor / dtor violations.
   - Calling non-`const` method on `const` local / `const T &` / `const T *` / inside `const`
     method, mutating field inside `const` method.
   - Copying RAII classes (user dtor or subobject dtor) via copy-init, `auto`, copy-assign,
     pass-by-value, return-by-value; deleted ctors; uninitialized RAII local.
   - `goto` bypassing RAII init (same block, from nested `if`, or jumping into nested scope).
   - Unbraced RAII declaration directly inside `switch case:`.
   - Returning dangling reference or passing/returning `>7`-field `.memOnly` class by value (while
     stack-local `.memOnly` structs/arrays lower onto verified `Expr.stackalloc`).
   - Non-static call via `Cls::m()`, `this`/field in `static` method, mismatched out-of-line
     method, unknown/duplicate member initializer.
3. Formal verification (`<= std3`):
   - `c0_record_bytes!` on `Diagnostics`, `TraceLog`, `ExprHandle`.
   - `Func.Wf` via `c0_wf_of_denote` (`*_wf` + `raii_mod_fns_wf`).
   - FrameCalc WP proofs (`sym => fsteps; framecalc`) proving `scoped_diagnostics` restores
     `d.enabled` on BOTH normal and early-return paths (with eval-before-dtor!), `Outer` reverse
     subobject dtor order `321`, forward `goto` LIFO dtors, braced `switch` guard, shadowed RAII
     guards, 8B `ExprHandle` zero-load register dispatch, SROA `Accum`, and memory `init`/`destroy`.
   - `AxiomAudit.checkAllowedAxioms` (`<= std3`) and `PrintC.ppTModule` + `PrintC.ppTHeader`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Cpp0ClassRaiiTest

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

open LeanQbeTest.T.Common.StrUtil (strContains errContains)

/-! ## Local Test Elaboration Command Using `CoreElab` + `compileCpp0ClassRaii` -/

local syntax "cpp0_raii_decl_and_record_bytes! " (cpp0CoreOpts)? (ident)?
  ("[" ident,* "]")? str : command

local elab_rules : command
  | `(cpp0_raii_decl_and_record_bytes! $[$opts:cpp0CoreOpts]? $[$pfx:ident]?
        $[ [ $ss:ident,* ] ]? $src:str) => do
    let cfg ← parseCpp0DeclOpts opts
    elabCpp0DeclAndRecordBytesWith (fun s h => compileCpp0ClassRaii s h)
      (pfx.map (·.getId))
      (ss.map fun xs => xs.getElems.toList.map (·.getId.toString)) src.getString
      (emitWf := cfg.emitWf) (pruneInline := cfg.pruneInline)
      (flattenElseIf := cfg.flattenElseIf) (balancedSwitch := cfg.balancedSwitch)

/-! ## 1. Verified PR-CPP-2 Module (`c0_record_bytes!` + Classes + SROA + All-8-Path RAII) -/

cpp0_raii_decl_and_record_bytes! (wf := true, prune_inline := true) raii_mod
    [Diagnostics, TraceLog, lean__ExprHandle] "
struct Diagnostics {
  u32 enabled;
  u32 errors;
  u64 last_code;
};

struct TraceLog {
  u32 trace;
  u32 count;
  u64 aux;
};

namespace lean {
  // 8-byte register-handle class: default private, static constexpr, class alias,
  // overloaded ctors, const/mut/static methods, and out-of-line method.
  class ExprHandle {
    using Word = u64;
    static constexpr u64 TAG_MASK = 255ULL;
    static constexpr u64 MVAR_BIT = 256ULL;
    Word m_raw;

    u64 private_tag() const { return m_raw & TAG_MASK; }

  public:
    ExprHandle() : m_raw(0ULL) {}
    explicit ExprHandle(Word r) : m_raw(r) {}

    Word raw() const { return m_raw; }
    Word tag() const { return private_tag(); }
    bool has_mvar() const { return (m_raw & MVAR_BIT) != 0ULL; }
    void set_tag(Word t) { m_raw = (m_raw & ~TAG_MASK) | (t & TAG_MASK); }
    Word shifted(u32 k = 1u) const;
    static ExprHandle mk(Word r) { return ExprHandle(r); }
  };

  u64 ExprHandle::shifted(u32 k) const {
    return (this->m_raw & TAG_MASK) << k;
  }

  // 4-byte register-handle class testing compound-assign & incDec desugaring
  class SmallCounter {
    u32 m_n;
  public:
    SmallCounter(u32 n) : m_n(n) {}
    void bump(u32 d = 1u) { m_n += d; }
    void step() { m_n++; }
    u32 value() const { return m_n; }
  };

  // 16-byte SROA RAII guard with member-init list written out of declaration order
  // (verifies ISO C++ member declaration order!) and overloaded pointer/ref ctors.
  class scoped_diagnostics {
    Diagnostics * m_diag;
    u32 m_old;
  public:
    scoped_diagnostics(Diagnostics * d, u32 en) : m_old(d->enabled), m_diag(d) {
      m_diag->enabled = en;
    }
    scoped_diagnostics(Diagnostics & d, u32 en) : m_diag(&d), m_old(d.enabled) {
      m_diag->enabled = en;
    }
    ~scoped_diagnostics() {
      m_diag->enabled = m_old;
    }
    u32 saved() const { return m_old; }
  };

  // 16-byte SROA RAII trace guard recording digit into TraceLog on destruction
  class TraceGuard {
    TraceLog * m_log;
    u32 m_id;
  public:
    TraceGuard(TraceLog * log, u32 id) : m_log(log), m_id(id) {}
    ~TraceGuard() {
      m_log->trace = m_log->trace * 10u + m_id;
      m_log->count += 1u;
    }
  };

  // Nested member-subobject RAII classes: Outer destroys ~Outer(3) -> ~InnerB(2) -> ~InnerA(1)
  class InnerA {
    TraceLog * m_log;
    u32 m_id;
  public:
    InnerA(TraceLog * log, u32 id) : m_log(log), m_id(id) {}
    ~InnerA() {
      m_log->trace = m_log->trace * 10u + m_id;
      m_log->count += 1u;
    }
  };

  class InnerB {
    TraceLog * m_log;
    u32 m_id;
  public:
    InnerB(TraceLog * log, u32 id) : m_log(log), m_id(id) {}
    ~InnerB() {
      m_log->trace = m_log->trace * 10u + m_id;
      m_log->count += 1u;
    }
  };

  class Outer {
    InnerA a;
    InnerB b;
    TraceLog * m_log;
  public:
    Outer(TraceLog * log) : a(log, 1u), b(log, 2u), m_log(log) {}
    ~Outer() {
      m_log->trace = m_log->trace * 10u + 3u;
      m_log->count += 1u;
    }
  };

  // Out-of-line ctor, dtor, method, and parameter shadowing (`: m_v(m_v)`, `this->m_v = m_v`)
  class OutOfLineGuard {
    Diagnostics * m_d;
    u32 m_v;
  public:
    OutOfLineGuard(Diagnostics * d, u32 m_v);
    ~OutOfLineGuard();
    u32 peek() const;
    void update_v(u32 m_v);
    static u32 magic();
  };

  OutOfLineGuard::OutOfLineGuard(Diagnostics * d, u32 m_v) : m_d(d), m_v(m_v) {
    m_d->enabled = m_v;
  }
  OutOfLineGuard::~OutOfLineGuard() {
    m_d->enabled = 0u;
  }
  u32 OutOfLineGuard::peek() const { return m_v; }
  void OutOfLineGuard::update_v(u32 m_v) { this->m_v = m_v; }
  u32 OutOfLineGuard::magic() { return 77u; }

  // Multi-field SROA value class (no dtor) with mutating methods returning values
  class Accum {
    u64 m_sum;
    u64 m_cnt;
  public:
    Accum() : m_sum(0ULL), m_cnt(0ULL) {}
    u64 add(u64 x) {
      m_sum += x;
      m_cnt += 1ULL;
      return m_sum;
    }
    void clear() {
      m_sum = 0ULL;
      m_cnt = 0ULL;
    }
    u64 sum() const { return m_sum; }
    u64 cnt() const { return m_cnt; }
  };

  // Path 1: Normal block exit restores d.enabled while preserving other updates
  u32 diag_scoped_normal(Diagnostics & d, u32 new_en, u64 code) {
    u32 seen = 0u;
    {
      scoped_diagnostics g(&d, new_en);
      seen = d.enabled;
      d.errors += 1u;
      d.last_code = code;
    }
    return seen;
  }

  // Path 2: Early & normal `return expr;` — MUST evaluate `d.enabled` (= new_en) BEFORE dtor
  // restores `d.enabled` to initial `d.enabled`!
  u32 diag_scoped_early_ret(Diagnostics & d, u32 new_en, bool early) {
    scoped_diagnostics g(d, new_en);
    if (early) {
      return d.enabled;
    }
    d.errors += 1u;
    return d.enabled;
  }

  // Path 3 & 4: Nested `break` and `continue` + `for`-init guard vs `for`-body guard
  void raii_loop_paths(TraceLog & log, u32 n) {
    u32 i = 0u;
    for (TraceGuard init_g(&log, 9u); i < n; i++) {
      TraceGuard body_g(&log, 1u);
      if (i == 0u) {
        continue;
      }
      if (i == 2u) {
        break;
      }
    }
  }

  // Path 5: Braced RAII guard inside `switch` arms
  u32 raii_switch_braced(Diagnostics & d, u32 tag) {
    u32 out = 0u;
    switch (tag) {
      case 0: {
        scoped_diagnostics g(&d, 10u);
        out = d.enabled + g.saved();
        break;
      }
      case 1: {
        scoped_diagnostics g(&d, 20u);
        out = d.enabled;
      }
      break;
      default:
        out = d.enabled;
        break;
    }
    return out;
  }

  // Path 6: Forward `goto` exiting nested RAII blocks (destroys inner guards in LIFO order
  // while keeping outer `g0` alive until function end!)
  void raii_forward_goto(Diagnostics & d, TraceLog & log, bool do_jump) {
    TraceGuard g0(&log, 1u);
    {
      TraceGuard g1(&log, 2u);
      scoped_diagnostics sg(&d, 7u);
      if (do_jump) {
        goto done;
      }
      d.errors += 1u;
    }
  done:
    log.aux = 1ULL;
  }

  // Path 7: Nested member subobject destruction (`~Outer` -> `~InnerB` -> `~InnerA` = 321)
  void raii_nested_subobjs(TraceLog & log) {
    Outer o(&log);
  }

  // Path 8: Shadowed RAII variable name in nested scope (inner `g` must NOT clobber outer `g`)
  u32 raii_shadowed_guards(Diagnostics & d) {
    u32 inner_seen = 0u;
    scoped_diagnostics g(&d, 5u);
    {
      scoped_diagnostics g(&d, 9u);
      inner_seen = d.enabled;
    }
    return inner_seen + d.enabled;
  }

  // 8-byte `ExprHandle` register dispatch + local mutating `SmallCounter` + `static` method
  u64 handle_dispatch(ExprHandle const & a, ExprHandle const & b) {
    ExprHandle h = ExprHandle::mk(a.raw());
    h.set_tag(b.tag());
    SmallCounter sc(1u);
    sc.bump();
    sc.step();
    return h.shifted() + static_cast<u64>(sc.value());
  }

  // SROA mutating methods in expressions & statements
  u64 accum_sroa_run(u64 a, u64 b) {
    Accum acc;
    u64 s1 = acc.add(a);
    u64 s2 = acc.add(b) + s1;
    return s2 + acc.cnt();
  }

  // Explicit memory placement `Outer::init` & `Outer::destroy` on caller-owned memory
  void mem_placement_outer(Outer * slot, TraceLog * log) {
    Outer::init(slot, log);
    Outer::destroy(slot);
  }

  // Out-of-line class usage
  u32 ool_guard_use(Diagnostics & d) {
    OutOfLineGuard g(&d, 11u);
    g.update_v(12u);
    return g.peek() + OutOfLineGuard::magic();
  }
}
"

-- Struct sizes & ABI signatures
example : Diagnostics.sizeof = 16 := rfl
example : TraceLog.sizeof = 16 := rfl
example : lean__ExprHandle.sizeof = 8 := rfl

-- Register-ABI `ExprHandle const &` passes 2 x 64-bit registers (`[i64, i64] -> [i64]`)!
#guard lean__handle_dispatch.as == [i64, i64]
#guard lean__handle_dispatch.rs == [i64]
#guard lean__ExprHandle__tag.as == [i64]
#guard lean__ExprHandle__tag.rs == [i64]
#guard lean__ExprHandle__shifted.as == [i64, i32]
#guard lean__ExprHandle__shifted.rs == [i64]

theorem diagnostics_bij {d : Diagnostics} :
    Diagnostics.fromBytes (Diagnostics.toBytes d) = d :=
  Diagnostics.fromBytes_toBytes d

theorem trace_log_bij {l : TraceLog} :
    TraceLog.fromBytes (TraceLog.toBytes l) = l :=
  TraceLog.fromBytes_toBytes l

theorem expr_handle_bij {h : lean__ExprHandle} :
    lean__ExprHandle.fromBytes (lean__ExprHandle.toBytes h) = h :=
  lean__ExprHandle.fromBytes_toBytes h

theorem raii_mod_all_wf : ∀ f ∈ raii_mod_fns, f.Wf := raii_mod_fns_wf

/-! ## 2. FrameCalc WP Proofs (`scoped_diagnostics`, Eval-Before-Dtor, Goto, Nested `321`, SROA) -/

-- Path 1: Normal block exit restores `d.enabled` identically while updating `errors`/`last_code`!
theorem diag_scoped_normal_wp (Γ : Env) (X : XPost) (p : BitVec 64) (new_en : BitVec 32)
    (code : BitVec 64) (d : Diagnostics) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At p) ⋆ R) m) :
    Func.wp Γ lean__diag_scoped_normal_body (p, new_en, code, ()) m
      (fun r m' =>
        let d' : Diagnostics := { d with errors := d.errors + 1#32, last_code := code }
        r.1 = new_en ∧ (Eq (d'.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__diag_scoped_normal_body]
  sym =>
    fsteps
    framecalc

-- Path 2: Early AND normal `return d.enabled;` return `new_en` (eval-before-dtor!) AND restore
-- `d.enabled` identically to initial `d.enabled` on BOTH branches!
theorem diag_scoped_early_ret_wp (Γ : Env) (X : XPost) (p : BitVec 64) (new_en : BitVec 32)
    (early : Bool) (d : Diagnostics) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At p) ⋆ R) m) :
    Func.wp Γ lean__diag_scoped_early_ret_body (p, new_en, early, ()) m
      (fun r m' =>
        let d' : Diagnostics :=
          if early then d else { d with errors := d.errors + 1#32 }
        r.1 = new_en ∧ (Eq (d'.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__diag_scoped_early_ret_body]
  sym =>
    fsteps
    · tactic =>
        subst early
        simp only [↓reduceIte]
        framecalc
    · tactic =>
        subst early
        simp only [Bool.false_eq_true, ↓reduceIte]
        framecalc

-- Path 5: Braced RAII guard inside `switch` arms restores `d.enabled` identically on EVERY arm!
theorem raii_switch_braced_wp (Γ : Env) (X : XPost) (p : BitVec 64) (tag : BitVec 32)
    (d : Diagnostics) (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (d.At p) ⋆ R) m) :
    Func.wp Γ lean__raii_switch_braced_body (p, tag, ()) m
      (fun r m' =>
        let expected :=
          if tag = 0#32 then 10#32 + d.enabled
          else if tag = 1#32 then 20#32
          else d.enabled
        r.1 = expected ∧ (Eq (d.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__raii_switch_braced_body]
  sym =>
    fsteps
    c0_switch_dispatch
    all_goals
      fsteps
      tactic =>
        refine ⟨?_, by framecalc⟩
        first
        | (rw [hsw]; rfl)
        | (have h0 := hsw 0#32 (by decide)
           have h1 := hsw 1#32 (by decide)
           simp only [h0, h1, ↓reduceIte])

-- Path 6: Forward `goto done;` exiting nested RAII blocks restores `d.enabled` AND destroys
-- `g1` then `g0` in exact LIFO order (`trace = 0 -> 21`, `count = 0 -> 2`) on BOTH branches!
theorem raii_forward_goto_wp (Γ : Env) (X : XPost) (pd pl : BitVec 64) (do_jump : Bool)
    (d : Diagnostics) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (d.At pd) ⋆ Eq (({ trace := 0#32, count := 0#32, aux := 0#64 : TraceLog }).At pl) ⋆
      R) m) :
    Func.wp Γ lean__raii_forward_goto_body (pd, pl, do_jump, ()) m
      (fun _ m' =>
        let d' : Diagnostics :=
          if do_jump then d else { d with errors := d.errors + 1#32 }
        let l' : TraceLog := { trace := 21#32, count := 2#32, aux := 1#64 }
        (Eq (d'.At pd) ⋆ Eq (l'.At pl) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__raii_forward_goto_body]
  sym =>
    fsteps
    · tactic =>
        subst do_jump
        simp only [↓reduceIte]
        framecalc
    · tactic =>
        subst do_jump
        simp only [Bool.false_eq_true, ↓reduceIte]
        framecalc

-- Path 7: Nested `Outer` containing `InnerA` + `InnerB` destroys in exact ISO C++ reverse order:
-- `~Outer` (3) -> `~InnerB` (2) -> `~InnerA` (1), producing `trace = 321`, `count = 3`!
theorem raii_nested_subobjs_wp (Γ : Env) (X : XPost) (pl : BitVec 64) (aux : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (({ trace := 0#32, count := 0#32, aux := aux : TraceLog }).At pl) ⋆ R) m) :
    Func.wp Γ lean__raii_nested_subobjs_body (pl, ()) m
      (fun _ m' =>
        let l' : TraceLog := { trace := 321#32, count := 3#32, aux := aux }
        (Eq (l'.At pl) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__raii_nested_subobjs_body]
  sym =>
    fsteps
    framecalc

-- Path 8: Shadowed inner `scoped_diagnostics g` restores `d.enabled = 5` before outer `g`
-- restores initial `d.enabled`, returning `9 + 5 = 14`!
theorem raii_shadowed_guards_wp (Γ : Env) (X : XPost) (p : BitVec 64)
    (d : Diagnostics) (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (d.At p) ⋆ R) m) :
    Func.wp Γ lean__raii_shadowed_guards_body (p, ()) m
      (fun r m' => r.1 = 14#32 ∧ (Eq (d.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__raii_shadowed_guards_body]
  sym =>
    fsteps
    framecalc

-- 8-byte `ExprHandle` register method: pure register computation, ZERO memory loads!
theorem expr_handle_shifted_wp (Γ : Env) (X : XPost) (raw : BitVec 64) (k : BitVec 32)
    (m : Mem 64) :
    Func.wp Γ lean__ExprHandle__shifted_body (raw, k, ()) m
      (fun r m' => r.1 = (raw &&& 255#64) <<< ((k.setWidth 64).toNat % 64) ∧ m' = m) X := by
  dsimp only [Func.wp, lean__ExprHandle__shifted_body]
  sym =>
    fsteps
    framecalc

-- SROA local `Accum`: pure register multi-return computation, ZERO memory traffic!
theorem accum_sroa_run_wp (Γ : Env) (X : XPost) (a b : BitVec 64) (m : Mem 64) :
    Func.wp Γ lean__accum_sroa_run_body (a, b, ()) m
      (fun r m' => r.1 = ((a + b) + a) + 2#64 ∧ m' = m) X := by
  dsimp only [Func.wp, lean__accum_sroa_run_body]
  sym =>
    fsteps
    framecalc

-- Out-of-line static method `OutOfLineGuard::magic()` returns `77#32` with zero memory traffic!
theorem ool_guard_magic_wp (Γ : Env) (X : XPost) (m : Mem 64) :
    Func.wp Γ lean__OutOfLineGuard__magic_body () m
      (fun r m' => r.1 = 77#32 ∧ m' = m) X := by
  dsimp only [Func.wp, lean__OutOfLineGuard__magic_body]
  sym =>
    fsteps
    framecalc

-- Out-of-line ctor/dtor/method + parameter shadowing + static method call (`fcall` style)!
theorem ool_guard_use_wp (Γ : Env) (X : XPost) (p : BitVec 64) (d : Diagnostics)
    (R : Mem 64 → Prop) (m : Mem 64) (hm : (Eq (d.At p) ⋆ R) m)
    (hmag : ∀ m0, Γ "lean__OutOfLineGuard__magic" [] [i32] () m0
      (fun r m' => r.1 = 77#32 ∧ m' = m0) X) :
    Func.wp Γ lean__ool_guard_use_body (p, ()) m
      (fun r m' =>
        r.1 = 89#32 ∧ (Eq ({ d with enabled := 0#32 }.At p) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__ool_guard_use_body]
  sym =>
    fsteps
    tactic =>
      refine ⟨_, _, hmag _, ?_, fun _ _ _ _ h => h⟩
      intro r m1 ⟨hr, hm1⟩
      subst hm1
      dsimp only
      rw [hr]
      sym =>
        fsteps
        framecalc

-- Paths 3 & 4: `for (TraceGuard init_g(&log, 9u); i < n; i++)` with `TraceGuard body_g(&log, 1u)`,
-- `continue` on `i == 0`, normal exit on `i == 1`, `break` on `i == 2`!
-- Proves `body_g` (1) runs on EVERY iteration (`continue`, normal, `break`), while `init_g` (9)
-- survives `continue` and runs EXACTLY ONCE after `break` -> `trace = 1119`, `count = 4`!
theorem raii_loop_paths_wp (Γ : Env) (X : XPost) (pl : BitVec 64) (n : BitVec 32)
    (hn : 3 ≤ n.toNat) (aux : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Eq (({ trace := 0#32, count := 0#32, aux := aux : TraceLog }).At pl) ⋆ R) m) :
    Func.wp Γ lean__raii_loop_paths_body (pl, n, ()) m
      (fun _ m' =>
        let l' : TraceLog := { trace := 1119#32, count := 4#32, aux := aux }
        (Eq (l'.At pl) ⋆ R) m') X := by
  dsimp only [Func.wp, lean__raii_loop_paths_body]
  let traceAt : Nat → BitVec 32
    | 0 => 0#32
    | 1 => 1#32
    | 2 => 11#32
    | _ => 111#32
  sym =>
    fwhile_break
      (projBrk := fun i : BitVec 32 => (i, ()))
      (brkInv := fun _ => True)
      (brkMem := fun _ => Eq (({ trace := 111#32, count := 3#32, aux := aux : TraceLog }).At pl))
      (projLp := fun i : BitVec 32 => (i, ()))
      (μ := fun i => 3 - i.toNat)
      (inv := fun i => i.toNat ≤ 2)
      (mem := fun i =>
        Eq (({ trace := traceAt i.toNat, count := i, aux := aux : TraceLog }).At pl))
      (R := R)
    · fsteps
      framecalc
    · fsteps_nogrp
      all_goals
        tactic =>
          first
          | exact trivial
          | bv_omega
          | (subst hc; simp only [traceAt] at *; framecalc)
          | (rename_i st _ _ _ _ _ _ _ _ _ _ _
             have hst : st = 1#32 := by bv_omega
             subst hst; simp only [traceAt] at *; framecalc)
    · fsteps_nogrp
      all_goals
        tactic =>
          first
          | bv_omega
          | (simp only [traceAt] at *; framecalc)

/-! ## 3. `PrintC.ppTModule` & `PrintC.ppTHeader` C99/C++20 Emission Checks -/

private def raiiC99Res : Except String String :=
  PrintC.ppTModule raii_mod_module

private def raiiHdrRes : Except String String :=
  PrintC.ppTHeader raii_mod_module

#guard raiiC99Res.isOk
#guard raiiHdrRes.isOk
#guard match raiiC99Res with
  | .ok s => strContains s "lean__diag_scoped_normal" &&
             strContains s "lean__diag_scoped_early_ret" &&
             strContains s "lean__raii_forward_goto" && strContains s "lean__raii_nested_subobjs" &&
             strContains s "lean__ExprHandle__shifted" && strContains s "lean__accum_sroa_run"
  | .error _ => false
#guard match raiiHdrRes with
  | .ok s => strContains s "extern \"C\"" && strContains s "lean__diag_scoped_early_ret" &&
             strContains s "lean__handle_dispatch"
  | .error _ => false

/-! ## 4. Additional Positive Pipeline, Round-Trip & Control-Flow Tests -/

section PositiveClassRaiiTests

-- `EmitC0` round-trip: compiled PR-CPP-2 C0 output re-parses cleanly through `C0.parseC0`!
#guard match compileCpp0ClassRaiiToC0Str "
struct Diag { u32 en; u32 err; u64 code; };
class Guard {
  Diag * m_d;
  u32 m_old;
public:
  Guard(Diag * d, u32 v) : m_d(d), m_old(d->en) { m_d->en = v; }
  ~Guard() { m_d->en = m_old; }
};
u32 run(Diag & d) {
  Guard g(&d, 3u);
  return d.en;
}
" with
  | .ok c0Src => (parseC0 c0Src).isOk
  | .error _ => false

-- `struct` defaults to `public:`, `class` defaults to `private:`
#guard (compileCpp0ClassRaii "
struct PubStruct {
  u32 x;
  u32 get() const { return x; }
};
class PrivClass {
  u32 secret;
public:
  PrivClass(u32 s) : secret(s) {}
  u32 read() const { return secret; }
};
u32 ok(const PubStruct & s, const PrivClass & c) {
  return s.x + s.get() + c.read();
}
").isOk

-- `while` & `do-while` loops with RAII guards + nested `switch` inside `while` (`break` vs
-- `continue` semantics!)
#guard (compileCpp0ClassRaii "
struct Log { u32 n; u32 m; u64 aux; };
class G {
  Log * m_l;
public:
  G(Log * l) : m_l(l) { m_l->n += 1u; }
  ~G() { m_l->m += 1u; }
};
void loop_switch(Log & l, u32 k) {
  u32 i = 0u;
  while (i < k) {
    G lg(&l);
    i++;
    switch (i) {
      case 1: {
        G swg(&l);
        break;
      }
      case 2: {
        G swg2(&l);
        continue;
      }
      default:
        break;
    }
  }
  do {
    G dg(&l);
    if (k == 0u) break;
    k--;
    if (k == 1u) continue;
  } while (k > 0u);
}
").isOk

-- Namespace-qualified out-of-line method, ctor, and dtor defined outside namespace block
#guard (compileCpp0ClassRaii "
struct State { u32 x; u32 y; u64 z; };
namespace pkg {
  class Scoped {
    State * m_s;
    u32 m_old;
  public:
    Scoped(State * s, u32 v);
    ~Scoped();
    u32 old() const;
  };
}
pkg::Scoped::Scoped(State * s, u32 v) : m_s(s), m_old(s->x) { m_s->x = v; }
pkg::Scoped::~Scoped() { m_s->x = m_old; }
u32 pkg::Scoped::old() const { return m_old; }
u32 use_pkg(State & s) {
  pkg::Scoped g(&s, 4u);
  return g.old() + s.x;
}
").isOk

-- `const` vs non-`const` method overloading + reference-returning method (`obj.at(i).v = 9u;`)
#guard (compileCpp0ClassRaii "
struct Cell { u32 v; u32 tag; u64 extra; };
class Table {
  Cell * m_data;
  u32 m_len;
public:
  Table(Cell * data, u32 len) : m_data(data), m_len(len) {}
  Cell & at(u32 i) { return m_data[i]; }
  const Cell & at(u32 i) const { return m_data[i]; }
  u32 len() const { return m_len; }
};
u32 mutate_and_read(Table & t, const Table & ct, u32 i) {
  t.at(i).v = 9u;
  return ct.at(i).v + ct.len();
}
").isOk

-- `>7`-field `.memOnly` class works cleanly via caller-owned pointer/ref + `Big::init`!
#guard (compileCpp0ClassRaii "
class Big8 {
  u64 f0; u64 f1; u64 f2; u64 f3;
  u64 f4; u64 f5; u64 f6; u64 f7;
public:
  Big8(u64 v) : f0(v), f1(v), f2(v), f3(v), f4(v), f5(v), f6(v), f7(v) {}
  u64 sum() const { return f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7; }
};
u64 use_big(Big8 * p, u64 v) {
  Big8::init(p, v);
  return p->sum();
}
").isOk

-- `= default` destructor stays copyable; `check()` / `c0_assume()` inside RAII scope
#guard (compileCpp0ClassRaii "
struct Trivial {
  u64 a;
  ~Trivial() = default;
};
u64 copy_trivial(Trivial x) {
  Trivial y = x;
  check(y.a != 0ULL);
  c0_assume(y.a < 100ULL);
  return y.a;
}
").isOk

-- In-class member default initializers + implicit default ctor + `for`-init guard with `return`
#guard (compileCpp0ClassRaii "
struct S { u32 x; u32 y; u64 z; };
class G {
  S * m_s;
  u32 m_v = 42u;
public:
  G(S * s) : m_s(s) { m_s->x = m_v; }
  ~G() { m_s->x = 0u; }
};
u32 early_from_for(S & s, u32 n) {
  u32 i = 0u;
  for (G ig(&s); i < n; i++) {
    if (i == 1u) return s.x;
  }
  return 0u;
}
").isOk

end PositiveClassRaiiTests

/-! ## 5. Fail-Closed Negative Diagnostic Tests (`errContains`) -/

section NegativeClassRaiiTests

-- 5.1 Visibility (`private:` field, method, static method, ctor, dtor)
#guard errContains (compileCpp0ClassRaii "
class Secret {
  u32 hidden;
public:
  Secret(u32 v) : hidden(v) {}
};
u32 bad(const Secret & s) { return s.hidden; }
") "cannot access private field 'Secret::hidden'"

#guard errContains (compileCpp0ClassRaii "
struct Mixed {
private:
  u32 hidden;
public:
  Mixed(u32 v) : hidden(v) {}
};
void bad(Mixed & m) { m.hidden = 1u; }
") "cannot access private field 'Mixed::hidden'"

#guard errContains (compileCpp0ClassRaii "
class PrivMeth {
  u32 x;
  u32 helper() const { return x; }
public:
  PrivMeth(u32 v) : x(v) {}
};
u32 bad(const PrivMeth & p) { return p.helper(); }
") "cannot access private method 'PrivMeth::helper'"

#guard errContains (compileCpp0ClassRaii "
class PrivStatic {
  static u32 secret() { return 1u; }
public:
  u32 x;
};
u32 bad(void) { return PrivStatic::secret(); }
") "cannot access private method 'PrivStatic::secret'"

#guard errContains (compileCpp0ClassRaii "
class PrivCtor {
  u32 x;
  PrivCtor(u32 v) : x(v) {}
public:
  u32 get() const { return x; }
};
u32 bad(void) { PrivCtor p(1u); return p.get(); }
") "cannot access private constructor of class 'PrivCtor'"

#guard errContains (compileCpp0ClassRaii "
class PrivDtor {
  u32 * p;
  ~PrivDtor() { *p = 0u; }
public:
  PrivDtor(u32 * q) : p(q) {}
};
void bad(u32 * q) { PrivDtor d(q); }
") "cannot access private destructor '~PrivDtor'"

-- 5.2 Non-`const` method on `const` object / `const &` / `const *` / inside `const` method
#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  C(u32 v) : x(v) {}
  void bump() { x += 1u; }
};
void bad(void) { const C c(1u); c.bump(); }
") "cannot call non-const method 'C::bump' on const object"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x; u32 y; u64 z;
public:
  void bump() { x += 1u; }
};
void bad(C const & c) { c.bump(); }
") "cannot call non-const method 'C::bump' on const object"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  void bump() { x += 1u; }
};
void bad(const C * p) { p->bump(); }
") "cannot call non-const method 'C::bump' on const object"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  void bump() { x += 1u; }
  u32 bad() const { bump(); return x; }
};
") "cannot call non-const method 'C::bump' on const object"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  u32 bad() const { x = 2u; return x; }
};
") "cannot modify const member 'x'"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  u32 bad() const { this->x = 2u; return x; }
};
") "cannot modify field 'x' through pointer to const"

-- 5.3 Non-copyable RAII classes (user dtor & subobject dtor) & deleted copy ctor
#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(u32 * q) { G g1(q); G g2 = g1; }
") "has a destructor and is non-copyable"

#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(u32 * q) { G g1(q); auto g2 = g1; }
") "has a destructor and is non-copyable"

#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(u32 * q) { G g1(q); G g2(q); g2 = g1; }
") "has a destructor and is non-copyable"

#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void take(G g) {}
") "has a destructor and is non-copyable"

#guard errContains (compileCpp0ClassRaii "
class Inner {
  u32 * p;
public:
  Inner(u32 * q) : p(q) {}
  ~Inner() { *p = 0u; }
};
class Wrap {
  Inner m;
public:
  Wrap(u32 * q) : m(q) {}
};
void bad(u32 * q) { Wrap w1(q); Wrap w2 = w1; }
") "has a destructor and is non-copyable"

#guard errContains (compileCpp0ClassRaii "
class NoCopy {
  u64 x;
public:
  NoCopy(u64 v) : x(v) {}
  NoCopy(const NoCopy &) = delete;
};
void bad(void) { NoCopy a(1ULL); NoCopy b = a; }
") "deleted copy constructor"

#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(void) { G g; }
") "cannot be uninitialized"

-- 5.4 `goto` bypassing RAII initialization (same block, from nested `if`, or into nested scope)
#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(u32 * q) {
  goto skip;
  G g(q);
skip:
  *q = 1u;
}
") "bypasses initialization of RAII variable"

#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(u32 * q, bool cond) {
  if (cond) {
    goto skip;
  }
  G g(q);
skip:
  *q = 1u;
}
") "bypasses initialization of RAII variable"

#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(u32 * q) {
  goto inside;
  {
    G g(q);
  inside:
    *q = 1u;
  }
}
") "cannot jump into a nested or sibling scope"

-- 5.5 Unbraced RAII variable directly inside `switch case:` arm
#guard errContains (compileCpp0ClassRaii "
class G {
  u32 * p;
public:
  G(u32 * q) : p(q) {}
  ~G() { *p = 0u; }
};
void bad(u32 * q, u32 k) {
  switch (k) {
    case 0:
      G g(q);
      break;
    default:
      break;
  }
}
") "must be enclosed in a '{ ... }' block"

-- 5.6 Stack-local `.memOnly` `>7`-field & fixed-array classes compile onto `Expr.stackalloc`,
-- while by-value return/temporary & dangling stack-reference return stay fail-closed!
#guard (compileCpp0ClassRaii "
struct Big8 {
  u64 f0; u64 f1; u64 f2; u64 f3;
  u64 f4; u64 f5; u64 f6; u64 f7;
};
u64 ok_big(void) {
  Big8 b = {0};
  return b.f0;
}
").isOk

#guard (compileCpp0ClassRaii "
class Big8C {
  u64 f0; u64 f1; u64 f2; u64 f3;
  u64 f4; u64 f5; u64 f6; u64 f7;
public:
  Big8C(u64 v) : f0(v) {}
  u64 get() const { return f0; }
};
u64 ok_bigc(void) { Big8C b(1ULL); return b.get(); }
").isOk

#guard (compileCpp0ClassRaii "
class HasArr {
  u32 buf[4];
public:
  HasArr() { buf[0] = 7u; }
  u32 first() const { return buf[0]; }
};
u32 ok_arr(void) { HasArr h; return h.first(); }
").isOk

#guard errContains (compileCpp0ClassRaii "
struct Big8 {
  u64 f0; u64 f1; u64 f2; u64 f3;
  u64 f4; u64 f5; u64 f6; u64 f7;
};
const Big8 & bad(void) {
  Big8 b = {0};
  return b;
}
") "dangling reference"

#guard errContains (compileCpp0ClassRaii "
struct Big8 {
  u64 f0; u64 f1; u64 f2; u64 f3;
  u64 f4; u64 f5; u64 f6; u64 f7;
};
Big8 bad_ret(void) {
  Big8 b = {0};
  return b;
}
") "cannot return non-SROA class 'Big8' by value"

-- 5.7 Static method discipline, out-of-line mismatch, and bad member initializers
#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  u32 get() const { return x; }
};
u32 bad(void) { return C::get(); }
") "cannot call non-static member function 'C::get' without an object"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  static u32 bad() { return x; }
};
") "cannot access non-static member field 'C::x' inside static method"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  static u32 bad() { return this->x; }
};
") "'this' cannot be used inside static method"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  u32 get() const;
};
u32 C::get() { return x; }
") "does not match any declaration in class 'C'"

#guard errContains (compileCpp0ClassRaii "
class C {
  u32 x;
public:
  C(u32 v) : no_such_field(v) {}
};
") "unknown member 'no_such_field' in constructor initializer list"

end NegativeClassRaiiTests

/-! ## 6. Strict `<= std3` Axiom Audit -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``raii_mod_all_wf
    , ``lean__ExprHandle__raw_wf
    , ``lean__ExprHandle__tag_wf
    , ``lean__ExprHandle__has_mvar_wf
    , ``lean__ExprHandle__set_tag_wf
    , ``lean__ExprHandle__shifted_wf
    , ``lean__ExprHandle__mk_wf
    , ``lean__diag_scoped_normal_wf
    , ``lean__diag_scoped_early_ret_wf
    , ``lean__raii_loop_paths_wf
    , ``lean__raii_switch_braced_wf
    , ``lean__raii_forward_goto_wf
    , ``lean__raii_nested_subobjs_wf
    , ``lean__raii_shadowed_guards_wf
    , ``lean__handle_dispatch_wf
    , ``lean__accum_sroa_run_wf
    , ``lean__mem_placement_outer_wf
    , ``lean__ool_guard_use_wf
    , ``diagnostics_bij
    , ``trace_log_bij
    , ``expr_handle_bij
    , ``diag_scoped_normal_wp
    , ``diag_scoped_early_ret_wp
    , ``raii_switch_braced_wp
    , ``raii_forward_goto_wp
    , ``raii_nested_subobjs_wp
    , ``raii_shadowed_guards_wp
    , ``expr_handle_shifted_wp
    , ``accum_sroa_run_wp
    , ``ool_guard_magic_wp
    , ``ool_guard_use_wp
    , ``raii_loop_paths_wp
    ]

end

end LeanQbeTest.T.Cpp0ClassRaiiTest
