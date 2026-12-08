/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.CompileSoundRec
public import LeanQbe.T.LinkBudgetCore
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Arena
import LeanQbe.T.Frontend.Hare.Surface.Elab
import LeanQbe.T.Frontend.Hare.CompileSound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Frontend.Hare.Surface.Elab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Recursive `.ha` Surface Fixtures & Verified `BudgetEnv.semScc` Specs (`HareRecFixture`)

Arch-free fixture module (`0` X64/Arm64 imports, `<= std3`, `0` sorry, `0` unsafe) elaborating
real self-recursive, mutually recursive, and forward-calling `.ha` programs via `hare_module!`
(Tarjan SCC condensation → `Module.letFn` / `Module.letMutRec` + automatic `ClosedModule.Wf`),
proving their fuel-indexed `ClosedModule.WpRec` specifications, and lifting them through:
- `ClosedModule.toT_rec_ok` (`LinkRec.ModuleRecOk`)
- `ClosedModule.toT_semScc` (`Env.semScc`)
- `ClosedModule.toT_budgetSemScc` (`BudgetEnv.semScc` for dual-arch x86-64 / AArch64 `byteSem`)
- `ClosedModule.toT_ok` (acyclic forward-call verification)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareRecFixture

open LeanQbe.T (Ty Tup TRel Sym Fn BudgetFn BudgetModule)
open LeanQbe.T.Native
open LeanQbe.T.Frontend.Hare
open LeanQbe.T.Frontend.Hare.Surface

-- Arch-isolation guard: fixture module imports 0 X64/Arm64 modules
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "HareRecFixture leaked arch imports: {arch.toList}"

/-! ## 1. Pure Mathematical Reference Functions & Shared Native ABI -/

@[expose] public section

/-- 64-bit wrapping factorial reference. -/
def factBV : Nat → BitVec 64
  | 0 => 1#64
  | n + 1 => BitVec.ofNat 64 (n + 1) * factBV n

/-- Parity reference returning `1#64` for even and `0#64` for odd. -/
def evenU64 : Nat → BitVec 64
  | 0 => 1#64
  | n + 1 => if evenU64 n == 1#64 then 0#64 else 1#64

/-- Odd parity reference returning `1#64` for odd and `0#64` for even. -/
def oddU64 (n : Nat) : BitVec 64 :=
  if evenU64 n == 1#64 then 0#64 else 1#64

/-- Shared 1-argument immediate `u64 → u64` native ABI for dual-arch `byteSem` verification. -/
def u64Abi1 (n : UInt64) : NativeAbi :=
  NativeAbi.ofArgs #[.imm n]

/-- Domain predicate admitting empty input array `#[]` for 1-arg immediate `u64` calls. -/
def u64Dom1 (n : UInt64) : NativeDom := nativeArenaDom (u64Abi1 n) 0

theorem u64Abi1_wellFormed (n : UInt64) : (u64Abi1 n).wellFormed 0 = true := rfl
theorem u64Abi1_scratchWellFormed (n : UInt64) :
    (u64Abi1 n).scratchWellFormed = true := rfl
theorem u64Dom1_empty (n : UInt64) : u64Dom1 n #[] = true := rfl
theorem u64Abi1_wellFormed_of_dom (n : UInt64) {ins : NativeInputs}
    (hdom : u64Dom1 n ins = true) : (u64Abi1 n).wellFormed ins.size = true := by
  unfold u64Dom1 nativeArenaDom at hdom
  exact NativeAbi.wellFormed_of_guardDom hdom

end

/-! ## 2. Six Real `.ha` Modules Elaborated via `hare_module!` (Tarjan SCCs) -/

-- 1. Self-recursive factorial (`letMutRec` 1-fn SCC)
hare_module! surfFactMod "
  export fn fact(n: u64) u64 = {
    if (n == 0u64) {
      return 1u64;
    };
    return n * fact(n - 1u64);
  };
"

-- 2. Pure 2-fn mutually recursive parity (`letMutRec` 2-fn SCC)
hare_module! surfEvenOddMod "
  export fn is_even(n: u64) u64 = {
    if (n == 0u64) {
      return 1u64;
    };
    return is_odd(n - 1u64);
  };

  export fn is_odd(n: u64) u64 = {
    if (n == 0u64) {
      return 0u64;
    };
    return is_even(n - 1u64);
  };
"

-- 3. Mutually recursive SCC calling forward-declared helper `dec1` (Tarjan callee-first order)
hare_module! surfMutFwdHelperMod "
  export fn even_h(n: u64) u64 = {
    if (n == 0u64) {
      return 1u64;
    };
    return odd_h(dec1(n));
  };

  export fn odd_h(n: u64) u64 = {
    if (n == 0u64) {
      return 0u64;
    };
    return even_h(dec1(n));
  };

  fn dec1(n: u64) u64 = {
    return n - 1u64;
  };
"

-- 4. Branching 2-call self-recursive Fibonacci (`fib(n-1) + fib(n-2)`)
hare_module! surfFibMod "
  export fn fib(n: u64) u64 = {
    if (n <= 1u64) {
      return n;
    };
    return fib(n - 1u64) + fib(n - 2u64);
  };
"

-- 5. Mutually recursive `ping`/`pong` with LIFO `defer` + `assert` abort, plus `HF-01`
--    self-recursive `never` function `rec_die` with `defer` + `abort()`
hare_module! surfMutDeferAbortMod "
  fn log_digit(p: *u64, d: u64) void = {
    *p = *p * 10u64 + d;
  };

  export fn ping(p: *u64, n: u64, limit: u64) u64 = {
    defer log_digit(p, 1u64);
    assert(n <= limit, \"limit\");
    if (n == 0u64) {
      return 0u64;
    };
    return pong(p, n - 1u64, limit) + 1u64;
  };

  export fn pong(p: *u64, n: u64, limit: u64) u64 = {
    defer log_digit(p, 2u64);
    assert(n <= limit, \"limit\");
    if (n == 0u64) {
      return 0u64;
    };
    return ping(p, n - 1u64, limit) + 1u64;
  };

  export fn rec_die(p: *u64, n: u64) never = {
    defer log_digit(p, 1u64);
    if (n == 0u64) {
      abort();
    };
    rec_die(p, n - 1u64);
  };
"

-- 6. Forward non-recursive call (Tarjan emits only `Module.letFn`, stays acyclic!)
hare_module! surfFwdAcycMod "
  export fn fwd_entry(x: u64) u64 = {
    return add_thirty_two(x);
  };

  fn add_thirty_two(y: u64) u64 = {
    return y + 32u64;
  };
"

/-! ## 3. Compiled `LeanQbe.T.Module`s & Stack-Budgeted `BudgetModule`s -/

@[expose] public section

def surfFactT : LeanQbe.T.Module := surfFactMod.toT
def surfEvenOddT : LeanQbe.T.Module := surfEvenOddMod.toT
def surfMutFwdHelperT : LeanQbe.T.Module := surfMutFwdHelperMod.toT
def surfFibT : LeanQbe.T.Module := surfFibMod.toT
def surfMutDeferAbortT : LeanQbe.T.Module := surfMutDeferAbortMod.toT
def surfFwdAcycT : LeanQbe.T.Module := surfFwdAcycMod.toT

/-- Stack-budgeted module for `surfFactMod` (stripped unused `"hare_abort"` exit, conservative
shared bound `64` B/frame for both x86-64 and AArch64). -/
def surfFactBudgetMod : BudgetModule :=
  { fns := surfFactT.fns.map (fun fn => { toFn := fn, maxFrame := 64, minEntry := 64 })
    externs := []
    exits := [] }

/-- Stack-budgeted module for mutually recursive `surfEvenOddMod` (`is_even`/`is_odd`, stripped
unused `"hare_abort"` exit, conservative shared bound `64` B/frame). -/
def surfEvenOddBudgetMod : BudgetModule :=
  { fns := surfEvenOddT.fns.map (fun fn => { toFn := fn, maxFrame := 64, minEntry := 64 })
    externs := []
    exits := [] }

def factRecSpec : RecFnSpec [.u64] .u64 :=
  fun k (n, ()) m Q _ => n.toNat ≤ k ∧ Q (factBV n.toNat) m

def evenRecSpec : RecFnSpec [.u64] .u64 :=
  fun k (n, ()) m Q _ => n.toNat ≤ k ∧ Q (evenU64 n.toNat) m

def oddRecSpec : RecFnSpec [.u64] .u64 :=
  fun k (n, ()) m Q _ => n.toNat ≤ k ∧ Q (oddU64 n.toNat) m

def fwdAcycSpec : FnSpec [.u64] .u64 :=
  fun (x, ()) m Q _ => Q (x + 32#64) m

end

/-! ## 4. Verified Recursive & Acyclic Specifications (`<= std3`) -/

private theorem evenU64_eq_0_or_1 : ∀ k : Nat, evenU64 k = 0#64 ∨ evenU64 k = 1#64
  | 0 => Or.inr rfl
  | k + 1 => by
      rcases evenU64_eq_0_or_1 k with h | h <;> simp [evenU64, h]

private theorem bv64_sub1_toNat {n : BitVec 64} (hne : (n == 0#64) = false) :
    0 < n.toNat ∧ (n - 1#64).toNat = n.toNat - 1 := by
  have hpos : 0 < n.toNat := by
    have hneq : n ≠ 0#64 := of_decide_eq_false hne
    have hne0 : n.toNat ≠ 0 := fun h => hneq (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  refine ⟨hpos, ?_⟩
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]

public theorem surfFactMod_wpRec : surfFactMod.WpRec (factRecSpec, ()) := by
  unfold ClosedModule.WpRec surfFactMod Module.WpRec
  refine ⟨(factRecSpec, ()), ⟨?_, trivial⟩, Module.WpRec.export_refl _⟩
  intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
  dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
    BinOp.wp, HareCmp.evalBits, unwind, unwindIfNever, RecFnSpec.below]
  constructor
  · intro heq
    have hn0 : n = 0#64 := of_decide_eq_true heq
    subst hn0
    exact hQ
  · intro hne
    obtain ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
    refine ⟨fun v m' => v = factBV (n.toNat - 1) ∧ m' = m, fun _ _ => False,
      ⟨n.toNat - 1, by omega, by omega, congrArg factBV hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
    rintro v m' ⟨rfl, rfl⟩
    have hstep : n * factBV (n.toNat - 1) = factBV n.toNat := by
      cases hn : n.toNat with
      | zero => omega
      | succ k' =>
          have hbv : n = BitVec.ofNat 64 (k' + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hn ▸ n.isLt), hn]
          simp only [factBV, Nat.add_sub_cancel, hbv]
    rw [hstep]
    exact hQ

public theorem surfFactMod_toT_rec_ok :
    ∃ Γrec : Nat → LeanQbe.T.Env,
      LeanQbe.T.LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) surfFactT ∧
      TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
        ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym)
        (factRecSpec, ()) surfFactMod.exportSyms :=
  surfFactMod.toT_rec_ok surfFactMod_wf surfFactMod_wpRec

public theorem surfFactMod_toT_semScc :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      ∀ k, FnOk (LeanQbe.T.Env.semScc surfFactT (fun _ _ _ _ _ _ _ => False))
        sig.1 sig.2 (spec k) sym)
      (factRecSpec, ()) surfFactMod.exportSyms :=
  surfFactMod.toT_semScc surfFactMod_wf surfFactMod_wpRec

public theorem surfFactBudgetMod_fns_wf : ∀ f ∈ surfFactBudgetMod.toModule.fns, f.Wf := by
  have hwf := surfFactMod.toT_fns_wf surfFactMod_wf
  have heq : surfFactBudgetMod.toModule.fns = surfFactT.fns := by
    simp [surfFactBudgetMod, BudgetModule.toModule, List.map_map, Function.comp_def]
  rw [heq]
  exact hwf

public theorem surfFactMod_toT_budgetSemScc :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      ∀ k sb, max 64 64 + k * 64 ≤ sb →
        FnOk (LeanQbe.T.BudgetEnv.semScc surfFactBudgetMod (fun _ _ _ _ _ _ _ => False) sb)
          sig.1 sig.2 (spec k) sym)
      (factRecSpec, ()) surfFactMod.exportSyms := by
  refine surfFactMod.toT_budgetSemScc surfFactBudgetMod (base := 64) (step := 64)
    surfFactMod_wf surfFactMod_wpRec ?_ rfl ?_
  · simp [surfFactBudgetMod, BudgetModule.toModule, surfFactT, List.map_map, Function.comp_def]
  · intro bfn hmem
    simp only [surfFactBudgetMod, List.mem_map] at hmem
    obtain ⟨_, _, rfl⟩ := hmem
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

public theorem surfEvenOddMod_wpRec : surfEvenOddMod.WpRec (evenRecSpec, oddRecSpec, ()) := by
  unfold ClosedModule.WpRec surfEvenOddMod Module.WpRec
  refine ⟨(evenRecSpec, oddRecSpec, ()), ⟨?_, ?_, trivial⟩, Module.WpRec.export_refl _⟩
  · intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
    dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
      BinOp.wp, HareCmp.evalBits, unwind, unwindIfNever, RecFnSpec.below]
    constructor
    · intro heq
      have hn0 : n = 0#64 := of_decide_eq_true heq
      subst hn0
      exact hQ
    · intro hne
      obtain ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
      refine ⟨fun v m' => v = oddU64 (n.toNat - 1) ∧ m' = m, fun _ _ => False,
        ⟨n.toNat - 1, by omega, by omega, congrArg oddU64 hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
      rintro v m' ⟨rfl, rfl⟩
      have hstep : oddU64 (n.toNat - 1) = evenU64 n.toNat := by
        cases hn : n.toNat with
        | zero => omega
        | succ k' => simp [oddU64, evenU64]
      rw [hstep]
      exact hQ
  · intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
    dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
      BinOp.wp, HareCmp.evalBits, unwind, unwindIfNever, RecFnSpec.below]
    constructor
    · intro heq
      have hn0 : n = 0#64 := of_decide_eq_true heq
      subst hn0
      exact hQ
    · intro hne
      obtain ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
      refine ⟨fun v m' => v = evenU64 (n.toNat - 1) ∧ m' = m, fun _ _ => False,
        ⟨n.toNat - 1, by omega, by omega, congrArg evenU64 hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
      rintro v m' ⟨rfl, rfl⟩
      have hstep : evenU64 (n.toNat - 1) = oddU64 n.toNat := by
        cases hn : n.toNat with
        | zero => omega
        | succ k' =>
            rcases evenU64_eq_0_or_1 k' with h | h <;> simp [oddU64, evenU64, h]
      rw [hstep]
      exact hQ

public theorem surfEvenOddMod_toT_rec_ok :
    ∃ Γrec : Nat → LeanQbe.T.Env,
      LeanQbe.T.LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) surfEvenOddT ∧
      TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
        ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym)
        (evenRecSpec, oddRecSpec, ()) surfEvenOddMod.exportSyms :=
  surfEvenOddMod.toT_rec_ok surfEvenOddMod_wf surfEvenOddMod_wpRec

public theorem surfEvenOddMod_toT_semScc :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      ∀ k, FnOk (LeanQbe.T.Env.semScc surfEvenOddT (fun _ _ _ _ _ _ _ => False))
        sig.1 sig.2 (spec k) sym)
      (evenRecSpec, oddRecSpec, ()) surfEvenOddMod.exportSyms :=
  surfEvenOddMod.toT_semScc surfEvenOddMod_wf surfEvenOddMod_wpRec

public theorem surfEvenOddBudgetMod_fns_wf : ∀ f ∈ surfEvenOddBudgetMod.toModule.fns, f.Wf := by
  have hwf := surfEvenOddMod.toT_fns_wf surfEvenOddMod_wf
  have heq : surfEvenOddBudgetMod.toModule.fns = surfEvenOddT.fns := by
    simp [surfEvenOddBudgetMod, BudgetModule.toModule, List.map_map, Function.comp_def]
  rw [heq]
  exact hwf

public theorem surfEvenOddMod_toT_budgetSemScc :
    TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
      ∀ k sb, max 64 64 + k * 64 ≤ sb →
        FnOk (LeanQbe.T.BudgetEnv.semScc surfEvenOddBudgetMod (fun _ _ _ _ _ _ _ => False) sb)
          sig.1 sig.2 (spec k) sym)
      (evenRecSpec, oddRecSpec, ()) surfEvenOddMod.exportSyms := by
  refine surfEvenOddMod.toT_budgetSemScc surfEvenOddBudgetMod (base := 64) (step := 64)
    surfEvenOddMod_wf surfEvenOddMod_wpRec ?_ rfl ?_
  · simp [surfEvenOddBudgetMod, BudgetModule.toModule, surfEvenOddT, List.map_map,
      Function.comp_def]
  · intro bfn hmem
    simp only [surfEvenOddBudgetMod, List.mem_map] at hmem
    obtain ⟨_, _, rfl⟩ := hmem
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

public theorem surfMutFwdHelperMod_wpRec :
    surfMutFwdHelperMod.WpRec (evenRecSpec, oddRecSpec, ()) := by
  unfold ClosedModule.WpRec surfMutFwdHelperMod Module.WpRec
  refine ⟨fun _ (n, ()) m Q _ => Q (n - 1#64) m, ?_, ?_⟩
  · intro _ ⟨n, ()⟩ m Q _ hQ
    exact hQ
  · refine ⟨(evenRecSpec, oddRecSpec, ()), ⟨?_, ?_, trivial⟩, Module.WpRec.export_refl _⟩
    · intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
      dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
        BinOp.wp, HareCmp.evalBits, unwind, unwindIfNever, RecFnSpec.below]
      constructor
      · intro heq
        have hn0 : n = 0#64 := of_decide_eq_true heq
        subst hn0
        exact hQ
      · intro hne
        obtain ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
        refine ⟨fun v m' => v = n - 1#64 ∧ m' = m, fun _ _ => False,
          ⟨0, by omega, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro v m' ⟨rfl, rfl⟩
        refine ⟨fun w m'' => w = oddU64 (n.toNat - 1) ∧ m'' = m', fun _ _ => False,
          ⟨n.toNat - 1, by omega, by omega, congrArg oddU64 hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro w m'' ⟨rfl, rfl⟩
        have hstep : oddU64 (n.toNat - 1) = evenU64 n.toNat := by
          cases hn : n.toNat with
          | zero => omega
          | succ k' => simp [oddU64, evenU64]
        rw [hstep]
        exact hQ
    · intro k ⟨n, ()⟩ m Q A ⟨hle, hQ⟩
      dsimp only [Func.wpBodyAt, Expr.WpAt, Expr.mapFn, ExprList.mapFn, Expr.Wp, ExprList.Wp,
        BinOp.wp, HareCmp.evalBits, unwind, unwindIfNever, RecFnSpec.below]
      constructor
      · intro heq
        have hn0 : n = 0#64 := of_decide_eq_true heq
        subst hn0
        exact hQ
      · intro hne
        obtain ⟨hpos, hsub⟩ := bv64_sub1_toNat hne
        refine ⟨fun v m' => v = n - 1#64 ∧ m' = m, fun _ _ => False,
          ⟨0, by omega, rfl, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro v m' ⟨rfl, rfl⟩
        refine ⟨fun w m'' => w = evenU64 (n.toNat - 1) ∧ m'' = m', fun _ _ => False,
          ⟨n.toNat - 1, by omega, by omega, congrArg evenU64 hsub, rfl⟩, ?_, fun _ _ h => h.elim⟩
        rintro w m'' ⟨rfl, rfl⟩
        have hstep : evenU64 (n.toNat - 1) = oddU64 n.toNat := by
          cases hn : n.toNat with
          | zero => omega
          | succ k' =>
              rcases evenU64_eq_0_or_1 k' with h | h <;> simp [oddU64, evenU64, h]
        rw [hstep]
        exact hQ

public theorem surfMutFwdHelperMod_toT_rec_ok :
    ∃ Γrec : Nat → LeanQbe.T.Env,
      LeanQbe.T.LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) surfMutFwdHelperT ∧
      TRel (fun (sig : FnSig) (spec : RecFnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
        ∀ k, FnOk (Γrec k) sig.1 sig.2 (spec k) sym)
        (evenRecSpec, oddRecSpec, ()) surfMutFwdHelperMod.exportSyms :=
  surfMutFwdHelperMod.toT_rec_ok surfMutFwdHelperMod_wf surfMutFwdHelperMod_wpRec

public theorem surfFwdAcycMod_wp : surfFwdAcycMod.Wp (fwdAcycSpec, ()) := by
  unfold ClosedModule.Wp surfFwdAcycMod Module.Wp
  refine ⟨fwdAcycSpec, fun _ _ _ _ h => h, ?_⟩
  refine ⟨fwdAcycSpec, ?_, Module.Wp.export_refl _⟩
  intro ⟨x, ()⟩ m Q A hQ
  dsimp only [Func.wpBody, Expr.Wp, ExprList.Wp, unwind, unwindIfNever]
  exact ⟨fun v m' => v = x + 32#64 ∧ m' = m, fun _ _ => False, ⟨rfl, rfl⟩,
    fun _ _ ⟨hv, hm⟩ => hv ▸ hm ▸ hQ, fun _ _ h => h.elim⟩

public theorem surfFwdAcycMod_toT_ok :
    ∃ Γ : LeanQbe.T.Env,
      LeanQbe.T.ModuleOk Γ surfFwdAcycT ∧
      TRel (fun (sig : FnSig) (spec : FnSpec sig.1 sig.2) (sym : HFn sig.1 sig.2) =>
        FnOk Γ sig.1 sig.2 spec sym)
        (fwdAcycSpec, ()) surfFwdAcycMod.exportSyms :=
  surfFwdAcycMod.toT_ok surfFwdAcycMod_wf surfFwdAcycMod_wp

#assert_std3 u64Abi1_wellFormed
#assert_std3 u64Abi1_scratchWellFormed
#assert_std3 u64Dom1_empty
#assert_std3 u64Abi1_wellFormed_of_dom
#assert_std3 evenU64_eq_0_or_1
#assert_std3 bv64_sub1_toNat
#assert_std3 surfFactMod_wpRec
#assert_std3 surfFactMod_toT_rec_ok
#assert_std3 surfFactMod_toT_semScc
#assert_std3 surfFactBudgetMod_fns_wf
#assert_std3 surfFactMod_toT_budgetSemScc
#assert_std3 surfEvenOddMod_wpRec
#assert_std3 surfEvenOddMod_toT_rec_ok
#assert_std3 surfEvenOddMod_toT_semScc
#assert_std3 surfEvenOddBudgetMod_fns_wf
#assert_std3 surfEvenOddMod_toT_budgetSemScc
#assert_std3 surfMutFwdHelperMod_wpRec
#assert_std3 surfMutFwdHelperMod_toT_rec_ok
#assert_std3 surfFwdAcycMod_wp
#assert_std3 surfFwdAcycMod_toT_ok

end LeanQbeTest.T.HareRecFixture
