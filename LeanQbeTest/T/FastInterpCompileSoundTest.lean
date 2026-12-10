module

import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.CodeLemmas
import LeanQbe.T.FastInterp.CompileSoundCall
import LeanQbe.T.FlatInterp
import LeanQbe.T.Examples.LitmusProgs
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Examples.LitmusProgs
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.CopyWiden

/-!
# Instantiation and Axiom Tests for `compile_sound` and `compile_wf`

Verifies:
1. `compile_wf` produces `Prog.wf P = true` on concrete compiled modules (`sumto`, `sumcall`,
   `tracer`, `collatzMod`).
2. `compile_sound` directly instantiates on `interpFn` runs across `.group`/`.jump` (`sumto`),
   `.call`/`.ret` (`sumcall`), `.load`/`.store` (`tracer`), and `collatz_check`.
3. Kernel axiom footprint of `compile_wf`, `compile_fn_info`, `interpFlat_simCont`, and
   `compile_sound` stays within `std3` (`propext`, `Classical.choice`, `Quot.sound`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpCompileSoundTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Native

private def tupBeq : (ts : List Ty) → Tup Val ts → Tup Val ts → Bool
  | [], (), () => true
  | t :: ts, (a, as), (b, bs) =>
    letI := Val.decEq t
    decide (a = b) && tupBeq ts as bs

private theorem tupBeq_eq : {ts : List Ty} → {a b : Tup Val ts} → tupBeq ts a b = true → a = b
  | [], (), (), _ => rfl
  | t :: ts, (x, xs), (y, ys), h => by
    letI := Val.decEq t
    simp only [tupBeq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, tupBeq_eq h.2]

private def checkInterp (M : Module) (fuel : Nat) (fn : Fn) (args : Tup Val fn.as)
    (m : Mem 64) (exp : Tup Val fn.rs) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match interpFn M fuel fn args m with
  | .ok r m' => tupBeq fn.rs r exp && probe m'
  | _ => false

private theorem interpFn_of_check {M : Module} {fuel : Nat} {fn : Fn} {args : Tup Val fn.as}
    {m : Mem 64} {exp : Tup Val fn.rs} {probe : Mem 64 → Bool}
    (h : checkInterp M fuel fn args m exp probe = true) :
    ∃ m', interpFn M fuel fn args m = .ok exp m' ∧ probe m' = true := by
  dsimp only [checkInterp] at h
  cases hres : interpFn M fuel fn args m with
  | outOfFuel => rw [hres] at h; cases h
  | ub => rw [hres] at h; cases h
  | exit _ _ _ => rw [hres] at h; cases h
  | ok r m' =>
    rw [hres] at h
    simp only [Bool.and_eq_true] at h
    have hEq := tupBeq_eq h.1
    subst hEq
    exact ⟨m', rfl, h.2⟩

private theorem compile_ok_wf (M : Module) (P : Prog) (h : compile M = .ok P) :
    Prog.wf P = true :=
  compile_wf h

theorem litmus_modules_compile_wf :
    ∀ M ∈ [Litmus.sumtoModule, Litmus.sumcallModule, Litmus.tracerModule, Collatz.collatzMod],
      ∀ P, compile M = .ok P → Prog.wf P = true :=
  fun M _ P hc => compile_ok_wf M P hc

theorem sumto_compile_sound_example :
    ∃ P n m', compile Litmus.sumtoModule = .ok P ∧
      Prog.wf P = true ∧
      AVM.run P n (AVM.init P Litmus.sumto.name (encTup (ts := [i64]) (5#64, ())) ∅) =
        .done (encTup (ts := [i64]) (15#64, ())) m' := by
  have hok : (compile Litmus.sumtoModule).isOk = true := by decide
  cases hc : compile Litmus.sumtoModule with
  | error e => rw [hc] at hok; cases hok
  | ok P =>
    have hchk : checkInterp Litmus.sumtoModule 100 Litmus.sumto (5#64, ()) ∅ (15#64, ()) =
        true := by decide
    rcases interpFn_of_check hchk with ⟨m', hinterp, _⟩
    have hmem : Litmus.sumto ∈ Litmus.sumtoModule.fns := List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

theorem sumcall_compile_sound_example :
    ∃ P n m', compile Litmus.sumcallModule = .ok P ∧
      Prog.wf P = true ∧
      AVM.run P n (AVM.init P Litmus.sumcall.name
        (encTup (ts := [i64, i64]) (5#64, 1000#64, ())) ∅) =
        .done (encTup (ts := [i64]) (1020#64, ())) m' := by
  have hok : (compile Litmus.sumcallModule).isOk = true := by decide
  cases hc : compile Litmus.sumcallModule with
  | error e => rw [hc] at hok; cases hok
  | ok P =>
    have hchk : checkInterp Litmus.sumcallModule 100 Litmus.sumcall (5#64, 1000#64, ()) ∅
        (1020#64, ()) = true := by decide
    rcases interpFn_of_check hchk with ⟨m', hinterp, _⟩
    have hmem : Litmus.sumcall ∈ Litmus.sumcallModule.fns :=
      List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

theorem tracer_compile_sound_forall :
    ∀ (m m' : Mem 64) (a b p : BitVec 64) (res : Tup Val Litmus.tracer.rs),
      interpFn Litmus.tracerModule 50 Litmus.tracer (a, b, p, ()) m = .ok res m' →
      ∃ P n, compile Litmus.tracerModule = .ok P ∧
        Prog.wf P = true ∧
        AVM.run P n (AVM.init P Litmus.tracer.name
          (encTup (ts := [i64, i64, i64]) (a, b, p, ())) m) = .done (encTup res) m' := by
  intro m m' a b p res hinterp
  have hok : (compile Litmus.tracerModule).isOk = true := by decide
  cases hc : compile Litmus.tracerModule with
  | error e => rw [hc] at hok; cases hok
  | ok P =>
    have hmem : Litmus.tracer ∈ Litmus.tracerModule.fns := List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, rfl, compile_wf hc, hrun⟩

theorem collatz_compile_sound_example :
    ∃ P n m', compile Collatz.collatzMod = .ok P ∧
      Prog.wf P = true ∧
      AVM.run P n (AVM.init P Collatz.collatzCheckFn.name
        (encTup (ts := [i64, i64]) (6#64, 50#64, ())) ∅) =
        .done (encTup (ts := [i64]) (1#64, ())) m' := by
  have hok : (compile Collatz.collatzMod).isOk = true := by decide
  cases hc : compile Collatz.collatzMod with
  | error e => rw [hc] at hok; cases hok
  | ok P =>
    have hchk : checkInterp Collatz.collatzMod 200 Collatz.collatzCheckFn (6#64, 50#64, ()) ∅
        (1#64, ()) = true := by decide
    rcases interpFn_of_check hchk with ⟨m', hinterp, _⟩
    have hmem : Collatz.collatzCheckFn ∈ Collatz.collatzMod.fns := by
      simp [Collatz.collatzMod]
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

private def prefetchNoopFn : Fn :=
  ⟨"prefetch_noop", [i64, i64], [i64],
    fun _ _ (a, b, ()) =>
      .let_ (Op.mk (.prefetch .t0) (.var a, ())) fun _ =>
      .let_ (Op.mk (.prefetch .t1) (.var b, ())) fun _ =>
      .let_ (Op.mk (.add i64) (.var a, .var b, ())) fun (s, ()) =>
      .ret (.var s, ())⟩

private def prefetchNoopModule : Module :=
  ⟨[prefetchNoopFn], [], [], []⟩

theorem prefetch_compile_sound_example :
    ∃ P n m', compile prefetchNoopModule = .ok P ∧
      Prog.wf P = true ∧
      P.code.toList.all (fun ins => match ins with | .trap => false | _ => true) = true ∧
      AVM.run P n (AVM.init P prefetchNoopFn.name
        (encTup (ts := [i64, i64]) (17#64, 25#64, ())) ∅) =
        .done (encTup (ts := [i64]) (42#64, ())) m' := by
  have hok : (compile prefetchNoopModule).isOk = true := by decide
  cases hc : compile prefetchNoopModule with
  | error e => rw [hc] at hok; cases hok
  | ok P =>
    have hnotrap :
        P.code.toList.all (fun ins => match ins with | .trap => false | _ => true) = true := by
      have h : (match compile prefetchNoopModule with
        | .ok Q => Q.code.toList.all (fun ins => match ins with | .trap => false | _ => true)
        | .error _ => false) = true := by decide
      simpa [hc] using h
    have hchk : checkInterp prefetchNoopModule 50 prefetchNoopFn (17#64, 25#64, ()) ∅
        (42#64, ()) = true := by decide
    rcases interpFn_of_check hchk with ⟨m', hinterp, _⟩
    have hmem : prefetchNoopFn ∈ prefetchNoopModule.fns := List.mem_singleton.mpr rfl
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hnotrap, hrun⟩

-- Axiom footprint checks (<= std3)
#assert_std3 LeanQbe.T.FastInterp.compile_wf
#assert_std3 LeanQbe.T.FastInterp.compile_fn_info
#assert_std3 LeanQbe.T.FastInterp.interpFlat_simCont
#assert_std3 LeanQbe.T.FastInterp.compile_sound

end LeanQbeTest.T.FastInterpCompileSoundTest
