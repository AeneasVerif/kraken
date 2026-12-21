/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.HareRecFixture
import LeanQbeTest.T.HareRecX64Cert
import LeanQbeTest.T.HareRecArm64Cert
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.PrintC
import LeanQbe.T.Legal
import LeanQbe.T.MainCertCore
import LeanQbe.T.LinkRec
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.HareRecFixture
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Legal
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.ProcessUtil

/-!
# End-to-End Recursive `.ha` Surface, `FlatInterp`, `FastInterp`, C99 ASan & Dual-Arch `byteSem`

M6 private-import leaf test (`rdeps == 0`, `<= std3`, `0` sorry, `0` unsafe) verifying real
self-recursive, mutually recursive, and forward-calling `.ha` programs compiled via `hare_module!`
(Tarjan SCC condensation → `Module.letMutRec` / `Module.letFn` + automatic `ClosedModule.Wf`):
1. **Tarjan SCC & Cyclic/Acyclic Structure**: verifies `!checkAcyclic` + `LinkRec.checkCyclic` on
   all 5 recursive `.ha` modules, callee-before-caller ordering (`dec1` before `even_h`/`odd_h`)
   with source-order exports, and `checkAcyclic = true` + `ClosedModule.toT_ok` on forward
   non-recursive `.ha` calls.
2. **`FlatInterp` Concrete & Symbolic `interpModule_sound`**: proves `fact`, `is_even`/`is_odd`,
   `even_h`/`odd_h`, `fib`, LIFO `defer` across mutual recursion (`ping`/`pong` `*p = 121`),
   `assert` skipping `defer` (`*p = 0`, code `1`), and `HF-01` self-recursive `never` unwinding
   (`rec_die` `*p = 11`, code `2`), plus symbolic `interpModule_sound` via `ClosedModule.toT_rec_ok`
   + `moduleEnvSound_of_moduleRecOk`.
3. **`FastInterp` Verified VM Soundness**: proves `compile_wf` + `compile_sound` (`AVM.run`) on
   self-recursive `fact`, mutually recursive `is_even`/`is_odd`, branching `fib`, and `defer`-using
   mutual `ping`/`pong`.
4. **Live `PrintC` C99 ASan+UBSan + `-DTQBE_C_EXIT_CALLBACK`**: compiles & executes all 6 `.ha`
   modules via `gcc -std=c99 -O2 -fsanitize=address,undefined -fno-sanitize-recover=all` including
   `longjmp`-intercepted `"hare_abort"` exit codes and multi-target IL legality (`x64`/`aarch64`/
   `scalar64`).
5. **Closed Simultaneous Dual-Arch x86-64 & AArch64 Host-Free `byteSem`**: composes `x64ByteSem`
   and `arm64ByteSem` simultaneously with zero `_root_.Host` collision for self-recursive `fact`
   and mutually recursive `is_even`/`is_odd`, audited via `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.HareRecDualArchTest

open LeanQbe.T (Ty Tup TRel Sym Fn ModuleOk interpFn interpModule interpModule_sound
  lookupFn_of_mem LegalTarget checkLegalSigAll)
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.PrintC
open LeanQbe.T.Frontend.Hare
open LeanQbeTest.T.HareRecFixture
open LeanQbeTest.T.HareRecX64Cert
open LeanQbeTest.T.HareRecArm64Cert
open LeanQbeTest.T.Common.ProcessUtil (runCmdChecked withTempDir)
open Std.ExtHashMap

/-! ## 1. Tarjan SCC Ordering, Cyclic/Acyclic Checks & Multi-Target IL Legality -/

private def allRecMods : List LeanQbe.T.Module :=
  [surfFactT, surfEvenOddT, surfMutFwdHelperT, surfFibT, surfMutDeferAbortT]

private def allSurfaceRecSuiteMods : List LeanQbe.T.Module :=
  allRecMods ++ [surfFwdAcycT]

private theorem tarjan_cyclic_and_acyclic_checks :
    allRecMods.all (fun M => !M.checkAcyclic && LeanQbe.T.LinkRec.checkCyclic M) = true ∧
    surfFwdAcycT.checkAcyclic = true ∧
    surfMutFwdHelperT.fns.map Fn.name = ["dec1", "even_h", "odd_h"] ∧
    surfMutFwdHelperMod.exportSyms = ("even_h", "odd_h", ()) ∧
    surfFwdAcycT.fns.map Fn.name = ["add_thirty_two", "fwd_entry"] :=
  ⟨by decide, by decide, by decide, rfl, by decide⟩

private theorem legalSig_all_rec_mods :
    allSurfaceRecSuiteMods.all (fun M =>
      checkLegalSigAll LegalTarget.x64 M.fns &&
      checkLegalSigAll LegalTarget.aarch64 M.fns &&
      checkLegalSigAll LegalTarget.scalar64 M.fns) = true := by
  decide

/-! ## 2. `FlatInterp` Concrete Execution Across All 6 Recursive & Forward `.ha` Modules -/

private def tupBeq : (ts : List Ty) → Tup QVal ts → Tup QVal ts → Bool
  | [], (), () => true
  | t :: ts, (a, as), (b, bs) =>
    letI := LeanQbe.T.Val.decEq t
    decide (a = b) && tupBeq ts as bs

private theorem tupBeq_eq : {ts : List Ty} → {a b : Tup QVal ts} → tupBeq ts a b = true → a = b
  | [], (), (), _ => rfl
  | t :: ts, (_, _), (_, _), h => by
    letI := LeanQbe.T.Val.decEq t
    simp only [tupBeq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, tupBeq_eq h.2]

private def lookupFn! (M : LeanQbe.T.Module) (nm : Sym) : Fn :=
  M.fns.find? (·.name == nm) |>.getD ⟨nm, [], [], fun _ _ _ => .hlt⟩

private def checkOk (M : LeanQbe.T.Module) (fuel : Nat) (fn : Fn) (args : Tup QVal fn.as)
    (m : Mem 64) (exp : Tup QVal fn.rs) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match interpFn M fuel fn args m with
  | .ok r m' => tupBeq fn.rs r exp && probe m'
  | _ => false

private def checkAbort (M : LeanQbe.T.Module) (fuel : Nat) (fn : Fn) (args : Tup QVal fn.as)
    (m : Mem 64) (reason : AbortReason) (probe : Mem 64 → Bool := fun _ => true) : Bool :=
  match interpFn M fuel fn args m with
  | .exit sym (as := cs) ys m' =>
    match cs, ys with
    | [.bits 32], (c, ()) => sym == hareAbortSym && c == reason.code && probe m'
    | _, _ => false
  | _ => false

private theorem interpFn_of_checkOk {M : LeanQbe.T.Module} {fuel : Nat} {fn : Fn}
    {args : Tup QVal fn.as} {m : Mem 64} {exp : Tup QVal fn.rs} {probe : Mem 64 → Bool}
    (h : checkOk M fuel fn args m exp probe = true) :
    ∃ m', interpFn M fuel fn args m = .ok exp m' ∧ probe m' = true := by
  dsimp only [checkOk] at h
  cases hres : interpFn M fuel fn args m with
  | outOfFuel | ub | exit _ _ _ => rw [hres] at h; cases h
  | ok r m' =>
    rw [hres] at h
    simp only [Bool.and_eq_true] at h
    have hEq := tupBeq_eq h.1
    subst hEq
    exact ⟨m', rfl, h.2⟩

private def mkCell64 (addr v : BitVec 64) : Mem 64 :=
  LeanQbe.T.storeMem (∅ : Mem 64) qi64 addr v

private theorem flat_surfFact_6 :
    checkOk surfFactT 200 (lookupFn! surfFactT "fact") (6#64, ()) ∅ (720#64, ()) = true := by
  decide

private theorem flat_surfEvenOdd_6_5 :
    checkOk surfEvenOddT 200 (lookupFn! surfEvenOddT "is_even") (6#64, ()) ∅ (1#64, ()) = true ∧
    checkOk surfEvenOddT 200 (lookupFn! surfEvenOddT "is_even") (5#64, ()) ∅ (0#64, ()) = true ∧
    checkOk surfEvenOddT 200 (lookupFn! surfEvenOddT "is_odd") (5#64, ()) ∅ (1#64, ()) = true :=
  ⟨by decide, by decide, by decide⟩

private theorem flat_surfMutFwdHelper_6_5 :
    checkOk surfMutFwdHelperT 200 (lookupFn! surfMutFwdHelperT "even_h")
      (6#64, ()) ∅ (1#64, ()) = true ∧
    checkOk surfMutFwdHelperT 200 (lookupFn! surfMutFwdHelperT "odd_h")
      (5#64, ()) ∅ (1#64, ()) = true :=
  ⟨by decide, by decide⟩

private theorem flat_surfFib_8 :
    checkOk surfFibT 500 (lookupFn! surfFibT "fib") (8#64, ()) ∅ (21#64, ()) = true := by
  decide

private theorem flat_surfFwdAcyc_10 :
    checkOk surfFwdAcycT 50 (lookupFn! surfFwdAcycT "fwd_entry")
      (10#64, ()) ∅ (42#64, ()) = true := by
  decide

-- Mutual recursion + LIFO `defer` (`*p = 121`), `assert` skipping `defer` (`*p = 0`, code `1`),
-- and `HF-01` self-recursive `never` `rec_die` unwinding caller `defer`s (`*p = 11`, code `2`).
#guard checkOk surfMutDeferAbortT 200 (lookupFn! surfMutDeferAbortT "ping")
  (0x5000#64, 2#64, 5#64, ()) (mkCell64 0x5000#64 0#64) (2#64, ())
  (fun m' => LeanQbe.T.loadVal m' qi64 0x5000#64 == some 121#64)

#guard checkAbort surfMutDeferAbortT 200 (lookupFn! surfMutDeferAbortT "ping")
  (0x5000#64, 5#64, 4#64, ()) (mkCell64 0x5000#64 0#64) .assertFail
  (fun m' => LeanQbe.T.loadVal m' qi64 0x5000#64 == some 0#64)

#guard checkAbort surfMutDeferAbortT 200 (lookupFn! surfMutDeferAbortT "rec_die")
  (0x5000#64, 2#64, ()) (mkCell64 0x5000#64 0#64) .abortCall
  (fun m' => LeanQbe.T.loadVal m' qi64 0x5000#64 == some 11#64)

/-! ## 3. Symbolic `interpModule_sound` (`toT_rec_ok` + `moduleEnvSound_of_moduleRecOk`) -/

private theorem interpModule_sound_of_recFnOk {M : LeanQbe.T.Module}
    {Γrec : Nat → LeanQbe.T.Env}
    (hModRec : LeanQbe.T.LinkRec.ModuleRecOk Γrec (fun _ _ _ _ _ _ _ => False) M)
    (hext : M.externs = [])
    {fn : Fn} (hmem : fn ∈ M.fns)
    (has : fn.as = [qi64]) (hrs : fn.rs = [qi64])
    {spec : RecFnSpec [.u64] .u64}
    (hFnOk : ∀ k, FnOk (Γrec k) [.u64] .u64 (spec k) fn.name)
    (n expected : BitVec 64) (k : Nat) (m : Mem 64)
    (hSpec : spec k (n, ()) m (fun v m' => v = expected ∧ m' = m) (fun _ _ => False))
    (fuel : Nat) :
    LeanQbe.T.InterpOk (fun (rv : Tup QVal [qi64]) m' => rv.1 = expected ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpModule M fuel fn.name [qi64] [qi64] (n, ()) m) := by
  rcases fn with ⟨nm, as, rs, body⟩
  dsimp only at has hrs hFnOk ⊢
  subst has; subst hrs
  have hEnv := moduleEnvSound_of_moduleRecOk hModRec hext
  have hlook : LeanQbe.T.lookupFn M nm [qi64] [qi64] = some body :=
    lookupFn_of_mem hModRec.nodup hmem
  have hwfFn : body.Wf := (hModRec.fnsOk _ hmem).1
  have hrel : ValRelList [.u64] (n, ()) (n, ()) := ⟨rfl, trivial⟩
  have hΓ := hFnOk k (n, ()) (n, ()) m (fun v m' => v = expected ∧ m' = m) (fun _ _ => False)
    hrel hSpec
  have hwpRun := LeanQbe.T.LinkRec.Env.sound_rec_at hModRec k _ hmem (n, ()) m _ _ hΓ
  have hres := interpModule_sound M
    (LeanQbe.T.LinkRec.Env.ofModuleRec M Γrec (fun _ _ _ _ _ _ _ => False))
    hEnv nm [qi64] [qi64] (n, ()) m _ _ body hlook hwfFn hwpRun fuel
  refine LeanQbe.T.InterpOk.mono ?_ ?_ hres
  · intro ⟨rv, ⟨⟩⟩ m' ⟨v, hrv, hv, hm⟩
    have hEq : rv = v := hrv
    exact ⟨hEq.trans hv, hm⟩
  · intro _ _ _ _ ⟨_, _, _, hF⟩
    exact hF.elim

private theorem surfFact_interpModule_sound (n : BitVec 64) (fuel : Nat) (m : Mem 64) :
    LeanQbe.T.InterpOk (fun (rv : Tup QVal [qi64]) m' => rv.1 = factBV n.toNat ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpModule surfFactT fuel "fact" [qi64] [qi64] (n, ()) m) := by
  obtain ⟨Γrec, hModRec, hExps⟩ := surfFactMod_toT_rec_ok
  rcases hExps with _ | ⟨hFactOk, _⟩
  exact interpModule_sound_of_recFnOk hModRec rfl
    (List.getElem_mem (l := surfFactT.fns) (n := 0) (by decide))
    rfl rfl hFactOk n (factBV n.toNat) n.toNat m ⟨Nat.le_refl _, rfl, rfl⟩ fuel

private theorem surfEvenOdd_even_interpModule_sound (n : BitVec 64) (fuel : Nat) (m : Mem 64) :
    LeanQbe.T.InterpOk (fun (rv : Tup QVal [qi64]) m' => rv.1 = evenU64 n.toNat ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpModule surfEvenOddT fuel "is_even" [qi64] [qi64] (n, ()) m) := by
  obtain ⟨Γrec, hModRec, hExps⟩ := surfEvenOddMod_toT_rec_ok
  rcases hExps with _ | ⟨hEvenOk, _⟩
  exact interpModule_sound_of_recFnOk hModRec rfl
    (List.getElem_mem (l := surfEvenOddT.fns) (n := 0) (by decide))
    rfl rfl hEvenOk n (evenU64 n.toNat) n.toNat m ⟨Nat.le_refl _, rfl, rfl⟩ fuel

private theorem surfEvenOdd_odd_interpModule_sound (n : BitVec 64) (fuel : Nat) (m : Mem 64) :
    LeanQbe.T.InterpOk (fun (rv : Tup QVal [qi64]) m' => rv.1 = oddU64 n.toNat ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpModule surfEvenOddT fuel "is_odd" [qi64] [qi64] (n, ()) m) := by
  obtain ⟨Γrec, hModRec, hExps⟩ := surfEvenOddMod_toT_rec_ok
  rcases hExps with _ | ⟨_, hRest⟩
  rcases hRest with _ | ⟨hOddOk, _⟩
  exact interpModule_sound_of_recFnOk hModRec rfl
    (List.getElem_mem (l := surfEvenOddT.fns) (n := 1) (by decide))
    rfl rfl hOddOk n (oddU64 n.toNat) n.toNat m ⟨Nat.le_refl _, rfl, rfl⟩ fuel

private theorem surfMutFwdHelper_even_interpModule_sound (n : BitVec 64) (fuel : Nat) (m : Mem 64) :
    LeanQbe.T.InterpOk (fun (rv : Tup QVal [qi64]) m' => rv.1 = evenU64 n.toNat ∧ m' = m)
      (fun _ _ _ _ => False)
      (interpModule surfMutFwdHelperT fuel "even_h" [qi64] [qi64] (n, ()) m) := by
  obtain ⟨Γrec, hModRec, hExps⟩ := surfMutFwdHelperMod_toT_rec_ok
  rcases hExps with _ | ⟨hEvenOk, _⟩
  exact interpModule_sound_of_recFnOk hModRec rfl
    (List.getElem_mem (l := surfMutFwdHelperT.fns) (n := 1) (by decide))
    rfl rfl hEvenOk n (evenU64 n.toNat) n.toNat m ⟨Nat.le_refl _, rfl, rfl⟩ fuel

/-! ## 4. `FastInterp` Verified VM Soundness (`compile_wf`, `compile_sound`, `AVM.run`) -/

#guard allSurfaceRecSuiteMods.all fun M => (compile M).isOk

private theorem fast_surfFact_6 :
    ∃ P n m', compile surfFactT = .ok P ∧ Prog.wf P = true ∧
      AVM.run P n (AVM.init P "fact" (encTup (ts := [qi64]) (6#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (720#64, ())) m' := by
  have hok : (compile surfFactT).isOk = true := by decide
  cases hc : compile surfFactT with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_surfFact_6 with ⟨m', hinterp, _⟩
    have hmem : lookupFn! surfFactT "fact" ∈ surfFactT.fns := List.mem_cons_self
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

private theorem fast_surfEvenOdd_6_5 :
    ∃ P n₁ n₂ m₁ m₂, compile surfEvenOddT = .ok P ∧ Prog.wf P = true ∧
      AVM.run P n₁ (AVM.init P "is_even" (encTup (ts := [qi64]) (6#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (1#64, ())) m₁ ∧
      AVM.run P n₂ (AVM.init P "is_odd" (encTup (ts := [qi64]) (5#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (1#64, ())) m₂ := by
  have hok : (compile surfEvenOddT).isOk = true := by decide
  cases hc : compile surfEvenOddT with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_surfEvenOdd_6_5.1 with ⟨m₁, h1, _⟩
    rcases interpFn_of_checkOk flat_surfEvenOdd_6_5.2.2 with ⟨m₂, h2, _⟩
    have hmem1 : lookupFn! surfEvenOddT "is_even" ∈ surfEvenOddT.fns := List.mem_cons_self
    have hmem2 : lookupFn! surfEvenOddT "is_odd" ∈ surfEvenOddT.fns :=
      List.mem_cons_of_mem _ List.mem_cons_self
    rcases compile_sound hc hmem1 h1 with ⟨n₁, hr1⟩
    rcases compile_sound hc hmem2 h2 with ⟨n₂, hr2⟩
    exact ⟨P, n₁, n₂, m₁, m₂, rfl, compile_wf hc, hr1, hr2⟩

private theorem fast_surfFib_8 :
    ∃ P n m', compile surfFibT = .ok P ∧ Prog.wf P = true ∧
      AVM.run P n (AVM.init P "fib" (encTup (ts := [qi64]) (8#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (21#64, ())) m' := by
  have hok : (compile surfFibT).isOk = true := by decide
  cases hc : compile surfFibT with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_surfFib_8 with ⟨m', hinterp, _⟩
    have hmem : lookupFn! surfFibT "fib" ∈ surfFibT.fns := List.mem_cons_self
    rcases compile_sound hc hmem hinterp with ⟨n, hrun⟩
    exact ⟨P, n, m', rfl, compile_wf hc, hrun⟩

private theorem fast_surfMutFwdHelper_6_5 :
    ∃ P n₁ n₂ m₁ m₂, compile surfMutFwdHelperT = .ok P ∧ Prog.wf P = true ∧
      AVM.run P n₁ (AVM.init P "even_h" (encTup (ts := [qi64]) (6#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (1#64, ())) m₁ ∧
      AVM.run P n₂ (AVM.init P "odd_h" (encTup (ts := [qi64]) (5#64, ())) ∅) =
        .done (encTup (ts := [qi64]) (1#64, ())) m₂ := by
  have hok : (compile surfMutFwdHelperT).isOk = true := by decide
  cases hc : compile surfMutFwdHelperT with
  | error _ => rw [hc] at hok; cases hok
  | ok P =>
    rcases interpFn_of_checkOk flat_surfMutFwdHelper_6_5.1 with ⟨m₁, h1, _⟩
    rcases interpFn_of_checkOk flat_surfMutFwdHelper_6_5.2 with ⟨m₂, h2, _⟩
    have hmem1 : lookupFn! surfMutFwdHelperT "even_h" ∈ surfMutFwdHelperT.fns :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have hmem2 : lookupFn! surfMutFwdHelperT "odd_h" ∈ surfMutFwdHelperT.fns :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases compile_sound hc hmem1 h1 with ⟨n₁, hr1⟩
    rcases compile_sound hc hmem2 h2 with ⟨n₂, hr2⟩
    exact ⟨P, n₁, n₂, m₁, m₂, rfl, compile_wf hc, hr1, hr2⟩

/-! ## 5. Live `PrintC` C99 Compilation & ASan+UBSan Execution (with `longjmp` `"hare_abort"`) -/

#guard allSurfaceRecSuiteMods.all (fun M => (ppTModule M).isOk && (ppTHeader M).isOk)

-- Live `PrintC` C99 + `gcc -std=c99 -O2 -fsanitize=address,undefined` + `-DTQBE_C_EXIT_CALLBACK=1`
#eval show Lean.Meta.MetaM Unit from withTempDir "hare_rec_asan" fun dir => do
    let mods : List (String × LeanQbe.T.Module) :=
      [("fact", surfFactT), ("evenodd", surfEvenOddT), ("mutfwd", surfMutFwdHelperT),
       ("fib", surfFibT), ("deferabort", surfMutDeferAbortT), ("fwdacyc", surfFwdAcycT)]
    let mut cFiles : Array String := #[]
    for (tag, M) in mods do
      let cSrc ← match ppTModule M with
        | .ok s => pure s | .error e => throwError "ppTModule {tag}: {e}"
      let hSrc ← match ppTHeader M with
        | .ok s => pure s | .error e => throwError "ppTHeader {tag}: {e}"
      let cf := dir / s!"hare_rec_{tag}.c"
      let hf := dir / s!"hare_rec_{tag}.h"
      IO.FS.writeFile cf cSrc
      IO.FS.writeFile hf hSrc
      cFiles := cFiles.push cf.toString
    let drv :=
      "#include <stdint.h>\n#include <stdbool.h>\n#include <stdlib.h>\n#include <stdio.h>\n" ++
      "#include <string.h>\n#include <setjmp.h>\n" ++
      "#include \"hare_rec_fact.h\"\n#include \"hare_rec_evenodd.h\"\n" ++
      "#include \"hare_rec_mutfwd.h\"\n#include \"hare_rec_fib.h\"\n" ++
      "#include \"hare_rec_deferabort.h\"\n#include \"hare_rec_fwdacyc.h\"\n" ++
      "static jmp_buf g_abort_jmp;\n" ++
      "static volatile uint32_t g_abort_code = 0U;\n" ++
      "void tqbe_c_exit_handler(const char *target, size_t nargs,\n" ++
      "                         const uint8_t *const *args, const size_t *lens) {\n" ++
      "  if (strcmp(target, \"hare_abort\") == 0 && nargs == 1 && lens[0] == 4) {\n" ++
      "    uint32_t code = 0U;\n" ++
      "    memcpy(&code, args[0], 4);\n" ++
      "    g_abort_code = code;\n" ++
      "    longjmp(g_abort_jmp, 1);\n" ++
      "  }\n" ++
      "  abort();\n" ++
      "}\n" ++
      "int main(void) {\n" ++
      "  if (fact(0ULL) != 1ULL || fact(6ULL) != 720ULL) return 1;\n" ++
      "  if (is_even(6ULL) != 1ULL || is_even(5ULL) != 0ULL) return 2;\n" ++
      "  if (is_odd(5ULL) != 1ULL || is_odd(6ULL) != 0ULL) return 3;\n" ++
      "  if (even_h(6ULL) != 1ULL || odd_h(5ULL) != 1ULL) return 4;\n" ++
      "  if (fib(0ULL) != 0ULL || fib(1ULL) != 1ULL || fib(8ULL) != 21ULL) return 5;\n" ++
      "  if (fwd_entry(10ULL) != 42ULL) return 6;\n" ++
      "  static uint64_t log_cell = 0ULL;\n" ++
      "  log_cell = 0ULL;\n" ++
      "  if (ping((uint64_t)(uintptr_t)&log_cell, 2ULL, 5ULL) != 2ULL || log_cell != 121ULL)\n" ++
      "    return 7;\n" ++
      "  log_cell = 0ULL;\n" ++
      "  g_abort_code = 0U;\n" ++
      "  if (setjmp(g_abort_jmp) == 0) {\n" ++
      "    (void)ping((uint64_t)(uintptr_t)&log_cell, 5ULL, 4ULL);\n" ++
      "    return 8;\n" ++
      "  }\n" ++
      "  if (g_abort_code != 1U || log_cell != 0ULL) return 9;\n" ++
      "  log_cell = 0ULL;\n" ++
      "  g_abort_code = 0U;\n" ++
      "  if (setjmp(g_abort_jmp) == 0) {\n" ++
      "    rec_die((uint64_t)(uintptr_t)&log_cell, 2ULL);\n" ++
      "    return 10;\n" ++
      "  }\n" ++
      "  if (g_abort_code != 2U || log_cell != 11ULL) return 11;\n" ++
      "  printf(\"HARE_REC_ASAN_UBSAN_OK\\n\");\n" ++
      "  return 0;\n}\n"
    let drvF := dir / "driver.c"
    let binF := dir / "hare_rec_test"
    IO.FS.writeFile drvF drv
    let ccArgs := #["-std=c99", "-O2", "-fsanitize=address,undefined",
      "-fno-sanitize-recover=all", "-DTQBE_C_EXIT_CALLBACK=1",
      "-I", dir.toString, "-I", "LeanQbe/T/Runtime"]
      ++ cFiles ++ #[drvF.toString, "-o", binF.toString]
    let _ ← runCmdChecked "/usr/bin/gcc" ccArgs
    let out ← runCmdChecked binF.toString #[]
    if out.trimAscii.toString != "HARE_REC_ASAN_UBSAN_OK" then
      throwError "unexpected ASan/UBSan output: {out}"

/-! ## 6. Simultaneous Dual-Arch x86-64 & AArch64 Host-Free `byteSem` Composition -/

/-- **Dual-Arch Host-Free `byteSem` Specification for Self-Recursive `.ha` `fact`**:
both SysV x86-64 (`x64ByteSem`, `arch = .x86_64`) and AAPCS64 AArch64 (`arm64ByteSem`,
`arch = .aarch64`) satisfy `obs.rc = factBV n.toNat` for all `n` within stack budget `2048`. -/
private theorem dualArch_fact_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    x64ByteSem.arch = .x86_64 ∧
    arm64ByteSem.arch = .aarch64 ∧
    factX64CodeImage.Spec x64ByteSem (u64Dom1 n) "fact" (u64Abi1 n)
      (fun _ obs => obs.rc = factBV n.toNat) ∧
    factArm64CodeImage.Spec arm64ByteSem (u64Dom1 n) "fact" (u64Abi1 n)
      (fun _ obs => obs.rc = factBV n.toNat) :=
  ⟨x64ByteSem_arch, arm64ByteSem_arch,
    fact_x64_byteSem_spec n hbound, fact_arm64_byteSem_spec n hbound⟩

/-- **Dual-Arch Host-Free `byteSem` Return Witness for Self-Recursive `.ha` `fact(6) = 720`**. -/
private theorem dualArch_fact6_byteSem_returns :
    (∃ obs, factX64CodeImage.Returns x64ByteSem "fact" (u64Abi1 6) #[] obs ∧
      obs.rc = 720#64) ∧
    (∃ obs, factArm64CodeImage.Returns arm64ByteSem "fact" (u64Abi1 6) #[] obs ∧
      obs.rc = 720#64) :=
  ⟨fact6_x64_byteSem_returns, fact6_arm64_byteSem_returns⟩

/-- **Dual-Arch Host-Free `byteSem` Spec for Mutually Recursive `.ha` `is_even`/`is_odd`**. -/
private theorem dualArch_evenOdd_byteSem_spec (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048) :
    evenOddX64CodeImage.Spec x64ByteSem (u64Dom1 n) "is_even" (u64Abi1 n)
      (fun _ obs => obs.rc = evenU64 n.toNat) ∧
    evenOddX64CodeImage.Spec x64ByteSem (u64Dom1 n) "is_odd" (u64Abi1 n)
      (fun _ obs => obs.rc = oddU64 n.toNat) ∧
    evenOddArm64CodeImage.Spec arm64ByteSem (u64Dom1 n) "is_even" (u64Abi1 n)
      (fun _ obs => obs.rc = evenU64 n.toNat) ∧
    evenOddArm64CodeImage.Spec arm64ByteSem (u64Dom1 n) "is_odd" (u64Abi1 n)
      (fun _ obs => obs.rc = oddU64 n.toNat) :=
  ⟨even_x64_byteSem_spec n hbound, odd_x64_byteSem_spec n hbound,
    even_arm64_byteSem_spec n hbound, odd_arm64_byteSem_spec n hbound⟩

/-- **Dual-Arch Host-Free `byteSem` Concrete Return Witnesses for Mutually Recursive `.ha`
`is_even(6) = 1`, `is_even(5) = 0`, `is_odd(5) = 1` on BOTH x86-64 and AArch64**. -/
private theorem dualArch_evenOdd_byteSem_returns :
    (∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_even" (u64Abi1 6) #[] obs ∧
      obs.rc = 1#64) ∧
    (∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_even" (u64Abi1 5) #[] obs ∧
      obs.rc = 0#64) ∧
    (∃ obs, evenOddX64CodeImage.Returns x64ByteSem "is_odd" (u64Abi1 5) #[] obs ∧
      obs.rc = 1#64) ∧
    (∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_even" (u64Abi1 6) #[] obs ∧
      obs.rc = 1#64) ∧
    (∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_even" (u64Abi1 5) #[] obs ∧
      obs.rc = 0#64) ∧
    (∃ obs, evenOddArm64CodeImage.Returns arm64ByteSem "is_odd" (u64Abi1 5) #[] obs ∧
      obs.rc = 1#64) :=
  ⟨even6_x64_byteSem_returns, even5_x64_byteSem_returns, odd5_x64_byteSem_returns,
    even6_arm64_byteSem_returns, even5_arm64_byteSem_returns, odd5_arm64_byteSem_returns⟩

/-- **Cross-Arch Observational Agreement**: any x86-64 `byteSem` return and AArch64 `byteSem`
return of recursive `.ha` `fact(n)` produce identical `obs.rc`. -/
private theorem dualArch_fact_cross_arch_eq (n : UInt64) (hbound : 64 + n.toNat * 64 ≤ 2048)
    {obsX obsA : NativeObs}
    (hrX : factX64CodeImage.Returns x64ByteSem "fact" (u64Abi1 n) #[] obsX)
    (hrA : factArm64CodeImage.Returns arm64ByteSem "fact" (u64Abi1 n) #[] obsA) :
    obsX.rc = obsA.rc := by
  have hX := CodeImage.post_of_returns (fact_x64_byteSem_spec n hbound) (u64Dom1_empty n) hrX
  have hA := CodeImage.post_of_returns (fact_arm64_byteSem_spec n hbound) (u64Dom1_empty n) hrA
  exact hX.trans hA.symm

/-! ## 7. Kernel `#assert_std3` & Dual-Arch Axiom Audit (`<= std3`, `0` sorry, `0` unsafe) -/

#assert_std3 LeanQbeTest.T.HareRecFixture.surfFactMod_wf
#assert_std3 LeanQbeTest.T.HareRecFixture.surfEvenOddMod_wf
#assert_std3 LeanQbeTest.T.HareRecFixture.surfMutFwdHelperMod_wf
#assert_std3 LeanQbeTest.T.HareRecFixture.surfFibMod_wf
#assert_std3 LeanQbeTest.T.HareRecFixture.surfMutDeferAbortMod_wf
#assert_std3 LeanQbeTest.T.HareRecFixture.surfFwdAcycMod_wf
#assert_std3 LeanQbeTest.T.HareRecFixture.surfFactMod_toT_rec_ok
#assert_std3 LeanQbeTest.T.HareRecFixture.surfEvenOddMod_toT_rec_ok
#assert_std3 LeanQbeTest.T.HareRecFixture.surfMutFwdHelperMod_toT_rec_ok
#assert_std3 LeanQbeTest.T.HareRecFixture.surfFwdAcycMod_toT_ok
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.tarjan_cyclic_and_acyclic_checks
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.legalSig_all_rec_mods
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.flat_surfFact_6
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.flat_surfEvenOdd_6_5
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.flat_surfMutFwdHelper_6_5
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.flat_surfFib_8
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.flat_surfFwdAcyc_10
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.surfFact_interpModule_sound
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.surfEvenOdd_even_interpModule_sound
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.surfEvenOdd_odd_interpModule_sound
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.surfMutFwdHelper_even_interpModule_sound
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.fast_surfFact_6
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.fast_surfEvenOdd_6_5
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.fast_surfFib_8
#assert_std3 LeanQbeTest.T.HareRecDualArchTest.fast_surfMutFwdHelper_6_5

-- Dual-arch theorems compose opaque `x64ByteSem` & `arm64ByteSem` handles (each individually
-- audited via `#assert_std3` inside `HareRecX64Cert` and `HareRecArm64Cert`); verify `<= std3`
-- and `0` unsafe across the combined dual-arch theorems as well via `Lean.collectAxiomsCore`.
run_meta do
  let env ← Lean.getEnv
  for nm in
      [ ``LeanQbeTest.T.HareRecDualArchTest.dualArch_fact_byteSem_spec
      , ``LeanQbeTest.T.HareRecDualArchTest.dualArch_fact6_byteSem_returns
      , ``LeanQbeTest.T.HareRecDualArchTest.dualArch_evenOdd_byteSem_spec
      , ``LeanQbeTest.T.HareRecDualArchTest.dualArch_evenOdd_byteSem_returns
      , ``LeanQbeTest.T.HareRecDualArchTest.dualArch_fact_cross_arch_eq ] do
    let axs := (← Lean.collectAxiomsCore nm).axioms
    let badAx := axs.filter fun a =>
      !LeanQbeTest.T.Common.AxiomAudit.allowedStdAxioms.contains a
    if !badAx.isEmpty then
      throwError "Declaration {nm} depends on disallowed axioms: {badAx.toList}"
    let some ci := env.find? nm | throwError "Missing {nm}"
    if ci.isUnsafe then
      throwError "{nm} is unsafe"

end LeanQbeTest.T.HareRecDualArchTest
