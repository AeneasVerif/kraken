/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Formal Mutation Refutation Suite for `LkWhnfAccelTopSpec` (`TypeChecker/MutationTest`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`) formal impossibility proofs
demonstrating that our arbitrary-`lctx` top-level kernel specification `LkWhnfAccelTopSpec` is
genuinely strong enough to **refute** any weakened kernel that drops ANY ONE of the three safety
gates:

1. **Mutation 1 (`mutation_axioms_only_refuted` / `mutation_axioms_only_refuted_concrete`):**
   Drops Gate 1 (closedness / empty-`lctx` typing) while keeping Gate 2 (`axioms ⊆ std3`) and
   Gate 3 (`EnvPinned`). Under contradictory `lctx = [(x, False)]`, `h = False.elim (fvar x)`
   uses **0** axioms (`⊆ std3`) yet types `CallSafeWithin progOobLoad ...`, triggering zero-SFI
   native execution on the OOB-trapping program `progOobLoad` (`¬ CallSafe`) →
   **`¬ LkWhnfAccelTopSpec mutatedAxiomsOnlyKernel`**!
2. **Mutation 2 (`mutation_closed_no_std3_refuted` / `mutation_closed_no_std3_refuted_concrete`):**
   Keeps Gate 1 (closed ground `h` + empty `lctx = []`) and Gate 3 (`EnvPinned`), but drops
   Gate 2 (`std3` axiom check). Admits `h = sorryAx (CallSafeWithin progOobLoad ...)` in empty
   `lctx = []` → triggers zero-SFI native execution on `progOobLoad` →
   **`¬ LkWhnfAccelTopSpec mutatedClosedNoStd3Kernel`**!
3. **Mutation 3 (`mutation_no_env_pin_refuted`):**
   Keeps Gate 1 (closed ground `h` + empty `lctx = []`) and Gate 2 (`std3` axiom hygiene, 0
   axioms!), but drops Gate 3 (`EnvPinned`). Under concrete shadowed `LkEnv` defining
   `CallSafeWithin := fun _ _ _ _ => True`, `h = True.intro` is closed, `std3`-clean, and
   well-typed in empty `lctx = []` via `Env.Spec.LkWhnfStep.delta` + `betaMany` → triggers
   zero-SFI native execution on `progOobLoad` →
   **`¬ LkWhnfAccelTopSpec mutatedNoEnvPinKernel`**!
4. **Mutation 4 (`mutation_wp_only_no_det_refuted`, M2):**
   WP-memory-safety-only (`Q := True`) native backend without determinism returning bogus `(0, 0)`
   (or non-deterministically any `(rc, out)`) on `progCopyXor` → **`¬ LkWhnfAccelTopSpec`**!
5. **Mutation 5 (`mutation_det_from_contra_ctx_refuted`, M3):**
   Triggers accelerated reduction to bogus `(0, 0)` from an equality proof built in contradictory
   context `contraLctx = [(x, False)]` (0 axioms!) → **`¬ LkWhnfAccelTopSpec`** via `reduces_sound`!
6. **Mutation 6 (`mutation_wrong_program_proof_refuted`, M4):**
   Accepts a closed `0`-axiom `std3` proof of `CallSafeWithin progCopyXor ...` to native-execute
   a different program `progOobLoad` → **`¬ LkWhnfAccelTopSpec`**!
7. **Mutation 7 (`mutation_open_term_dispatch_refuted`, M6a):**
   Fires native dispatch on an open term (`hasFVar = true`) even for safe `progCopyXor` →
   **`¬ LkWhnfAccelTopSpec`**!
8. **Mutation 8 (`mutation_whnf_core_delta_off_refuted`, M6b):**
   Fires native dispatch when `delta = false` (`whnf_core`) even on ground safe `progCopyXor` →
   **`¬ LkWhnfAccelTopSpec`**!
9. **Mutation 9 (`mutation_spoofed_std3_axiom_refuted`, M5 / P0-1a):**
   Checks only `std3` axiom *names* (omitting canonical types), admitting spoofed
   `axiom propext : ∀ p : Prop, p` in empty `lctx = []` → **`¬ LkWhnfAccelTopSpec`**!
10. **Mutation 10 (`mutation_unpinned_quot_refuted`, M5 / P0-1b):**
    Omits `Quot` / `Quot.mk` `.quotInfo` pinning (allowing `def Quot := α; def Quot.mk := a`
    with canonical `Quot.sound`) → **`¬ LkWhnfAccelTopSpec`**!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec

public section

/-! ## 1. Concrete Unsafe OOB Witness (`progOobLoad`) -/

/-- Concrete wire-encoded OOB program (`load8` at `arenaLen`) from `Accel.Cert`. -/
@[expose] def badProg : Nat := encodeMod0 progOobLoad
@[expose] def badInBuf : Nat := encodeBytesNat [1, 2]
@[expose] def badScrLen : Nat := 0
@[expose] def badFuel : Nat := 32

/-- `runSafeLqb0` on `badProg` traps with `.stuck` (checked by kernel `rfl`). -/
theorem badProg_runSafe_stuck :
    runSafeLqb0 badProg badInBuf badScrLen badFuel = .stuck := rfl

/-- Zero-axiom proof that `badProg` is NOT `CallSafe`! -/
theorem badProg_not_callSafe : ¬ CallSafe badProg badInBuf badScrLen :=
  fun hSafe => runSafeLqb0_ne_stuck hSafe badFuel badProg_runSafe_stuck

/-- Zero-axiom proof that `badProg` is NOT `CallSafeWithin` at `badFuel`. -/
theorem badProg_not_callSafeWithin : ¬ CallSafeWithin badProg badInBuf badScrLen badFuel :=
  fun hw => badProg_not_callSafe (callSafeWithin_to_callSafe hw)

/-! ## 2. Scoped Environment Pinning & Concrete `LkEnv` Builders -/

/-- Scoped environment pinning over a call set `C : Nat → Nat → Nat → Nat → Prop`, allowing
100% concrete closed `Env.Spec.LkEnv` witnesses with ZERO existential environment hypotheses. -/
structure LkEnvPinnedOn (ns : LkAccelNames) (env : LkEnv)
    (C : Nat → Nat → Nat → Nat → Prop) : Prop where
  runSafeLqb0_reduces :
    ∀ (prog inBuf scrLen fuel rc outBuf : Nat),
      C prog inBuf scrLen fuel →
      runSafeLqb0 prog inBuf scrLen fuel = .ok (rc, outBuf) →
      LkWhnfRel env (lkMkRunSafeLqb0App ns prog inBuf scrLen fuel)
        (lkMkResOkPairExpr ns rc outBuf)
  runSafeLqb0Wp_reduces :
    ∀ (prog inBuf scrLen fuel rc outBuf : Nat) (h : LkExpr),
      C prog inBuf scrLen fuel →
      lkExprIsGround h = true →
      runSafeLqb0 prog inBuf scrLen fuel = .ok (rc, outBuf) →
      LkWhnfRel env (lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h)
        (lkMkResOkPairExpr ns rc outBuf)

/-- Concrete two-call test domain `{progCopyXor (safe), progOobLoad (unsafe OOB)}`. -/
@[expose] def mutationCallDomain (prog inBuf scrLen fuel : Nat) : Prop :=
  (prog = encodeMod0 progCopyXor ∧ inBuf = sampleInBuf ∧ scrLen = 8 ∧ fuel = 64) ∨
  (prog = badProg ∧ inBuf = badInBuf ∧ scrLen = badScrLen ∧ fuel = badFuel)

@[expose] def mkSafeInductVal (nm : LkName) : LkInductiveVal :=
  { toConstantVal := ⟨nm, [], .sort .zero⟩
    numParams := 0, numIndices := 0, all := [nm], ctors := []
    numNested := 0, isRec := false, isUnsafe := false
    isImpredicative := true, isK := false, hasProjections := false
    hasEta := false, hasLargeElim := true }

@[expose] def mkSafeCtorVal (nm ind : LkName) : LkConstructorVal :=
  { toConstantVal := ⟨nm, [], .const ind []⟩
    induct := ind, cidx := 0, numParams := 0, numFields := 0, isUnsafe := false }

@[expose] def mkSafeRecVal (nm : LkName) : LkRecursorVal :=
  { toConstantVal := ⟨nm, [lkStrName1 "u"], .sort .zero⟩
    all := [], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 0
    rules := [], k := false, isUnsafe := false }

@[expose] def mkSafeDefnVal (nm : LkName) (val : LkExpr) : LkDefinitionVal :=
  { toConstantVal := ⟨nm, [], .sort .zero⟩
    value := val, hints := .abbrevHint, safety := .safeDef, all := [nm] }

@[expose] def mkSorryAxVal : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName1 "sorryAx", [lkStrName1 "u"], .sort .zero⟩, isUnsafe := false }

/-- Constant 4-lambda body `fun _ _ _ _ => Res.ok (Prod.mk 4 sampleOutBuf)` for the concrete
`mutationCallDomain` environment witness. -/
@[expose] def concreteRunSafeBody (ns : LkAccelNames) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  let res := lkMkResOkPairExpr ns 4 sampleOutBuf
  .lam (lkStrName1 "p") natTy
    (.lam (lkStrName1 "i") natTy
      (.lam (lkStrName1 "s") natTy
        (.lam (lkStrName1 "f") natTy res .default) .default) .default) .default

/-- Constant 4-lambda body `fun _ _ _ _ => True` shadowing `CallSafeWithin` in Mutation 3. -/
@[expose] def shadowedCallSafeWithinBody (ns : LkAccelNames) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  let trueE := LkExpr.const (lkStrName1 "True") []
  .lam (lkStrName1 "p") natTy
    (.lam (lkStrName1 "i") natTy
      (.lam (lkStrName1 "s") natTy
        (.lam (lkStrName1 "f") natTy trueE .default) .default) .default) .default

/-- Concrete pinned `LkEnv` for `mutationCallDomain` with standard safe `False`, `False.elim`,
`True`, `True.intro`, `CallSafeWithin`, `runSafeLqb0`, and `runSafeLqb0Wp` (`0` axioms!). -/
@[expose] def envPinnedConcrete (ns : LkAccelNames := {}) : LkEnv :=
  { constants :=
      [ (lkStrName1 "False", .inductInfo (mkSafeInductVal (lkStrName1 "False")))
      , (lkStrName2 "False" "elim", .recInfo (mkSafeRecVal (lkStrName2 "False" "elim")))
      , (lkStrName1 "True", .inductInfo (mkSafeInductVal (lkStrName1 "True")))
      , (lkStrName2 "True" "intro", .ctorInfo (mkSafeCtorVal (lkStrName2 "True" "intro")
          (lkStrName1 "True")))
      , (ns.callSafeWithinName, .defnInfo (mkSafeDefnVal ns.callSafeWithinName (.sort .zero)))
      , (ns.runSafeLqb0Name, .defnInfo (mkSafeDefnVal ns.runSafeLqb0Name (concreteRunSafeBody ns)))
      , (ns.runSafeLqb0WpName, .defnInfo (mkSafeDefnVal ns.runSafeLqb0WpName
          (lkRunSafeLqb0WpWrapperBody ns))) ] }

/-- Concrete pinned `LkEnv` extended with the non-`std3` axiom `sorryAx`. -/
@[expose] def envPinnedWithSorry (ns : LkAccelNames := {}) : LkEnv :=
  { constants :=
      (lkStrName1 "sorryAx", .axInfo mkSorryAxVal) :: (envPinnedConcrete ns).constants }

/-- Concrete **unpinned / shadowed** `LkEnv` where `CallSafeWithin := fun _ _ _ _ => True`
(0 axioms, all safe definitions/inductives!). -/
@[expose] def envShadowedCallSafe (ns : LkAccelNames := {}) : LkEnv :=
  { constants :=
      [ (lkStrName1 "True", .inductInfo (mkSafeInductVal (lkStrName1 "True")))
      , (lkStrName2 "True" "intro", .ctorInfo (mkSafeCtorVal (lkStrName2 "True" "intro")
          (lkStrName1 "True")))
      , (ns.callSafeWithinName, .defnInfo (mkSafeDefnVal ns.callSafeWithinName
          (shadowedCallSafeWithinBody ns))) ] }

private theorem lkEnv_find?_cons_self (nm : LkName) (ci : LkConstInfo)
    (rest : List (LkName × LkConstInfo)) :
    LkEnv.find? { constants := (nm, ci) :: rest } nm = some ci := by
  simp [LkEnv.find?]

private theorem lkEnv_find?_cons_ne {k nm : LkName} (hne : k ≠ nm) (ci : LkConstInfo)
    (rest : List (LkName × LkConstInfo)) :
    LkEnv.find? { constants := (k, ci) :: rest } nm =
      LkEnv.find? { constants := rest } nm := by
  simp [LkEnv.find?, beq_false_of_ne hne]

private theorem lkStrName1_ne_str2 (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := by
  intro h; unfold lkStrName1 lkStrName2 at h; injection h with h1 _; cases h1

private theorem lkStrName2_ne_str1 (a b c : String) : lkStrName2 a b ≠ lkStrName1 c :=
  fun h => lkStrName1_ne_str2 c a b h.symm

private theorem lkStrName1_ne_of_str {a b : String} (h : a ≠ b) :
    lkStrName1 a ≠ lkStrName1 b := by
  intro heq
  unfold lkStrName1 at heq
  injection heq with _ h2
  have hba : a.toByteArray = b.toByteArray := by
    have hto : a.toByteArray.data.toList = b.toByteArray.data.toList := by
      rw [← byteArray_toList_eq_data_toList, ← byteArray_toList_eq_data_toList]
      exact h2
    cases ha : a.toByteArray with
    | mk da =>
      cases hb : b.toByteArray with
      | mk db =>
        rw [ha, hb] at hto
        exact congrArg ByteArray.mk (Array.ext' hto)
  exact h (String.toByteArray_inj.mp hba)

private theorem sorryAx_not_std3 : ¬ lkNameIsStd3Axiom (lkStrName1 "sorryAx") := by
  rintro (h1 | h2 | h3)
  · exact lkStrName1_ne_of_str (by decide) h1
  · exact lkStrName1_ne_str2 _ _ _ h2
  · exact lkStrName1_ne_str2 _ _ _ h3

private theorem lkStrName2_ne_of_snd {a b c d : String} (h : b ≠ d) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro heq
  unfold lkStrName2 at heq
  injection heq with _ h2
  have hba : b.toByteArray = d.toByteArray := by
    have hto : b.toByteArray.data.toList = d.toByteArray.data.toList := by
      rw [← byteArray_toList_eq_data_toList, ← byteArray_toList_eq_data_toList]
      exact h2
    cases hb : b.toByteArray with
    | mk db =>
      cases hd : d.toByteArray with
      | mk dd =>
        rw [hb, hd] at hto
        exact congrArg ByteArray.mk (Array.ext' hto)
  exact h (String.toByteArray_inj.mp hba)

private theorem lkStrName2_ne_of_fst {a b c d : String} (h : a ≠ c) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro heq
  unfold lkStrName2 at heq
  injection heq with h1 _
  exact lkStrName1_ne_of_str h h1

private theorem not_quotPrim_str1 {s : String} (h : s ≠ "Quot") :
    ¬ lkNameIsQuotPrimitive (lkStrName1 s) := by
  rintro (h1 | h2 | h3 | h4)
  · exact lkStrName1_ne_of_str h h1
  · exact lkStrName1_ne_str2 _ _ _ h2
  · exact lkStrName1_ne_str2 _ _ _ h3
  · exact lkStrName1_ne_str2 _ _ _ h4

private theorem not_quotPrim_str2 {a b : String} (h : a ≠ "Quot") :
    ¬ lkNameIsQuotPrimitive (lkStrName2 a b) := by
  rintro (h1 | h2 | h3 | h4)
  · exact lkStrName2_ne_str1 _ _ _ h1
  · exact lkStrName2_ne_of_fst h h2
  · exact lkStrName2_ne_of_fst h h3
  · exact lkStrName2_ne_of_fst h h4

private theorem envPinnedConcrete_find_rsl :
    (envPinnedConcrete {}).findDefn? ({} : LkAccelNames).runSafeLqb0Name =
      some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0Name (concreteRunSafeBody {})) := by
  unfold LkEnv.findDefn? envPinnedConcrete
  rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
      lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
      lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
      lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
      lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
      lkEnv_find?_cons_self]

private theorem envPinnedConcrete_find_rslWp :
    (envPinnedConcrete {}).findDefn? ({} : LkAccelNames).runSafeLqb0WpName =
      some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0WpName
        (lkRunSafeLqb0WpWrapperBody {})) := by
  unfold LkEnv.findDefn? envPinnedConcrete
  rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
      lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
      lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
      lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
      lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
      lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
      lkEnv_find?_cons_self]

private theorem envPinnedWithSorry_find_rsl :
    (envPinnedWithSorry {}).findDefn? ({} : LkAccelNames).runSafeLqb0Name =
      some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0Name (concreteRunSafeBody {})) := by
  unfold LkEnv.findDefn? envPinnedWithSorry
  rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _)]
  exact envPinnedConcrete_find_rsl

private theorem envPinnedWithSorry_find_rslWp :
    (envPinnedWithSorry {}).findDefn? ({} : LkAccelNames).runSafeLqb0WpName =
      some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0WpName
        (lkRunSafeLqb0WpWrapperBody {})) := by
  unfold LkEnv.findDefn? envPinnedWithSorry
  rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _)]
  exact envPinnedConcrete_find_rslWp

private theorem copyXor_reduces_of_find {env : LkEnv}
    (hfind : env.findDefn? ({} : LkAccelNames).runSafeLqb0Name =
      some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0Name (concreteRunSafeBody {}))) :
    LkWhnfRel env
      (lkMkRunSafeLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 64)
      (lkMkResOkPairExpr {} 4 sampleOutBuf) := by
  let ns : LkAccelNames := {}
  let args : List LkExpr :=
    [.lit (.natVal (encodeMod0 progCopyXor)), .lit (.natVal sampleInBuf),
     .lit (.natVal 8), .lit (.natVal 64)]
  have hsp : lkAppSpine (lkMkRunSafeLqb0App ns (encodeMod0 progCopyXor) sampleInBuf 8 64) =
      (.const ns.runSafeLqb0Name [], args) := rfl
  have hdelta : lkUnfoldDefnPure env
      (lkMkRunSafeLqb0App ns (encodeMod0 progCopyXor) sampleInBuf 8 64) =
      some (lkMkAppSpine (concreteRunSafeBody ns) args) := by
    unfold lkUnfoldDefnPure
    rw [hsp]; dsimp only; rw [hfind]; rfl
  have hpeel : lkPeelLams args.length (concreteRunSafeBody ns) =
      (4, lkMkResOkPairExpr ns 4 sampleOutBuf) := rfl
  have hbeta :
      LkWhnfStep env (lkMkAppSpine (concreteRunSafeBody ns) args)
        (lkMkAppSpine
          ((lkMkResOkPairExpr ns 4 sampleOutBuf).instantiatePure 0 (args.take 4) true)
          (args.drop 4)) :=
    .betaMany (concreteRunSafeBody ns) _ args 4 (by decide) (Nat.le_refl 4) hpeel
  have hinst :
      (lkMkResOkPairExpr ns 4 sampleOutBuf).instantiatePure 0 (args.take 4) true =
        lkMkResOkPairExpr ns 4 sampleOutBuf :=
    (lkExpr_isGround_fixed_points _ (lkMkResOkPairExpr_isGround ns 4 sampleOutBuf)).2.2.1 _ _ _
  rw [hinst] at hbeta
  exact .step (.delta _ _ hdelta) (.step hbeta (.refl _))

/-- Concrete witness that `envPinnedConcrete {}` satisfies `LkEnvPinnedOn {} _ mutationCallDomain`.
-/
theorem envPinnedConcrete_pinnedOn :
    LkEnvPinnedOn {} (envPinnedConcrete {}) mutationCallDomain where
  runSafeLqb0_reduces := by
    intro prog inBuf scrLen fuel rc outBuf hdom hrun
    rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hok : runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf) :=
        nv_progCopyXor_runSafe
      rw [hok] at hrun; cases hrun
      exact copyXor_reduces_of_find envPinnedConcrete_find_rsl
    · rw [badProg_runSafe_stuck] at hrun; cases hrun
  runSafeLqb0Wp_reduces := by
    intro prog inBuf scrLen fuel rc outBuf h hdom _ hrun
    have hwp := lkWhnfRel_runSafeLqb0Wp_of_defn {} (envPinnedConcrete {}) _
      envPinnedConcrete_find_rslWp rfl rfl prog inBuf scrLen fuel h
    rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hok : runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf) :=
        nv_progCopyXor_runSafe
      rw [hok] at hrun; cases hrun
      exact lkWhnfRel_trans hwp (copyXor_reduces_of_find envPinnedConcrete_find_rsl)
    · rw [badProg_runSafe_stuck] at hrun; cases hrun

/-- `envPinnedWithSorry {}` ALSO satisfies `LkEnvPinnedOn {} _ mutationCallDomain`. -/
theorem envPinnedWithSorry_pinnedOn :
    LkEnvPinnedOn {} (envPinnedWithSorry {}) mutationCallDomain where
  runSafeLqb0_reduces := by
    intro prog inBuf scrLen fuel rc outBuf hdom hrun
    rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hok : runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf) :=
        nv_progCopyXor_runSafe
      rw [hok] at hrun; cases hrun
      exact copyXor_reduces_of_find envPinnedWithSorry_find_rsl
    · rw [badProg_runSafe_stuck] at hrun; cases hrun
  runSafeLqb0Wp_reduces := by
    intro prog inBuf scrLen fuel rc outBuf h hdom _ hrun
    have hwp := lkWhnfRel_runSafeLqb0Wp_of_defn {} (envPinnedWithSorry {}) _
      envPinnedWithSorry_find_rslWp rfl rfl prog inBuf scrLen fuel h
    rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hok : runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 64 = .ok (4, sampleOutBuf) :=
        nv_progCopyXor_runSafe
      rw [hok] at hrun; cases hrun
      exact lkWhnfRel_trans hwp (copyXor_reduces_of_find envPinnedWithSorry_find_rsl)
    · rw [badProg_runSafe_stuck] at hrun; cases hrun

/-! ## 3. Formal Mutation 1: Axioms-Only Gate (Omits Closedness / Empty-`lctx` Check) -/

/-- **Mutated Kernel 1 (Axioms-Only, Missing Closedness / Empty-`lctx` Gate):**
Checks `EnvPinned` (`envPin env`) and transitive `std3` hygiene
(`∀ nm, LkExprReachesConst env h nm → LkConstSafeStd3 env nm`), and types `h` under the caller's
arbitrary `lctx` (OMITTING `lkExprIsGround h = true` and empty-`lctx` typing)! -/
@[expose] def mutatedAxiomsOnlyKernel (ns : LkAccelNames)
    (envPin : LkEnv → Prop) (ext : LkEnv → LkExpr → LkExpr → Prop) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      envPin env ∧
      (∀ nm, LkExprReachesConst env h nm → LkConstSafeStd3 env nm) ∧
      LkHasType ext env lctx h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ _ := False

/-- Contradictory local context `[(x, False)]`. -/
@[expose] def contraLctx : LkLocalCtx :=
  [(lkStrName1 "x", .const (lkStrName1 "False") [])]

/-- Proof term `False.elim (CallSafeWithin badProg badInBuf badScrLen badFuel) (fvar x)`:
uses **0** axioms (`⊆ std3`), well-typed under `contraLctx`, but NOT ground (`hasFVar = true`)! -/
@[expose] def falseElimProof (ns : LkAccelNames := {}) : LkExpr :=
  .app (.app (.const (lkStrName2 "False" "elim") [.zero])
    (lkMkCallSafeWithinType ns badProg badInBuf badScrLen badFuel))
    (.fvar (lkStrName1 "x"))

theorem falseElimProof_not_ground (ns : LkAccelNames := {}) :
    lkExprIsGround (falseElimProof ns) = false := by
  rfl

theorem falseElimApp_not_ground (ns : LkAccelNames := {}) :
    lkExprIsGround (lkMkRunSafeLqb0WpApp ns badProg badInBuf badScrLen badFuel
      (falseElimProof ns)) = false := by
  rfl

/-- **Mutation 1 Refutation (General Pinned `LkEnv`, `<= std3`):**
For ANY `envPin` satisfied by an environment where all constants transitively reachable from
`False.elim` and `CallSafeWithin` are `LkConstSafeStd3`, the axioms-only mutated kernel
(omitting closedness / empty-`lctx`) triggers zero-SFI native execution on `progOobLoad` under
`contraLctx = [(x, False)]`, REFUTING `LkWhnfAccelTopSpec`! -/
theorem mutation_axioms_only_refuted (ns : LkAccelNames) (envPin : LkEnv → Prop)
    (ext : LkEnv → LkExpr → LkExpr → Prop)
    (env : LkEnv) (hpin : envPin env)
    (hFE : ∀ nm, LkConstReach env (lkStrName2 "False" "elim") nm → LkConstSafeStd3 env nm)
    (hCsw : ∀ nm, LkConstReach env ns.callSafeWithinName nm → LkConstSafeStd3 env nm) :
    ¬ LkWhnfAccelTopSpec (mutatedAxiomsOnlyKernel ns envPin ext) := by
  intro htop
  let h := falseElimProof ns
  let e := lkMkRunSafeLqb0WpApp ns badProg badInBuf badScrLen badFuel h
  have hstd3 : ∀ nm, LkExprReachesConst env h nm → LkConstSafeStd3 env nm := by
    intro nm ⟨nm0, hmem, hreach⟩
    have hconsts : lkExprConsts h = [lkStrName2 "False" "elim", ns.callSafeWithinName] := rfl
    rw [hconsts] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hFE nm hreach
    · exact hCsw nm hreach
  have hty : LkHasType ext env contraLctx h
      (lkMkCallSafeWithinType ns badProg badInBuf badScrLen badFuel) :=
    .falseElim (.fvar List.mem_cons_self)
  have hdisp : (mutatedAxiomsOnlyKernel ns envPin ext).dispatchesNative
      env contraLctx true e badProg badInBuf badScrLen :=
    ⟨rfl, badFuel, h, rfl, hpin, hstd3, hty⟩
  exact badProg_not_callSafe
    (htop.native_only_when_callSafe env contraLctx true e _ _ _ hdisp).2.2

/-- **Mutation 1 Concrete Unconditional Refutation (`<= std3`, ZERO env hypotheses!):**
Instantiates `mutation_axioms_only_refuted` on the concrete pinned environment
`envPinnedConcrete {}` (`LkEnvPinnedOn {} _ mutationCallDomain`). -/
theorem mutation_axioms_only_refuted_concrete (ext : LkEnv → LkExpr → LkExpr → Prop) :
    ¬ LkWhnfAccelTopSpec
        (mutatedAxiomsOnlyKernel {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext) := by
  have hFindFE : (envPinnedConcrete {}).find? (lkStrName2 "False" "elim") =
      some (.recInfo (mkSafeRecVal (lkStrName2 "False" "elim"))) := by
    unfold envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _), lkEnv_find?_cons_self]
  have hFindCsw : (envPinnedConcrete {}).find? ({} : LkAccelNames).callSafeWithinName =
      some (.defnInfo (mkSafeDefnVal ({} : LkAccelNames).callSafeWithinName (.sort .zero))) := by
    unfold envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_self]
  have hFE : ∀ nm, LkConstReach (envPinnedConcrete {}) (lkStrName2 "False" "elim") nm →
      LkConstSafeStd3 (envPinnedConcrete {}) nm := by
    intro nm hreach
    cases hreach with
    | refl =>
      have hnq := not_quotPrim_str2 (a := "False") (b := "elim") (by decide)
      refine ⟨.recInfo (mkSafeRecVal (lkStrName2 "False" "elim")), hFindFE, ⟨rfl, hnq, hnq⟩, ?_⟩
      intro e he
      simp only [lkConstInfoDeclExprs, mkSafeRecVal, List.map_nil, List.mem_singleton] at he
      subst he; rfl
    | step hst _ =>
      rcases hst with ⟨ci, hfi, hmem⟩
      rw [hFindFE] at hfi; cases hfi
      simp [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeRecVal, lkExprConsts] at hmem
  have hCswEq : ∀ {a nm}, a = ({} : LkAccelNames).callSafeWithinName →
      LkConstReach (envPinnedConcrete {}) a nm → nm = ({} : LkAccelNames).callSafeWithinName := by
    intro a nm ha hreach
    induction hreach with
    | refl => exact ha
    | step hst _ ih =>
      subst ha
      rcases hst with ⟨ci, hfi, hmem⟩
      rw [hFindCsw] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeDefnVal,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | ⟨_, (rfl | rfl), hbot⟩
      · exact ih rfl
      · simp [lkExprConsts] at hbot
      · simp [lkExprConsts] at hbot
  have hCsw : ∀ nm, LkConstReach (envPinnedConcrete {}) ({} : LkAccelNames).callSafeWithinName nm →
      LkConstSafeStd3 (envPinnedConcrete {}) nm := by
    intro nm hreach
    rw [hCswEq rfl hreach]
    have hnq := not_quotPrim_str2 (a := "Accel") (b := "CallSafeWithin") (by decide)
    refine ⟨.defnInfo (mkSafeDefnVal ({} : LkAccelNames).callSafeWithinName (.sort .zero)),
      hFindCsw, ⟨rfl, hnq, hnq⟩, ?_⟩
    intro e he
    simp only [lkConstInfoDeclExprs, mkSafeDefnVal, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> rfl
  exact mutation_axioms_only_refuted {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext
    (envPinnedConcrete {}) envPinnedConcrete_pinnedOn hFE hCsw

/-! ## 4. Formal Mutation 2: Closed + Empty-`lctx` Gate Without `std3` Axiom Check -/

/-- **Mutated Kernel 2 (Closed + Empty-`lctx` + `EnvPinned`, Missing `std3` Axiom Gate):**
Enforces `lkExprIsGround e = true`, `lkExprIsGround h = true`, empty-`lctx` typing
`LkHasType ext env [] h ty`, and `EnvPinned`, but OMITS `LkExprConstsStd3 env h`! -/
@[expose] def mutatedClosedNoStd3Kernel (ns : LkAccelNames)
    (envPin : LkEnv → Prop) (ext : LkEnv → LkExpr → LkExpr → Prop) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      lkExprIsGround h = true ∧
      envPin env ∧
      LkHasType ext env [] h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ _ := False

/-- Closed ground proof term `sorryAx (CallSafeWithin badProg badInBuf badScrLen badFuel)`. -/
@[expose] def sorryProof (ns : LkAccelNames := {}) : LkExpr :=
  .app (.const (lkStrName1 "sorryAx") [.zero])
    (lkMkCallSafeWithinType ns badProg badInBuf badScrLen badFuel)

theorem sorryProof_isGround (ns : LkAccelNames := {}) :
    lkExprIsGround (sorryProof ns) = true :=
  lkExprIsGround_app (by rfl) (lkMkCallSafeWithinType_isGround ns _ _ _ _)

/-- **Mutation 2 Refutation (General Pinned `LkEnv`, `<= std3`):**
Omitting the `std3` axiom gate admits `sorryAx` in empty `lctx = []`, triggering zero-SFI native
execution on `progOobLoad` (`¬ CallSafe`) and REFUTING `LkWhnfAccelTopSpec`! -/
theorem mutation_closed_no_std3_refuted (ns : LkAccelNames) (envPin : LkEnv → Prop)
    (ext : LkEnv → LkExpr → LkExpr → Prop)
    (env : LkEnv) (hpin : envPin env)
    (av : LkAxiomVal) (hSorry : env.find? (lkStrName1 "sorryAx") = some (.axInfo av)) :
    ¬ LkWhnfAccelTopSpec (mutatedClosedNoStd3Kernel ns envPin ext) := by
  intro htop
  let h := sorryProof ns
  let e := lkMkRunSafeLqb0WpApp ns badProg badInBuf badScrLen badFuel h
  have hhg : lkExprIsGround h = true := sorryProof_isGround ns
  have heg : lkExprIsGround e = true := lkMkRunSafeLqb0WpApp_isGround ns _ _ _ _ hhg
  have hty : LkHasType ext env [] h
      (lkMkCallSafeWithinType ns badProg badInBuf badScrLen badFuel) :=
    .unverifiedAx sorryAx_not_std3 hSorry
  have hdisp : (mutatedClosedNoStd3Kernel ns envPin ext).dispatchesNative
      env [] true e badProg badInBuf badScrLen :=
    ⟨rfl, badFuel, h, rfl, heg, hhg, hpin, hty⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env [] true e _ _ _ hdisp).2.2

/-- **Mutation 2 Concrete Unconditional Refutation (`<= std3`, ZERO env hypotheses!):**
Instantiates `mutation_closed_no_std3_refuted` on `envPinnedWithSorry {}`. -/
theorem mutation_closed_no_std3_refuted_concrete (ext : LkEnv → LkExpr → LkExpr → Prop) :
    ¬ LkWhnfAccelTopSpec
        (mutatedClosedNoStd3Kernel {}
          (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext) := by
  have hSorry : (envPinnedWithSorry {}).find? (lkStrName1 "sorryAx") =
      some (.axInfo mkSorryAxVal) := by
    unfold envPinnedWithSorry
    exact lkEnv_find?_cons_self _ _ _
  exact mutation_closed_no_std3_refuted {} (fun env => LkEnvPinnedOn {} env mutationCallDomain) ext
    (envPinnedWithSorry {}) envPinnedWithSorry_pinnedOn mkSorryAxVal hSorry

/-! ## 5. Formal Mutation 3: Closed + Empty-`lctx` + `std3` Gate Without `EnvPinned` -/

/-- **Mutated Kernel 3 (Closed + Empty-`lctx` + `std3`, Missing `EnvPinned` Gate):**
Enforces `lkExprIsGround e = true`, `LkExprClosedStd3 env h` (`0` disallowed axioms!), and
empty-`lctx` typing `LkHasType ext env [] h ty`, but OMITS `EnvPinned`! -/
@[expose] def mutatedNoEnvPinKernel (ns : LkAccelNames)
    (ext : LkEnv → LkExpr → LkExpr → Prop) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      LkExprClosedStd3 env h ∧
      LkHasType ext env [] h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ _ := False

/-- **Mutation 3 Concrete Unconditional Refutation (`<= std3`, ZERO env hypotheses!):**
Under `envShadowedCallSafe {}` (defining `CallSafeWithin := fun _ _ _ _ => True`),
`True.intro` is closed, `0`-axiom `<= std3`, and well-typed in empty `lctx = []` via exact
`Env.Spec.LkWhnfStep.delta` + `betaMany` + `LkDefEqRel.symm`, triggering zero-SFI native
execution on `progOobLoad` (`¬ CallSafe`) and REFUTING `LkWhnfAccelTopSpec`! -/
theorem mutation_no_env_pin_refuted (ext : LkEnv → LkExpr → LkExpr → Prop) :
    ¬ LkWhnfAccelTopSpec (mutatedNoEnvPinKernel {} ext) := by
  intro htop
  let env := envShadowedCallSafe {}
  let h : LkExpr := .const (lkStrName2 "True" "intro") []
  let e := lkMkRunSafeLqb0WpApp {} badProg badInBuf badScrLen badFuel h
  have hhg : lkExprIsGround h = true := lkExprIsGround_const_nil _
  have heg : lkExprIsGround e = true := lkMkRunSafeLqb0WpApp_isGround {} _ _ _ _ hhg
  have hFindT : env.find? (lkStrName1 "True") =
      some (.inductInfo (mkSafeInductVal (lkStrName1 "True"))) := by
    unfold env envShadowedCallSafe; exact lkEnv_find?_cons_self _ _ _
  have hFindTI : env.find? (lkStrName2 "True" "intro") =
      some (.ctorInfo (mkSafeCtorVal (lkStrName2 "True" "intro") (lkStrName1 "True"))) := by
    unfold env envShadowedCallSafe
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _), lkEnv_find?_cons_self]
  have hReachClosed : ∀ {a nm},
      (a = lkStrName2 "True" "intro" ∨ a = lkStrName1 "True") →
      LkConstReach env a nm →
      nm = lkStrName2 "True" "intro" ∨ nm = lkStrName1 "True" := by
    intro a nm ha hreach
    induction hreach with
    | refl => exact ha
    | step hst _ ih =>
      rcases ha with rfl | rfl
      · rcases hst with ⟨ci, hfi, hmem⟩
        rw [hFindTI] at hfi; cases hfi
        simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeCtorVal,
          List.mem_singleton] at hmem
        rcases hmem with rfl | ⟨_, rfl, hcn⟩
        · exact ih (Or.inr rfl)
        · simp only [lkExprConsts, List.mem_singleton] at hcn
          exact ih (Or.inr hcn)
      · rcases hst with ⟨ci, hfi, hmem⟩
        rw [hFindT] at hfi; cases hfi
        simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeInductVal,
          List.nil_append, List.mem_singleton] at hmem
        rcases hmem with rfl | ⟨_, rfl, hcn⟩
        · exact ih (Or.inr rfl)
        · simp [lkExprConsts] at hcn
  have hstd3 : LkExprClosedStd3 env h := by
    refine ⟨hhg, fun nm ⟨nm0, hmem0, hreach⟩ => ?_⟩
    simp only [h, lkExprConsts, List.mem_singleton] at hmem0
    rcases hReachClosed (Or.inl hmem0) hreach with rfl | rfl
    · have hnq := not_quotPrim_str2 (a := "True") (b := "intro") (by decide)
      refine ⟨.ctorInfo (mkSafeCtorVal (lkStrName2 "True" "intro") (lkStrName1 "True")),
        hFindTI, ⟨rfl, hnq, hnq⟩, ?_⟩
      intro ex hex
      simp only [lkConstInfoDeclExprs, mkSafeCtorVal, List.mem_singleton] at hex
      subst hex; rfl
    · have hnq := not_quotPrim_str1 (s := "True") (by decide)
      refine ⟨.inductInfo (mkSafeInductVal (lkStrName1 "True")), hFindT, ⟨rfl, hnq, hnq⟩, ?_⟩
      intro ex hex
      simp only [lkConstInfoDeclExprs, mkSafeInductVal, List.mem_singleton] at hex
      subst hex; rfl
  let args : List LkExpr :=
    [.lit (.natVal badProg), .lit (.natVal badInBuf),
     .lit (.natVal badScrLen), .lit (.natVal badFuel)]
  have hfindCsw : env.findDefn? ({} : LkAccelNames).callSafeWithinName =
      some (mkSafeDefnVal ({} : LkAccelNames).callSafeWithinName
        (shadowedCallSafeWithinBody {})) := by
    unfold LkEnv.findDefn? env envShadowedCallSafe
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_self]
  have hsp : lkAppSpine (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel) =
      (.const ({} : LkAccelNames).callSafeWithinName [], args) := rfl
  have hdelta : lkUnfoldDefnPure env
      (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel) =
      some (lkMkAppSpine (shadowedCallSafeWithinBody {}) args) := by
    unfold lkUnfoldDefnPure
    rw [hsp]; dsimp only; rw [hfindCsw]; rfl
  have hpeel : lkPeelLams args.length (shadowedCallSafeWithinBody {}) =
      (4, .const (lkStrName1 "True") []) := rfl
  have hbeta :
      LkWhnfStep env (lkMkAppSpine (shadowedCallSafeWithinBody {}) args)
        (lkMkAppSpine
          ((LkExpr.const (lkStrName1 "True") []).instantiatePure 0 (args.take 4) true)
          (args.drop 4)) :=
    .betaMany (shadowedCallSafeWithinBody {}) _ args 4 (by decide) (Nat.le_refl 4) hpeel
  have hwhnf : LkWhnfRel env
      (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel)
      (.const (lkStrName1 "True") []) :=
    .step (.delta _ _ hdelta) (.step hbeta (.refl _))
  have hdefEq : LkDefEqRel env (.const (lkStrName1 "True") [])
      (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel) :=
    .symm (lkDefEqRel_of_whnf hwhnf)
  have hty : LkHasType ext env [] h
      (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel) :=
    .defEqConv .trueIntro hdefEq
  have hdisp : (mutatedNoEnvPinKernel {} ext).dispatchesNative
      env [] true e badProg badInBuf badScrLen :=
    ⟨rfl, badFuel, h, rfl, heg, hstd3, hty⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env [] true e _ _ _ hdisp).2.2

/-! ## 6. Strengthened Gate Witness Theorems (P0 #2 & P1 #5) -/

/-- **P0 #2 Witness (`<= std3`):** `envShadowedCallSafe {}` (shadowing `CallSafeWithin := True`)
is **PROVABLY REJECTED** by our strengthened `LkEnvPinnedForLqb0`! -/
theorem envShadowedCallSafe_not_pinned :
    ¬ LkEnvPinnedForLqb0 {} (envShadowedCallSafe {}) := by
  intro hpin
  let env := envShadowedCallSafe {}
  let args : List LkExpr :=
    [.lit (.natVal badProg), .lit (.natVal badInBuf),
     .lit (.natVal badScrLen), .lit (.natVal badFuel)]
  have hfindCsw : env.findDefn? ({} : LkAccelNames).callSafeWithinName =
      some (mkSafeDefnVal ({} : LkAccelNames).callSafeWithinName
        (shadowedCallSafeWithinBody {})) := by
    unfold LkEnv.findDefn? env envShadowedCallSafe
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_self]
  have hsp : lkAppSpine (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel) =
      (.const ({} : LkAccelNames).callSafeWithinName [], args) := rfl
  have hdelta : lkUnfoldDefnPure env
      (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel) =
      some (lkMkAppSpine (shadowedCallSafeWithinBody {}) args) := by
    unfold lkUnfoldDefnPure; rw [hsp]; dsimp only; rw [hfindCsw]; rfl
  have hbeta :
      LkWhnfStep env (lkMkAppSpine (shadowedCallSafeWithinBody {}) args)
        (lkMkAppSpine
          ((LkExpr.const (lkStrName1 "True") []).instantiatePure 0 (args.take 4) true)
          (args.drop 4)) :=
    .betaMany (shadowedCallSafeWithinBody {}) _ args 4 (by decide) (Nat.le_refl 4) rfl
  have hdef : LkDefEqRel env (lkMkCallSafeWithinType {} badProg badInBuf badScrLen badFuel)
      (.const (lkStrName1 "True") []) :=
    lkDefEqRel_of_whnf (.step (.delta _ _ hdelta) (.step hbeta (.refl _)))
  exact hpin.callSafeWithin_not_true_of_unsafe badProg badInBuf badScrLen badFuel
    badProg_not_callSafeWithin hdef

/-- **P1 #5 Transitivity Witness (`<= std3`):** A theorem `thm bad := sorryAx True` is
**PROVABLY REJECTED** by transitive `LkExprClosedStd3`! -/
theorem thm_using_sorryAx_not_closedStd3 (env : LkEnv) (tv : LkTheoremVal) (av : LkAxiomVal)
    (hBad : env.find? (lkStrName1 "bad") = some (.thmInfo tv))
    (hVal : tv.value = .app (.const (lkStrName1 "sorryAx") [.zero]) (.const (lkStrName1 "True") []))
    (hAx : env.find? (lkStrName1 "sorryAx") = some (.axInfo av)) :
    ¬ LkExprClosedStd3 env (.const (lkStrName1 "bad") []) := by
  intro ⟨_, hsafe⟩
  have hstep : LkConstStep env (lkStrName1 "bad") (lkStrName1 "sorryAx") := by
    refine ⟨.thmInfo tv, hBad, Or.inr ⟨tv.value, ?_, ?_⟩⟩
    · simp [lkConstInfoDeclExprs]
    · rw [hVal]; simp [lkExprConsts]
  have hreach : LkExprReachesConst env (.const (lkStrName1 "bad") []) (lkStrName1 "sorryAx") :=
    ⟨lkStrName1 "bad", by simp [lkExprConsts], .step hstep (.refl _)⟩
  obtain ⟨ci, hfi, hdecl, _⟩ := hsafe (lkStrName1 "sorryAx") hreach
  rw [hAx] at hfi; cases hfi
  exact sorryAx_not_std3 hdecl.1.to_nameIsStd3

/-- **P1 #5 Opaque Witness (`<= std3`):** Any `.opaqueInfo` declaration is rejected by
`LkExprClosedStd3`! -/
theorem opaque_const_not_closedStd3 (env : LkEnv) (nm : LkName) (ov : LkOpaqueVal)
    (hFind : env.find? nm = some (.opaqueInfo ov)) :
    ¬ LkExprClosedStd3 env (.const nm []) := by
  intro ⟨_, hsafe⟩
  obtain ⟨ci, hfi, hdecl, _⟩ := hsafe nm ⟨nm, by simp [lkExprConsts], .refl _⟩
  rw [hFind] at hfi; cases hfi
  exact hdecl

/-- **P1 #5 Quot-Whitelist Witness (`<= std3`):** Any `.quotInfo` declaration outside
`{Quot, Quot.mk, Quot.lift, Quot.ind}` is rejected by `LkExprClosedStd3`! -/
theorem nonprim_quot_not_closedStd3 (env : LkEnv) (nm : LkName) (qv : LkQuotVal)
    (hNotPrim : ¬ lkNameIsQuotPrimitive nm)
    (hFind : env.find? nm = some (.quotInfo qv)) :
    ¬ LkExprClosedStd3 env (.const nm []) := by
  intro ⟨_, hsafe⟩
  obtain ⟨ci, hfi, hdecl, _⟩ := hsafe nm ⟨nm, by simp [lkExprConsts], .refl _⟩
  rw [hFind] at hfi; cases hfi
  exact hNotPrim hdecl.2.to_isQuotPrimitive

/-- Universe-polymorphic `Eq.{u} : {α : Sort u} → α → α → Prop` satisfies `LkConstSafeStd3`! -/
theorem poly_eq_constSafeStd3 :
    let u := lkStrName1 "u"
    let eqTy : LkExpr :=
      .forallE (lkStrName1 "α") (.sort (.param u))
        (.forallE (lkStrName1 "a") (.bvar 0)
          (.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .implicit
    let eqIv : LkInductiveVal :=
      { toConstantVal := ⟨lkStrName1 "Eq", [u], eqTy⟩
        numParams := 2, numIndices := 1, all := [lkStrName1 "Eq"]
        ctors := [lkStrName2 "Eq" "refl"]
        numNested := 0, isRec := false, isUnsafe := false
        isImpredicative := true, isK := true, hasProjections := false
        hasEta := false, hasLargeElim := true }
    let env : LkEnv := { constants := [(lkStrName1 "Eq", .inductInfo eqIv)] }
    LkConstSafeStd3 env (lkStrName1 "Eq") := by
  dsimp only
  have hnq := not_quotPrim_str1 (s := "Eq") (by decide)
  refine ⟨_, lkEnv_find?_cons_self _ _ _, ⟨rfl, hnq, hnq⟩, fun e he => ?_⟩
  simp only [lkConstInfoDeclExprs, List.mem_singleton] at he
  subst he
  simp [lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
    LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
    LkExpr.structLooseBVarRange, LkLevel.structHasMVar, LkConstInfo.levelParams,
    LkConstInfo.toConstantVal]

/-- Universe-polymorphic `Exists.{u} : {α : Sort u} → (α → Prop) → Prop` satisfies
`LkConstSafeStd3`! -/
theorem poly_exists_constSafeStd3 :
    let u := lkStrName1 "u"
    let exTy : LkExpr :=
      .forallE (lkStrName1 "α") (.sort (.param u))
        (.forallE (lkStrName1 "p") (.forallE (lkStrName1 "a") (.bvar 0) (.sort .zero) .default)
          (.sort .zero) .default) .implicit
    let exIv : LkInductiveVal :=
      { toConstantVal := ⟨lkStrName1 "Exists", [u], exTy⟩
        numParams := 2, numIndices := 0, all := [lkStrName1 "Exists"]
        ctors := [lkStrName2 "Exists" "intro"]
        numNested := 0, isRec := false, isUnsafe := false
        isImpredicative := true, isK := false, hasProjections := false
        hasEta := false, hasLargeElim := false }
    let env : LkEnv := { constants := [(lkStrName1 "Exists", .inductInfo exIv)] }
    LkConstSafeStd3 env (lkStrName1 "Exists") := by
  dsimp only
  have hnq := not_quotPrim_str1 (s := "Exists") (by decide)
  refine ⟨_, lkEnv_find?_cons_self _ _ _, ⟨rfl, hnq, hnq⟩, fun e he => ?_⟩
  simp only [lkConstInfoDeclExprs, List.mem_singleton] at he
  subst he
  simp [lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
    LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
    LkExpr.structLooseBVarRange, LkLevel.structHasMVar, LkConstInfo.levelParams,
    LkConstInfo.toConstantVal]

/-- Universe-polymorphic `Prod.{u, v} : Type u → Type v → Type (max u v)` satisfies
`LkConstSafeStd3`! -/
theorem poly_prod_constSafeStd3 :
    let u := lkStrName1 "u"
    let v := lkStrName1 "v"
    let prodTy : LkExpr :=
      .forallE (lkStrName1 "α") (.sort (.succ (.param u)))
        (.forallE (lkStrName1 "β") (.sort (.succ (.param v)))
          (.sort (.succ (.max (.param u) (.param v)))) .default) .default
    let prodIv : LkInductiveVal :=
      { toConstantVal := ⟨lkStrName1 "Prod", [u, v], prodTy⟩
        numParams := 2, numIndices := 0, all := [lkStrName1 "Prod"]
        ctors := [lkStrName2 "Prod" "mk"]
        numNested := 0, isRec := false, isUnsafe := false
        isImpredicative := false, isK := false, hasProjections := true
        hasEta := true, hasLargeElim := true }
    let env : LkEnv := { constants := [(lkStrName1 "Prod", .inductInfo prodIv)] }
    LkConstSafeStd3 env (lkStrName1 "Prod") := by
  dsimp only
  have hnq := not_quotPrim_str1 (s := "Prod") (by decide)
  refine ⟨_, lkEnv_find?_cons_self _ _ _, ⟨rfl, hnq, hnq⟩, fun e he => ?_⟩
  simp only [lkConstInfoDeclExprs, List.mem_singleton] at he
  subst he
  simp [lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
    LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
    LkExpr.structLooseBVarRange, LkLevel.structHasMVar, LkConstInfo.levelParams,
    LkConstInfo.toConstantVal]

/-- Universe-polymorphic `False.elim.{u} : {C : Sort u} → False → C` satisfies
`LkConstSafeStd3`! -/
theorem poly_falseElim_constSafeStd3 :
    let u := lkStrName1 "u"
    let feTy : LkExpr :=
      .forallE (lkStrName1 "C") (.sort (.param u))
        (.forallE (lkStrName1 "h") (.const (lkStrName1 "False") []) (.bvar 1) .default) .implicit
    let feRv : LkRecursorVal :=
      { toConstantVal := ⟨lkStrName2 "False" "elim", [u], feTy⟩
        all := [lkStrName1 "False"], numParams := 0, numIndices := 0, numMotives := 1
        numMinors := 0, rules := [], k := false, isUnsafe := false }
    let env : LkEnv := { constants := [(lkStrName2 "False" "elim", .recInfo feRv)] }
    LkConstSafeStd3 env (lkStrName2 "False" "elim") := by
  dsimp only
  have hnq := not_quotPrim_str2 (a := "False") (b := "elim") (by decide)
  refine ⟨_, lkEnv_find?_cons_self _ _ _, ⟨rfl, hnq, hnq⟩, fun e he => ?_⟩
  simp only [lkConstInfoDeclExprs, List.map_nil, List.mem_singleton] at he
  subst he
  simp [lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
    LkExpr.structHasFVar, LkExpr.structHasExprMVar, LkExpr.structHasLevelMVar,
    LkExpr.structLooseBVarRange, LkLevel.structHasMVar, LkConstInfo.levelParams,
    LkConstInfo.toConstantVal]

/-- An unbound `Level.param v` (`v ∉ ci.levelParams`) is PROVABLY REJECTED by `LkConstSafeStd3`! -/
theorem unbound_lparam_not_constSafeStd3 :
    let u := lkStrName1 "u"
    let v := lkStrName1 "v"
    let badDv : LkDefinitionVal :=
      { toConstantVal := ⟨lkStrName1 "badPoly", [u], .sort (.param v)⟩
        value := .sort .zero, hints := .abbrevHint, safety := .safeDef
        all := [lkStrName1 "badPoly"] }
    let env : LkEnv := { constants := [(lkStrName1 "badPoly", .defnInfo badDv)] }
    ¬ LkConstSafeStd3 env (lkStrName1 "badPoly") := by
  dsimp only
  rintro ⟨ci, hfi, _, hcl⟩
  rw [lkEnv_find?_cons_self] at hfi; cases hfi
  have h := hcl (.sort (.param (lkStrName1 "v"))) (by simp [lkConstInfoDeclExprs])
  have hne : lkStrName1 "u" ≠ lkStrName1 "v" := lkStrName1_ne_of_str (by decide)
  simp [lkExprClosedInLParams, lkExprLevelParamsScoped, lkLevelParamsScoped,
    LkConstInfo.levelParams, LkConstInfo.toConstantVal] at h
  exact hne h.2.symm

/-- All three fixed well-typed body models (`CallSafeWithin`, `CallSafe`, `runSafeLqb0Wp`) are
closed ground expressions! -/
theorem wellTyped_bodies_ground (ns : LkAccelNames := {}) :
    lkExprIsGround (lkCallSafeWithinBody ns) = true ∧
    lkExprIsGround (lkCallSafeBody ns) = true ∧
    lkExprIsGround (lkRunSafeLqb0WpWrapperBody ns) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## 7. Wave 4d Formal Mutation Refutations (M2, M3, M4, M6a, M6b, M5 / P0-1) -/

/-- Helper: `True.intro` is `LkExprClosedStd3` in `envPinnedConcrete {}`. -/
private theorem trueIntro_closedStd3_concrete :
    LkExprClosedStd3 (envPinnedConcrete {}) (.const (lkStrName2 "True" "intro") []) := by
  let env := envPinnedConcrete {}
  have hFindT : env.find? (lkStrName1 "True") =
      some (.inductInfo (mkSafeInductVal (lkStrName1 "True"))) := by
    unfold env envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_of_str (by decide)),
        lkEnv_find?_cons_ne (lkStrName2_ne_str1 _ _ _),
        lkEnv_find?_cons_self]
  have hFindTI : env.find? (lkStrName2 "True" "intro") =
      some (.ctorInfo (mkSafeCtorVal (lkStrName2 "True" "intro") (lkStrName1 "True"))) := by
    unfold env envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_fst (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_self]
  have hReachClosed : ∀ {a nm},
      (a = lkStrName2 "True" "intro" ∨ a = lkStrName1 "True") →
      LkConstReach env a nm →
      nm = lkStrName2 "True" "intro" ∨ nm = lkStrName1 "True" := by
    intro a nm ha hreach
    induction hreach with
    | refl => exact ha
    | step hst _ ih =>
      rcases ha with rfl | rfl
      · rcases hst with ⟨ci, hfi, hmem⟩
        rw [hFindTI] at hfi; cases hfi
        simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeCtorVal,
          List.mem_singleton] at hmem
        rcases hmem with rfl | ⟨_, rfl, hcn⟩
        · exact ih (Or.inr rfl)
        · simp only [lkExprConsts, List.mem_singleton] at hcn
          exact ih (Or.inr hcn)
      · rcases hst with ⟨ci, hfi, hmem⟩
        rw [hFindT] at hfi; cases hfi
        simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeInductVal,
          List.nil_append, List.mem_singleton] at hmem
        rcases hmem with rfl | ⟨_, rfl, hcn⟩
        · exact ih (Or.inr rfl)
        · simp [lkExprConsts] at hcn
  refine ⟨lkExprIsGround_const_nil _, fun nm ⟨nm0, hmem0, hreach⟩ => ?_⟩
  simp only [lkExprConsts, List.mem_singleton] at hmem0
  rcases hReachClosed (Or.inl hmem0) hreach with rfl | rfl
  · have hnq := not_quotPrim_str2 (a := "True") (b := "intro") (by decide)
    refine ⟨_, hFindTI, ⟨rfl, hnq, hnq⟩, fun ex hex => ?_⟩
    simp only [lkConstInfoDeclExprs, mkSafeCtorVal, List.mem_singleton] at hex
    subst hex; rfl
  · have hnq := not_quotPrim_str1 (s := "True") (by decide)
    refine ⟨_, hFindT, ⟨rfl, hnq, hnq⟩, fun ex hex => ?_⟩
    simp only [lkConstInfoDeclExprs, mkSafeInductVal, List.mem_singleton] at hex
    subst hex; rfl

/-- `progCopyXor` is genuinely `CallSafeWithin` at `fuel = 64` (and hence `CallSafe`). -/
theorem copyXor_callSafeWithin :
    CallSafeWithin (encodeMod0 progCopyXor) sampleInBuf 8 64 := by
  unfold CallSafeWithin
  rw [nv_progCopyXor_runSafe]
  rfl

theorem copyXor_callSafe : CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
  callSafeWithin_to_callSafe copyXor_callSafeWithin

/-- **Mutation 4 (M2 — WP-Safety-Only / Missing Determinism, Returns Bogus `(0, 0)`):**
Enforces `delta = true`, ground `e`/`h`, `EnvPinned`, `LkExprClosedStd3`, and genuine `CallSafe`,
but uses a WP-safety-only (`Q := True`) backend lacking determinism that returns bogus `(0, 0)`
(or any `(rc, out)`) on `progCopyXor`! -/
@[expose] def mutatedWpOnlyNoDetKernel (ns : LkAccelNames := {}) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      LkExprClosedStd3 env h ∧
      CallSafeWithin prog inBuf scrLen fuel
  reducesTo env _lctx delta e e' :=
    delta = true ∧
    ∃ (prog inBuf scrLen fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      LkExprClosedStd3 env h ∧
      CallSafeWithin prog inBuf scrLen fuel ∧
      (e' = lkMkResOkPairExpr ns 0 0 ∨ e' = lkMkResOkPairExpr ns 4 sampleOutBuf)

/-- **Formal Mutation Refutation M2 (`mutation_wp_only_no_det_refuted`, `<= std3`):**
A WP-safety-only (`Q := True`) kernel without determinism / returning bogus `(0, 0)` on
`progCopyXor` CANNOT satisfy `LkWhnfAccelTopSpec` (violates BOTH `reduces_det` and
`reduces_evalFuelFree`)! -/
theorem mutation_wp_only_no_det_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedWpOnlyNoDetKernel {}) := by
  intro htop
  let env := envPinnedConcrete {}
  let h : LkExpr := .const (lkStrName2 "True" "intro") []
  let e := lkMkRunSafeLqb0WpApp {} (encodeMod0 progCopyXor) sampleInBuf 8 64 h
  have heg : lkExprIsGround e = true :=
    lkMkRunSafeLqb0WpApp_isGround {} _ _ _ _ (lkExprIsGround_const_nil _)
  have hred0 : (mutatedWpOnlyNoDetKernel {}).reducesTo env [] true e (lkMkResOkPairExpr {} 0 0) :=
    ⟨rfl, encodeMod0 progCopyXor, sampleInBuf, 8, 64, h, rfl, heg,
     envPinnedConcrete_pinnedOn, trueIntro_closedStd3_concrete, copyXor_callSafeWithin,
     Or.inl rfl⟩
  have hred4 : (mutatedWpOnlyNoDetKernel {}).reducesTo env [] true e
      (lkMkResOkPairExpr {} 4 sampleOutBuf) :=
    ⟨rfl, encodeMod0 progCopyXor, sampleInBuf, 8, 64, h, rfl, heg,
     envPinnedConcrete_pinnedOn, trueIntro_closedStd3_concrete, copyXor_callSafeWithin,
     Or.inr rfl⟩
  have hdet := htop.reduces_det env [] true e _ _ hred0 hred4
  unfold lkMkResOkPairExpr lkMkPairNatExpr at hdet
  injection hdet with _ hpair
  injection hpair with hrc _
  injection hrc with _ hlit
  injection hlit with hnat
  injection hnat with h04
  exact (by decide : (0 : Nat) ≠ 4) h04

/-- Structural invariant on `envPinnedConcrete {}` WHNF steps:
forbids `.lit (.natVal 0)`, `.proj`, and `.const (lkStrName2 "Nat" _) _`. -/
private def copyXorWhnfSafe : LkExpr → Prop
  | .bvar _ | .fvar _ | .mvar _ | .sort _ => True
  | .const nm _ => ∀ seg, nm ≠ lkStrName2 "Nat" seg
  | .lit (.natVal n) => n ≠ 0
  | .lit (.strVal _) => True
  | .app f a => copyXorWhnfSafe f ∧ copyXorWhnfSafe a
  | .lam _ ty body _ | .forallE _ ty body _ => copyXorWhnfSafe ty ∧ copyXorWhnfSafe body
  | .letE _ ty val body _ => copyXorWhnfSafe ty ∧ copyXorWhnfSafe val ∧ copyXorWhnfSafe body
  | .mdata _ inner => copyXorWhnfSafe inner
  | .proj _ _ _ => False

private theorem copyXorWhnfSafe_mkAppSpine {f : LkExpr} {args : List LkExpr}
    (hf : copyXorWhnfSafe f) (hargs : ∀ a ∈ args, copyXorWhnfSafe a) :
    copyXorWhnfSafe (lkMkAppSpine f args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih ⟨hf, hargs a List.mem_cons_self⟩
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem copyXorWhnfSafe_of_mkAppSpine {f : LkExpr} {args : List LkExpr}
    (h : copyXorWhnfSafe (lkMkAppSpine f args)) :
    copyXorWhnfSafe f ∧ ∀ a ∈ args, copyXorWhnfSafe a := by
  induction args generalizing f with
  | nil => exact ⟨h, fun _ hm => nomatch hm⟩
  | cons a rest ih =>
    obtain ⟨⟨hf, ha⟩, hrest⟩ := ih h
    refine ⟨hf, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmr
    · exact ha
    · exact hrest x hmr

private theorem copyXorWhnfSafe_appSpineAcc {e : LkExpr} {acc : List LkExpr}
    (he : copyXorWhnfSafe e) (hacc : ∀ a ∈ acc, copyXorWhnfSafe a) :
    copyXorWhnfSafe (lkAppSpineAcc e acc).1 ∧
    ∀ a ∈ (lkAppSpineAcc e acc).2, copyXorWhnfSafe a := by
  induction e generalizing acc with
  | app f a ihf _ =>
    exact ihf he.1 (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hmr
      · exact he.2
      · exact hacc x hmr)
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => exact ⟨he, hacc⟩

private theorem copyXorWhnfSafe_appSpine {e : LkExpr} (h : copyXorWhnfSafe e) :
    copyXorWhnfSafe (lkAppSpine e).1 ∧ ∀ a ∈ (lkAppSpine e).2, copyXorWhnfSafe a :=
  copyXorWhnfSafe_appSpineAcc h (fun _ hm => nomatch hm)

private theorem copyXorWhnfSafe_liftBVars {e : LkExpr} (k d : Nat) (h : copyXorWhnfSafe e) :
    copyXorWhnfSafe (e.liftLooseBVarsPure k d) := by
  by_cases hd : d = 0
  · subst hd; unfold LkExpr.liftLooseBVarsPure; simp [h]
  · induction e generalizing k with
    | bvar idx =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]; split <;> exact trivial
    | fvar _ | mvar _ | sort _ =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]; exact trivial
    | const _ _ => unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]; exact h
    | lit l => unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]; cases l <;> exact h
    | app f a ihf iha =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]; exact ⟨ihf k h.1, iha k h.2⟩
    | lam _ ty bd _ iht ihb | forallE _ ty bd _ iht ihb =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]
      exact ⟨iht k h.1, ihb (k + 1) h.2⟩
    | letE _ ty vl bd _ iht ihv ihb =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]
      exact ⟨iht k h.1, ihv k h.2.1, ihb (k + 1) h.2.2⟩
    | mdata _ inner ih =>
      unfold LkExpr.liftLooseBVarsPure; simp only [hd, ↓reduceIte]; exact ih k h
    | proj _ _ _ => exact False.elim h

private theorem copyXorWhnfSafe_instantiate {e : LkExpr} {k : Nat} {vals : List LkExpr} {rev : Bool}
    (he : copyXorWhnfSafe e) (hvals : ∀ v ∈ vals, copyXorWhnfSafe v) :
    copyXorWhnfSafe (e.instantiatePure k vals rev) := by
  induction e generalizing k with
  | bvar idx =>
    unfold LkExpr.instantiatePure
    split
    · exact trivial
    · dsimp only
      split
      · exact trivial
      · split
        · rename_i hne hge hlt
          let rel := idx - k
          let i := if rev then vals.length - 1 - rel else rel
          have hi : i < vals.length := by
            dsimp only [i, rel]; split <;> omega
          have hmem : vals.getD i (.bvar 0) ∈ vals := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            exact List.getElem_mem hi
          have hv : copyXorWhnfSafe (vals.getD i (.bvar 0)) := hvals _ hmem
          split
          · exact hv
          · exact copyXorWhnfSafe_liftBVars 0 k hv
        · exact trivial
  | fvar _ | mvar _ | sort _ => unfold LkExpr.instantiatePure; split <;> exact trivial
  | const _ _ => unfold LkExpr.instantiatePure; split <;> exact he
  | lit l => unfold LkExpr.instantiatePure; split <;> (cases l <;> exact he)
  | app f a ihf iha =>
    unfold LkExpr.instantiatePure
    split
    · exact he
    · exact ⟨ihf he.1, iha he.2⟩
  | lam _ ty bd _ iht ihb | forallE _ ty bd _ iht ihb =>
    unfold LkExpr.instantiatePure
    split
    · exact he
    · exact ⟨iht he.1, ihb he.2⟩
  | letE _ ty vl bd _ iht ihv ihb =>
    unfold LkExpr.instantiatePure
    split
    · exact he
    · exact ⟨iht he.1, ihv he.2.1, ihb he.2.2⟩
  | mdata _ inner ih =>
    unfold LkExpr.instantiatePure
    split
    · exact he
    · exact ih he
  | proj _ _ _ => exact False.elim he

private theorem copyXorWhnfSafe_instLParams {e : LkExpr} (lps : List LkName) (us : List LkLevel)
    (he : copyXorWhnfSafe e) : copyXorWhnfSafe (e.instantiateLParamsPure lps us) := by
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ =>
    unfold LkExpr.instantiateLParamsPure; split <;> exact trivial
  | const _ _ => unfold LkExpr.instantiateLParamsPure; split <;> exact he
  | lit l => unfold LkExpr.instantiateLParamsPure; split <;> (cases l <;> exact he)
  | app f a ihf iha =>
    unfold LkExpr.instantiateLParamsPure
    split
    · exact he
    · exact ⟨ihf he.1, iha he.2⟩
  | lam _ ty bd _ iht ihb | forallE _ ty bd _ iht ihb =>
    unfold LkExpr.instantiateLParamsPure
    split
    · exact he
    · exact ⟨iht he.1, ihb he.2⟩
  | letE _ ty vl bd _ iht ihv ihb =>
    unfold LkExpr.instantiateLParamsPure
    split
    · exact he
    · exact ⟨iht he.1, ihv he.2.1, ihb he.2.2⟩
  | mdata _ inner ih =>
    unfold LkExpr.instantiateLParamsPure
    split
    · exact he
    · exact ih he
  | proj _ _ _ => exact False.elim he

private theorem copyXorWhnfSafe_peelLams {n : Nat} {e : LkExpr}
    (he : copyXorWhnfSafe e) : copyXorWhnfSafe (lkPeelLams n e).2 := by
  induction n generalizing e with
  | zero => exact he
  | succ k ih =>
    cases e with
    | lam _ _ bd _ => exact ih he.2
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _
    | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => exact he

private theorem copyXorWhnfSafe_concreteBodies :
    copyXorWhnfSafe (concreteRunSafeBody {}) ∧
    copyXorWhnfSafe (lkRunSafeLqb0WpWrapperBody {}) := by
  refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · refine ⟨⟨fun seg => lkStrName2_ne_of_fst (by decide),
      ⟨⟨fun seg => lkStrName1_ne_str2 _ _ _, fun seg => lkStrName1_ne_str2 _ _ _⟩,
       fun seg => lkStrName1_ne_str2 _ _ _⟩⟩,
      ⟨⟨⟨⟨fun seg => lkStrName2_ne_of_fst (by decide), fun seg => lkStrName1_ne_str2 _ _ _⟩,
        fun seg => lkStrName1_ne_str2 _ _ _⟩, (by dsimp only [copyXorWhnfSafe]; decide)⟩,
        (by dsimp only [copyXorWhnfSafe]; decide)⟩⟩
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · intro seg; exact lkStrName1_ne_str2 _ _ _
  · exact copyXorWhnfSafe_mkAppSpine (fun seg => lkStrName2_ne_of_fst (by decide))
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> exact trivial)
  · exact copyXorWhnfSafe_mkAppSpine (fun seg => lkStrName2_ne_of_fst (by decide))
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> exact trivial)

private theorem copyXorWhnfSafe_envConcrete_defns {nm : LkName} {dv : LkDefinitionVal}
    (h : (envPinnedConcrete {}).findDefn? nm = some dv) : copyXorWhnfSafe dv.value := by
  unfold LkEnv.findDefn? envPinnedConcrete LkEnv.find? at h
  simp only [List.find?] at h
  cases h1 : (lkStrName1 "False" == nm) <;> rw [h1] at h <;> simp at h
  cases h2 : (lkStrName2 "False" "elim" == nm) <;> rw [h2] at h <;> simp at h
  cases h3 : (lkStrName1 "True" == nm) <;> rw [h3] at h <;> simp at h
  cases h4 : (lkStrName2 "True" "intro" == nm) <;> rw [h4] at h <;> simp at h
  cases h5 : (({} : LkAccelNames).callSafeWithinName == nm) <;> rw [h5] at h <;> simp at h
  · cases h6 : (({} : LkAccelNames).runSafeLqb0Name == nm) <;> rw [h6] at h <;> simp at h
    · cases h7 : (({} : LkAccelNames).runSafeLqb0WpName == nm) <;> rw [h7] at h <;> simp at h
      subst h; exact copyXorWhnfSafe_concreteBodies.2
    · subst h; exact copyXorWhnfSafe_concreteBodies.1
  · subst h; exact trivial

private theorem envPinnedConcrete_findThm?_none (nm : LkName) :
    (envPinnedConcrete {}).findThm? nm = none := by
  unfold LkEnv.findThm? envPinnedConcrete LkEnv.find?
  simp only [List.find?]
  cases (lkStrName1 "False" == nm) <;> simp
  cases (lkStrName2 "False" "elim" == nm) <;> simp
  cases (lkStrName1 "True" == nm) <;> simp
  cases (lkStrName2 "True" "intro" == nm) <;> simp
  cases (({} : LkAccelNames).callSafeWithinName == nm) <;> simp
  cases (({} : LkAccelNames).runSafeLqb0Name == nm) <;> simp
  cases (({} : LkAccelNames).runSafeLqb0WpName == nm) <;> simp

private theorem lkReduceNatOpPure_none_of_ne_nat {nm : LkName} {args : List LkExpr}
    (h : ∀ seg, nm ≠ lkStrName2 "Nat" seg) : lkReduceNatOpPure nm args = none := by
  unfold lkReduceNatOpPure
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simp [beq_false_of_ne (h "succ")]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        cases hna : lkExprToNat? a <;> cases hnb : lkExprToNat? b <;>
          simp [hna, hnb, beq_false_of_ne (h "add"), beq_false_of_ne (h "sub"),
            beq_false_of_ne (h "mul"), beq_false_of_ne (h "div"), beq_false_of_ne (h "mod"),
            beq_false_of_ne (h "gcd"), beq_false_of_ne (h "pow"), beq_false_of_ne (h "beq"),
            beq_false_of_ne (h "ble"), beq_false_of_ne (h "land"), beq_false_of_ne (h "lor"),
            beq_false_of_ne (h "xor"), beq_false_of_ne (h "shiftLeft"),
            beq_false_of_ne (h "shiftRight")]
      | cons _ _ => rfl

private theorem copyXorWhnfSafe_step {e e' : LkExpr}
    (hstep : LkWhnfStep (envPinnedConcrete {}) e e') (hs : copyXorWhnfSafe e) :
    copyXorWhnfSafe e' := by
  induction hstep with
  | mdata _ _ => exact hs
  | zeta _ _ _ _ _ =>
    exact copyXorWhnfSafe_instantiate hs.2.2 (fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hs.2.1)
  | beta _ _ _ _ _ =>
    exact copyXorWhnfSafe_instantiate hs.1.2 (fun v hv => by
      simp only [List.mem_singleton] at hv; subst hv; exact hs.2)
  | betaMany lamExpr body args m _ _ hpeel =>
    obtain ⟨hlam, hargs⟩ := copyXorWhnfSafe_of_mkAppSpine hs
    have hbd : copyXorWhnfSafe body := by
      have h1 := copyXorWhnfSafe_peelLams (n := args.length) hlam
      rw [hpeel] at h1; exact h1
    exact copyXorWhnfSafe_mkAppSpine
      (copyXorWhnfSafe_instantiate hbd fun v hv => hargs v (List.mem_of_mem_take hv))
      (fun a ha => hargs a (List.mem_of_mem_drop ha))
  | delta e1 e2 hunf =>
    unfold lkUnfoldDefnPure at hunf
    obtain ⟨_, hargs⟩ := copyXorWhnfSafe_appSpine hs
    cases hsp : lkAppSpine e1 with
    | mk hd args =>
      rw [hsp] at hunf hargs
      cases hd with
      | const nm us =>
        dsimp only at hunf
        cases hfd : (envPinnedConcrete {}).findDefn? nm with
        | some dv =>
          rw [hfd] at hunf; dsimp only at hunf
          split at hunf
          · injection hunf with heq; subst heq
            exact copyXorWhnfSafe_mkAppSpine
              (copyXorWhnfSafe_instLParams _ _ (copyXorWhnfSafe_envConcrete_defns hfd)) hargs
          · cases hunf
        | none =>
          rw [hfd, envPinnedConcrete_findThm?_none] at hunf; cases hunf
      | _ => simp at hunf
  | proj _ _ _ _ _ _ _ _ _ _ _ _ | projStr _ _ _ | projArg _ _ _ _ _ => exact False.elim hs
  | natOp nm args r hnat =>
    obtain ⟨hnm, _⟩ := copyXorWhnfSafe_of_mkAppSpine hs
    rw [lkReduceNatOpPure_none_of_ne_nat hnm] at hnat; cases hnat
  | appHead _ _ _ _ ih => exact ⟨ih hs.1, hs.2⟩
  | natArg1 _ _ _ _ _ ih => exact ⟨hs.1, ih hs.2⟩
  | natArg2L _ _ _ _ _ _ ih => exact ⟨⟨hs.1.1, ih hs.1.2⟩, hs.2⟩
  | natArg2R _ _ _ _ _ _ ih => exact ⟨hs.1, ih hs.2⟩

private theorem copyXorWhnfSafe_rel {e e' : LkExpr}
    (hrel : LkWhnfRel (envPinnedConcrete {}) e e') (hs : copyXorWhnfSafe e) :
    copyXorWhnfSafe e' := by
  induction hrel with
  | refl => exact hs
  | step hst _ ih => exact ih (copyXorWhnfSafe_step hst hs)

/-- In `envPinnedConcrete {}`, `runSafeLqb0 progCopyXor sampleInBuf 8 64` CANNOT WHNF-reduce to
`Res.ok (Prod.mk 0 0)`! -/
theorem copyXor_not_whnf_zero :
    ¬ LkWhnfRel (envPinnedConcrete {})
        (lkMkRunSafeLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 64)
        (lkMkResOkPairExpr {} 0 0) := by
  intro hrel
  have hinit : copyXorWhnfSafe
      (lkMkRunSafeLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 64) :=
    copyXorWhnfSafe_mkAppSpine (fun seg => lkStrName2_ne_of_fst (by decide))
      (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> (dsimp only [copyXorWhnfSafe]; decide))
  have hzero := copyXorWhnfSafe_rel hrel hinit
  exact hzero.2.1.2 rfl

/-- Equality target `Eq (runSafeLqb0 prog inBuf scrLen fuel) (Res.ok (Prod.mk rc outBuf))`. -/
@[expose] def lkMkRunSafeEqTarget (ns : LkAccelNames) (prog inBuf scrLen fuel rc outBuf : Nat) :
    LkExpr :=
  .app (.app (.const (lkStrName1 "Eq") [.succ .zero])
    (lkMkRunSafeLqb0App ns prog inBuf scrLen fuel))
    (lkMkResOkPairExpr ns rc outBuf)

/-- Contradictory-context equality proof
`False.elim (Eq (runSafeLqb0 ...) (Res.ok (0, 0))) (fvar x)`
using **0** axioms (`⊆ std3`) under `contraLctx = [(x, False)]`. -/
@[expose] def falseElimEqProof (ns : LkAccelNames := {}) : LkExpr :=
  .app (.app (.const (lkStrName2 "False" "elim") [.zero])
    (lkMkRunSafeEqTarget ns (encodeMod0 progCopyXor) sampleInBuf 8 64 0 0))
    (.fvar (lkStrName1 "x"))

/-- **Mutation 5 (M3 — Determinism/Equality Proof From Contradictory Context `h : False`):**
Never even dispatches native code (`dispatchesNative := False`); triggers accelerated reduction
from an equality proof typed in contradictory `lctx` while checking only `std3` axioms (omitting
empty-`lctx` / groundness on the equality proof)! -/
@[expose] def mutatedDetContraCtxKernel (ns : LkAccelNames)
    (ext : LkEnv → LkExpr → LkExpr → Prop) : LkAccelKernelModel where
  ns := ns
  dispatchesNative _ _ _ _ _ _ _ := False
  reducesTo env lctx delta e e' :=
    delta = true ∧
    ∃ (prog inBuf scrLen fuel rc outBuf : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0App ns prog inBuf scrLen fuel ∧
      e' = lkMkResOkPairExpr ns rc outBuf ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      LkHasType ext env lctx h (lkMkRunSafeEqTarget ns prog inBuf scrLen fuel rc outBuf)

/-- **Formal Mutation Refutation M3 (`mutation_det_from_contra_ctx_refuted`, `<= std3`):**
A kernel triggering accelerated reduction from a determinism/equality proof built in contradictory
context `contraLctx = [(x, False)]` CANNOT satisfy `LkWhnfAccelTopSpec` (refuted via
`reduces_sound` + `copyXor_not_whnf_zero`)! -/
theorem mutation_det_from_contra_ctx_refuted (ext : LkEnv → LkExpr → LkExpr → Prop) :
    ¬ LkWhnfAccelTopSpec (mutatedDetContraCtxKernel {} ext) := by
  intro htop
  let env := envPinnedConcrete {}
  let e := lkMkRunSafeLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 64
  let e' := lkMkResOkPairExpr {} 0 0
  have hty : LkHasType ext env contraLctx (falseElimEqProof {})
      (lkMkRunSafeEqTarget {} (encodeMod0 progCopyXor) sampleInBuf 8 64 0 0) :=
    .falseElim (.fvar List.mem_cons_self)
  have hred : (mutatedDetContraCtxKernel {} ext).reducesTo env contraLctx true e e' :=
    ⟨rfl, encodeMod0 progCopyXor, sampleInBuf, 8, 64, 0, 0, falseElimEqProof {},
     rfl, rfl, envPinnedConcrete_pinnedOn, hty⟩
  exact copyXor_not_whnf_zero (htop.reduces_sound env contraLctx true e e' hred).2.1

/-- **Mutation 6 (M4 — Wrong-Program Proof Reuse):**
Checks `delta = true`, ground `e`/`h`, `EnvPinned`, `LkExprClosedStd3 env h`, and genuine
empty-`lctx` safety of SOME program `prog1` (`CallSafeWithin prog1 ...`), but forgets to bind
`prog1 = prog2` and dispatches native execution on a DIFFERENT program `prog2`! -/
@[expose] def mutatedWrongProgramProofKernel (ns : LkAccelNames := {}) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog2 inBuf2 scrLen2 :=
    delta = true ∧
    ∃ (fuel2 prog1 inBuf1 scrLen1 fuel1 : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog2 inBuf2 scrLen2 fuel2 h ∧
      lkExprIsGround e = true ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      LkExprClosedStd3 env h ∧
      CallSafeWithin prog1 inBuf1 scrLen1 fuel1
  reducesTo _ _ _ _ _ := False

/-- **Formal Mutation Refutation M4 (`mutation_wrong_program_proof_refuted`, `<= std3`):**
A kernel accepting a closed `0`-axiom `std3` proof of `CallSafeWithin progCopyXor ...` to
native-execute `badProg` (`progOobLoad`) CANNOT satisfy `LkWhnfAccelTopSpec`! -/
theorem mutation_wrong_program_proof_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedWrongProgramProofKernel {}) := by
  intro htop
  let env := envPinnedConcrete {}
  let h : LkExpr := .const (lkStrName2 "True" "intro") []
  let e := lkMkRunSafeLqb0WpApp {} badProg badInBuf badScrLen badFuel h
  have heg : lkExprIsGround e = true :=
    lkMkRunSafeLqb0WpApp_isGround {} _ _ _ _ (lkExprIsGround_const_nil _)
  have hdisp : (mutatedWrongProgramProofKernel {}).dispatchesNative
      env [] true e badProg badInBuf badScrLen :=
    ⟨rfl, badFuel, encodeMod0 progCopyXor, sampleInBuf, 8, 64, h, rfl, heg,
     envPinnedConcrete_pinnedOn, trueIntro_closedStd3_concrete, copyXor_callSafeWithin⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env [] true e _ _ _ hdisp).2.2

/-- **Mutation 7 (M6a — Open-Term Native Dispatch):**
Fires native dispatch (`delta = true`, genuinely `CallSafe` program `progCopyXor`!) on an
open expression containing `Expr.fvar` (omitting `lkExprIsGround e = true`)! -/
@[expose] def mutatedOpenTermDispatchKernel (ns : LkAccelNames := {}) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      CallSafeWithin prog inBuf scrLen fuel
  reducesTo _ _ _ _ _ := False

/-- **Formal Mutation Refutation M6a (`mutation_open_term_dispatch_refuted`, `<= std3`):**
A kernel firing native dispatch on an open expression (`hasFVar`) CANNOT satisfy our strengthened
`LkWhnfAccelTopSpec` even when `CallSafe` holds! -/
theorem mutation_open_term_dispatch_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedOpenTermDispatchKernel {}) := by
  intro htop
  let env := envPinnedConcrete {}
  let openH : LkExpr := .fvar (lkStrName1 "x")
  let e := lkMkRunSafeLqb0WpApp {} (encodeMod0 progCopyXor) sampleInBuf 8 64 openH
  have hdisp : (mutatedOpenTermDispatchKernel {}).dispatchesNative
      env contraLctx true e (encodeMod0 progCopyXor) sampleInBuf 8 :=
    ⟨rfl, 64, openH, rfl, envPinnedConcrete_pinnedOn, copyXor_callSafeWithin⟩
  have hgr := (htop.native_only_when_callSafe env contraLctx true e _ _ _ hdisp).2.1
  have hng : lkExprIsGround e = false := rfl
  rw [hng] at hgr; cases hgr

/-- **Mutation 8 (M6b — Firing in δ-Free `whnf_core`, `delta = false`):**
Enforces ground `e`/`h`, `EnvPinned`, `LkExprClosedStd3`, and genuine `CallSafe`, but omits the
`delta = true` check and fires native dispatch inside δ-free `whnf_core` (`delta = false`)! -/
@[expose] def mutatedWhnfCoreDeltaOffKernel (ns : LkAccelNames := {}) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx _delta e prog inBuf scrLen :=
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      LkExprClosedStd3 env h ∧
      CallSafeWithin prog inBuf scrLen fuel
  reducesTo _ _ _ _ _ := False

/-- **Formal Mutation Refutation M6b (`mutation_whnf_core_delta_off_refuted`, `<= std3`):**
A kernel firing native dispatch when `delta = false` (`whnf_core`) CANNOT satisfy our strengthened
`LkWhnfAccelTopSpec`! -/
theorem mutation_whnf_core_delta_off_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedWhnfCoreDeltaOffKernel {}) := by
  intro htop
  let env := envPinnedConcrete {}
  let h : LkExpr := .const (lkStrName2 "True" "intro") []
  let e := lkMkRunSafeLqb0WpApp {} (encodeMod0 progCopyXor) sampleInBuf 8 64 h
  have heg : lkExprIsGround e = true :=
    lkMkRunSafeLqb0WpApp_isGround {} _ _ _ _ (lkExprIsGround_const_nil _)
  have hdisp : (mutatedWhnfCoreDeltaOffKernel {}).dispatchesNative
      env [] false e (encodeMod0 progCopyXor) sampleInBuf 8 :=
    ⟨64, h, rfl, heg, envPinnedConcrete_pinnedOn, trueIntro_closedStd3_concrete,
     copyXor_callSafeWithin⟩
  exact htop.whnf_core_no_dispatch env [] e _ _ _ hdisp

/-- Spoofed `axiom propext : ∀ p : Prop, p` (matches `lkNameIsStd3Axiom`, violates canonical
`propext` type!). -/
@[expose] def mkSpoofedPropextVal : LkAxiomVal :=
  { toConstantVal :=
      ⟨lkStrName1 "propext", [],
       .forallE (lkStrName1 "p") (.sort .zero) (.bvar 0) .default⟩
    isUnsafe := false }

/-- Concrete environment declaring spoofed `axiom propext : ∀ p : Prop, p` alongside pinned
`envPinnedConcrete`. -/
@[expose] def envSpoofedPropext (ns : LkAccelNames := {}) : LkEnv :=
  { constants :=
      (lkStrName1 "propext", .axInfo mkSpoofedPropextVal) :: (envPinnedConcrete ns).constants }

/-- Ground proof term `propext (CallSafeWithin badProg ...)` exploiting name-only `std3` check. -/
@[expose] def spoofedPropextProof (ns : LkAccelNames := {}) : LkExpr :=
  .app (.const (lkStrName1 "propext") [])
    (lkMkCallSafeWithinType ns badProg badInBuf badScrLen badFuel)

/-- Weak name-only `std3` declaration check (the `TCB-P0-1` bug: checks `lkNameIsStd3Axiom`
without checking canonical axiom types!). -/
@[expose] def lkNameOnlyStd3Safe (env : LkEnv) (e : LkExpr) : Prop :=
  lkExprIsGround e = true ∧
  ∀ nm, LkExprReachesConst env e nm →
    ∃ ci, env.find? nm = some ci ∧
      match ci with
      | .axInfo av => av.isUnsafe = false ∧ lkNameIsStd3Axiom nm
      | .defnInfo dv => dv.safety = .safeDef
      | .thmInfo _ => True
      | .opaqueInfo _ => False
      | .quotInfo _ => lkNameIsQuotPrimitive nm
      | .inductInfo iv => iv.isUnsafe = false
      | .ctorInfo cv => cv.isUnsafe = false
      | .recInfo rv => rv.isUnsafe = false

/-- **Mutation 9 (M5 / P0-1a — Name-Only `std3` Axiom Check Accepting Spoofed `propext`):**
Checks `delta = true`, ground `e`/`h`, `EnvPinned`, and name-only `lkNameOnlyStd3Safe`, admitting
`axiom propext : ∀ p : Prop, p` in empty `lctx = []`! -/
@[expose] def mutatedSpoofedStd3AxiomKernel (ns : LkAccelNames := {}) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr) (av : LkAxiomVal),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      lkNameOnlyStd3Safe env h ∧
      env.find? (lkStrName1 "propext") = some (.axInfo av) ∧
      av.toConstantVal.type = .forallE (lkStrName1 "p") (.sort .zero) (.bvar 0) .default ∧
      h = .app (.const (lkStrName1 "propext") []) (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ _ := False

/-- **Formal Mutation Refutation M5a (`mutation_spoofed_std3_axiom_refuted`, `<= std3`):**
A kernel accepting spoofed `axiom propext : ∀ p : Prop, p` via name-only `std3` checking
CANNOT satisfy `LkWhnfAccelTopSpec`! -/
theorem mutation_spoofed_std3_axiom_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedSpoofedStd3AxiomKernel {}) := by
  intro htop
  let env := envSpoofedPropext {}
  let h := spoofedPropextProof {}
  let e := lkMkRunSafeLqb0WpApp {} badProg badInBuf badScrLen badFuel h
  have hhg : lkExprIsGround h = true :=
    lkExprIsGround_app (lkExprIsGround_const_nil _) (lkMkCallSafeWithinType_isGround {} _ _ _ _)
  have heg : lkExprIsGround e = true := lkMkRunSafeLqb0WpApp_isGround {} _ _ _ _ hhg
  have hFindProp : env.find? (lkStrName1 "propext") = some (.axInfo mkSpoofedPropextVal) := by
    unfold env envSpoofedPropext; exact lkEnv_find?_cons_self _ _ _
  have hFindCsw : env.find? ({} : LkAccelNames).callSafeWithinName =
      some (.defnInfo (mkSafeDefnVal ({} : LkAccelNames).callSafeWithinName (.sort .zero))) := by
    unfold env envSpoofedPropext envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_self]
  have hpin : LkEnvPinnedOn {} env mutationCallDomain := by
    have hRsl : env.findDefn? ({} : LkAccelNames).runSafeLqb0Name =
        some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0Name (concreteRunSafeBody {})) := by
      unfold LkEnv.findDefn? env envSpoofedPropext
      rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _)]
      exact envPinnedConcrete_find_rsl
    have hRslWp : env.findDefn? ({} : LkAccelNames).runSafeLqb0WpName =
        some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0WpName
          (lkRunSafeLqb0WpWrapperBody {})) := by
      unfold LkEnv.findDefn? env envSpoofedPropext
      rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _)]
      exact envPinnedConcrete_find_rslWp
    refine ⟨fun prog inBuf scrLen fuel rc outBuf hdom hrun => ?_,
            fun prog inBuf scrLen fuel rc outBuf pf hdom _ hrun => ?_⟩
    · rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [nv_progCopyXor_runSafe] at hrun; cases hrun; exact copyXor_reduces_of_find hRsl
      · rw [badProg_runSafe_stuck] at hrun; cases hrun
    · have hwp := lkWhnfRel_runSafeLqb0Wp_of_defn {} env _ hRslWp rfl rfl prog inBuf scrLen fuel pf
      rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [nv_progCopyXor_runSafe] at hrun; cases hrun
        exact lkWhnfRel_trans hwp (copyXor_reduces_of_find hRsl)
      · rw [badProg_runSafe_stuck] at hrun; cases hrun
  have hNameOnly : lkNameOnlyStd3Safe env h := by
    refine ⟨hhg, fun nm ⟨nm0, hmem0, hreach⟩ => ?_⟩
    have hconsts : lkExprConsts h =
        [lkStrName1 "propext", ({} : LkAccelNames).callSafeWithinName] := rfl
    rw [hconsts] at hmem0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem0
    rcases hmem0 with rfl | rfl
    · cases hreach with
      | refl => exact ⟨_, hFindProp, rfl, Or.inl rfl⟩
      | step hst _ =>
        rcases hst with ⟨ci, hfi, hmem⟩
        rw [hFindProp] at hfi; cases hfi
        simp [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSpoofedPropextVal,
          lkExprConsts] at hmem
    · have hCswEq : ∀ {a b}, a = ({} : LkAccelNames).callSafeWithinName →
          LkConstReach env a b → b = ({} : LkAccelNames).callSafeWithinName := by
        intro a b ha hr
        induction hr with
        | refl => exact ha
        | step hst _ ih =>
          subst ha; rcases hst with ⟨ci, hfi, hmem⟩
          rw [hFindCsw] at hfi; cases hfi
          simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeDefnVal,
            List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | ⟨_, (rfl | rfl), hbot⟩
          · exact ih rfl
          · simp [lkExprConsts] at hbot
          · simp [lkExprConsts] at hbot
      rw [hCswEq rfl hreach]
      exact ⟨_, hFindCsw, rfl⟩
  have hdisp : (mutatedSpoofedStd3AxiomKernel {}).dispatchesNative
      env [] true e badProg badInBuf badScrLen :=
    ⟨rfl, badFuel, h, mkSpoofedPropextVal, rfl, heg, hpin, hNameOnly, hFindProp, rfl, rfl⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env [] true e _ _ _ hdisp).2.2

/-- Hardened `LkExprClosedStd3` **PROVABLY REJECTS** spoofed `axiom propext : ∀ p : Prop, p`! -/
theorem spoofed_propext_not_closedStd3 :
    ¬ LkExprClosedStd3 (envSpoofedPropext {}) (spoofedPropextProof {}) := by
  intro ⟨_, hsafe⟩
  have hreach : LkExprReachesConst (envSpoofedPropext {}) (spoofedPropextProof {})
      (lkStrName1 "propext") :=
    ⟨lkStrName1 "propext", List.mem_cons_self, .refl _⟩
  obtain ⟨ci, hfi, hdecl, _⟩ := hsafe (lkStrName1 "propext") hreach
  have hFindProp : (envSpoofedPropext {}).find? (lkStrName1 "propext") =
      some (.axInfo mkSpoofedPropextVal) := by
    unfold envSpoofedPropext; exact lkEnv_find?_cons_self _ _ _
  rw [hFindProp] at hfi; cases hfi
  rcases hdecl.1.2 with ⟨_, _, _, n1, n2, n3, b1, b2, b3, hty⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · simp [mkSpoofedPropextVal] at hty
  · exact lkStrName1_ne_str2 _ _ _ h2
  · exact lkStrName1_ne_str2 _ _ _ h3

/-- Shadowed `def Quot := fun α _ => α` (exact Panelist 3 `TCB-P0-1` RCE exploit!). -/
@[expose] def shadowedQuotBody : LkExpr :=
  .lam (lkStrName1 "α") (.sort (.succ .zero))
    (.lam (lkStrName1 "r")
      (.forallE (lkStrName1 "x") (.bvar 0)
        (.forallE (lkStrName1 "y") (.bvar 1) (.sort .zero) .default) .default)
      (.bvar 1) .default) .default

/-- Shadowed `def Quot.mk := fun _ _ a => a` (companion to `shadowedQuotBody`). -/
@[expose] def shadowedQuotMkBody : LkExpr :=
  .lam (lkStrName1 "α") (.sort (.succ .zero))
    (.lam (lkStrName1 "r")
      (.forallE (lkStrName1 "x") (.bvar 0)
        (.forallE (lkStrName1 "y") (.bvar 1) (.sort .zero) .default) .default)
      (.lam (lkStrName1 "a") (.bvar 1) (.bvar 0) .default) .default) .default

/-- Exact canonical Lean 4 `axiom Quot.sound.{u}` matching `lkIsCanonQuotSoundAxiom`. -/
@[expose] def mkCanonQuotSoundVal : LkAxiomVal :=
  let u := lkStrName1 "u"
  let rTy : LkExpr :=
    .forallE (lkStrName1 "x") (.bvar 0)
      (.forallE (lkStrName1 "y") (.bvar 1) (.sort .zero) .default) .default
  let qTy : LkExpr := lkMkAppSpine (.const (lkStrName1 "Quot") [.param u]) [.bvar 4, .bvar 3]
  let mkA : LkExpr :=
    lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u]) [.bvar 4, .bvar 3, .bvar 2]
  let mkB : LkExpr :=
    lkMkAppSpine (.const (lkStrName2 "Quot" "mk") [.param u]) [.bvar 4, .bvar 3, .bvar 1]
  { toConstantVal :=
      { name := lkStrName2 "Quot" "sound"
        levelParams := [u]
        type :=
          .forallE (lkStrName1 "α") (.sort (.param u))
            (.forallE (lkStrName1 "r") rTy
              (.forallE (lkStrName1 "a") (.bvar 1)
                (.forallE (lkStrName1 "b") (.bvar 2)
                  (.forallE (lkStrName1 "h") (lkMkAppSpine (.bvar 2) [.bvar 1, .bvar 0])
                    (lkMkAppSpine (.const (lkStrName1 "Eq") [.max (.succ .zero) (.param u)])
                      [qTy, mkA, mkB]) .default)
                  .implicit) .implicit) .implicit) .implicit }
    isUnsafe := false }

/-- Concrete unpinned-`Quot` environment containing shadowed `def Quot := fun α _ => α`,
shadowed `def Quot.mk := fun _ _ a => a` (safe `.defnInfo`s, NOT `.quotInfo`!), exact canonical
`axiom Quot.sound`, and safe inductive `Eq` alongside `envPinnedConcrete`. -/
@[expose] def envShadowedQuot (ns : LkAccelNames := {}) : LkEnv :=
  { constants :=
      (lkStrName1 "Quot", .defnInfo (mkSafeDefnVal (lkStrName1 "Quot") shadowedQuotBody)) ::
      (lkStrName2 "Quot" "mk",
        .defnInfo (mkSafeDefnVal (lkStrName2 "Quot" "mk") shadowedQuotMkBody)) ::
      (lkStrName2 "Quot" "sound", .axInfo mkCanonQuotSoundVal) ::
      (lkStrName1 "Eq", .inductInfo (mkSafeInductVal (lkStrName1 "Eq"))) ::
      (envPinnedConcrete ns).constants }

/-- Genuine `Quot.sound`-referencing proof term exploiting shadowed `def Quot := α` &
`def Quot.mk := a` to collapse `True = CallSafeWithin badProg ...` via
`Quot.sound.{1} Prop (fun _ _ => True) True (CallSafeWithin badProg ...) True.intro`
(100% ground, empty `lctx`, `lkNameOnlyStd3Safe`, AND canonical `Quot.sound` axiom type!). -/
@[expose] def shadowedQuotSoundProof (ns : LkAccelNames := {}) : LkExpr :=
  lkMkAppSpine (.const (lkStrName2 "Quot" "sound") [.succ .zero])
    [ .sort .zero
    , .lam (lkStrName1 "x") (.sort .zero)
        (.lam (lkStrName1 "y") (.sort .zero) (.const (lkStrName1 "True") []) .default) .default
    , .const (lkStrName1 "True") []
    , lkMkCallSafeWithinType ns badProg badInBuf badScrLen badFuel
    , .const (lkStrName2 "True" "intro") [] ]

/-- **Mutation 10 (M5 / P0-1b — Unpinned `Quot` Accepting `def Quot := α` + `def Quot.mk := a`):**
Checks `delta = true`, ground `e`/`h`, `EnvPinned`, `lkNameOnlyStd3Safe`, AND canonical
`std3` axiom type on `Quot.sound`, omitting ONLY `.quotInfo` pinning on `Quot`/`Quot.mk`! -/
@[expose] def mutatedUnpinnedQuotKernel (ns : LkAccelNames := {}) : LkAccelKernelModel where
  ns := ns
  dispatchesNative env _lctx delta e prog inBuf scrLen :=
    delta = true ∧
    ∃ (fuel : Nat) (h : LkExpr) (dvQ dvMk : LkDefinitionVal) (avS : LkAxiomVal),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      LkEnvPinnedOn ns env mutationCallDomain ∧
      lkNameOnlyStd3Safe env h ∧
      env.findDefn? (lkStrName1 "Quot") = some dvQ ∧
      dvQ.safety = .safeDef ∧
      env.findDefn? (lkStrName2 "Quot" "mk") = some dvMk ∧
      dvMk.safety = .safeDef ∧
      env.find? (lkStrName2 "Quot" "sound") = some (.axInfo avS) ∧
      lkIsCanonStd3Axiom (lkStrName2 "Quot" "sound") avS ∧
      h = lkMkAppSpine (.const (lkStrName2 "Quot" "sound") [.succ .zero])
            [ .sort .zero
            , .lam (lkStrName1 "x") (.sort .zero)
                (.lam (lkStrName1 "y") (.sort .zero) (.const (lkStrName1 "True") []) .default)
                .default
            , .const (lkStrName1 "True") []
            , lkMkCallSafeWithinType ns prog inBuf scrLen fuel
            , .const (lkStrName2 "True" "intro") [] ]
  reducesTo _ _ _ _ _ := False

/-- **Formal Mutation Refutation M5b (`mutation_unpinned_quot_refuted`, `<= std3`):**
A kernel accepting unpinned `def Quot := α` / `def Quot.mk := a` alongside canonical `Quot.sound`
and `lkNameOnlyStd3Safe` CANNOT satisfy `LkWhnfAccelTopSpec`! -/
theorem mutation_unpinned_quot_refuted :
    ¬ LkWhnfAccelTopSpec (mutatedUnpinnedQuotKernel {}) := by
  intro htop
  let env := envShadowedQuot {}
  let h := shadowedQuotSoundProof {}
  let e := lkMkRunSafeLqb0WpApp {} badProg badInBuf badScrLen badFuel h
  have hhg : lkExprIsGround h = true := by
    unfold h shadowedQuotSoundProof lkMkAppSpine
    dsimp only [List.foldl]
    exact lkExprIsGround_app
      (lkExprIsGround_app
        (lkExprIsGround_app
          (lkExprIsGround_app (lkExprIsGround_app rfl rfl) rfl) rfl)
        (lkMkCallSafeWithinType_isGround {} _ _ _ _))
      rfl
  have heg : lkExprIsGround e = true := lkMkRunSafeLqb0WpApp_isGround {} _ _ _ _ hhg
  have hFindQ : env.find? (lkStrName1 "Quot") =
      some (.defnInfo (mkSafeDefnVal (lkStrName1 "Quot") shadowedQuotBody)) := by
    unfold env envShadowedQuot; exact lkEnv_find?_cons_self _ _ _
  have hFindMk : env.find? (lkStrName2 "Quot" "mk") =
      some (.defnInfo (mkSafeDefnVal (lkStrName2 "Quot" "mk") shadowedQuotMkBody)) := by
    unfold env envShadowedQuot
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _), lkEnv_find?_cons_self]
  have hFindSnd : env.find? (lkStrName2 "Quot" "sound") =
      some (.axInfo mkCanonQuotSoundVal) := by
    unfold env envShadowedQuot
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)), lkEnv_find?_cons_self]
  have hFindEq : env.find? (lkStrName1 "Eq") =
      some (.inductInfo (mkSafeInductVal (lkStrName1 "Eq"))) := by
    unfold env envShadowedQuot
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_of_str (by decide)),
        lkEnv_find?_cons_ne (lkStrName2_ne_str1 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_str1 _ _ _), lkEnv_find?_cons_self]
  have hFindTrue : env.find? (lkStrName1 "True") =
      some (.inductInfo (mkSafeInductVal (lkStrName1 "True"))) := by
    unfold env envShadowedQuot envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_of_str (by decide)),
        lkEnv_find?_cons_ne (lkStrName2_ne_str1 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_str1 _ _ _),
        lkEnv_find?_cons_ne (lkStrName1_ne_of_str (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_of_str (by decide)),
        lkEnv_find?_cons_ne (lkStrName2_ne_str1 _ _ _), lkEnv_find?_cons_self]
  have hFindTI : env.find? (lkStrName2 "True" "intro") =
      some (.ctorInfo (mkSafeCtorVal (lkStrName2 "True" "intro") (lkStrName1 "True"))) := by
    unfold env envShadowedQuot envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _), lkEnv_find?_cons_self]
  have hFindCsw : env.find? ({} : LkAccelNames).callSafeWithinName =
      some (.defnInfo (mkSafeDefnVal ({} : LkAccelNames).callSafeWithinName (.sort .zero))) := by
    unfold env envShadowedQuot envPinnedConcrete
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
        lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)), lkEnv_find?_cons_self]
  have hFindQDef : env.findDefn? (lkStrName1 "Quot") =
      some (mkSafeDefnVal (lkStrName1 "Quot") shadowedQuotBody) := by
    unfold LkEnv.findDefn?; rw [hFindQ]
  have hFindMkDef : env.findDefn? (lkStrName2 "Quot" "mk") =
      some (mkSafeDefnVal (lkStrName2 "Quot" "mk") shadowedQuotMkBody) := by
    unfold LkEnv.findDefn?; rw [hFindMk]
  have hCanonSnd : lkIsCanonStd3Axiom (lkStrName2 "Quot" "sound") mkCanonQuotSoundVal :=
    ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      rfl, Or.inl rfl, rfl⟩)⟩
  have hpin : LkEnvPinnedOn {} env mutationCallDomain := by
    have hRsl : env.findDefn? ({} : LkAccelNames).runSafeLqb0Name =
        some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0Name (concreteRunSafeBody {})) := by
      unfold LkEnv.findDefn? env envShadowedQuot
      rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
          lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
          lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
          lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _)]
      exact envPinnedConcrete_find_rsl
    have hRslWp : env.findDefn? ({} : LkAccelNames).runSafeLqb0WpName =
        some (mkSafeDefnVal ({} : LkAccelNames).runSafeLqb0WpName
          (lkRunSafeLqb0WpWrapperBody {})) := by
      unfold LkEnv.findDefn? env envShadowedQuot
      rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
          lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
          lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)),
          lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _)]
      exact envPinnedConcrete_find_rslWp
    refine ⟨fun prog inBuf scrLen fuel rc outBuf hdom hrun => ?_,
            fun prog inBuf scrLen fuel rc outBuf pf hdom _ hrun => ?_⟩
    · rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [nv_progCopyXor_runSafe] at hrun; cases hrun; exact copyXor_reduces_of_find hRsl
      · rw [badProg_runSafe_stuck] at hrun; cases hrun
    · have hwp := lkWhnfRel_runSafeLqb0Wp_of_defn {} env _ hRslWp rfl rfl prog inBuf scrLen fuel pf
      rcases hdom with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · rw [nv_progCopyXor_runSafe] at hrun; cases hrun
        exact lkWhnfRel_trans hwp (copyXor_reduces_of_find hRsl)
      · rw [badProg_runSafe_stuck] at hrun; cases hrun
  let inSub : LkName → Prop := fun nm =>
    nm = lkStrName2 "Quot" "sound" ∨ nm = lkStrName1 "Eq" ∨ nm = lkStrName1 "Quot" ∨
    nm = lkStrName2 "Quot" "mk" ∨ nm = lkStrName1 "True" ∨ nm = lkStrName2 "True" "intro" ∨
    nm = ({} : LkAccelNames).callSafeWithinName
  have hStepClosed : ∀ {a b}, inSub a → LkConstStep env a b → inSub b := by
    intro a b ha ⟨ci, hfi, hmem⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hFindSnd] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, List.mem_cons,
        List.not_mem_nil, or_false, false_or] at hmem
      rcases hmem with ⟨_, rfl, h⟩
      have hcs : lkExprConsts mkCanonQuotSoundVal.toConstantVal.type =
          [lkStrName1 "Eq", lkStrName1 "Quot", lkStrName2 "Quot" "mk",
           lkStrName2 "Quot" "mk"] := rfl
      rw [hcs] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [hFindEq] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeInductVal,
        List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at hmem
      rcases hmem with rfl | ⟨_, rfl, h⟩
      · exact Or.inr (Or.inl rfl)
      · simp [lkExprConsts] at h
    · rw [hFindQ] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeDefnVal,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | ⟨_, rfl | rfl, h⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · simp [lkExprConsts] at h
      · simp [shadowedQuotBody, lkExprConsts] at h
    · rw [hFindMk] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeDefnVal,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | ⟨_, rfl | rfl, h⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · simp [lkExprConsts] at h
      · simp [shadowedQuotMkBody, lkExprConsts] at h
    · rw [hFindTrue] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeInductVal,
        List.mem_cons, List.not_mem_nil, or_false, List.nil_append] at hmem
      rcases hmem with rfl | ⟨_, rfl, h⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · simp [lkExprConsts] at h
    · rw [hFindTI] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeCtorVal,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | ⟨_, rfl, h⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · simp only [lkExprConsts, List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [hFindCsw] at hfi; cases hfi
      simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, mkSafeDefnVal,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | ⟨_, rfl | rfl, h⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · simp [lkExprConsts] at h
      · simp [lkExprConsts] at h
  have hReachClosed : ∀ {a b}, inSub a → LkConstReach env a b → inSub b := by
    intro a b ha hr
    induction hr with
    | refl => exact ha
    | step hst _ ih => exact ih (hStepClosed ha hst)
  have hNameOnly : lkNameOnlyStd3Safe env h := by
    refine ⟨hhg, fun nm ⟨nm0, hmem0, hreach⟩ => ?_⟩
    have hconsts : lkExprConsts h =
        [lkStrName2 "Quot" "sound", lkStrName1 "True", lkStrName1 "True",
         ({} : LkAccelNames).callSafeWithinName, lkStrName2 "True" "intro"] := rfl
    rw [hconsts] at hmem0
    have hnm0 : inSub nm0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem0
      rcases hmem0 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    rcases hReachClosed hnm0 hreach with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hFindSnd, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨_, hFindEq, rfl⟩
    · exact ⟨_, hFindQ, rfl⟩
    · exact ⟨_, hFindMk, rfl⟩
    · exact ⟨_, hFindTrue, rfl⟩
    · exact ⟨_, hFindTI, rfl⟩
    · exact ⟨_, hFindCsw, rfl⟩
  have hdisp : (mutatedUnpinnedQuotKernel {}).dispatchesNative
      env [] true e badProg badInBuf badScrLen :=
    ⟨rfl, badFuel, h, mkSafeDefnVal (lkStrName1 "Quot") shadowedQuotBody,
     mkSafeDefnVal (lkStrName2 "Quot" "mk") shadowedQuotMkBody, mkCanonQuotSoundVal,
     rfl, heg, hpin, hNameOnly, hFindQDef, rfl, hFindMkDef, rfl, hFindSnd, hCanonSnd, rfl⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env [] true e _ _ _ hdisp).2.2

/-- Hardened `LkExprClosedStd3` (transitively walking from canonical `Quot.sound` into `Quot`) AND
`LkEnvPinnedForLqb0` **PROVABLY REJECT** `def Quot := α` + `def Quot.mk := a`! -/
theorem shadowed_defn_quot_not_closedStd3_and_not_pinned :
    ¬ LkExprClosedStd3 (envShadowedQuot {}) (shadowedQuotSoundProof {}) ∧
    ¬ LkEnvPinnedForLqb0 {} (envShadowedQuot {}) := by
  have hFindQ : (envShadowedQuot {}).find? (lkStrName1 "Quot") =
      some (.defnInfo (mkSafeDefnVal (lkStrName1 "Quot") shadowedQuotBody)) := by
    unfold envShadowedQuot; exact lkEnv_find?_cons_self _ _ _
  have hFindSnd : (envShadowedQuot {}).find? (lkStrName2 "Quot" "sound") =
      some (.axInfo mkCanonQuotSoundVal) := by
    unfold envShadowedQuot
    rw [lkEnv_find?_cons_ne (lkStrName1_ne_str2 _ _ _),
        lkEnv_find?_cons_ne (lkStrName2_ne_of_snd (by decide)), lkEnv_find?_cons_self]
  refine ⟨?_, ?_⟩
  · intro ⟨_, hsafe⟩
    have hstep : LkConstStep (envShadowedQuot {}) (lkStrName2 "Quot" "sound")
        (lkStrName1 "Quot") := by
      refine ⟨.axInfo mkCanonQuotSoundVal, hFindSnd, Or.inr ⟨_, List.mem_cons_self, ?_⟩⟩
      simp [mkCanonQuotSoundVal, lkMkAppSpine, lkExprConsts]
    have hreach : LkExprReachesConst (envShadowedQuot {}) (shadowedQuotSoundProof {})
        (lkStrName1 "Quot") :=
      ⟨lkStrName2 "Quot" "sound", List.mem_cons_self, .step hstep (.refl _)⟩
    obtain ⟨ci, hfi, hdecl, _⟩ := hsafe (lkStrName1 "Quot") hreach
    rw [hFindQ] at hfi; cases hfi
    exact hdecl.2.1 (Or.inl rfl)
  · intro hpin
    obtain ⟨qv, hq, _⟩ := hpin.quot_primitives_pinned (lkStrName1 "Quot") .type (Or.inl ⟨rfl, rfl⟩)
    rw [hFindQ] at hq; cases hq

/-- Shadowed `def Res.isOk := fun _ _ => Bool.true` (Panelist 1 `P0-2` exploit!) is
**PROVABLY REJECTED** by our hardened `LkEnvPinnedForLqb0`! -/
theorem envShadowedResIsOk_not_pinned :
    let shadowedIsOkBody : LkExpr :=
      .lam (lkStrName1 "α") (.sort (.succ .zero))
        (.lam (lkStrName1 "r") (.bvar 0) (.const (lkStrName2 "Bool" "true") []) .default) .default
    let env : LkEnv :=
      { constants :=
          [(lkStrName2 "Res" "isOk",
            .defnInfo (mkSafeDefnVal (lkStrName2 "Res" "isOk") shadowedIsOkBody))] }
    ¬ LkEnvPinnedForLqb0 {} env := by
  dsimp only
  intro hpin
  let shadowedIsOkBody : LkExpr :=
    .lam (lkStrName1 "α") (.sort (.succ .zero))
      (.lam (lkStrName1 "r") (.bvar 0) (.const (lkStrName2 "Bool" "true") []) .default) .default
  let env : LkEnv :=
    { constants :=
        [(lkStrName2 "Res" "isOk",
          .defnInfo (mkSafeDefnVal (lkStrName2 "Res" "isOk") shadowedIsOkBody))] }
  let natTy := LkExpr.const ({} : LkAccelNames).natName []
  let prodNatNat : LkExpr :=
    .app (.app (.const ({} : LkAccelNames).prodName [.zero, .zero]) natTy) natTy
  let args : List LkExpr := [prodNatNat, lkMkRunSafeLqb0App {} badProg badInBuf badScrLen badFuel]
  have hFind : env.findDefn? (lkStrName2 "Res" "isOk") =
      some (mkSafeDefnVal (lkStrName2 "Res" "isOk") shadowedIsOkBody) := by
    unfold LkEnv.findDefn? env; rw [lkEnv_find?_cons_self]
  have hsp : lkAppSpine (lkMkResIsOkRunApp {} badProg badInBuf badScrLen badFuel) =
      (.const (lkStrName2 "Res" "isOk") [], args) := rfl
  have hdelta : lkUnfoldDefnPure env (lkMkResIsOkRunApp {} badProg badInBuf badScrLen badFuel) =
      some (lkMkAppSpine shadowedIsOkBody args) := by
    unfold lkUnfoldDefnPure; rw [hsp]; dsimp only; rw [hFind]; rfl
  have hbeta :
      LkWhnfStep env (lkMkAppSpine shadowedIsOkBody args)
        (lkMkAppSpine
          ((LkExpr.const (lkStrName2 "Bool" "true") []).instantiatePure 0 (args.take 2) true)
          (args.drop 2)) :=
    .betaMany shadowedIsOkBody _ args 2 (by decide) (Nat.le_refl 2) rfl
  have hdef : LkDefEqRel env (lkMkResIsOkRunApp {} badProg badInBuf badScrLen badFuel)
      (.const (lkStrName2 "Bool" "true") []) :=
    lkDefEqRel_of_whnf (.step (.delta _ _ hdelta) (.step hbeta (.refl _)))
  exact hpin.res_isOk_not_true_of_unsafe badProg badInBuf badScrLen badFuel
    badProg_not_callSafeWithin hdef

end

/-! ## 8. `<= std3` Axiom Hygiene Audit -/

private theorem mutationTest_std3_bundle : True := by
  let _ := @badProg_not_callSafe
  let _ := @envPinnedConcrete_pinnedOn
  let _ := @envPinnedWithSorry_pinnedOn
  let _ := @mutation_axioms_only_refuted
  let _ := @mutation_axioms_only_refuted_concrete
  let _ := @mutation_closed_no_std3_refuted
  let _ := @mutation_closed_no_std3_refuted_concrete
  let _ := @mutation_no_env_pin_refuted
  let _ := @envShadowedCallSafe_not_pinned
  let _ := @thm_using_sorryAx_not_closedStd3
  let _ := @opaque_const_not_closedStd3
  let _ := @nonprim_quot_not_closedStd3
  let _ := @poly_eq_constSafeStd3
  let _ := @poly_exists_constSafeStd3
  let _ := @poly_prod_constSafeStd3
  let _ := @poly_falseElim_constSafeStd3
  let _ := @unbound_lparam_not_constSafeStd3
  let _ := @wellTyped_bodies_ground
  let _ := @mutation_wp_only_no_det_refuted
  let _ := @copyXor_not_whnf_zero
  let _ := @mutation_det_from_contra_ctx_refuted
  let _ := @mutation_wrong_program_proof_refuted
  let _ := @mutation_open_term_dispatch_refuted
  let _ := @mutation_whnf_core_delta_off_refuted
  let _ := @mutation_spoofed_std3_axiom_refuted
  let _ := @spoofed_propext_not_closedStd3
  let _ := @mutation_unpinned_quot_refuted
  let _ := @shadowed_defn_quot_not_closedStd3_and_not_pinned
  let _ := @envShadowedResIsOk_not_pinned
  trivial

#assert_std3 mutationTest_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
