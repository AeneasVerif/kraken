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
  dispatchesNative env lctx e prog inBuf scrLen :=
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      envPin env ∧
      (∀ nm, LkExprReachesConst env h nm → LkConstSafeStd3 env nm) ∧
      LkHasType ext env lctx h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ := False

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
      env contraLctx e badProg badInBuf badScrLen :=
    ⟨badFuel, h, rfl, hpin, hstd3, hty⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env contraLctx e _ _ _ hdisp)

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
      refine ⟨.recInfo (mkSafeRecVal (lkStrName2 "False" "elim")), hFindFE, rfl, ?_⟩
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
    refine ⟨.defnInfo (mkSafeDefnVal ({} : LkAccelNames).callSafeWithinName (.sort .zero)),
      hFindCsw, rfl, ?_⟩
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
  dispatchesNative env _lctx e prog inBuf scrLen :=
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      lkExprIsGround h = true ∧
      envPin env ∧
      LkHasType ext env [] h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ := False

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
      env [] e badProg badInBuf badScrLen :=
    ⟨badFuel, h, rfl, heg, hhg, hpin, hty⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env [] e _ _ _ hdisp)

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
  dispatchesNative env _lctx e prog inBuf scrLen :=
    ∃ (fuel : Nat) (h : LkExpr),
      e = lkMkRunSafeLqb0WpApp ns prog inBuf scrLen fuel h ∧
      lkExprIsGround e = true ∧
      LkExprClosedStd3 env h ∧
      LkHasType ext env [] h (lkMkCallSafeWithinType ns prog inBuf scrLen fuel)
  reducesTo _ _ _ _ := False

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
    · refine ⟨.ctorInfo (mkSafeCtorVal (lkStrName2 "True" "intro") (lkStrName1 "True")),
        hFindTI, rfl, ?_⟩
      intro ex hex
      simp only [lkConstInfoDeclExprs, mkSafeCtorVal, List.mem_singleton] at hex
      subst hex; rfl
    · refine ⟨.inductInfo (mkSafeInductVal (lkStrName1 "True")), hFindT, rfl, ?_⟩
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
      env [] e badProg badInBuf badScrLen :=
    ⟨badFuel, h, rfl, heg, hstd3, hty⟩
  exact badProg_not_callSafe (htop.native_only_when_callSafe env [] e _ _ _ hdisp)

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
  exact sorryAx_not_std3 hdecl.2.2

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
  exact hNotPrim hdecl.2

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
  refine ⟨_, lkEnv_find?_cons_self _ _ _, rfl, fun e he => ?_⟩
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
  refine ⟨_, lkEnv_find?_cons_self _ _ _, rfl, fun e he => ?_⟩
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
  refine ⟨_, lkEnv_find?_cons_self _ _ _, rfl, fun e he => ?_⟩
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
  refine ⟨_, lkEnv_find?_cons_self _ _ _, rfl, fun e he => ?_⟩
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

end

/-! ## 7. `<= std3` Axiom Hygiene Audit -/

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
  trivial

#assert_std3 mutationTest_std3_bundle

end LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
