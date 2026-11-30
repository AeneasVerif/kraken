module

public import LeanQbe.T.Main
public import LeanQbe.T.MainFlat
import LeanQbe.T.MainLemmas
import LeanQbe.T.MainFlatLemmas

/-!
# Core Compiler Soundness (`LeanQbe/Claims/Core/Compiler.lean`)

## Plain-English Claim
1. `compileModule_sound`: For any target `T`, abstract host state `host : T.mach.Host`,
   legalization spec `lt`, and acyclic well-formed IR module `M`, if
   `compileModule T.toIsa lt T.frame.raBytes extCallees exits nX M.fns hints = .ok (code, bounds)`,
   the emitted directives appear at `T.mach.prog host` with unique labels, and callers/exits satisfy
   their assumptions, then every bound `(sym, n)` denotes a defined function in `T.mach.prog host`
   satisfying `T.FnSpec` against the legalized `Env.ofModule M Γ` contract with stack bound `n`
   and exit stack bound `nX`.
2. `compileFlatFn_eq_compileFn` and `compileModuleFlat_eq`: Whenever `wfCheck = true` /
   `compileModuleFlat` succeeds, the fast flat compiler pipeline produces identical directives and
   frame bounds to the verified PHOAS compiler (`compileFn` / `compileModule`).

## Trusted Definitions (TCB)
* `Module`, `Fn`, `Func.wp`, `Env.ofModule`, `Module.checkAcyclic` (`LeanQbe.T.Module`, `WP`).
* `Target`, `Target.Defined`, `Target.FnSpec`, `LegalTarget`, `legalEnv` (`LeanQbe.T.Target`).
* `compileModule`, `compileFn`, `compileModuleFlat`, `compileFlatFn` (`Main`, `MainFlat`).

## Explicit Non-Claims / Known Gaps (at `03105688`)
* **Arbitrary abstract host only**: Parameterized over `(host : T.mach.Host)` assuming code
  placement (`code.IsInfixAt`) and `T.LabelsUnique host`; concrete x86-64/AArch64 ISA targets and
  code-buffer certificates live in `Claims/X64/` and `Claims/Arm64/`.
* **Acyclic modules only**: `compileModule_sound` requires `M.checkAcyclic = true` and IR
  `Func.wp` specs `(hwf, hsupp, hwp)` on `Mem 64`; cyclic SCCs (`Env.semScc`), policy inlining
  (`MainInline`), and multi-chunk linking (`MainLink`) are separate theorems.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Compiler

open LeanQbe.T

public section

/-- Acyclic, host-parametric module compiler soundness (`std3` axioms only). -/
theorem compileModule_sound (T : Target) (host : T.mach.Host) (lt : LegalTarget)
    (M : Module) (Γ : Env) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (hints : List T.toIsa.Hints) (code : List T.Directive)
    (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModule T.toIsa lt T.frame.raBytes extCallees exits nX M.fns hints =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined host g) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ T.Defined host p.1 ∧
      T.FnSpec host p.1
        (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX :=
  LeanQbe.T.compile_sound T host lt M Γ extCallees exits nX hints code bounds k₀
    hcm hc hu hacyc hwf hsupp hwp hext hext_uniq hexits

/-- Single-function flat compilation agrees bit-for-bit with PHOAS `compileFn`. -/
theorem compileFlatFn_eq_compileFn (I : Isa) (lt : LegalTarget) (h : I.Hints)
    (f : TFlatFn) (hwf : f.wfCheck = true) :
    compileFlatFn I lt h f = compileFn I lt h f.toFn :=
  LeanQbe.T.compileFlatFn_eq_compileFn I lt h f hwf

/-- Successful `compileModuleFlat` produces the exact same output as PHOAS `compileModule`. -/
theorem compileModuleFlat_eq (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List TFlatFn) (hs : List I.Hints)
    (code : List I.Directive) (bounds : List (Sym × Nat))
    (hok : compileModuleFlat I lt raBytes extCallees exits nX fs hs = .ok (code, bounds)) :
    compileModule I lt raBytes extCallees exits nX (fs.map TFlatFn.toFn) hs =
      .ok (code, bounds) :=
  LeanQbe.T.compileModule_of_compileModuleFlat I lt raBytes extCallees exits nX fs hs
    code bounds hok

end

/-- Concrete sanity check on acyclic module checking for an empty module. -/
example : Module.checkAcyclic { fns := [] } = true := rfl

#print axioms LeanQbe.Claims.Core.Compiler.compileModule_sound
#print axioms LeanQbe.Claims.Core.Compiler.compileFlatFn_eq_compileFn
#print axioms LeanQbe.Claims.Core.Compiler.compileModuleFlat_eq

end LeanQbe.Claims.Core.Compiler
