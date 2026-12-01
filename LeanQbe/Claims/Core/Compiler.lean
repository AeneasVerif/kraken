module

public import LeanQbe.T.Main
public import LeanQbe.T.MainFlat
import LeanQbe.T.MainLemmas
import LeanQbe.T.MainFlatLemmas

/-!
# Core Compiler Soundness (`LeanQbe/Claims/Core/Compiler.lean`)

**Assurance Level:** **L2 (Kraken assembly-level, layout-polymorphic over directives)** for
`compileModule_sound`; **L1** IR-to-directive equivalence for `compileFlatFn_eq_compileFn` and
`compileModuleFlat_eq`.

## Plain-English Claim
1. `compileModule_sound`: For any target `T`, abstract host state `host : T.mach.Host`,
   legalization spec `lt`, and IR module `M` satisfying acyclicity (`hacyc`), PHOAS
   well-formedness (`hwf`), source-support (`hsupp`), and IR WP contracts (`hwp : ∀ f ∈ M.fns,
   ... → Func.wp ...`), if `compileModule T.toIsa lt T.frame.raBytes extCallees exits nX M.fns
   hints = .ok (code, bounds)`, the emitted directives appear at `T.mach.prog host` with unique
   labels, and external callers/exits satisfy their assumptions (`hext`, `hext_uniq`, `hexits`),
   then every entry `(sym, n)` in `bounds` denotes a defined function in `T.mach.prog host`
   satisfying `T.FnSpec` against `legalEnv lt (Env.ofModule M Γ)` with stack bound `n` and exit
   stack bound `nX`.
2. `compileFlatFn_eq_compileFn` and `compileModuleFlat_eq`: Whenever `wfCheck = true` /
   `compileModuleFlat` succeeds, the fast flat compiler pipeline produces identical directives and
   frame bounds to the verified PHOAS compiler (`compileFn` / `compileModule`).

## Trusted Definitions (TCB)
* `Module`, `Fn`, `Func.wp`, `Env.ofModule`, `Module.checkAcyclic` (`LeanQbe.T.Module`, `WP`).
* `Target`, `Target.Defined`, `Target.FnSpec`, `LegalTarget`, `legalEnv` (`LeanQbe.T.Target`,
  `Legal`, restated inline in `section KeyDefinitions` below via kernel-checked equivalences).
* `compileModule`, `compileFn`, `compileModuleFlat`, `compileFlatFn` (`Main`, `MainFlat`).

## Explicit Non-Claims / Known Gaps
* **Kraken assembly-level (layout-polymorphic), NOT byte-level machine code**: `compileModule_sound`
  parameterizes over `(host : T.mach.Host)` (`step1` over `T.mach.prog host` directives) assuming
  code placement (`code.IsInfixAt`) and `T.LabelsUnique host`; concrete x86-64/AArch64 ISA targets
  and static byte-image refinement live in `Claims/{X64,Arm64}/{Compiler,AsmAndJit}.lean`.
* **Acyclic modules & residual caller obligations**: Requires `M.checkAcyclic = true` and IR
  `Func.wp` specs `(hwf, hsupp, hwp)` on `Mem 64`; conclusion ranges over `bounds`. Cyclic SCCs
  (`Env.semScc`, `link_scc_static`), policy inlining (`MainInline`), and multi-chunk linking
  (`MainLink`) are separate theorems outside this file.
* **Non-vacuity**: Only `example : Module.checkAcyclic { fns := [] } = true` is witnessed here.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Compiler

open LeanQbe.T

public section

section KeyDefinitions

/-- Symbol definition: label `l` appears at some index `k` in `T.mach.prog h`. -/
theorem Target.Defined_def (T : Target) (h : T.mach.Host) (l : Sym) :
    T.Defined h l ↔ ∃ k : Nat, (T.mach.prog h)[k]? = some (T.frame.label l) := Iff.rfl

/-- Every label in `T.mach.prog h` occurs at a unique program index. -/
theorem Target.LabelsUnique_def (T : Target) (h : T.mach.Host) :
    T.LabelsUnique h ↔
      ∀ (i j : Nat) l,
        (T.mach.prog h)[i]? = some (T.frame.label l) →
        (T.mach.prog h)[j]? = some (T.frame.label l) → i = j := Iff.rfl

/-- Entry stack frame + return-address cell separated (`⋆`) below `sp`. -/
theorem Target.Entry_def (T : Target) (sp : BitVec 64) (ra : T.mach.Addr) (n : Nat)
    (mem : Mem 64) :
    T.Entry sp ra n mem ↔
      (region (sp - BitVec.ofNat 64 n) n ⋆ T.frameSpec.RetAddr sp ra) mem := Iff.rfl

/-- Exit stack frame released on return (frame bytes + return-address slot). -/
theorem Target.Exit_def (T : Target) (sp : BitVec 64) (n : Nat) (mem : Mem 64) :
    T.Exit sp n mem ↔ region (sp - BitVec.ofNat 64 n) (n + T.frame.raBytes) mem := Iff.rfl

/-- Callee-saved registers are preserved and `sp` advances by `raBytes` on normal return. -/
theorem Target.Restored_def (T : Target) (s s' : T.mach.MData) :
    T.Restored s s' ↔
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s' r = T.mach.getGpr s r) ∧
        T.mach.getGpr s' T.frame.sp =
          T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes := Iff.rfl

/-- Kraken assembly-level WP refinement `T.FnSpec`: starting at `labelAddr h sym` with ABI args,
entry stack frame `n`, and host frame `R`, execution reaches (`Eventually`) either normal return
`Q` with restored registers/frame, or an abnormal exit `X` with stack headroom `n' ≥ nX`. -/
theorem Target.FnSpec_def (T : Target) (h : T.mach.Host) (sym : Sym)
    {as bs : List Ty} (spec : Spec as bs) (n nX : Nat) :
    T.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
        T.ArgsIn args s → T.frameSpec.raReg s ra →
        T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
        (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ R) →
        Eventually (T.mach.step h)
          (fun st =>
            (T.mach.pc st = ra ∧
              ∃ (rets : Tup Val bs) (m' : Mem 64),
                Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧ T.Restored s (T.mach.data st) ∧
                (T.mach.mem (T.mach.data st) =⋆
                  Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ R)) ∨
            (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
              X sym' cs xs m' ∧ T.Defined h sym' ∧ T.mach.pc st = T.mach.labelAddr h sym' ∧
              T.ArgsIn xs (T.mach.data st) ∧
              T.frameSpec.spEntry (T.mach.getGpr (T.mach.data st) T.frame.sp) ∧
              ∃ (ra' : T.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
                nX ≤ n' ∧ n' + T.frame.raBytes ≤ 2 ^ 64 ∧
                T.frameSpec.raReg (T.mach.data st) ra' ∧
                (T.mach.mem (T.mach.data st) =⋆
                  Eq m' ⋆ T.Entry (T.mach.getGpr (T.mach.data st) T.frame.sp) ra' n' ⋆
                    F ⋆ R)))
          (T.mach.mkState s (T.mach.labelAddr h sym)) := Iff.rfl

/-- Module-restricted contract environment: keeps only `(f, as, bs) ∈ M.sigs`. -/
theorem Env.ofModule_def (M : Module) (Γ : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.ofModule M Γ f as bs xs m Q X ↔
      ((f, as, bs) ∈ M.sigs ∧ Γ f as bs xs m Q X) := Iff.rfl

/-- Legalized contract environment: encodes source arguments via `encodeTup` and translates source
normal/exit postconditions `(P, E)` via `legalPost` / `legalXPost` up to consequence. -/
theorem legalEnv_def (target : LegalTarget) (Γ : Env) (f : Sym) (as' bs' : List Ty)
    (xs' : Tup Val as') (m' : Mem 64) (Q' : Post bs') (X' : XPost) :
    legalEnv target Γ f as' bs' xs' m' Q' X' ↔
      ∃ (as bs : List Ty) (has : target.legalSig as = as') (hbs : target.legalSig bs = bs')
        (xs : Tup Val as) (P : Post bs) (E : XPost),
        cast (congrArg (Tup Val) has) (encodeTup target as xs) = xs' ∧
        (∀ r m, legalPost target P r m → Q' (cast (congrArg (Tup Val) hbs) r) m) ∧
        (∀ g cs ys m, legalXPost target E g cs ys m → X' g cs ys m) ∧
        Γ f as bs xs m' P E := Iff.rfl

/-- PHOAS parametricity well-formedness: two instantiations of `fn.body` on related arguments
remain `Wf`-related. -/
theorem Fn.Wf_def (fn : Fn) :
    fn.Wf ↔
      ∀ (V₁ V₂ : Ty → Type) (L₁ L₂ : List Ty → Type)
        (xs₁ : Tup V₁ fn.as) (xs₂ : Tup V₂ fn.as),
        _root_.LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : Ctx L₁ L₂)
          (fn.body V₁ L₁ xs₁) (fn.body V₂ L₂ xs₂) := Iff.rfl

end KeyDefinitions

/-- Acyclic, host-parametric module compiler soundness (`std3` axioms only). See
`Target.Defined_def`, `Target.FnSpec_def`, `Env.ofModule_def`, and `legalEnv_def` above for the
unfolded machine-level refinement contract. -/
theorem compileModule_sound (T : Target) [PostPairOk T] (host : T.mach.Host) (lt : LegalTarget)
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

/-- info: 'LeanQbe.Claims.Core.Compiler.compileModule_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Compiler.compileModule_sound

/-- info: 'LeanQbe.Claims.Core.Compiler.compileFlatFn_eq_compileFn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Compiler.compileFlatFn_eq_compileFn

/-- info: 'LeanQbe.Claims.Core.Compiler.compileModuleFlat_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.Compiler.compileModuleFlat_eq

end LeanQbe.Claims.Core.Compiler
