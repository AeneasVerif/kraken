module

public import LeanQbe.T.LeanLCNF.Passes.ElimDead
public import LeanQbe.T.LeanLCNF.Passes.SimpValue
public import LeanQbe.T.LeanLCNF.Passes.Cse
public import LeanQbe.T.LeanLCNF.Passes.ReduceJpArity
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified Impure `LeanLCNF` Optimization Pipeline (`Pipeline`)

Composes all four formally verified LCNF compiler optimization passes:
1. `ElimDead`: bottom-up dead pure `let` & unused `jp` elimination.
2. `SimpValue`: copy propagation, known-ctor `oproj`/`uproj`/`sproj` & `cases` folding,
   constant/algebraic/reflexive primitive folding, and single-arm `cases` collapse.
3. `Cse`: dominator-scoped common subexpression elimination for pure `LcVal` bindings.
4. `ReduceJpArity`: join-point dead-parameter elimination, trivial `ret`/`jmp`/`unreach`
   simplification, and capture-avoiding single-use non-recursive join-point inlining.

Soundness is proved unconditionally against `LeanQbe.T.LeanLCNF.Sem.PWp` (the canonical total
Tier-P semantics of `LcCode`/`LcVal` feeding `Perceus` & `Sem.E2E`), lifted to `PModuleOk`,
`PModuleOkIdx`, and executable big-step `PEval`, and verified `<= std3` via `#assert_std3`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. Composed Optimization Pipeline (`optLcCode`, `optLcDecl`, `optLcModule`) -/

/-- One full optimization round over `LcCode`:
`ElimDead → SimpValue → Cse → ReduceJpArity → ElimDead`. -/
@[expose] def optLcCodeRound (c : LcCode) : LcCode :=
  elimDead (reduceJpArity (cse (simpValue (elimDead c))))

/-- Iterate `optLcCodeRound` `n` times to expose cascaded constant-folding & JP simplifications. -/
@[expose] def optLcCodeIter : Nat → LcCode → LcCode
  | 0, c => c
  | n + 1, c => optLcCodeIter n (optLcCodeRound c)

/-- Default verified `LcCode` optimization pipeline (2 full rounds). -/
@[expose] def optLcCode (c : LcCode) : LcCode :=
  optLcCodeIter 2 c

/-- Optimize a single `LcDecl` body (preserving name, parameters, and return type). -/
@[expose] def optLcDecl (d : LcDecl) : LcDecl :=
  { d with body := optLcCode d.body }

/-- Optimize every declaration in an `LcModule`. -/
@[expose] def optLcModule (m : LcModule) : LcModule :=
  { m with decls := m.decls.map optLcDecl }

/-! ## 2. IR Node & Join-Point Size Metrics -/

mutual
/-- Total AST node count of an `LcCode` tree. -/
@[expose] def lcCodeNodes : LcCode → Nat
  | .let_ _ _ _ k => 1 + lcCodeNodes k
  | .jp _ _ b k => 1 + lcCodeNodes b + lcCodeNodes k
  | .cases _ alts => 1 + lcAltsNodes alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => 1 + lcCodeNodes k
  | .jmp _ _ | .ret _ | .unreach => 1

/-- Total AST node count across `cases` alternatives. -/
@[expose] def lcAltsNodes : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => lcCodeNodes b + lcAltsNodes rest
end

/-- Total `LcCode` AST nodes across all declarations in an `LcModule`. -/
@[expose] def lcModuleNodes (m : LcModule) : Nat :=
  m.decls.foldl (fun acc d => acc + lcCodeNodes d.body) 0

mutual
/-- Total join-point parameter count across an `LcCode` tree. -/
@[expose] def lcCodeJpParams : LcCode → Nat
  | .let_ _ _ _ k => lcCodeJpParams k
  | .jp _ ps b k => ps.length + lcCodeJpParams b + lcCodeJpParams k
  | .cases _ alts => lcAltsJpParams alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => lcCodeJpParams k
  | .jmp _ _ | .ret _ | .unreach => 0

/-- Total join-point parameter count across `cases` alternatives. -/
@[expose] def lcAltsJpParams : List (LcPat × LcCode) → Nat
  | [] => 0
  | (_, b) :: rest => lcCodeJpParams b + lcAltsJpParams rest
end

/-- Total join-point parameters across all declarations in an `LcModule`. -/
@[expose] def lcModuleJpParams (m : LcModule) : Nat :=
  m.decls.foldl (fun acc d => acc + lcCodeJpParams d.body) 0

/-! ## 3. Pipeline & Module-Level Soundness Theorems (`<= std3`) -/

/-- One round of the optimization pipeline preserves `PWp`. -/
theorem optLcCodeRound_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (c : LcCode)
    (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (optLcCodeRound c) :=
  elimDead_sound _ (reduceJpArity_sound _ (cse_sound _ (simpValue_sound _ (elimDead_sound _ h))))

/-- Iterated optimization preserves `PWp` for any iteration count `n`. -/
theorem optLcCodeIter_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} :
    ∀ (n : Nat) (c : LcCode),
      PWp ar Δ J ρ Q X c → PWp ar Δ J ρ Q X (optLcCodeIter n c)
  | 0, _, h => h
  | n + 1, c, h => optLcCodeIter_sound n (optLcCodeRound c) (optLcCodeRound_sound c h)

/-- End-to-end soundness of `optLcCode` against `LeanQbe.T.LeanLCNF.Sem.PWp`. -/
theorem optLcCode_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} (c : LcCode)
    (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (optLcCode c) :=
  optLcCodeIter_sound 2 c h

private theorem find_map_optLcDecl (f : String) :
    ∀ (ds : List LcDecl),
      ((ds.map optLcDecl).find? (·.name == f)).map (·.params.length) =
      (ds.find? (·.name == f)).map (·.params.length)
  | [] => rfl
  | d :: rest => by
    simp only [List.map_cons, List.find?_cons, optLcDecl]
    cases h : (d.name == f)
    · exact find_map_optLcDecl f rest
    · rfl

/-- Optimizing declaration bodies leaves `modArityOf` completely unchanged. -/
theorem modArityOf_optLcModule (m : LcModule) :
    modArityOf (optLcModule m) = modArityOf m := by
  funext f
  exact find_map_optLcDecl f m.decls

/-- Acyclic module soundness lift: `PModuleOk Δ m → PModuleOk Δ (optLcModule m)`. -/
theorem optLcModule_PModuleOk {Δ : PEnv} {m : LcModule}
    (hm : PModuleOk Δ m) : PModuleOk Δ (optLcModule m) := by
  intro d' hd' as Q X hlen hspec
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  rw [modArityOf_optLcModule]
  exact optLcCode_sound d.body (hm d hd as Q X hlen hspec)

/-- Measure-indexed module soundness lift: `PModuleOkIdx Δ m → PModuleOkIdx Δ (optLcModule m)`. -/
theorem optLcModule_PModuleOkIdx {Δ : Nat → PEnv} {m : LcModule}
    (hm : PModuleOkIdx Δ m) : PModuleOkIdx Δ (optLcModule m) := by
  refine ⟨hm.1, fun k d' hd' as Q X hlen hspec => ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  rw [modArityOf_optLcModule]
  exact optLcCode_sound d.body (hm.2 k d hd as Q X hlen hspec)

/-- Executable big-step `PEval` soundness of `optLcModule` for acyclic `PModuleOk` modules. -/
theorem optLcModule_PEval_sound {Δ : PEnv} {m : LcModule} (hm : PModuleOk Δ m)
    {fuel : Nat} {fn : String} {args : List PVal} {Q : PPost} {X : PXPost}
    {shared : Bool} {out : POutcome}
    (hspec : Δ fn args Q X)
    (hev : PEval fuel (optLcModule m) fn args shared = some out) :
    OutcomeOk Q X out :=
  PWp_sound_PEval (optLcModule_PModuleOk hm) hspec hev

/-- Executable big-step `PEval` soundness of `optLcModule` for measure-indexed modules. -/
theorem optLcModule_PEval_sound_idx {Δ : Nat → PEnv} {m : LcModule} (hm : PModuleOkIdx Δ m)
    {depth fuel : Nat} {fn : String} {args : List PVal} {Q : PPost} {X : PXPost}
    {shared : Bool} {out : POutcome}
    (hspec : Δ depth fn args Q X)
    (hev : PEval fuel (optLcModule m) fn args shared = some out) :
    OutcomeOk Q X out :=
  PWp_sound_PEval_idx (optLcModule_PModuleOkIdx hm) depth hspec hev

/-! ## 4. Compile-Time `<= std3` Axiom & Kernel Guards -/

#assert_std3 elimDead
#assert_std3 cse
#assert_std3 reduceJpArity
#assert_std3 lcCodeNodes
#assert_std3 lcModuleNodes
#assert_std3 lcModuleJpParams

/- Verify via `Std3Guard.auditDeclStd3` that all 9 soundness theorems are closed, kernel-checked,
`0` unsafe, `0` `@[implemented_by]`, and `<= std3` (`{propext, Classical.choice, Quot.sound}`),
with the only transitive `@[extern]`s being Lean's `Init.Data.Float.*` ops in `Sem.P.primFloatP`. -/
open Lean Elab Command LeanQbe.T.Native.Std3Guard in
run_cmd do
  let thms : Array Name := #[
    ``elimDead_sound, ``simpValue_sound, ``cse_sound, ``reduceJpArity_sound,
    ``optLcCode_sound, ``optLcModule_PModuleOk, ``optLcModule_PModuleOkIdx,
    ``optLcModule_PEval_sound, ``optLcModule_PEval_sound_idx
  ]
  for nm in thms do
    let rep ← liftCoreM (auditDeclStd3 nm)
    unless rep.disallowedAxioms.isEmpty do
      throwError "disallowed axioms in {nm}: {rep.disallowedAxioms}"
    unless rep.unsafeDecls.isEmpty do
      throwError "unsafe decls in {nm}: {rep.unsafeDecls}"
    unless rep.implementedByDecls.isEmpty do
      throwError "implemented_by decls in {nm}: {rep.implementedByDecls}"
    unless rep.missingDecls.isEmpty && rep.fvarNames.isEmpty &&
        !rep.hasMVar && !rep.hasLevelMVar && rep.kernelError?.isNone do
      throwError "kernel/closedness check failed for {nm}: {rep.formatErrors (toString nm)}"
    let badExterns := rep.externDecls.filter fun c => c.getRoot != `Float
    unless badExterns.isEmpty do
      throwError "unexpected @[extern] decls in {nm}: {badExterns}"

end LeanQbe.T.LeanLCNF.Passes
