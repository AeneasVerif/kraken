module

public import Lean
public meta import Lean

/-!
# Simp sets for the large matches

`FormName.encoding` (generated, `Generated/Code.lean`) is a match with one arm per form, and `rows`
(`Encode.lean`), `Instr.inScope` and `Instr.isEncodable` (`Encodable.lean`) are matches with one arm
per instruction shape. Unfolding one of them with `simp` builds or tries the match's equation lemmas:
seconds for each proof, and more for every form or constructor added. Rewrite with `rfl` lemmas
instead:

- `form_encoding`: the translator emits one lemma per form, `FormName.encoding_<FORM>`;
- `instr_eqns`: `rows`, `Instr.inScope` and `Instr.isEncodable` on each constructor
  (`Proofs/InstrEqns.lean`), which simp finds by indexing rather than by trying each in turn.

Write `simp [form_encoding]` and `simp [instr_eqns]`, and keep the matches themselves out of simp
lists (`bugfinders/KrakenSDM/tool/check-limits.py` checks this).
-/

/-- `FormName.encoding` of each form, by `rfl` (`FormName.encoding_<FORM>`). -/
register_simp_attr form_encoding

/-- That an operation is legacy-encoded (`Operation.vex` is `false`), for operations given by a
function or a structure field (`Alu.kop`, `adxOp`, ...), where `rfl` cannot see the constructor. The
tactic `addr64_tac` (`Proofs/DecodeRun.lean`) uses it. -/
register_simp_attr op_legacy

/-- `rows`, `Instr.inScope` and `Instr.isEncodable` on each constructor (`ctor_eqns`). -/
register_simp_attr instr_eqns

open Lean Meta Elab Command in
/-- `ctor_eqns attr f ind tag wrap`: for each constructor `c` of the inductive family `ind`
(`Operation` or `AvxOperation`), the theorem `f.eqn_<tag>_<c>`, `f (wrap w (c ...)) ... = rhs`
with `rhs` the arm `f`'s match selects, by `rfl`, with attribute `attr`. Constructors whose arm
depends on more than the constructor (a nested pattern) get no theorem. Unlike `f`'s equation
lemmas, these are stated by reducing `f` once per constructor, so they cost nothing to generate. -/
elab "ctor_eqns " attr:ident f:ident ind:ident tag:ident wrap:term : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverload f
  let ind ← liftCoreM <| realizeGlobalConstNoOverload ind
  let some (.inductInfo info) := (← getEnv).find? ind | throwError "not an inductive"
  let wrapE ← liftTermElabM <| Term.elabTerm wrap none
  for c in info.ctors do
    let decl? ← liftTermElabM do
      let cinfo ← getConstInfoCtor c
      forallTelescope cinfo.type fun xs _ => do
        let op := mkAppN (mkConst c) xs
        let i ← instantiateMVars (mkApp2 wrapE (xs[0]!) op).headBeta
        let fT ← inferType (mkConst f)
        -- f : Instr → ... ; apply to i, then the remaining explicit arguments as locals
        forallTelescope (← instantiateForall fT #[i]) fun ys _ => do
          let lhs := mkAppN (mkApp (mkConst f) i) ys
          let some body ← unfoldDefinition? lhs | return none
          let rhs ← whnfCore body
          -- Stuck on the top match: the arm depends on more than the constructor.
          let top := body.getAppFn
          if rhs.find? (fun e => e == top || e.isConstOf f) |>.isSome then return none
          let ty ← mkForallFVars (xs ++ ys) (← mkEq lhs rhs)
          let pf ← mkLambdaFVars (xs ++ ys) (← mkEqRefl lhs)
          return some (ty, pf)
    if let some (ty, pf) := decl? then
      let name := f.str s!"eqn_{tag.getId}_{c.getString!}"
      liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := ty, value := pf }
      elabCommand (← `(command| attribute [$attr:ident] $(mkIdent name):ident))
