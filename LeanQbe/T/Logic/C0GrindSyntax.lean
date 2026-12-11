module

public import LeanQbe.T.Logic.C0GrindLemmas
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Tactic.Grind
public meta import LeanQbe.T.Logic.C0GrindTactics

/-!
# `C0Grind` Tactic Syntax & Entrypoints (`Logic.C0GrindSyntax`)

Syntax declarations, thin `simproc_decl` wrappers, and `@[tactic]` entrypoints delegating to
`LeanQbe.T.Logic.C0GrindTactics` (imported via `public meta import`).
-/

set_option autoImplicit false

namespace LeanQbe.T.C0Grind

public section

/-- Spatial-pruning `grind` for C0 WP proofs: clears `Mem 64` / `⋆` / `SepTree` / `SlabChain` /
`wp` / `Env` / `Expr` / C0 AST hypotheses and unreferenced FVars while keeping all pure `Prop`
hypotheses, then invokes `grind` with `hom := true`. -/
syntax (name := c0Grind) "c0_grind" Lean.Parser.Tactic.optConfig
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")? : tactic

/-- Spatial-pruning `omega` for C0 WP proofs: clears `Mem 64` / `⋆` / `SepTree` / `SlabChain` /
`wp` / `Env` / `Expr` / C0 AST hypotheses and unreferenced FVars while keeping all pure `Prop`
hypotheses, then invokes `omega`. -/
syntax (name := c0Omega) "c0_omega" Lean.Parser.Tactic.optConfig : tactic

/-- Bit-extensional spatial-pruning `grind` for packed-word, clause-header, and ModRM/SIB/REX
bitfield equalities (`std3` axioms only). Prunes spatial/AST context, applies
`BitVec.eq_of_getLsbD_eq`, projects bit bounds and concrete bitmasks, and closes via `grind`. -/
syntax (name := c0BvBitGrind) "c0_bv_bit_grind" Lean.Parser.Tactic.optConfig
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")? : tactic

/-- Bitfield pack/unpack & `.toNat` bit-projection closer (`<= std3`). Combines `c0_bv_bit_grind`
with `(x &&& (2^k - 1)).toNat = x.toNat % 2^k` and `(x >>> k).toNat = x.toNat / 2^k` projection,
finite literal-domain splitting (`x = 0#w ∨ x = 1#w`), conjunction splitting, and bit-witness
disequality closure. -/
syntax (name := c0BvPack) "c0_bv_pack" Lean.Parser.Tactic.optConfig
  (" [" withoutPosition(Lean.Parser.Tactic.grindParam,*) "]")? : tactic

/-- Kernel-sound pre-simproc decomposing closed `BitVec w` (`w ≤ 64`) mask `getLsbD` terms into
linear `Nat` bit-range predicates via `Eq.refl`. -/
simproc_decl bvLitGetLsbDSimproc (BitVec.getLsbD _ _) := bvLitGetLsbDSimprocImpl

/-- Post-simproc turning `x.toNat % D` and `x.toNat / D` for concrete power-of-two `D = 2 ^ k`
into `(x &&& BitVec.ofNat w (D - 1)).toNat` and `(x >>> k).toNat`, and lifting
`(x : BitVec w).toNat = c` (`c < 2 ^ w`) to `x = BitVec.ofNat w c`. -/
simproc_decl packNatProjSimproc (_) := packNatProjSimprocImpl

end

meta section

open Lean Elab Tactic

@[tactic c0Grind] public def evalC0Grind : Tactic := fun stx => do
  let `(tactic| c0_grind $configStx:optConfig $[ [ $params?:grindParam,* ] ]?) := stx
    | throwUnsupportedSyntax
  evalC0GrindImpl configStx params?

@[tactic c0Omega] public def evalC0Omega : Tactic := fun stx => do
  let `(tactic| c0_omega%$tk $configStx:optConfig) := stx | throwUnsupportedSyntax
  evalC0OmegaImpl tk configStx

@[tactic c0BvBitGrind] public def evalC0BvBitGrind : Tactic := fun stx => do
  let `(tactic| c0_bv_bit_grind $configStx:optConfig $[ [ $params?:grindParam,* ] ]?) := stx
    | throwUnsupportedSyntax
  evalC0BvBitGrindImpl ``bvLitGetLsbDSimproc configStx params?

@[tactic c0BvPack] public def evalC0BvPack : Tactic := fun stx => do
  let `(tactic| c0_bv_pack $configStx:optConfig $[ [ $params?:grindParam,* ] ]?) := stx
    | throwUnsupportedSyntax
  evalC0BvPackImpl ``bvLitGetLsbDSimproc ``packNatProjSimproc configStx params?

end

end LeanQbe.T.C0Grind
