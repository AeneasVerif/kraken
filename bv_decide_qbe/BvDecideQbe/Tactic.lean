module

public import Std.Tactic.BVDecide
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Cec.BvAigBridge
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import BvDecideQbe.Config
public import BvDecideQbe.FastParse
public import BvDecideQbe.NormalizeTheorems
public import BvDecideQbe.Syntax
public import BvDecideQbePlugin

/-!
# Trust-Pure `bv_decide_qbe` & `bv_cut_qbe` Tactic Entrypoint

Lean, zero-`Lean.*`-import user module exporting:
- `bv_decide_qbe`, `bv_decide_qbe_upstream`, `bv_decide_qbe_push`, and `bv_cut_qbe` syntax
  (`BvDecideQbe.Syntax`)
- `QbeMode`, `QbeConfig`, `QbeFeatures` (`BvDecideQbe.Config`)
- Kernel-proved `BVProg` + `NormalizeTheorems` symbols required by proof terms
- Precompiled native tactic elaborators registered via `BvDecideQbePlugin`
  (`BvDecideQbe.TacticImpl`) without loading `Lean.Meta` / `Grind.Main` / `Cut` `.olean`s.
-/

set_option autoImplicit false

public section

namespace BvDecideQbe

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec

/-- Verify `FFI.lean` & `Prover.lean` name constants match `BVProg`, `FastParse`, & `Cec`. -/
example : ``BVProg.wordsToBytesLE = `LeanQbe.T.Examples.Bitblast.Ref.BVProg.wordsToBytesLE := rfl
example : ``BVProg.parse = `LeanQbe.T.Examples.Bitblast.Ref.BVProg.parse := rfl
example : ``BvDecideQbe.unpackWordsLinear = `BvDecideQbe.unpackWordsLinear := rfl
example : ``BvDecideQbe.unsat_of_bv_solve_packed = `BvDecideQbe.unsat_of_bv_solve_packed := rfl
example : ``FraigStep = `LeanQbe.T.Examples.Cec.FraigStep := rfl
example : ``unsat_of_verifyBvpFraig =
    `LeanQbe.T.Examples.Cec.unsat_of_verifyBvpFraig := rfl
example : ``BvpCecAccepted = `LeanQbe.T.Examples.Cec.BvpCecAccepted := rfl
example : ``unsat_of_bvpCecAccepted =
    `LeanQbe.T.Examples.Cec.unsat_of_bvpCecAccepted := rfl
example : ``BvpAriscaMiterAccepted =
    `LeanQbe.T.Examples.Cec.BvpAriscaMiterAccepted := rfl
example : ``unsat_of_bvpAriscaMiterAccepted =
    `LeanQbe.T.Examples.Cec.unsat_of_bvpAriscaMiterAccepted := rfl

end BvDecideQbe
