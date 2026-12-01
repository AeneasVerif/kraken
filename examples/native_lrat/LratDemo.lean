module

public import LeanQbe.T.Examples.LratBytes
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbeAttest
import LratHost
meta import Lean
meta import LeanQbeNative
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.Native.LratBytes
meta import LratHost

/-!
# End-to-End Attested Native LRAT Execution Showcase (`LratDemo`)

Unified Binary LRAT (`RUP + RAT + deletion`) showcase running on `LeanQbe.Attest.runAttested`
(`attest/LeanQbeAttest.lean`), supporting both x86-64 and AArch64 closed realizations via
`LratHost`:
1. `lratProc` (`LeanQbe.T.Examples.Native.LratBytes`) is arch-free (`<= std3`).
2. `hostLratReal` (`LratHost`) selects the host architecture's closed `Realization`
   (`0` `hbuild` hypotheses, kernel-checked by `x64_native_image` / `arm64_image_check`).
3. `native_lrat_unsat` delegates all guards (`Std3Guard`, pinned semantics check, length-only
   kernel domain check, kernel WHNF image extraction, cached `Code.load`, `Code.run`, and
   `_native_obs` minting) to `LeanQbe.Attest.runAttested`, proving unsatisfiability of both
   RUP+deletion and genuine non-RUP RAT formulas from live native execution.
-/

set_option autoImplicit false

namespace LratDemo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic Std.Sat
open LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes

private theorem lrat_unsat_of_bytes_eq {a b : List UInt8} (heq : a = b)
    (h : ∃ cnf, parseDimacs a = some cnf ∧ cnf.Unsat) :
    ∃ cnf, parseDimacs b = some cnf ∧ cnf.Unsat :=
  heq ▸ h

/-! ## 1. Attested Native LRAT Runner & Tactic (`native_lrat_unsat`) -/

meta section

private partial def evalUInt8List (e : Expr) : MetaM (List UInt8) := do
  let rec go (cur : Expr) : MetaM (List UInt8) := do
    if cur.isAppOfArity ``List.nil 1 then
      return []
    if cur.isAppOfArity ``List.cons 3 then
      let bNat ← Meta.reduce (mkApp (mkConst ``UInt8.toNat) (cur.getArg! 1))
      let some n := bNat.rawNatLit?
        | throwError "evalUInt8List: expected concrete UInt8 byte, got {bNat}"
      let rest ← go (cur.getArg! 2)
      return UInt8.ofNat n :: rest
    throwError "evalUInt8List: expected List UInt8 constructor, got {cur}"
  go (← Meta.reduce e)

private def runAttestedLrat (workLen : Nat) (cnfBytes prfBytes : ByteArray) :
    MetaM (LeanQbe.Native.RunResult × Expr) := do
  let procE := mkApp (mkConst ``lratProc) (mkNatLit workLen)
  let realE := mkConst ``LratDemo.hostLratReal
  LeanQbe.Attest.runAttested procE realE #[cnfBytes, prfBytes]

end

public section

/-- Close a goal `∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat` by running `lratProc`
natively through `LeanQbe.Attest.runAttested`. -/
syntax "native_lrat_unsat " term:max term:max term:max : tactic

end

elab_rules : tactic
  | `(tactic| native_lrat_unsat $workLenStx $cnfStx $prfStx) => withMainContext do
    let workLenE ← Elab.Term.elabTerm workLenStx (some (mkConst ``Nat))
    let some workLen ← (Meta.evalNat workLenE).run
      | throwError "native_lrat_unsat: workLen must be a concrete Nat"
    let listUInt8Ty := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let cnfE ← Elab.Term.elabTerm cnfStx (some listUInt8Ty)
    let prfE ← Elab.Term.elabTerm prfStx (some listUInt8Ty)
    let cnfList ← evalUInt8List cnfE
    let prfList ← evalUInt8List prfE
    let cnfBA := ByteArray.mk cnfList.toArray
    let prfBA := ByteArray.mk prfList.toArray
    let (res, hPost) ← runAttestedLrat workLen cnfBA prfBA
    let rc := res.rc
    unless rc == 1 do
      throwError "native_lrat_unsat: proof rejected natively (rc = {rc})"
    let sb0 := mkApp2 (mkConst ``SizedBytes.mk)
      (mkNatLit cnfBA.size) (mkNatLit (encodeByteArray cnfBA))
    let sb1 := mkApp2 (mkConst ``SizedBytes.mk)
      (mkNatLit prfBA.size) (mkNatLit (encodeByteArray prfBA))
    let insE ← mkAppM ``sizedInputs #[← mkArrayLit (mkConst ``SizedBytes) [sb0, sb1]]
    let hOne ← mkEqRefl (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1))
    let hPos ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, ← mkAppM ``Array.size #[insE]])
    let hPostRight ← mkAppM ``And.right #[hPost]
    let hEx := mkApp2 hPostRight hOne hPos
    let hExTy ← whnf (← inferType hEx)
    let_expr Exists _ bodyFun := hExTy
      | throwError "native_lrat_unsat: unexpected exists shape {hExTy}"
    let .lam _ _ body _ := bodyFun
      | throwError "native_lrat_unsat: expected lambda under Exists, got {bodyFun}"
    let_expr And eqP _ := body
      | throwError "native_lrat_unsat: unexpected and shape {body}"
    let_expr Eq _ lhs _ := eqP
      | throwError "native_lrat_unsat: unexpected eq shape {eqP}"
    let_expr parseDimacs ins0E := lhs
      | throwError "native_lrat_unsat: expected parseDimacs, got {lhs}"
    let hEq ← mkDecideProof (← mkEq ins0E cnfE)
    let hFinal ← mkAppM ``lrat_unsat_of_bytes_eq #[hEq, hEx]
    closeMainGoal `native_lrat_unsat hFinal

/-! ## 2. Live End-to-End Attested Proofs (RUP+del, Non-RUP RAT, Negative Rejections) -/

public section

private def nvDimacsLit : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 50, 10, 49, 32, 48, 10, 45, 49, 32, 48, 10]

private theorem nvDimacsBytes_eq : nvDimacsBytes = nvDimacsLit := by
  simp [nvDimacsBytes, nvBytesCnf, nvDimacsLit, encodeDimacs, cnfMaxVar,
    encodeDimacsClause, encodeDimacsLit, natToBytes, natToBytesAux, CNF.empty, CNF.add]

private def nvRatDimacsLit : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 51, 32, 54, 10,
   45, 49, 32, 50, 32, 51, 32, 48, 10,
   45, 49, 32, 50, 32, 45, 51, 32, 48, 10,
   45, 49, 32, 45, 50, 32, 51, 32, 48, 10,
   45, 49, 32, 45, 50, 32, 45, 51, 32, 48, 10,
   49, 32, 50, 32, 48, 10,
   49, 32, 45, 50, 32, 48, 10]

/-- Accepting Binary LRAT proof (`'a'` RUP + `'d'` deletion) checked natively via `runAttested`. -/
theorem rup_del_unsat :
    ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
  rw [nvDimacsBytes_eq]
  native_lrat_unsat 512 nvDimacsLit nvLratAcceptBytes

/-- Genuine **non-RUP RAT** Binary LRAT proof (`nvRatCnf`, negative hints `-5`, `-6`) checked
natively via `runAttested`. -/
theorem non_rup_rat_bytes_unsat :
    ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
  rw [nvRatDimacsBytes_eq]
  change ∃ cnf, parseDimacs nvRatDimacsLit = some cnf ∧ cnf.Unsat
  native_lrat_unsat 1024 nvRatDimacsLit nvRatAcceptBytes

/-- `nvRatCnf.Unsat` derived from the live native execution observation above (`<= std3 + obs`). -/
theorem nvRatCnf_unsat_attested : nvRatCnf.Unsat := by
  obtain ⟨cnf, hp, hu⟩ := non_rup_rat_bytes_unsat
  have hparse : parseDimacs nvRatDimacsBytes = some nvRatCnf :=
    parseDimacs_encodeDimacs nvRatCnf_valid
  rw [hparse] at hp
  exact Option.some.inj hp ▸ hu

/-- Negative test: invalid RUP proof (`nvLratRejectBytes`) is rejected cleanly (`0` axiom). -/
theorem invalid_rup_rejected : True := by
  fail_if_success
    have : ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
      rw [nvDimacsBytes_eq]
      native_lrat_unsat 512 nvDimacsLit nvLratRejectBytes
  trivial

/-- Negative test: incomplete RAT hints (`nvRatRejectOmitBytes`) rejected cleanly (`0` axiom). -/
theorem omitted_rat_hint_rejected : True := by
  fail_if_success
    have : ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
      rw [nvRatDimacsBytes_eq]
      change ∃ cnf, parseDimacs nvRatDimacsLit = some cnf ∧ cnf.Unsat
      native_lrat_unsat 1024 nvRatDimacsLit nvRatRejectOmitBytes
  trivial

end

open LeanQbe.T.Native.Std3Guard in
run_meta do
  let isObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  for thm in [``rup_del_unsat, ``non_rup_rat_bytes_unsat, ``nvRatCnf_unsat_attested] do
    let axs ← collectAxioms thm
    unless axs.any isObs do throwError "{thm}: expected a _native_obs axiom"
    for ax in axs do
      unless isObs ax || allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  for thm in [``invalid_rup_rejected, ``omitted_rat_hint_rejected] do
    let axs ← collectAxioms thm
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  let (rejRes, _) ← runAttestedLrat 512
    (ByteArray.mk nvDimacsBytes.toArray) (ByteArray.mk nvLratRejectBytes.toArray)
  let rcRej := rejRes.rc
  unless rcRej == 0 do throwError "expected rc=0 on nvLratRejectBytes, got {rcRej}"
  let (ratRejRes, _) ← runAttestedLrat 1024
    (ByteArray.mk nvRatDimacsBytes.toArray) (ByteArray.mk nvRatRejectOmitBytes.toArray)
  let rcRatRej := ratRejRes.rc
  unless rcRatRej == 0 do throwError "expected rc=0 on nvRatRejectOmitBytes, got {rcRatRej}"
  let arch := LeanQbe.Native.hostArch?
  IO.println ("LratDemo (" ++ s!"{repr arch}" ++
    "): RUP+del & non-RUP RAT attested PASS (reject rc=" ++ s!"{rcRej},{rcRatRej}" ++ ")")

#print axioms rup_del_unsat
#print axioms non_rup_rat_bytes_unsat
#print axioms nvRatCnf_unsat_attested
#print axioms invalid_rup_rejected
#print axioms omitted_rat_hint_rejected

end LratDemo
