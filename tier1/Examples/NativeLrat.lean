module

public import LeanQbe.T.Examples.LratBytes
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbeAttest
public import Tier1.Host.None
public import Tier1.PostKit
public meta import Lean
public meta import LeanQbeAttest
public meta import LeanQbe.T.Examples.LratBytes
public meta import LeanQbe.T.Examples.Native.LratBytes
public meta import Tier1.Host.None
public meta import Tier1.PostKit

/-!
# End-to-End Mechanism-Agnostic LRAT Execution Showcase (`Examples.NativeLrat`)

Arch-free Binary LRAT (`RUP + RAT + deletion`) tactic (`native_lrat_unsat`), audit helper
(`auditLratDemo`), and `Tier1.Host.None` (`.interp`) showcase theorems (`rup_del_unsat`,
`non_rup_rat_bytes_unsat`, `nvRatCnf_unsat_attested`), consolidated into `tier1/Examples/`.
Native JIT showcases live in `Examples.NativeLratX64` and `Examples.NativeLratArm64`.
-/

set_option autoImplicit false

namespace LratDemo

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic Std.Internal.Sat
open LeanQbe.T.Native LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Native.LratBytes

public theorem lrat_unsat_of_bytes_eq {a b : List UInt8} (heq : a = b)
    (h : ∃ cnf, parseDimacs a = some cnf ∧ cnf.Unsat) :
    ∃ cnf, parseDimacs b = some cnf ∧ cnf.Unsat :=
  heq ▸ h

/-! ## 1. Mechanism-Agnostic LRAT Runner & Tactic (`native_lrat_unsat`) -/

public meta section

partial def evalUInt8List (e : Expr) : MetaM (List UInt8) := do
  let rec go (cur : Expr) : MetaM (List UInt8) := do
    match_expr cur.consumeMData with
    | List.nil _ => return []
    | List.cons _ hd tl =>
      let bNat ← Meta.reduce (mkApp (mkConst ``UInt8.toNat) hd)
      let some n := bNat.rawNatLit?
        | throwError "evalUInt8List: expected concrete UInt8 byte, got {bNat}"
      let rest ← go tl
      return UInt8.ofNat n :: rest
    | _ => throwError "evalUInt8List: expected List UInt8 constructor, got {cur}"
  go (← Meta.reduce e)

def runExecLrat (workLen : Nat) (cnfBytes prfBytes : ByteArray) :
    MetaM (ExecResult × Expr) := do
  let procE := mkApp (mkConst ``lratProc) (mkNatLit workLen)
  LeanQbe.Attest.runExec procE #[cnfBytes, prfBytes]

open LeanQbe.T.Native.Std3Guard in
def auditLratDemo (posThms rejThms : List Name) : MetaM Unit := do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool :=
    (n.toString.splitOn "_interp_obs").length > 1
  let isObs (n : Name) : Bool := isNatObs n || isIntObs n
  let (rejRes, _) ← runExecLrat 512
    (ByteArray.mk nvDimacsBytes.toArray) (ByteArray.mk nvLratRejectBytes.toArray)
  let rcRej := rejRes.rc
  unless rcRej == 0 do throwError "expected rc=0 on nvLratRejectBytes, got {rcRej}"
  let (ratRejRes, _) ← runExecLrat 1024
    (ByteArray.mk nvRatDimacsBytes.toArray) (ByteArray.mk nvRatRejectOmitBytes.toArray)
  let rcRatRej := ratRejRes.rc
  unless rcRatRej == 0 do throwError "expected rc=0 on nvRatRejectOmitBytes, got {rcRatRej}"
  let imgs ← LeanQbe.Attest.loadedImages
  let expectNat := rejRes.mechanism matches .native _
  if vk then
    unless imgs == 0 do
      throwError "expected loadedImages=0 for {repr rejRes.mechanism}, got {imgs}"
  else if expectNat then
    unless imgs == 1 do
      throwError "expected loadedImages=1 for {repr rejRes.mechanism}, got {imgs}"
  else
    unless imgs == 0 do
      throwError "expected loadedImages=0 for {repr rejRes.mechanism}, got {imgs}"
  for thm in posThms do
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter isObs).isEmpty do
        throwError "{thm}: expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless allowedStd3Axioms.contains ax do throwError "{thm}: unexpected axiom {ax}"
    else
      if expectNat then
        unless axs.any isNatObs && !axs.any isIntObs do
          throwError "{thm}: expected _native_obs axiom, got {axs}"
      else if rejRes.mechanism == .interp then
        unless axs.any isIntObs && !axs.any isNatObs do
          throwError "{thm}: expected _interp_obs axiom, got {axs}"
      for ax in axs do
        unless isObs ax || allowedStd3Axioms.contains ax do
          throwError "{thm}: unexpected axiom {ax}"
  for thm in rejThms do
    let axs ← collectAxioms thm
    for ax in axs do
      unless allowedStd3Axioms.contains ax do
        throwError "{thm}: unexpected axiom {ax}"
  IO.println ("LratDemo (mechanism=" ++ s!"{repr rejRes.mechanism}" ++
    s!", loadedImages={imgs}, vk={vk}" ++
    "): RUP+del & non-RUP RAT PASS (reject rc=" ++ s!"{rcRej},{rcRatRej}" ++ ")")

end

public section

/-- Close a goal `∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat` by running `lratProc`
through `LeanQbe.Attest.runExec`. -/
syntax "native_lrat_unsat " term:max term:max term:max : tactic

end

public meta section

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
    let (res, hPost) ← runExecLrat workLen cnfBA prfBA
    let rc := res.rc
    unless rc == 1 do
      throwError "native_lrat_unsat: proof rejected (rc = {rc})"
    let parts ← Tier1.PostKit.destructNativePost hPost 2
    let insE := parts.insE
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

end

/-! ## 2. Live End-to-End Attested Proofs (`Tier1.Host.None` → `.interp`) -/

@[expose] public section

def nvDimacsLit : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 50, 10, 49, 32, 48, 10, 45, 49, 32, 48, 10]

theorem nvDimacsBytes_eq : nvDimacsBytes = nvDimacsLit := by
  simp [nvDimacsBytes, nvBytesCnf, nvDimacsLit, encodeDimacs, cnfMaxVar,
    encodeDimacsClause, encodeDimacsLit, natToBytes, natToBytesAux,
    LeanQbe.T.Examples.Dimacs.natToBytesAux, CNF.empty, CNF.add]

def nvRatDimacsLit : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 51, 32, 54, 10,
   45, 49, 32, 50, 32, 51, 32, 48, 10,
   45, 49, 32, 50, 32, 45, 51, 32, 48, 10,
   45, 49, 32, 45, 50, 32, 51, 32, 48, 10,
   45, 49, 32, 45, 50, 32, 45, 51, 32, 48, 10,
   49, 32, 50, 32, 48, 10,
   49, 32, 45, 50, 32, 48, 10]

end

public section
syntax "emit_native_lrat_demo" : command
end

public meta section
macro_rules
  | `(emit_native_lrat_demo) => do
    let t1 := Lean.mkIdent `rup_del_unsat
    let t2 := Lean.mkIdent `non_rup_rat_bytes_unsat
    let t3 := Lean.mkIdent `nvRatCnf_unsat_attested
    let t4 := Lean.mkIdent `invalid_rup_rejected
    let t5 := Lean.mkIdent `omitted_rat_hint_rejected
    `(public section
      public theorem $t1 :
          ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
        rw [nvDimacsBytes_eq]
        native_lrat_unsat 512 nvDimacsLit nvLratAcceptBytes
      public theorem $t2 :
          ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
        rw [nvRatDimacsBytes_eq]
        change ∃ cnf, parseDimacs nvRatDimacsLit = some cnf ∧ cnf.Unsat
        native_lrat_unsat 1024 nvRatDimacsLit nvRatAcceptBytes
      public theorem $t3 : nvRatCnf.Unsat := by
        obtain ⟨cnf, hp, hu⟩ := $t2
        have hparse : parseDimacs nvRatDimacsBytes = some nvRatCnf :=
          parseDimacs_encodeDimacs nvRatCnf_valid
        rw [hparse] at hp
        exact Option.some.inj hp ▸ hu
      public theorem $t4 : True := by
        fail_if_success
          have : ∃ cnf, parseDimacs nvDimacsBytes = some cnf ∧ cnf.Unsat := by
            rw [nvDimacsBytes_eq]
            native_lrat_unsat 512 nvDimacsLit nvLratRejectBytes
        trivial
      public theorem $t5 : True := by
        fail_if_success
          have : ∃ cnf, parseDimacs nvRatDimacsBytes = some cnf ∧ cnf.Unsat := by
            rw [nvRatDimacsBytes_eq]
            change ∃ cnf, parseDimacs nvRatDimacsLit = some cnf ∧ cnf.Unsat
            native_lrat_unsat 1024 nvRatDimacsLit nvRatRejectOmitBytes
        trivial
      end
      run_meta auditLratDemo [``$t1, ``$t2, ``$t3] [``$t4, ``$t5]
      #print axioms $t1
      #print axioms $t2
      #print axioms $t3
      #print axioms $t4
      #print axioms $t5)
end

emit_native_lrat_demo

end LratDemo
