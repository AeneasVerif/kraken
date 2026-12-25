module

public import KrakenASL.Statement
public import Lean
public meta import Lean

open Kraken.AArch64

/-!
# What is covered

`opCoverage`: every constructor of Kraken's `Operation`, with how far `KrakenASL` covers it. The
build checks that the table lists exactly the constructors, in order, so a constructor added to
Kraken breaks the build until it is classified here. Every label but `.gap` claims a proof, so
each needs a witness: an instruction of that constructor that is in scope, encodable and not excluded
(`provedWitnesses`, `witnesses_ok`), for which `kraken_matches_asl` is therefore not vacuous.

Unlike KrakenSDM's, this table has no `Instr.proved` behind it: in `KrakenASL` an instruction is
proved exactly when it is in scope (`Instr.inScope`), encodable and not excluded
(`kraken_matches_asl`, `scope_encoded`), and what is out of scope is the ledger `Instr.knownGap`
(`Scope.lean`). The table is then the per-constructor summary of those, and the witnesses show that
no constructor is entirely out of scope or entirely dead (no encodable instruction).
-/

open Lean Elab Command

/-- `check_coverage t for I` fails unless the names in table `t` are exactly the constructors of
inductive `I`, in declaration order. -/
elab "check_coverage " t:ident " for " i:ident : command => do
  let iN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let tN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let some (.inductInfo ii) := (← getEnv).find? iN | throwError "{iN} is not an inductive type"
  let names ← liftTermElabM do
    let e ← Meta.reduce (mkConst tN) (skipTypes := false)
    let some (_, es) := e.listLit? | throwError "{tN} does not reduce to a list literal"
    es.mapM fun p => do
      let p ← Meta.whnf p
      let args := p.getAppArgs
      unless args.size == 4 do throwError "an entry of {tN} is not a pair"
      -- A name literal `` `LDR `` is `Name.str Name.anonymous "LDR"`.
      let lit := args[2]!.find? fun e => e.isStringLit
      let some (.lit (.strVal s)) := lit | throwError "an entry of {tN} does not start with a name literal"
      return Name.mkSimple s
  let ctors := ii.ctors.map (·.componentsRev.head!)
  unless names == ctors do
    throwError "{tN} lists {names}, but {iN} has constructors {ctors}"

/-- `check_witnesses ws for t` fails, naming them, unless every constructor that the coverage
table `t` lists, but those labelled `.gap`, is the constructor of some instruction in the list `ws` (`provedWitnesses`). A
readable error message only: `witnesses_ok` is the kernel's check of the same and more. -/
elab "check_witnesses " ws:ident " for " t:ident : command => do
  let wsN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ws
  let tN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let missing ← liftTermElabM do
    let mut seen : List String := []
    let mut rest ← Meta.whnf (mkConst wsN)
    while rest.isAppOfArity ``List.cons 3 do
      let i ← Meta.whnf rest.appFn!.appArg!
      let op ← Meta.whnf i.appArg!
      let some c := op.getAppFn.constName? | throwError "a witness's operation is not a constructor term"
      seen := c.componentsRev.head!.toString :: seen
      rest ← Meta.whnf rest.appArg!
    let e ← Meta.reduce (mkConst tN) (skipTypes := false)
    let some (_, es) := e.listLit? | throwError "{tN} does not reduce to a list literal"
    let mut missing : Array String := #[]
    for p in es do
      let p ← Meta.whnf p
      -- `.gap` claims nothing, so needs no witness (`missingWitnesses`).
      if (← Meta.whnf p.getAppArgs[3]!).isConstOf `KrakenASL.Coverage.gap then continue
      let some (.lit (.strVal n)) := p.getAppArgs[2]!.find? (·.isStringLit)
        | throwError "an entry of {tN} does not start with a name literal"
      if !seen.contains n then missing := missing.push n
    return missing
  unless missing.isEmpty do
    throwError "in the coverage table, but without a witness in `provedWitnesses`: {missing}"

@[expose] public section

namespace KrakenASL

/-- How far `KrakenASL` covers a Kraken constructor. -/
inductive Coverage
  /-- Every shape of this constructor that an assembler encodes is in scope (`Instr.inScope`), so
  every instruction of it that the encoder accepts, outside `Instr.excluded`, has `MatchesASL`
  (`kraken_matches_asl`). Shapes with no encoding (`PRFM` with writeback, a pair with a register
  offset: `Instr.knownGap`; operands no assembler accepts: `Instr.isEncodable`) do not count
  against it. The build checks that the label is not empty: some instruction of the constructor in
  `provedWitnesses` is in scope, encodable and not excluded (`witnesses_ok`). -/
  | proved
  /-- As `.proved` where in scope, but some shape an assembler encodes from Kraken's text is out of
  scope, with its reason in `Instr.knownGap` (`Scope.lean`). Checked like `.proved`. -/
  | «partial»
  /-- No shape of this constructor is in scope yet: each is in `Instr.knownGap` as a gap, with its
  `GAPS.md` entry (`CONTRIBUTING.md`, "Checking a Kraken PR that adds an instruction"). Nothing is
  claimed for it, so it needs no witness. None at present. -/
  | gap
  deriving DecidableEq, Repr

/-- Each constructor of Kraken's `Operation`, in declaration order, with its coverage. -/
def opCoverage : List (Name × Coverage) :=
  [ -- `LDR`: `ldr x0, =imm` (`Literal.pool`) is out of scope by design (`Instr.knownGap`): the
    -- assembler places the constant in a pool, so it is not one instruction.
    (`LDR, .partial), (`STR, .proved), (`LDUR, .proved), (`STUR, .proved),
    (`LDP, .proved), (`STP, .proved), (`LDRB, .proved), (`LDURB, .proved), (`STRB, .proved),
    (`STURB, .proved), (`LDRSB, .proved), (`LDURSB, .proved), (`LDRH, .proved), (`LDURH, .proved),
    (`STRH, .proved), (`STURH, .proved), (`LDRSH, .proved), (`LDURSH, .proved),
    -- `LDRSW`: `Literal.pool` is in the ledger too, but Kraken's parser rejects `ldrsw x0, =imm`.
    (`LDRSW, .proved), (`LDURSW, .proved), (`LDPSW, .proved),
    (`ADD_e, .proved), (`ADD_s, .proved), (`ADDS_e, .proved), (`ADDS_s, .proved),
    (`SUB_e, .proved), (`SUB_s, .proved), (`SUBS_e, .proved), (`SUBS_s, .proved),
    (`ADC, .proved), (`ADCS, .proved), (`SBC, .proved), (`SBCS, .proved),
    (`SDIV, .proved), (`UDIV, .proved),
    (`MADD, .proved), (`MSUB, .proved), (`SMULH, .proved), (`UMULH, .proved),
    (`SMADDL, .proved), (`UMADDL, .proved), (`SMSUBL, .proved), (`UMSUBL, .proved),
    (`AND_i, .proved), (`AND_s, .proved), (`ANDS_i, .proved), (`ANDS_s, .proved),
    (`ORR_i, .proved), (`ORR_s, .proved), (`ORN_s, .proved), (`EOR_i, .proved), (`EOR_s, .proved),
    (`EON_s, .proved), (`BIC_s, .proved), (`BICS_s, .proved),
    (`BFM, .proved), (`SBFM, .proved), (`UBFM, .proved), (`CLZ, .proved), (`CLS, .proved),
    (`RBIT, .proved), (`REV, .proved), (`REV16, .proved), (`REV32, .proved), (`EXTR, .proved),
    (`MOVZ, .proved), (`MOVK, .proved), (`MOVN, .proved),
    (`LSLV, .proved), (`LSRV, .proved), (`ASRV, .proved), (`RORV, .proved),
    (`CSEL, .proved), (`CSINC, .proved), (`CSINV, .proved), (`CSNEG, .proved),
    (`CCMP_reg, .proved), (`CCMP_imm, .proved), (`CCMN_reg, .proved), (`CCMN_imm, .proved),
    (`ADR, .proved), (`ADRP, .proved),
    (`B, .proved), (`B_cond, .proved), (`BL, .proved), (`BLR, .proved), (`BR, .proved),
    (`RET, .proved), (`CBZ, .proved), (`CBNZ, .proved), (`TBZ, .proved), (`TBNZ, .proved),
    (`NOP, .proved), (`PRFM, .proved), (`DMB, .proved), (`DSB, .proved), (`ISB, .proved)]

check_coverage opCoverage for Kraken.AArch64.Operation

/-- The coverage of an instruction's constructor. -/
def _root_.Kraken.AArch64.Instr.coverage (i : Instr) : Option Coverage :=
  (opCoverage[i.operation.ctorIdx]?).map (·.2)

/-! ## Witnesses for the labels

Every label in `opCoverage` but `.gap` is a claim the build checks: the constructor has an instruction that
the encoder accepts and that is not excluded, so `kraken_matches_asl` says something about it.
Without this, a constructor that `Instr.inScope` dropped, or whose every shape `Instr.isEncodable`
rejected, would be covered only vacuously. -/

/-- The value of a constant in a witness: a literal is its value, anything else (a label) 0, so
that every branch and address target is the instruction itself. -/
def witnessVal : ConstExpr → Int64
  | .int64 n => n
  | .label _ | .after_current_instruction | .add .. | .sub .. | .pg_hi21 _ | .lo12 _ => 0

/-- One instruction of each constructor: in scope, encodable under `witnessVal` and not excluded
(`witnesses_ok`). -/
def provedWitnesses : List Instr :=
  let z (w : RegWidth) (x : XReg) : RegOrZr w := .low (.reg x) w
  let s (w : RegWidth) (x : XReg) : RegOrSp w := .low (.reg x) w
  let (x0, x1, x2, x3) := (z .W64 .X0, z .W64 .X1, z .W64 .X2, z .W64 .X3)
  let (w0, w1, w2) := (z .W32 .X0, z .W32 .X1, z .W32 .X2)
  let a : AddrExpr := ⟨s .W64 .X2, .imm ⟨.int64 0, none⟩⟩
  let u : UnscaledAddrExpr := ⟨s .W64 .X2, .int64 0⟩
  let k : ExtOrImmReg := .imm ⟨.int64 1, .S0⟩
  let sh : ShiftRegExpr .W64 := ⟨x2, 0, .LSL⟩
  let one : ConstExpr := .int64 1
  let l : ConstExpr := .label "l"
  let q (op : Operation .W64) : Instr := ⟨.W64, op⟩
  let d (op : Operation .W32) : Instr := ⟨.W32, op⟩
  [q (.LDR x0 (.addr a)), q (.STR x0 a), q (.LDUR x0 u), q (.STUR x0 u), q (.LDP x0 x1 a),
   q (.STP x0 x1 a), d (.LDRB w0 a), d (.LDURB w0 u), d (.STRB w0 a), d (.STURB w0 u),
   q (.LDRSB x0 a), q (.LDURSB x0 u), d (.LDRH w0 a), d (.LDURH w0 u), d (.STRH w0 a),
   d (.STURH w0 u), q (.LDRSH x0 a), q (.LDURSH x0 u), q (.LDRSW x0 (.addr a)), q (.LDURSW x0 u),
   q (.LDPSW x0 x1 a),
   q (.ADD_e (s .W64 .X0) (s .W64 .X1) k), q (.ADD_s x0 x1 sh), q (.ADDS_e x0 (s .W64 .X1) k),
   q (.ADDS_s x0 x1 sh), q (.SUB_e (s .W64 .X0) (s .W64 .X1) k), q (.SUB_s x0 x1 sh),
   q (.SUBS_e x0 (s .W64 .X1) k), q (.SUBS_s x0 x1 sh),
   q (.ADC x0 x1 x2), q (.ADCS x0 x1 x2), q (.SBC x0 x1 x2), q (.SBCS x0 x1 x2),
   q (.SDIV x0 x1 x2), q (.UDIV x0 x1 x2),
   q (.MADD x0 x1 x2 x3), q (.MSUB x0 x1 x2 x3), q (.SMULH x0 x1 x2), q (.UMULH x0 x1 x2),
   q (.SMADDL x0 w1 w2 x3), q (.UMADDL x0 w1 w2 x3), q (.SMSUBL x0 w1 w2 x3),
   q (.UMSUBL x0 w1 w2 x3),
   d (.AND_i (s .W32 .X0) w1 one), q (.AND_s x0 x1 sh), d (.ANDS_i w0 w1 one), q (.ANDS_s x0 x1 sh),
   d (.ORR_i (s .W32 .X0) w1 one), q (.ORR_s x0 x1 sh), q (.ORN_s x0 x1 sh),
   d (.EOR_i (s .W32 .X0) w1 one), q (.EOR_s x0 x1 sh), q (.EON_s x0 x1 sh), q (.BIC_s x0 x1 sh),
   q (.BICS_s x0 x1 sh),
   q (.BFM x0 x1 0 0), q (.SBFM x0 x1 0 0), q (.UBFM x0 x1 0 0), q (.CLZ x0 x1), q (.CLS x0 x1),
   q (.RBIT x0 x1), q (.REV x0 x1), q (.REV16 x0 x1), q (.REV32 x0 x1), q (.EXTR x0 x1 x2 0),
   q (.MOVZ x0 one .LSL0), q (.MOVK x0 one .LSL0), q (.MOVN x0 one .LSL0),
   q (.LSLV x0 x1 x2), q (.LSRV x0 x1 x2), q (.ASRV x0 x1 x2), q (.RORV x0 x1 x2),
   q (.CSEL x0 x1 x2 .EQ), q (.CSINC x0 x1 x2 .EQ), q (.CSINV x0 x1 x2 .EQ),
   q (.CSNEG x0 x1 x2 .EQ),
   q (.CCMP_reg x0 x1 0 .EQ), q (.CCMP_imm x0 0 0 .EQ), q (.CCMN_reg x0 x1 0 .EQ),
   q (.CCMN_imm x0 0 0 .EQ),
   q (.ADR x0 l), q (.ADRP x0 l),
   q (.B l), q (.B_cond .EQ l), q (.BL l), q (.BLR x0), q (.BR x0), q (.RET x0),
   q (.CBZ x0 l), q (.CBNZ x0 l), q (.TBZ x0 0 l), q (.TBNZ x0 0 l),
   q .NOP, q (.PRFM .pldl1keep a), q (.DMB .sy), q (.DSB .sy), q .ISB]

/-- A witness is in scope, encodable and not excluded. -/
def witnessOk (i : Instr) : Bool := i.inScope && i.isEncodable witnessVal && !i.excluded

/-- Some witness has constructor number `k`. -/
def witnessed (k : Nat) : Bool := provedWitnesses.any (·.operation.ctorIdx == k)

/-- The constructors in the table without a witness, but those labelled `.gap`. -/
def missingWitnesses : List Name :=
  (List.range opCoverage.length).filterMap fun k =>
    match opCoverage[k]? with
    | some (n, c) => if c == .gap || witnessed k then none else some n
    | none => none

/-- The constructors of the witnesses that are not in scope, encodable and not excluded: if
`witnesses_ok` fails, reducing this names them. -/
def badWitnesses : List Name :=
  (provedWitnesses.filter (!witnessOk ·)).filterMap fun i => (opCoverage[i.operation.ctorIdx]?).map (·.1)

check_witnesses provedWitnesses for opCoverage

/-- Every constructor has a witness, and every witness is in scope, encodable and not excluded,
checked by the kernel. If this fails, `badWitnesses` names the constructors of the bad witnesses
(`check_witnesses` above names the missing ones). -/
theorem witnesses_ok : (provedWitnesses.all witnessOk && missingWitnesses.isEmpty) = true := by
  decide +kernel

end KrakenASL
