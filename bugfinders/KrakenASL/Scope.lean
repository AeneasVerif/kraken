module

public import KrakenASL.Encodable

open Kraken.AArch64

/-!
# What is out of scope, and why

The headline `kraken_matches_asl` is vacuous outside `Instr.inScope` (`Encodable.lean`). This file
lists the complement as a ledger of reasons: `Instr.knownGap`, with one commented line per reason,
each pointing to `GAPS.md`, `RATCHET.md` or the spec. `scope_total` (`Proofs/Scope.lean`) proves
that every instruction is in scope or in the ledger, and `knownGap_not_inScope` that nothing is in
both, so the ledger is exactly the complement of the scope.

No match in this file has a catch-all arm (CI checks it: `translate/check-scope.py`). Every
`Operation` constructor is named in `Instr.knownGap`, and every operand that `Instr.inScope` looks
inside (`AddrOrLit`, `Literal`, `AddrOff` with its `Index`, `ExtOrImmReg`) is split into all of its
constructors by a helper below. So a new Kraken constructor, or a new constructor of one of those
operand types, breaks the build here, and a new shape that falls outside `Instr.inScope` breaks
`scope_total`, until it is either brought into scope or listed here with its reason
(`CONTRIBUTING.md`).

What is claimed is then: every instruction outside `Instr.knownGap` and `Instr.excluded` (in scope,
but Kraken is unsound there, or its word is not what an assembler makes of Kraken's text), for every
operand an assembler accepts. The ledger covers exactly what `Instr.inScope` decides.
`Instr.isEncodable` also rejects some shapes whatever the values of the constants: an extended
register of the wrong width (`extRegFits`: an `X` register at 32 bits), an add/subtract shifted by
`ROR` (`addSubShiftFits`), an index register whose width does not match its extension, or whose
shift is neither `#0` nor the access size's log2 (`memExtRegFits`, `narrowRegFits`), and an
operand that Kraken's syntax holds as a number rather than a constant expression and that does not
fit its field (a shift amount, a `TBZ`/`TBNZ` bit, a `CCMP`/`CCMN` immediate or flags, a bitfield
or `EXTR` position, a literal branch or address target that is misaligned or out of reach).
`RATCHET.md` ("Assembler forms with no encoding") lists these shapes, and
`translate/check-encodings.py` guards them: it fails when an assembler accepts an instruction the
encoder rejects, unless the instruction falls in one of those named categories.
-/

@[expose] public section

namespace KrakenASL

/-! ## The ledger

Each reason is one of three kinds, said in its docstring:

- **No encoding.** A64 has no instruction word for it, and GNU as and clang reject Kraken's
  spelling of it; the claim loses nothing.
- **By design.** Not one instruction: the assembler turns Kraken's text into more than an
  instruction word, so there is no single word to run the spec on.
- **Gap.** The toolchain encodes it, and it is out of scope until a `GAPS.md` entry is closed.
  None at present. -/

/-- **By design** (`RATCHET.md`, "Current state"). `ldr x0, =imm` (`Literal.pool`): the assembler
places the constant in a literal pool and emits a load from it, so the instruction is a word and a
data item at an address the assembler picks, not one word. A load from a label (`Literal.addr`)
is in scope. -/
def _root_.Kraken.AArch64.Literal.pooled : Literal → Bool
  | .addr _ => false
  | .pool _ => true

/-- The ledger's entry for the offset of a single-register load or store with an address
(`STR`, `LDRB`, `STRB`, `LDRH`, `STRH`, `LDRSB`, `LDRSH`, and `LDR` and `LDRSW` from an address):
none, as every offset form is in scope (unsigned offset, pre- and post-index, register offset). It
names every form so that a new one breaks the build here. -/
def _root_.Kraken.AArch64.AddrOff.singleGap : AddrOff → Bool
  | .imm ⟨_, none⟩ | .imm ⟨_, some .Pre⟩ | .imm ⟨_, some .Post⟩ | .reg _ => false

/-- The ledger's entry for the source of `LDR` and `LDRSW`: an address as `AddrOff.singleGap`, or
a literal as `Literal.pooled`. -/
def _root_.Kraken.AArch64.AddrOrLit.loadGap : AddrOrLit → Bool
  | .addr a => a.off.singleGap
  | .lit l => l.pooled

/-- **No encoding** (`RATCHET.md`, "Current state"). `PRFM` with writeback (pre- or post-index):
A64's prefetches have an unsigned offset, a register offset or a label, never writeback, and
Kraken's parser rejects it. -/
def _root_.Kraken.AArch64.AddrOff.prfmWriteback : AddrOff → Bool
  | .imm ⟨_, none⟩ => false
  | .imm ⟨_, some .Pre⟩ | .imm ⟨_, some .Post⟩ => true
  | .reg _ => false

/-- **No encoding** (`GAPS.md`, "Out of scope"; `ASL_FINDINGS.md`, "Kraken candidates found by
reading"). `LDP`, `STP` and `LDPSW` with a register offset: A64's load and store pairs have only an
immediate offset (signed offset, pre- and post-index), GNU as and clang reject
`ldp x0, x1, [x2, x3]`, and Kraken's parser never builds it (`elabPairOp` takes an immediate offset
only), but Kraken's `Operation` admits it (`AddrExpr` with `AddrOff.reg`), and its semantics give
it a meaning. -/
def _root_.Kraken.AArch64.AddrOff.pairRegister : AddrOff → Bool
  | .imm ⟨_, none⟩ | .imm ⟨_, some .Pre⟩ | .imm ⟨_, some .Post⟩ => false
  | .reg _ => true

/-- The ledger's entry for the second source of an add/subtract (extended register or immediate):
none, as both forms are in scope. It names both so that a new form breaks the build here. -/
def _root_.Kraken.AArch64.ExtOrImmReg.addSubGap : ExtOrImmReg → Bool
  | .ext _ | .imm _ => false

/-- The instructions outside `Instr.inScope`, by reason: exactly the complement of the scope
(`scope_total`, `knownGap_not_inScope`, `Proofs/Scope.lean`). `Instr.excluded` is not here: those
instructions are in scope, and the headline leaves them out by its hypothesis. No catch-all arm:
every `Operation` constructor is named. -/
def _root_.Kraken.AArch64.Instr.knownGap : Instr → Bool
  -- Loads and stores.
  | ⟨_, .LDR _ src⟩ | ⟨_, .LDRSW _ src⟩ => src.loadGap              -- by design: `ldr x0, =imm`
  | ⟨_, .PRFM _ a⟩ => a.off.prfmWriteback                           -- no encoding: writeback
  | ⟨_, .LDP _ _ a⟩ | ⟨_, .STP _ _ a⟩ | ⟨_, .LDPSW _ _ a⟩ =>
    a.off.pairRegister                                              -- no encoding: register offset
  | ⟨_, .STR _ a⟩ | ⟨_, .LDRB _ a⟩ | ⟨_, .STRB _ a⟩ | ⟨_, .LDRH _ a⟩ | ⟨_, .STRH _ a⟩
  | ⟨_, .LDRSB _ a⟩ | ⟨_, .LDRSH _ a⟩ => a.off.singleGap
  | ⟨_, .LDUR ..⟩ | ⟨_, .STUR ..⟩ | ⟨_, .LDURB ..⟩ | ⟨_, .STURB ..⟩ | ⟨_, .LDURSB ..⟩
  | ⟨_, .LDURH ..⟩ | ⟨_, .STURH ..⟩ | ⟨_, .LDURSH ..⟩ | ⟨_, .LDURSW ..⟩ => false
  -- Arithmetic.
  | ⟨_, .ADD_e _ _ s⟩ | ⟨_, .ADDS_e _ _ s⟩ | ⟨_, .SUB_e _ _ s⟩ | ⟨_, .SUBS_e _ _ s⟩ => s.addSubGap
  | ⟨_, .ADD_s ..⟩ | ⟨_, .ADDS_s ..⟩ | ⟨_, .SUB_s ..⟩ | ⟨_, .SUBS_s ..⟩ => false
  | ⟨_, .ADC ..⟩ | ⟨_, .ADCS ..⟩ | ⟨_, .SBC ..⟩ | ⟨_, .SBCS ..⟩ => false
  | ⟨_, .SDIV ..⟩ | ⟨_, .UDIV ..⟩ => false
  | ⟨_, .MADD ..⟩ | ⟨_, .MSUB ..⟩ | ⟨_, .SMULH ..⟩ | ⟨_, .UMULH ..⟩ => false
  | ⟨_, .SMADDL ..⟩ | ⟨_, .UMADDL ..⟩ | ⟨_, .SMSUBL ..⟩ | ⟨_, .UMSUBL ..⟩ => false
  -- Logic, bitfields, moves, shifts.
  | ⟨_, .AND_i ..⟩ | ⟨_, .AND_s ..⟩ | ⟨_, .ANDS_i ..⟩ | ⟨_, .ANDS_s ..⟩ | ⟨_, .ORR_i ..⟩ => false
  | ⟨_, .ORR_s ..⟩ | ⟨_, .ORN_s ..⟩ | ⟨_, .EOR_i ..⟩ | ⟨_, .EOR_s ..⟩ | ⟨_, .EON_s ..⟩ => false
  | ⟨_, .BIC_s ..⟩ | ⟨_, .BICS_s ..⟩ => false
  | ⟨_, .BFM ..⟩ | ⟨_, .SBFM ..⟩ | ⟨_, .UBFM ..⟩ | ⟨_, .EXTR ..⟩ => false
  | ⟨_, .CLZ ..⟩ | ⟨_, .CLS ..⟩ | ⟨_, .RBIT ..⟩ | ⟨_, .REV ..⟩ | ⟨_, .REV16 ..⟩ | ⟨_, .REV32 ..⟩ => false
  | ⟨_, .MOVZ ..⟩ | ⟨_, .MOVK ..⟩ | ⟨_, .MOVN ..⟩ => false
  | ⟨_, .LSLV ..⟩ | ⟨_, .LSRV ..⟩ | ⟨_, .ASRV ..⟩ | ⟨_, .RORV ..⟩ => false
  -- Conditional select and compare.
  | ⟨_, .CSEL ..⟩ | ⟨_, .CSINC ..⟩ | ⟨_, .CSINV ..⟩ | ⟨_, .CSNEG ..⟩ => false
  | ⟨_, .CCMP_reg ..⟩ | ⟨_, .CCMP_imm ..⟩ | ⟨_, .CCMN_reg ..⟩ | ⟨_, .CCMN_imm ..⟩ => false
  -- Addresses and control flow.
  | ⟨_, .ADR ..⟩ | ⟨_, .ADRP ..⟩ => false
  | ⟨_, .B ..⟩ | ⟨_, .B_cond ..⟩ | ⟨_, .BL ..⟩ | ⟨_, .BLR ..⟩ | ⟨_, .BR ..⟩ | ⟨_, .RET ..⟩ => false
  | ⟨_, .CBZ ..⟩ | ⟨_, .CBNZ ..⟩ | ⟨_, .TBZ ..⟩ | ⟨_, .TBNZ ..⟩ => false
  -- Hints and barriers.
  | ⟨_, .NOP⟩ | ⟨_, .DMB ..⟩ | ⟨_, .DSB ..⟩ | ⟨_, .ISB⟩ => false

/-! ## Dead shapes

The shapes in scope that the encoder rejects at every placement, whatever the labels: the headline
holds vacuously for them. Each is a part of Kraken's syntax that holds a register, or a number,
outside what A64 encodes, or a literal constant that does not fit its field (an add/subtract
immediate of 4096, a misaligned offset, a branch offset out of reach). Kraken's parser rejects the
register and number shapes in concrete text (`ASL_FINDINGS.md`, "Kraken candidates found by
reading"); `RATCHET.md` ("Assembler forms with no encoding") lists them, and
`translate/check-encodings.py` reports them by category.

`deadShape_not_encodable` (`Proofs/Scope.lean`) proves that a dead shape has no encoding under the
headline's own valuation (`ConstExpr.interp!`), for every labelling and placement;
`encodable_of_not_deadShape`, that a shape in scope that is not dead has one, for every labelling
and placement, when all its constants are literals (`Instr.literalOnly`). A literal's value is the
same everywhere, and the encoder takes a literal branch, `ADR` or `ADRP` target as the offset itself
(`branchOffset`, `adrpOffset`), so a literal decides its own case.

A constant that mentions a label or `.` is never called dead, and the second theorem says nothing
about it. Such a constant may still be fixed: `add x0, x1, #(l - l + 4096)` has the immediate 4096
under every labelling, so it has no encoding, but `deadShape` does not evaluate it, and calls the
shape live. Deciding such constants would need the range of an expression over every labelling and
placement, which these theorems do not attempt. -/

/-- **Dead**: a literal (`.int64`) that `fits` rejects. A constant that mentions a label or `.` is
never dead here, even when its value is fixed (`l - l + 4096`, above). -/
def _root_.Kraken.AArch64.ConstExpr.deadLit (fits : Int64 → Bool) : ConstExpr → Bool
  | .int64 v => !fits v
  | .label _ | .after_current_instruction | .add .. | .sub .. | .pg_hi21 _ | .lo12 _ => false

/-- **Dead**: the extended register of an add/subtract at width `w` has a width no assembler
accepts (`extRegFits`: an `X` register at 32 bits), or its literal immediate is not `0`-`4095`. -/
def _root_.Kraken.AArch64.ExtOrImmReg.deadAddSub (w : RegWidth) : ExtOrImmReg → Bool
  | .ext er => !extRegFits w er
  | .imm ⟨c, _⟩ => c.deadLit fun v => decide (0 ≤ v.toInt ∧ v.toInt < 4096)

/-- **Dead**: a literal immediate offset that `imm` rejects (with its writeback), or a register
index that `reg` rejects (`memExtRegFits`, `narrowRegFits`: its width does not match its
extension, or its shift is neither `#0` nor the access size's log2). -/
def _root_.Kraken.AArch64.AddrOff.dead (imm : Option Index → Int64 → Bool)
    (reg : MemExtRegExpr → Bool) : AddrOff → Bool
  | .imm ⟨c, ix⟩ => c.deadLit (imm ix)
  | .reg er => !reg er

/-- As `AddrOff.dead`, for the source of `LDR` and `LDRSW`. A load from a label is never dead: the
label is not a literal. -/
def _root_.Kraken.AArch64.AddrOrLit.dead (imm : Option Index → Int64 → Bool)
    (reg : MemExtRegExpr → Bool) : AddrOrLit → Bool
  | .addr a => a.off.dead imm reg
  | .lit _ => false

/-- The shapes in scope with no encoding at any placement (`deadShape_not_encodable`), by reason.
Outside the scope its value says nothing: those instructions are the ledger's (`Instr.knownGap`).
The literal targets of branches and `ADR`/`ADRP` are offsets (`branchOffset`, `adrpOffset`). No
catch-all arm: every `Operation` constructor is named. -/
def _root_.Kraken.AArch64.Instr.deadShape : Instr → Bool
  -- Loads and stores: a literal offset that does not fit; a register index that does not fit.
  | ⟨w, .LDR _ src⟩ => src.dead (ldStImmFits w) (memExtRegFits w)
  | ⟨w, .STR _ a⟩ => a.off.dead (ldStImmFits w) (memExtRegFits w)
  | ⟨_, .LDRSW _ src⟩ => src.dead (ldStImmFits .W32) (narrowRegFits .W32)
  | ⟨_, .LDRB _ a⟩ | ⟨_, .STRB _ a⟩ | ⟨_, .LDRSB _ a⟩ =>
    a.off.dead (ldStImmFits .W8) (narrowRegFits .W8)
  | ⟨_, .LDRH _ a⟩ | ⟨_, .STRH _ a⟩ | ⟨_, .LDRSH _ a⟩ =>
    a.off.dead (ldStImmFits .W16) (narrowRegFits .W16)
  | ⟨_, .PRFM _ a⟩ => a.off.dead (fun _ => uoffFits 8) (memExtRegFits .W64)
  | ⟨w, .LDP _ _ a⟩ | ⟨w, .STP _ _ a⟩ =>
    a.off.dead (fun _ => pairFits (w : MemWidth).bytes) fun _ => true
  | ⟨_, .LDPSW _ _ a⟩ => a.off.dead (fun _ => pairFits 4) fun _ => true
  | ⟨_, .LDUR _ ⟨_, c⟩⟩ | ⟨_, .STUR _ ⟨_, c⟩⟩ | ⟨_, .LDURB _ ⟨_, c⟩⟩ | ⟨_, .STURB _ ⟨_, c⟩⟩
  | ⟨_, .LDURSB _ ⟨_, c⟩⟩ | ⟨_, .LDURH _ ⟨_, c⟩⟩ | ⟨_, .STURH _ ⟨_, c⟩⟩ | ⟨_, .LDURSH _ ⟨_, c⟩⟩
  | ⟨_, .LDURSW _ ⟨_, c⟩⟩ => c.deadLit simm9Fits
  -- Arithmetic: an extended register of the wrong width, or a literal immediate that does not fit;
  -- a shift by `ROR`, or by an amount outside the width (`addSubShiftFits`).
  | ⟨w, .ADD_e _ _ s⟩ | ⟨w, .ADDS_e _ _ s⟩ | ⟨w, .SUB_e _ _ s⟩ | ⟨w, .SUBS_e _ _ s⟩ =>
    s.deadAddSub w
  | ⟨_, .ADD_s _ _ e⟩ | ⟨_, .ADDS_s _ _ e⟩ | ⟨_, .SUB_s _ _ e⟩ | ⟨_, .SUBS_s _ _ e⟩ =>
    !addSubShiftFits e
  | ⟨_, .ADC ..⟩ | ⟨_, .ADCS ..⟩ | ⟨_, .SBC ..⟩ | ⟨_, .SBCS ..⟩ => false
  | ⟨_, .SDIV ..⟩ | ⟨_, .UDIV ..⟩ => false
  | ⟨_, .MADD ..⟩ | ⟨_, .MSUB ..⟩ | ⟨_, .SMULH ..⟩ | ⟨_, .UMULH ..⟩ => false
  | ⟨_, .SMADDL ..⟩ | ⟨_, .UMADDL ..⟩ | ⟨_, .SMSUBL ..⟩ | ⟨_, .UMSUBL ..⟩ => false
  -- Logic, bitfields, moves, shifts: a literal immediate that does not fit; a shift amount outside
  -- the width (`shiftFits`); a bitfield or `EXTR` position outside the width.
  | ⟨w, .AND_i _ _ c⟩ | ⟨w, .ANDS_i _ _ c⟩ | ⟨w, .ORR_i _ _ c⟩ | ⟨w, .EOR_i _ _ c⟩ =>
    c.deadLit fun v => (logImmFields w v).isSome
  | ⟨w, .AND_s _ _ e⟩ | ⟨w, .ANDS_s _ _ e⟩ | ⟨w, .ORR_s _ _ e⟩ | ⟨w, .ORN_s _ _ e⟩
  | ⟨w, .EOR_s _ _ e⟩ | ⟨w, .EON_s _ _ e⟩ | ⟨w, .BIC_s _ _ e⟩ | ⟨w, .BICS_s _ _ e⟩ =>
    !shiftFits w e.amount
  | ⟨w, .BFM _ _ immr imms⟩ | ⟨w, .SBFM _ _ immr imms⟩ | ⟨w, .UBFM _ _ immr imms⟩ =>
    !decide (immr < w.bits ∧ imms < w.bits)
  | ⟨w, .EXTR _ _ _ lsb⟩ => !decide (lsb < w.bits)
  | ⟨_, .CLZ ..⟩ | ⟨_, .CLS ..⟩ | ⟨_, .RBIT ..⟩ | ⟨_, .REV ..⟩ | ⟨_, .REV16 ..⟩ => false
  | ⟨_, .REV32 ..⟩ => false
  | ⟨_, .MOVZ _ c _⟩ | ⟨_, .MOVK _ c _⟩ | ⟨_, .MOVN _ c _⟩ => c.deadLit imm16Fits
  | ⟨_, .LSLV ..⟩ | ⟨_, .LSRV ..⟩ | ⟨_, .ASRV ..⟩ | ⟨_, .RORV ..⟩ => false
  -- Conditional select and compare: flags above 15, an immediate above 31.
  | ⟨_, .CSEL ..⟩ | ⟨_, .CSINC ..⟩ | ⟨_, .CSINV ..⟩ | ⟨_, .CSNEG ..⟩ => false
  | ⟨_, .CCMP_reg _ _ nzcv _⟩ | ⟨_, .CCMN_reg _ _ nzcv _⟩ => !decide (nzcv < 16)
  | ⟨_, .CCMP_imm _ imm nzcv _⟩ | ⟨_, .CCMN_imm _ imm nzcv _⟩ => !decide (imm < 32 ∧ nzcv < 16)
  -- Addresses and control flow: a literal offset out of reach or misaligned; a `TBZ`/`TBNZ` bit
  -- outside the width.
  | ⟨_, .ADR _ t⟩ => t.deadLit adrFits
  | ⟨_, .ADRP _ t⟩ => t.deadLit adrpFits
  | ⟨_, .B t⟩ | ⟨_, .BL t⟩ => t.deadLit (offsetFits 26)
  | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ => t.deadLit (offsetFits 19)
  | ⟨w, .TBZ _ bit t⟩ | ⟨w, .TBNZ _ bit t⟩ => !decide (bit < w.bits) || t.deadLit (offsetFits 14)
  | ⟨_, .BLR ..⟩ | ⟨_, .BR ..⟩ | ⟨_, .RET ..⟩ => false
  -- Hints and barriers.
  | ⟨_, .NOP⟩ | ⟨_, .DMB ..⟩ | ⟨_, .DSB ..⟩ | ⟨_, .ISB⟩ => false

/-- A literal (`.int64`): its value is the same under every labelling and placement. -/
def _root_.Kraken.AArch64.ConstExpr.isLit : ConstExpr → Bool
  | .int64 _ => true
  | .label _ | .after_current_instruction | .add .. | .sub .. | .pg_hi21 _ | .lo12 _ => false

/-- The constants of an address are literals. -/
def _root_.Kraken.AArch64.AddrOff.literalOnly : AddrOff → Bool
  | .imm ⟨c, _⟩ => c.isLit
  | .reg _ => true

/-- The constants of the source of `LDR` and `LDRSW` are literals; a label (`Literal.addr`) or a
pooled constant is not. -/
def _root_.Kraken.AArch64.AddrOrLit.literalOnly : AddrOrLit → Bool
  | .addr a => a.off.literalOnly
  | .lit (.addr _) | .lit (.pool _) => false

/-- Every constant of `i` is a literal (`.int64`), and `i` names no label: what it means does not
depend on the labelling or the placement, so `encodable_of_not_deadShape` can decide it. No
catch-all arm: every `Operation` constructor is named. -/
def _root_.Kraken.AArch64.Instr.literalOnly : Instr → Bool
  | ⟨_, .LDR _ src⟩ | ⟨_, .LDRSW _ src⟩ => src.literalOnly
  | ⟨_, .STR _ a⟩ | ⟨_, .LDRB _ a⟩ | ⟨_, .STRB _ a⟩ | ⟨_, .LDRH _ a⟩ | ⟨_, .STRH _ a⟩
  | ⟨_, .LDRSB _ a⟩ | ⟨_, .LDRSH _ a⟩ | ⟨_, .PRFM _ a⟩ => a.off.literalOnly
  | ⟨_, .LDP _ _ a⟩ | ⟨_, .STP _ _ a⟩ | ⟨_, .LDPSW _ _ a⟩ => a.off.literalOnly
  | ⟨_, .LDUR _ ⟨_, c⟩⟩ | ⟨_, .STUR _ ⟨_, c⟩⟩ | ⟨_, .LDURB _ ⟨_, c⟩⟩ | ⟨_, .STURB _ ⟨_, c⟩⟩
  | ⟨_, .LDURSB _ ⟨_, c⟩⟩ | ⟨_, .LDURH _ ⟨_, c⟩⟩ | ⟨_, .STURH _ ⟨_, c⟩⟩ | ⟨_, .LDURSH _ ⟨_, c⟩⟩
  | ⟨_, .LDURSW _ ⟨_, c⟩⟩ => c.isLit
  | ⟨_, .ADD_e _ _ (.imm ⟨c, _⟩)⟩ | ⟨_, .ADDS_e _ _ (.imm ⟨c, _⟩)⟩ | ⟨_, .SUB_e _ _ (.imm ⟨c, _⟩)⟩
  | ⟨_, .SUBS_e _ _ (.imm ⟨c, _⟩)⟩ => c.isLit
  | ⟨_, .ADD_e _ _ (.ext _)⟩ | ⟨_, .ADDS_e _ _ (.ext _)⟩ | ⟨_, .SUB_e _ _ (.ext _)⟩
  | ⟨_, .SUBS_e _ _ (.ext _)⟩ => true
  | ⟨_, .ADD_s ..⟩ | ⟨_, .ADDS_s ..⟩ | ⟨_, .SUB_s ..⟩ | ⟨_, .SUBS_s ..⟩ => true
  | ⟨_, .ADC ..⟩ | ⟨_, .ADCS ..⟩ | ⟨_, .SBC ..⟩ | ⟨_, .SBCS ..⟩ => true
  | ⟨_, .SDIV ..⟩ | ⟨_, .UDIV ..⟩ => true
  | ⟨_, .MADD ..⟩ | ⟨_, .MSUB ..⟩ | ⟨_, .SMULH ..⟩ | ⟨_, .UMULH ..⟩ => true
  | ⟨_, .SMADDL ..⟩ | ⟨_, .UMADDL ..⟩ | ⟨_, .SMSUBL ..⟩ | ⟨_, .UMSUBL ..⟩ => true
  | ⟨_, .AND_i _ _ c⟩ | ⟨_, .ANDS_i _ _ c⟩ | ⟨_, .ORR_i _ _ c⟩ | ⟨_, .EOR_i _ _ c⟩ => c.isLit
  | ⟨_, .AND_s ..⟩ | ⟨_, .ANDS_s ..⟩ | ⟨_, .ORR_s ..⟩ | ⟨_, .ORN_s ..⟩ | ⟨_, .EOR_s ..⟩ => true
  | ⟨_, .EON_s ..⟩ | ⟨_, .BIC_s ..⟩ | ⟨_, .BICS_s ..⟩ => true
  | ⟨_, .BFM ..⟩ | ⟨_, .SBFM ..⟩ | ⟨_, .UBFM ..⟩ | ⟨_, .EXTR ..⟩ => true
  | ⟨_, .CLZ ..⟩ | ⟨_, .CLS ..⟩ | ⟨_, .RBIT ..⟩ | ⟨_, .REV ..⟩ | ⟨_, .REV16 ..⟩ => true
  | ⟨_, .REV32 ..⟩ => true
  | ⟨_, .MOVZ _ c _⟩ | ⟨_, .MOVK _ c _⟩ | ⟨_, .MOVN _ c _⟩ => c.isLit
  | ⟨_, .LSLV ..⟩ | ⟨_, .LSRV ..⟩ | ⟨_, .ASRV ..⟩ | ⟨_, .RORV ..⟩ => true
  | ⟨_, .CSEL ..⟩ | ⟨_, .CSINC ..⟩ | ⟨_, .CSINV ..⟩ | ⟨_, .CSNEG ..⟩ => true
  | ⟨_, .CCMP_reg ..⟩ | ⟨_, .CCMP_imm ..⟩ | ⟨_, .CCMN_reg ..⟩ | ⟨_, .CCMN_imm ..⟩ => true
  | ⟨_, .ADR _ t⟩ | ⟨_, .ADRP _ t⟩ | ⟨_, .B t⟩ | ⟨_, .BL t⟩ | ⟨_, .B_cond _ t⟩ => t.isLit
  | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ | ⟨_, .TBZ _ _ t⟩ | ⟨_, .TBNZ _ _ t⟩ => t.isLit
  | ⟨_, .BLR ..⟩ | ⟨_, .BR ..⟩ | ⟨_, .RET ..⟩ => true
  | ⟨_, .NOP⟩ | ⟨_, .DMB ..⟩ | ⟨_, .DSB ..⟩ | ⟨_, .ISB⟩ => true

end KrakenASL
