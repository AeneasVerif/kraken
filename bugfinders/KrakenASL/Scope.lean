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

end KrakenASL
