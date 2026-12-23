module

public import KrakenASL.Encode

open Kraken.AArch64

/-!
# Which instructions have an encoding

Kraken's syntax admits instructions no assembler accepts (an index register of the wrong width, a
pair with a register offset, a shift amount outside the width), because a program that assembles
cannot contain them. The theorems hold for such an instruction vacuously. This file says, in
Kraken's own terms, which shapes the encoder covers (`Instr.inScope`) and which constants an
assembler accepts in them (`Instr.isEncodable`), apart from the encoder itself (`encode`,
`Encode.lean`). `Proofs/Headline.lean` proves that the encoder produces an encoding exactly when
both hold (`encode_ne_nil_iff`, and `scope_encoded` in the statement), so neither the encoder nor
this file can silently drop an instruction. What is outside the scope is the ledger
`Instr.knownGap` (`Scope.lean`).

Constants: `isEncodable i val` checks the value `val` gives each constant, which is what the
assembler and linker write into the instruction, against its field. The statement values constants
with Kraken's own `ConstExpr.interp!`.
-/

@[expose] public section

namespace KrakenASL

open Spec

/-- The barriers in the encoder's scope (part of `Instr.inScope`): `DMB` and `DSB` with every
option, and `ISB`; and `NOP`. Kraken models the barriers as no-ops pending its memory model (Kraken issue #353);
that is sound here because the theorems are about one instruction run by a single agent (`GAPS.md`,
GAP-14), where the order in which other observers see accesses, and the refetch of instructions,
are invisible. -/
def _root_.Kraken.AArch64.Instr.inScopeBarrier (i : Instr) : Bool :=
  match i with
  | ⟨_, .DMB _⟩ | ⟨_, .DSB _⟩ | ⟨_, .ISB⟩ | ⟨_, .NOP⟩ => true
  | _ => false

/-- An assembler accepts every barrier in scope, and `NOP` (part of `Instr.isEncodable`): they have
no constants. -/
def _root_.Kraken.AArch64.Instr.isEncodableBarrier (i : Instr) : Bool :=
  match i with
  | ⟨_, .DMB _⟩ | ⟨_, .DSB _⟩ | ⟨_, .ISB⟩ | ⟨_, .NOP⟩ => true
  | _ => false

/-- The load and store pairs in the encoder's scope (part of `Instr.inScope`): `LDP`, `STP` and
`LDPSW` with an immediate offset, signed offset, pre-index or post-index; otherwise the barriers
(`Instr.inScopeBarrier`). -/
def _root_.Kraken.AArch64.Instr.inScopePair (i : Instr) : Bool :=
  match i with
  | ⟨_, .LDP _ _ ⟨_, .imm _⟩⟩ | ⟨_, .STP _ _ ⟨_, .imm _⟩⟩ | ⟨_, .LDPSW _ _ ⟨_, .imm _⟩⟩ => true
  | i => i.inScopeBarrier

/-- An assembler accepts the offset of a load or store pair (part of `Instr.isEncodable`): a
multiple of the size, `-64` to `63` times it; otherwise as `Instr.isEncodableBarrier`. -/
def _root_.Kraken.AArch64.Instr.isEncodablePair (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨w, .LDP _ _ ⟨_, .imm ⟨c, _⟩⟩⟩ | ⟨w, .STP _ _ ⟨_, .imm ⟨c, _⟩⟩⟩ => pairFits (w : MemWidth).bytes (val c)
  | ⟨_, .LDPSW _ _ ⟨_, .imm ⟨c, _⟩⟩⟩ => pairFits 4 (val c)
  | i => i.isEncodableBarrier

/-- The prefetches in the encoder's scope (part of `Instr.inScope`): `PRFM` with an unsigned
offset or a register offset; otherwise the pairs (`Instr.inScopePair`). -/
def _root_.Kraken.AArch64.Instr.inScopePrfm (i : Instr) : Bool :=
  match i with
  | ⟨_, .PRFM _ ⟨_, .imm ⟨_, none⟩⟩⟩ | ⟨_, .PRFM _ ⟨_, .reg _⟩⟩ => true
  | i => i.inScopePair

/-- An assembler accepts the offset or index of a prefetch (part of `Instr.isEncodable`): as for an
8-byte load; otherwise as `Instr.isEncodablePair`. -/
def _root_.Kraken.AArch64.Instr.isEncodablePrfm (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .PRFM _ ⟨_, .imm ⟨c, none⟩⟩⟩ => uoffFits 8 (val c)
  | ⟨_, .PRFM _ ⟨_, .reg er⟩⟩ => memExtRegFits .W64 er
  | i => i.isEncodablePair val

/-- The byte, halfword and sign-extending loads and stores (register offset) in the encoder's
scope (part of `Instr.inScope`); otherwise the prefetches (`Instr.inScopePrfm`). -/
def _root_.Kraken.AArch64.Instr.inScopeRegN (i : Instr) : Bool :=
  match i with
  | ⟨_, .LDRB _ ⟨_, .reg _⟩⟩ | ⟨_, .STRB _ ⟨_, .reg _⟩⟩ | ⟨_, .LDRH _ ⟨_, .reg _⟩⟩ => true
  | ⟨_, .STRH _ ⟨_, .reg _⟩⟩ | ⟨_, .LDRSB _ ⟨_, .reg _⟩⟩ | ⟨_, .LDRSH _ ⟨_, .reg _⟩⟩ => true
  | ⟨_, .LDRSW _ (.addr ⟨_, .reg _⟩)⟩ => true
  | i => i.inScopePrfm

/-- An assembler accepts the index of a byte, halfword or sign-extending load or store (register
offset) (part of `Instr.isEncodable`); otherwise as `Instr.isEncodablePrfm`. -/
def _root_.Kraken.AArch64.Instr.isEncodableRegN (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .LDRB _ ⟨_, .reg er⟩⟩ | ⟨_, .STRB _ ⟨_, .reg er⟩⟩ | ⟨_, .LDRSB _ ⟨_, .reg er⟩⟩ =>
    narrowRegFits .W8 er
  | ⟨_, .LDRH _ ⟨_, .reg er⟩⟩ | ⟨_, .STRH _ ⟨_, .reg er⟩⟩ | ⟨_, .LDRSH _ ⟨_, .reg er⟩⟩ =>
    narrowRegFits .W16 er
  | ⟨_, .LDRSW _ (.addr ⟨_, .reg er⟩)⟩ => narrowRegFits .W32 er
  | i => i.isEncodablePrfm val

/-- The instructions in the encoder's scope: the shapes it has an encoder for, whatever the values of
their constants. Read this to know what the headline covers; everything else holds vacuously
(`Statement.lean`). `Proofs/Headline.lean` proves that `encode` produces an encoding exactly when
`i.inScope` holds and every constant fits its field (`encode_ne_nil_iff`). -/
def _root_.Kraken.AArch64.Instr.inScope (i : Instr) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm _)⟩ | ⟨_, .ADDS_e _ _ (.imm _)⟩ => true
  | ⟨_, .SUB_e _ _ (.imm _)⟩ | ⟨_, .SUBS_e _ _ (.imm _)⟩ => true
  | ⟨_, .ADD_e _ _ (.ext _)⟩ | ⟨_, .ADDS_e _ _ (.ext _)⟩ => true
  | ⟨_, .SUB_e _ _ (.ext _)⟩ | ⟨_, .SUBS_e _ _ (.ext _)⟩ => true
  | ⟨_, .B _⟩ | ⟨_, .BL _⟩ | ⟨_, .B_cond _ _⟩ | ⟨_, .CBZ _ _⟩ | ⟨_, .CBNZ _ _⟩ => true
  | ⟨_, .TBZ _ _ _⟩ | ⟨_, .TBNZ _ _ _⟩ => true
  | ⟨_, .BR _⟩ | ⟨_, .BLR _⟩ | ⟨_, .RET _⟩ => true
  | ⟨_, .MOVZ _ _ _⟩ | ⟨_, .MOVN _ _ _⟩ | ⟨_, .MOVK _ _ _⟩ => true
  | ⟨_, .CSEL _ _ _ _⟩ | ⟨_, .CSINC _ _ _ _⟩ | ⟨_, .CSINV _ _ _ _⟩ | ⟨_, .CSNEG _ _ _ _⟩ => true
  | ⟨_, .ADR _ _⟩ | ⟨_, .ADRP _ _⟩ => true
  | ⟨_, .AND_i _ _ _⟩ | ⟨_, .ORR_i _ _ _⟩ | ⟨_, .EOR_i _ _ _⟩ | ⟨_, .ANDS_i _ _ _⟩ => true
  | ⟨_, .ADC _ _ _⟩ | ⟨_, .ADCS _ _ _⟩ | ⟨_, .SBC _ _ _⟩ | ⟨_, .SBCS _ _ _⟩ => true
  | ⟨_, .CCMP_reg _ _ _ _⟩ | ⟨_, .CCMP_imm _ _ _ _⟩ | ⟨_, .CCMN_reg _ _ _ _⟩ | ⟨_, .CCMN_imm _ _ _ _⟩ => true
  | ⟨_, .MADD _ _ _ _⟩ | ⟨_, .MSUB _ _ _ _⟩ | ⟨_, .SMULH _ _ _⟩ | ⟨_, .UMULH _ _ _⟩ => true
  | ⟨_, .SMADDL _ _ _ _⟩ | ⟨_, .UMADDL _ _ _ _⟩ | ⟨_, .SMSUBL _ _ _ _⟩ | ⟨_, .UMSUBL _ _ _ _⟩ => true
  | ⟨_, .SDIV _ _ _⟩ | ⟨_, .UDIV _ _ _⟩ => true
  | ⟨_, .AND_s _ _ _⟩ | ⟨_, .BIC_s _ _ _⟩ | ⟨_, .ORR_s _ _ _⟩ | ⟨_, .ORN_s _ _ _⟩ => true
  | ⟨_, .EOR_s _ _ _⟩ | ⟨_, .EON_s _ _ _⟩ | ⟨_, .ANDS_s _ _ _⟩ | ⟨_, .BICS_s _ _ _⟩ => true
  | ⟨_, .SBFM _ _ _ _⟩ | ⟨_, .BFM _ _ _ _⟩ | ⟨_, .UBFM _ _ _ _⟩ | ⟨_, .EXTR _ _ _ _⟩ => true
  | ⟨_, .LSLV _ _ _⟩ | ⟨_, .LSRV _ _ _⟩ | ⟨_, .ASRV _ _ _⟩ | ⟨_, .RORV _ _ _⟩ => true
  | ⟨_, .CLZ _ _⟩ | ⟨_, .CLS _ _⟩ | ⟨_, .RBIT _ _⟩ | ⟨_, .REV _ _⟩ | ⟨_, .REV16 _ _⟩ => true
  | ⟨_, .REV32 _ _⟩ => true
  | ⟨_, .ADD_s _ _ _⟩ | ⟨_, .ADDS_s _ _ _⟩ | ⟨_, .SUB_s _ _ _⟩ | ⟨_, .SUBS_s _ _ _⟩ => true
  | ⟨_, .LDR _ (.addr ⟨_, .imm ⟨_, _⟩⟩)⟩ | ⟨_, .STR _ ⟨_, .imm ⟨_, _⟩⟩⟩ => true
  | ⟨_, .LDUR _ _⟩ | ⟨_, .STUR _ _⟩ | ⟨_, .LDURB _ _⟩ | ⟨_, .STURB _ _⟩ | ⟨_, .LDURH _ _⟩ => true
  | ⟨_, .STURH _ _⟩ | ⟨_, .LDURSB _ _⟩ | ⟨_, .LDURSH _ _⟩ | ⟨_, .LDURSW _ _⟩ => true
  | ⟨_, .LDR _ (.addr ⟨_, .reg _⟩)⟩ | ⟨_, .STR _ ⟨_, .reg _⟩⟩ => true
  | ⟨_, .LDRB _ ⟨_, .imm _⟩⟩ | ⟨_, .STRB _ ⟨_, .imm _⟩⟩ | ⟨_, .LDRH _ ⟨_, .imm _⟩⟩ => true
  | ⟨_, .STRH _ ⟨_, .imm _⟩⟩ | ⟨_, .LDRSB _ ⟨_, .imm _⟩⟩ | ⟨_, .LDRSH _ ⟨_, .imm _⟩⟩ => true
  | ⟨_, .LDRSW _ (.addr ⟨_, .imm _⟩)⟩ => true
  | ⟨_, .LDR _ (.lit (.addr _))⟩ | ⟨_, .LDRSW _ (.lit (.addr _))⟩ => true
  -- LDRB, STRB, LDRH, STRH, LDRSB, LDRSH and LDRSW with a register offset (`.reg`), PRFM with an
  -- unsigned or register offset, LDP, STP and LDPSW with an immediate offset (`.imm`), and DMB and
  -- ISB, in helpers so that case splits over this match stay small:
  | i => i.inScopeRegN

/-- The constants of `i` fit their fields under `val`: an assembler accepts it. -/
def _root_.Kraken.AArch64.Instr.isEncodable (i : Instr) (val : ConstExpr → Int64) : Bool :=
  match i with
  | ⟨_, .ADD_e _ _ (.imm ⟨c, _⟩)⟩ | ⟨_, .ADDS_e _ _ (.imm ⟨c, _⟩)⟩ | ⟨_, .SUB_e _ _ (.imm ⟨c, _⟩)⟩
  | ⟨_, .SUBS_e _ _ (.imm ⟨c, _⟩)⟩ => decide (0 ≤ (val c).toInt ∧ (val c).toInt < 4096)
  | ⟨w, .ADD_e _ _ (.ext er)⟩ | ⟨w, .ADDS_e _ _ (.ext er)⟩ | ⟨w, .SUB_e _ _ (.ext er)⟩
  | ⟨w, .SUBS_e _ _ (.ext er)⟩ => extRegFits w er
  | ⟨_, .B t⟩ | ⟨_, .BL t⟩ => offsetFits 26 (branchOffset val t)
  | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩ => offsetFits 19 (branchOffset val t)
  | ⟨w, .TBZ _ bit t⟩ | ⟨w, .TBNZ _ bit t⟩ => decide (bit < w.bits) && offsetFits 14 (branchOffset val t)
  | ⟨_, .BR _⟩ | ⟨_, .BLR _⟩ | ⟨_, .RET _⟩ => true
  | ⟨_, .MOVZ _ c _⟩ | ⟨_, .MOVN _ c _⟩ | ⟨_, .MOVK _ c _⟩ => imm16Fits (val c)
  | ⟨_, .CSEL _ _ _ _⟩ | ⟨_, .CSINC _ _ _ _⟩ | ⟨_, .CSINV _ _ _ _⟩ | ⟨_, .CSNEG _ _ _ _⟩ => true
  | ⟨_, .ADR _ t⟩ => adrFits (branchOffset val t)
  | ⟨_, .ADRP _ t⟩ => adrpFits (adrpOffset val t)
  | ⟨w, .AND_i _ _ c⟩ | ⟨w, .ORR_i _ _ c⟩ | ⟨w, .EOR_i _ _ c⟩ | ⟨w, .ANDS_i _ _ c⟩ =>
    (logImmFields w (val c)).isSome
  | ⟨_, .ADC _ _ _⟩ | ⟨_, .ADCS _ _ _⟩ | ⟨_, .SBC _ _ _⟩ | ⟨_, .SBCS _ _ _⟩ => true
  | ⟨_, .CCMP_reg _ _ nzcv _⟩ | ⟨_, .CCMN_reg _ _ nzcv _⟩ => decide (nzcv < 16)
  | ⟨_, .CCMP_imm _ imm nzcv _⟩ | ⟨_, .CCMN_imm _ imm nzcv _⟩ => decide (imm < 32 ∧ nzcv < 16)
  | ⟨_, .MADD _ _ _ _⟩ | ⟨_, .MSUB _ _ _ _⟩ | ⟨_, .SMULH _ _ _⟩ | ⟨_, .UMULH _ _ _⟩ => true
  | ⟨_, .SMADDL _ _ _ _⟩ | ⟨_, .UMADDL _ _ _ _⟩ | ⟨_, .SMSUBL _ _ _ _⟩ | ⟨_, .UMSUBL _ _ _ _⟩ => true
  | ⟨_, .SDIV _ _ _⟩ | ⟨_, .UDIV _ _ _⟩ => true
  | ⟨w, .AND_s _ _ src2⟩ | ⟨w, .BIC_s _ _ src2⟩ | ⟨w, .ORR_s _ _ src2⟩ | ⟨w, .ORN_s _ _ src2⟩
  | ⟨w, .EOR_s _ _ src2⟩ | ⟨w, .EON_s _ _ src2⟩ | ⟨w, .ANDS_s _ _ src2⟩ | ⟨w, .BICS_s _ _ src2⟩ =>
    shiftFits w src2.amount
  | ⟨w, .SBFM _ _ immr imms⟩ | ⟨w, .BFM _ _ immr imms⟩ | ⟨w, .UBFM _ _ immr imms⟩ =>
    decide (immr < w.bits ∧ imms < w.bits)
  | ⟨w, .EXTR _ _ _ lsb⟩ => decide (lsb < w.bits)
  | ⟨_, .LSLV _ _ _⟩ | ⟨_, .LSRV _ _ _⟩ | ⟨_, .ASRV _ _ _⟩ | ⟨_, .RORV _ _ _⟩ => true
  | ⟨_, .CLZ _ _⟩ | ⟨_, .CLS _ _⟩ | ⟨_, .RBIT _ _⟩ | ⟨_, .REV _ _⟩ | ⟨_, .REV16 _ _⟩ => true
  | ⟨_, .REV32 _ _⟩ => true
  | ⟨_, .ADD_s _ _ e⟩ | ⟨_, .ADDS_s _ _ e⟩ | ⟨_, .SUB_s _ _ e⟩ | ⟨_, .SUBS_s _ _ e⟩ => addSubShiftFits e
  | ⟨w, .LDR _ (.addr ⟨_, .imm ⟨c, none⟩⟩)⟩ | ⟨w, .STR _ ⟨_, .imm ⟨c, none⟩⟩⟩ =>
    uoffFits (w : MemWidth).bytes (val c)
  | ⟨_, .LDR _ (.addr ⟨_, .imm ⟨c, some _⟩⟩)⟩ | ⟨_, .STR _ ⟨_, .imm ⟨c, some _⟩⟩⟩ => simm9Fits (val c)
  | ⟨_, .LDUR _ ⟨_, c⟩⟩ | ⟨_, .STUR _ ⟨_, c⟩⟩ | ⟨_, .LDURB _ ⟨_, c⟩⟩ | ⟨_, .STURB _ ⟨_, c⟩⟩
  | ⟨_, .LDURH _ ⟨_, c⟩⟩ | ⟨_, .STURH _ ⟨_, c⟩⟩ | ⟨_, .LDURSB _ ⟨_, c⟩⟩ | ⟨_, .LDURSH _ ⟨_, c⟩⟩
  | ⟨_, .LDURSW _ ⟨_, c⟩⟩ => simm9Fits (val c)
  | ⟨w, .LDR _ (.addr ⟨_, .reg er⟩)⟩ | ⟨w, .STR _ ⟨_, .reg er⟩⟩ => memExtRegFits w er
  | ⟨_, .LDRB _ ⟨_, .imm ⟨c, ix⟩⟩⟩ | ⟨_, .STRB _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W8 ix (val c)
  | ⟨_, .LDRH _ ⟨_, .imm ⟨c, ix⟩⟩⟩ | ⟨_, .STRH _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W16 ix (val c)
  | ⟨_, .LDRSB _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W8 ix (val c)
  | ⟨_, .LDRSH _ ⟨_, .imm ⟨c, ix⟩⟩⟩ => ldStImmFits .W16 ix (val c)
  | ⟨_, .LDRSW _ (.addr ⟨_, .imm ⟨c, ix⟩⟩)⟩ => ldStImmFits .W32 ix (val c)
  | ⟨_, .LDR _ (.lit (.addr ⟨l⟩))⟩ | ⟨_, .LDRSW _ (.lit (.addr ⟨l⟩))⟩ =>
    offsetFits 19 (branchOffset val (.label l))
  -- LDRB, STRB, LDRH, STRH, LDRSB, LDRSH and LDRSW with a register offset, PRFM, LDP, STP and
  -- LDPSW, DMB, DSB, ISB and NOP:
  | i => i.isEncodableRegN val

end KrakenASL
