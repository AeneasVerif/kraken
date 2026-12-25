module

public import KrakenASL.Proofs.AddImm
public import KrakenASL.Proofs.AddSubExt
public import KrakenASL.Proofs.AddSubImm
public import KrakenASL.Proofs.AddSubShift
public import KrakenASL.Proofs.Adr
public import KrakenASL.Proofs.Barriers
public import KrakenASL.Proofs.Bitfield
public import KrakenASL.Proofs.Branch
public import KrakenASL.Proofs.Carry
public import KrakenASL.Proofs.CondCmp
public import KrakenASL.Proofs.CondSel
public import KrakenASL.Proofs.Decode
public import KrakenASL.Proofs.Dsb
public import KrakenASL.Proofs.Logic
public import KrakenASL.Proofs.LdrStrIdx
public import KrakenASL.Proofs.LdStPair
public import KrakenASL.Proofs.LdUr
public import KrakenASL.Proofs.LdrStrReg
public import KrakenASL.Proofs.LdrNarrow
public import KrakenASL.Proofs.LdrLit
public import KrakenASL.Proofs.LdrRegN
public import KrakenASL.Proofs.Prfm
public import KrakenASL.Proofs.Scope
public import KrakenASL.Proofs.LogShift
public import KrakenASL.Proofs.MovWide
public import KrakenASL.Proofs.MulDiv
public import KrakenASL.Proofs.ShiftBits

/-!
# The headline

`kraken_matches_asl`: every instruction not in `Instr.excluded` has `MatchesASL`. The proof splits
on whether the instruction is in the encoder's scope: if not, the encoder has no encoding of it and
`MatchesASL` holds vacuously (`matches_of_not_inScope`); if so, its shape is one proved in
`Proofs/`. `encode_ne_nil_iff` ties `encode` to the reviewer-facing `Instr.inScope` and
`Instr.isEncodable`, and `witness_ok` and `witness_tbi_ok` show the hypotheses of the theorems can
be met, the second with top-byte-ignore on.

The branch and address proofs do not use the exclusion: they hold for every target, with Kraken's
reading of it. The excluded targets (`ConstExpr.parserForm`) are excluded because the encoder's word
for them is not an assembler's, which no proof can see (`translate/check-encodings.py` shows it).
The load and store proofs use it: a writeback whose base is also the transfer register
(`Instr.unpredictable`) is left to the implementation by the spec, and `unpredictable_justified`
shows that Kraken is unsound there.
-/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL

open Spec

/-- The encoder produces an encoding exactly when the instruction is in scope and its constants fit. -/
theorem encode_ne_nil_iff (i : Instr) (val : ConstExpr → Int64) :
    encode i val ≠ [] ↔ (i.inScope && i.isEncodable val) = true := by
  obtain ⟨w, op⟩ := i
  cases op
  case ADD_e =>
    rename_i src2 _ _
    cases src2 with
    | imm ie => simp only [encode, Instr.inScope, Instr.isEncodable]; split <;> simp_all
    | ext _ =>
      simp only [encode, Instr.inScope, Instr.isEncodable, addSubExtEnc, Bool.true_and]
      split <;> simp_all
  case ADDS_e =>
    rename_i src2 _ _
    cases src2 with
    | imm ie => simp only [encode, Instr.inScope, Instr.isEncodable]; split <;> simp_all
    | ext _ =>
      simp only [encode, Instr.inScope, Instr.isEncodable, addSubExtEnc, Bool.true_and]
      split <;> simp_all
  case SUB_e =>
    rename_i src2 _ _
    cases src2 with
    | imm ie => simp only [encode, Instr.inScope, Instr.isEncodable]; split <;> simp_all
    | ext _ =>
      simp only [encode, Instr.inScope, Instr.isEncodable, addSubExtEnc, Bool.true_and]
      split <;> simp_all
  case SUBS_e =>
    rename_i src2 _ _
    cases src2 with
    | imm ie => simp only [encode, Instr.inScope, Instr.isEncodable]; split <;> simp_all
    | ext _ =>
      simp only [encode, Instr.inScope, Instr.isEncodable, addSubExtEnc, Bool.true_and]
      split <;> simp_all
  case AND_i | ORR_i | EOR_i | ANDS_i =>
    simp only [encode, Instr.inScope, Instr.isEncodable, logImmEnc, Bool.true_and]
    split <;> simp_all
  case AND_s | BIC_s | ORR_s | ORN_s | EOR_s | EON_s | ANDS_s | BICS_s =>
    simp only [encode, Instr.inScope, Instr.isEncodable, logShiftEnc, Bool.true_and]
    split <;> simp_all
  case SBFM | BFM | UBFM =>
    simp only [encode, Instr.inScope, Instr.isEncodable, bfmEnc, Bool.true_and]
    split <;> simp_all
  case ADD_s | ADDS_s | SUB_s | SUBS_s =>
    simp only [encode, Instr.inScope, Instr.isEncodable, addSubShiftEnc, Bool.true_and]
    split <;> simp_all
  case LDR => exact Proofs.LdrStr.ldr_encode_iff _ _ _ val
  case STR => exact Proofs.LdrStr.str_encode_iff _ _ _ val
  case LDUR => exact Proofs.LdUr.ldur_encode_iff _ _ _ val
  case STUR => exact Proofs.LdUr.stur_encode_iff _ _ _ val
  case LDURB => exact Proofs.LdUr.ldurb_encode_iff _ _ val
  case STURB => exact Proofs.LdUr.sturb_encode_iff _ _ val
  case LDURH => exact Proofs.LdUr.ldurh_encode_iff _ _ val
  case STURH => exact Proofs.LdUr.sturh_encode_iff _ _ val
  case LDURSB => exact Proofs.LdUr.ldursb_encode_iff _ _ _ val
  case LDURSH => exact Proofs.LdUr.ldursh_encode_iff _ _ _ val
  case LDURSW => exact Proofs.LdUr.ldursw_encode_iff _ _ val
  case LDRB => exact Proofs.LdrNarrow.ldrb_encode_iff _ _ val
  case STRB => exact Proofs.LdrNarrow.strb_encode_iff _ _ val
  case LDRH => exact Proofs.LdrNarrow.ldrh_encode_iff _ _ val
  case STRH => exact Proofs.LdrNarrow.strh_encode_iff _ _ val
  case LDRSB => exact Proofs.LdrNarrow.ldrsb_encode_iff _ _ val
  case LDRSH => exact Proofs.LdrNarrow.ldrsh_encode_iff _ _ val
  case LDRSW => exact Proofs.LdrNarrow.ldrsw_encode_iff _ _ val
  case PRFM => exact Proofs.Prfm.prfm_encode_iff _ _ val
  case LDP => exact Proofs.LdStPair.ldp_encode_iff _ _ _ _ val
  case STP => exact Proofs.LdStPair.stp_encode_iff _ _ _ _ val
  case LDPSW => exact Proofs.LdStPair.ldpsw_encode_iff _ _ _ val
  all_goals simp only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, Instr.inScope,
    Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier, Instr.isEncodable,
    Instr.isEncodableRegN, Instr.isEncodablePrfm, Instr.isEncodablePair, Instr.isEncodableBarrier]
  all_goals (try split) <;> simp_all

theorem encode_eq_nil_of_not_inScope (i : Instr) (h : i.inScope = false) (val : ConstExpr → Int64) :
    encode i val = [] := by
  cases hl : encode i val with
  | nil => rfl
  | cons e es =>
    have := (encode_ne_nil_iff i val).mp (by simp [hl])
    simp [h] at this

/-- Outside the encoder's scope the theorems are vacuous. -/
theorem matches_of_not_inScope (i : Instr) (h : i.inScope = false) : MatchesASL i := by
  refine ⟨fun _ p e he => ?_, fun _ _ p e he => ?_⟩ <;>
    simp [encode_eq_nil_of_not_inScope i h] at he

/-- Every instruction not excluded agrees with Arm's spec. -/
theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i := by
  cases hs : i.inScope
  · exact matches_of_not_inScope i hs
  · obtain ⟨w, op⟩ := i
    cases op
    case ADD_e =>
      rename_i src2 dst src1
      cases src2 with
      | imm ie => exact (Proofs.AddImm.add_imm_matches _ dst src1 ie.imm ie.shift).toMatchesASL
      | ext er => exact (Proofs.AddSubExt.add_ext_matches _ dst src1 er).toMatchesASL
    case ADDS_e =>
      rename_i src2 dst src1
      cases src2 with
      | imm ie => exact (Proofs.AddSubImm.adds_imm_matches _ dst src1 ie.imm ie.shift).toMatchesASL
      | ext er => exact (Proofs.AddSubExt.adds_ext_matches _ dst src1 er).toMatchesASL
    case SUB_e =>
      rename_i src2 dst src1
      cases src2 with
      | imm ie => exact (Proofs.AddSubImm.sub_imm_matches _ dst src1 ie.imm ie.shift).toMatchesASL
      | ext er => exact (Proofs.AddSubExt.sub_ext_matches _ dst src1 er).toMatchesASL
    case SUBS_e =>
      rename_i src2 dst src1
      cases src2 with
      | imm ie => exact (Proofs.AddSubImm.subs_imm_matches _ dst src1 ie.imm ie.shift).toMatchesASL
      | ext er => exact (Proofs.AddSubExt.subs_ext_matches _ dst src1 er).toMatchesASL
    case B => exact Proofs.Branch.b_matches _
    case BL => exact Proofs.Branch.bl_matches' _
    case B_cond => exact Proofs.Branch.b_cond_matches _ _
    case CBZ => exact Proofs.Branch.cbz_matches' _ _
    case CBNZ => exact Proofs.Branch.cbnz_matches' _ _
    case TBZ => exact Proofs.Branch.tbz_matches' _ _ _
    case TBNZ => exact Proofs.Branch.tbnz_matches' _ _ _
    case BR => exact Proofs.Branch.br_matches _
    case BLR => exact Proofs.Branch.blr_matches _
    case RET => exact Proofs.Branch.ret_matches _
    case MOVZ => exact (Proofs.MovWide.movz_matches _ _ _).toMatchesASL
    case MOVN => exact (Proofs.MovWide.movn_matches _ _ _).toMatchesASL
    case MOVK => exact (Proofs.MovWide.movk_matches _ _ _).toMatchesASL
    case CSEL => exact (Proofs.CondSel.csel_matches _ _ _ _).toMatchesASL
    case CSINC => exact (Proofs.CondSel.csinc_matches _ _ _ _).toMatchesASL
    case CSINV => exact (Proofs.CondSel.csinv_matches _ _ _ _).toMatchesASL
    case CSNEG => exact (Proofs.CondSel.csneg_matches _ _ _ _).toMatchesASL
    case ADR => exact (Proofs.Adr.adr_matches _ _).toMatchesASL
    case ADRP => exact (Proofs.Adr.adrp_matches _ _).toMatchesASL
    case AND_i => exact (Proofs.Logic.and_imm_matches _ _ _).toMatchesASL
    case ORR_i => exact (Proofs.Logic.orr_imm_matches _ _ _).toMatchesASL
    case EOR_i => exact (Proofs.Logic.eor_imm_matches _ _ _).toMatchesASL
    case ANDS_i => exact (Proofs.Logic.ands_imm_matches _ _ _).toMatchesASL
    case ADC => exact (Proofs.Carry.adc_matches _ _ _).toMatchesASL
    case ADCS => exact (Proofs.Carry.adcs_matches _ _ _).toMatchesASL
    case SBC => exact (Proofs.Carry.sbc_matches _ _ _).toMatchesASL
    case SBCS => exact (Proofs.Carry.sbcs_matches _ _ _).toMatchesASL
    case CCMP_reg => exact (Proofs.CondCmp.ccmp_reg_matches _ _ _ _).toMatchesASL
    case CCMP_imm => exact (Proofs.CondCmp.ccmp_imm_matches _ _ _ _).toMatchesASL
    case CCMN_reg => exact (Proofs.CondCmp.ccmn_reg_matches _ _ _ _).toMatchesASL
    case CCMN_imm => exact (Proofs.CondCmp.ccmn_imm_matches _ _ _ _).toMatchesASL
    case MADD => exact (Proofs.MulDiv.madd_matches _ _ _ _).toMatchesASL
    case MSUB => exact (Proofs.MulDiv.msub_matches _ _ _ _).toMatchesASL
    case SMULH => exact (Proofs.MulDiv.smulh_matches _ _ _).toMatchesASL
    case UMULH => exact (Proofs.MulDiv.umulh_matches _ _ _).toMatchesASL
    case SMADDL => exact (Proofs.MulDiv.smaddl_matches _ _ _ _).toMatchesASL
    case UMADDL => exact (Proofs.MulDiv.umaddl_matches _ _ _ _).toMatchesASL
    case SMSUBL => exact (Proofs.MulDiv.smsubl_matches _ _ _ _).toMatchesASL
    case UMSUBL => exact (Proofs.MulDiv.umsubl_matches _ _ _ _).toMatchesASL
    case UDIV => exact (Proofs.MulDiv.udiv_matches _ _ _).toMatchesASL
    case SDIV => exact (Proofs.MulDiv.sdiv_matches _ _ _).toMatchesASL
    case AND_s => exact (Proofs.LogShift.and_s_matches _ _ _).toMatchesASL
    case BIC_s => exact (Proofs.LogShift.bic_s_matches _ _ _).toMatchesASL
    case ORR_s => exact (Proofs.LogShift.orr_s_matches _ _ _).toMatchesASL
    case ORN_s => exact (Proofs.LogShift.orn_s_matches _ _ _).toMatchesASL
    case EOR_s => exact (Proofs.LogShift.eor_s_matches _ _ _).toMatchesASL
    case EON_s => exact (Proofs.LogShift.eon_s_matches _ _ _).toMatchesASL
    case ANDS_s => exact (Proofs.LogShift.ands_s_matches _ _ _).toMatchesASL
    case BICS_s => exact (Proofs.LogShift.bics_s_matches _ _ _).toMatchesASL
    case SBFM => exact (Proofs.Bitfield.sbfm_matches _ _ _ _).toMatchesASL
    case BFM => exact (Proofs.Bitfield.bfm_matches _ _ _ _).toMatchesASL
    case UBFM => exact (Proofs.Bitfield.ubfm_matches _ _ _ _).toMatchesASL
    case EXTR => exact (Proofs.Bitfield.extr_matches _ _ _ _).toMatchesASL
    case LSLV => exact (Proofs.ShiftBits.lslv_matches _ _ _).toMatchesASL
    case LSRV => exact (Proofs.ShiftBits.lsrv_matches _ _ _).toMatchesASL
    case ASRV => exact (Proofs.ShiftBits.asrv_matches _ _ _).toMatchesASL
    case RORV => exact (Proofs.ShiftBits.rorv_matches _ _ _).toMatchesASL
    case CLZ => exact (Proofs.ShiftBits.clz_matches _ _).toMatchesASL
    case CLS => exact (Proofs.ShiftBits.cls_matches _ _).toMatchesASL
    case RBIT => exact (Proofs.ShiftBits.rbit_matches _ _).toMatchesASL
    case REV => exact (Proofs.ShiftBits.rev_matches _ _).toMatchesASL
    case REV16 => exact (Proofs.ShiftBits.rev16_matches _ _).toMatchesASL
    case REV32 => exact (Proofs.ShiftBits.rev32_matches _ _).toMatchesASL
    case ADD_s => exact (Proofs.AddSubShift.add_shift_matches _ _ _).toMatchesASL
    case ADDS_s => exact (Proofs.AddSubShift.adds_shift_matches _ _ _).toMatchesASL
    case SUB_s => exact (Proofs.AddSubShift.sub_shift_matches _ _ _).toMatchesASL
    case SUBS_s => exact (Proofs.AddSubShift.subs_shift_matches _ _ _).toMatchesASL
    case LDUR => exact (Proofs.LdUr.ldur_matchesASL _ _ _).toMatchesASL
    case STUR => exact (Proofs.LdUr.stur_matchesASL _ _ _).toMatchesASL
    case LDURB => exact (Proofs.LdUr.ldurb_matchesASL _ _).toMatchesASL
    case STURB => exact (Proofs.LdUr.sturb_matchesASL _ _).toMatchesASL
    case LDURH => exact (Proofs.LdUr.ldurh_matchesASL _ _).toMatchesASL
    case STURH => exact (Proofs.LdUr.sturh_matchesASL _ _).toMatchesASL
    case LDURSB => exact (Proofs.LdUr.ldursb_matchesASL _ _ _).toMatchesASL
    case LDURSH => exact (Proofs.LdUr.ldursh_matchesASL _ _ _).toMatchesASL
    case LDURSW => exact (Proofs.LdUr.ldursw_matchesASL _ _).toMatchesASL
    case LDR => exact (Proofs.LdrStrIdx.ldr_matchesASL _ _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrStrReg.ldr_reg_matchesASL _ _ _ _) (fun _ ha => ha ▸ Proofs.LdrLit.ldr_lit_matchesASL _ _ _)).toMatchesASL
    case STR => exact (Proofs.LdrStrIdx.str_matchesASL _ _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrStrReg.str_reg_matchesASL _ _ _ _)).toMatchesASL
    case LDRB => exact (Proofs.LdrNarrow.ldrb_matchesASL _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrRegN.ldrb_reg_matchesASL _ _ _)).toMatchesASL
    case STRB => exact (Proofs.LdrNarrow.strb_matchesASL _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrRegN.strb_reg_matchesASL _ _ _)).toMatchesASL
    case LDRH => exact (Proofs.LdrNarrow.ldrh_matchesASL _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrRegN.ldrh_reg_matchesASL _ _ _)).toMatchesASL
    case STRH => exact (Proofs.LdrNarrow.strh_matchesASL _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrRegN.strh_reg_matchesASL _ _ _)).toMatchesASL
    case LDRSB => exact (Proofs.LdrNarrow.ldrsb_matchesASL _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrRegN.ldrsb_reg_matchesASL _ _ _)).toMatchesASL
    case LDRSH => exact (Proofs.LdrNarrow.ldrsh_matchesASL _ _ hs h (fun _ _ ha => ha ▸ Proofs.LdrRegN.ldrsh_reg_matchesASL _ _ _)).toMatchesASL
    case LDRSW => exact (Proofs.LdrNarrow.ldrsw_matchesASL _ _ hs h (fun _ ha => ha ▸ Proofs.LdrLit.ldrsw_lit_matchesASL _ _) (fun _ _ ha => ha ▸ Proofs.LdrRegN.ldrsw_reg_matchesASL _ _ _)).toMatchesASL
    case PRFM => exact (Proofs.Prfm.prfm_matchesASL _ _ hs).toMatchesASL
    case LDP => exact (Proofs.LdStPair.ldp_matchesASL _ _ _ _ hs h).toMatchesASL
    case STP => exact (Proofs.LdStPair.stp_matchesASL _ _ _ _ hs h).toMatchesASL
    case LDPSW => exact (Proofs.LdStPair.ldpsw_matchesASL _ _ _ hs h).toMatchesASL
    case DMB => exact (Proofs.Barriers.dmb_matchesASL _).toMatchesASL
    case DSB => exact (Proofs.Dsb.dsb_matchesASL _).toMatchesASL
    case ISB => exact Proofs.Barriers.isb_matchesASL.toMatchesASL
    case NOP => exact (Proofs.Barriers.nop_matchesASL _).toMatchesASL
    all_goals
      exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])

/-- What is in scope has an encoding, and nothing else does. -/
theorem scope_encoded : ScopeEncoded := encode_ne_nil_iff

/-! ## The headline, spelled out

`kraken_matches_asl` with its definitions unfolded, so that each hypothesis can be read in place.
`Statement.lean` explains them. -/

/-- Soundness. Take an instruction `i` that is not excluded, its machine code `e` at the 4-byte
placement `p`, Kraken's state `s` and a spec state `σ` that agrees with it (`Rel`) in the assumed
environment (`Inv`), on a processor with the features `e` needs (`FeaturesOK`). If Kraken proves of
every outcome of `i` that it continues at a user-space address (`Low`) and satisfies `post`, then
every behaviour Arm's spec allows for `e` from `σ` ends without a fault, in a state that agrees with
a Kraken state satisfying `post`. The environment and configuration are kept, so the next
instruction can be treated the same way. -/
theorem kraken_sound [Labels] (i : Instr) (hx : i.excluded = false)
    (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4)
    (e : Enc) (he : e ∈ encode i (·.interp! p))
    (s : MachineData) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ) (hfeat : FeaturesOK e σ)
    (post : MachineState → Prop) (hk : (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ post st)) :
    (Arm.run e σ).All
      (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ σ'.frame = σ.frame ∧
          ∃ st', Rel st' σ' ∧ post st')
      (fun _ => False) :=
  (kraken_matches_asl i hx).1 _ p e he s σ post ⟨hinv, hrel, hlen⟩ hfeat hk

/-- Completeness, the converse. In the same setting, for an instruction not listed as imprecise, and
where the state meets the instruction's own assumption (`CompletePre`: for a load or store through
SP, that the stack is aligned or the OS checks that it is; see "Alignment" in `Statement.lean`): if the spec neither faults nor fails, and `post` holds of every Kraken state
that agrees with one of its outcomes, then Kraken proves `post` of every outcome that continues
at a user-space address (`Low`). So Kraken leaves nothing undetermined, and reports no fault, where
the spec determines the outcome. -/
theorem kraken_complete [Labels] (i : Instr) (hx : i.excluded = false) (hp : imprecise i = false)
    (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4)
    (e : Enc) (he : e ∈ encode i (·.interp! p))
    (s : MachineData) (σ : St) (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ)
    (post : MachineState → Prop) (hpre : CompletePre i s σ)
    (hs : (Arm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') (fun _ => False)) :
    (Kraken.run i s p).All (fun st => Low st.pc.toBitVec → post st) :=
  (kraken_matches_asl i hx).2 (by simp [Imprecise, hp]) _ p e he s σ post
    ⟨⟨hinv, hrel, hlen⟩, hpre⟩ hs

/-! ## The hypotheses can be met -/

/-- A spec state related to Kraken's `s` at `pc`, with every feature off except AArch64 at EL0 and
EL1, `SCTLR_EL1.SA0` set (stack alignment checked, as on Linux) unless `sa0` is false (then
`SCTLR_EL1` is zero), an atomicity granule of 16 bytes, no fault for a misaligned access split into
bytes (`Unpredictable_DEVPAGE2`), and every other state at `aslref`'s initial value. `TCR_EL1` is
`tcr`, by default zero (top-byte-ignore off). -/
def witnessCU (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) : St :=
  { St.init with
    «_R» := fun i => if h : 0 ≤ i ∧ i < 31 then
        bits64 (s.regs.getXReg (xregOfNat i.toNat (by omega))).toBitVec else St.init.«_R» i,
    «_SP_EL0» := bits64 s.regs.SP.toBitVec,
    «_PC» := bits64 pc.toBitVec,
    «_SCTLR_EL1» := if sa0 then 0x10#64 else 0#64,
    «_TCR_EL1» := tcr,
    PSTATE := { St.init.PSTATE with
      N := bit s.status.n, Z := bit s.status.z, C := bit s.status.c, V := bit s.status.v },
    oracle_IsFeatureImplemented := fun f => match f with
      | .FEAT_AA64 | .FEAT_AA64EL0 | .FEAT_AA64EL1 => true
      | _ => false,
    oracle_ImpDefInt := fun x =>
      if x = "Aligned quantity for atomic access" then 16 else St.init.oracle_ImpDefInt x,
    oracle_ConstrainUnpredictable := cu,
    mem := s.dmem }
where
  xregOfNat (n : Nat) (_ : n < 31) : XReg :=
    match n with
    | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | 7 => .X7
    | 8 => .X8 | 9 => .X9 | 10 => .X10 | 11 => .X11 | 12 => .X12 | 13 => .X13 | 14 => .X14
    | 15 => .X15 | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19 | 20 => .X20 | 21 => .X21
    | 22 => .X22 | 23 => .X23 | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27 | 28 => .X28
    | 29 => .X29 | _ => .X30

/-- The witness's implementation choices: no fault for a misaligned access split into bytes, and
`aslref`'s initial answers otherwise. -/
def witnessOracle : Unpredictable → Constraint := fun u => match u with
  | .Unpredictable_DEVPAGE2 => .Constraint_NONE
  | u => St.init.oracle_ConstrainUnpredictable u

/-- The witness: `witnessCU` with `witnessOracle`. -/
def witness (s : MachineData) (pc : Int64) : St := witnessCU witnessOracle s pc

/-- The witness's addresses are AArch64 addresses with top-byte-ignore off: with only AArch64 EL0
and EL1, EL0's translation regime is EL1's, and `TCR_EL1` is zero, so `AddrTop` is 63. -/
theorem witness_addrTop (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (sa0 : Bool := true) :
    AddrTopOK (witnessCU cu s pc 0 sa0) := by
  intro σ' h a instr ha
  refine ⟨63, .inr rfl, ?_⟩
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, hf, -, ⟨ht1, -, -⟩, -, -⟩ := h
  obtain ⟨aw, av⟩ := a
  simp only at ha; subst ha
  simp [AddrTop, EffectiveTBI, S1TranslationRegime, ELUsingAArch32, ELUsingAArch32_rec,
    ELStateUsingAArch32_with, ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL, HaveAArch32EL,
    HaveAArch64, IsFeatureImplemented, SecureOnlyImplementation, TCR_EL1, Asl.assert,
    Asl.Bits.eq, Asl.Bits.lit, hf, ht1]

/-- The witness has no shadow stack: `GCSCRE0_EL1` is zero. -/
theorem witness_noGcs (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) :
    NoGcs (witnessCU cu s pc tcr sa0) := by
  intro σ' h
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, -, -, -, hg, -⟩ := h
  simp [GCSPCREnabled, GCSPCRSelected, GCSCRE0_EL1, hg, St.init, Asl.Bits.eq, Asl.Bits.lit]

/-- The witness does not enforce data alignment: EL0's regime is EL1's, and `SCTLR_EL1.A` is clear. -/
theorem witness_noAlignCheck (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) :
    NoAlignCheck (witnessCU cu s pc tcr sa0) := by
  intro σ' h
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨hel, -, -, -, hf, -, -, -, ⟨hs1, -⟩, -⟩ := h
  have hel' : σ'.PSTATE.EL = ⟨2, 0⟩ := hel
  have hv : σ'.PSTATE.EL.v.toNat = 0 := by rw [hel']; rfl
  simp [AlignmentEnforced, TranslationRegime, CurrentSecurityState, SecurityStateAtEL, ELUsingAArch32,
    ELUsingAArch32_rec, ELStateUsingAArch32_with, ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL,
    HaveAArch32EL, HaveAArch64, IsFeatureImplemented, SecureOnlyImplementation, Asl.assert,
    Asl.Bits.eq, Asl.Bits.lit, hf, hel', hv, ELIsInHost, ELIsInHost_with, SCTLR_EL1]
  rw [hs1]; cases sa0 <;> rfl

/-- The witness's data is little-endian: EL0's regime is EL1's, and `SCTLR_EL1.E0E` is clear. -/
theorem witness_littleEndian (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) :
    LittleEndian (witnessCU cu s pc tcr sa0) := by
  intro σ' h
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨hel, hnrw, -, -, hf, -, -, -, ⟨hs1, -⟩, -⟩ := h
  have hel' : σ'.PSTATE.EL = ⟨2, 0⟩ := hel
  have hv : σ'.PSTATE.EL.v.toNat = 0 := by rw [hel']; rfl
  have hnrw' : σ'.PSTATE.nRW = ⟨1, 0⟩ := hnrw
  have hn : σ'.PSTATE.nRW.v.toNat = 0 := by rw [hnrw']; rfl
  simp [BigEndian, hn, UsingAArch32, HaveAArch32, HaveAArch64, SCTLR_ELx, «S1TranslationRegime-1»,
    S1TranslationRegime, SCTLR_EL, SCTLR_EL1, ELUsingAArch32, ELUsingAArch32_rec, ELStateUsingAArch32_with,
    ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL, HaveAArch32EL, IsFeatureImplemented,
    SecureOnlyImplementation, Asl.assert, Asl.Bits.eq, Asl.Bits.lit, hf, hel', hv, hnrw',
    ELIsInHost, ELIsInHost_with]
  rw [hs1]; cases sa0 <;> simp

/-- The witness has no checked pointer arithmetic: FEAT_CPA2 is not implemented. -/
theorem witness_noPointerCheck (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) :
    NoPointerCheck (witnessCU cu s pc tcr sa0) := by
  intro σ' h
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, hf, -⟩ := h
  simp [EffectiveCPTA, IsFeatureImplemented, hf]; rfl

/-- The witness has no tag-check faults: EL0's regime is EL1's, and `SCTLR_EL1.TCF0` is zero. -/
theorem witness_noTagCheck (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) :
    NoTagCheckFaults (witnessCU cu s pc tcr sa0) := by
  intro σ' h read
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨hel, -, -, -, hf, -, -, -, ⟨hs1, -⟩, -⟩ := h
  have hel' : σ'.PSTATE.EL = ⟨2, 0⟩ := hel
  have hv : σ'.PSTATE.EL.v.toNat = 0 := by rw [hel']; rfl
  simp [AArch64_EffectiveTCF, TranslationRegime, CurrentSecurityState, SecurityStateAtEL, ELUsingAArch32,
    ELUsingAArch32_rec, ELStateUsingAArch32_with, ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL,
    HaveAArch32EL, HaveAArch64, IsFeatureImplemented, SecureOnlyImplementation, Asl.assert,
    Asl.Bits.eq, Asl.Bits.lit, hf, hel', hv, ELIsInHost, ELIsInHost_with, SCTLR_EL1, Asl.Bits.slice]
  rw [hs1]; cases sa0 <;> rfl

/-- The witness does not profile: FEAT_SPE is not implemented. -/
theorem witness_noSpe (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) :
    NoSpe (witnessCU cu s pc tcr sa0) := by
  intro σ' h
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, hf, -⟩ := h
  simp [StatisticalProfilingEnabled, «StatisticalProfilingEnabled-1», IsFeatureImplemented, hf]

/-- The witness does not record branches: only EL0 and EL1 are implemented, and `BRBCR_EL1.E0BRE`
is clear. -/
theorem witness_noBrbe (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) (sa0 : Bool := true) :
    NoBrbe (witnessCU cu s pc tcr sa0) := by
  intro σ' h
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, hf, -, -, -, -, ⟨-, -, -, -, -, hb1, -, hbf⟩, -⟩ := h
  simp [BranchRecordAllowed, ELUsingAArch32, ELUsingAArch32_rec, ELStateUsingAArch32_with,
    ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL, HaveAArch32EL, HaveAArch64, IsFeatureImplemented,
    SecureOnlyImplementation, EL2Enabled, EL2Enabled_with, Asl.assert, Asl.Bits.eq,
    Asl.Bits.lit, BRBFCR_EL1, BRBCR_EL1, hf, hb1, hbf, St.init]

/-- The witness checks stack alignment: `SCTLR_EL1.SA0` is set. -/
theorem witness_stack (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) :
    StackAlignChecked (witnessCU cu s pc tcr) := by
  refine ⟨⟨64, 0x10#64⟩, ?_, by decide⟩
  simp [SCTLR_ELx, «S1TranslationRegime-1», S1TranslationRegime, SCTLR_EL, SCTLR_EL1, ELUsingAArch32,
    ELUsingAArch32_rec, ELStateUsingAArch32_with, ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL,
    HaveAArch32EL, HaveAArch64, IsFeatureImplemented, SecureOnlyImplementation, Asl.assert,
    Asl.Bits.eq, Asl.Bits.lit, witnessCU, St.init, ELIsInHost]

/-- With `sa0` false, the witness does not check stack alignment: `SCTLR_EL1` is zero. -/
theorem witness_noStack (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64)
    (tcr : BitVec 64 := 0) :
    ¬ StackAlignChecked (witnessCU cu s pc tcr false) := by
  rintro ⟨v, hv, hb⟩
  have h0 : SCTLR_ELx.run (witnessCU cu s pc tcr false) =
      .ok (⟨64, 0#64⟩, witnessCU cu s pc tcr false) := by
    simp [SCTLR_ELx, «S1TranslationRegime-1», S1TranslationRegime, SCTLR_EL, SCTLR_EL1, ELUsingAArch32,
      ELUsingAArch32_rec, ELStateUsingAArch32_with, ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL,
      HaveAArch32EL, HaveAArch64, IsFeatureImplemented, SecureOnlyImplementation, Asl.assert,
      Asl.Bits.eq, Asl.Bits.lit, witnessCU, St.init, ELIsInHost]
  rw [h0] at hv
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Asl.Outcome.ok.inj hv)
  simp at hb

/-- The witness, with any `TCR_EL1` for which `AddrTopOK` holds and whether it checks stack
alignment or not, meets the common setting, for any implementation choices that do not make a
misaligned access split into bytes fault. -/
theorem witnessCU_setting (cu : Unpredictable → Constraint)
    (hcu : cu .Unpredictable_DEVPAGE2 = .Constraint_NONE) (tcr : BitVec 64) (sa0 : Bool)
    (s : MachineData) (p : Std.Rco Int64) (hp : p.upper = p.lower + 4)
    (htcr : AddrTopOK (witnessCU cu s p.lower tcr sa0)) (hlow : MemLow s.dmem) :
    Setting s p (witnessCU cu s p.lower tcr sa0) := by
  refine ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, htcr,
    witness_noGcs cu s _ _ _, witness_noAlignCheck cu s _ _ _, witness_littleEndian cu s _ _ _,
    witness_noPointerCheck cu s _ _ _, witness_noTagCheck cu s _ _ _, witness_noSpe cu s _ _ _,
    witness_noBrbe cu s _ _ _, ⟨by simp [witnessCU], by simp [witnessCU]⟩, .inr hcu,
    fun _ h => by simp [witnessCU] at h⟩,
    ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩, hp⟩
  intro r; cases r <;> rfl

/-- The witness, with any `TCR_EL1` for which `AddrTopOK` holds, meets every hypothesis, for any
implementation choices that do not make a misaligned access split into bytes fault. -/
theorem witnessCU_ok' (cu : Unpredictable → Constraint) (hcu : cu .Unpredictable_DEVPAGE2 = .Constraint_NONE)
    (tcr : BitVec 64) (s : MachineData) (p : Std.Rco Int64) (hp : p.upper = p.lower + 4)
    (htcr : AddrTopOK (witnessCU cu s p.lower tcr)) (hlow : MemLow s.dmem) :
    Setting s p (witnessCU cu s p.lower tcr) ∧ ∀ i, CompletePre i s (witnessCU cu s p.lower tcr) :=
  ⟨witnessCU_setting cu hcu tcr true s p hp htcr hlow, fun _ _ => .inr (witness_stack cu s _ _)⟩

/-- The witness meets every hypothesis, for any implementation choices that do not make a
misaligned access split into bytes fault. -/
theorem witnessCU_ok (cu : Unpredictable → Constraint) (hcu : cu .Unpredictable_DEVPAGE2 = .Constraint_NONE)
    (s : MachineData) (p : Std.Rco Int64) (hp : p.upper = p.lower + 4) (hlow : MemLow s.dmem) :
    Setting s p (witnessCU cu s p.lower) ∧ ∀ i, CompletePre i s (witnessCU cu s p.lower) :=
  witnessCU_ok' cu hcu _ s p hp (witness_addrTop cu s _) hlow

/-- Every state meets `FeaturesOK`, for every encoding: no class needs a feature (`Cls.requires`
is empty). True only while that is so; with the first entry this lemma goes, and the witnesses
below must implement the features. -/
theorem featuresOK (e : Enc) (σ : St) : FeaturesOK e σ := by
  intro f hf
  simp [Cls.requires] at hf

theorem witness_ok : Satisfiable := fun s p hlow hp =>
  ⟨_, witnessCU_ok witnessOracle rfl s p hp hlow, fun e => featuresOK e _⟩

/-- `TCR_EL1` with top-byte-ignore on for user addresses (`TBI0`, bit 37, which Linux 7.4-rc4 always
sets, with `TBID0` clear) and off for addresses whose bit 55 is set (`TBI1` and `TBID1` clear).
Linux sets `TBI1` for the kernel half under `CONFIG_ARM64_MTE` or `CONFIG_KASAN_SW_TAGS`
(`arch/arm64/mm/proc.S`); `SatisfiableTBI` is about user addresses only, which those bits do not
affect. -/
def tbiTCR : BitVec 64 := 0x2000000000

/-- With `tbiTCR`, the witness's `AddrTop` is 55 for an address whose bit 55 is clear
(top-byte-ignore on), and 63 otherwise. -/
theorem witness_tbi (cu : Unpredictable → Constraint) (s : MachineData) (pc : Int64) (σ' : St)
    (h : σ'.fixed = (witnessCU cu s pc tbiTCR).fixed) (a : Asl.Bits) (instr : Bool) (ha : a.w = 64) :
    (AddrTop a instr ⟨2, 0⟩).run σ' = .ok (if a.v.getLsbD 55 then 63 else 55, σ') := by
  simp only [St.fixed, witnessCU, Prod.mk.injEq] at h
  obtain ⟨-, -, -, -, hf, -, ⟨ht1, -, -⟩, -, -⟩ := h
  obtain ⟨aw, av⟩ := a
  simp only at ha; subst ha
  simp [AddrTop, EffectiveTBI, S1TranslationRegime, ELUsingAArch32, ELUsingAArch32_rec,
    ELStateUsingAArch32_with, ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL, HaveAArch32EL,
    HaveAArch64, IsFeatureImplemented, SecureOnlyImplementation, TCR_EL1, Asl.assert,
    Asl.Bits.eq, Asl.Bits.lit, hf, ht1]
  split <;> simp only [tbiTCR] <;> simp
  all_goals
    rename_i hb
    rcases Nat.mod_two_eq_zero_or_one (av.toNat >>> 55) with h | h <;>
      simp_all [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.one_and_eq_mod_two]

theorem witness_tbi_ok : SatisfiableTBI := fun s p hlow hp =>
  ⟨_, ⟨witnessCU_ok' witnessOracle rfl tbiTCR s p hp
      (fun σ' h a instr ha => ⟨_, by split <;> simp, witness_tbi witnessOracle s _ σ' h a instr ha⟩)
      hlow, fun e => featuresOK e _⟩,
    fun a instr ha hb => by rw [witness_tbi witnessOracle s _ _ rfl a instr ha, hb]; rfl⟩

/-! ## The hypotheses can be met on a Linux host and in a KVM guest

`SatisfiableLinux` and `SatisfiableLinuxGuest`: the witness above with EL2 and EL3 implemented,
the features of a recent processor, and the control registers as Linux 7.4-rc4, its KVM and
firmware set them. On the host EL0 is in EL2's host regime (VHE, `HCR_EL2.{E2H,TGE}` set); in the
guest, in the EL1&0 regime (`TGE` clear). Bit positions are those of Arm's register descriptions
(`SysReg_xml_A_profile-2026-12`). -/

/-- `SCTLR_EL1` as Linux sets it, `INIT_SCTLR_EL1_MMU_ON` (`arch/arm64/include/asm/sysreg.h`) with
`ATA` and `ATA0`, which `cpu_enable_mte` (`arch/arm64/kernel/cpufeature.c`) adds: `M` (0), `C` (2),
`SA` (3), `SA0` (4), `SED` (8), `EOS` (11), `I` (12), `DZE` (14), `UCT` (15), `nTWE` (18),
`TSCXT` (20), `IESB` (21), `EIS` (22), `SPAN` (23), `UCI` (26), `nTLSMD` (28), `LSMAOE` (29),
`ITFSB` (37), `ATA0` (42), `ATA` (43), `EPAN` (57). `A` (1), `E0E` (24), `EE` (25) and `TCF0`
(39:38) are clear. A VHE host writes it to `SCTLR_EL2` through the `SCTLR_EL1` name. -/
def linuxSCTLR : BitVec 64 := 0x2000c2034f4d91d

/-- `TCR_EL1` as Linux's `__cpu_setup` (`arch/arm64/mm/proc.S`) sets it with 4 KB pages, 48-bit
addresses, `CONFIG_RANDOMIZE_BASE` and `CONFIG_ARM64_MTE`: `T0SZ` (5:0) = `T1SZ` (21:16) = 16,
`IRGN0` (9:8) = `ORGN0` (11:10) = `IRGN1` (25:24) = `ORGN1` (27:26) = 0b01, `SH0` (13:12) = `SH1`
(29:28) = 0b11, `TG0` (15:14) = 0b00 and `TG1` (31:30) = 0b10 (4 KB), `A1` (22), `AS` (36),
`TBI0` (37), `TBI1` (38), `TBID1` (52), `NFD1` (54), `TCMA1` (58). `IPS` and `HA`, which Linux
computes from the processor, are left 0. A VHE host writes it to `TCR_EL2` (the same layout when
`HCR_EL2.E2H` is set) through the `TCR_EL1` name. -/
def linuxTCR : BitVec 64 := 0x4500070b5503510

/-- `HCR_EL2` of a VHE host, `HCR_HOST_VHE_FLAGS` (`arch/arm64/include/asm/kvm_arm.h`): `FMO` (3),
`IMO` (4), `AMO` (5), `TGE` (27), `RW` (31), `E2H` (34). -/
def linuxHostHCR : BitVec 64 := 0x488000038

/-- `HCR_EL2` while a KVM guest runs on a VHE host: `HCR_GUEST_FLAGS` (`kvm_arm.h`: `VM` (0),
`SWIO` (1), `PTW` (2), `FMO` (3), `IMO` (4), `AMO` (5), `FB` (9), `BSU` (11:10) = 0b01, `TWI`
(13), `TWE` (14), `TID1` (16), `TID3` (18), `TSC` (19), `TIDCP` (20), `TACR` (21), `TSW` (22),
`RW` (31), `TLOR` (35)), with what `vcpu_set_hcr` (`arch/arm64/kvm/sys_regs.c`) adds on a VHE host
with FEAT_S2FWB and MTE: `E2H` (34), `FWB` (46), `TID2` (17), `ATA` (56), and `API` (41) and
`APK` (40) for a guest with pointer authentication (`arch/arm64/kvm/arm.c`). `TGE` (27) is
clear. -/
def linuxGuestHCR : BitVec 64 := 0x100430c807f663f

/-- `HCRX_EL2` of the host, as `__init_el2_hcrx` (`arch/arm64/include/asm/el2_setup.h`) sets it
with FEAT_GCS: `MSCEn` (11), `TCR2En` (14), `GCSEn` (22), `EnFPM` (23). -/
def linuxHostHCRX : BitVec 64 := 0xc04800

/-- `HCRX_EL2` while a KVM guest runs, as `vcpu_set_hcrx` (`arch/arm64/include/asm/kvm_emulate.h`)
sets it for a guest with FEAT_SCTLR2: `SMPME` (5), `SCTLR2En` (15). -/
def linuxGuestHCRX : BitVec 64 := 0x8020

/-- `SCR_EL3` as firmware leaves it for a Non-secure EL2 (no firmware source is checked here; the
fields are those Linux needs): `NS` (0), `HCE` (8), `RW` (10), `APK` (16), `API` (17), `ATA` (26),
`HXEn` (38), `GCSEn` (39), `SCTLR2En` (44). `EEL2` (18) is clear. -/
def linuxSCR3 : BitVec 64 := 0x10c004030501

/-- `MDCR_EL3` with the profiling buffer owned by the Non-secure state: `NSPB` (13:12) = 0b11. -/
def linuxMDCR3 : BitVec 64 := 0x3000

/-- The features of the Linux witnesses: AArch64 at every exception level, the Secure state with
Secure EL2, VHE, and FEAT_LSE2, FEAT_MTE and FEAT_MTE2, FEAT_HCX, FEAT_XS, FEAT_GCS, FEAT_SPE,
FEAT_BRBE, FEAT_CPA and FEAT_CPA2, FEAT_PAuth and FEAT_SCTLR2. -/
def linuxFeatures : Feature → Bool := fun f => match f with
  | .FEAT_AA64 | .FEAT_AA64EL0 | .FEAT_AA64EL1 | .FEAT_AA64EL2 | .FEAT_AA64EL3 | .FEAT_Secure
  | .FEAT_SEL2 | .FEAT_VHE | .FEAT_LSE2 | .FEAT_MTE | .FEAT_MTE2 | .FEAT_HCX | .FEAT_XS | .FEAT_GCS
  | .FEAT_SPE | .FEAT_BRBE | .FEAT_CPA | .FEAT_CPA2 | .FEAT_PAuth | .FEAT_SCTLR2 => true
  | _ => false

/-- The witness on a Linux host (`guest` false) or in a KVM guest (`guest` true): `witness`'s state
with the registers and features above. The registers the theorems read and these leave out are
`witness`'s, zero: no shadow stack, no profiling or branch records, `SCTLR2_ELx` and `MDCR_EL2`
zero. -/
def witnessLinux (guest : Bool) (s : MachineData) (pc : Int64) : St :=
  { witnessCU witnessOracle s pc with
    «_HCR_EL2» := if guest then linuxGuestHCR else linuxHostHCR,
    «_HCRX_EL2» := if guest then linuxGuestHCRX else linuxHostHCRX,
    «_SCTLR_EL1» := linuxSCTLR,
    «_SCTLR_EL2» := linuxSCTLR,
    «_TCR_EL1» := linuxTCR,
    «_TCR_EL2» := linuxTCR,
    «_SCR_EL3» := linuxSCR3,
    «_MDCR_EL3» := linuxMDCR3,
    oracle_IsFeatureImplemented := linuxFeatures }

theorem linux_mm00x : Asl.Bits.matchMask ⟨3, 3#3⟩ "00x" = false := by decide
theorem linux_mm01x : Asl.Bits.matchMask ⟨3, 3#3⟩ "01x" = true := by decide
theorem linux_e0e : BitVec.setWidth 1 (linuxSCTLR >>> 24) = 0#1 := by decide
theorem linux_nspb : Asl.Bits.concat ⟨1, 0#1⟩ ⟨2, 3#2⟩ = ⟨3, 3#3⟩ := by rfl

/-! Each clause of `Inv` is about every state `σ'` with a Linux witness's configuration. The
lemmas below compute, for such a `σ'`, the spec's answers the clauses depend on (EL0 is in EL2's
host regime or, in the guest, in the EL1&0 regime, in the Non-secure state, and no exception
level uses AArch32), one function at a time: unfolding a clause's whole call graph at once
exceeds `simp`'s recursion depth. -/

section
variable (g : Bool) (s : MachineData) (pc : Int64) (σ' : St)
  (h : σ'.fixed = (witnessLinux g s pc).fixed)
include h

theorem linux_fix : σ'.PSTATE.EL = ⟨2, 0⟩ ∧ σ'.PSTATE.nRW = ⟨1, 0⟩ ∧
    σ'.oracle_IsFeatureImplemented = linuxFeatures ∧ σ'._SCR_EL3 = linuxSCR3 ∧
    σ'._HCR_EL2 = (if g then linuxGuestHCR else linuxHostHCR) ∧
    σ'._HCRX_EL2 = (if g then linuxGuestHCRX else linuxHostHCRX) ∧
    σ'._TCR_EL1 = linuxTCR ∧ σ'._TCR_EL2 = linuxTCR ∧ σ'._GCSCRE0_EL1 = 0 ∧
    σ'._SCTLR_EL1 = linuxSCTLR ∧ σ'._SCTLR_EL2 = linuxSCTLR ∧ σ'._MDCR_EL2 = 0 ∧
    σ'._MDCR_EL3 = linuxMDCR3 ∧ σ'._PMBLIMITR_EL1 = 0 ∧ σ'._PMBSR_EL1 = 0 ∧
    σ'._PMSCR_EL1 = 0 ∧ σ'._PMSCR_EL2 = 0 ∧ σ'._BRBCR_EL1 = 0 ∧ σ'._BRBCR_EL2 = 0 ∧
    σ'._BRBFCR_EL1 = 0 ∧ σ'._SCTLR2_EL1 = 0 ∧ σ'._SCTLR2_EL2 = 0 ∧ σ'._EDSCR = 0 := by
  simp only [St.fixed, witnessLinux, witnessCU, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, h13, ⟨h14, h15⟩,
    ⟨h16, h17, h18, ⟨h19, h20, h21⟩, ⟨h22, h23⟩, ⟨h24, h25, h26⟩⟩, ⟨h27, h28, h29, h30, h31⟩⟩ := h
  exact ⟨h1, h2, h5, h7, h8, h9, h10, h11, h13, h14, h15, h16, h17, h18, h19, h22, h23, h24, h25,
    h26, h27, h28, h29⟩

theorem linux_secBelow : IsSecureBelowEL3.run σ' = .ok (false, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  simp [IsSecureBelowEL3, IsFeatureImplemented, hf, linuxFeatures, HaveEL, HaveAArch64, SCR_EL3,
    hs3, linuxSCR3, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit, SecureOnlyImplementation]

theorem linux_aarch32 (n : Nat) (el : Asl.Bits) (hw : el.w = 2) :
    (ELUsingAArch32_rec (n + 1) el).run σ' = .ok (false, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  obtain ⟨w, v⟩ := el; simp only at hw; subst hw
  have hv : v.toNat < 4 := v.isLt
  rcases (by omega : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3) with
      hv | hv | hv | hv <;>
    simp [ELUsingAArch32_rec, linux_secBelow g s pc σ' h, ELStateUsingAArch32_with,
      ELStateUsingAArch32K_with, hv, IsFeatureImplemented, hf, linuxFeatures, HaveEL, HaveAArch64,
      HaveAArch32EL, SCR_EL3, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit, Asl.assert]

theorem linux_el2Enabled : EL2Enabled.run σ' = .ok (true, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  simp [EL2Enabled, EL2Enabled_with, linux_aarch32 g s pc σ' h, IsFeatureImplemented, hf,
    linuxFeatures, HaveEL, SCR_EL3, hs3, linuxSCR3, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit]

theorem linux_inHost0 : (ELIsInHost ⟨2, 0#2⟩).run σ' = .ok (!g, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  cases g <;>
  simp [ELIsInHost, ELIsInHost_with, EL2Enabled_with, linux_aarch32 _ s pc σ' h,
    EffectiveHCR_EL2_E2H, HCR_EL2, hh, linuxHostHCR, linuxGuestHCR, Asl.Bits.concat,
    IsFeatureImplemented, hf, linuxFeatures, HaveEL, SCR_EL3, hs3, linuxSCR3, Asl.Bits.slice,
    Asl.Bits.eq, Asl.Bits.lit]

theorem linux_S1 :
    (S1TranslationRegime ⟨2, 0#2⟩).run σ' = .ok (if g then ⟨2, 1#2⟩ else ⟨2, 2#2⟩, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have hi := linux_inHost0 g s pc σ' h
  cases g <;>
  simp [S1TranslationRegime, ELUsingAArch32, linux_aarch32 _ s pc σ' h, hi, hf, linuxFeatures,
    IsFeatureImplemented, HaveEL, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit]

theorem linux_cur : (SecurityStateAtEL ⟨2, 0#2⟩).run σ' = .ok (.SS_NonSecure, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  simp [SecurityStateAtEL, ELUsingAArch32, linux_aarch32 g s pc σ' h, hf, hs3, linuxFeatures,
    IsFeatureImplemented, HaveEL, SCR_EL3, linuxSCR3, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit,
    Asl.assert, SecureOnlyImplementation, HaveSecureState, Asl.Bits.concat, EffectiveSCR_EL3_NS,
    EffectiveSCR_EL3_NS_with, EffectiveSCR_EL3_NSE]

theorem linux_TR0 :
    (TranslationRegime ⟨2, 0#2⟩).run σ' =
      .ok (if g then .Regime_EL10 else .Regime_EL20, σ') := by
  obtain ⟨hel, -⟩ := linux_fix g s pc σ' h
  have hi := linux_inHost0 g s pc σ' h
  have hc := linux_cur g s pc σ' h
  cases g <;>
  simp [TranslationRegime, CurrentSecurityState, hel, hc, hi, Asl.Bits.eq, Asl.Bits.lit]

theorem linux_TR : (TranslationRegime σ'.PSTATE.EL).run σ' =
    .ok (if g then .Regime_EL10 else .Regime_EL20, σ') := by
  obtain ⟨hel, -⟩ := linux_fix g s pc σ' h
  rw [hel]; exact linux_TR0 g s pc σ' h

theorem linux_sctlr_elx : SCTLR_ELx.run σ' = .ok (⟨64, linuxSCTLR⟩, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have h1 := linux_S1 g s pc σ' h
  cases g <;>
  simp [SCTLR_ELx, «S1TranslationRegime-1», SCTLR_EL, SCTLR_EL1, SCTLR_EL2, h1, hel, hs1, hs2,
    Asl.Bits.eq, Asl.Bits.lit]

theorem linux_addrTop (a : Asl.Bits) (instr : Bool) (ha : a.w = 64) :
    (AddrTop a instr ⟨2, 0⟩).run σ' =
      .ok (if a.v.toNat >>> 55 % 2 = 1 ∧ instr = true then 63 else 55, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have h1 := linux_S1 g s pc σ' h
  have hi := linux_inHost0 g s pc σ' h
  have ha32 := linux_aarch32 g s pc σ' h
  obtain ⟨aw, av⟩ := a
  simp only at ha; subst ha
  cases g <;> cases instr <;> by_cases hm : av.toNat >>> 55 % 2 = 1 <;>
  simp [AddrTop, EffectiveTBI, ELUsingAArch32, ha32, h1, hi, ht1, ht2, TCR_EL1, TCR_EL2, linuxTCR,
    hf, linuxFeatures, IsFeatureImplemented, HaveEL, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit,
    Asl.assert, hm]

theorem linux_noGcs : (GCSPCREnabled ⟨2, 0⟩).run σ' = .ok (false, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have hi := linux_inHost0 g s pc σ' h
  cases g <;>
  simp [GCSPCREnabled, GCSPCRSelected, GCSEnabled, GCSCRE0_EL1, hg, HCRX_EL2, IsHCRXEL2Enabled,
    ELUsingAArch32, IsFeatureImplemented, HaveEL, SCR_EL3, Asl.Bits.slice, Asl.Bits.eq,
    Asl.Bits.lit]

theorem linux_noAlign : AlignmentEnforced.run σ' = .ok (false, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have ht := linux_TR g s pc σ' h
  cases g <;>
  simp [AlignmentEnforced, ht, SCTLR_EL1, SCTLR_EL2, hs1, hs2, linuxSCTLR, ELUsingAArch32,
    linux_aarch32 _ s pc σ' h, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit]

theorem linux_le : (BigEndian .AccessType_GPR).run σ' = .ok (false, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have hv : σ'.PSTATE.EL.v.toNat = 0 := by rw [hel]; rfl
  have hnv : σ'.PSTATE.nRW.v.toNat = 0 := by rw [hn]; rfl
  simp [BigEndian, UsingAArch32, HaveAArch32, linux_sctlr_elx g s pc σ' h, linux_e0e, hel, hv, hn,
    hnv, hf, linuxFeatures, IsFeatureImplemented, HaveAArch64, Asl.Bits.slice, Asl.Bits.eq,
    Asl.Bits.lit, Asl.assert]

theorem linux_cpa : (EffectiveCPTA ⟨2, 0⟩).run σ' = .ok (⟨1, 0⟩, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have ht := linux_TR0 g s pc σ' h
  cases g <;>
  simp [EffectiveCPTA, Halted, EDSCR, hed, IsSCTLR2EL1Enabled, IsSCTLR2EL2Enabled, SCTLR2_EL1,
    SCTLR2_EL2, HCRX_EL2, IsHCRXEL2Enabled, ELUsingAArch32, hf, linuxFeatures, IsFeatureImplemented,
    HaveEL, SCR_EL3, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit]

theorem linux_tcf (read : Bool) :
    (AArch64_EffectiveTCF ⟨2, 0⟩ read).run σ' = .ok (.TCFType_Ignore, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have ht := linux_TR0 g s pc σ' h
  cases g <;>
  simp [AArch64_EffectiveTCF, ht, SCTLR_EL1, SCTLR_EL2, hs1, hs2, linuxSCTLR, Asl.Bits.slice,
    Asl.Bits.eq, Asl.Bits.lit]

theorem linux_spe : StatisticalProfilingEnabled.run σ' = .ok (false, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have hv : σ'.PSTATE.EL.v.toNat = 0 := by rw [hel]; rfl
  have hnv : σ'.PSTATE.nRW.v.toNat = 0 := by rw [hn]; rfl
  simp [StatisticalProfilingEnabled, «StatisticalProfilingEnabled-1», ProfilingBufferEnabled,
    ProfilingBufferOwner, UsingAArch32, HaveAArch32, PMBLIMITR_EL1, linux_mm00x, linux_mm01x,
    IsSecureEL2Enabled, IsSecureEL2Enabled_with, MDCR_EL2, MDCR_EL3, EffectiveMDCR_EL3_NSPB,
    ELUsingAArch32, linux_nspb, linux_aarch32 g s pc σ' h, hel, hv, hn, hnv, hf, hm2, hm3, hpl,
    linuxFeatures, IsFeatureImplemented, HaveEL, HaveAArch64, SCR_EL3, linuxMDCR3, Asl.Bits.slice,
    Asl.Bits.eq, Asl.Bits.lit, Asl.assert, SecureOnlyImplementation]

theorem linux_brbe : (BranchRecordAllowed ⟨2, 0⟩).run σ' = .ok (false, σ') := by
  obtain ⟨hel, hn, hf, hs3, hh, hx, ht1, ht2, hg, hs1, hs2, hm2, hm3, hpl, hpb, hps1, hps2, hb1,
    hb2, hbf, hsa1, hsa2, hed⟩ := linux_fix g s pc σ' h
  have hi := linux_inHost0 g s pc σ' h
  cases g <;>
  simp [BranchRecordAllowed, BRBFCR_EL1, BRBCR_EL1, BRBCR_EL2, ELUsingAArch32, MDCR_EL3,
    CurrentSecurityState, linux_aarch32 _ s pc σ' h, HCR_EL2, hf, hm3, hbf, linuxFeatures,
    IsFeatureImplemented, HaveEL, linuxMDCR3, Asl.Bits.slice, Asl.Bits.eq, Asl.Bits.lit]

end

theorem linux_bit55 {n : Nat} {v : BitVec n} (hb : v.getLsbD 55 = false) :
    ¬ v.toNat >>> 55 % 2 = 1 := by
  simp [BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two] at hb
  omega

theorem linux_stack (g : Bool) (s : MachineData) (pc : Int64) :
    StackAlignChecked (witnessLinux g s pc) :=
  ⟨_, linux_sctlr_elx g s pc _ rfl, by decide⟩

/-- Every hypothesis of the theorems, for both Linux witnesses. -/
theorem linux_setting (g : Bool) (s : MachineData) (p : Std.Rco Int64) (hlow : MemLow s.dmem)
    (hp : p.upper = p.lower + 4) :
    (Setting s p (witnessLinux g s p.lower) ∧ ∀ i, CompletePre i s (witnessLinux g s p.lower)) ∧
      ∀ e, FeaturesOK e (witnessLinux g s p.lower) :=
  ⟨⟨⟨⟨rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      fun σ' h a instr ha => ⟨_, by split <;> simp, linux_addrTop g s _ σ' h a instr ha⟩,
      linux_noGcs g s _, linux_noAlign g s _, linux_le g s _, linux_cpa g s _, linux_tcf g s _,
      linux_spe g s _, linux_brbe g s _,
      ⟨by simp [witnessLinux, witnessCU], by simp [witnessLinux, witnessCU]⟩,
      .inr rfl, fun _ _ => rfl⟩,
      ⟨fun r => by cases r <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlow⟩, hp⟩,
      fun _ _ => .inr (linux_stack g s _)⟩, fun e => featuresOK e _⟩

theorem linux_features (g : Bool) (s : MachineData) (pc : Int64) :
    linuxRequiredFeatures.all (witnessLinux g s pc).oracle_IsFeatureImplemented = true := by
  simp only [witnessLinux]; decide

theorem linux_granule (g : Bool) (s : MachineData) (pc : Int64) :
    (witnessLinux g s pc).oracle_ImpDefInt "Aligned quantity for atomic access" = 16 := by
  simp [witnessLinux, witnessCU]

theorem linux_addrTop55 (g : Bool) (s : MachineData) (pc : Int64) (a : Asl.Bits) (instr : Bool)
    (ha : a.w = 64) (hb : a.v.getLsbD 55 = false) :
    (AddrTop a instr ⟨2, 0⟩).run (witnessLinux g s pc) = .ok (55, witnessLinux g s pc) := by
  have hn : ¬ (a.v.toNat >>> 55 % 2 = 1 ∧ instr = true) := fun h => linux_bit55 hb h.1
  rw [linux_addrTop g s pc _ rfl a instr ha]; simp only [hn, ite_false]

theorem witness_linux_ok : SatisfiableLinux := by
  intro s p hlow hp
  refine ⟨witnessLinux false s p.lower, linux_setting false s p hlow hp, linux_features _ _ _,
    ?_, ?_, ?_, linux_sctlr_elx false s _ _ rfl, ?_, ?_, ?_, ?_, linux_granule _ _ _,
    linux_addrTop55 false s _⟩ <;>
  simp only [witnessLinux, witnessCU] <;> decide

theorem witness_linux_guest_ok : SatisfiableLinuxGuest := by
  intro s p hlow hp
  refine ⟨witnessLinux true s p.lower, linux_setting true s p hlow hp, linux_features _ _ _,
    ?_, ?_, linux_sctlr_elx true s _ _ rfl, ?_, ?_, ?_, ?_, linux_granule _ _ _,
    linux_addrTop55 true s _⟩ <;>
  simp only [witnessLinux, witnessCU, ite_true] <;> decide

/-- `SatisfiableLinux` implies `SatisfiableTBI`. -/
theorem satisfiableTBI_of_linux (h : SatisfiableLinux) : SatisfiableTBI := by
  intro s p hl hp
  obtain ⟨σ, hset, -, -, -, -, -, -, -, -, -, -, hat⟩ := h s p hl hp
  exact ⟨σ, hset, hat⟩

/-- `SatisfiableLinuxGuest` implies `SatisfiableTBI`. -/
theorem satisfiableTBI_of_linuxGuest (h : SatisfiableLinuxGuest) : SatisfiableTBI := by
  intro s p hl hp
  obtain ⟨σ, hset, -, -, -, -, -, -, -, -, -, hat⟩ := h s p hl hp
  exact ⟨σ, hset, hat⟩

/-! ## Excluded loads and stores: Kraken is unsound -/

/-- The witness's choices, with a writeback or load-pair overlap raising an Undefined Instruction
exception, which the spec allows. -/
def undefOracle : Unpredictable → Constraint := fun u => match u with
  | .Unpredictable_WBOVERLAPLD | .Unpredictable_WBOVERLAPST | .Unpredictable_LDPOVERLAP =>
    .Constraint_UNDEF
  | u => witnessOracle u

theorem undefSt (s : MachineData) (pc : Int64) : Proofs.LdrStrIdx.UndefSt (witnessCU undefOracle s pc) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pairUndefSt (s : MachineData) (pc : Int64) :
    Proofs.LdStPair.PairUndefSt (witnessCU undefOracle s pc) :=
  ⟨undefSt s pc, rfl⟩

/-- For each instruction of `Instr.unpredictable` the encoder encodes, Kraken completes from a
state where the spec, with an allowed choice, raises Undefined Instruction. -/
theorem ldr_justified [Labels] (w : RegWidth) (dst : RegOrZr w) (a : AddrOrLit)
    (hu : Instr.unpredictable ⟨w, .LDR dst a⟩ = true) (hs : Instr.inScope ⟨w, .LDR dst a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDR dst a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨w, .LDR dst a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨w, .LDR dst a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩ | (⟨l⟩ | e)
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base dst = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrStrIdx.idxSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrStrIdx.ldr_idx_completes w dst base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrStrIdx.ldr_idx_undef w dst base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem str_justified [Labels] (w : RegWidth) (src : RegOrZr w) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨w, .STR src a⟩ = true) (hs : Instr.inScope ⟨w, .STR src a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .STR src a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨w, .STR src a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨w, .STR src a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base src = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrStrIdx.idxSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrStrIdx.str_idx_completes w src base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrStrIdx.str_idx_undef w src base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem ldrb_justified [Labels] (dst : RegOrZr .W32) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨.W32, .LDRB dst a⟩ = true) (hs : Instr.inScope ⟨.W32, .LDRB dst a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .LDRB dst a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨.W32, .LDRB dst a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨.W32, .LDRB dst a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base dst = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrNarrow.narrowSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrNarrow.ldrb_completes dst base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrNarrow.ldrb_undef dst base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem strb_justified [Labels] (src : RegOrZr .W32) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨.W32, .STRB src a⟩ = true) (hs : Instr.inScope ⟨.W32, .STRB src a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .STRB src a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨.W32, .STRB src a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨.W32, .STRB src a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base src = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrNarrow.narrowSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrNarrow.strb_completes src base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrNarrow.strb_undef src base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem ldrh_justified [Labels] (dst : RegOrZr .W32) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨.W32, .LDRH dst a⟩ = true) (hs : Instr.inScope ⟨.W32, .LDRH dst a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .LDRH dst a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨.W32, .LDRH dst a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨.W32, .LDRH dst a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base dst = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrNarrow.narrowSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrNarrow.ldrh_completes dst base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrNarrow.ldrh_undef dst base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem strh_justified [Labels] (src : RegOrZr .W32) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨.W32, .STRH src a⟩ = true) (hs : Instr.inScope ⟨.W32, .STRH src a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .STRH src a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨.W32, .STRH src a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨.W32, .STRH src a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base src = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrNarrow.narrowSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrNarrow.strh_completes src base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrNarrow.strh_undef src base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem ldrsb_justified [Labels] {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨w, .LDRSB dst a⟩ = true) (hs : Instr.inScope ⟨w, .LDRSB dst a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDRSB dst a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨w, .LDRSB dst a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨w, .LDRSB dst a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base dst = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrNarrow.narrowSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrNarrow.ldrsb_completes dst base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrNarrow.ldrsb_undef dst base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem ldrsh_justified [Labels] {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨w, .LDRSH dst a⟩ = true) (hs : Instr.inScope ⟨w, .LDRSH dst a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDRSH dst a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨w, .LDRSH dst a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨w, .LDRSH dst a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base dst = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrNarrow.narrowSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrNarrow.ldrsh_completes dst base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrNarrow.ldrsh_undef dst base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu)

theorem ldrsw_justified [Labels] (dst : RegOrZr .W64) (a : AddrOrLit)
    (hu : Instr.unpredictable ⟨.W64, .LDRSW dst a⟩ = true) (hs : Instr.inScope ⟨.W64, .LDRSW dst a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W64, .LDRSW dst a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨.W64, .LDRSW dst a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨.W64, .LDRSW dst a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩ | (⟨l⟩ | e)
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hov : sameReg base dst = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdrNarrow.narrowSt_low base c p ix)),
        featuresOK _ _⟩,
      Proofs.LdrNarrow.ldrsw_completes dst base c ix p (Proofs.LdrStrIdx.base_not_sp _ _ hov),
      Proofs.LdrNarrow.ldrsw_undef dst base c ix p e hov he _ (undefSt _ _)⟩
  all_goals first
    | exact absurd hs Bool.false_ne_true
    | (simp [Instr.unpredictable, AddrExpr.wback] at hu; done)
    | (simp [Instr.unpredictable] at hu)

theorem ldp_justified [Labels] (w : RegWidth) (d1 d2 : RegOrZr w) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨w, .LDP d1 d2 a⟩ = true) (hs : Instr.inScope ⟨w, .LDP d1 d2 a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDP d1 d2 a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨w, .LDP d1 d2 a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨w, .LDP d1 d2 a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdStPair.pairSt_low base c p ix)),
      featuresOK _ _⟩,
      Proofs.LdStPair.ldp_completes w d1 d2 base c ix p,
      Proofs.LdStPair.ldp_undef w d1 d2 base c ix p e hu he _ (pairUndefSt _ _)⟩
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])

theorem ldpsw_justified [Labels] (d1 d2 : RegOrZr .W64) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨.W64, .LDPSW d1 d2 a⟩ = true)
    (hs : Instr.inScope ⟨.W64, .LDPSW d1 d2 a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W64, .LDPSW d1 d2 a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨.W64, .LDPSW d1 d2 a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨.W64, .LDPSW d1 d2 a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdStPair.pairSt_low base c p ix)),
      featuresOK _ _⟩,
      Proofs.LdStPair.ldpsw_completes d1 d2 base c ix p,
      Proofs.LdStPair.ldpsw_undef d1 d2 base c ix p e hu he _ (pairUndefSt _ _)⟩
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])

theorem stp_justified [Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (a : AddrExpr)
    (hu : Instr.unpredictable ⟨w, .STP s1 s2 a⟩ = true) (hs : Instr.inScope ⟨w, .STP s1 s2 a⟩ = true)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .STP s1 s2 a⟩ (·.interp! p))
    (hp : p.upper = p.lower + 4) :
    ∃ s σ, (CompleteSetting ⟨w, .STP s1 s2 a⟩ s p σ ∧ FeaturesOK e σ) ∧
      (Kraken.run ⟨w, .STP s1 s2 a⟩ s p).All (fun st => st.pc = p.upper) ∧
      (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x) := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · exact ⟨_, _, ⟨(fun h => ⟨h.1, h.2 _⟩) (witnessCU_ok undefOracle rfl _ p hp (Proofs.LdStPair.pairSt_low base c p ix)),
      featuresOK _ _⟩,
      Proofs.LdStPair.stp_completes w s1 s2 base c ix p,
      Proofs.LdStPair.stp_undef w s1 s2 base c ix p e hu he _ (pairUndefSt _ _)⟩
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])

/-- For each instruction of `Instr.unpredictable` the encoder encodes, Kraken completes from a
state where the spec, with an allowed choice, raises Undefined Instruction. The encoder encodes
the LDR, STR, LDRB, STRB, LDRH, STRH, LDRSB, LDRSH and LDRSW writeback forms and the LDP, STP
and LDPSW forms among them; for the others `encode` is empty. -/
theorem unpredictable_justified : UnpredictableJustified := by
  intro i hu _ p e he hp
  cases hs : i.inScope
  · simp [encode_eq_nil_of_not_inScope _ hs] at he
  obtain ⟨w, op⟩ := i
  cases op
  case LDR => exact ldr_justified _ _ _ hu hs p e he hp
  case STR => exact str_justified _ _ _ hu hs p e he hp
  case LDRB => exact ldrb_justified _ _ hu hs p e he hp
  case STRB => exact strb_justified _ _ hu hs p e he hp
  case LDRH => exact ldrh_justified _ _ hu hs p e he hp
  case STRH => exact strh_justified _ _ hu hs p e he hp
  case LDRSB => exact ldrsb_justified _ _ hu hs p e he hp
  case LDRSH => exact ldrsh_justified _ _ hu hs p e he hp
  case LDRSW => exact ldrsw_justified _ _ hu hs p e he hp
  case LDP => exact ldp_justified _ _ _ _ hu hs p e he hp
  case STP => exact stp_justified _ _ _ _ hu hs p e he hp
  case LDPSW => exact ldpsw_justified _ _ _ hu hs p e he hp
  all_goals first
    | (simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier] at hs; done)
    | (simp [Instr.unpredictable] at hu; done)

/-- So no soundness theorem holds for them at a user-space placement: Kraken runs on to `p.upper`,
which is `Low` there. -/
theorem unpredictable_unsound [Labels] (i : Instr) (hu : i.unpredictable = true) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode i (·.interp! p)) (hp : p.upper = p.lower + 4)
    (hl : Low p.upper.toBitVec) : ¬ SoundFor i e p := by
  intro hS
  obtain ⟨s, σ, ⟨hc, hf⟩, hk, ha⟩ := unpredictable_justified i hu _ p e he hp
  have hk' : (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ True) :=
    Kraken.Effects.All.imp _ hk fun st h => ⟨h ▸ hl, trivial⟩
  obtain ⟨_, h, -⟩ := Asl.Outcome.exists_of_All_All _ (hS s σ (fun _ => True) hc.toSetting hf hk')
    ha
  exact h

/-- Each feature a class needs is needed (`FeaturesNeeded`). No class needs one, so there is
nothing to prove; with the first entry of `Cls.requires` this needs a witness for it. -/
theorem features_needed : FeaturesNeeded := by
  intro i _ _ p e _ _ _ f hf
  simp [Cls.requires] at hf

/-- So, for a feature `f` a class needs, soundness without `FeaturesOK` fails for each encoding of
that class at a user-space placement: on a processor without `f`, Kraken runs on to user space
while the spec raises Undefined Instruction. -/
theorem features_needed_unsound [Labels] (i : Instr) (hx : i.excluded = false) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode i (·.interp! p)) (hp : p.upper = p.lower + 4)
    (hl : Low p.upper.toBitVec) (f : Feature) (hf : f ∈ e.cls.requires) :
    ¬ ∀ s σ (post : MachineState → Prop), Setting s p σ →
      (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ post st) →
      (Arm.run e σ).All
        (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ σ'.frame = σ.frame ∧
            ∃ st', Rel st' σ' ∧ post st')
        (fun _ => False) := by
  intro hS
  obtain ⟨s, σ, hset, -, -, hk, ha⟩ := features_needed i hx _ p e he hp hl f hf
  have hk' : (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ True) :=
    Kraken.Effects.All.imp _ hk fun _ h => ⟨h, trivial⟩
  obtain ⟨_, h, -⟩ := Asl.Outcome.exists_of_All_All _ (hS s σ (fun _ => True) hset hk') ha
  exact h

/-! ## Completeness's per-instruction assumption is needed -/

/-- `CompletePre` holds of every state for an instruction without `Instr.spBase`, so
`CompletePreNeeded` has nothing to prove for it. -/
theorem completePre_of_not_spBase (i : Instr) (h : i.spBase = false) (s : MachineData) (σ : St) :
    CompletePre i s σ :=
  fun h' => absurd (h.symm.trans h') Bool.false_ne_true

/-- The register value of the witness of `completePre_needed`: `2^20 + 1`, so SP is misaligned. -/
def missV : BitVec 64 := 0x100001

/-- Kraken's state for `completePre_needed`: registers `R` (with SP `missV`), and sixteen bytes
mapped at `a`. -/
def missSt (R : Reg64s) (a : BitVec 64) : MachineData :=
  { regs := R, dmem := _root_.Mem.storeBytes (∅ : Asl.Mem) a (List.replicate 16 0) }

/-- Registers for a register-offset access: SP `missV`, every other register zero, so that the
offset is zero. -/
def spRegs : Reg64s := { SP := UInt64.ofBitVec missV }

theorem missSt_sp (R : Reg64s) (hR : R.SP = UInt64.ofBitVec missV) (a : BitVec 64) :
    ¬ (missSt R a).regs.SP.toBitVec.toNat % 16 = 0 := by
  show ¬ R.SP.toBitVec.toNat % 16 = 0; rw [hR]; decide

/-- Where the OS does not check stack alignment, `missSt` is outside `StackOK`. -/
theorem missSt_stack (R : Reg64s) (hR : R.SP = UInt64.ofBitVec missV) (a : BitVec 64) (σ : St)
    (hn : ¬ StackAlignChecked σ) : ¬ StackOK (missSt R a) σ := by
  rintro (h | h)
  · exact absurd h (show ¬ R.SP % 16 = 0 by rw [hR]; decide)
  · exact hn h

/-- The conclusion of `CompletePreNeeded` for the instruction `i`, encoded as `e` at `p`. -/
def CPNFor [Labels] (i : Instr) (p : Std.Rco Int64) (e : Enc) : Prop :=
  ∃ s σ, Setting s p σ ∧ FeaturesOK e σ ∧ ¬ CompletePre i s σ ∧
    (Arm.run e σ).All (fun _ => True) (fun _ => False) ∧ ¬ (Kraken.run i s p).All (fun _ => True)

/-- `CompletePreNeeded` for one load or store through SP, from `SpNeeded`: Kraken's state is
`missSt` with the access mapped (its address, from `missSt`'s registers, in user space), and the spec
state the witness with `SCTLR_EL1.SA0` clear. -/
theorem completePre_needed_of [Labels] (i : Instr) (hi : i.spBase = true) (p : Std.Rco Int64)
    (e : Enc) (hp : p.upper = p.lower + 4) (A : MachineData → BitVec 64) (kb : Nat) (hkb : kb ≤ 16)
    (R : Reg64s) (hR : R.SP = UInt64.ofBitVec missV) (hA : ∀ a, A (missSt R a) = A { regs := R })
    (hlow : (A { regs := R }).toNat + 16 ≤ 2 ^ 55)
    (h : Proofs.LdrStr.SpNeeded i e p A kb) : CPNFor i p e := by
  unfold CPNFor
  let a := A { regs := R }
  have hlow' : MemLow (missSt R a).dmem := Proofs.memLow_fresh _ 16 (by decide) hlow
  have hs := witnessCU_setting witnessOracle rfl 0 false (missSt R a) p hp
    (witness_addrTop witnessOracle (missSt R a) p.lower false) hlow'
  have hn := witness_noStack witnessOracle (missSt R a) p.lower 0
  exact ⟨missSt R a, _, hs, featuresOK _ _, fun h' => missSt_stack R hR a _ hn (h' hi),
    h.1 _ _ hs hn (by rw [hA]; exact Proofs.mapped_fresh a kb 16 hkb (Nat.le_refl _)),
    h.2 _ (missSt_sp R hR a)⟩

/-- The address of a register-offset load or store through SP from `spRegs` is `missV`. -/
theorem missAddrReg_low (base : RegOrSp .W64) (er : MemExtRegExpr) (hb : base.base = .SP) :
    (Proofs.LdrStrReg.kaddr ({ regs := spRegs } : MachineData) base er).toNat + 16 ≤ 2 ^ 55 := by
  have hbase : base = RegOrSp.low .SP .W64 := by obtain ⟨r, _⟩ := base; cases hb; rfl
  subst hbase
  have hz : ∀ r : XRegOrXzr, spRegs.getRegOrZr64 r = 0 := by
    intro r; cases r with
    | XZR => rfl
    | reg x => cases x <;> rfl
  have he : ∀ ext : MemExtend, (0 : BitVec 64).apply_mem_extend ext = 0 := by
    intro ext; obtain ⟨t, a⟩ := ext; cases t <;> cases a <;> rfl
  have hs : ({ regs := spRegs } : MachineData).regs.getRegOrSp (RegOrSp.low .SP .W64) = missV :=
    Proofs.LdrStr.getSP _
  have hv : missV.toInt = 1048577 := by decide
  simp only [Proofs.LdrStrReg.kaddr, hz, he, hs, BitVec.signed, hv, BitVec.toNat_ofInt]
  decide

/-- A load or store through SP has SP as its base. -/
theorem base_sp_of (b : RegOrSp .W64) (h : Instr.spBase.isSP b = true) : b.base = .SP := by
  unfold Instr.spBase.isSP at h
  split at h
  · assumption
  · exact absurd h Bool.false_ne_true

theorem sameReg_sp {w} (b : RegOrSp .W64) (r : RegOrZr w) (hb : b.base = .SP) : sameReg b r = false := by
  unfold sameReg; simp [hb]

/-- An address `missV + o` is in user space for a small offset `o`. -/
theorem missOff_low (base : RegOrSp .W64) (o : Int) (h1 : -1048576 ≤ o) (h2 : o < 2 ^ 40) :
    (BitVec.ofInt 64 (((Proofs.witRegs missV).getRegOrSp base).signed + o)).toNat + 16 ≤ 2 ^ 55 := by
  have hv : missV.toInt = 1048577 := by decide
  simp only [Proofs.witRegs_get, BitVec.signed, hv, BitVec.toNat_ofInt]
  omega

theorem missV_low (base : RegOrSp .W64) : ((Proofs.witRegs missV).getRegOrSp base).toNat + 16 ≤ 2 ^ 55 := by
  rw [Proofs.witRegs_get]; decide

theorem uoff_bounds (b : Nat) (hb : b ≤ 8) (off : Int64) (hf : uoffFits b off = true) :
    -1048576 ≤ off.toInt ∧ off.toInt < 2 ^ 40 := by
  simp only [uoffFits, decide_eq_true_eq] at hf; omega

theorem simm9_bounds (off : Int64) (hf : simm9Fits off = true) :
    -1048576 ≤ off.toInt ∧ off.toInt < 2 ^ 40 := by
  simp only [simm9Fits, decide_eq_true_eq] at hf; omega

theorem pair_bounds (b : Nat) (hb : b ≤ 8) (off : Int64) (hf : pairFits b off = true) :
    -1048576 ≤ off.toInt ∧ off.toInt < 2 ^ 40 := by
  simp only [pairFits, decide_eq_true_eq] at hf; omega

theorem cpn_ldr [Labels] (w : RegWidth) (dst : RegOrZr w) (a : AddrOrLit)
    (hsp : Instr.spBase ⟨w, .LDR dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDR dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .LDR dst a⟩ p e := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | er⟩ | l
  · have hb := base_sp_of base hsp
    have hf : uoffFits (w : MemWidth).bytes (c.interp! p) = true := by
      cases hf : uoffFits (w : MemWidth).bytes (c.interp! p) with
      | false => simp [encode, ldStUoffEnc, hf] at he
      | true => rfl
    have hbd := uoff_bounds _ (by cases w <;> decide) _ hf
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrStr.ldr_needed w dst base c p e hb he)
    · cases w <;> decide
    · exact fun _ => rfl
    · exact missOff_low base _ hbd.1 hbd.2
  · have hb := base_sp_of base hsp
    have hf : simm9Fits (c.interp! p) = true := by
      cases hf : simm9Fits (c.interp! p) with
      | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
      | true => rfl
    have hbd := simm9_bounds _ hf
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrStrIdx.ldr_idx_needed w dst base c ix p e hb (sameReg_sp base dst hb) he)
    · cases w <;> decide
    · exact fun _ => rfl
    · cases ix <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrStrReg.ldr_reg_needed w dst base er p e hb he)
    · cases w <;> decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb
  · exact absurd hsp (by simp [Instr.spBase])

theorem cpn_str [Labels] (w : RegWidth) (src : RegOrZr w) (a : AddrExpr)
    (hsp : Instr.spBase ⟨w, .STR src a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .STR src a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .STR src a⟩ p e := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | er⟩
  · have hb := base_sp_of base hsp
    have hf : uoffFits (w : MemWidth).bytes (c.interp! p) = true := by
      cases hf : uoffFits (w : MemWidth).bytes (c.interp! p) with
      | false => simp [encode, ldStUoffEnc, hf] at he
      | true => rfl
    have hbd := uoff_bounds _ (by cases w <;> decide) _ hf
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrStr.str_needed w src base c p e hb he)
    · cases w <;> decide
    · exact fun _ => rfl
    · exact missOff_low base _ hbd.1 hbd.2
  · have hb := base_sp_of base hsp
    have hf : simm9Fits (c.interp! p) = true := by
      cases hf : simm9Fits (c.interp! p) with
      | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
      | true => rfl
    have hbd := simm9_bounds _ hf
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrStrIdx.str_idx_needed w src base c ix p e hb (sameReg_sp base src hb) he)
    · cases w <;> decide
    · exact fun _ => rfl
    · cases ix <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrStrReg.str_reg_needed w src base er p e hb he)
    · cases w <;> decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb

theorem cpn_ldrb [Labels] (dst : RegOrZr .W32) (a : AddrExpr)
    (hsp : Instr.spBase ⟨.W32, .LDRB dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .LDRB dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .LDRB dst a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | er⟩
  · have hb := base_sp_of base hsp
    have hbd : -1048576 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 2 ^ 40 := by
      have he' := he
      simp only [encode] at he'
      rcases ix with _ | (_ | _) <;> simp only [ldStImmEnc] at he'
      · exact uoff_bounds _ (by decide) _ (Proofs.LdrNarrow.uoff_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrNarrow.ldrb_needed dst base c ix p e hb (fun _ => sameReg_sp base dst hb) he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrRegN.ldrb_reg_needed dst base er p e hb he)
    · decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb

theorem cpn_strb [Labels] (src : RegOrZr .W32) (a : AddrExpr)
    (hsp : Instr.spBase ⟨.W32, .STRB src a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .STRB src a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .STRB src a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | er⟩
  · have hb := base_sp_of base hsp
    have hbd : -1048576 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 2 ^ 40 := by
      have he' := he
      simp only [encode] at he'
      rcases ix with _ | (_ | _) <;> simp only [ldStImmEnc] at he'
      · exact uoff_bounds _ (by decide) _ (Proofs.LdrNarrow.uoff_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrNarrow.strb_needed src base c ix p e hb (fun _ => sameReg_sp base src hb) he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrRegN.strb_reg_needed src base er p e hb he)
    · decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb

theorem cpn_ldrh [Labels] (dst : RegOrZr .W32) (a : AddrExpr)
    (hsp : Instr.spBase ⟨.W32, .LDRH dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .LDRH dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .LDRH dst a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | er⟩
  · have hb := base_sp_of base hsp
    have hbd : -1048576 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 2 ^ 40 := by
      have he' := he
      simp only [encode] at he'
      rcases ix with _ | (_ | _) <;> simp only [ldStImmEnc] at he'
      · exact uoff_bounds _ (by decide) _ (Proofs.LdrNarrow.uoff_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrNarrow.ldrh_needed dst base c ix p e hb (fun _ => sameReg_sp base dst hb) he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrRegN.ldrh_reg_needed dst base er p e hb he)
    · decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb

theorem cpn_strh [Labels] (src : RegOrZr .W32) (a : AddrExpr)
    (hsp : Instr.spBase ⟨.W32, .STRH src a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .STRH src a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .STRH src a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | er⟩
  · have hb := base_sp_of base hsp
    have hbd : -1048576 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 2 ^ 40 := by
      have he' := he
      simp only [encode] at he'
      rcases ix with _ | (_ | _) <;> simp only [ldStImmEnc] at he'
      · exact uoff_bounds _ (by decide) _ (Proofs.LdrNarrow.uoff_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrNarrow.strh_needed src base c ix p e hb (fun _ => sameReg_sp base src hb) he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrRegN.strh_reg_needed src base er p e hb he)
    · decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb

theorem cpn_ldrsb [Labels] {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr)
    (hsp : Instr.spBase ⟨w, .LDRSB dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDRSB dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .LDRSB dst a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | er⟩
  · have hb := base_sp_of base hsp
    have hbd : -1048576 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 2 ^ 40 := by
      have he' := he
      simp only [encode] at he'
      rcases ix with _ | (_ | _) <;> simp only [ldStImmEnc] at he'
      · exact uoff_bounds _ (by decide) _ (Proofs.LdrNarrow.uoff_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrNarrow.ldrsb_needed dst base c ix p e hb (fun _ => sameReg_sp base dst hb) he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrRegN.ldrsb_reg_needed dst base er p e hb he)
    · decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb

theorem cpn_ldrsh [Labels] {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr)
    (hsp : Instr.spBase ⟨w, .LDRSH dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDRSH dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .LDRSH dst a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | er⟩
  · have hb := base_sp_of base hsp
    have hbd : -1048576 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 2 ^ 40 := by
      have he' := he
      simp only [encode] at he'
      rcases ix with _ | (_ | _) <;> simp only [ldStImmEnc] at he'
      · exact uoff_bounds _ (by decide) _ (Proofs.LdrNarrow.uoff_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrNarrow.ldrsh_needed dst base c ix p e hb (fun _ => sameReg_sp base dst hb) he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrRegN.ldrsh_reg_needed dst base er p e hb he)
    · decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb

theorem cpn_ldrsw [Labels] (dst : RegOrZr .W64) (a : AddrOrLit)
    (hsp : Instr.spBase ⟨.W64, .LDRSW dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .LDRSW dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W64, .LDRSW dst a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | er⟩ | l
  · have hb := base_sp_of base hsp
    have hbd : -1048576 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 2 ^ 40 := by
      have he' := he
      simp only [encode] at he'
      rcases ix with _ | (_ | _) <;> simp only [ldStImmEnc] at he'
      · exact uoff_bounds _ (by decide) _ (Proofs.LdrNarrow.uoff_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
      · exact simm9_bounds _ (Proofs.LdrNarrow.idx_mem he').1
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdrNarrow.ldrsw_needed dst base c ix p e hb (fun _ => sameReg_sp base dst hb) he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · have hb := base_sp_of base hsp
    refine completePre_needed_of _ hsp p e hp _ _ ?_ spRegs rfl ?_ ?_
      (Proofs.LdrRegN.ldrsw_reg_needed dst base er p e hb he)
    · decide
    · exact fun _ => rfl
    · exact missAddrReg_low base er hb
  · exact absurd hsp (by simp [Instr.spBase])

theorem cpn_ldur [Labels] {w : RegWidth} (dst : RegOrZr w) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨w, .LDUR dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDUR dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .LDUR dst a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.ldur_needed dst base c p e hb he)
  · cases w <;> decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_stur [Labels] {w : RegWidth} (src : RegOrZr w) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨w, .STUR src a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .STUR src a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .STUR src a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.stur_needed src base c p e hb he)
  · cases w <;> decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_ldurb [Labels] (dst : RegOrZr .W32) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨.W32, .LDURB dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .LDURB dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .LDURB dst a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.ldurb_needed dst base c p e hb he)
  · decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_ldurh [Labels] (dst : RegOrZr .W32) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨.W32, .LDURH dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .LDURH dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .LDURH dst a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.ldurh_needed dst base c p e hb he)
  · decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_ldursb [Labels] {w : RegWidth} (dst : RegOrZr w) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨w, .LDURSB dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDURSB dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .LDURSB dst a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.ldursb_needed dst base c p e hb he)
  · decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_ldursh [Labels] {w : RegWidth} (dst : RegOrZr w) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨w, .LDURSH dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDURSH dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .LDURSH dst a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.ldursh_needed dst base c p e hb he)
  · decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_ldursw [Labels] (dst : RegOrZr .W64) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨.W64, .LDURSW dst a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .LDURSW dst a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W64, .LDURSW dst a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.ldursw_needed dst base c p e hb he)
  · decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_sturb [Labels] (src : RegOrZr .W32) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨.W32, .STURB src a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .STURB src a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .STURB src a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.sturb_needed src base c p e hb he)
  · decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_sturh [Labels] (src : RegOrZr .W32) (a : UnscaledAddrExpr)
    (hsp : Instr.spBase ⟨.W32, .STURH src a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W32, .STURH src a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W32, .STURH src a⟩ p e := by
  obtain ⟨base, c⟩ := a
  have hb := base_sp_of base hsp
  have hbd := simm9_bounds _ (Proofs.LdUr.ur_mem (by simpa only [encode] using he)).1
  refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
    (Proofs.LdUr.sturh_needed src base c p e hb he)
  · decide
  · exact fun _ => rfl
  · exact missOff_low base _ hbd.1 hbd.2

theorem cpn_ldp [Labels] (w : RegWidth) (d1 d2 : RegOrZr w) (a : AddrExpr)
    (hs : Instr.inScope ⟨w, .LDP d1 d2 a⟩ = true) (hx : Instr.excluded ⟨w, .LDP d1 d2 a⟩ = false)
    (hsp : Instr.spBase ⟨w, .LDP d1 d2 a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .LDP d1 d2 a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .LDP d1 d2 a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hb := base_sp_of base hsp
    have key : sameZr d1 d2 = false ∧ (ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false)) := by
      clear he hsp
      rcases ix with _ | (_ | _) <;> simp_all [Instr.excluded, Instr.unpredictable, AddrExpr.wback]
    have hf := (Proofs.LdStPair.pair_mem (by rw [Proofs.LdStPair.encode_ldp] at he; exact he)).1
    have hbd := pair_bounds _ (by cases w <;> decide) _ hf
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdStPair.ldp_needed w d1 d2 base c ix p e hb key.1 key.2 he)
    · cases w <;> decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair,
      Instr.inScopeBarrier])

theorem cpn_ldpsw [Labels] (d1 d2 : RegOrZr .W64) (a : AddrExpr)
    (hs : Instr.inScope ⟨.W64, .LDPSW d1 d2 a⟩ = true) (hx : Instr.excluded ⟨.W64, .LDPSW d1 d2 a⟩ = false)
    (hsp : Instr.spBase ⟨.W64, .LDPSW d1 d2 a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .LDPSW d1 d2 a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨.W64, .LDPSW d1 d2 a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hb := base_sp_of base hsp
    have key : sameZr d1 d2 = false ∧ (ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false)) := by
      clear he hsp
      rcases ix with _ | (_ | _) <;> simp_all [Instr.excluded, Instr.unpredictable, AddrExpr.wback]
    have hf := (Proofs.LdStPair.pair_mem (by rw [Proofs.LdStPair.encode_ldpsw] at he; exact he)).1
    have hbd := pair_bounds _ (by decide) _ hf
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdStPair.ldpsw_needed d1 d2 base c ix p e hb key.1 key.2 he)
    · decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair,
      Instr.inScopeBarrier])

theorem cpn_stp [Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (a : AddrExpr)
    (hs : Instr.inScope ⟨w, .STP s1 s2 a⟩ = true) (hx : Instr.excluded ⟨w, .STP s1 s2 a⟩ = false)
    (hsp : Instr.spBase ⟨w, .STP s1 s2 a⟩ = true) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .STP s1 s2 a⟩ (·.interp! p)) (hp : p.upper = p.lower + 4) :
    CPNFor ⟨w, .STP s1 s2 a⟩ p e := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hb := base_sp_of base hsp
    have key : ix = none ∨ (sameReg base s1 = false ∧ sameReg base s2 = false) := by
      clear he hsp
      rcases ix with _ | (_ | _) <;> simp_all [Instr.excluded, Instr.unpredictable, AddrExpr.wback]
    have hf := (Proofs.LdStPair.pair_mem (by rw [Proofs.LdStPair.encode_stp] at he; exact he)).1
    have hbd := pair_bounds _ (by cases w <;> decide) _ hf
    refine completePre_needed_of _ hsp p e hp _ _ ?_ (Proofs.witRegs missV) rfl ?_ ?_
      (Proofs.LdStPair.stp_needed w s1 s2 base c ix p e hb key he)
    · cases w <;> decide
    · exact fun _ => rfl
    · rcases ix with _ | (_ | _) <;> first | exact missOff_low base _ hbd.1 hbd.2 | exact missV_low base
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair,
      Instr.inScopeBarrier])

/-- Completeness's per-instruction assumption is needed wherever it is made (`CompletePreNeeded`).
Where `CompletePre` can fail, the instruction is a load or store through SP (`Instr.spBase`; for
every other instruction `CompletePre` holds, `completePre_of_not_spBase`), and `completePre_needed_of`
gives the witness from each form's `SpNeeded`. -/
theorem completePre_needed : CompletePreNeeded := by
  rintro i hx _ p e he hp ⟨s0, σ0, -, hn⟩
  have hsp : i.spBase = true := by
    cases h : i.spBase
    · exact absurd (completePre_of_not_spBase i h s0 σ0) hn
    · rfl
  cases hs : i.inScope
  · simp [encode_eq_nil_of_not_inScope _ hs] at he
  show CPNFor i p e
  obtain ⟨w, op⟩ := i
  cases op
  case LDR => exact cpn_ldr _ _ _ hsp p e he hp
  case STR => exact cpn_str _ _ _ hsp p e he hp
  case LDRB => exact cpn_ldrb _ _ hsp p e he hp
  case STRB => exact cpn_strb _ _ hsp p e he hp
  case LDRH => exact cpn_ldrh _ _ hsp p e he hp
  case STRH => exact cpn_strh _ _ hsp p e he hp
  case LDRSB => exact cpn_ldrsb _ _ hsp p e he hp
  case LDRSH => exact cpn_ldrsh _ _ hsp p e he hp
  case LDRSW => exact cpn_ldrsw _ _ hsp p e he hp
  case LDUR => exact cpn_ldur _ _ hsp p e he hp
  case STUR => exact cpn_stur _ _ hsp p e he hp
  case LDURB => exact cpn_ldurb _ _ hsp p e he hp
  case LDURH => exact cpn_ldurh _ _ hsp p e he hp
  case LDURSB => exact cpn_ldursb _ _ hsp p e he hp
  case LDURSH => exact cpn_ldursh _ _ hsp p e he hp
  case LDURSW => exact cpn_ldursw _ _ hsp p e he hp
  case STURB => exact cpn_sturb _ _ hsp p e he hp
  case STURH => exact cpn_sturh _ _ hsp p e he hp
  case LDP => exact cpn_ldp _ _ _ _ hs hx hsp p e he hp
  case LDPSW => exact cpn_ldpsw _ _ _ hs hx hsp p e he hp
  case STP => exact cpn_stp _ _ _ _ hs hx hsp p e he hp
  all_goals exact absurd hsp (by simp [Instr.spBase])

end KrakenASL
