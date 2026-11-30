module

public import Kraken.ToBytes
public import LeanQbe.T.Amd64.Asm.Lower
public import LeanQbe.T.Amd64.Asm.LowerSound
public import LeanQbe.T.Amd64.Asm.Decode
import LeanQbe.T.Amd64.Asm.Roundtrip

/-!
# Encoding Length Bounds, Kernel `WfM0` Checkers & `emitText` Readback (`LayoutCheck`)

Supporting lemmas for `LeanQbe.T.Amd64.Asm.LayoutBridge`:
- `encodeResolved_length_bounds`: every `WfM0` instruction encodes to `1..15` machine bytes.
- `checkWfM0` / `checkWfM0_sound`: kernel-reducible boolean decision procedure for `WfM0`.
- `extract_emitText_item`: exact slice readback from `emitText lm` at `lm.items[j]`.
- `encodeWordBytes_eq_toBytes`: equivalence of assembler `.word` encoding with `Int.toBytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Asm

/-! ## 1. Encoding Length Bounds (`1..15` Bytes) -/

private theorem encodeMemAddr_length_le (reg3 : BitVec 3) (a : ResolvedMemAddr) :
    (encodeMemAddr reg3 a).length ≤ 6 := by
  have hdisp : ∀ d : ResolvedDisp, (dispBytes d).length ≤ 4 := by
    intro d; cases d <;> simp [dispBytes, u32LE]
  cases a with
  | baseDisp base disp =>
    dsimp only [encodeMemAddr]
    split <;> simp <;> have := hdisp disp <;> omega
  | sib _ _ _ disp =>
    dsimp only [encodeMemAddr]
    simp only [List.length_cons, List.length_nil, List.length_append]
    have := hdisp disp; omega
  | idxOnly _ _ d32 => simp [encodeMemAddr, u32LE]
  | ripRel d32 => simp [encodeMemAddr, u32LE]

private theorem encodeRm_length_le (reg3 : BitVec 3) (rm : ResolvedRm) :
    (encodeRm reg3 rm).length ≤ 6 := by
  cases rm with
  | reg _ => simp [encodeRm]
  | mem a => exact encodeMemAddr_length_le reg3 a

private theorem emitImmWidth_length_le (w : Width) (v : BitVec 32) :
    (emitImmWidth w v).length ≤ 4 := by
  cases w <;> simp [emitImmWidth, u16LE, u32LE]

private theorem emitLegacyPrefixes_length_le (h66 hF3 : Bool) (rex? : Option UInt8) :
    (emitLegacyPrefixes h66 hF3 rex?).length ≤ 3 := by
  cases h66 <;> cases hF3 <;> cases rex? <;> simp [emitLegacyPrefixes]

private theorem encodeNop_length_bounds (len : NopLen) :
    1 ≤ (encodeNop len).length ∧ (encodeNop len).length ≤ 12 := by
  cases len <;> decide

private theorem u32LE_length (v : BitVec 32) : (u32LE v).length = 4 := rfl
private theorem u64LE_length (v : BitVec 64) : (u64LE v).length = 8 := by
  simp only [u64LE, List.length_append, u32LE_length]

private theorem encodeLegacyBody_length_le (ri : ResolvedInstr) :
    (encodeLegacyBody ri).length ≤ 12 := by
  cases ri with
  | alu k w dst src =>
    cases src with
    | imm v =>
      dsimp only [encodeLegacyBody]
      split
      · split
        · simp only [List.length_cons, List.length_nil]; omega
        · have := encodeRm_length_le (encAluKind k) dst
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · split
        · have := encodeRm_length_le (encAluKind k) dst
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        · split
          · have := emitImmWidth_length_le w v
            simp only [List.length_cons, List.length_nil, List.length_append]; omega
          · have h1 := encodeRm_length_le (encAluKind k) dst
            have h2 := emitImmWidth_length_le w v
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
    | reg r =>
      dsimp only [encodeLegacyBody]
      have := encodeRm_length_le (regLo3 r) dst
      simp only [List.length_cons, List.length_nil, List.length_append]; omega
    | mem a =>
      cases dst with
      | reg d =>
        dsimp only [encodeLegacyBody]
        have := encodeMemAddr_length_le (regLo3 d) a
        simp only [List.length_cons, List.length_nil, List.length_append]; omega
      | mem _ => dsimp only [encodeLegacyBody]; simp only [List.length_nil]; omega
  | unary k w dst =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le (encUnaryKind k) dst
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | incDec k w dst =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le (encIncDecKind k) dst
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | shift k w dst cnt =>
    cases cnt with
    | cl =>
      dsimp only [encodeLegacyBody]
      have := encodeRm_length_le (encShiftKind k) dst
      simp only [List.length_cons, List.length_nil, List.length_append]; omega
    | imm8 c =>
      dsimp only [encodeLegacyBody]
      split <;> (have := encodeRm_length_le (encShiftKind k) dst
                 simp only [List.length_cons, List.length_nil, List.length_append]; omega)
  | doubleShift k w dst src cnt =>
    cases cnt <;> (
      dsimp only [encodeLegacyBody]
      have := encodeRm_length_le (regLo3 src) dst
      simp only [List.length_cons, List.length_nil, List.length_append]; omega)
  | bitcnt k w dst src =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le (regLo3 dst) src
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | adcCarry k w dst src =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le (regLo3 dst) src
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | mov w dst src =>
    cases src with
    | imm v =>
      cases dst with
      | reg r =>
        dsimp only [encodeLegacyBody]
        split
        · have := encodeRm_length_le 0#3 (.reg r)
          simp only [List.length_append, List.length_cons, List.length_nil, u32LE_length] at *
          omega
        · have := emitImmWidth_length_le w v
          simp only [List.length_cons, List.length_nil, List.length_append]; omega
      | mem a =>
        dsimp only [encodeLegacyBody]
        have h1 := encodeMemAddr_length_le 0#3 a
        have h2 := emitImmWidth_length_le w v
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    | reg r =>
      dsimp only [encodeLegacyBody]
      have := encodeRm_length_le (regLo3 r) dst
      simp only [List.length_cons, List.length_nil, List.length_append]; omega
    | mem a =>
      cases dst with
      | reg d =>
        dsimp only [encodeLegacyBody]
        have := encodeMemAddr_length_le (regLo3 d) a
        simp only [List.length_cons, List.length_nil, List.length_append]; omega
      | mem _ => dsimp only [encodeLegacyBody]; simp only [List.length_nil]; omega
  | movAbs dst imm =>
    dsimp only [encodeLegacyBody]
    simp only [List.length_append, List.length_cons, List.length_nil, u64LE_length]; omega
  | movsx _ wSrc dst src =>
    cases wSrc <;> (
      dsimp only [encodeLegacyBody]
      have := encodeRm_length_le (regLo3 dst) src
      simp only [List.length_cons, List.length_nil, List.length_append]; omega)
  | movzx _ wSrc dst src =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le (regLo3 dst) src
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | setcc cc dst =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le 0#3 dst
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | cmovcc w cc dst src =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le (regLo3 dst) src
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | lea w dst src =>
    dsimp only [encodeLegacyBody]
    have := encodeMemAddr_length_le (regLo3 dst) src
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | test w a b =>
    cases b with
    | imm v =>
      dsimp only [encodeLegacyBody]
      split
      · have := emitImmWidth_length_le w v
        simp only [List.length_cons, List.length_nil, List.length_append]; omega
      · have h1 := encodeRm_length_le 0#3 a
        have h2 := emitImmWidth_length_le w v
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    | reg r =>
      dsimp only [encodeLegacyBody]
      have := encodeRm_length_le (regLo3 r) a
      simp only [List.length_cons, List.length_nil, List.length_append]; omega
    | mem _ => dsimp only [encodeLegacyBody]; simp only [List.length_nil]; omega
  | imul2 w dst src =>
    cases src with
    | imm v =>
      dsimp only [encodeLegacyBody]
      split
      · have := encodeRm_length_le (regLo3 dst) (.reg dst)
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have h1 := encodeRm_length_le (regLo3 dst) (.reg dst)
        have h2 := emitImmWidth_length_le w v
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    | reg r =>
      dsimp only [encodeLegacyBody]
      have := encodeRm_length_le (regLo3 dst) (.reg r)
      simp only [List.length_cons, List.length_nil, List.length_append]; omega
    | mem a =>
      dsimp only [encodeLegacyBody]
      have := encodeMemAddr_length_le (regLo3 dst) a
      simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | bswap _ _ => dsimp only [encodeLegacyBody]; simp only [List.length_cons, List.length_nil]; omega
  | jcc8 _ _ => dsimp only [encodeLegacyBody]; simp only [List.length_cons, List.length_nil]; omega
  | jcc32 _ _ =>
    dsimp only [encodeLegacyBody]
    simp only [List.length_append, List.length_cons, List.length_nil, u32LE_length]; omega
  | jmp8 _ => dsimp only [encodeLegacyBody]; simp only [List.length_cons, List.length_nil]; omega
  | jmp32 _ =>
    dsimp only [encodeLegacyBody]
    simp only [List.length_append, List.length_cons, List.length_nil, u32LE_length]; omega
  | jmpInd tgt =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le 4#3 tgt
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | call32 _ =>
    dsimp only [encodeLegacyBody]
    simp only [List.length_append, List.length_cons, List.length_nil, u32LE_length]; omega
  | callInd tgt =>
    dsimp only [encodeLegacyBody]
    have := encodeRm_length_le 2#3 tgt
    simp only [List.length_cons, List.length_nil, List.length_append]; omega
  | push _ | pop _ =>
    dsimp only [encodeLegacyBody]; simp only [List.length_cons, List.length_nil]; omega
  | ret => dsimp only [encodeLegacyBody]; simp only [List.length_cons, List.length_nil]; omega
  | bmi2Shift _ _ _ _ _ => dsimp only [encodeLegacyBody]; simp only [List.length_nil]; omega
  | rorx _ _ _ _ => dsimp only [encodeLegacyBody]; simp only [List.length_nil]; omega
  | mulx _ _ _ _ => dsimp only [encodeLegacyBody]; simp only [List.length_nil]; omega
  | nop _ => dsimp only [encodeLegacyBody]; simp only [List.length_nil]; omega

private theorem encodeResolved_length_le_legacy (ri : ResolvedInstr)
    (h : encodeResolved ri =
      emitLegacyPrefixes (has66 ri) (hasF3 ri) (expectedRex? ri) ++ encodeLegacyBody ri) :
    (encodeResolved ri).length ≤ 15 := by
  rw [h, List.length_append]
  have h1 := emitLegacyPrefixes_length_le (has66 ri) (hasF3 ri) (expectedRex? ri)
  have h2 := encodeLegacyBody_length_le ri
  omega

/-- Every well-formed `ResolvedInstr` encodes to `1..15` machine bytes. -/
public theorem encodeResolved_length_bounds (ri : ResolvedInstr) (hwf : WfM0 ri) :
    1 ≤ (encodeResolved ri).length ∧ (encodeResolved ri).length ≤ 15 := by
  refine ⟨?_, ?_⟩
  · have hdec := decode_encode_eq_some ri hwf []
    cases henc : encodeResolved ri with
    | nil => simp [henc, decode, decodeNop, parsePrefixes, decodeLegacyBody] at hdec
    | cons _ _ => simp
  · cases ri with
    | nop len =>
      simp only [encodeResolved]
      exact Nat.le_trans (encodeNop_length_bounds len).2 (by decide)
    | bmi2Shift _ _ dst src1 _ =>
      simp only [encodeResolved, encodeVex3, List.length_append, List.length_cons,
        List.length_nil]
      have := encodeRm_length_le (regLo3 dst) src1; omega
    | rorx _ dst src _ =>
      simp only [encodeResolved, encodeVex3, List.length_append, List.length_cons,
        List.length_nil]
      have := encodeRm_length_le (regLo3 dst) src; omega
    | mulx _ hi _ src =>
      simp only [encodeResolved, encodeVex3, List.length_append, List.length_cons,
        List.length_nil]
      have := encodeRm_length_le (regLo3 hi) src; omega
    | _ => exact encodeResolved_length_le_legacy _ rfl

/-! ## 2. Kernel-Reducible `WfM0` Checkers -/

private theorem reg64_beq_iff (a b : Reg64) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem reg64_bne_iff (a b : Reg64) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem width_beq_iff (a b : Width) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem width_bne_iff (a b : Width) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

@[expose] public def resolvedDispIsNone : ResolvedDisp → Bool
  | .none => true
  | _ => false

private theorem resolvedDispIsNone_eq_false_iff (d : ResolvedDisp) :
    resolvedDispIsNone d = false ↔ d ≠ .none := by
  cases d <;> simp [resolvedDispIsNone]

/-- Decidable check mirroring `WfMemAddr` for kernel literal validation. -/
@[expose] public def checkWfMemAddr : ResolvedMemAddr → Bool
  | .baseDisp base disp => !resolvedDispIsNone disp || (base != .rbp && base != .r13)
  | .sib base idx _ disp =>
    idx != .rsp && (!resolvedDispIsNone disp || (base != .rbp && base != .r13))
  | .idxOnly idx _ _ => idx != .rsp
  | .ripRel _ => true

private theorem checkWfMemAddr_sound {a : ResolvedMemAddr} (h : checkWfMemAddr a = true) :
    WfMemAddr a := by
  cases a with
  | baseDisp base disp =>
    dsimp only [WfMemAddr]
    simp only [checkWfMemAddr, Bool.or_eq_true, Bool.not_eq_true',
      resolvedDispIsNone_eq_false_iff, Bool.and_eq_true, reg64_bne_iff] at h
    cases disp with
    | none =>
      rcases h with hne | hpair
      · exact absurd rfl hne
      · exact hpair
    | disp8 _ | disp32 _ => trivial
  | sib base idx _ disp =>
    dsimp only [WfMemAddr]
    simp only [checkWfMemAddr, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      reg64_bne_iff, resolvedDispIsNone_eq_false_iff] at h
    refine ⟨h.1, fun hd => ?_⟩
    subst hd
    rcases h.2 with hne | ⟨hb1, hb2⟩
    · exact absurd rfl hne
    · exact ⟨hb1, hb2⟩
  | idxOnly idx _ _ =>
    dsimp only [WfMemAddr]
    simpa [checkWfMemAddr, reg64_bne_iff] using h
  | ripRel _ => trivial

/-- Decidable check mirroring `WfRm`. -/
@[expose] public def checkWfRm : ResolvedRm → Bool
  | .reg _ => true
  | .mem a => checkWfMemAddr a

private theorem checkWfRm_sound {rm : ResolvedRm} (h : checkWfRm rm = true) : WfRm rm := by
  cases rm with
  | reg _ => trivial
  | mem a => exact checkWfMemAddr_sound h

/-- Decidable check mirroring `WfOperand`. -/
@[expose] public def checkWfOperand (w : Width) : ResolvedOperand → Bool
  | .reg _ => true
  | .mem a => checkWfMemAddr a
  | .imm v => (w != .W8 || v.toNat < 256) && (w != .W16 || v.toNat < 65536)

private theorem checkWfOperand_sound {w : Width} {opd : ResolvedOperand}
    (h : checkWfOperand w opd = true) : WfOperand w opd := by
  cases opd with
  | reg _ => trivial
  | mem a => exact checkWfMemAddr_sound h
  | imm v =>
    simp only [checkWfOperand, Bool.and_eq_true, Bool.or_eq_true, width_bne_iff,
      decide_eq_true_eq] at h
    refine ⟨fun h8 => ?_, fun h16 => ?_⟩
    · rcases h.1 with hne | hlt; exact absurd h8 hne; exact hlt
    · rcases h.2 with hne | hlt; exact absurd h16 hne; exact hlt

/-- Decidable boolean checker for `WfM0`. -/
@[expose] public def checkWfM0 : ResolvedInstr → Bool
  | .alu _ w dst src => checkWfRm dst && checkWfOperand w src && (!dst.isMem || !src.isMem)
  | .unary _ _ dst | .incDec _ _ dst | .shift _ _ dst _ => checkWfRm dst
  | .doubleShift _ w dst _ _ => w != .W8 && checkWfRm dst
  | .bmi2Shift _ w _ src1 _ => (w == .W32 || w == .W64) && checkWfRm src1
  | .bitcnt _ w _ src => w != .W8 && checkWfRm src
  | .adcCarry _ w _ src => (w == .W32 || w == .W64) && checkWfRm src
  | .mov w dst src => checkWfRm dst && checkWfOperand w src && (!dst.isMem || !src.isMem)
  | .movAbs _ imm => !fitsImm32 imm
  | .movsx wDst wSrc _ src =>
    ((wSrc == .W8 && wDst != .W8) ||
     (wSrc == .W16 && (wDst == .W32 || wDst == .W64)) ||
     (wSrc == .W32 && wDst == .W64)) && checkWfRm src
  | .movzx wDst wSrc _ src =>
    ((wSrc == .W8 && wDst != .W8) ||
     (wSrc == .W16 && (wDst == .W32 || wDst == .W64))) && checkWfRm src
  | .setcc _ dst => checkWfRm dst
  | .cmovcc w _ _ src => w != .W8 && checkWfRm src
  | .lea w _ src => w != .W8 && checkWfMemAddr src
  | .test w a b => checkWfRm a && checkWfOperand w b && !b.isMem
  | .imul2 w _ src => w != .W8 && checkWfOperand w src
  | .bswap w _ => w == .W32 || w == .W64
  | .rorx w _ src _ => (w == .W32 || w == .W64) && checkWfRm src
  | .mulx w _ _ src => (w == .W32 || w == .W64) && checkWfRm src
  | .jmpInd target | .callInd target => checkWfRm target
  | .push _ | .pop _
  | .jcc8 .. | .jcc32 .. | .jmp8 .. | .jmp32 .. | .call32 .. | .ret | .nop .. => true

public theorem checkWfM0_sound {ri : ResolvedInstr} (h : checkWfM0 ri = true) : WfM0 ri := by
  cases ri with
  | alu _ w dst src =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨checkWfRm_sound h.1.1, checkWfOperand_sound h.1.2, fun hm => ?_⟩
    rcases h.2 with h1 | h2
    · rw [hm] at h1; cases h1
    · exact h2
  | unary _ _ dst | incDec _ _ dst | shift _ _ dst _ =>
    exact checkWfRm_sound h
  | doubleShift _ w dst _ _ =>
    simp only [checkWfM0, Bool.and_eq_true, width_bne_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | bmi2Shift _ w _ src1 _ =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, width_beq_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | bitcnt _ w _ src =>
    simp only [checkWfM0, Bool.and_eq_true, width_bne_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | adcCarry _ w _ src =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, width_beq_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | mov w dst src =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine ⟨checkWfRm_sound h.1.1, checkWfOperand_sound h.1.2, fun hm => ?_⟩
    rcases h.2 with h1 | h2
    · rw [hm] at h1; cases h1
    · exact h2
  | movAbs _ imm =>
    dsimp only [WfM0]
    simpa [checkWfM0] using h
  | movsx wDst wSrc _ src =>
    dsimp only [WfM0]
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, width_beq_iff, width_bne_iff] at h
    rcases h with ⟨hpair, hsrc⟩
    refine ⟨?_, checkWfRm_sound hsrc⟩
    rcases hpair with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  | movzx wDst wSrc _ src =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, width_beq_iff, width_bne_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | setcc _ dst => exact checkWfRm_sound h
  | cmovcc w _ _ src =>
    simp only [checkWfM0, Bool.and_eq_true, width_bne_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | lea w _ src =>
    simp only [checkWfM0, Bool.and_eq_true, width_bne_iff] at h
    exact ⟨h.1, checkWfMemAddr_sound h.2⟩
  | test w a b =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨checkWfRm_sound h.1.1, checkWfOperand_sound h.1.2, h.2⟩
  | imul2 w _ src =>
    simp only [checkWfM0, Bool.and_eq_true, width_bne_iff] at h
    exact ⟨h.1, checkWfOperand_sound h.2⟩
  | bswap w _ =>
    dsimp only [WfM0]
    simpa [checkWfM0, Bool.or_eq_true, width_beq_iff] using h
  | rorx w _ src _ =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, width_beq_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | mulx w _ _ src =>
    simp only [checkWfM0, Bool.and_eq_true, Bool.or_eq_true, width_beq_iff] at h
    exact ⟨h.1, checkWfRm_sound h.2⟩
  | jmpInd target | callInd target => exact checkWfRm_sound h
  | push _ | pop _
  | jcc8 _ _ | jcc32 _ _ | jmp8 _ | jmp32 _ | call32 _ | ret | nop _ => trivial

/-! ## 3. `emitText` Slice Readback & `.word` Equivalence -/

public theorem byteArray_toList_extract (bs : ByteArray) (lo hi : Nat) :
    (bs.extract lo hi).data.toList = (bs.data.toList.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · have h1 : (bs.extract lo hi).data.toList.length = (bs.extract lo hi).size :=
      Array.length_toList
    have h2 : bs.data.toList.length = bs.size := Array.length_toList
    rw [h1, ByteArray.size_extract, List.length_take, List.length_drop, h2]
    omega
  · intro i h1 _
    have h1' : i < (bs.extract lo hi).size := by
      change i < (bs.extract lo hi).data.size
      rwa [← Array.length_toList]
    have hget := ByteArray.getElem_extract h1'
    change (bs.extract lo hi)[i] = ((bs.data.toList.drop lo).take (hi - lo))[i]
    rw [hget, List.getElem_take, List.getElem_drop]
    rfl

public theorem emitText_toList (lm : LoweredModule) :
    (emitText lm).data.toList = lm.items.flatMap LoweredItem.bytes := by
  have h : ∀ (items : List LoweredItem) (buf : ByteArray),
      (emitItems items buf).data.toList = buf.data.toList ++ items.flatMap LoweredItem.bytes := by
    intro items
    induction items with
    | nil => intro buf; simp [emitItems]
    | cons it rest ih =>
      intro buf
      simp only [emitItems, List.flatMap_cons]
      rw [ih]
      have hpush : ∀ (bs : List UInt8) (b : ByteArray),
          (pushBytes b bs).data.toList = b.data.toList ++ bs := by
        intro bs
        induction bs with
        | nil => intro b; simp [pushBytes]
        | cons x xs ihx =>
          intro b
          simp only [pushBytes, List.foldl_cons]
          change (pushBytes (b.push x) xs).data.toList = b.data.toList ++ (x :: xs)
          rw [ihx, show (b.push x).data.toList = b.data.toList ++ [x] by
            simp only [ByteArray.push, Array.toList_push],
            List.append_assoc, List.singleton_append]
      rw [hpush, List.append_assoc]
  unfold emitText
  rw [h]
  have hempty : ByteArray.empty.data.toList = [] := rfl
  rw [hempty, List.nil_append]

private theorem drop_flatMap_bytes_at :
    ∀ (items : List LoweredItem) (j : Nat) (hj : j < items.length),
      (items.flatMap LoweredItem.bytes).drop ((items.take j).map LoweredItem.byteLen).sum =
        items[j].bytes ++ (items.drop (j + 1)).flatMap LoweredItem.bytes
  | [], _, hj => by contradiction
  | it :: rest, 0, _ => by simp [List.flatMap_cons, List.drop_zero]
  | it :: rest, k + 1, hk => by
    have hbl : it.byteLen = it.bytes.length := by cases it <;> rfl
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.getElem_cons_succ, List.drop_succ_cons, hbl]
    rw [List.drop_append]
    have hlen : (it.bytes.length + ((rest.take k).map LoweredItem.byteLen).sum) -
        it.bytes.length = ((rest.take k).map LoweredItem.byteLen).sum := by omega
    have hdrop0 : it.bytes.drop (it.bytes.length +
        ((rest.take k).map LoweredItem.byteLen).sum) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hdrop0, List.nil_append, hlen]
    exact drop_flatMap_bytes_at rest k (Nat.lt_of_succ_lt_succ hk)

public theorem extract_emitText_item (lm : LoweredModule) (hwf : LoweredModuleWf lm)
    (j : Nat) (hj : j < lm.items.length) :
    ((emitText lm).extract lm.items[j].offset
      (lm.items[j].offset + lm.items[j].byteLen)).data.toList = lm.items[j].bytes := by
  rw [byteArray_toList_extract, emitText_toList]
  have hoff := (hwf.2.1 j hj).1
  rw [hoff, Nat.add_sub_cancel_left, drop_flatMap_bytes_at lm.items j hj]
  have hlen : lm.items[j].byteLen = lm.items[j].bytes.length := by cases lm.items[j] <;> rfl
  rw [hlen, List.take_left]

private theorem int_emod_mul_right_eq_self (a b c : Int) :
    (a % (b * c)) % b = a % b := by
  have h := Int.mul_ediv_add_emod a (b * c)
  have h1 : a = a % (b * c) + b * (c * (a / (b * c))) := by
    calc a = (b * c) * (a / (b * c)) + a % (b * c) := h.symm
      _ = a % (b * c) + b * (c * (a / (b * c))) := by rw [Int.add_comm, Int.mul_assoc]
  have h2 : (a % (b * c) + b * (c * (a / (b * c)))) % b = (a % (b * c)) % b :=
    Int.add_mul_emod_self_left _ _ _
  calc (a % (b * c)) % b = (a % (b * c) + b * (c * (a / (b * c)))) % b := h2.symm
    _ = a % b := by rw [← h1]

public theorem encodeWordBytes_eq_toBytes {n : Nat} {e : ConstExpr} {bs : List UInt8}
    (h : encodeWordBytes n e = .ok bs) :
    ∃ v : Int, evalConstInt e = .ok v ∧ bs = Int.toBytes n v := by
  unfold encodeWordBytes at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · next hn =>
    cases hev : evalConstInt e with
    | error _ => rw [hev] at h; cases h
    | ok v =>
      rw [hev] at h; simp only [Except.ok.injEq] at h; subst h
      refine ⟨v, rfl, ?_⟩
      apply List.ext_getElem
      · simp [Int.toBytes_length, List.length_map, List.length_range]
      · intro k hk1 _
        simp only [List.length_map, List.length_range] at hk1
        simp only [List.getElem_map, List.getElem_range]
        have hget : ∀ (m : Nat) (x : Int) (idx : Nat) (hidx : idx < m),
            (Int.toBytes m x)[idx]'(by rw [Int.toBytes_length]; exact hidx) =
              ((x / (256 : Int) ^ idx) % 256).toNat.toUInt8 := by
          intro m
          induction m with
          | zero => intro _ _ h0; omega
          | succ m ihm =>
            intro x idx hidx
            cases idx with
            | zero => simp [Int.toBytes, Int.take]
            | succ idx' =>
              simp only [Int.toBytes, List.getElem_cons_succ]
              rw [ihm (x / 256) idx' (Nat.lt_of_succ_lt_succ hidx)]
              have hdiv : x / 256 / (256 : Int) ^ idx' = x / (256 : Int) ^ (idx' + 1) := by
                have hneg : ¬ ((256 : Int) < 0) := by decide
                rw [Int.ediv_ediv]
                simp [hneg, Int.pow_succ, Int.mul_comm]
              rw [hdiv]
        rw [hget n v k hk1]
        have hpow : ∀ m : Nat, (256 : Int) ^ m = (2 : Int) ^ (8 * m) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [Int.pow_succ, ihm, show 8 * (m + 1) = 8 * m + 8 by omega, Int.pow_add]
            rfl
        have hbv : (BitVec.ofInt (n * 8) v).toNat = (v % (2 : Int) ^ (n * 8)).toNat := by
          simp [BitVec.ofInt, Int.toNat]
        rw [hbv, Nat.shiftRight_eq_div_pow, show (0xff : Nat) = 2 ^ 8 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 8 : Nat) = 256 from rfl]
        congr 1
        have hk_le : 8 * (k + 1) ≤ n * 8 := by omega
        have hpow_mul : (2 : Int) ^ (n * 8) =
            (2 : Int) ^ (8 * k) * (2 : Int) ^ (n * 8 - 8 * k) := by
          rw [← Int.pow_add]; congr 1; omega
        have h256_div : (2 : Int) ^ (n * 8 - 8 * k) = 256 * (2 : Int) ^ (n * 8 - 8 * (k + 1)) := by
          have : n * 8 - 8 * k = 8 + (n * 8 - 8 * (k + 1)) := by omega
          rw [this, Int.pow_add]; rfl
        have h1 : (v % (2 : Int) ^ (n * 8)).toNat / 2 ^ (8 * k) % 256 =
            (((v % (2 : Int) ^ (n * 8)) / (2 : Int) ^ (8 * k)) % 256).toNat := by
          have hpos : (0 : Int) < (2 : Int) ^ (n * 8) := Int.pow_pos (by decide)
          have hnn : 0 ≤ v % (2 : Int) ^ (n * 8) := Int.emod_nonneg _ (Int.ne_of_gt hpos)
          have hq : ((v % (2 : Int) ^ (n * 8)).toNat : Int) = v % (2 : Int) ^ (n * 8) :=
            Int.toNat_of_nonneg hnn
          have hcast : ((2 ^ (8 * k) : Nat) : Int) = (2 : Int) ^ (8 * k) := by simp
          rw [← hq, ← hcast, show (256 : Int) = ((256 : Nat) : Int) from rfl,
            ← Int.natCast_ediv, ← Int.natCast_emod]
          rfl
        rw [h1, hpow k]
        have h2 : (v % ((2 : Int) ^ (8 * k) * (2 : Int) ^ (n * 8 - 8 * k))) / (2 : Int) ^ (8 * k) =
            (v / (2 : Int) ^ (8 * k)) % (2 : Int) ^ (n * 8 - 8 * k) := by
          let a : Int := (2 : Int) ^ (8 * k)
          let b : Int := (2 : Int) ^ (n * 8 - 8 * k)
          have ha : 0 < a := Int.pow_pos (by decide)
          have hb : 0 < b := Int.pow_pos (by decide)
          have hab : 0 < a * b := Int.mul_pos ha hb
          have hdiv_r : 0 ≤ (v % (a * b)) / a ∧ (v % (a * b)) / a < b := by
            have hr0 := Int.emod_nonneg v (Int.ne_of_gt hab)
            have hr1 : v % (a * b) < b * a := by
              rw [Int.mul_comm b a]
              exact Int.emod_lt_of_pos v hab
            exact ⟨Int.ediv_nonneg hr0 (Int.le_of_lt ha), Int.ediv_lt_of_lt_mul ha hr1⟩
          have hv_eq : v = a * (b * (v / (a * b))) + v % (a * b) := by
            calc v = (a * b) * (v / (a * b)) + v % (a * b) := (Int.mul_ediv_add_emod v (a * b)).symm
              _ = a * (b * (v / (a * b))) + v % (a * b) := by rw [Int.mul_assoc]
          have hv_div : v / a = b * (v / (a * b)) + (v % (a * b)) / a := by
            conv => lhs; rw [hv_eq]
            rw [Int.add_comm (a * _), Int.add_mul_ediv_left _ _ (Int.ne_of_gt ha), Int.add_comm]
          rw [hv_div, Int.add_comm (b * (v / (a * b))), Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt hdiv_r.1 hdiv_r.2]
        rw [← hpow_mul] at h2
        rw [h2, h256_div, int_emod_mul_right_eq_self]

/-! ## 4. Non-Label Indexing & Linear Layout Checkers -/

/-- True iff a directive emits a `LoweredItem` (everything except `.label`). -/
@[expose] public def isNonLabelDir : _root_.Directive → Bool
  | .label _ => false
  | _ => true

/-- Count non-label directives in a prefix of a program. -/
@[expose] public def countNonLabelDirs : List _root_.Directive → Nat
  | [] => 0
  | d :: ds => (if isNonLabelDir d then 1 else 0) + countNonLabelDirs ds

public theorem countNonLabelDirs_take_succ (prog : List _root_.Directive) {i : Nat}
    (hi : i < prog.length) :
    countNonLabelDirs (prog.take (i + 1)) =
      countNonLabelDirs (prog.take i) + (if isNonLabelDir prog[i] then 1 else 0) := by
  induction prog generalizing i with
  | nil => contradiction
  | cons d ds ih =>
    cases i with
    | zero => simp [countNonLabelDirs]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [List.take_succ_cons, countNonLabelDirs, List.getElem_cons_succ]
      rw [ih (Nat.lt_of_succ_lt_succ hi)]
      omega

/-- Check structural alignment between `prog : Program` and `items : List LoweredItem`
starting at byte offset `curPc`. -/
@[expose] public def progItemsAligned :
    List _root_.Directive → List LoweredItem → Nat → Bool
  | [], [], _ => true
  | .label _ :: rest, items, curPc => progItemsAligned rest items curPc
  | .byteArray bs :: rest, .data off dbs :: itemsRest, curPc =>
    (off == curPc) && (dbs == bs.data.toList) &&
      progItemsAligned rest itemsRest (curPc + dbs.length)
  | .word n e :: rest, .data off dbs :: itemsRest, curPc =>
    (off == curPc) && (dbs.length == n) &&
      (match encodeWordBytes n e with | .ok dbs' => dbs == dbs' | .error _ => false) &&
      progItemsAligned rest itemsRest (curPc + dbs.length)
  | .instr _ :: rest, .insn li :: itemsRest, curPc =>
    (li.offset == curPc) && li.reloc?.isNone &&
      (let len := (encodeResolved li.resolved).length
       Nat.ble 1 len && Nat.ble len 15) &&
      progItemsAligned rest itemsRest (curPc + (encodeResolved li.resolved).length)
  | _, _, _ => false

/-- Check `LoweredItem` well-formedness (`offset`, `WfM0`, `reloc? = none`) linearly. -/
@[expose] public def checkItemsWf : List LoweredItem → Nat → Bool
  | [], _ => true
  | .insn li :: rest, curPc =>
    (li.offset == curPc) && checkWfM0 li.resolved && li.reloc?.isNone &&
      checkItemsWf rest (curPc + (encodeResolved li.resolved).length)
  | .data off bs :: rest, curPc =>
    (off == curPc) && checkItemsWf rest (curPc + bs.length)

public theorem checkItemsWf_spec :
    ∀ (items : List LoweredItem) (curPc : Nat),
      checkItemsWf items curPc = true →
      ∀ (i : Nat) (hi : i < items.length),
        items[i].offset = curPc + ((items.take i).map LoweredItem.byteLen).sum ∧
        LoweredItemWf items[i]
  | [], _, _, _, hi => by contradiction
  | it :: rest, curPc, h, i, hi => by
    cases it with
    | insn li =>
      simp only [checkItemsWf, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      rcases h with ⟨⟨⟨hoff, hwf⟩, hrel⟩, hrest⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
        exact ⟨hoff, checkWfM0_sound hwf, fun r hr => by rw [hrel] at hr; cases hr⟩
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
        have ih := checkItemsWf_spec rest (curPc + (encodeResolved li.resolved).length) hrest k hk
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
          LoweredItem.byteLen]
        exact ⟨by rw [ih.1]; omega, ih.2⟩
    | data off bs =>
      simp only [checkItemsWf, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨hoff, hrest⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
        exact ⟨hoff, trivial⟩
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
        have ih := checkItemsWf_spec rest (curPc + bs.length) hrest k hk
        simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
          LoweredItem.byteLen]
        exact ⟨by rw [ih.1]; omega, ih.2⟩

/-- Collect `(label, offset)` pairs by walking `prog` alongside `items`. -/
@[expose] public def progLabelOffsets :
    List _root_.Directive → List LoweredItem → Nat → List (String × Nat)
  | [], _, _ => []
  | .label l :: rest, items, curPc => (l, curPc) :: progLabelOffsets rest items curPc
  | _ :: rest, it :: itemsRest, curPc => progLabelOffsets rest itemsRest (curPc + it.byteLen)
  | _ :: _, [], _ => []

/-- Direct byte offset of the `i`-th directive in `prog` from `lm.items`. -/
@[expose] public def progByteOffset (prog : _root_.Program) (lm : LoweredModule) (i : Nat) :
    Nat :=
  ((lm.items.take (countNonLabelDirs (prog.take i))).map LoweredItem.byteLen).sum

public theorem progItemsAligned_spec :
    ∀ (prog : List _root_.Directive) (items : List LoweredItem) (curPc : Nat),
      progItemsAligned prog items curPc = true →
      items.length = countNonLabelDirs prog ∧
      (∀ (i : Nat) (hi : i < prog.length),
        let j := countNonLabelDirs (prog.take i)
        match prog[i] with
        | .label _ => True
        | .byteArray bs =>
          ∃ off, items[j]? = some (.data off bs.data.toList) ∧
            off = curPc + ((items.take j).map LoweredItem.byteLen).sum
        | .word n e =>
          ∃ off dbs, items[j]? = some (.data off dbs) ∧
            dbs.length = n ∧ encodeWordBytes n e = .ok dbs ∧
            off = curPc + ((items.take j).map LoweredItem.byteLen).sum
        | .instr _ =>
          ∃ li, items[j]? = some (.insn li) ∧
            li.offset = curPc + ((items.take j).map LoweredItem.byteLen).sum ∧
            li.reloc? = none ∧
            1 ≤ (encodeResolved li.resolved).length ∧
            (encodeResolved li.resolved).length ≤ 15) := by
  intro prog
  induction prog with
  | nil =>
    intro items curPc h
    cases items with
    | nil => exact ⟨rfl, fun i hi => by contradiction⟩
    | cons _ _ => simp [progItemsAligned] at h
  | cons d rest ih =>
    intro items curPc h
    cases d with
    | label l =>
      dsimp only [progItemsAligned] at h
      have ih' := ih items curPc h
      refine ⟨by simpa [countNonLabelDirs, isNonLabelDir] using ih'.1, fun i hi => ?_⟩
      cases i with
      | zero => simp
      | succ k =>
        have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
        have hk' := ih'.2 k hk
        simpa [List.take_succ_cons, countNonLabelDirs, isNonLabelDir] using hk'
    | byteArray bs =>
      cases items with
      | nil => simp [progItemsAligned] at h
      | cons it itemsRest =>
        cases it with
        | insn _ => simp [progItemsAligned] at h
        | data off dbs =>
          simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨hoff, hdbs⟩, hrest⟩
          subst off dbs
          have ih' := ih itemsRest (curPc + bs.data.toList.length) hrest
          refine ⟨by simp [countNonLabelDirs, isNonLabelDir, ih'.1]; omega, fun i hi => ?_⟩
          cases i with
          | zero => exact ⟨curPc, rfl, by simp [countNonLabelDirs]⟩
          | succ k =>
            have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
            have hk' := ih'.2 k hk
            simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir,
              List.getElem_cons_succ]
            simpa [Nat.add_comm 1, Nat.add_assoc, LoweredItem.byteLen] using hk'
    | word n e =>
      cases items with
      | nil => simp [progItemsAligned] at h
      | cons it itemsRest =>
        cases it with
        | insn _ => simp [progItemsAligned] at h
        | data off dbs =>
          simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨hoff, hlen⟩, henc⟩, hrest⟩
          subst off
          cases hew : encodeWordBytes n e with
          | error _ => rw [hew] at henc; cases henc
          | ok dbs' =>
            rw [hew] at henc
            simp only [beq_iff_eq] at henc
            subst dbs
            have ih' := ih itemsRest (curPc + dbs'.length) hrest
            refine ⟨by simp [countNonLabelDirs, isNonLabelDir, ih'.1]; omega, fun i hi => ?_⟩
            cases i with
            | zero => exact ⟨curPc, dbs', rfl, hlen, hew, by simp [countNonLabelDirs]⟩
            | succ k =>
              have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
              have hk' := ih'.2 k hk
              simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir,
                List.getElem_cons_succ]
              simpa [Nat.add_comm 1, Nat.add_assoc, LoweredItem.byteLen] using hk'
    | instr inst =>
      cases items with
      | nil => simp [progItemsAligned] at h
      | cons it itemsRest =>
        cases it with
        | data _ _ => simp [progItemsAligned] at h
        | insn li =>
          simp only [progItemsAligned, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
          rcases h with ⟨⟨⟨hoff, hrel⟩, hlen⟩, hrest⟩
          have h1 : 1 ≤ (encodeResolved li.resolved).length := Nat.le_of_ble_eq_true hlen.1
          have h15 : (encodeResolved li.resolved).length ≤ 15 := Nat.le_of_ble_eq_true hlen.2
          have ih' := ih itemsRest (curPc + (encodeResolved li.resolved).length) hrest
          refine ⟨by simp [countNonLabelDirs, isNonLabelDir, ih'.1]; omega, fun i hi => ?_⟩
          cases i with
          | zero => exact ⟨li, rfl, hoff, hrel, h1, h15⟩
          | succ k =>
            have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
            have hk' := ih'.2 k hk
            simp only [List.take_succ_cons, countNonLabelDirs, isNonLabelDir,
              List.getElem_cons_succ]
            simpa [Nat.add_comm 1, Nat.add_assoc, LoweredItem.byteLen] using hk'

end LeanQbe.T.Amd64.Asm
