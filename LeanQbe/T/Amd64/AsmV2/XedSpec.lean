module

public import LeanQbe.T.XedCore
public import LeanQbe.T.Amd64.AsmV2.XedSubsetText

/-!
# Minimal Auditable Intel XED Subset Spec & Decoder (`XedSpec`)

Re-exports the shared zero-ISA `LeanQbe.T.XedCore` domain types, `FieldEnv`, bit-pattern matcher,
prefix-spine/ModRM/operand evaluators, and `parseXedBlock`, and binds the declarative
`XedDecodes bytes inst` relation and `decodeWithForm` directly to verbatim
`XedSubsetText.xedSubsetBlocks`.

Target CPUID feature baseline (`evalSpinePrefix`): 64-bit long mode (`MODE = 2`) with
`CPUID.80000001H:ECX.LZCNT[bit 5] = 1` (`LZCNT = 1`) and
`CPUID.(EAX=07H,ECX=0):EBX.BMI1[bit 3] = 1` (`TZCNT = 1`), under which `F3 0F BD` decodes as
`LZCNT` and `F3 0F BC` decodes as `TZCNT` (rather than `BSR`/`BSF` on pre-ABM/BMI1 CPUs).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

/-! ## 1. Re-Exports from Shared Zero-ISA `LeanQbe.T.XedCore` -/

export LeanQbe.T.XedCore
  (XedMode XedSpace XedBitVal XedGuardOp XedPatTok XedOpSpec XedForm FieldEnv XedMem XedDecOp
   u8sToString splitOnByte splitOnceByte splitOnceSeq isSpaceByte dropLeadingWs trimWsU8
   isRelevantXedHead splitWsU8 hexValU8? parseNatU8Aux parseNatU8 parseHexByteU8? bytePatBits
   parseBitLitAux parseFieldBitsU8 expandStateMacro? parsePatTokU8 parsePatToksU8 parseOpSpecU8
   parseOpSpecsU8 inferSpaceAndMapU8 stripHashU8 flushXedForm parseXedLinesAux parseXedBlock
   parseXedBlock_xedJoinLines byteBitsMSB matchBitVals readByteAt? readUIntLE? takeBits
   resetRex stepLegacyPrefix scanLegacyPrefixes setLong64Sizes decodeVexPp decodeVex3 decodeVex2
   decodeEvex peekLegacyMap evalSpinePrefix evalModrmTail evalPatternNt evalGuard matchPatToks
   matchFormAt gpr64Names gpr32Names gpr16Names gpr8RexNames gpr8NoRexNames resolveGpr xmmNames
   ymmNames xmm32Names ymm32Names zmmNames maskNames evalOperandNt evalXedMem evalFormOperands)

namespace XedMode
export LeanQbe.T.XedCore.XedMode (real16 legacy32 long64 toNat)
end XedMode

namespace XedSpace
export LeanQbe.T.XedCore.XedSpace (legacy vex evex xop toNat)
end XedSpace

namespace XedBitVal
export LeanQbe.T.XedCore.XedBitVal (b0 b1 wild toNat toBitVal)
end XedBitVal

namespace XedGuardOp
export LeanQbe.T.XedCore.XedGuardOp (eq neq toNat)
end XedGuardOp

namespace XedPatTok
export LeanQbe.T.XedCore.XedPatTok (bits capture guard nt toKey)
end XedPatTok

namespace XedOpSpec
export LeanQbe.T.XedCore.XedOpSpec (mk lhs rhs rw vis width)
end XedOpSpec

namespace XedForm
export LeanQbe.T.XedCore.XedForm (mk iclass uname iform space mapNo pattern operands)
end XedForm

namespace XedMem
export LeanQbe.T.XedCore.XedMem (mk base? index? scale disp dispWidth dispScale)
end XedMem

namespace XedDecOp
export LeanQbe.T.XedCore.XedDecOp (mk lhs rw vis width reg? mem? imm?)
end XedDecOp

namespace FieldEnv
export LeanQbe.T.XedCore.FieldEnv (mk entries empty lookupAux get has setAux set ofList)
end FieldEnv

namespace matchBitVals
export LeanQbe.T.XedCore.matchBitVals (go)
end matchBitVals

namespace stepLegacyPrefix
export LeanQbe.T.XedCore.stepLegacyPrefix (match_1)
end stepLegacyPrefix

namespace evalPatternNt
export LeanQbe.T.XedCore.evalPatternNt (match_1)
end evalPatternNt

/-! ## 2. Decoded Instruction Record & `XedDecodes` Relation over `xedSubsetBlocks` -/

public structure XedDecodedInst where
  len : Nat
  iclass : String
  iform : String
  env : FieldEnv
  ops : List XedDecOp
  deriving Inhabited

@[expose] public def XedDecodedInst.beq (a b : XedDecodedInst) : Bool :=
  a.len == b.len && a.iclass == b.iclass && a.iform == b.iform &&
  a.env == b.env && a.ops == b.ops

public instance : BEq XedDecodedInst := ⟨XedDecodedInst.beq⟩

public instance : LawfulBEq XedDecodedInst where
  rfl {a} := by
    change XedDecodedInst.beq a a = true; unfold XedDecodedInst.beq
    simp only [beq_self_eq_true, Bool.and_self]
  eq_of_beq {a b} h := by
    rcases a with ⟨_, _, _, _, _⟩; rcases b with ⟨_, _, _, _, _⟩
    change XedDecodedInst.beq _ _ = true at h; unfold XedDecodedInst.beq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl

public instance : DecidableEq XedDecodedInst := LeanQbe.T.XedCore.decEqOfLawfulBEq

public instance : Repr XedDecodedInst where
  reprPrec i _ := Std.Format.text s!"XedDecodedInst({i.iform},len={i.len})"

/-- Declarative relational decoding semantics grounded directly in verbatim `xedSubsetBlocks`. -/
public inductive XedDecodes (bytes : ByteArray) : XedDecodedInst → Prop where
  | mk {blkIdx : Nat} {hlt : blkIdx < xedSubsetBlocks.size}
       {forms : List XedForm} {form : XedForm}
       {sp : XedSpace} {mp off₀ len : Nat} {env₁ env₂ : FieldEnv} :
      parseXedBlock (xedSubsetBlocks[blkIdx]'hlt).2 = .ok forms →
      form ∈ forms →
      evalSpinePrefix bytes = some (sp, mp, env₁, off₀) →
      matchFormAt form sp mp env₁ bytes off₀ = some (env₂, len) →
      1 ≤ len →
      len ≤ 15 →
      len ≤ bytes.size →
      XedDecodes bytes
        { len := len
        , iclass := form.iclass
        , iform := form.iform
        , env := env₂
        , ops := evalFormOperands form env₂ }

/-- Computable decoder targeting a specific `(blkIdx, formIdx)` in `xedSubsetBlocks`. -/
@[expose] public def decodeWithForm (blkIdx formIdx : Nat) (bytes : ByteArray) :
    Option XedDecodedInst :=
  if hlt : blkIdx < xedSubsetBlocks.size then
    match parseXedBlock (xedSubsetBlocks[blkIdx]'hlt).2 with
    | .error _ => none
    | .ok forms =>
      match forms[formIdx]? with
      | none => none
      | some form =>
        match evalSpinePrefix bytes with
        | none => none
        | some (sp, mp, env₁, off₀) =>
          match matchFormAt form sp mp env₁ bytes off₀ with
          | none => none
          | some (env₂, len) =>
            if 1 ≤ len && len ≤ 15 && len ≤ bytes.size then
              some { len, iclass := form.iclass, iform := form.iform,
                     env := env₂, ops := evalFormOperands form env₂ }
            else none
  else none

public theorem decodeWithForm_sound {blkIdx formIdx : Nat} {bytes : ByteArray}
    {inst : XedDecodedInst} (h : decodeWithForm blkIdx formIdx bytes = some inst) :
    XedDecodes bytes inst := by
  unfold decodeWithForm at h
  by_cases hlt : blkIdx < xedSubsetBlocks.size
  · rw [dite_eq_left hlt] at h
    cases hp : parseXedBlock (xedSubsetBlocks[blkIdx]'hlt).2 with
    | error _ => rw [hp] at h; cases h
    | ok forms =>
      rw [hp] at h; dsimp only at h
      cases hf : forms[formIdx]? with
      | none => rw [hf] at h; cases h
      | some form =>
        rw [hf] at h; dsimp only at h
        cases hs : evalSpinePrefix bytes with
        | none => rw [hs] at h; cases h
        | some r =>
          rw [hs] at h
          rcases r with ⟨sp, mp, env₁, off₀⟩
          dsimp only at h
          cases hm : matchFormAt form sp mp env₁ bytes off₀ with
          | none => rw [hm] at h; cases h
          | some res =>
            rw [hm] at h
            rcases res with ⟨env₂, len⟩
            dsimp only at h
            by_cases hc :
                (decide (1 ≤ len) && decide (len ≤ 15) && decide (len ≤ bytes.size)) = true
            · rw [ite_eq_left hc] at h
              injection h with hEq
              subst hEq
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact XedDecodes.mk hp (List.mem_of_getElem? hf) hs hm hc.1.1 hc.1.2 hc.2
            · rw [ite_eq_right hc] at h; cases h
  · rw [dite_eq_right hlt] at h; cases h

end LeanQbe.T.Amd64.AsmV2
