module

public import LeanQbe.T.Amd64.AsmV2.InstrSound

/-!
# Per-Family Instruction Encoding Soundness, Part 2 (`InstrSound2`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `XedKrakenDecodeRel` soundness for:
1. RmGrp unary/inc/dec (`NOT`, `NEG`, `MUL`, `IMUL1`, `DIV`, `IDIV`, `INC`, `DEC`)
2. Shifts (`ROL`, `ROR`, `SHL`, `SHR`, `SAR`)
3. Double-precision shifts (`SHLD`, `SHRD`)
4. BMI2 shifts (`SHLX`, `SARX`, `SHRX`)
5. Bit-counting (`POPCNT`, `TZCNT`, `LZCNT`) and ADX (`ADCX`, `ADOX`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken

/-! ## 1. VEX3 `PacketMatchesDesc` & Descriptor Verification Helpers -/

theorem packetMatchesDesc_vex3 {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    {r x b : Bool} {mmmmm : BitVec 5} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hsp : p.spine = .vex3 r x b mmmmm w vvvv pp)
    (hic : p.iclass = d.key.iclass)
    (hvex : d.key.isVex = true) (hmap : d.mapNo = mmmmm.toNat)
    (h66 : d.key.req66? = none) (hf3 : d.key.reqF3 = false)
    (hwok : d.key.reqRexW?.all (· == w) = true)
    (hpp : d.key.vexPp = decodeVexPp pp.toNat)
    (hnov : d.reqNovsr = false ∨ vvvv = 0#4)
    (hdf : (d.hasDf64 || d.hasForce64) = false ∨
      (d.key.immShape ≠ .simmz ∧ d.key.immShape ≠ .uimmv))
    (hopc : p.opcodes = d.key.opcodes)
    (hsrm : p.srm?.map Prod.fst = d.key.srmBase?)
    (hmod : (match p.modrm? with
      | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
      | some (reg3, .reg _) => d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
      | some (reg3, .mem _) =>
        d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)) =
      true)
    (himm : (if isOne then p.imm == .none && d.key.immShape == .one
      else if isRel then p.modrm?.isNone && p.srm?.isNone &&
        ((match p.imm with | .u8 _ => d.key.immShape == .brdisp8 | _ => false) ||
         (match p.imm with | .u32 _ => d.key.immShape == .brdisp32 | _ => false))
      else
        let e := expectedEosz p.spine
        match p.imm, d.key.immShape with
        | .none, .none => true | .u8 _, .simm8 => true | .u8 _, .uimm8 => true
        | .u16 _, .simmz => e == 1 | .u32 _, .simmz => e != 1
        | .u16 _, .uimmv => e == 1 | .u32 _, .uimmv => e == 2 | .u64 _, .uimmv => e == 3
        | _, _ => false) = true) :
    PacketMatchesDesc p isOne isRel d = true := by
  unfold PacketMatchesDesc
  have hdfOk : (!(d.hasDf64 || d.hasForce64) ||
      ((match p.spine with | .legacy true _ _ => false | _ => true) &&
        d.key.immShape != .simmz && d.key.immShape != .uimmv)) = true := by
    rcases hdf with hfalse | ⟨hs1, hs2⟩
    · simp [hfalse]
    · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact Or.inr ⟨⟨by simp [hsp], hs1⟩, hs2⟩
  have hnov' : (!d.reqNovsr || vvvv == 0#4) = true := by
    rcases hnov with hf | hv
    · simp [hf]
    · simp [hv]
  have hspOk : (match p.spine with
      | .legacy h66 hF3 rex? =>
        !d.key.isVex && d.mapNo == expectedLegacyMap p.opcodes &&
        d.key.req66?.all (· == h66) && (d.key.reqF3 == hF3) && (d.key.vexPp == 0) &&
        (match rex? with
         | none => d.key.reqRexW?.all (· == false)
         | some (w, _, _, b) => d.key.reqRexW?.all (· == w) &&
             (!(d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP") || !b)) &&
        !d.reqNovsr
      | .vex3 _ _ _ mmmmm w vvvv pp =>
        d.key.isVex && d.mapNo == mmmmm.toNat && d.key.req66?.isNone && !d.key.reqF3 &&
        d.key.reqRexW?.all (· == w) && d.key.vexPp == decodeVexPp pp.toNat &&
        (!d.reqNovsr || vvvv == 0#4)) = true := by
    rw [hsp]
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨hvex, hmap⟩, by simp [h66]⟩, hf3⟩, hwok⟩, hpp⟩, hnov'⟩
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨by simp [hic], by simp [hopc]⟩, by simp [hsrm]⟩, hmod⟩, hspOk⟩, hdfOk⟩, himm⟩

@[expose] def rmGrpDesc (ic : String) (grp : Nat) (op8 opV : UInt8)
    (isW8 isMem : Bool) : XedFormDesc :=
  ⟨⟨ic, false, [if isW8 then op8 else opV], none, some (!isMem), some grp,
      none, false, none, 0, .none⟩,
    0, false, false, false, [if isMem then .mem else if isW8 then .reg8B else .regvB]⟩

@[expose] def shiftDesc (ic : String) (grp : Nat) (isW8 isMem isCl isOne : Bool) : XedFormDesc :=
  let op : UInt8 :=
    if isCl then (if isW8 then 0xD2 else 0xD3)
    else if isOne then (if isW8 then 0xD0 else 0xD1)
    else (if isW8 then 0xC0 else 0xC1)
  let ish : ImmShape := if isCl then .none else if isOne then .one else .uimm8
  let op1 : OpRole := if isCl then .cl else .imm
  ⟨⟨ic, false, [op], none, some (!isMem), some grp, none, false, none, 0, ish⟩,
    0, false, false, false, [if isMem then .mem else if isW8 then .reg8B else .regvB, op1]⟩

@[expose] def doubleShiftDesc (ic : String) (opCl opImm : UInt8)
    (isMem isCl : Bool) : XedFormDesc :=
  ⟨⟨ic, false, [0x0F, if isCl then opCl else opImm], none, some (!isMem), none,
      none, false, none, 0, if isCl then .none else .uimm8⟩,
    1, false, false, false, [if isMem then .mem else .regvB, .regvR, if isCl then .cl else .imm]⟩

@[expose] def bmi2Desc (ic : String) (pp : Nat) (isW64 isMem : Bool) : XedFormDesc :=
  ⟨⟨ic, true, [0xF7], none, some (!isMem), none, none, false, some isW64, pp, .none⟩,
    2, false, false, false,
    [if isW64 then .reg64R else .reg32R,
     if isMem then .mem else if isW64 then .reg64B else .reg32B,
     if isW64 then .reg64N else .reg32N]⟩

@[expose] def bitcntDesc (ic : String) (op2 : UInt8) (isMem : Bool) : XedFormDesc :=
  ⟨⟨ic, false, [0x0F, op2], none, some (!isMem), none, none, true, none, 0, .none⟩,
    1, false, false, false, [.regvR, if isMem then .mem else .regvB]⟩

@[expose] def adxDesc (isO isW64 isMem : Bool) : XedFormDesc :=
  ⟨⟨if isO then "ADOX" else "ADCX", false, [0x0F, 0x38, 0xF6], none, some (!isMem), none,
      if isO then none else some true, isO, some isW64, 0, .none⟩,
    2, false, false, false,
    [if isW64 then .reg64R else .reg32R,
     if isMem then .mem else if isW64 then .reg64B else .reg32B]⟩

private theorem rmGrpDescs_ok :
    ([("NOT", 2, (0xF6 : UInt8), (0xF7 : UInt8)), ("NEG", 3, 0xF6, 0xF7),
      ("MUL", 4, 0xF6, 0xF7), ("IMUL", 5, 0xF6, 0xF7), ("DIV", 6, 0xF6, 0xF7),
      ("IDIV", 7, 0xF6, 0xF7), ("INC", 0, 0xFE, 0xFF), ("DEC", 1, 0xFE, 0xFF)].all fun t =>
      [true, false].all fun w8 => [true, false].all fun mem =>
        hasFormInChunks [ruleChunk11, ruleChunk12, ruleChunk13, ruleChunk14]
          (rmGrpDesc t.1 t.2.1 t.2.2.1 t.2.2.2 w8 mem)) = true := by
  decide

private theorem shiftDescs_ok :
    ([("ROL", 0), ("ROR", 1), ("SHL", 4), ("SHR", 5), ("SAR", 7)].all fun t =>
      [true, false].all fun w8 => [true, false].all fun mem =>
        [true, false].all fun isCl => [true, false].all fun isOne =>
          hasFormInChunks [ruleChunk10, ruleChunk11]
            (shiftDesc t.1 t.2 w8 mem isCl isOne)) = true := by
  decide

private theorem doubleShiftDescs_ok :
    ([("SHLD", (0xA5 : UInt8), (0xA4 : UInt8)), ("SHRD", 0xAD, 0xAC)].all fun t =>
      [true, false].all fun mem => [true, false].all fun isCl =>
        hasFormInChunks [ruleChunk16] (doubleShiftDesc t.1 t.2.1 t.2.2 mem isCl)) = true := by
  decide

private theorem bmi2Descs_ok :
    ([("SHLX", 1), ("SARX", 3), ("SHRX", 2)].all fun t =>
      [true, false].all fun w64 => [true, false].all fun mem =>
        hasFormInChunks [ruleChunk16] (bmi2Desc t.1 t.2 w64 mem)) = true := by
  decide

private theorem bitcntAdxDescs_ok :
    (([("POPCNT", (0xB8 : UInt8)), ("TZCNT", 0xBC), ("LZCNT", 0xBD)].all fun t =>
        [true, false].all fun mem =>
          hasFormInChunks [ruleChunk16, ruleChunk17] (bitcntDesc t.1 t.2 mem)) &&
      ([true, false].all fun isO => [true, false].all fun w64 =>
        [true, false].all fun mem =>
          hasFormInChunks [ruleChunk17] (adxDesc isO w64 mem))) = true := by
  decide

theorem hasFormSpec_rmGrp {ic : String} {grp : Nat} {op8 opV : UInt8} (w8 mem : Bool)
    (hmem : (ic, grp, op8, opV) ∈
      [("NOT", 2, (0xF6 : UInt8), (0xF7 : UInt8)), ("NEG", 3, 0xF6, 0xF7),
       ("MUL", 4, 0xF6, 0xF7), ("IMUL", 5, 0xF6, 0xF7), ("DIV", 6, 0xF6, 0xF7),
       ("IDIV", 7, 0xF6, 0xF7), ("INC", 0, 0xFE, 0xFF), ("DEC", 1, 0xFE, 0xFF)]) :
    hasFormSpec (rmGrpDesc ic grp op8 opV w8 mem) = true := by
  have h1 := List.all_eq_true.mp rmGrpDescs_ok (ic, grp, op8, opV) hmem
  have h2 := List.all_eq_true.mp h1 w8 (by cases w8 <;> simp)
  have h3 := List.all_eq_true.mp h2 mem (by cases mem <;> simp)
  exact hasFormSpec_of_chunks [ruleChunk11, ruleChunk12, ruleChunk13, ruleChunk14]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp [ruleChunksList]) h3

theorem hasFormSpec_shift {ic : String} {grp : Nat} (w8 mem isCl isOne : Bool)
    (hmem : (ic, grp) ∈ [("ROL", 0), ("ROR", 1), ("SHL", 4), ("SHR", 5), ("SAR", 7)]) :
    hasFormSpec (shiftDesc ic grp w8 mem isCl isOne) = true := by
  have h1 := List.all_eq_true.mp shiftDescs_ok (ic, grp) hmem
  have h2 := List.all_eq_true.mp h1 w8 (by cases w8 <;> simp)
  have h3 := List.all_eq_true.mp h2 mem (by cases mem <;> simp)
  have h4 := List.all_eq_true.mp h3 isCl (by cases isCl <;> simp)
  have h5 := List.all_eq_true.mp h4 isOne (by cases isOne <;> simp)
  exact hasFormSpec_of_chunks [ruleChunk10, ruleChunk11]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [ruleChunksList]) h5

theorem hasFormSpec_doubleShift {ic : String} {opCl opImm : UInt8} (mem isCl : Bool)
    (hmem : (ic, opCl, opImm) ∈ [("SHLD", (0xA5 : UInt8), (0xA4 : UInt8)), ("SHRD", 0xAD, 0xAC)]) :
    hasFormSpec (doubleShiftDesc ic opCl opImm mem isCl) = true := by
  have h1 := List.all_eq_true.mp doubleShiftDescs_ok (ic, opCl, opImm) hmem
  have h2 := List.all_eq_true.mp h1 mem (by cases mem <;> simp)
  have h3 := List.all_eq_true.mp h2 isCl (by cases isCl <;> simp)
  exact hasFormSpec_of_chunks [ruleChunk16]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; simp [ruleChunksList]) h3

theorem hasFormSpec_bmi2 {ic : String} {pp : Nat} (w64 mem : Bool)
    (hmem : (ic, pp) ∈ [("SHLX", 1), ("SARX", 3), ("SHRX", 2)]) :
    hasFormSpec (bmi2Desc ic pp w64 mem) = true := by
  have h1 := List.all_eq_true.mp bmi2Descs_ok (ic, pp) hmem
  have h2 := List.all_eq_true.mp h1 w64 (by cases w64 <;> simp)
  have h3 := List.all_eq_true.mp h2 mem (by cases mem <;> simp)
  exact hasFormSpec_of_chunks [ruleChunk16]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; simp [ruleChunksList]) h3

theorem hasFormSpec_bitcnt {ic : String} {op2 : UInt8} (mem : Bool)
    (hmem : (ic, op2) ∈ [("POPCNT", (0xB8 : UInt8)), ("TZCNT", 0xBC), ("LZCNT", 0xBD)]) :
    hasFormSpec (bitcntDesc ic op2 mem) = true := by
  have h1 := (Bool.and_eq_true _ _ |>.mp bitcntAdxDescs_ok).1
  have h2 := List.all_eq_true.mp h1 (ic, op2) hmem
  have h3 := List.all_eq_true.mp h2 mem (by cases mem <;> simp)
  exact hasFormSpec_of_chunks [ruleChunk16, ruleChunk17]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [ruleChunksList]) h3

theorem hasFormSpec_adx (isO w64 mem : Bool) :
    hasFormSpec (adxDesc isO w64 mem) = true := by
  have h1 := (Bool.and_eq_true _ _ |>.mp bitcntAdxDescs_ok).2
  have h2 := List.all_eq_true.mp h1 isO (by cases isO <;> simp)
  have h3 := List.all_eq_true.mp h2 w64 (by cases w64 <;> simp)
  have h4 := List.all_eq_true.mp h3 mem (by cases mem <;> simp)
  exact hasFormSpec_of_chunks [ruleChunk17]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; simp [ruleChunksList]) h4

private theorem descExpectedMemWidth_std {d : XedFormDesc}
    (hic : d.key.iclass ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"]) :
    descExpectedMemWidth d = match d.key.opcodes with
      | [0x0F, b] =>
        if b == 0x18 && d.key.regFixed?.isSome then "mprefetch"
        else if 0x90 ≤ b.toNat && b.toNat ≤ 0x9F then "b"
        else "v"
      | [0x80] | [0xF6] | [0xFE] | [0xD0] | [0xD2] | [0xC0] | [0xC6]
      | [0x88] | [0x8A] | [0x84] => "b"
      | [b] =>
        if b.toNat < 0x40 && (b.toNat % 8 == 0 || b.toNat % 8 == 2) then "b" else "v"
      | _ => "v" := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hic
  rcases hic with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  unfold descExpectedMemWidth
  rw [beq_false_of_ne h1, ite_eq_right Bool.false_ne_true,
    ite_eq_right (by simp [h2, h3, h4, h5, h6, h7, h8]),
    beq_false_of_ne h9, ite_eq_right Bool.false_ne_true,
    beq_false_of_ne h10, beq_false_of_ne h11]; rfl

private theorem rmGrpDesc_memWidth {ic : String} {grp : Nat} {op8 opV : UInt8}
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"])
    (hop8 : op8 = 0xF6 ∨ op8 = 0xFE) (hopV : opV = 0xF7 ∨ opV = 0xFF) (w8 isMem : Bool) :
    descExpectedMemWidth (rmGrpDesc ic grp op8 opV w8 isMem) = (if w8 then "b" else "v") := by
  rw [descExpectedMemWidth_std hic]
  rcases hop8 with rfl | rfl <;> rcases hopV with rfl | rfl <;> cases w8 <;> rfl

private theorem shiftDesc_memWidth {ic : String} (grp : Nat) (w8 isMem isCl isOne : Bool)
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"]) :
    descExpectedMemWidth (shiftDesc ic grp w8 isMem isCl isOne) = (if w8 then "b" else "v") := by
  rw [descExpectedMemWidth_std hic]
  cases w8 <;> cases isCl <;> cases isOne <;> rfl

private theorem doubleShiftDesc_memWidth {ic : String} {opCl opImm : UInt8}
    (isMem isCl : Bool)
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"])
    (hopCl : ¬(0x90 ≤ opCl.toNat ∧ opCl.toNat ≤ 0x9F))
    (hopImm : ¬(0x90 ≤ opImm.toNat ∧ opImm.toNat ≤ 0x9F)) :
    descExpectedMemWidth (doubleShiftDesc ic opCl opImm isMem isCl) = "v" := by
  rw [descExpectedMemWidth_std hic]
  cases isCl
  · simp only [doubleShiftDesc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, Option.isSome_none, and_false]
    rw [ite_eq_right hopImm]
  · simp only [doubleShiftDesc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, Option.isSome_none, and_false]
    rw [ite_eq_right hopCl]

private theorem bmi2Desc_memWidth {ic : String} {pp : Nat} {w64 isMem : Bool}
    (hic : ic ∈ ["SHLX", "SARX", "SHRX"]) :
    descExpectedMemWidth (bmi2Desc ic pp w64 isMem) = (if w64 then "q" else "d") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hic
  unfold descExpectedMemWidth
  rcases hic with rfl | rfl | rfl <;> cases w64 <;> rfl

private theorem bitcntDesc_memWidth {ic : String} {op2 : UInt8} (isMem : Bool)
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"])
    (hop2 : ¬(0x90 ≤ op2.toNat ∧ op2.toNat ≤ 0x9F)) :
    descExpectedMemWidth (bitcntDesc ic op2 isMem) = "v" := by
  rw [descExpectedMemWidth_std hic]
  simp only [bitcntDesc, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_none,
    Bool.false_eq_true, and_false, ↓reduceIte]
  rw [ite_eq_right hop2]

private theorem adxDesc_memWidth (isO w64 isMem : Bool) :
    descExpectedMemWidth (adxDesc isO w64 isMem) = (if w64 then "q" else "d") := by
  unfold descExpectedMemWidth; cases isO <;> cases w64 <;> rfl

/-! ## 2. VEX3 & Fixed-Width Operand Role Helpers -/

theorem memMatches_of_vex3_roleOp {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {w : Width} {a : AddrExpr} {ma : MemAddr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {rBit wBit : Bool} {m : BitVec 5} {vvvv : BitVec 4} {pp : BitVec 2}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hw32_64 : w = .W32 ∨ w = .W64) (hwBit : wBit = (w == .W64))
    (hsp : p.spine = .vex3 rBit (addrRexXB ma).1 (addrRexXB ma).2 m wBit vvvv pp)
    (hmod : p.modrm? = some (g, .mem ma))
    (hma : resolveMemAddr resRip sz a = .ok ma)
    (hrole : RoleOpMatches env .mem o)
    (hmw : ∀ mem, o.mem? = some mem → o.width = (if w == .W64 then "q" else "d"))
    (hrip : RipResInv resRip pc sz labels) :
    ∃ mem, o.mem? = some mem ∧ xedMemMatches a mem pc sz labels ∧
      xedMemFixedWidthMatches w o env := by
  have hvf := vex3_fields_of_final hfin hdf hf64 hsp
  obtain ⟨mem, hm, hxm⟩ := roleOp_mem_matches hfin hmod hma ⟨hvf.2.2.1, hvf.2.2.2.1⟩
    (fun c d32 _ _ hr => hrip c d32 hr) hrole
  refine ⟨mem, hm, hxm, ?_⟩
  rcases hw32_64 with rfl | rfl
  · refine ⟨hmw mem hm, ?_⟩
    have hspInv := hfin.1.2.2.2.2.2.2
    rw [hsp, hwBit] at hspInv
    exact hspInv.2.2.2.2.2.2.2.1
  · exact ⟨hmw mem hm, by simpa [hwBit, width_beq_refl .W64] using hvf.1⟩

private theorem encodeSpine_legacy_length_le_3 (h66 hF3 : Bool)
    (rx : Option (Bool × Bool × Bool × Bool)) :
    (encodeSpine (.legacy h66 hF3 rx)).length ≤ 3 := by
  rcases rx with _ | ⟨a, b, c, d⟩
  · cases h66 <;> cases hF3 <;> decide
  · cases h66 <;> cases hF3 <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem expectedLegacyMap_0f (b : UInt8) (hb : b ≠ 0x38 ∧ b ≠ 0x3A) :
    expectedLegacyMap [0x0F, b] = 1 := by
  simp only [expectedLegacyMap]
  split
  · exact absurd (List.cons.inj (List.cons.inj ‹_›).2).1 hb.1
  · exact absurd (List.cons.inj (List.cons.inj ‹_›).2).1 hb.2
  · rfl
  · next h => exact absurd rfl (h [b])

theorem rexr_of_legacy_mkRex {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {h66 hF3 wBit rBit xBit bBit n8 : Bool}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = .legacy h66 hF3 (mkRex? wBit rBit xBit bBit n8)) :
    env.get "REXR" = (if rBit then 1 else 0) ∧
    env.get "REXX" = (if xBit then 1 else 0) ∧
    env.get "REXB" = (if bBit then 1 else 0) := by
  by_cases hc : (wBit || rBit || xBit || bBit || n8) = true
  · have hsp' : p.spine = .legacy h66 hF3 (some (wBit, rBit, xBit, bBit)) := by
      rw [hsp, mkRex?]; simp only [hc, ↓reduceIte]
    have hspF := legacySpine_fields_of_final hfin hsp'
    exact ⟨hspF.2.2.1, hspF.2.2.2.1, hspF.2.2.2.2⟩
  · have hsp' : p.spine = .legacy h66 hF3 none := by
      rw [hsp, mkRex?]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
    have hspF := legacySpine_fields_of_final hfin hsp'
    simp only [Bool.or_eq_true, not_or] at hc
    have hrF : rBit = false := Bool.eq_false_iff.mpr fun h => hc.1.1.1.2 h
    have hxF : xBit = false := Bool.eq_false_iff.mpr fun h => hc.1.1.2 h
    have hbF : bBit = false := Bool.eq_false_iff.mpr fun h => hc.1.2 h
    simp [hspF, hrF, hxF, hbF]

theorem rexw_of_legacy_mkRex {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {h66 hF3 wBit rBit xBit bBit n8 : Bool}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = .legacy h66 hF3 (mkRex? wBit rBit xBit bBit n8)) :
    env.get "REXW" = (if wBit then 1 else 0) := by
  by_cases hc : (wBit || rBit || xBit || bBit || n8) = true
  · have hsp' : p.spine = .legacy h66 hF3 (some (wBit, rBit, xBit, bBit)) := by
      rw [hsp, mkRex?]; simp only [hc, ↓reduceIte]
    exact (legacySpine_fields_of_final hfin hsp').2.1
  · have hsp' : p.spine = .legacy h66 hF3 none := by
      rw [hsp, mkRex?]; simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
    have hspF := legacySpine_fields_of_final hfin hsp'
    simp only [Bool.or_eq_true, not_or] at hc
    have hwF : wBit = false := Bool.eq_false_iff.mpr fun h => hc.1.1.1.1 h
    simp [hspF, hwF]

theorem rmMatches_of_fixedW_legacy {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {w : Width} {rm : RegOrMem w} {pRm : Rm}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {h66 hF3 rBit : Bool} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hw32_64 : w = .W32 ∨ w = .W64)
    (hsp : p.spine = .legacy h66 hF3
      (mkRex? (w == .W64) rBit (rmRexXB pRm).1 (rmRexXB pRm).2 false))
    (hmod : p.modrm? = some (g, pRm))
    (hrm : resolveRm (fun _ disp => resRip sz disp) 0 rm = .ok pRm)
    (hrole : RoleOpMatches env
      (if isMemRm pRm then .mem else if w == .W64 then .reg64B else .reg32B) o)
    (hmw : ∀ ma, pRm = .mem ma → ∀ m, o.mem? = some m →
      o.width = (if w == .W64 then "q" else "d"))
    (hrip : RipResInv resRip pc sz labels) :
    xedFixedRmMatches rm o env pc sz labels := by
  have hrex := rexr_of_legacy_mkRex hfin hsp
  have hrexw := rexw_of_legacy_mkRex hfin hsp
  cases rm with
  | reg r =>
    have hrm' := hrm; simp only [resolveRm, bind, Except.bind] at hrm'
    cases hr : resolveReg64 r with
    | error _ => rw [hr] at hrm'; cases hrm'
    | ok r64 =>
      rw [hr] at hrm'; simp only [Except.ok.injEq] at hrm'; subst hrm'
      have hmf := modrm_fields_of_final hfin hmod
      have hrexb : env.get "REXB" = (if regHi1 r64 then 1 else 0) := by
        have h' := hrex.2.2; rw [rmRexXB] at h'; exact h'
      rcases hw32_64 with rfl | rfl
      · simp only [isMemRm, width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)] at hrole
        exact roleOp_reg_fixedW_matches (role := .reg32B) (resolveReg64_spec hr)
          ⟨rfl, hrole, hrexb, hmf.2.2⟩
      · simp only [isMemRm, width_beq_refl .W64] at hrole
        exact roleOp_reg_fixedW_matches (role := .reg64B) (resolveReg64_spec hr)
          ⟨rfl, hrole, hrexb, hmf.2.2⟩
  | mem a =>
    have hrm' := hrm; simp only [resolveRm, bind, Except.bind] at hrm'
    cases hma : resolveMemAddr (fun _ disp => resRip sz disp) 0 a with
    | error _ => rw [hma] at hrm'; cases hrm'
    | ok ma =>
      rw [hma] at hrm'; simp only [Except.ok.injEq] at hrm'; subst hrm'
      have hxb : env.get "REXX" = (if (addrRexXB ma).1 then 1 else 0) ∧
          env.get "REXB" = (if (addrRexXB ma).2 then 1 else 0) := by
        have h' := hrex.2; rw [rmRexXB] at h'; exact h'
      obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin hmod hma hxb
        (fun c d32 _ _ hr => hrip c d32 hr) (by simpa [isMemRm] using hrole)
      refine ⟨m, hm, hxm, ?_⟩
      rcases hw32_64 with rfl | rfl
      · exact ⟨hmw ma rfl m hm, hrexw⟩
      · have he := hfin.1.2.2.2.2.2.1 (by simp [hdf, hf64])
        rw [hsp] at he
        have he3 : expectedEosz (.legacy h66 hF3
            (mkRex? true rBit (rmRexXB (.mem ma)).1 (rmRexXB (.mem ma)).2 false)) = 3 := by
          simp [mkRex?, expectedEosz]
        exact ⟨hmw ma rfl m hm, he.trans he3⟩

theorem rmMatches_of_fixedW_vex3 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {w : Width} {rm : RegOrMem w} {pRm : Rm}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {rBit : Bool} {m : BitVec 5} {wBit : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hw32_64 : w = .W32 ∨ w = .W64) (hwBit : wBit = (w == .W64))
    (hsp : p.spine = .vex3 rBit (rmRexXB pRm).1 (rmRexXB pRm).2 m wBit vvvv pp)
    (hmod : p.modrm? = some (g, pRm))
    (hrm : resolveRm (fun _ disp => resRip sz disp) 0 rm = .ok pRm)
    (hrole : RoleOpMatches env
      (if isMemRm pRm then .mem else if w == .W64 then .reg64B else .reg32B) o)
    (hmw : ∀ ma, pRm = .mem ma → ∀ mem, o.mem? = some mem →
      o.width = (if w == .W64 then "q" else "d"))
    (hrip : RipResInv resRip pc sz labels) :
    xedFixedRmMatches rm o env pc sz labels := by
  have hvf := vex3_fields_of_final hfin hdf hf64 hsp
  cases rm with
  | reg r =>
    have hrm' := hrm; simp only [resolveRm, bind, Except.bind] at hrm'
    cases hr : resolveReg64 r with
    | error _ => rw [hr] at hrm'; cases hrm'
    | ok r64 =>
      rw [hr] at hrm'; simp only [Except.ok.injEq] at hrm'; subst hrm'
      have hmf := modrm_fields_of_final hfin hmod
      have hrexb : env.get "REXB" = (if regHi1 r64 then 1 else 0) := by
        have h' := hvf.2.2.2.1; rw [rmRexXB] at h'; exact h'
      rcases hw32_64 with rfl | rfl
      · simp only [isMemRm, width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)] at hrole
        exact roleOp_reg_fixedW_matches (role := .reg32B) (resolveReg64_spec hr)
          ⟨rfl, hrole, hrexb, hmf.2.2⟩
      · simp only [isMemRm, width_beq_refl .W64] at hrole
        exact roleOp_reg_fixedW_matches (role := .reg64B) (resolveReg64_spec hr)
          ⟨rfl, hrole, hrexb, hmf.2.2⟩
  | mem a =>
    have hrm' := hrm; simp only [resolveRm, bind, Except.bind] at hrm'
    cases hma : resolveMemAddr (fun _ disp => resRip sz disp) 0 a with
    | error _ => rw [hma] at hrm'; cases hrm'
    | ok ma =>
      rw [hma] at hrm'; simp only [Except.ok.injEq] at hrm'; subst hrm'
      exact memMatches_of_vex3_roleOp hfin hdf hf64 hw32_64 hwBit
        (by simpa [rmRexXB] using hsp) hmod hma (by simpa [isMemRm] using hrole) (hmw ma rfl)
        (fun c d32 hr => hrip c d32 hr)

/-! ## 3. RmGrp (`NOT`/`NEG`/`MUL`/`IMUL1`/`DIV`/`IDIV`/`INC`/`DEC`) Soundness -/

theorem rmGrp_body_len_eq (ic : String) (grp : BitVec 3) (op8 opV : UInt8) (w : Width)
    (rm : RegOrMem w) (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket)
    (h1 : (do
      let r ← resolveRm rr1 0 rm
      let op := if w == Width.W8 then op8 else opV
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w false false r,
          opcodes := [op], modrm? := some (grp, r) }) = .ok p1)
    (h2 : (do
      let r ← resolveRm rr2 0 rm
      let op := if w == Width.W8 then op8 else opV
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w false false r,
          opcodes := [op], modrm? := some (grp, r) }) = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  dsimp only [bind, Except.bind] at h1 h2
  cases hr1 : resolveRm rr1 0 rm with
  | error _ => rw [hr1] at h1; cases h1
  | ok r1 =>
    cases hr2 : resolveRm rr2 0 rm with
    | error _ => rw [hr2] at h2; cases h2
    | ok r2 =>
      rw [hr1] at h1; rw [hr2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have hs := resolveRm_shape_eq hr1 hr2
      exact encodePacket_shape_len_eq
        (resolveRm_mkLegacySpine_len_eq w false false false r1 r2 false false
          (by rw [hs.1, hs.2.1]))
        rfl rfl (hs.2.2.2.1 _) rfl

theorem encodeRmGrp_sound {ic : String} {grp : BitVec 3} {op8 opV : UInt8}
    {w : Width} {rm : RegOrMem w} {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {p : EncPacket} {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"])
    (hhas : ∀ isMem, hasFormSpec (rmGrpDesc ic grp.toNat op8 opV (w == .W8) isMem) = true)
    (hop8 : isOpcodeHeadByte op8 = true ∧ op8 ≠ 0x0F ∧ (op8 = 0xF6 ∨ op8 = 0xFE))
    (hopV : isOpcodeHeadByte opV = true ∧ opV ≠ 0x0F ∧ (opV = 0xF7 ∨ opV = 0xFF))
    (h : encodeRmGrp ic grp op8 opV w rm resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        xedRmMatches rm o0 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (rmGrp_body_len_eq ic grp op8 opV w rm)
  dsimp only [bind, Except.bind] at hk
  cases hr : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 rm with
  | error _ => rw [hr] at hk; cases hk
  | ok pRm =>
    rw [hr] at hk; simp only [Except.ok.injEq] at hk; subst hk
    let isMem := isMemRm pRm
    let d := rmGrpDesc ic grp.toNat op8 opV (w == .W8) isMem
    have hd : hasFormSpec d = true := hhas isMem
    have hvr := validRm_of_resolveRm hr
    let pkt : EncPacket :=
      { iclass := ic, spine := mkLegacySpine w false false pRm,
        opcodes := [if w == .W8 then op8 else opV], modrm? := some (grp, pRm) }
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
            (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
              (rmNeed8 w pRm || false))
            (by cases (w == .W16) <;> decide)
          simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
        (by simp [pkt, encodeImm])
        (fun _ => by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
            (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
              (rmNeed8 w pRm || false))
            (by cases (w == .W16) <;> decide)
          simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton, List.length_nil,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by
          simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
          cases (w == .W8) <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact ⟨hopV.1, fun hc => absurd hc hopV.2.1⟩
          · exact ⟨hop8.1, fun hc => absurd hc hop8.2.1⟩)
        (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
        (fun g rm0 hm => by
          simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm; rw [← hm.2]; exact hvr) hlen
    have hmap : d.mapNo = expectedLegacyMap pkt.opcodes := by
      simp only [d, rmGrpDesc, pkt]
      cases (w == .W8) <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact (expectedLegacyMap_singleton opV hopV.2.1).symm
      · exact (expectedLegacyMap_singleton op8 hop8.2.1).symm
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl hmap rfl
        (by simp [d, rmGrpDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
        (by cases pRm <;> simp [pkt, d, rmGrpDesc, isMem, isMemRm]) rfl
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail hd hval hmat (fun hbad => by cases hbad)
    have hroles1 : collectOpRoles form.operands =
        some [if isMem then .mem else if w == .W8 then .reg8B else .regvB] := by
      simpa [d, rmGrpDesc] using hroles
    obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 hroles1
    have hpre := prefix_fields_of_final hfin
    have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
        o0.width = (if w == .W8 then "b" else "v") :=
      fun _ _ m hm =>
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
          (rmGrpDesc_memWidth hic hop8.2.2 hopV.2.2 _ _)
    have hrmM : xedRmMatches rm o0 env₂ pc (encodePacket pkt).length labels :=
      rmMatches_of_roleOp hfin rfl rfl rfl rfl hr ho0 hmw0 (fun _ _ => hrip)
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
      o0, hopsEq, hrmM⟩

/-! ## 4. Shift (`ROL`/`ROR`/`SHL`/`SHR`/`SAR`) Soundness -/

theorem shift_body_len_eq (ic : String) (grp : BitVec 3) (w : Width) (dst : Dst w)
    (cnt : ShiftCountExpr) (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32))
    (p1 p2 : EncPacket)
    (h1 : (do
      let d ← resolveRm rr1 0 dst
      let (op, imm) ← match cnt with
        | .cl => .ok (if w == Width.W8 then (0xD2 : UInt8) else 0xD3, Imm.none)
        | .imm8 c => do
          let v ← resolveImm8Const "shift count" c
          if v == 1#8 then .ok (if w == Width.W8 then (0xD0 : UInt8) else 0xD1, Imm.none)
          else .ok (if w == Width.W8 then (0xC0 : UInt8) else 0xC1, Imm.u8 v)
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w false false d,
          opcodes := [op], modrm? := some (grp, d), imm := imm }) = .ok p1)
    (h2 : (do
      let d ← resolveRm rr2 0 dst
      let (op, imm) ← match cnt with
        | .cl => .ok (if w == Width.W8 then (0xD2 : UInt8) else 0xD3, Imm.none)
        | .imm8 c => do
          let v ← resolveImm8Const "shift count" c
          if v == 1#8 then .ok (if w == Width.W8 then (0xD0 : UInt8) else 0xD1, Imm.none)
          else .ok (if w == Width.W8 then (0xC0 : UInt8) else 0xC1, Imm.u8 v)
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w false false d,
          opcodes := [op], modrm? := some (grp, d), imm := imm }) = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  dsimp only [bind, Except.bind] at h1 h2
  cases hd1 : resolveRm rr1 0 dst with
  | error _ => rw [hd1] at h1; cases h1
  | ok d1 =>
    cases hd2 : resolveRm rr2 0 dst with
    | error _ => rw [hd2] at h2; cases h2
    | ok d2 =>
      rw [hd1] at h1; rw [hd2] at h2
      have hs := resolveRm_shape_eq hd1 hd2
      cases cnt with
      | cl =>
        simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2
        exact encodePacket_shape_len_eq
          (resolveRm_mkLegacySpine_len_eq w false false false d1 d2 false false
            (by rw [hs.1, hs.2.1]))
          rfl rfl (hs.2.2.2.1 _) rfl
      | imm8 c =>
        dsimp only at h1 h2
        cases hv : resolveImm8Const "shift count" c with
        | error _ => rw [hv] at h1; cases h1
        | ok v =>
          rw [hv] at h1 h2; dsimp only at h1 h2
          cases hv1 : (v == 1#8) <;>
            simp only [hv1, ↓reduceIte, Bool.false_eq_true, Except.ok.injEq] at h1 h2 <;>
            (subst h1; subst h2
             exact encodePacket_shape_len_eq
               (resolveRm_mkLegacySpine_len_eq w false false false d1 d2 false false
                 (by rw [hs.1, hs.2.1]))
               rfl rfl (hs.2.2.2.1 _) rfl)

theorem encodeShiftOp_sound {ic : String} {grp : BitVec 3} {w : Width} {dst : Dst w}
    {cnt : ShiftCountExpr} {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {p : EncPacket} {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"])
    (hhas : ∀ w8 isMem isCl isOne, hasFormSpec (shiftDesc ic grp.toNat w8 isMem isCl isOne) = true)
    (h : encodeShiftOp ic grp w dst cnt resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels ∧ xedShiftMatches cnt o1 := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (shift_body_len_eq ic grp w dst cnt)
  dsimp only [bind, Except.bind] at hk
  cases hd : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 dst with
  | error _ => rw [hd] at hk; cases hk
  | ok pRm =>
    rw [hd] at hk; dsimp only at hk
    have hvd := validRm_of_resolveRm hd
    let isMem := isMemRm pRm
    cases cnt with
    | cl =>
      simp only [Except.ok.injEq] at hk; subst hk
      let d := shiftDesc ic grp.toNat (w == .W8) isMem true false
      let pkt : EncPacket :=
        { iclass := ic, spine := mkLegacySpine w false false pRm,
          opcodes := [if w == .W8 then (0xD2 : UInt8) else 0xD3],
          modrm? := some (grp, pRm), imm := .none }
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
        encodePacket_len_bounds (by simp [pkt])
          (by
            have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
              (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
                (rmNeed8 w pRm || false))
              (by cases (w == .W16) <;> decide)
            simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
              Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            omega)
          (by simp [pkt, encodeImm])
          (fun _ => by
            have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
              (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
                (rmNeed8 w pRm || false))
              (by cases (w == .W16) <;> decide)
            simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton, List.length_nil,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            omega)
      have hval : validPacket pkt = true :=
        validPacket_legacy_std ⟨_, _, _, rfl⟩
          (fun b0 br h0 => by
            simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
            cases hw8 : (w == .W8) <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact ⟨by decide, fun hc => by cases hc⟩
            · exact ⟨by decide, fun hc => by cases hc⟩)
          (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
          (fun g rm0 hm => by
            simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
            rw [← hm.2]; exact hvd) hlen
      have hmat : PacketMatchesDesc pkt false false d = true := by
        apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
        · cases hw8 : (w == .W8) <;>
            simp [d, shiftDesc, pkt, hw8, expectedLegacyMap]
        · rfl
        · simp [d, shiftDesc]; exact option_elim_const_true _
        · exact Or.inl rfl
        · cases (w == .W8) <;> rfl
        · rfl
        · cases pRm <;> simp [pkt, d, shiftDesc, isMem, isMemRm]
        · rfl
      obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
        encodePacket_decodes_of_desc_w tail (hhas _ _ _ _) hval hmat (fun hc => by cases hc)
      have hroles2 : collectOpRoles form.operands =
          some [if isMem then .mem else if w == .W8 then .reg8B else .regvB, .cl] := by
        simpa [d, shiftDesc] using hroles
      obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
      have hpre := prefix_fields_of_final hfin
      have hoszRep := hpre.2.2.2.1 _ _ _ rfl
      have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
          o0.width = (if w == .W8 then "b" else "v") :=
        fun _ _ m hm =>
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
            (shiftDesc_memWidth _ _ _ _ _ hic)
      exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
        o0, o1, hopsEq,
        rmMatches_of_roleOp hfin rfl rfl rfl rfl hd ho0 hmw0 (fun _ _ => hrip), ho1⟩
    | imm8 c =>
      dsimp only at hk
      cases hv : resolveImm8Const "shift count" c with
      | error _ => rw [hv] at hk; cases hk
      | ok v =>
        rw [hv] at hk; dsimp only at hk
        obtain ⟨n, hev, hge, hlt, hvn⟩ := resolveImm8Const_spec hv
        by_cases h1 : v == 1#8
        · have hv1 : v = 1#8 := beq_iff_eq.mp h1
          have hn1 : n.toNat = 1 := by rw [← hvn, hv1]; rfl
          simp only [h1, ↓reduceIte, Except.ok.injEq] at hk; subst hk
          let d := shiftDesc ic grp.toNat (w == .W8) isMem false true
          let pkt : EncPacket :=
            { iclass := ic, spine := mkLegacySpine w false false pRm,
              opcodes := [if w == .W8 then (0xD0 : UInt8) else 0xD1], modrm? := some (grp, pRm),
              imm := .none }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by
                have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
                    (rmNeed8 w pRm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                omega)
              (by simp [pkt, encodeImm])
              (fun _ => by
                have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
                    (rmNeed8 w pRm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton, List.length_nil,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                cases hw8 : (w == .W8) <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨by decide, fun hc => by cases hc⟩
                · exact ⟨by decide, fun hc => by cases hc⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvd) hlen
          have hmat : PacketMatchesDesc pkt true false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
            · cases hw8 : (w == .W8) <;>
                simp [d, shiftDesc, pkt, hw8, expectedLegacyMap]
            · rfl
            · simp [d, shiftDesc]; exact option_elim_const_true _
            · exact Or.inl rfl
            · cases (w == .W8) <;> rfl
            · rfl
            · cases pRm <;> simp [pkt, d, shiftDesc, isMem, isMemRm]
            · simp [pkt, d, shiftDesc]
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hhas _ _ _ _) hval hmat (fun _ => rfl)
          have hroles2 : collectOpRoles form.operands =
              some [if isMem then .mem else if w == .W8 then .reg8B else .regvB, .imm] := by
            simpa [d, shiftDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          rcases ho1 with ⟨ivVal, hivEq, huimm⟩
          have himm1 : env₂.get "UIMM0" = 1 := hfin.2.2.2.2.2
          have hpre := prefix_fields_of_final hfin
          have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
              o0.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                (shiftDesc_memWidth _ _ _ _ _ hic)
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, hopsEq,
            rmMatches_of_roleOp hfin rfl rfl rfl rfl hd ho0 hmw0 (fun _ _ => hrip),
            ⟨n, hev, hge, hlt, by rw [hivEq, huimm, himm1, hn1]⟩⟩
        · have h1f : (v == 1#8) = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hk; subst hk
          let d := shiftDesc ic grp.toNat (w == .W8) isMem false false
          let pkt : EncPacket :=
            { iclass := ic, spine := mkLegacySpine w false false pRm,
              opcodes := [if w == .W8 then (0xC0 : UInt8) else 0xC1], modrm? := some (grp, pRm),
              imm := .u8 v }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by
                have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
                    (rmNeed8 w pRm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                omega)
              (by simp [pkt, encodeImm])
              (fun _ => by
                have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) false (rmRexXB pRm).1 (rmRexXB pRm).2
                    (rmNeed8 w pRm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                cases hw8 : (w == .W8) <;> simp only [↓reduceIte, Bool.false_eq_true]
                · exact ⟨by decide, fun hc => by cases hc⟩
                · exact ⟨by decide, fun hc => by cases hc⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvd) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
            · cases hw8 : (w == .W8) <;>
                simp [d, shiftDesc, pkt, hw8, expectedLegacyMap]
            · rfl
            · simp [d, shiftDesc]; exact option_elim_const_true _
            · exact Or.inl rfl
            · cases (w == .W8) <;> rfl
            · rfl
            · cases pRm <;> simp [pkt, d, shiftDesc, isMem, isMemRm]
            · rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hhas _ _ _ _) hval hmat (fun hc => by cases hc)
          have hroles2 : collectOpRoles form.operands =
              some [if isMem then .mem else if w == .W8 then .reg8B else .regvB, .imm] := by
            simpa [d, shiftDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          rcases ho1 with ⟨ivVal, hivEq, huimm⟩
          have himmU := hfin.2.2.2.2.2
          simp only [ImmEnvAt, pkt] at himmU
          have hpre := prefix_fields_of_final hfin
          have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
              o0.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                (shiftDesc_memWidth _ _ _ _ _ hic)
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, hopsEq,
            rmMatches_of_roleOp hfin rfl rfl rfl rfl hd ho0 hmw0 (fun _ _ => hrip),
            ⟨n, hev, hge, hlt, by rw [hivEq, huimm, himmU.1, hvn]⟩⟩

/-! ## 5. DoubleShift (`SHLD`/`SHRD`) & BMI2 (`SHLX`/`SARX`/`SHRX`) Soundness -/

theorem doubleShift_body_len_eq (ic : String) (opCl opImm : UInt8) (w : Width)
    (dst : Dst w) (rs : Reg64) (cnt : ShiftCountExpr)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket)
    (h1 : (do
      let d ← resolveRm rr1 0 dst
      let (op2, imm) ← match cnt with
        | .cl => .ok (opCl, Imm.none)
        | .imm8 c => do .ok (opImm, Imm.u8 (← resolveImm8Const "shift count" c))
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w false (regHi1 rs) d,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rs, d), imm := imm }) = .ok p1)
    (h2 : (do
      let d ← resolveRm rr2 0 dst
      let (op2, imm) ← match cnt with
        | .cl => .ok (opCl, Imm.none)
        | .imm8 c => do .ok (opImm, Imm.u8 (← resolveImm8Const "shift count" c))
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w false (regHi1 rs) d,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rs, d), imm := imm }) = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  dsimp only [bind, Except.bind] at h1 h2
  cases hd1 : resolveRm rr1 0 dst with
  | error _ => rw [hd1] at h1; cases h1
  | ok d1 =>
    cases hd2 : resolveRm rr2 0 dst with
    | error _ => rw [hd2] at h2; cases h2
    | ok d2 =>
      rw [hd1] at h1; rw [hd2] at h2
      have hs := resolveRm_shape_eq hd1 hd2
      cases cnt with
      | cl =>
        simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2
        exact encodePacket_shape_len_eq
          (resolveRm_mkLegacySpine_len_eq w false (regHi1 rs) (regHi1 rs) d1 d2 false false
            (by rw [hs.1, hs.2.1]))
          rfl rfl (hs.2.2.2.1 _) rfl
      | imm8 c =>
        dsimp only at h1 h2
        cases hv : resolveImm8Const "shift count" c with
        | error _ => rw [hv] at h1; cases h1
        | ok v =>
          rw [hv] at h1 h2; simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2
          exact encodePacket_shape_len_eq
            (resolveRm_mkLegacySpine_len_eq w false (regHi1 rs) (regHi1 rs) d1 d2 false false
              (by rw [hs.1, hs.2.1]))
            rfl rfl (hs.2.2.2.1 _) rfl

theorem encodeDoubleShiftOp_sound {ic : String} {opCl opImm : UInt8}
    {w : Width} {dst : Dst w} {src : Reg w} {cnt : ShiftCountExpr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"])
    (hhas : ∀ isMem isCl, hasFormSpec (doubleShiftDesc ic opCl opImm isMem isCl) = true)
    (hopCl : opCl ≠ 0x38 ∧ opCl ≠ 0x3A ∧ ¬(0x90 ≤ opCl.toNat ∧ opCl.toNat ≤ 0x9F))
    (hopImm : opImm ≠ 0x38 ∧ opImm ≠ 0x3A ∧ ¬(0x90 ≤ opImm.toNat ∧ opImm.toNat ≤ 0x9F))
    (h : encodeDoubleShiftOp ic opCl opImm w dst src cnt resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    w ≠ .W8 ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels ∧
        (∃ nm, o1.reg? = some nm ∧ xedRegMatches src nm) ∧
        xedShiftMatches cnt o2 := by
  unfold encodeDoubleShiftOp at h
  by_cases hw8 : w = .W8
  · subst hw8; simp only [width_beq_refl .W8, ↓reduceIte] at h; cases h
  · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
    simp only [hw8f, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hrs : resolveReg64 src with
    | error _ => rw [hrs] at h; cases h
    | ok rs =>
      rw [hrs] at h; dsimp only at h
      obtain ⟨_, _, hk⟩ := withRipEst_spec h (doubleShift_body_len_eq ic opCl opImm w dst rs cnt)
      try dsimp only [bind, Except.bind] at hk
      cases hd : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 dst with
      | error _ => rw [hd] at hk; cases hk
      | ok pRm =>
        rw [hd] at hk; dsimp only at hk
        have hvd := validRm_of_resolveRm hd
        let isMem := isMemRm pRm
        cases cnt with
        | cl =>
          simp only [Except.ok.injEq] at hk; subst hk
          let d := doubleShiftDesc ic opCl opImm isMem true
          let pkt : EncPacket :=
            { iclass := ic, spine := mkLegacySpine w false (regHi1 rs) pRm,
              opcodes := [0x0F, opCl], modrm? := some (regLo3 rs, pRm), imm := .none }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by
                have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rs) (rmRexXB pRm).1 (rmRexXB pRm).2
                    (rmNeed8 w pRm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, List.length_cons, List.length_nil,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                omega)
              (by simp [pkt, encodeImm])
              (fun _ => by
                have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rs) (rmRexXB pRm).1 (rmRexXB pRm).2
                    (rmNeed8 w pRm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, encodeImm, List.length_cons, List.length_nil,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                exact ⟨by decide, fun _ => by simp⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvd) hlen
          have hmap : d.mapNo = expectedLegacyMap pkt.opcodes := by
            simp only [d, doubleShiftDesc, pkt]
            exact (expectedLegacyMap_0f _ ⟨hopCl.1, hopCl.2.1⟩).symm
          have hmat : PacketMatchesDesc pkt false false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl hmap rfl
              (by simp [d, doubleShiftDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
              (by cases pRm <;> simp [pkt, d, doubleShiftDesc, isMem, isMemRm]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hhas _ _) hval hmat (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [if isMem then .mem else .regvB, .regvR, .cl] := by
            simpa [d, doubleShiftDesc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hpre := prefix_fields_of_final hfin
          have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
              o0.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                ((doubleShiftDesc_memWidth _ _ hic hopCl.2.2 hopImm.2.2).trans (by simp [hw8f]))
          refine ⟨hw8, _, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, o2, hopsEq,
            rmMatches_of_roleOp hfin rfl rfl rfl rfl hd (by simpa [hw8f] using ho0) hmw0
              (fun _ _ => hrip),
            regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrs (fun hw => absurd hw hw8)
              (by simpa [hw8f] using ho1), ho2⟩
        | imm8 c =>
          dsimp only at hk
          cases hv : resolveImm8Const "shift count" c with
          | error _ => rw [hv] at hk; cases hk
          | ok v =>
            rw [hv] at hk; simp only [Except.ok.injEq] at hk; subst hk
            obtain ⟨n, hev, hge, hlt, hvn⟩ := resolveImm8Const_spec hv
            let d := doubleShiftDesc ic opCl opImm isMem false
            let pkt : EncPacket :=
              { iclass := ic, spine := mkLegacySpine w false (regHi1 rs) pRm,
                opcodes := [0x0F, opImm], modrm? := some (regLo3 rs, pRm), imm := .u8 v }
            have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
              encodePacket_len_bounds (by simp [pkt])
                (by
                  have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                    (rex? := mkRex? (w == .W64) (regHi1 rs) (rmRexXB pRm).1 (rmRexXB pRm).2
                      (rmNeed8 w pRm || false))
                    (by cases (w == .W16) <;> decide)
                  simp only [pkt, mkLegacySpine, List.length_cons, List.length_nil,
                    Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                  omega)
                (by simp [pkt, encodeImm])
                (fun _ => by
                  have hsp := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                    (rex? := mkRex? (w == .W64) (regHi1 rs) (rmRexXB pRm).1 (rmRexXB pRm).2
                      (rmNeed8 w pRm || false))
                    (by cases (w == .W16) <;> decide)
                  simp only [pkt, mkLegacySpine, encodeImm, List.length_cons, List.length_nil,
                    Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                  omega)
            have hval : validPacket pkt = true :=
              validPacket_legacy_std ⟨_, _, _, rfl⟩
                (fun b0 br h0 => by
                  simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                  exact ⟨by decide, fun _ => by simp⟩)
                (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
                (fun g rm0 hm => by
                  simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                  rw [← hm.2]; exact hvd) hlen
            have hmap : d.mapNo = expectedLegacyMap pkt.opcodes := by
              simp only [d, doubleShiftDesc, pkt]
              exact (expectedLegacyMap_0f _ ⟨hopImm.1, hopImm.2.1⟩).symm
            have hmat : PacketMatchesDesc pkt false false d = true := by
              apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl hmap rfl
                (by simp [d, doubleShiftDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
                (by cases pRm <;> simp [pkt, d, doubleShiftDesc, isMem, isMemRm]) rfl
            obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
              encodePacket_decodes_of_desc_w tail (hhas _ _) hval hmat (fun hc => by cases hc)
            have hroles3 : collectOpRoles form.operands =
                some [if isMem then .mem else .regvB, .regvR, .imm] := by
              simpa [d, doubleShiftDesc] using hroles
            obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
            rcases ho2 with ⟨ivVal, hivEq, huimm⟩
            have himmU := hfin.2.2.2.2.2
            simp only [ImmEnvAt, pkt] at himmU
            have hpre := prefix_fields_of_final hfin
            have hoszRep := hpre.2.2.2.1 _ _ _ rfl
            have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
                o0.width = (if w == .W8 then "b" else "v") :=
              fun _ _ m hm =>
                (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                  ((doubleShiftDesc_memWidth _ _ hic hopCl.2.2 hopImm.2.2).trans (by simp [hw8f]))
            refine ⟨hw8, _, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
              o0, o1, o2, hopsEq,
              rmMatches_of_roleOp hfin rfl rfl rfl rfl hd (by simpa [hw8f] using ho0) hmw0
                (fun _ _ => hrip),
              regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrs (fun hw => absurd hw hw8)
                (by simpa [hw8f] using ho1),
              ⟨n, hev, hge, hlt, by rw [hivEq, huimm, himmU.1, hvn]⟩⟩

theorem bmi2_body_len_eq (ic : String) (pp : BitVec 2) (w : Width) (rd r2 : Reg64)
    (src1 : RegOrMem w) (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket)
    (h1 : (do
      let s1 ← resolveRm rr1 0 src1
      let (xBit, bBit) := rmRexXB s1
      @Except.ok String EncPacket
        { iclass := ic, spine := .vex3 (regHi1 rd) xBit bBit 2#5 (w == Width.W64) (encReg64 r2) pp,
          opcodes := [0xF7], modrm? := some (regLo3 rd, s1) }) = .ok p1)
    (h2 : (do
      let s1 ← resolveRm rr2 0 src1
      let (xBit, bBit) := rmRexXB s1
      @Except.ok String EncPacket
        { iclass := ic, spine := .vex3 (regHi1 rd) xBit bBit 2#5 (w == Width.W64) (encReg64 r2) pp,
          opcodes := [0xF7], modrm? := some (regLo3 rd, s1) }) = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 src1 with
  | error _ => rw [hs1] at h1; cases h1
  | ok s1 =>
    cases hs2 : resolveRm rr2 0 src1 with
    | error _ => rw [hs2] at h2; cases h2
    | ok s2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have hs := resolveRm_shape_eq hs1 hs2
      exact encodePacket_shape_len_eq rfl rfl rfl (hs.2.2.2.1 _) rfl

theorem encodeBmi2ShiftOp_sound {ic : String} {pp : BitVec 2} {w : Width}
    {dst : Reg w} {src1 : RegOrMem w} {src2 : Reg w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hic : ic ∈ ["SHLX", "SARX", "SHRX"])
    (hhas : ∀ isMem, hasFormSpec (bmi2Desc ic (decodeVexPp pp.toNat) (w == .W64) isMem) = true)
    (h : encodeBmi2ShiftOp ic pp w dst src1 src2 resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    (w = .W32 ∨ w = .W64) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm) ∧
        xedFixedRmMatches src1 o1 x.env pc (encodePacket p).length labels ∧
        (∃ nm, o2.reg? = some nm ∧ xedRegMatches src2 nm) := by
  unfold encodeBmi2ShiftOp at h
  by_cases hw32_64 : w = .W32 ∨ w = .W64
  · have hok : (w != .W32 && w != .W64) = false := by
      rcases hw32_64 with rfl | rfl <;> decide
    simp only [hok, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hrd : resolveReg64 dst with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h; dsimp only at h
      cases hr2 : resolveReg64 src2 with
      | error _ => rw [hr2] at h; cases h
      | ok r2 =>
        rw [hr2] at h; dsimp only at h
        obtain ⟨_, _, hk⟩ := withRipEst_spec h (bmi2_body_len_eq ic pp w rd r2 src1)
        try dsimp only [bind, Except.bind] at hk
        cases hs1 : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src1 with
        | error _ => rw [hs1] at hk; cases hk
        | ok pS1 =>
          rw [hs1] at hk; simp only [Except.ok.injEq] at hk; subst hk
          have hvs1 := validRm_of_resolveRm hs1
          let isMem := isMemRm pS1
          let d := bmi2Desc ic (decodeVexPp pp.toNat) (w == .W64) isMem
          let pkt : EncPacket :=
            { iclass := ic,
              spine := .vex3 (regHi1 rd) (rmRexXB pS1).1 (rmRexXB pS1).2 2#5 (w == .W64)
                (encReg64 r2) pp,
              opcodes := [0xF7], modrm? := some (regLo3 rd, pS1) }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt]) (by simp [pkt, encodeSpine])
              (by simp [pkt, encodeImm]) (fun _ => by simp [pkt, encodeSpine, encodeImm])
          have hval : validPacket pkt = true :=
            validPacket_vex3_std ⟨_, _, _, _, _, _, _, rfl⟩ (by simp [pkt]) rfl
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvs1) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            apply packetMatchesDesc_vex3 rfl rfl rfl rfl rfl rfl (by simp [d, bmi2Desc]) rfl
              (Or.inl rfl) (Or.inl rfl) rfl rfl
              (by cases pS1 <;> simp [pkt, d, bmi2Desc, isMem, isMemRm]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hhas isMem) hval hmat (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [if w == .W64 then .reg64R else .reg32R,
                if isMem then .mem else if w == .W64 then .reg64B else .reg32B,
                if w == .W64 then .reg64N else .reg32N] := by
            simpa [d, bmi2Desc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vex3_fields_of_final hfin rfl rfl (by rfl : pkt.spine = _)
          have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rd, pS1) from rfl] at hmf
          have ho0M : ∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm := by
            rcases hw32_64 with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
                ⟨rfl, ho0, hvf.2.1, hmf.2.1⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
                ⟨rfl, ho0, hvf.2.1, hmf.2.1⟩
          have hmw1 : ∀ ma, pS1 = .mem ma → ∀ mem, o1.mem? = some mem →
              o1.width = (if w == .W64 then "q" else "d") :=
            fun _ _ mem hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (bmi2Desc_memWidth hic)
          have ho1M := rmMatches_of_fixedW_vex3 hfin rfl rfl hw32_64 rfl rfl rfl hs1 ho1 hmw1 hrip
          have ho2M : ∃ nm, o2.reg? = some nm ∧ xedRegMatches src2 nm := by
            rcases hw32_64 with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32N) (resolveReg64_spec hr2)
                ⟨rfl, ho2, hvf.2.2.2.2.1, hvf.2.2.2.2.2⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64N) (resolveReg64_spec hr2)
                ⟨rfl, ho2, hvf.2.2.2.2.1, hvf.2.2.2.2.2⟩
          have hpre := prefix_fields_of_final hfin
          have hoszRep := hpre.2.2.2.2 _ _ _ _ _ _ _ rfl
          exact ⟨hw32_64, _, hxd, rfl, rfl,
            hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, o2, hopsEq,
            ho0M, ho1M, ho2M⟩
  · have hbad : (w != .W32 && w != .W64) = true := by
      cases w with
      | W8 => decide
      | W16 => decide
      | W32 => exact absurd (Or.inl rfl) hw32_64
      | W64 => exact absurd (Or.inr rfl) hw32_64
    simp only [hbad, ↓reduceIte] at h; cases h

/-! ## 6. Bitcnt (`POPCNT`/`TZCNT`/`LZCNT`) & ADX (`ADCX`/`ADOX`) Soundness -/

theorem twoByte0f_body_len_eq (ic : String) (hF3 : Bool) (op2 : UInt8) (w : Width)
    (rd : Reg64) (s : RegOrMem w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket)
    (h1 : (do
      let srm ← resolveRm rr1 0 s
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w hF3 (regHi1 rd) srm,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rd, srm) }) = .ok p1)
    (h2 : (do
      let srm ← resolveRm rr2 0 s
      @Except.ok String EncPacket
        { iclass := ic, spine := mkLegacySpine w hF3 (regHi1 rd) srm,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rd, srm) }) = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 s with
  | error _ => rw [hs1] at h1; cases h1
  | ok s1 =>
    cases hs2 : resolveRm rr2 0 s with
    | error _ => rw [hs2] at h2; cases h2
    | ok s2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have hs := resolveRm_shape_eq hs1 hs2
      exact encodePacket_shape_len_eq
        (resolveRm_mkLegacySpine_len_eq w hF3 (regHi1 rd) (regHi1 rd) s1 s2 false false
          (by rw [hs.1, hs.2.1]))
        rfl rfl (hs.2.2.2.1 _) rfl

theorem encodeBitcntOp_sound {ic : String} {op2 : UInt8} {w : Width}
    {dst : Reg w} {src : RegOrMem w} {rd : Reg64}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hic : ic ∉ ["LEA", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"])
    (hhas : ∀ isMem, hasFormSpec (bitcntDesc ic op2 isMem) = true)
    (hop2 : op2 ≠ 0x38 ∧ op2 ≠ 0x3A ∧ ¬(0x90 ≤ op2.toNat ∧ op2.toNat ≤ 0x9F))
    (hw8 : w ≠ .W8)
    (hrd : resolveReg64 dst = .ok rd)
    (h : withRipEst (fun rr => do
      let srm ← resolveRm rr 0 src
      .ok { iclass := ic, spine := mkLegacySpine w true (regHi1 rd) srm,
            opcodes := [0x0F, op2], modrm? := some (regLo3 rd, srm) }) resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 3 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm) ∧
        xedRmMatches src o1 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (twoByte0f_body_len_eq ic true op2 w rd src)
  dsimp only [bind, Except.bind] at hk
  cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src with
  | error _ => rw [hs] at hk; cases hk
  | ok pS =>
    rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
    have hvs := validRm_of_resolveRm hs
    let isMem := isMemRm pS
    let d := bitcntDesc ic op2 isMem
    let pkt : EncPacket :=
      { iclass := ic, spine := mkLegacySpine w true (regHi1 rd) pS,
        opcodes := [0x0F, op2], modrm? := some (regLo3 rd, pS) }
    have hspLen : (encodeSpine (mkLegacySpine w true (regHi1 rd) pS)).length ≤ 3 :=
      encodeSpine_legacy_length_le_3 _ _ _
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by simp only [pkt, List.length_cons, List.length_nil, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte]; omega)
        (by simp [pkt, encodeImm])
        (fun _ => by simp only [pkt, encodeImm, List.length_cons, List.length_nil,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by
          simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
          exact ⟨by decide, fun _ => by simp⟩)
        (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
        (fun g rm0 hm => by
          simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm; rw [← hm.2]; exact hvs) hlen
    have hmap : d.mapNo = expectedLegacyMap pkt.opcodes := by
      simp only [d, bitcntDesc, pkt]
      exact (expectedLegacyMap_0f _ ⟨hop2.1, hop2.2.1⟩).symm
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl hmap rfl
        (by simp [d, bitcntDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
        (by cases pS <;> simp [pkt, d, bitcntDesc, isMem, isMemRm]) rfl
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail (hhas isMem) hval hmat (fun hc => by cases hc)
    have hroles2 : collectOpRoles form.operands =
        some [.regvR, if isMem then .mem else .regvB] := by
      simpa [d, bitcntDesc] using hroles
    obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
    have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
    have hpre := prefix_fields_of_final hfin
    have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have hmw1 : ∀ ma, pS = .mem ma → ∀ m, o1.mem? = some m →
        o1.width = (if w == .W8 then "b" else "v") :=
      fun _ _ m hm =>
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
          ((bitcntDesc_memWidth _ hic hop2.2.2).trans (by simp [hw8f]))
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
      o0, o1, hopsEq,
      regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd (fun hw => absurd hw hw8)
        (by simpa [hw8f] using ho0),
      rmMatches_of_roleOp hfin rfl rfl rfl rfl hs (by simpa [hw8f] using ho1) hmw1
        (fun _ _ => hrip)⟩

theorem adx_body_len_eq (isO : Bool) (w : Width) (rd : Reg64) (s : RegOrMem w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket)
    (h1 : (do
      let srm ← resolveRm rr1 0 s
      let (x, b) := rmRexXB srm
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b false
      @Except.ok String EncPacket
        { iclass := if isO then "ADOX" else "ADCX", spine := .legacy (!isO) isO rex,
          opcodes := [0x0F, 0x38, 0xF6], modrm? := some (regLo3 rd, srm) }) = .ok p1)
    (h2 : (do
      let srm ← resolveRm rr2 0 s
      let (x, b) := rmRexXB srm
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b false
      @Except.ok String EncPacket
        { iclass := if isO then "ADOX" else "ADCX", spine := .legacy (!isO) isO rex,
          opcodes := [0x0F, 0x38, 0xF6], modrm? := some (regLo3 rd, srm) }) = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 s with
  | error _ => rw [hs1] at h1; cases h1
  | ok s1 =>
    cases hs2 : resolveRm rr2 0 s with
    | error _ => rw [hs2] at h2; cases h2
    | ok s2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have hs := resolveRm_shape_eq hs1 hs2
      have hspLen : (encodeSpine (.legacy (!isO) isO
          (mkRex? (w == .W64) (regHi1 rd) (rmRexXB s1).1 (rmRexXB s1).2 false))).length =
          (encodeSpine (.legacy (!isO) isO
            (mkRex? (w == .W64) (regHi1 rd) (rmRexXB s2).1 (rmRexXB s2).2 false))).length := by
        rw [hs.1]
      exact encodePacket_shape_len_eq hspLen rfl rfl (hs.2.2.2.1 _) rfl

theorem encodeAdxOp_sound {isO : Bool} {w : Width} {dst : Reg w} {src : RegOrMem w} {rd : Reg64}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hw32_64 : w = .W32 ∨ w = .W64) (hrd : resolveReg64 dst = .ok rd)
    (h : withRipEst (fun rr => do
      let srm ← resolveRm rr 0 src
      let (x, b) := rmRexXB srm
      let rex := mkRex? (w == .W64) (regHi1 rd) x b false
      .ok { iclass := if isO then "ADOX" else "ADCX", spine := .legacy (!isO) isO rex,
            opcodes := [0x0F, 0x38, 0xF6], modrm? := some (regLo3 rd, srm) }) resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (if isO then "ADOX" else "ADCX") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = (if isO then 3 else 0) ∧
      x.env.get "OSZ" = (if isO then 0 else 1) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm) ∧
        xedFixedRmMatches src o1 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (adx_body_len_eq isO w rd src)
  dsimp only [bind, Except.bind] at hk
  cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src with
  | error _ => rw [hs] at hk; cases hk
  | ok pS =>
    rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
    have hvs := validRm_of_resolveRm hs
    let isMem := isMemRm pS
    let d := adxDesc isO (w == .W64) isMem
    let pkt : EncPacket :=
      { iclass := if isO then "ADOX" else "ADCX",
        spine := .legacy (!isO) isO
          (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 false),
        opcodes := [0x0F, 0x38, 0xF6], modrm? := some (regLo3 rd, pS) }
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by
          have hsp := encodeSpine_legacy_length_le_2 (h66 := !isO) (hF3 := isO)
            (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 false)
            (by cases isO <;> decide)
          simp only [pkt, List.length_cons, List.length_nil, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at hsp ⊢
          omega)
        (by simp [pkt, encodeImm])
        (fun _ => by
          have hsp := encodeSpine_legacy_length_le_2 (h66 := !isO) (hF3 := isO)
            (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 false)
            (by cases isO <;> decide)
          simp only [pkt, encodeImm, List.length_cons, List.length_nil, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at hsp ⊢
          omega)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by
          simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
          exact ⟨by decide, fun _ => by simp⟩)
        (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
        (fun g rm0 hm => by
          simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm; rw [← hm.2]; exact hvs) hlen
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl
      · cases isO <;> rfl
      · rcases hw32_64 with rfl | rfl
        · simp only [d, adxDesc, width_beq_false_of_ne (by decide : Width.W32 ≠ .W64), mkRex?]
          by_cases hc : (false || regHi1 rd || (rmRexXB pS).1 || (rmRexXB pS).2 || false) = true
          · simp only [hc, ↓reduceIte]; rfl
          · have hcf := Bool.eq_false_iff.mpr hc
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]; rfl
        · simp only [d, adxDesc, width_beq_refl .W64, mkRex?, Bool.true_or, ↓reduceIte]; rfl
      · exact Or.inl rfl
      · rfl
      · rfl
      · cases pS <;> simp [pkt, d, adxDesc, isMem, isMemRm]
      · rfl
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail (hasFormSpec_adx _ _ _) hval hmat (fun hc => by cases hc)
    have hroles2 : collectOpRoles form.operands =
        some [if w == .W64 then .reg64R else .reg32R,
          if isMem then .mem else if w == .W64 then .reg64B else .reg32B] := by
      simpa [d, adxDesc] using hroles
    obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
    have hrex := rexr_of_legacy_mkRex hfin
      (show pkt.spine = .legacy (!isO) isO
        (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 false) from rfl)
    have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rd, pS) from rfl] at hmf
    have ho0M : ∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm := by
      rcases hw32_64 with rfl | rfl
      · exact roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
          ⟨rfl, ho0, hrex.1, hmf.2.1⟩
      · exact roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
          ⟨rfl, ho0, hrex.1, hmf.2.1⟩
    have hmw1 : ∀ ma, pS = .mem ma → ∀ m, o1.mem? = some m →
        o1.width = (if w == .W64 then "q" else "d") :=
      fun _ _ m hm =>
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (adxDesc_memWidth ..)
    have ho1M := rmMatches_of_fixedW_legacy hfin rfl rfl hw32_64
      (show pkt.spine = .legacy (!isO) isO (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1
        (rmRexXB pS).2 false) from rfl) rfl hs ho1 hmw1 hrip
    have hpre := prefix_fields_of_final hfin
    have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2,
      by rw [hoszRep.1]; cases isO <;> rfl, o0, o1, hopsEq, ho0M, ho1M⟩

end LeanQbe.T.Amd64.AsmV2
