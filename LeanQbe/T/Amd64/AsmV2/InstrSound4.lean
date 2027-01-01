module

public import LeanQbe.T.Amd64.AsmV2.InstrSound

/-!
# Per-Family Instruction Encoding Soundness, Part 4 (`InstrSound4`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves `XedKrakenDecodeRel` soundness for:
1. `MOVZX` (`encodeMovzxOp`)
2. `SETcc`, `CMOVcc`, `LEA`
3. `TEST` (`encodeTestOp`)
4. 2-operand `IMUL` (`encodeImul2Op`)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64


/-! ## 1. Descriptor Definitions & Kernel Verification (`MOVZX`, `SETcc`, `CMOVcc`, `LEA`, `TEST`,
`IMUL`) -/

@[expose] def movzxDesc (isW16 isW64 isMem : Bool) : XedFormDesc :=
  if !isW16 then
    ⟨⟨"MOVZX", false, [0x0F, 0xB6], none, some (!isMem), none, none, false, none, 0, .none⟩,
      1, false, false, false, [.regvR, if isMem then .mem else .reg8B]⟩
  else if !isMem then
    ⟨⟨"MOVZX", false, [0x0F, 0xB7], none, some true, none, none, false, none, 0, .none⟩,
      1, false, false, false, [.regvR, .reg16B]⟩
  else if isW64 then
    ⟨⟨"MOVZX", false, [0x0F, 0xB7], none, some false, none, none, false, some true, 0, .none⟩,
      1, false, false, false, [.reg64R, .mem]⟩
  else
    ⟨⟨"MOVZX", false, [0x0F, 0xB7], none, some false, none,
        some false, false, some false, 0, .none⟩,
      1, false, false, false, [.reg32R, .mem]⟩

@[expose] def setccDesc (cc : CondCode) (isMem : Bool) : XedFormDesc :=
  ⟨⟨"SET" ++ condIclass cc, false, [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)],
      none, some (!isMem), none, none, false, none, 0, .none⟩,
    1, false, false, false, [if isMem then .mem else .reg8B]⟩

@[expose] def cmovccDesc (cc : CondCode) (isMem : Bool) : XedFormDesc :=
  ⟨⟨"CMOV" ++ condIclass cc, false, [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)],
      none, some (!isMem), none, none, false, none, 0, .none⟩,
    1, false, false, false, [.regvR, if isMem then .mem else .regvB]⟩

@[expose] def leaDesc : XedFormDesc :=
  ⟨⟨"LEA", false, [0x8D], none, some false, none, none, false, none, 0, .none⟩,
    0, false, false, false, [.regvR, .mem]⟩

@[simp] theorem movzxDesc_iclass (w16 w64 m : Bool) :
    (movzxDesc w16 w64 m).key.iclass = "MOVZX" := by
  cases w16 <;> cases w64 <;> cases m <;> rfl

@[simp] theorem setccDesc_iclass (cc : CondCode) (m : Bool) :
    (setccDesc cc m).key.iclass = "SET" ++ condIclass cc := rfl

@[simp] theorem cmovccDesc_iclass (cc : CondCode) (m : Bool) :
    (cmovccDesc cc m).key.iclass = "CMOV" ++ condIclass cc := rfl

theorem movzxDescs_ok :
    (let c := [ruleChunk14, ruleChunk15, ruleChunk16]
     [false, true].all (fun w16 =>
       [false, true].all (fun w64 =>
         [false, true].all (fun m => hasFormInChunks c (movzxDesc w16 w64 m))))) = true := by
  decide

private theorem ccLeaDescs_ok :
    (let cCc := [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9]
     allConds.all (fun cc =>
       [false, true].all (fun m =>
         hasFormInChunks cCc (setccDesc cc m) &&
         hasFormInChunks cCc (cmovccDesc cc m))) &&
     hasFormInChunks [ruleChunk15] leaDesc) = true := by decide

private theorem hasFormSpec_chunks4_6_9 {d : XedFormDesc}
    (h : hasFormInChunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] d = true) :
    hasFormSpec d = true :=
  hasFormSpec_of_chunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] (fun _ hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      (unfold ruleChunksList; repeat first | exact List.Mem.head _ | apply List.Mem.tail)) h

private theorem ccLeaDescs_unpacked :
    (∀ cc : CondCode, ∀ m : Bool,
      hasFormInChunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] (setccDesc cc m) = true ∧
      hasFormInChunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] (cmovccDesc cc m) = true) ∧
    hasFormInChunks [ruleChunk15] leaDesc = true := by
  have h := ccLeaDescs_ok
  simp only [Bool.and_eq_true, List.all_eq_true, ball_false_true, ball_allConds] at h; exact h

theorem hasFormSpec_movzx (w16 w64 m : Bool) : hasFormSpec (movzxDesc w16 w64 m) = true := by
  have h := movzxDescs_ok; simp only [List.all_eq_true, ball_false_true] at h
  exact hasFormSpec_of_chunks [ruleChunk14, ruleChunk15, ruleChunk16] (fun _ hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      (unfold ruleChunksList; repeat first | exact List.Mem.head _ | apply List.Mem.tail))
    (h w16 w64 m)

theorem hasFormSpec_setcc (cc : CondCode) (m : Bool) : hasFormSpec (setccDesc cc m) = true :=
  hasFormSpec_chunks4_6_9 (ccLeaDescs_unpacked.1 cc m).1

theorem hasFormSpec_cmovcc (cc : CondCode) (m : Bool) : hasFormSpec (cmovccDesc cc m) = true :=
  hasFormSpec_chunks4_6_9 (ccLeaDescs_unpacked.1 cc m).2

theorem hasFormSpec_lea : hasFormSpec leaDesc = true :=
  hasFormSpec_of_chunks [ruleChunk15] (fun _ hc => by
    cases List.mem_singleton.mp hc
    unfold ruleChunksList; repeat first | exact List.Mem.head _ | apply List.Mem.tail)
    ccLeaDescs_unpacked.2

@[expose] def testAlDesc (isW8 : Bool) : XedFormDesc :=
  ⟨⟨"TEST", false, [if isW8 then 0xA8 else 0xA9], none, none, none,
      none, false, none, 0, if isW8 then .simm8 else .simmz⟩,
    0, false, false, false, [if isW8 then .al else .orAX, .imm]⟩

@[expose] def testImmDesc (isW8 isMem : Bool) : XedFormDesc :=
  ⟨⟨"TEST", false, [if isW8 then 0xF6 else 0xF7], none, some (!isMem), some 0,
      none, false, none, 0, if isW8 then .simm8 else .simmz⟩,
    0, false, false, false, [if isMem then .mem else if isW8 then .reg8B else .regvB, .imm]⟩

@[expose] def testRegDesc (isW8 isMem : Bool) : XedFormDesc :=
  ⟨⟨"TEST", false, [if isW8 then 0x84 else 0x85], none, some (!isMem), none,
      none, false, none, 0, .none⟩,
    0, false, false, false,
    [if isMem then .mem else if isW8 then .reg8B else .regvB, if isW8 then .reg8R else .regvR]⟩

@[expose] def imulImmDesc (isFits8 : Bool) : XedFormDesc :=
  ⟨⟨"IMUL", false, [if isFits8 then 0x6B else 0x69], none, some true, none,
      none, false, none, 0, if isFits8 then .simm8 else .simmz⟩,
    0, false, false, false, [.regvR, .regvB, .imm]⟩

@[expose] def imulRegRmDesc (isMem : Bool) : XedFormDesc :=
  ⟨⟨"IMUL", false, [0x0F, 0xAF], none, some (!isMem), none,
      none, false, none, 0, .none⟩,
    1, false, false, false, [.regvR, if isMem then .mem else .regvB]⟩

@[simp] theorem movzxDesc_roles_hasVec (w16 w64 m : Bool) :
    rolesHasVec (movzxDesc w16 w64 m).roles = false := by
  cases w16 <;> cases w64 <;> cases m <;> rfl

@[simp] theorem setccDesc_roles_hasVec (cc : CondCode) (m : Bool) :
    rolesHasVec (setccDesc cc m).roles = false := by
  cases m <;> rfl

@[simp] theorem cmovccDesc_roles_hasVec (cc : CondCode) (m : Bool) :
    rolesHasVec (cmovccDesc cc m).roles = false := by
  cases m <;> rfl

@[simp] theorem testAlDesc_roles_hasVec (w8 : Bool) :
    rolesHasVec (testAlDesc w8).roles = false := by
  cases w8 <;> rfl

@[simp] theorem testImmDesc_roles_hasVec (w8 m : Bool) :
    rolesHasVec (testImmDesc w8 m).roles = false := by
  cases w8 <;> cases m <;> rfl

@[simp] theorem testRegDesc_roles_hasVec (w8 m : Bool) :
    rolesHasVec (testRegDesc w8 m).roles = false := by
  cases w8 <;> cases m <;> rfl

@[simp] theorem imulRegRmDesc_roles_hasVec (m : Bool) :
    rolesHasVec (imulRegRmDesc m).roles = false := by
  cases m <;> rfl

private theorem testImulDescs_ok :
    (let c := [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
     [false, true].all (fun w8 =>
       hasFormInChunks c (testAlDesc w8) &&
       [false, true].all (fun m =>
         hasFormInChunks c (testImmDesc w8 m) &&
         hasFormInChunks c (testRegDesc w8 m))) &&
     [false, true].all (fun f8 => hasFormInChunks c (imulImmDesc f8)) &&
     [false, true].all (fun m => hasFormInChunks c (imulRegRmDesc m))) = true := by decide

private theorem hasFormSpec_chunks5_11_16 {d : XedFormDesc}
    (h : hasFormInChunks [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16] d =
      true) : hasFormSpec d = true :=
  hasFormSpec_of_chunks [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
    (fun _ hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        (unfold ruleChunksList; repeat first | exact List.Mem.head _ | apply List.Mem.tail)) h

private theorem testImulDescs_unpacked :
    let c := [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
    (∀ w8 : Bool, hasFormInChunks c (testAlDesc w8) = true ∧
      ∀ m : Bool, hasFormInChunks c (testImmDesc w8 m) = true ∧
        hasFormInChunks c (testRegDesc w8 m) = true) ∧
    (∀ f8 : Bool, hasFormInChunks c (imulImmDesc f8) = true) ∧
    (∀ m : Bool, hasFormInChunks c (imulRegRmDesc m) = true) := by
  have h := testImulDescs_ok
  simp only [Bool.and_eq_true, List.all_eq_true, ball_false_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem hasFormSpec_testAl (w8 : Bool) : hasFormSpec (testAlDesc w8) = true :=
  hasFormSpec_chunks5_11_16 (testImulDescs_unpacked.1 w8).1

theorem hasFormSpec_testImm (w8 m : Bool) : hasFormSpec (testImmDesc w8 m) = true :=
  hasFormSpec_chunks5_11_16 ((testImulDescs_unpacked.1 w8).2 m).1

theorem hasFormSpec_testReg (w8 m : Bool) : hasFormSpec (testRegDesc w8 m) = true :=
  hasFormSpec_chunks5_11_16 ((testImulDescs_unpacked.1 w8).2 m).2

theorem hasFormSpec_imulImm (f8 : Bool) : hasFormSpec (imulImmDesc f8) = true :=
  hasFormSpec_chunks5_11_16 (testImulDescs_unpacked.2.1 f8)

theorem hasFormSpec_imulRegRm (m : Bool) : hasFormSpec (imulRegRmDesc m) = true :=
  hasFormSpec_chunks5_11_16 (testImulDescs_unpacked.2.2 m)

private theorem movzxDesc_memWidth (isW16 w64 isMem : Bool) :
    descExpectedMemWidth (movzxDesc isW16 w64 isMem) = (if isW16 then "w" else "b") := by
  cases isW16 <;> cases w64 <;> cases isMem <;> rfl
private theorem setccDesc_memWidth (cc : CondCode) (isMem : Bool) :
    descExpectedMemWidth (setccDesc cc isMem) = "b" := by cases cc <;> cases isMem <;> rfl
private theorem cmovccDesc_memWidth (cc : CondCode) (isMem : Bool) :
    descExpectedMemWidth (cmovccDesc cc isMem) = "v" := by cases cc <;> cases isMem <;> rfl
private theorem testImmDesc_memWidth (isW8 isMem : Bool) :
    descExpectedMemWidth (testImmDesc isW8 isMem) = (if isW8 then "b" else "v") := by
  cases isW8 <;> cases isMem <;> rfl
private theorem testRegDesc_memWidth (isW8 isMem : Bool) :
    descExpectedMemWidth (testRegDesc isW8 isMem) = (if isW8 then "b" else "v") := by
  cases isW8 <;> cases isMem <;> rfl
private theorem imulRegRmDesc_memWidth (isMem : Bool) :
    descExpectedMemWidth (imulRegRmDesc isMem) = "v" := by cases isMem <;> rfl

theorem memMatches_of_roleOp_rip0 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {a : AddrExpr} {ma : MemAddr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {hF3 rBit e8 : Bool} {w : Width} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = mkLegacySpine w hF3 rBit (.mem ma) e8)
    (hmod : p.modrm? = some (g, .mem ma))
    (hma : resolveMemAddr (fun _ disp => resRip sz disp) 0 a = .ok ma)
    (hrole : RoleOpMatches env .mem o)
    (hrip : RipResInv resRip pc sz labels)
    (hnz : rolesUseZmm d.roles = false := by
      try dsimp +zetaDelta
      first | rfl | decide | (simp; done) |
        (apply rolesUseZmm_of_rolesHasVec_false; simp; done)) :
    ∃ m, o.mem? = some m ∧ xedMemMatches a m pc sz labels := by
  have hspF := mkLegacySpine_rex_fields hfin hsp
  have hrexx := hspF.2.1; have hrexb := hspF.2.2.1
  rw [rmRexXB] at hrexx hrexb
  exact roleOp_mem_matches hfin hmod hma ⟨hrexx, hrexb⟩
    (fun c d32 _ _ hr => hrip c d32 hr) hrole hnz

theorem rmMatches_of_roleOp_rip0 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {w : Width} {rm : RegOrMem w} {pRm : Rm}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {hF3 rBit e8 : Bool} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hsp : p.spine = mkLegacySpine w hF3 rBit pRm e8)
    (hmod : p.modrm? = some (g, pRm))
    (hrm : resolveRm (fun _ disp => resRip sz disp) 0 rm = .ok pRm)
    (hrole : RoleOpMatches env
      (if isMemRm pRm then .mem else if w == .W8 then .reg8B else .regvB) o)
    (hmw : ∀ ma, pRm = .mem ma → ∀ m, o.mem? = some m →
      o.width = (if w == .W8 then "b" else "v"))
    (hrip : ∀ a, rm = .mem a → RipResInv resRip pc sz labels)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (repeat' split <;> first | rfl | decide | (simp; done))
      | (try simp; simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq,
            Bool.or_eq_false_iff, beq_eq_false_iff_ne, not_false_eq_true, and_self]; done))
    (hnoVec66 : (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done)))
    (hnz : rolesUseZmm d.roles = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (apply rolesUseZmm_of_rolesHasVec_false; simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) |
          (apply rolesUseZmm_of_rolesHasVec_false; simp; done) | (simp [*]; done))) :
    xedRmMatches rm o env pc sz labels :=
  rmMatches_of_roleOp hfin hdf hf64 hsp hmod hrm hrole hmw hrip hnoAdx hnoVec66 hnz

/-! ## 1b. Shared Legacy Decode & Matching Helpers -/

private theorem except_bind_ok_cps {α β : Type} {x : Except String α}
    {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) {P : Prop} (k : ∀ a, x = .ok a → f a = .ok y → P) : P := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact k a hx h

private theorem except_guard_ok_cps {c : Bool} {msg : String} {β : Type} {rest : Except String β}
    {y : β} (h : (if c = true then Except.error msg else rest) = .ok y) {P : Prop}
    (k : c = false → rest = .ok y → P) : P := by
  cases hc : c with
  | true => rw [hc] at h; cases h
  | false => rw [hc] at h; exact k hc h

private theorem withRipEst_bind_rm_cps {w : Width} {rm : RegOrMem w}
    {body : Rm → Except String EncPacket}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (hinv : RipLenInv (fun rr => resolveRm rr 0 rm >>= body))
    (h : withRipEst (fun rr => resolveRm rr 0 rm >>= body) resRip = .ok p) {P : Prop}
    (k : ∀ r, resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 rm = .ok r →
      body r = .ok p → P) : P := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h hinv
  exact except_bind_ok_cps hk k

private theorem withRipEst_bind_mem_cps {a : AddrExpr}
    {body : MemAddr → Except String EncPacket}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (hinv : RipLenInv (fun rr => resolveMemAddr rr 0 a >>= body))
    (h : withRipEst (fun rr => resolveMemAddr rr 0 a >>= body) resRip = .ok p) {P : Prop}
    (k : ∀ ma, resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a = .ok ma →
      body ma = .ok p → P) : P := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h hinv
  exact except_bind_ok_cps hk k

private theorem imm_none_ne_u64 : ∀ v, Imm.none ≠ .u64 v := fun _ h => nomatch h

private theorem setcc_noAdx (cc : CondCode) :
    (("SET" ++ condIclass cc) == "ADCX" || ("SET" ++ condIclass cc) == "ADOX") = false := by
  cases cc <;> rfl

private theorem cmovcc_noAdx (cc : CondCode) :
    (("CMOV" ++ condIclass cc) == "ADCX" || ("CMOV" ++ condIclass cc) == "ADOX") = false := by
  cases cc <;> rfl

private theorem valid_legacy_2op_rm_eq {p : EncPacket} {ic : String}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)} {b1 : UInt8} {g : BitVec 3}
    {rm : Rm} (hp : p = EncPacket.mk ic (.legacy h66 hF3 rex?) [0x0F, b1] none (some (g, rm)) .none)
    (hrm : validRm rm = true) : validPacket p = true := by
  subst hp; exact validPacket_legacy_2op_rm ⟨h66, hF3, rex?, rfl⟩ rfl rfl rfl hrm
    (encodePacket_len_bounds_legacy_2 rfl (Nat.le_succ _) (Nat.le_refl _) imm_none_ne_u64)

private theorem valid_legacy_1op_rm_eq {p : EncPacket} {ic : String}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)} {b0 : UInt8} {g : BitVec 3}
    {rm : Rm} {imm : Imm}
    (hp : p = EncPacket.mk ic (.legacy h66 hF3 rex?) [b0] none (some (g, rm)) imm)
    (hhead : isOpcodeHeadByte b0 = true) (hne0f : b0 ≠ 0x0F)
    (himm : ∀ v, imm ≠ .u64 v) (hrm : validRm rm = true) : validPacket p = true := by
  subst hp; exact validPacket_legacy_1op_rm ⟨h66, hF3, rex?, rfl⟩ rfl rfl rfl hhead hne0f hrm
    (encodePacket_len_bounds_legacy_2 rfl (Nat.le_refl _) (Nat.le_succ _) himm)

private theorem legacy_decode_w_cps {p : EncPacket} {d : XedFormDesc} (tail : List UInt8)
    (hspec : hasFormSpec d = true) (hval : validPacket p = true)
    (hmat : PacketMatchesDesc p false false d = true) {P : Prop}
    (k : ∀ (form : XedForm) (env₂ : FieldEnv),
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
        { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
          env := env₂, ops := evalFormOperands form env₂ } →
      FinalEnvAt p d false false env₂ → collectOpRoles form.operands = some d.roles →
      formMemWidthsOk form d = true → P) : P := by
  obtain ⟨form, env₂, h⟩ :=
    encodePacket_decodes_of_desc_w tail hspec hval hmat (fun hc => nomatch hc)
  exact k form env₂ h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem legacy_decode_cps {p : EncPacket} {d : XedFormDesc} (tail : List UInt8)
    (hspec : hasFormSpec d = true) (hval : validPacket p = true)
    (hmat : PacketMatchesDesc p false false d = true) {P : Prop}
    (k : ∀ (form : XedForm) (env₂ : FieldEnv),
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
        { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
          env := env₂, ops := evalFormOperands form env₂ } →
      FinalEnvAt p d false false env₂ → collectOpRoles form.operands = some d.roles → P) : P := by
  obtain ⟨form, env₂, h⟩ :=
    encodePacket_decodes_of_desc tail hspec hval hmat (fun hc => nomatch hc)
  exact k form env₂ h.1 h.2.1 h.2.2

private theorem ops1_cps {form : XedForm} (env : FieldEnv) {r0 : OpRole}
    (hc : collectOpRoles form.operands = some [r0]) {P : Prop}
    (k : ∀ o0, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0] →
      RoleOpMatches env r0 o0 → P) : P := by
  obtain ⟨o0, h⟩ := nonSuppOps_1 (env := env) hc; exact k o0 h.1 h.2

private theorem ops2_cps {form : XedForm} (env : FieldEnv) {r0 r1 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1]) {P : Prop}
    (k : ∀ o0 o1, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1] →
      RoleOpMatches env r0 o0 → RoleOpMatches env r1 o1 → P) : P := by
  obtain ⟨o0, o1, h⟩ := nonSuppOps_2 (env := env) hc; exact k o0 o1 h.1 h.2.1 h.2.2

private theorem ops3_cps {form : XedForm} (env : FieldEnv) {r0 r1 r2 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1, r2]) {P : Prop}
    (k : ∀ o0 o1 o2, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1, o2] →
      RoleOpMatches env r0 o0 → RoleOpMatches env r1 o1 → RoleOpMatches env r2 o2 → P) : P := by
  obtain ⟨o0, o1, o2, h⟩ := nonSuppOps_3 (env := env) hc; exact k o0 o1 o2 h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem mk_legacy_decoded {p : EncPacket} {d : XedFormDesc} {form : XedForm}
    {env : FieldEnv} {h66 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    {ic : String} {osz : Nat} {tail : List UInt8} {Q : XedDecodedInst → Prop}
    (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
      { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
        env := env, ops := evalFormOperands form env })
    (hfin : FinalEnvAt p d false false env) (hsp : p.spine = .legacy h66 false rex?)
    (hic : d.key.iclass = ic) (hosz : (if h66 then 1 else 0) = osz)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false)
    (hnoVec66 : (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) = false)
    (hQ : Q
      { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
        env := env, ops := evalFormOperands form env }) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = osz ∧ Q x := by
  have hpre := prefix_fields_of_final hfin hnoAdx hnoVec66
  have hoszRep := hpre.2.2.2.1 h66 false rex? hsp
  exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1.trans hosz, hQ⟩

private theorem xedImmMatches_mkImmWidth {p : EncPacket} {d : XedFormDesc} {env : FieldEnv}
    {w : Width} {iv : BitVec 32} {c : ConstExpr} {o : XedDecOp}
    (hfin : FinalEnvAt p d false false env) (himm : p.imm = mkImmWidth w iv)
    (ho : RoleOpMatches env .imm o) (hiv : resolveImmVal w c = .ok iv) :
    ∃ iv', o.imm? = some iv' ∧ xedImmMatches w (env.get "IMM_WIDTH") iv' c := by
  rcases ho with ⟨iv', hivEq, huimm⟩
  have hu := hfin.2.2.2.2.2; rw [ImmEnvAt, himm] at hu; refine ⟨iv', hivEq, ?_⟩
  cases w <;> (
    dsimp only [mkImmWidth] at hu; rw [hu.2, huimm, hu.1]
    exact mkImmWidth_xedImmMatches hiv)

private theorem xedImmMatches_u8 {p : EncPacket} {d : XedFormDesc} {env : FieldEnv}
    {w : Width} {iv : BitVec 32} {c : ConstExpr} {o : XedDecOp}
    (hfin : FinalEnvAt p d false false env) (himm : p.imm = .u8 (iv.truncate 8))
    (ho : RoleOpMatches env .imm o) (hiv : resolveImmVal w c = .ok iv)
    (hfit : fitsImm8 w iv = true) :
    ∃ iv', o.imm? = some iv' ∧ xedImmMatches w (env.get "IMM_WIDTH") iv' c := by
  rcases ho with ⟨iv', hivEq, huimm⟩
  have hu := hfin.2.2.2.2.2; rw [ImmEnvAt, himm] at hu
  exact ⟨iv', hivEq, by rw [hu.2, huimm, hu.1]; exact fitsImm8_xedImmMatches hiv hfit⟩

private theorem rm_role_of_not_w8 {env : FieldEnv} {w : Width} {rm : Rm} {o : XedDecOp}
    (hw8 : w ≠ .W8) (ho : RoleOpMatches env (if isMemRm rm then .mem else .regvB) o) :
    RoleOpMatches env (if isMemRm rm then .mem else if w == .W8 then .reg8B else .regvB) o := by
  cases rm <;>
    simp only [isMemRm, ↓reduceIte, Bool.false_eq_true, width_beq_false_of_ne hw8] at ho ⊢
  all_goals exact ho

private theorem pmd_setcc {p : EncPacket} {cc : CondCode} {rm : Rm}
    (hp : p = EncPacket.mk ("SET" ++ condIclass cc)
      (.legacy false false (mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm)))
      [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)] none (some (0#3, rm)) .none) :
    PacketMatchesDesc p false false (setccDesc cc (isMemRm rm)) = true := by
  subst hp; exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl
    (option_elim_const_true _) (Or.inl rfl) rfl rfl (by cases rm <;> rfl) rfl

private theorem pmd_cmovcc {p : EncPacket} {cc : CondCode} {w : Width} {rd : Reg64} {rm : Rm}
    (hp : p = EncPacket.mk ("CMOV" ++ condIclass cc) (mkLegacySpine w false (regHi1 rd) rm)
      [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)] none (some (regLo3 rd, rm)) .none) :
    PacketMatchesDesc p false false (cmovccDesc cc (isMemRm rm)) = true := by
  subst hp; exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases cc <;> rfl) rfl
    (option_elim_const_true _) (Or.inl rfl) rfl rfl (by cases rm <;> rfl) rfl

private theorem pmd_lea {p : EncPacket} {w : Width} {rd : Reg64} {ma : MemAddr}
    (hp : p = EncPacket.mk "LEA" (mkLegacySpine w false (regHi1 rd) (.mem ma))
      [0x8D] none (some (regLo3 rd, .mem ma)) .none) :
    PacketMatchesDesc p false false leaDesc = true := by
  subst hp; exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
    (option_elim_const_true _) (Or.inl rfl) rfl rfl rfl rfl

private theorem pmd_testImm {p : EncPacket} {w : Width} {ra : Rm} {iv : BitVec 32}
    (hp : p = EncPacket.mk "TEST" (mkLegacySpine w false false ra)
      [if w == .W8 then 0xF6 else 0xF7] none (some (0#3, ra)) (mkImmWidth w iv)) :
    PacketMatchesDesc p false false (testImmDesc (w == .W8) (isMemRm ra)) = true := by
  subst hp; exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases w <;> rfl) rfl
    (option_elim_const_true _) (Or.inl rfl) (by cases w <;> rfl) rfl (by cases ra <;> rfl)
    (by cases w with
      | W8 => rfl
      | W16 | W32 | W64 => dsimp only; rw [expectedEosz_mkLegacySpine _ _ _ _ _ (by decide)]; rfl)

private theorem pmd_testReg {p : EncPacket} {w : Width} {rs : Reg64} {ra : Rm}
    (hp : p = EncPacket.mk "TEST"
      (mkLegacySpine w false (regHi1 rs) ra (w == .W8 && isLow8Rex rs))
      [if w == .W8 then 0x84 else 0x85] none (some (regLo3 rs, ra)) .none) :
    PacketMatchesDesc p false false (testRegDesc (w == .W8) (isMemRm ra)) = true := by
  subst hp; exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases w <;> rfl) rfl
    (option_elim_const_true _) (Or.inl rfl) (by cases w <;> rfl) rfl (by cases ra <;> rfl) rfl

private theorem pmd_imulRegRm {p : EncPacket} {w : Width} {rd : Reg64} {srm : Rm}
    (hp : p = EncPacket.mk "IMUL" (mkLegacySpine w false (regHi1 rd) srm)
      [0x0F, 0xAF] none (some (regLo3 rd, srm)) .none) :
    PacketMatchesDesc p false false (imulRegRmDesc (isMemRm srm)) = true := by
  subst hp; exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
    (option_elim_const_true _) (Or.inl rfl) rfl rfl (by cases srm <;> rfl) rfl

private theorem pmd_movzx_w8 {p : EncPacket} {w : Width} {rd : Reg64} {pS : Rm}
    (hp : p = EncPacket.mk "MOVZX" (.legacy (w == .W16) false
      (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W8 pS)))
      [0x0F, 0xB6] none (some (regLo3 rd, pS)) .none) :
    PacketMatchesDesc p false false (movzxDesc false (w == .W64) (isMemRm pS)) = true := by
  subst hp; exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
    (option_elim_const_true _) (Or.inl rfl) rfl rfl (by cases pS <;> rfl) rfl

private theorem pmd_movzx_w16 {p : EncPacket} {w : Width} {rd : Reg64} {pS : Rm}
    (hw : w = .W32 ∨ w = .W64)
    (hp : p = EncPacket.mk "MOVZX" (.legacy (w == .W16) false
      (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W16 pS)))
      [0x0F, 0xB7] none (some (regLo3 rd, pS)) .none) :
    PacketMatchesDesc p false false (movzxDesc true (w == .W64) (isMemRm pS)) = true := by
  subst hp; cases pS with
  | reg _ =>
    exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
      (option_elim_const_true _) (Or.inl rfl) rfl rfl rfl rfl
  | mem _ =>
    rcases hw with rfl | rfl
    · exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
        (option_elim_mkRex_false_shared _ _ _ _) (Or.inl rfl) rfl rfl rfl rfl
    · exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
        (option_elim_mkRex_true_shared _ _ _ _) (Or.inl rfl) rfl rfl rfl rfl

private theorem movzx_w8_sound {w : Width} {dr : Reg w} {src : RegOrMem .W8} {rd : Reg64}
    {pS : Rm} {p : EncPacket} {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hw8 : w ≠ .W8) (hrd : resolveReg64 dr = .ok rd)
    (hp : p = EncPacket.mk "MOVZX" (.legacy (w == .W16) false
      (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W8 pS)))
      [0x0F, 0xB6] none (some (regLo3 rd, pS)) .none)
    (hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src = .ok pS)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "MOVZX" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedRmMatches (.reg dr) o0 x.env pc (encodePacket p).length labels ∧
        True ∧ xedMovExtSrcMatches src o1 x.env pc (encodePacket p).length labels := by
  let isMem := isMemRm pS
  refine legacy_decode_w_cps tail (hasFormSpec_movzx false _ _)
    (valid_legacy_2op_rm_eq hp (validRm_of_resolveRm hs)) (pmd_movzx_w8 hp)
    fun form env₂ hxd hfin hroles hfw =>
    ops2_cps env₂ (r0 := .regvR) (r1 := if isMem then .mem else .reg8B) hroles
      fun o0 o1 hopsEq ho0 ho1 =>
      mk_legacy_decoded hxd hfin (congrArg EncPacket.spine hp) rfl rfl rfl
        (by rw [movzxDesc_roles_hasVec]; rfl) ?_
  have hsp : p.spine = _ := congrArg EncPacket.spine hp
  have hmod : p.modrm? = some (regLo3 rd, pS) := congrArg EncPacket.modrm? hp
  have hrex := rexr_of_legacy_mkRex hfin hsp
  have hmf := hfin.2.2.2.1; rw [hmod] at hmf
  have heosz : w ≠ .W8 → env₂.get "EOSZ" = widthEosz w := fun hw => by
    have he := hfin.1.2.2.2.2.2.1 rfl
    rw [movzxDesc_roles_hasVec] at he
    rw [he, hsp]; exact expectedEosz_mkRex w false (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2
      (rmNeed8 .W8 pS) hw
  have ho0M := roleOp_regR_matches (resolveReg64_spec hrd) hrex.1 hmf.2.1
    (by cases w <;> first | exact absurd rfl hw8 | exact ho0) heosz (fun hw => absurd hw hw8)
  have ho1M := rmMatches_w8_of_roleOp hfin hsp hmod hs ho1
    (fun _ _ m hm => (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
      (movzxDesc_memWidth ..)) hrip
  exact ⟨o0, o1, hopsEq, ho0M, trivial, by cases src <;> exact ho1M⟩

private theorem movzx_w16_mem_finish {w : Width} {dr : Reg w} {sa : AddrExpr} {ma : MemAddr}
    {rd : Reg64} {d : XedFormDesc} {form : XedForm} {env₂ : FieldEnv} {r0 : OpRole}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} {tail : List UInt8}
    (pkt : EncPacket)
    (hxd : XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray)
      { len := (encodePacket pkt).length, iclass := d.key.iclass, iform := form.iform,
        env := env₂, ops := evalFormOperands form env₂ })
    (hfin : FinalEnvAt pkt d false false env₂)
    (hfw : formMemWidthsOk form d = true)
    (hsp : pkt.spine = .legacy (w == .W16) false
      (mkRex? (w == .W64) (regHi1 rd) (rmRexXB (.mem ma)).1 (rmRexXB (.mem ma)).2
        (rmNeed8 .W16 (.mem ma))))
    (hmod : pkt.modrm? = some (regLo3 rd, .mem ma))
    (hic : d.key.iclass = "MOVZX")
    (hnoVec66 : (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) = false)
    (hmw : descExpectedMemWidth d = "w")
    (hnz : rolesUseZmm d.roles = false)
    (hroles2 : collectOpRoles form.operands = some [r0, .mem])
    (hma : resolveMemAddr (fun _ disp => resRip (encodePacket pkt).length disp) 0 sa = .ok ma)
    (hrip : RipResInv resRip pc (encodePacket pkt).length labels)
    (ho0_fn : ∀ o0, RoleOpMatches env₂ r0 o0 →
      xedRmMatches (.reg dr) o0 env₂ pc (encodePacket pkt).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "MOVZX" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedRmMatches (.reg dr) o0 x.env pc (encodePacket pkt).length labels ∧
        True ∧ xedMovExtSrcMatches (.mem sa : RegOrMem .W16) o1 x.env pc
          (encodePacket pkt).length labels :=
  ops2_cps env₂ hroles2 fun o0 o1 hopsEq ho0 ho1 => by
    have hrex := rexr_of_legacy_mkRex hfin hsp
    have hxb : env₂.get "REXX" = (if (addrRexXB ma).1 then 1 else 0) ∧
        env₂.get "REXB" = (if (addrRexXB ma).2 then 1 else 0) := hrex.2
    obtain ⟨m, hm, hxm⟩ :=
      roleOp_mem_matches hfin hmod hma hxb (fun c d32 _ _ hr => hrip c d32 hr) ho1 hnz
    have hmw1 : o1.width = "w" :=
      (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hmw
    exact mk_legacy_decoded hxd hfin hsp hic rfl (by rw [hic]; rfl) hnoVec66
      ⟨o0, o1, hopsEq, ho0_fn o0 ho0, trivial, ⟨m, hm, hxm, hmw1⟩⟩

private theorem movzx_w16_sound {w : Width} {dr : Reg w} {src : RegOrMem .W16} {rd : Reg64}
    {pS : Rm} {p : EncPacket} {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hw32_64 : w = .W32 ∨ w = .W64) (hrd : resolveReg64 dr = .ok rd)
    (hp : p = EncPacket.mk "MOVZX" (.legacy (w == .W16) false
      (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W16 pS)))
      [0x0F, 0xB7] none (some (regLo3 rd, pS)) .none)
    (hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src = .ok pS)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "MOVZX" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedRmMatches (.reg dr) o0 x.env pc (encodePacket p).length labels ∧
        True ∧ xedMovExtSrcMatches src o1 x.env pc (encodePacket p).length labels := by
  have hw8 : w ≠ .W8 := by rcases hw32_64 with rfl | rfl <;> decide
  refine legacy_decode_w_cps tail (hasFormSpec_movzx true _ _)
    (valid_legacy_2op_rm_eq hp (validRm_of_resolveRm hs)) (pmd_movzx_w16 hw32_64 hp)
    fun form env₂ hxd hfin hroles hfw => ?_
  have hsp : p.spine = _ := congrArg EncPacket.spine hp
  have hmod : p.modrm? = some (regLo3 rd, pS) := congrArg EncPacket.modrm? hp
  have hrex := rexr_of_legacy_mkRex hfin hsp
  have hmf := hfin.2.2.2.1; rw [hmod] at hmf
  cases pS with
  | reg r16 =>
    refine ops2_cps env₂ (r0 := .regvR) (r1 := .reg16B) hroles fun o0 o1 hopsEq ho0 ho1 =>
      mk_legacy_decoded hxd hfin hsp rfl rfl rfl rfl ?_
    have heosz : w ≠ .W8 → env₂.get "EOSZ" = widthEosz w := fun hw => by
      have he := hfin.1.2.2.2.2.2.1 rfl
      rw [he, hsp]; exact expectedEosz_mkRex w false (regHi1 rd) (rmRexXB (.reg r16)).1
        (rmRexXB (.reg r16)).2 (rmNeed8 .W16 (.reg r16)) hw
    have ho0M := roleOp_regR_matches (resolveReg64_spec hrd) hrex.1 hmf.2.1
      (by cases w <;> first | exact absurd rfl hw8 | exact ho0) heosz (fun hw => absurd hw hw8)
    cases src with
    | mem sa => obtain ⟨_, _, hbad⟩ := resolveRm_mem_eq hs; cases hbad
    | reg rsrc =>
      obtain ⟨r16', hr16, hEq⟩ := resolveRm_reg_eq hs
      cases Option.some.inj (congrArg some hEq)
      exact ⟨o0, o1, hopsEq, ho0M, trivial,
        roleOp_reg_fixedW_matches (role := .reg16B) (resolveReg64_spec hr16)
          ⟨rfl, ho1, hrex.2.2, hmf.2.2⟩⟩
  | mem ma =>
    cases src with
    | reg rsrc => obtain ⟨_, _, hbad⟩ := resolveRm_reg_eq hs; cases hbad
    | mem sa =>
      obtain ⟨ma', hma, hEq⟩ := resolveRm_mem_eq hs
      injection hEq with hEq'; subst hEq'
      rcases hw32_64 with rfl | rfl
      · exact movzx_w16_mem_finish p hxd hfin hfw hsp hmod rfl rfl rfl rfl hroles hma hrip
          fun _ ho0 => roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
            ⟨rfl, ho0, hrex.1, hmf.2.1⟩
      · exact movzx_w16_mem_finish p hxd hfin hfw hsp hmod rfl rfl rfl rfl hroles hma hrip
          fun _ ho0 => roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
            ⟨rfl, ho0, hrex.1, hmf.2.1⟩

/-! ## 2. `MOVZX` Soundness -/

theorem movzx_body_len_eq (w wSrc : Width) (rd : Reg64) (src : RegOrMem wSrc) :
    RipLenInv (fun rr => do
      let s ← resolveRm rr 0 src
      let op2 : UInt8 := match wSrc with | .W8 => 0xB6 | _ => 0xB7
      let (x, b) := rmRexXB s
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b (rmNeed8 wSrc s)
      @Except.ok String EncPacket
        { iclass := "MOVZX", spine := .legacy (w == Width.W16) false rex,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rd, s) }) :=
  ripLenInv_resolveRm_pure src _
    (fun _ _ hxb hn8 => by dsimp only [rmRexXB] at hxb ⊢; rw [hxb, hn8])
    ⟨regLo3 rd, fun _ => rfl⟩

theorem encodeMovzxOp_sound {w wSrc : Width} {dst : Dst w} {src : RegOrMem wSrc}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeMovzxOp w wSrc dst src resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ((wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64))) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "MOVZX" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels ∧
        (match dst with | .reg _ => True | .mem _ => False) ∧
        xedMovExtSrcMatches src o1 x.env pc (encodePacket p).length labels := by
  cases dst with
  | mem _ => unfold encodeMovzxOp at h; cases h
  | reg dr =>
    unfold encodeMovzxOp at h
    refine except_bind_ok_cps h fun rd hrd h => except_guard_ok_cps h fun hnot h => ?_
    have hpair : (wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) := by
      revert hnot; cases wSrc <;> cases w <;> decide
    refine withRipEst_bind_rm_cps (movzx_body_len_eq w wSrc rd src) h fun pS hs hk => ?_
    have hp := (Except.ok.inj hk).symm
    rcases hpair with ⟨rfl, hw8⟩ | ⟨rfl, hw32_64⟩
    · exact ⟨Or.inl ⟨rfl, hw8⟩, movzx_w8_sound tail hw8 hrd hp hs hrip⟩
    · exact ⟨Or.inr ⟨rfl, hw32_64⟩, movzx_w16_sound tail hw32_64 hrd hp hs hrip⟩

/-! ## 3. `SETcc`, `CMOVcc`, `LEA` Soundness -/

theorem setcc_body_len_eq (cc : CondCode) (dst : Dst .W8) :
    RipLenInv (fun rr => do
      let rm ← resolveRm rr 0 dst
      @Except.ok String EncPacket
        { iclass := "SET" ++ condIclass cc,
          spine := .legacy false false
            (mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm)),
          opcodes := [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)],
          modrm? := some (0#3, rm) }) :=
  ripLenInv_resolveRm_pure dst _
    (fun _ _ hxb hn8 => by dsimp only [EncPacket.spine]; rw [hxb, hn8])
    ⟨0#3, fun _ => rfl⟩

theorem encodeSetccPacket_sound {cc : CondCode} {dst : Dst .W8}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : withRipEst (fun rr => do
      let rm ← resolveRm rr 0 dst
      @Except.ok String EncPacket
        { iclass := "SET" ++ condIclass cc,
          spine := .legacy false false
            (mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm)),
          opcodes := [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)],
          modrm? := some (0#3, rm) }) resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "SET" ++ condIclass cc ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels :=
  withRipEst_bind_rm_cps (setcc_body_len_eq cc dst) h fun rm hs hk =>
    have hp := (Except.ok.inj hk).symm
    legacy_decode_w_cps tail (hasFormSpec_setcc cc (isMemRm rm))
      (valid_legacy_2op_rm_eq hp (validRm_of_resolveRm hs)) (pmd_setcc hp)
      fun _ env₂ hxd hfin hroles hfw =>
      ops1_cps env₂ hroles fun o0 hopsEq ho0 =>
        mk_legacy_decoded hxd hfin (congrArg EncPacket.spine hp) rfl rfl (setcc_noAdx cc)
          (by rw [setccDesc_roles_hasVec]; rfl)
          ⟨o0, hopsEq, rmMatches_w8_of_roleOp hfin (congrArg EncPacket.spine hp)
            (congrArg EncPacket.modrm? hp) hs ho0
            (fun _ _ m hm => (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
              (setccDesc_memWidth ..)) hrip⟩

theorem cmovcc_body_len_eq (cc : CondCode) (w : Width) (rd : Reg64) (s : RegOrMem w) :
    RipLenInv (fun rr => do
      let rm ← resolveRm rr 0 s
      @Except.ok String EncPacket
        { iclass := "CMOV" ++ condIclass cc, spine := mkLegacySpine w false (regHi1 rd) rm,
          opcodes := [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)],
          modrm? := some (regLo3 rd, rm) }) :=
  ripLenInv_resolveRm_pure s _
    (fun _ _ hxb hn8 => resolveRm_mkLegacySpine_len_eq w false (regHi1 rd) (regHi1 rd) _ _
      false false (by rw [hxb, hn8])) ⟨regLo3 rd, fun _ => rfl⟩

theorem encodeCmovccPacket_sound {cc : CondCode} {w : Width} {dst : Reg w} {src : RegOrMem w}
    {rd : Reg64} {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hw8 : w ≠ .W8) (hrd : resolveReg64 dst = .ok rd)
    (h : withRipEst (fun rr => do
      let rm ← resolveRm rr 0 src
      @Except.ok String EncPacket
        { iclass := "CMOV" ++ condIclass cc, spine := mkLegacySpine w false (regHi1 rd) rm,
          opcodes := [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)],
          modrm? := some (regLo3 rd, rm) }) resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "CMOV" ++ condIclass cc ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm) ∧
        xedRmMatches src o1 x.env pc (encodePacket p).length labels :=
  withRipEst_bind_rm_cps (cmovcc_body_len_eq cc w rd src) h fun rm hs hk =>
    have hp := (Except.ok.inj hk).symm
    have hsp := congrArg EncPacket.spine hp
    have hmod := congrArg EncPacket.modrm? hp
    have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
    legacy_decode_w_cps tail (hasFormSpec_cmovcc cc (isMemRm rm))
      (valid_legacy_2op_rm_eq hp (validRm_of_resolveRm hs)) (pmd_cmovcc hp)
      fun _ env₂ hxd hfin hroles hfw =>
      ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 =>
        mk_legacy_decoded hxd hfin hsp rfl rfl (cmovcc_noAdx cc)
          (by rw [cmovccDesc_roles_hasVec]; rfl)
          ⟨o0, o1, hopsEq,
            regRMatches_of_roleOp hfin rfl rfl hsp hmod rfl hrd
              (fun hw _ => absurd hw hw8) (by rw [hw8f]; exact ho0),
            rmMatches_of_roleOp_rip0 hfin rfl rfl hsp hmod hs (rm_role_of_not_w8 hw8 ho1)
              (fun _ _ m hm =>
                (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                  ((cmovccDesc_memWidth ..).trans (by rw [hw8f]; rfl)))
              (fun _ _ => hrip) (cmovcc_noAdx cc)
              (by rw [cmovccDesc_roles_hasVec]; rfl)
              (rolesUseZmm_of_rolesHasVec_false (cmovccDesc_roles_hasVec cc (isMemRm rm)))⟩

theorem lea_body_len_eq (w : Width) (rd : Reg64) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      @Except.ok String EncPacket
        { iclass := "LEA", spine := mkLegacySpine w false (regHi1 rd) (.mem ma),
          opcodes := [0x8D], modrm? := some (regLo3 rd, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _
    (fun _ _ hxb => resolveRm_mkLegacySpine_len_eq w false (regHi1 rd) (regHi1 rd) _ _ false false
      (by simp [rmRexXB, rmNeed8, hxb])) ⟨regLo3 rd, fun _ => rfl⟩

theorem encodeLeaPacket_sound {w : Width} {dst : Reg w} {a : AddrExpr}
    {rd : Reg64} {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hw8 : w ≠ .W8) (hrd : resolveReg64 dst = .ok rd)
    (h : withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      @Except.ok String EncPacket
        { iclass := "LEA", spine := mkLegacySpine w false (regHi1 rd) (.mem ma),
          opcodes := [0x8D], modrm? := some (regLo3 rd, .mem ma) }) resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "LEA" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm) ∧
        (∃ m, o1.mem? = some m ∧ xedMemMatches a m pc (encodePacket p).length labels) :=
  withRipEst_bind_mem_cps (lea_body_len_eq w rd a) h fun ma ha hk =>
    have hp := (Except.ok.inj hk).symm
    have hsp := congrArg EncPacket.spine hp
    have hmod := congrArg EncPacket.modrm? hp
    legacy_decode_cps tail hasFormSpec_lea
      (valid_legacy_1op_rm_eq (rm := .mem ma) hp rfl (by decide) imm_none_ne_u64
        (validMemAddr_of_resolveMemAddr ha)) (pmd_lea hp)
      fun _ env₂ hxd hfin hroles =>
      ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 =>
        mk_legacy_decoded hxd hfin hsp rfl rfl rfl rfl
          ⟨o0, o1, hopsEq,
            regRMatches_of_roleOp hfin rfl rfl hsp hmod rfl hrd
              (fun hw _ => absurd hw hw8) (by rw [width_beq_false_of_ne hw8]; exact ho0),
            memMatches_of_roleOp_rip0 hfin hsp hmod ha ho1 hrip rfl⟩

/-! ## 4. `TEST` Soundness -/

theorem test_body_len_eq (w : Width) (a : RegOrMem w) (b : Operand w) :
    RipLenInv (fun rr => do
      let ra ← resolveRm rr 0 a
      match b with
      | .imm c =>
        let iv ← resolveImmVal w c
        if ra == Rm.reg Reg64.rax then
          @Except.ok String EncPacket
            { iclass := "TEST",
              spine := Spine.legacy (w == Width.W16) false
                (mkRex? (w == Width.W64) false false false false),
              opcodes := [if w == Width.W8 then 0xA8 else 0xA9], imm := mkImmWidth w iv }
        else
          @Except.ok String EncPacket
            { iclass := "TEST", spine := mkLegacySpine w false false ra,
              opcodes := [if w == Width.W8 then 0xF6 else 0xF7],
              modrm? := some (0#3, ra), imm := mkImmWidth w iv }
      | .regOrMem (.reg sr) =>
        let rs ← resolveReg64 sr
        let e8 := w == Width.W8 && isLow8Rex rs
        @Except.ok String EncPacket
          { iclass := "TEST", spine := mkLegacySpine w false (regHi1 rs) ra e8,
            opcodes := [if w == Width.W8 then 0x84 else 0x85], modrm? := some (regLo3 rs, ra) }
      | .regOrMem (.mem _) => throw "test second operand cannot be memory") := by
  refine ripLenInv_resolveRm a _ fun {_ r2 _ _} hxb hn8 hrax hlen h1 h2 => ?_
  cases b with
  | imm c =>
    refine except_bind_ok_cps h1 fun iv hiv1 h1 => except_bind_ok_cps h2 fun iv2 hiv2 h2 => ?_
    rw [hiv1] at hiv2; cases Except.ok.inj hiv2; rw [hrax] at h1
    cases hEq : (r2 == .reg .rax)
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h1 h2
      cases Except.ok.inj h1; cases Except.ok.inj h2
      exact encodePacket_shape_len_eq
        (resolveRm_mkLegacySpine_len_eq w false false false _ r2 false false (by rw [hxb, hn8]))
        rfl rfl (hlen _) rfl
    · simp only [hEq, ↓reduceIte] at h1 h2
      cases Except.ok.inj h1; cases Except.ok.inj h2; rfl
  | regOrMem rm =>
    cases rm with
    | mem _ => cases h1
    | reg sr =>
      refine except_bind_ok_cps h1 fun rs hr1 h1 => except_bind_ok_cps h2 fun rs2 hr2 h2 => ?_
      rw [hr1] at hr2; cases Except.ok.inj hr2; cases Except.ok.inj h1; cases Except.ok.inj h2
      exact encodePacket_shape_len_eq
        (resolveRm_mkLegacySpine_len_eq w false _ _ _ _ _ _ (by rw [hxb, hn8]))
        rfl rfl (hlen _) rfl

@[expose] def testAlPacket (w : Width) (iv : BitVec 32) : EncPacket :=
  { iclass := "TEST",
    spine := .legacy (w == .W16) false (mkRex? (w == .W64) false false false false),
    opcodes := [if w == .W8 then 0xA8 else 0xA9], imm := mkImmWidth w iv }

private theorem test_imm_al_sound {w : Width} {r : Reg w} {c : ConstExpr} {iv : BitVec 32}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hr : resolveReg64 r = .ok .rax) (hiv : resolveImmVal w c = .ok iv) :
    let pkt := testAlPacket w iv
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "TEST" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedRmMatches (.reg r) o0 x.env pc sz labels ∧
        ∃ iv', o1.imm? = some iv' ∧ xedImmMatches w (x.env.get "IMM_WIDTH") iv' c := by
  intro pkt
  let isW8 := w == .W8
  have hlen := encodePacket_len_bounds_legacy_2 (p := pkt) rfl
    (by dsimp only [pkt, testAlPacket]; rw [List.length_singleton]; exact Nat.le_refl _)
    (by dsimp only [pkt, testAlPacket]; rw [List.length_singleton]; exact Nat.le_succ _)
    (mkImmWidth_ne_u64 w iv)
  have hval : validPacket pkt = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun _ _ h0 => by
        simp only [pkt, testAlPacket, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        cases w <;> exact ⟨rfl, by decide⟩)
      (fun h0 => by cases h0) (fun _ _ _ hs => by cases hs) (fun _ _ hm => by cases hm) hlen
  have hmat : PacketMatchesDesc pkt false false (testAlDesc isW8) = true :=
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl) rfl (option_elim_const_true _) (Or.inl rfl)
      (by cases w <;> rfl) rfl rfl (by cases w <;> rfl)
  refine legacy_decode_cps tail (hasFormSpec_testAl isW8) hval hmat
    fun form env₂ hxd hfin hroles =>
    ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 =>
      mk_legacy_decoded hxd hfin rfl rfl rfl rfl (by rw [testAlDesc_roles_hasVec]; rfl) ?_
  have hrspec := resolveReg64_spec hr
  have ho0M : xedRmMatches (.reg r) o0 env₂ pc sz labels := by
    cases w with
    | W8 => exact roleOp_reg_fixedW_matches (role := .al) hrspec ⟨rfl, rfl, ho0⟩
    | W16 | W32 | W64 =>
      exact roleOp_reg_fixedW_matches (role := .orAX) hrspec
        ⟨rfl, ho0, by have he := hfin.1.2.2.2.2.2.1 rfl; rw [he]; rfl⟩
  exact ⟨o0, o1, hopsEq, ho0M, xedImmMatches_mkImmWidth hfin rfl ho1 hiv⟩

theorem encodeTestOp_sound {w : Width} {a : RegOrMem w} {b : Operand w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeTestOp w a b resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      x.len = (encodePacket p).length ∧ x.iclass = "TEST" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches a o0 x.env pc (encodePacket p).length labels ∧
        xedOpdMatches b o1 x.env pc (encodePacket p).length labels :=
  withRipEst_bind_rm_cps (test_body_len_eq w a b) h fun ra ha hk => by
    have hv := validRm_of_resolveRm ha
    cases b with
    | imm c =>
      refine except_bind_ok_cps hk fun iv hiv hk => ?_
      cases hax : (ra == .reg .rax)
      · simp only [hax, Bool.false_eq_true, ↓reduceIte] at hk
        have hp := (Except.ok.inj hk).symm
        let isW8 := w == .W8; let isMem := isMemRm ra
        refine legacy_decode_w_cps tail (hasFormSpec_testImm isW8 isMem)
          (valid_legacy_1op_rm_eq hp (by cases w <;> rfl) (by cases w <;> decide)
            (mkImmWidth_ne_u64 w iv) hv) (pmd_testImm hp)
          fun _ env₂ hxd hfin hroles hfw =>
          ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 =>
            mk_legacy_decoded hxd hfin (congrArg EncPacket.spine hp) rfl rfl rfl
              (by rw [testImmDesc_roles_hasVec]; rfl)
              ⟨o0, o1, hopsEq,
                rmMatches_of_roleOp_rip0 hfin rfl rfl (congrArg EncPacket.spine hp)
                  (congrArg EncPacket.modrm? hp) ha ho0
                  (fun _ _ m hm =>
                    (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                      (testImmDesc_memWidth ..))
                  (fun _ _ => hrip) rfl
                  (by rw [testImmDesc_roles_hasVec]; rfl)
                  (rolesUseZmm_of_rolesHasVec_false (testImmDesc_roles_hasVec isW8 isMem)),
                xedImmMatches_mkImmWidth hfin (congrArg EncPacket.imm hp) ho1 hiv⟩
      · simp only [hax, ↓reduceIte] at hk; cases Except.ok.inj hk
        have hrax : ra = .reg .rax := beq_iff_eq.mp hax
        cases a with
        | mem sa => obtain ⟨_, _, hbad⟩ := resolveRm_mem_eq ha; rw [hrax] at hbad; cases hbad
        | reg sr =>
          obtain ⟨r64, hr, hEq⟩ := resolveRm_reg_eq ha
          rw [hrax] at hEq; injection hEq with hEq'; subst hEq'
          exact test_imm_al_sound tail hr hiv
    | regOrMem rm =>
      cases rm with
      | mem _ => cases hk
      | reg sr =>
        refine except_bind_ok_cps hk fun rs hr hk => ?_
        have hp := (Except.ok.inj hk).symm
        let isW8 := w == .W8; let isMem := isMemRm ra
        refine legacy_decode_w_cps tail (hasFormSpec_testReg isW8 isMem)
          (valid_legacy_1op_rm_eq hp (by cases w <;> rfl) (by cases w <;> decide)
            imm_none_ne_u64 hv) (pmd_testReg hp)
          fun _ env₂ hxd hfin hroles hfw =>
          ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 =>
            mk_legacy_decoded hxd hfin (congrArg EncPacket.spine hp) rfl rfl rfl
              (by rw [testRegDesc_roles_hasVec]; rfl)
              ⟨o0, o1, hopsEq,
                rmMatches_of_roleOp_rip0 hfin rfl rfl (congrArg EncPacket.spine hp)
                  (congrArg EncPacket.modrm? hp) ha ho0
                  (fun _ _ m hm =>
                    (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                      (testRegDesc_memWidth ..))
                  (fun _ _ => hrip) rfl
                  (by rw [testRegDesc_roles_hasVec]; rfl)
                  (rolesUseZmm_of_rolesHasVec_false (testRegDesc_roles_hasVec isW8 isMem)),
                regRMatches_of_roleOp hfin rfl rfl (congrArg EncPacket.spine hp)
                  (congrArg EncPacket.modrm? hp) rfl hr
                  (fun hw hlo => by rw [hw, hlo]; rfl) ho1⟩

/-! ## 5. 2-Operand `IMUL` Soundness -/

theorem imul2_body_len_eq (w : Width) (rd : Reg64) (s : Operand w) :
    RipLenInv (fun rr =>
      match s with
      | .imm c => do
        let iv ← resolveImmVal w c
        let spine := mkLegacySpine w false (regHi1 rd) (.reg rd)
        if fitsImm8 w iv then
          @Except.ok String EncPacket
            { iclass := "IMUL", spine, opcodes := [0x6B],
              modrm? := some (regLo3 rd, .reg rd), imm := .u8 (iv.truncate 8) }
        else
          @Except.ok String EncPacket
            { iclass := "IMUL", spine, opcodes := [0x69],
              modrm? := some (regLo3 rd, .reg rd), imm := mkImmWidth w iv }
      | .regOrMem rm => do
        let srm ← resolveRm rr 0 rm
        @Except.ok String EncPacket
          { iclass := "IMUL", spine := mkLegacySpine w false (regHi1 rd) srm,
            opcodes := [0x0F, 0xAF], modrm? := some (regLo3 rd, srm) }) := by
  cases s with
  | imm _ => exact ripLenInv_const _
  | regOrMem rm =>
    exact ripLenInv_resolveRm_pure rm _
      (fun _ _ hxb hn8 => resolveRm_mkLegacySpine_len_eq w false (regHi1 rd) (regHi1 rd) _ _
        false false (by rw [hxb, hn8])) ⟨regLo3 rd, fun _ => rfl⟩

private theorem pmd_imul_imm {p : EncPacket} {w : Width} {rd : Reg64} {iv : BitVec 32}
    {isFits8 : Bool} (hw8 : w ≠ .W8)
    (hp : p = EncPacket.mk "IMUL" (mkLegacySpine w false (regHi1 rd) (.reg rd))
      [if isFits8 then 0x6B else 0x69] none (some (regLo3 rd, .reg rd))
      (if isFits8 then .u8 (iv.truncate 8) else mkImmWidth w iv)) :
    PacketMatchesDesc p false false (imulImmDesc isFits8) = true := by
  subst hp
  exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl (by cases isFits8 <;> rfl) rfl
    (option_elim_const_true _) (Or.inl rfl) (by cases isFits8 <;> rfl) rfl rfl
    (by
      cases isFits8
      · cases w with
        | W8 => exact absurd rfl hw8
        | W16 | W32 | W64 => dsimp only; rw [expectedEosz_mkLegacySpine _ _ _ _ _ hw8]; rfl
      · rfl)

private theorem imul_imm_sound {w : Width} {d : Reg w} {rd : Reg64} {c : ConstExpr}
    {iv : BitVec 32} {isFits8 : Bool} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hw8 : w ≠ .W8) (hrd : resolveReg64 d = .ok rd) (hiv : resolveImmVal w c = .ok iv)
    (hfit : isFits8 = true → fitsImm8 w iv = true)
    (hp : p = EncPacket.mk "IMUL" (mkLegacySpine w false (regHi1 rd) (.reg rd))
      [if isFits8 then 0x6B else 0x69] none (some (regLo3 rd, .reg rd))
      (if isFits8 then .u8 (iv.truncate 8) else mkImmWidth w iv)) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      let iw := x.env.get "IMM_WIDTH"
      x.len = (encodePacket p).length ∧ x.iclass = "IMUL" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1 o2 iv', ops = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedRegMatches d nm) ∧
        o2.imm? = some iv' ∧ xedImmMatches w iw iv' c := by
  have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
  have hsp := congrArg EncPacket.spine hp
  have hmod := congrArg EncPacket.modrm? hp
  have himm := congrArg EncPacket.imm hp
  refine legacy_decode_cps tail (hasFormSpec_imulImm isFits8)
    (valid_legacy_1op_rm_eq hp (by cases isFits8 <;> rfl) (by cases isFits8 <;> decide)
      (by
        cases isFits8
        · exact mkImmWidth_ne_u64 w iv
        · exact fun _ h => nomatch h) rfl)
    (pmd_imul_imm hw8 hp)
    fun _ env₂ hxd hfin hroles =>
    ops3_cps env₂ hroles fun o0 o1 o2 hopsEq ho0 ho1 ho2 =>
      mk_legacy_decoded hxd hfin hsp rfl rfl rfl (by cases isFits8 <;> rfl) ?_
  have ho0M := regRMatches_of_roleOp hfin rfl rfl hsp hmod rfl hrd
    (fun hw _ => absurd hw hw8) (by rw [hw8f]; exact ho0)
  have hrmM := rmMatches_of_roleOp (resRip := fun _ _ => .ok 0#32)
    (sz := (encodePacket p).length) (pc := pc) (labels := labels)
    (rm := .reg d) hfin rfl rfl hsp hmod
    (by dsimp only [resolveRm, bind, Except.bind]; rw [hrd])
    (by dsimp only [isMemRm]; rw [hw8f]; exact ho1)
    (fun _ hbad => nomatch hbad) (fun _ hbad => nomatch hbad) rfl
    (by cases isFits8 <;> rfl) (by cases isFits8 <;> rfl)
  have himmM : ∃ iv', o2.imm? = some iv' ∧ xedImmMatches w (env₂.get "IMM_WIDTH") iv' c := by
    cases isFits8
    · exact xedImmMatches_mkImmWidth hfin himm ho2 hiv
    · exact xedImmMatches_u8 hfin himm ho2 hiv (hfit rfl)
  rcases hrmM with ⟨nm1, ho1Eq, hrm1M⟩
  rcases himmM with ⟨iv', hivEq, himmEq⟩
  exact ⟨o0, o1, o2, iv', hopsEq, ho0M, ⟨nm1, ho1Eq, hrm1M⟩, hivEq, himmEq⟩

theorem encodeImul2Op_sound {w : Width} {d : Reg w} {s : Operand w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeImul2Op w d s resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    w ≠ .W8 ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      let iw := x.env.get "IMM_WIDTH"
      x.len = (encodePacket p).length ∧ x.iclass = "IMUL" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      match s with
      | .regOrMem rm =>
        ∃ o0 o1, ops = [o0, o1] ∧
          (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
          xedRmMatches rm o1 x.env pc (encodePacket p).length labels
      | .imm c =>
        ∃ o0 o1 o2 iv, ops = [o0, o1, o2] ∧
          (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
          (∃ nm, o1.reg? = some nm ∧ xedRegMatches d nm) ∧
          o2.imm? = some iv ∧ xedImmMatches w iw iv c := by
  unfold encodeImul2Op at h
  refine except_guard_ok_cps h fun hw8f h => except_bind_ok_cps h fun rd hrd h => ?_
  have hw8 : w ≠ .W8 := fun hw => by rw [hw] at hw8f; cases hw8f
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (imul2_body_len_eq w rd s)
  cases s with
  | imm c =>
    refine except_bind_ok_cps hk fun iv hiv hk => ?_
    cases hfit : fitsImm8 w iv
    · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hk
      exact ⟨hw8, imul_imm_sound (isFits8 := false) (pc := pc) (labels := labels)
        tail hw8 hrd hiv (fun h => nomatch h) (Except.ok.inj hk).symm⟩
    · simp only [hfit, ↓reduceIte] at hk
      exact ⟨hw8, imul_imm_sound (isFits8 := true) (pc := pc) (labels := labels)
        tail hw8 hrd hiv (fun _ => hfit) (Except.ok.inj hk).symm⟩
  | regOrMem rm =>
    refine except_bind_ok_cps hk fun srm hs hk => ?_
    have hp := (Except.ok.inj hk).symm
    have hsp := congrArg EncPacket.spine hp
    have hmod := congrArg EncPacket.modrm? hp
    exact ⟨hw8, legacy_decode_w_cps tail (hasFormSpec_imulRegRm (isMemRm srm))
      (valid_legacy_2op_rm_eq hp (validRm_of_resolveRm hs)) (pmd_imulRegRm hp)
      fun _ env₂ hxd hfin hroles hfw =>
      ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 =>
        mk_legacy_decoded hxd hfin hsp rfl rfl rfl (by rw [imulRegRmDesc_roles_hasVec]; rfl)
          ⟨o0, o1, hopsEq,
            regRMatches_of_roleOp hfin rfl rfl hsp hmod rfl hrd
              (fun hw _ => absurd hw hw8) (by rw [hw8f]; exact ho0),
            rmMatches_of_roleOp_rip0 hfin rfl rfl hsp hmod hs (rm_role_of_not_w8 hw8 ho1)
              (fun _ _ m hm =>
                (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                  ((imulRegRmDesc_memWidth ..).trans (by rw [hw8f]; rfl)))
              (fun _ _ => hrip) rfl
              (by rw [imulRegRmDesc_roles_hasVec]; rfl)
              (rolesUseZmm_of_rolesHasVec_false (imulRegRmDesc_roles_hasVec (isMemRm srm)))⟩⟩

end LeanQbe.T.Amd64.AsmV2
