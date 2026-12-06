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

open Kraken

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

private def movzxDescs_ok : Bool :=
  let c := [ruleChunk14, ruleChunk15, ruleChunk16]
  [false, true].all (fun w16 =>
    [false, true].all (fun w64 =>
      [false, true].all (fun m => hasFormInChunks c (movzxDesc w16 w64 m))))

private def ccLeaDescs_ok : Bool :=
  let cCc := [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9]
  allConds.all (fun cc =>
    [false, true].all (fun m =>
      hasFormInChunks cCc (setccDesc cc m) &&
      hasFormInChunks cCc (cmovccDesc cc m))) &&
  hasFormInChunks [ruleChunk15] leaDesc

private theorem movzxDescs_ok_eq : movzxDescs_ok = true := by decide
private theorem ccLeaDescs_ok_eq : ccLeaDescs_ok = true := by decide

private theorem movzxDescs_ok_parts (w16 w64 m : Bool) :
    hasFormInChunks [ruleChunk14, ruleChunk15, ruleChunk16] (movzxDesc w16 w64 m) = true := by
  have h := movzxDescs_ok_eq
  simp only [movzxDescs_ok, List.all_eq_true] at h
  exact ((h w16 (by cases w16 <;> simp)) w64 (by cases w64 <;> simp)) m (by cases m <;> simp)

private theorem ccLeaDescs_ok_parts :
    (∀ cc m,
      hasFormInChunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] (setccDesc cc m) = true ∧
      hasFormInChunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] (cmovccDesc cc m) = true) ∧
    hasFormInChunks [ruleChunk15] leaDesc = true := by
  have h := ccLeaDescs_ok_eq
  simp only [ccLeaDescs_ok, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun cc m => (h.1 cc (mem_allConds cc)) m (by cases m <;> simp), h.2⟩

theorem hasFormSpec_movzx (w16 w64 m : Bool) : hasFormSpec (movzxDesc w16 w64 m) = true :=
  hasFormSpec_of_chunks [ruleChunk14, ruleChunk15, ruleChunk16]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [ruleChunksList])
    (movzxDescs_ok_parts w16 w64 m)

theorem hasFormSpec_setcc (cc : CondCode) (m : Bool) :
    hasFormSpec (setccDesc cc m) = true :=
  hasFormSpec_of_chunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp [ruleChunksList])
    (ccLeaDescs_ok_parts.1 cc m).1

theorem hasFormSpec_cmovcc (cc : CondCode) (m : Bool) :
    hasFormSpec (cmovccDesc cc m) = true :=
  hasFormSpec_of_chunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> simp [ruleChunksList])
    (ccLeaDescs_ok_parts.1 cc m).2

theorem hasFormSpec_lea : hasFormSpec leaDesc = true :=
  hasFormSpec_of_chunks [ruleChunk15]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; simp [ruleChunksList])
    ccLeaDescs_ok_parts.2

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

private def testImulDescs_ok : Bool :=
  let c := [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
  [false, true].all (fun w8 =>
    hasFormInChunks c (testAlDesc w8) &&
    [false, true].all (fun m =>
      hasFormInChunks c (testImmDesc w8 m) &&
      hasFormInChunks c (testRegDesc w8 m))) &&
  [false, true].all (fun f8 => hasFormInChunks c (imulImmDesc f8)) &&
  [false, true].all (fun m => hasFormInChunks c (imulRegRmDesc m))

private theorem testImulDescs_ok_eq : testImulDescs_ok = true := by decide

private theorem testImulDescs_ok_parts :
    (∀ w8, hasFormInChunks [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
        (testAlDesc w8) = true ∧
      ∀ m, hasFormInChunks [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
          (testImmDesc w8 m) = true ∧
        hasFormInChunks [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
          (testRegDesc w8 m) = true) ∧
    (∀ f8, hasFormInChunks [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
      (imulImmDesc f8) = true) ∧
    (∀ m, hasFormInChunks [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16]
      (imulRegRmDesc m) = true) := by
  have h := testImulDescs_ok_eq
  simp only [testImulDescs_ok, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun w8 => ?_, fun f8 => h.1.2 f8 (by cases f8 <;> simp),
    fun m => h.2 m (by cases m <;> simp)⟩
  have hw := h.1.1 w8 (by cases w8 <;> simp)
  exact ⟨hw.1, fun m => hw.2 m (by cases m <;> simp)⟩

private theorem chunksTestImul_in :
    ∀ c ∈ [ruleChunk11, ruleChunk12, ruleChunk14, ruleChunk15, ruleChunk16],
      c ∈ ruleChunksList := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [ruleChunksList]

theorem hasFormSpec_testAl (w8 : Bool) : hasFormSpec (testAlDesc w8) = true :=
  hasFormSpec_of_chunks _ chunksTestImul_in (testImulDescs_ok_parts.1 w8).1

theorem hasFormSpec_testImm (w8 m : Bool) : hasFormSpec (testImmDesc w8 m) = true :=
  hasFormSpec_of_chunks _ chunksTestImul_in ((testImulDescs_ok_parts.1 w8).2 m).1

theorem hasFormSpec_testReg (w8 m : Bool) : hasFormSpec (testRegDesc w8 m) = true :=
  hasFormSpec_of_chunks _ chunksTestImul_in ((testImulDescs_ok_parts.1 w8).2 m).2

theorem hasFormSpec_imulImm (f8 : Bool) : hasFormSpec (imulImmDesc f8) = true :=
  hasFormSpec_of_chunks _ chunksTestImul_in (testImulDescs_ok_parts.2.1 f8)

theorem hasFormSpec_imulRegRm (m : Bool) : hasFormSpec (imulRegRmDesc m) = true :=
  hasFormSpec_of_chunks _ chunksTestImul_in (testImulDescs_ok_parts.2.2 m)

private theorem movzxDesc_memWidth (isW16 w64 isMem : Bool) :
    descExpectedMemWidth (movzxDesc isW16 w64 isMem) = (if isW16 then "w" else "b") := by
  cases isW16 <;> cases w64 <;> cases isMem <;> decide

private theorem setccDesc_memWidth (cc : CondCode) (isMem : Bool) :
    descExpectedMemWidth (setccDesc cc isMem) = "b" := by
  cases cc <;> cases isMem <;> decide

private theorem cmovccDesc_memWidth (cc : CondCode) (isMem : Bool) :
    descExpectedMemWidth (cmovccDesc cc isMem) = "v" := by
  cases cc <;> cases isMem <;> decide

private theorem testImmDesc_memWidth (isW8 isMem : Bool) :
    descExpectedMemWidth (testImmDesc isW8 isMem) = (if isW8 then "b" else "v") := by
  cases isW8 <;> cases isMem <;> decide

private theorem testRegDesc_memWidth (isW8 isMem : Bool) :
    descExpectedMemWidth (testRegDesc isW8 isMem) = (if isW8 then "b" else "v") := by
  cases isW8 <;> cases isMem <;> decide

private theorem spine4_legacy_len_le_3 (h66 hF3 : Bool)
    (rx : Option (Bool × Bool × Bool × Bool)) :
    (encodeSpine (.legacy h66 hF3 rx)).length ≤ 3 := by
  rcases rx with _ | ⟨a, b, c, d⟩
  · cases h66 <;> cases hF3 <;> decide
  · cases h66 <;> cases hF3 <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem imulRegRmDesc_memWidth (isMem : Bool) :
    descExpectedMemWidth (imulRegRmDesc isMem) = "v" := by
  cases isMem <;> decide

private theorem option_elim_mkRex_false4 (r x b n8 : Bool) :
    (mkRex? false r x b n8).elim (Option.all (· == false) (some false))
      (fun rx => Option.all (· == rx.1) (some false)) = true := by
  simp only [mkRex?, Option.all]; split <;> rfl

private theorem option_elim_mkRex_true4 (r x b n8 : Bool) :
    (mkRex? true r x b n8).elim (Option.all (· == false) (some true))
      (fun rx => Option.all (· == rx.1) (some true)) = true := by
  simp only [mkRex?, Option.all]; rfl

theorem memMatches_of_roleOp_rip0 {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {a : AddrExpr} {ma : MemAddr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {hF3 rBit e8 : Bool} {w : Width} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = mkLegacySpine w hF3 rBit (.mem ma) e8)
    (hmod : p.modrm? = some (g, .mem ma))
    (hma : resolveMemAddr (fun _ disp => resRip sz disp) 0 a = .ok ma)
    (hrole : RoleOpMatches env .mem o)
    (hrip : RipResInv resRip pc sz labels) :
    ∃ m, o.mem? = some m ∧ xedMemMatches a m pc sz labels := by
  have hspF := mkLegacySpine_rex_fields hfin hsp
  have hrexx := hspF.2.1; have hrexb := hspF.2.2.1
  rw [rmRexXB] at hrexx hrexb
  exact roleOp_mem_matches hfin hmod hma ⟨hrexx, hrexb⟩
    (fun c d32 _ _ hr => hrip c d32 hr) hrole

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
    (hrip : ∀ a, rm = .mem a → RipResInv resRip pc sz labels) :
    xedRmMatches rm o env pc sz labels := by
  have hspF := mkLegacySpine_rex_fields hfin hsp
  cases rm with
  | reg r =>
    obtain ⟨r64, hr, hEq⟩ := resolveRm_reg_eq hrm; subst hEq
    have hmf := modrm_fields_of_final hfin hmod
    have hrex8 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1 := by
      intro hw hx; apply hspF.2.2.2
      rcases (Bool.or_eq_true _ _).mp hx with hhi | hlo
      · simp [hhi, rmRexXB]
      · simp [hw, width_beq_refl .W8, hlo, rmNeed8]
    have hrexb := hspF.2.2.1; rw [rmRexXB] at hrexb
    exact roleOp_regB_matches (resolveReg64_spec hr) hrexb hmf.2.2
      (by simpa [isMemRm] using hrole)
      (fun hw => mkLegacySpine_eosz hfin hdf hf64 hsp hw) hrex8
  | mem a =>
    obtain ⟨ma, hma, hEq⟩ := resolveRm_mem_eq hrm; subst hEq
    have hrexx := hspF.2.1; have hrexb := hspF.2.2.1
    rw [rmRexXB] at hrexx hrexb
    obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin hmod hma ⟨hrexx, hrexb⟩
      (fun c d32 _ _ hr => hrip a rfl c d32 hr) (by simpa [isMemRm] using hrole)
    exact ⟨m, hm, hxm, xedMemWidthMatches_of_eosz (hmw ma rfl m hm)
      (fun hw => mkLegacySpine_eosz hfin hdf hf64 hsp hw)⟩

/-! ## 2. `MOVZX` Soundness -/

theorem movzx_body_len_eq (w wSrc : Width) (rd : Reg64) (src : RegOrMem wSrc)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let s ← resolveRm rr1 0 src
      let op2 : UInt8 := match wSrc with | .W8 => 0xB6 | _ => 0xB7
      let (x, b) := rmRexXB s
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b (rmNeed8 wSrc s)
      @Except.ok String EncPacket
        { iclass := "MOVZX", spine := .legacy (w == Width.W16) false rex,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rd, s) }) = .ok p1 →
    (do
      let s ← resolveRm rr2 0 src
      let op2 : UInt8 := match wSrc with | .W8 => 0xB6 | _ => 0xB7
      let (x, b) := rmRexXB s
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b (rmNeed8 wSrc s)
      @Except.ok String EncPacket
        { iclass := "MOVZX", spine := .legacy (w == Width.W16) false rex,
          opcodes := [0x0F, op2], modrm? := some (regLo3 rd, s) }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 src with
  | error _ => rw [hs1] at h1; cases h1
  | ok s1 =>
    cases hs2 : resolveRm rr2 0 src with
    | error _ => rw [hs2] at h2; cases h2
    | ok s2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have hs := resolveRm_shape_eq hs1 hs2
      have hsp : (encodeSpine (.legacy (w == .W16) false
          (mkRex? (w == .W64) (regHi1 rd) (rmRexXB s1).1 (rmRexXB s1).2
            (rmNeed8 wSrc s1)))).length =
          (encodeSpine (.legacy (w == .W16) false
            (mkRex? (w == .W64) (regHi1 rd) (rmRexXB s2).1 (rmRexXB s2).2
              (rmNeed8 wSrc s2)))).length := by
        rw [hs.1, hs.2.1]
      exact encodePacket_shape_len_eq hsp rfl rfl (hs.2.2.2.1 _) rfl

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
    dsimp only [bind, Except.bind] at h
    cases hrd : resolveReg64 dr with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h; dsimp only at h
      have hpair : (wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) := by
        by_cases hok : ((wSrc == .W8 && w != .W8) ||
            (wSrc == .W16 && (w == .W32 || w == .W64))) = true
        · revert hok; cases wSrc <;> cases w <;> decide
        · have hokf := Bool.eq_false_iff.mpr hok
          rw [hokf] at h; cases h
      have hokTrue : ((wSrc == .W8 && w != .W8) ||
          (wSrc == .W16 && (w == .W32 || w == .W64))) = true := by
        rcases hpair with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
        · cases w <;> first | exact absurd rfl hw | rfl
        · rcases hw with rfl | rfl <;> rfl
      have hokf : (!((wSrc == .W8 && w != .W8) ||
          (wSrc == .W16 && (w == .W32 || w == .W64)))) = false := by simp [hokTrue]
      simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, hk⟩ := withRipEst_spec h (movzx_body_len_eq w wSrc rd src)
      cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src with
      | error _ => rw [hs] at hk; cases hk
      | ok pS =>
        rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
        have hvs := validRm_of_resolveRm hs
        let isMem := isMemRm pS
        rcases hpair with ⟨rfl, hw8⟩ | ⟨rfl, hw32_64⟩
        · let d := movzxDesc false (w == .W64) isMem
          let pkt : EncPacket :=
            { iclass := "MOVZX",
              spine := .legacy (w == .W16) false
                (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W8 pS)),
              opcodes := [0x0F, 0xB6], modrm? := some (regLo3 rd, pS) }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2
                    (rmNeed8 .W8 pS))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, List.length_cons, List.length_nil, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega)
              (by simp [pkt, encodeImm])
              (fun _ => by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2
                    (rmNeed8 .W8 pS))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, encodeImm, List.length_cons, List.length_nil, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                exact ⟨by decide, fun _ => by simp⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvs) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
              (by simp [d, movzxDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
              (by cases pS <;> simp [pkt, d, movzxDesc, isMem, isMemRm]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_movzx false _ _) hval hmat
              (fun hc => by cases hc)
          have hroles2 : collectOpRoles form.operands =
              some [.regvR, if isMem then .mem else .reg8B] := by
            simpa [d, movzxDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt.spine = _)
          have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rd, pS) from rfl] at hmf
          have heosz : w ≠ .W8 → env₂.get "EOSZ" = widthEosz w := fun hw => by
            have he := hfin.1.2.2.2.2.2.1 rfl
            rw [he]; exact expectedEosz_mkRex w false (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2
              (rmNeed8 .W8 pS) hw
          have ho0M := roleOp_regR_matches (resolveReg64_spec hrd) hrex.1 hmf.2.1
            (by cases w <;> first | exact absurd rfl hw8 | exact ho0) heosz
            (fun hw => absurd hw hw8)
          have ho1M := rmMatches_w8_of_roleOp hfin (by rfl : pkt.spine = _) rfl hs ho1
            (fun _ _ m hm => (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
              (movzxDesc_memWidth ..)) hrip
          exact ⟨Or.inl ⟨rfl, hw8⟩, _, hxd, rfl, rfl,
            hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq, ho0M, trivial,
            by cases src <;> exact ho1M⟩
        · have hw8 : w ≠ .W8 := by rcases hw32_64 with rfl | rfl <;> decide
          let d := movzxDesc true (w == .W64) isMem
          let pkt : EncPacket :=
            { iclass := "MOVZX",
              spine := .legacy (w == .W16) false
                (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W16 pS)),
              opcodes := [0x0F, 0xB7], modrm? := some (regLo3 rd, pS) }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2
                    (rmNeed8 .W16 pS))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, List.length_cons, List.length_nil, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega)
              (by simp [pkt, encodeImm])
              (fun _ => by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2
                    (rmNeed8 .W16 pS))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, encodeImm, List.length_cons, List.length_nil, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                exact ⟨by decide, fun _ => by simp⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvs) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            cases hpS : pS with
            | reg _ =>
              have himf : isMem = false := by simp [isMem, isMemRm, hpS]
              change PacketMatchesDesc pkt false false (movzxDesc true (w == .W64) isMem) = true
              rw [himf]; dsimp only [movzxDesc]
              apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                (by simp; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
                (by simp [pkt, hpS]) rfl
            | mem _ =>
              have himt : isMem = true := by simp [isMem, isMemRm, hpS]
              change PacketMatchesDesc pkt false false (movzxDesc true (w == .W64) isMem) = true
              rw [himt]
              rcases hw32_64 with rfl | rfl
              · simp only [movzxDesc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)]
                apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                  (by simp only [width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)];
                      exact option_elim_mkRex_false4 _ _ _ _)
                  (Or.inl rfl) rfl rfl (by simp [pkt, hpS]) rfl
              · simp only [movzxDesc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  width_beq_refl .W64]
                apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                  (by simp only [width_beq_refl .W64];
                      exact option_elim_mkRex_true4 _ _ _ _)
                  (Or.inl rfl) rfl rfl (by simp [pkt, hpS]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_movzx true _ _) hval hmat
              (fun hc => by cases hc)
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt.spine = _)
          have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rd, pS) from rfl] at hmf
          cases pS with
          | reg r16 =>
            have hism : isMem = false := by simp [isMem, isMemRm]
            have hroles2 : collectOpRoles form.operands = some [.regvR, .reg16B] := by
              simpa [d, movzxDesc, hism] using hroles
            obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
            have heosz : w ≠ .W8 → env₂.get "EOSZ" = widthEosz w := fun hw => by
              have he := hfin.1.2.2.2.2.2.1 (by simp [movzxDesc, hism])
              rw [he]; exact expectedEosz_mkRex w false (regHi1 rd) (rmRexXB (.reg r16)).1
                (rmRexXB (.reg r16)).2 (rmNeed8 .W16 (.reg r16)) hw
            have ho0M := roleOp_regR_matches (resolveReg64_spec hrd) hrex.1 hmf.2.1
              (by cases w <;> first | exact absurd rfl hw8 | exact ho0) heosz
              (fun hw => absurd hw hw8)
            cases src with
            | mem sa =>
              obtain ⟨_, _, hbad⟩ := resolveRm_mem_eq hs; cases hbad
            | reg rsrc =>
              obtain ⟨r16', hr16, hEq⟩ := resolveRm_reg_eq hs
              injection hEq with hEq'; subst hEq'
              have hrexb : env₂.get "REXB" = (if regHi1 r16 then 1 else 0) := by
                have h' := hrex.2.2; rw [rmRexXB] at h'; exact h'
              exact ⟨Or.inr ⟨rfl, hw32_64⟩, _, hxd, rfl, rfl,
                hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq, ho0M, trivial,
                roleOp_reg_fixedW_matches (role := .reg16B) (resolveReg64_spec hr16)
                  ⟨rfl, ho1, hrexb, hmf.2.2⟩⟩
          | mem ma =>
            have hism : isMem = true := by simp [isMem, isMemRm]
            cases src with
            | reg rsrc =>
              obtain ⟨_, _, hbad⟩ := resolveRm_reg_eq hs; cases hbad
            | mem sa =>
              obtain ⟨ma', hma, hEq⟩ := resolveRm_mem_eq hs
              injection hEq with hEq'; subst hEq'
              have hxb : env₂.get "REXX" = (if (addrRexXB ma).1 then 1 else 0) ∧
                  env₂.get "REXB" = (if (addrRexXB ma).2 then 1 else 0) := by
                have h' := hrex.2; rw [rmRexXB] at h'; exact h'
              rcases hw32_64 with rfl | rfl
              · have hroles2 : collectOpRoles form.operands = some [.reg32R, .mem] := by
                  simpa [d, movzxDesc, hism,
                    width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)] using hroles
                obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
                obtain ⟨m, hm, hxm⟩ :=
                  roleOp_mem_matches hfin rfl hma hxb (fun c d32 _ _ hr => hrip c d32 hr) ho1
                have hmw1 : o1.width = "w" :=
                  (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                    (movzxDesc_memWidth ..)
                exact ⟨Or.inr ⟨rfl, Or.inl rfl⟩, _, hxd, rfl, rfl,
                  hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq,
                  roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
                    ⟨rfl, ho0, hrex.1, hmf.2.1⟩,
                  trivial, ⟨m, hm, hxm, hmw1⟩⟩
              · have hroles2 : collectOpRoles form.operands = some [.reg64R, .mem] := by
                  simpa [d, movzxDesc, hism, width_beq_refl .W64] using hroles
                obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
                obtain ⟨m, hm, hxm⟩ :=
                  roleOp_mem_matches hfin rfl hma hxb (fun c d32 _ _ hr => hrip c d32 hr) ho1
                have hmw1 : o1.width = "w" :=
                  (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                    (movzxDesc_memWidth ..)
                exact ⟨Or.inr ⟨rfl, Or.inr rfl⟩, _, hxd, rfl, rfl,
                  hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq,
                  roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
                    ⟨rfl, ho0, hrex.1, hmf.2.1⟩,
                  trivial, ⟨m, hm, hxm, hmw1⟩⟩

/-! ## 3. `SETcc`, `CMOVcc`, `LEA` Soundness -/

theorem setcc_body_len_eq (cc : CondCode) (dst : Dst .W8)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let rm ← resolveRm rr1 0 dst
      @Except.ok String EncPacket
        { iclass := "SET" ++ condIclass cc,
          spine := .legacy false false
            (mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm)),
          opcodes := [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)],
          modrm? := some (0#3, rm) }) = .ok p1 →
    (do
      let rm ← resolveRm rr2 0 dst
      @Except.ok String EncPacket
        { iclass := "SET" ++ condIclass cc,
          spine := .legacy false false
            (mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm)),
          opcodes := [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)],
          modrm? := some (0#3, rm) }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 dst with
  | error _ => rw [hs1] at h1; cases h1
  | ok rm1 =>
    cases hs2 : resolveRm rr2 0 dst with
    | error _ => rw [hs2] at h2; cases h2
    | ok rm2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have hs := resolveRm_shape_eq hs1 hs2
      have hsp : (encodeSpine (.legacy false false
          (mkRex? false false (rmRexXB rm1).1 (rmRexXB rm1).2 (rmNeed8 .W8 rm1)))).length =
          (encodeSpine (.legacy false false
            (mkRex? false false (rmRexXB rm2).1 (rmRexXB rm2).2 (rmNeed8 .W8 rm2)))).length := by
        rw [hs.1, hs.2.1]
      exact encodePacket_shape_len_eq hsp rfl rfl (hs.2.2.2.1 _) rfl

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
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (setcc_body_len_eq cc dst)
  dsimp only [bind, Except.bind] at hk
  cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 dst with
  | error _ => rw [hs] at hk; cases hk
  | ok rm =>
    rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
    have hv := validRm_of_resolveRm hs
    let isMem := isMemRm rm
    let d := setccDesc cc isMem
    let pkt : EncPacket :=
      { iclass := "SET" ++ condIclass cc,
        spine := .legacy false false
          (mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm)),
        opcodes := [0x0F, UInt8.ofNat (0x90 + (encCond cc).toNat)],
        modrm? := some (0#3, rm) }
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
            (rex? := mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm))
            (by decide)
          simp only [pkt, List.length_cons, List.length_nil, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
        (by simp [pkt, encodeImm])
        (fun _ => by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
            (rex? := mkRex? false false (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 .W8 rm))
            (by decide)
          simp only [pkt, encodeImm, List.length_cons, List.length_nil, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by
          simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
          exact ⟨by decide, fun _ => by simp⟩)
        (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
        (fun g rm0 hm => by
          simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
          rw [← hm.2]; exact hv) hlen
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
      · cases cc <;> rfl
      · rfl
      · simp [d, setccDesc]; exact option_elim_const_true _
      · exact Or.inl rfl
      · rfl
      · rfl
      · cases rm <;> simp [pkt, d, setccDesc, isMem, isMemRm]
      · rfl
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail (hasFormSpec_setcc cc isMem) hval hmat
        (fun hc => by cases hc)
    have hroles2 : collectOpRoles form.operands = some [if isMem then .mem else .reg8B] := by
      simpa [d, setccDesc] using hroles
    obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 hroles2
    have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have ho0M := rmMatches_w8_of_roleOp hfin rfl rfl hs ho0
      (fun _ _ m hm => (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
        (setccDesc_memWidth ..)) hrip
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
      o0, hopsEq, ho0M⟩

theorem cmovcc_body_len_eq (cc : CondCode) (w : Width) (rd : Reg64) (s : RegOrMem w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let rm ← resolveRm rr1 0 s
      @Except.ok String EncPacket
        { iclass := "CMOV" ++ condIclass cc, spine := mkLegacySpine w false (regHi1 rd) rm,
          opcodes := [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)],
          modrm? := some (regLo3 rd, rm) }) = .ok p1 →
    (do
      let rm ← resolveRm rr2 0 s
      @Except.ok String EncPacket
        { iclass := "CMOV" ++ condIclass cc, spine := mkLegacySpine w false (regHi1 rd) rm,
          opcodes := [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)],
          modrm? := some (regLo3 rd, rm) }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 s with
  | error _ => rw [hs1] at h1; cases h1
  | ok rm1 =>
    cases hs2 : resolveRm rr2 0 s with
    | error _ => rw [hs2] at h2; cases h2
    | ok rm2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have hs := resolveRm_shape_eq hs1 hs2
      have hsp : (encodeSpine (mkLegacySpine w false (regHi1 rd) rm1)).length =
          (encodeSpine (mkLegacySpine w false (regHi1 rd) rm2)).length := by
        apply mkLegacySpine_len_eq _ _ _ _ _ _ _ _ _ _ _ rfl rfl
        rw [hs.1, hs.2.1]
      exact encodePacket_shape_len_eq hsp rfl rfl (hs.2.2.2.1 _) rfl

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
        xedRmMatches src o1 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (cmovcc_body_len_eq cc w rd src)
  dsimp only [bind, Except.bind] at hk
  cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src with
  | error _ => rw [hs] at hk; cases hk
  | ok rm =>
    rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
    have hv := validRm_of_resolveRm hs
    let isMem := isMemRm rm
    let d := cmovccDesc cc isMem
    let pkt : EncPacket :=
      { iclass := "CMOV" ++ condIclass cc, spine := mkLegacySpine w false (regHi1 rd) rm,
        opcodes := [0x0F, UInt8.ofNat (0x40 + (encCond cc).toNat)],
        modrm? := some (regLo3 rd, rm) }
    have hspLen := spine4_legacy_len_le_3 (w == .W16) false
      (mkRex? (w == .W64) (regHi1 rd) (rmRexXB rm).1 (rmRexXB rm).2 (rmNeed8 w rm || false))
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by simp only [pkt, mkLegacySpine, List.length_cons, List.length_nil,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
        (by simp [pkt, encodeImm])
        (fun _ => by
          simp only [pkt, mkLegacySpine, encodeImm, List.length_cons, List.length_nil,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢
          omega)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by
          simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
          exact ⟨by decide, fun _ => by simp⟩)
        (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
        (fun g rm0 hm => by
          simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
          rw [← hm.2]; exact hv) hlen
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
      · cases cc <;> rfl
      · rfl
      · simp [d, cmovccDesc]; exact option_elim_const_true _
      · exact Or.inl rfl
      · rfl
      · rfl
      · cases rm <;> simp [pkt, d, cmovccDesc, isMem, isMemRm]
      · rfl
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail (hasFormSpec_cmovcc cc isMem) hval hmat
        (fun hc => by cases hc)
    have hroles2 : collectOpRoles form.operands =
        some [.regvR, if isMem then .mem else .regvB] := by
      simpa [d, cmovccDesc] using hroles
    obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
    have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
    have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have ho0M := regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd
      (fun hw _ => absurd hw hw8) (by simpa [hw8f] using ho0)
    have ho1' : RoleOpMatches env₂
        (if isMemRm rm then .mem else if w == .W8 then .reg8B else .regvB) o1 := by
      cases rm <;> simpa [isMem, isMemRm, hw8f] using ho1
    have hmw1 : ∀ ma, rm = .mem ma → ∀ m, o1.mem? = some m →
        o1.width = (if w == .W8 then "b" else "v") :=
      fun _ _ m hm =>
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
          ((cmovccDesc_memWidth ..).trans (by simp [hw8f]))
    have ho1M := rmMatches_of_roleOp_rip0 hfin rfl rfl rfl rfl hs ho1' hmw1 (fun _ _ => hrip)
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
      o0, o1, hopsEq, ho0M, ho1M⟩

theorem lea_body_len_eq (w : Width) (rd : Reg64) (a : AddrExpr)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let ma ← resolveMemAddr rr1 0 a
      @Except.ok String EncPacket
        { iclass := "LEA", spine := mkLegacySpine w false (regHi1 rd) (.mem ma),
          opcodes := [0x8D], modrm? := some (regLo3 rd, .mem ma) }) = .ok p1 →
    (do
      let ma ← resolveMemAddr rr2 0 a
      @Except.ok String EncPacket
        { iclass := "LEA", spine := mkLegacySpine w false (regHi1 rd) (.mem ma),
          opcodes := [0x8D], modrm? := some (regLo3 rd, .mem ma) }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases ha1 : resolveMemAddr rr1 0 a with
  | error _ => rw [ha1] at h1; cases h1
  | ok ma1 =>
    cases ha2 : resolveMemAddr rr2 0 a with
    | error _ => rw [ha2] at h2; cases h2
    | ok ma2 =>
      rw [ha1] at h1; rw [ha2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      have ha := resolveMemAddr_shape_eq ha1 ha2
      have hsp : (encodeSpine (mkLegacySpine w false (regHi1 rd) (.mem ma1))).length =
          (encodeSpine (mkLegacySpine w false (regHi1 rd) (.mem ma2))).length := by
        apply mkLegacySpine_len_eq _ _ _ _ _ _ _ _ _ _ _ rfl rfl
        simp [rmRexXB, rmNeed8, ha.1]
      exact encodePacket_shape_len_eq hsp rfl rfl (ha.2.2 _) rfl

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
        (∃ m, o1.mem? = some m ∧ xedMemMatches a m pc (encodePacket p).length labels) := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (lea_body_len_eq w rd a)
  dsimp only [bind, Except.bind] at hk
  cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
  | error _ => rw [ha] at hk; cases hk
  | ok ma =>
    rw [ha] at hk; simp only [Except.ok.injEq] at hk; subst hk
    have hva := validMemAddr_of_resolveMemAddr ha
    let pkt : EncPacket :=
      { iclass := "LEA", spine := mkLegacySpine w false (regHi1 rd) (.mem ma),
        opcodes := [0x8D], modrm? := some (regLo3 rd, .mem ma) }
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
            (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB (.mem ma)).1
              (rmRexXB (.mem ma)).2 (rmNeed8 w (.mem ma) || false))
            (by cases (w == .W16) <;> decide)
          simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
        (by simp [pkt, encodeImm])
        (fun _ => by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
            (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB (.mem ma)).1
              (rmRexXB (.mem ma)).2 (rmNeed8 w (.mem ma) || false))
            (by cases (w == .W16) <;> decide)
          simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton, List.length_nil,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by
          simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
          exact ⟨by decide, fun hc => by cases hc⟩)
        (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
        (fun g rm0 hm => by
          simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
          rw [← hm.2]; exact hva) hlen
    have hmat : PacketMatchesDesc pkt false false leaDesc = true :=
      packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
        (by simp [leaDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
        (by simp [pkt, leaDesc]) rfl
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail hasFormSpec_lea hval hmat (fun hc => by cases hc)
    have hroles2 : collectOpRoles form.operands = some [.regvR, .mem] := by
      simpa [leaDesc] using hroles
    obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
    have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
    have ho0M := regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd
      (fun hw _ => absurd hw hw8) (by simpa [hw8f] using ho0)
    have ho1M := memMatches_of_roleOp_rip0 hfin rfl rfl ha ho1 hrip
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
      o0, o1, hopsEq, ho0M, ho1M⟩

/-! ## 4. `TEST` Soundness -/

theorem test_body_len_eq (w : Width) (a : RegOrMem w) (b : Operand w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let ra ← resolveRm rr1 0 a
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
      | .regOrMem (.mem _) => throw "test second operand cannot be memory") = .ok p1 →
    (do
      let ra ← resolveRm rr2 0 a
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
      | .regOrMem (.mem _) => throw "test second operand cannot be memory") = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases ha1 : resolveRm rr1 0 a with
  | error _ => rw [ha1] at h1; cases h1
  | ok ra1 =>
    cases ha2 : resolveRm rr2 0 a with
    | error _ => rw [ha2] at h2; cases h2
    | ok ra2 =>
      rw [ha1] at h1; rw [ha2] at h2; dsimp only at h1 h2
      have hs := resolveRm_shape_eq ha1 ha2
      cases b with
      | imm c =>
        dsimp only [bind, Except.bind] at h1 h2
        cases hiv : resolveImmVal w c with
        | error _ => rw [hiv] at h1; cases h1
        | ok iv =>
          rw [hiv] at h1 h2; dsimp only at h1 h2
          have hra : (ra1 == Rm.reg Reg64.rax) = (ra2 == Rm.reg Reg64.rax) := hs.2.2.2.2
          by_cases hax : (ra1 == Rm.reg Reg64.rax) = true
          · have hax2 : (ra2 == Rm.reg Reg64.rax) = true := hra ▸ hax
            simp only [hax, hax2, ↓reduceIte, Except.ok.injEq] at h1 h2
            subst h1; subst h2; rfl
          · have haxF : (ra1 == Rm.reg Reg64.rax) = false := Bool.eq_false_iff.mpr hax
            have hax2F : (ra2 == Rm.reg Reg64.rax) = false := hra ▸ haxF
            simp only [haxF, hax2F, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h1 h2
            subst h1; subst h2
            have hsp : (encodeSpine (mkLegacySpine w false false ra1)).length =
                (encodeSpine (mkLegacySpine w false false ra2)).length := by
              apply mkLegacySpine_len_eq _ _ _ _ _ _ _ _ _ _ _ rfl rfl
              rw [hs.1, hs.2.1]
            exact encodePacket_shape_len_eq hsp rfl rfl (hs.2.2.2.1 _) rfl
      | regOrMem rm =>
        cases rm with
        | mem _ => cases h1
        | reg sr =>
          dsimp only [bind, Except.bind] at h1 h2
          cases hr : resolveReg64 sr with
          | error _ => rw [hr] at h1; cases h1
          | ok rs =>
            rw [hr] at h1 h2; simp only [Except.ok.injEq] at h1 h2
            subst h1; subst h2
            have hsp : (encodeSpine (mkLegacySpine w false (regHi1 rs) ra1
                (w == .W8 && isLow8Rex rs))).length =
                (encodeSpine (mkLegacySpine w false (regHi1 rs) ra2
                  (w == .W8 && isLow8Rex rs))).length := by
              apply mkLegacySpine_len_eq _ _ _ _ _ _ _ _ _ _ _ rfl rfl
              rw [hs.1, hs.2.1]
            exact encodePacket_shape_len_eq hsp rfl rfl (hs.2.2.2.1 _) rfl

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
  let d := testAlDesc isW8
  have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
    encodePacket_len_bounds (by simp [pkt, testAlPacket])
      (by
        have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
          (rex? := mkRex? (w == .W64) false false false false)
          (by cases (w == .W16) <;> decide)
        simp only [pkt, testAlPacket, List.length_singleton, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega)
      (by cases w <;> simp [pkt, testAlPacket, mkImmWidth, encodeImm, u16LE, u32LE])
      (fun h => by simp [pkt, testAlPacket] at h)
  have hval : validPacket pkt = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt, testAlPacket, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        cases (w == .W8) <;> exact ⟨by decide, fun hc => by revert hc; decide⟩)
      (fun h0 => by simp [pkt, testAlPacket] at h0)
      (fun _ _ _ hs => by simp [pkt, testAlPacket] at hs)
      (fun _ _ hm => by simp [pkt, testAlPacket] at hm) hlen
  have heosz : ∀ h66 rex?, expectedEosz (.legacy h66 false rex?) =
      if rex?.elim false (·.1) then 3 else if h66 then 1 else 2 := by
    intro h66 rex?
    cases rex? with
    | none => rfl
    | some rx => rcases rx with ⟨w0, _, _, _⟩; cases w0 <;> rfl
  have hmat : PacketMatchesDesc pkt false false d = true := by
    apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
    · cases hw8 : (w == Width.W8) <;> simp [pkt, testAlPacket, d, testAlDesc, isW8, hw8] <;> decide
    · rfl
    · simp [d, testAlDesc]; exact option_elim_const_true _
    · exact Or.inl rfl
    · cases (w == .W8) <;> rfl
    · rfl
    · simp [pkt, testAlPacket, d, testAlDesc]
    · cases w <;> simp [pkt, testAlPacket, d, testAlDesc, isW8, mkImmWidth, heosz, mkRex?,
        width_beq_refl .W8, width_beq_false_of_ne (by decide : Width.W16 ≠ .W8),
        width_beq_false_of_ne (by decide : Width.W32 ≠ .W8),
        width_beq_false_of_ne (by decide : Width.W64 ≠ .W8)] <;> decide
  obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
    encodePacket_decodes_of_desc tail (hasFormSpec_testAl isW8) hval hmat (fun hc => by cases hc)
  have hroles2 : collectOpRoles form.operands = some [if isW8 then .al else .orAX, .imm] := by
    simpa [d, testAlDesc] using hroles
  obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
  rcases ho1 with ⟨ivVal, hivEq, huimm⟩
  have himmU := hfin.2.2.2.2.2
  simp only [ImmEnvAt, pkt, testAlPacket] at himmU
  have himmM : xedImmMatches w (env₂.get "IMM_WIDTH") ivVal c := by
    cases w <;> simp only [mkImmWidth] at himmU <;>
      rw [himmU.2, huimm, himmU.1] <;>
      simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
  have hrspec := resolveReg64_spec hr
  have ho0M : xedRmMatches (.reg r) o0 env₂ pc sz labels := by
    cases w with
    | W8 =>
      obtain ⟨nm, hnm, hxm⟩ := roleOp_reg_fixedW_matches (role := .al) hrspec ⟨rfl, rfl, ho0⟩
      exact ⟨nm, hnm, hxm⟩
    | W16 =>
      have heoszVal : env₂.get "EOSZ" = widthEosz .W16 := by
        have he := hfin.1.2.2.2.2.2.1 rfl
        rw [he]; rfl
      exact roleOp_reg_fixedW_matches (role := .orAX) hrspec ⟨rfl, ho0, heoszVal⟩
    | W32 =>
      have heoszVal : env₂.get "EOSZ" = widthEosz .W32 := by
        have he := hfin.1.2.2.2.2.2.1 rfl
        rw [he]; rfl
      exact roleOp_reg_fixedW_matches (role := .orAX) hrspec ⟨rfl, ho0, heoszVal⟩
    | W64 =>
      have heoszVal : env₂.get "EOSZ" = widthEosz .W64 := by
        have he := hfin.1.2.2.2.2.2.1 rfl
        rw [he]; rfl
      exact roleOp_reg_fixedW_matches (role := .orAX) hrspec ⟨rfl, ho0, heoszVal⟩
  have hpre := prefix_fields_of_final hfin
  have hsp0 : pkt.spine = .legacy (w == .W16) false (mkRex? (w == .W64) false false false false) :=
    rfl
  have hoszRep := hpre.2.2.2.1 _ _ _ hsp0
  exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
    o0, o1, hopsEq, ho0M, ivVal, hivEq, himmM⟩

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
        xedOpdMatches b o1 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (test_body_len_eq w a b)
  dsimp only [bind, Except.bind] at hk
  cases ha : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 a with
  | error _ => rw [ha] at hk; cases hk
  | ok ra =>
    rw [ha] at hk; dsimp only at hk
    have hv := validRm_of_resolveRm ha
    cases b with
    | imm c =>
      dsimp only [bind, Except.bind] at hk
      cases hiv : resolveImmVal w c with
      | error _ => rw [hiv] at hk; cases hk
      | ok iv =>
        rw [hiv] at hk; dsimp only at hk
        by_cases hax : (ra == .reg .rax) = true
        · simp only [hax, ↓reduceIte, Except.ok.injEq] at hk; subst hk
          have hrax : ra = .reg .rax := beq_iff_eq.mp hax
          cases a with
          | mem sa =>
            obtain ⟨_, _, hbad⟩ := resolveRm_mem_eq ha
            rw [hrax] at hbad; cases hbad
          | reg sr =>
            obtain ⟨r64, hr, hEq⟩ := resolveRm_reg_eq ha
            rw [hrax] at hEq; injection hEq with hEq'; subst hEq'
            exact test_imm_al_sound tail hr hiv
        · have haxF : (ra == .reg .rax) = false := Bool.eq_false_iff.mpr hax
          simp only [haxF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hk; subst hk
          let isW8 := w == .W8
          let isMem := isMemRm ra
          let d := testImmDesc isW8 isMem
          let pkt : EncPacket :=
            { iclass := "TEST", spine := mkLegacySpine w false false ra,
              opcodes := [if isW8 then 0xF6 else 0xF7],
              modrm? := some (0#3, ra), imm := mkImmWidth w iv }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) false (rmRexXB ra).1 (rmRexXB ra).2
                    (rmNeed8 w ra || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega)
              (by cases w <;> simp [pkt, mkImmWidth, encodeImm, u16LE, u32LE])
              (fun _ => by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) false (rmRexXB ra).1 (rmRexXB ra).2
                    (rmNeed8 w ra || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, mkImmWidth, encodeImm, List.length_cons,
                  List.length_nil, Bool.or_false, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                cases w <;> simp [u16LE, u32LE] <;> omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                cases isW8 <;> exact ⟨by decide, fun hc => by revert hc; decide⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hv) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
            · cases hw8 : isW8 <;> simp [pkt, d, testImmDesc, hw8] <;> decide
            · rfl
            · simp [d, testImmDesc]; exact option_elim_const_true _
            · exact Or.inl rfl
            · cases isW8 <;> rfl
            · rfl
            · cases ra <;> simp [pkt, d, testImmDesc, isMem, isMemRm]
            · cases w <;>
                simp [pkt, d, testImmDesc, isW8, mkImmWidth, widthEosz,
                  expectedEosz_mkLegacySpine, width_beq_refl .W8,
                  width_beq_false_of_ne (by decide : Width.W16 ≠ .W8),
                  width_beq_false_of_ne (by decide : Width.W32 ≠ .W8),
                  width_beq_false_of_ne (by decide : Width.W64 ≠ .W8)]
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_testImm isW8 isMem) hval hmat
              (fun hc => by cases hc)
          have hroles2 : collectOpRoles form.operands =
              some [if isMem then .mem else if isW8 then .reg8B else .regvB, .imm] := by
            simpa [d, testImmDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          rcases ho1 with ⟨ivVal, hivEq, huimm⟩
          have himmU := hfin.2.2.2.2.2
          simp only [ImmEnvAt, pkt] at himmU
          have himmM : xedImmMatches w (env₂.get "IMM_WIDTH") ivVal c := by
            cases w <;> simp only [mkImmWidth] at himmU <;>
              rw [himmU.2, huimm, himmU.1] <;>
              simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
          have ho0' : RoleOpMatches env₂
              (if isMemRm ra then .mem else if w == .W8 then .reg8B else .regvB) o0 := by
            simpa [isMem, isW8] using ho0
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hmw0 : ∀ ma, ra = .mem ma → ∀ m, o0.mem? = some m →
              o0.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (testImmDesc_memWidth ..)
          have ho0M := rmMatches_of_roleOp_rip0 hfin rfl rfl rfl rfl ha ho0' hmw0 (fun _ _ => hrip)
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, hopsEq, ho0M, ivVal, hivEq, himmM⟩
    | regOrMem rm =>
      cases rm with
      | mem _ => cases hk
      | reg sr =>
        dsimp only [bind, Except.bind] at hk
        cases hr : resolveReg64 sr with
        | error _ => rw [hr] at hk; cases hk
        | ok rs =>
          rw [hr] at hk; simp only [Except.ok.injEq] at hk; subst hk
          let isW8 := w == .W8
          let isMem := isMemRm ra
          let e8 := isW8 && isLow8Rex rs
          let d := testRegDesc isW8 isMem
          let pkt : EncPacket :=
            { iclass := "TEST", spine := mkLegacySpine w false (regHi1 rs) ra e8,
              opcodes := [if isW8 then 0x84 else 0x85], modrm? := some (regLo3 rs, ra) }
          have hspLen := spine4_legacy_len_le_3 (w == .W16) false
            (mkRex? (w == .W64) (regHi1 rs) (rmRexXB ra).1 (rmRexXB ra).2 (rmNeed8 w ra || e8))
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
              (by simp [pkt, encodeImm])
              (fun _ => by
                simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton, List.length_nil,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢
                omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                cases isW8 <;> exact ⟨by decide, fun hc => by cases hc⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hv) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
            · cases hw8 : isW8 <;> simp [pkt, d, testRegDesc, hw8] <;> decide
            · rfl
            · simp [d, testRegDesc]; exact option_elim_const_true _
            · exact Or.inl rfl
            · cases isW8 <;> rfl
            · rfl
            · cases ra <;> simp [pkt, d, testRegDesc, isMem, isMemRm]
            · rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_testReg isW8 isMem) hval hmat
              (fun hc => by cases hc)
          have hroles2 : collectOpRoles form.operands =
              some [if isMem then .mem else if isW8 then .reg8B else .regvB,
                if isW8 then .reg8R else .regvR] := by
            simpa [d, testRegDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          have ho0' : RoleOpMatches env₂
              (if isMemRm ra then .mem else if w == .W8 then .reg8B else .regvB) o0 := by
            simpa [isMem, isW8] using ho0
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hmw0 : ∀ ma, ra = .mem ma → ∀ m, o0.mem? = some m →
              o0.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (testRegDesc_memWidth ..)
          have ho0M := rmMatches_of_roleOp_rip0 hfin rfl rfl rfl rfl ha ho0' hmw0 (fun _ _ => hrip)
          have ho1M := regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hr
            (fun hw hlo => by simp [e8, isW8, hw, width_beq_refl .W8, hlo]) ho1
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, hopsEq, ho0M, ho1M⟩

/-! ## 5. 2-Operand `IMUL` Soundness -/

theorem imul2_body_len_eq (w : Width) (rd : Reg64) (s : Operand w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      match s with
      | .imm c =>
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
      | .regOrMem rm =>
        let srm ← resolveRm rr1 0 rm
        @Except.ok String EncPacket
          { iclass := "IMUL", spine := mkLegacySpine w false (regHi1 rd) srm,
            opcodes := [0x0F, 0xAF], modrm? := some (regLo3 rd, srm) }) = .ok p1 →
    (do
      match s with
      | .imm c =>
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
      | .regOrMem rm =>
        let srm ← resolveRm rr2 0 rm
        @Except.ok String EncPacket
          { iclass := "IMUL", spine := mkLegacySpine w false (regHi1 rd) srm,
            opcodes := [0x0F, 0xAF], modrm? := some (regLo3 rd, srm) }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases s with
  | imm c =>
    rw [h1] at h2; simp only [Except.ok.injEq] at h2; subst h2; rfl
  | regOrMem rm =>
    dsimp only [bind, Except.bind] at h1 h2
    cases hs1 : resolveRm rr1 0 rm with
    | error _ => rw [hs1] at h1; cases h1
    | ok srm1 =>
      cases hs2 : resolveRm rr2 0 rm with
      | error _ => rw [hs2] at h2; cases h2
      | ok srm2 =>
        rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
        subst h1; subst h2
        have hs := resolveRm_shape_eq hs1 hs2
        have hsp : (encodeSpine (mkLegacySpine w false (regHi1 rd) srm1)).length =
            (encodeSpine (mkLegacySpine w false (regHi1 rd) srm2)).length := by
          apply mkLegacySpine_len_eq _ _ _ _ _ _ _ _ _ _ _ rfl rfl
          rw [hs.1, hs.2.1]
        exact encodePacket_shape_len_eq hsp rfl rfl (hs.2.2.2.1 _) rfl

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
  dsimp only [bind, Except.bind] at h
  by_cases hw8 : w = .W8
  · subst hw8; cases h
  · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
    simp only [hw8f, Bool.false_eq_true, ↓reduceIte] at h
    cases hrd : resolveReg64 d with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h; dsimp only at h
      obtain ⟨_, _, hk⟩ := withRipEst_spec h (imul2_body_len_eq w rd s)
      cases s with
      | imm c =>
        dsimp only [bind, Except.bind] at hk
        cases hiv : resolveImmVal w c with
        | error _ => rw [hiv] at hk; cases hk
        | ok iv =>
          rw [hiv] at hk; dsimp only at hk
          by_cases hfit : fitsImm8 w iv = true
          · simp only [hfit, ↓reduceIte, Except.ok.injEq] at hk; subst hk
            let fd := imulImmDesc true
            let pkt : EncPacket :=
              { iclass := "IMUL", spine := mkLegacySpine w false (regHi1 rd) (.reg rd),
                opcodes := [0x6B], modrm? := some (regLo3 rd, .reg rd),
                imm := .u8 (iv.truncate 8) }
            have hspLen := spine4_legacy_len_le_3 (w == .W16) false
              (mkRex? (w == .W64) (regHi1 rd) (rmRexXB (.reg rd)).1 (rmRexXB (.reg rd)).2
                (rmNeed8 w (.reg rd) || false))
            have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
              encodePacket_len_bounds (by simp [pkt])
                (by simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
                (by simp [pkt, encodeImm])
                (fun _ => by
                  simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton,
                    Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢
                  omega)
            have hval : validPacket pkt = true :=
              validPacket_legacy_std ⟨_, _, _, rfl⟩
                (fun b0 br h0 => by
                  simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                  exact ⟨by decide, fun hc => by cases hc⟩)
                (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
                (fun g rm0 hm => by
                  simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                  rw [← hm.2]; rfl) hlen
            have hmat : PacketMatchesDesc pkt false false fd = true :=
              packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                (by simp [fd, imulImmDesc]; exact option_elim_const_true _)
                (Or.inl rfl) rfl rfl (by simp [pkt, fd, imulImmDesc]) rfl
            obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
              encodePacket_decodes_of_desc tail (hasFormSpec_imulImm true) hval hmat
                (fun hc => by cases hc)
            have hroles2 : collectOpRoles form.operands = some [.regvR, .regvB, .imm] := by
              simpa [fd, imulImmDesc] using hroles
            obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles2
            rcases ho2 with ⟨ivVal, hivEq, huimm⟩
            have himmU := hfin.2.2.2.2.2
            simp only [ImmEnvAt, pkt] at himmU
            have himmM : xedImmMatches w (env₂.get "IMM_WIDTH") ivVal c := by
              rw [himmU.2, huimm, himmU.1]
              exact fitsImm8_xedImmMatches hiv hfit
            have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
            have ho0M := regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd
              (fun hw _ => absurd hw hw8) (by simpa [hw8f] using ho0)
            have hrmM := rmMatches_of_roleOp (resRip := fun _ _ => .ok 0#32)
              (sz := (encodePacket pkt).length) (pc := pc) (labels := labels)
              (rm := .reg d) hfin rfl rfl rfl rfl
              (by simp [resolveRm, bind, Except.bind, hrd])
              (by simpa [isMemRm, hw8f] using ho1)
              (fun _ hbad => by cases hbad) (fun _ hbad => by cases hbad)
            rcases hrmM with ⟨nm1, ho1Eq, hrm1M⟩
            exact ⟨hw8, _, hxd, rfl, rfl,
              hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
              o0, o1, o2, ivVal, hopsEq, ho0M, ⟨nm1, ho1Eq, hrm1M⟩, hivEq, himmM⟩
          · have hfitF : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hfit
            simp only [hfitF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hk; subst hk
            let fd := imulImmDesc false
            let pkt : EncPacket :=
              { iclass := "IMUL", spine := mkLegacySpine w false (regHi1 rd) (.reg rd),
                opcodes := [0x69], modrm? := some (regLo3 rd, .reg rd),
                imm := mkImmWidth w iv }
            have hspLen := spine4_legacy_len_le_3 (w == .W16) false
              (mkRex? (w == .W64) (regHi1 rd) (rmRexXB (.reg rd)).1 (rmRexXB (.reg rd)).2
                (rmNeed8 w (.reg rd) || false))
            have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
              encodePacket_len_bounds (by simp [pkt])
                (by simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
                (by cases w <;> simp [pkt, mkImmWidth, encodeImm, u16LE, u32LE])
                (fun _ => by
                  simp only [pkt, mkLegacySpine, mkImmWidth, encodeImm, List.length_cons,
                    List.length_nil, Bool.or_false, Option.isSome_none,
                    Bool.false_eq_true, ↓reduceIte] at hspLen ⊢
                  cases w <;> simp [u16LE, u32LE] <;> omega)
            have hval : validPacket pkt = true :=
              validPacket_legacy_std ⟨_, _, _, rfl⟩
                (fun b0 br h0 => by
                  simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                  exact ⟨by decide, fun hc => by cases hc⟩)
                (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
                (fun g rm0 hm => by
                  simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                  rw [← hm.2]; rfl) hlen
            have hmat : PacketMatchesDesc pkt false false fd = true :=
              packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                (by simp [fd, imulImmDesc]; exact option_elim_const_true _)
                (Or.inl rfl) rfl rfl (by simp [pkt, fd, imulImmDesc])
                (by cases w with
                  | W8 => exact absurd rfl hw8
                  | W16 | W32 | W64 =>
                    simp [pkt, fd, imulImmDesc, mkImmWidth, widthEosz,
                      expectedEosz_mkLegacySpine])
            obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
              encodePacket_decodes_of_desc tail (hasFormSpec_imulImm false) hval hmat
                (fun hc => by cases hc)
            have hroles2 : collectOpRoles form.operands = some [.regvR, .regvB, .imm] := by
              simpa [fd, imulImmDesc] using hroles
            obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles2
            rcases ho2 with ⟨ivVal, hivEq, huimm⟩
            have himmU := hfin.2.2.2.2.2
            simp only [ImmEnvAt, pkt] at himmU
            have himmM : xedImmMatches w (env₂.get "IMM_WIDTH") ivVal c := by
              cases w with
              | W8 => exact absurd rfl hw8
              | W16 | W32 | W64 =>
                simp only [mkImmWidth] at himmU
                rw [himmU.2, huimm, himmU.1]
                simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
            have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
            have ho0M := regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd
              (fun hw _ => absurd hw hw8) (by simpa [hw8f] using ho0)
            have hrmM := rmMatches_of_roleOp (resRip := fun _ _ => .ok 0#32)
              (sz := (encodePacket pkt).length) (pc := pc) (labels := labels)
              (rm := .reg d) hfin rfl rfl rfl rfl
              (by simp [resolveRm, bind, Except.bind, hrd])
              (by simpa [isMemRm, hw8f] using ho1)
              (fun _ hbad => by cases hbad) (fun _ hbad => by cases hbad)
            rcases hrmM with ⟨nm1, ho1Eq, hrm1M⟩
            exact ⟨hw8, _, hxd, rfl, rfl,
              hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
              o0, o1, o2, ivVal, hopsEq, ho0M, ⟨nm1, ho1Eq, hrm1M⟩, hivEq, himmM⟩
      | regOrMem rm =>
        dsimp only [bind, Except.bind] at hk
        cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 rm with
        | error _ => rw [hs] at hk; cases hk
        | ok srm =>
          rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
          have hv := validRm_of_resolveRm hs
          let isMem := isMemRm srm
          let fd := imulRegRmDesc isMem
          let pkt : EncPacket :=
            { iclass := "IMUL", spine := mkLegacySpine w false (regHi1 rd) srm,
              opcodes := [0x0F, 0xAF], modrm? := some (regLo3 rd, srm) }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB srm).1 (rmRexXB srm).2
                    (rmNeed8 w srm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, List.length_cons, List.length_nil,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega)
              (by simp [pkt, encodeImm])
              (fun _ => by
                have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                  (rex? := mkRex? (w == .W64) (regHi1 rd) (rmRexXB srm).1 (rmRexXB srm).2
                    (rmNeed8 w srm || false))
                  (by cases (w == .W16) <;> decide)
                simp only [pkt, mkLegacySpine, encodeImm, List.length_cons, List.length_nil,
                  Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
                omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                exact ⟨by decide, fun _ => by simp⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hv) hlen
          have hmat : PacketMatchesDesc pkt false false fd = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
              (by simp [fd, imulRegRmDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
              (by cases srm <;> simp [pkt, fd, imulRegRmDesc, isMem, isMemRm]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_imulRegRm isMem) hval hmat
              (fun hc => by cases hc)
          have hroles2 : collectOpRoles form.operands =
              some [.regvR, if isMem then .mem else .regvB] := by
            simpa [fd, imulRegRmDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have ho0M := regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd
            (fun hw _ => absurd hw hw8) (by simpa [hw8f] using ho0)
          have ho1' : RoleOpMatches env₂
              (if isMemRm srm then .mem else if w == .W8 then .reg8B else .regvB) o1 := by
            cases srm <;> simpa [isMem, isMemRm, hw8f] using ho1
          have hmw1 : ∀ ma, srm = .mem ma → ∀ m, o1.mem? = some m →
              o1.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                ((imulRegRmDesc_memWidth ..).trans (by simp [hw8f]))
          have ho1M := rmMatches_of_roleOp_rip0 hfin rfl rfl rfl rfl hs ho1' hmw1 (fun _ _ => hrip)
          exact ⟨hw8, _, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, hopsEq, ho0M, ho1M⟩

end LeanQbe.T.Amd64.AsmV2
