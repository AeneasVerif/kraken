module

public import LeanQbe.T.Amd64.AsmV2.InstrSound2

/-!
# Per-Family Instruction Encoding Soundness, Part 3 (`InstrSound3`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. Shared helpers (`validPacket_legacy_0f_srm`, `rex_eq_1_of_mkRex`, `rmMatches_w8_of_roleOp`,
   `regSBMatches_of_mkRex`).
2. Kernel-checked `hasFormSpec = true` proofs for `MOV`, `MOVSX`/`MOVSXD`, `MOVZX`, `SETcc`,
   `CMOVcc`, and `LEA`.
3. `XedKrakenDecodeRel` soundness for `encodeMovOp`, `encodeMovsxOp`, `encodeMovzxOp`,
   `setcc`, `cmovcc`, and `lea`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken

/-! ## 1. Shared Helpers (`BSWAP`/`MOV`/`MOVSX`/`MOVZX`/`CondCode`) -/

@[expose] def allConds : List CondCode :=
  [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]

theorem mem_allConds (cc : CondCode) : cc ∈ allConds := by
  cases cc <;> simp [allConds]

theorem validPacket_legacy_0f_srm {p : EncPacket}
    (hsp : ∃ h66 hF3 rex?, p.spine = .legacy h66 hF3 rex?)
    (hop : p.opcodes = [0x0F])
    (hsrm : ∃ base r, p.srm? = some (base, r) ∧
      let b1 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
      b1 ≠ 0x38 ∧ b1 ≠ 0x3A ∧ base.toNat % 8 = 0 ∧ base.toNat / 8 < 32)
    (hmod : p.modrm? = none)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true := by
  unfold validPacket
  rcases hsp with ⟨h66, hF3, rex?, hspEq⟩
  rcases hsrm with ⟨base, r, hsEq, h38, h3a, hmod8, hdiv⟩
  rw [hspEq, hop, hsEq, hmod]
  simp only [List.isEmpty_nil, beq_self_eq_true, ↓reduceIte, Option.all_some,
    Option.all_none, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by decide, ?_, ?_⟩, ?_, ?_⟩, hlen⟩
  · simpa [bne, beq_iff_eq] using h38
  · simpa [bne, beq_iff_eq] using h3a
  · simp [hmod8]
  · simp [hdiv]

theorem rex_eq_1_of_mkRex {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {h66 hF3 wBit rBit xBit bBit n8 : Bool}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = .legacy h66 hF3 (mkRex? wBit rBit xBit bBit n8))
    (hneed : (wBit || rBit || xBit || bBit || n8) = true) :
    env.get "REX" = 1 := by
  have hsp' : p.spine = .legacy h66 hF3 (some (wBit, rBit, xBit, bBit)) := by
    rw [hsp, mkRex?]; simp only [hneed, ↓reduceIte]
  exact (legacySpine_fields_of_final hfin hsp').1

theorem expectedEosz_mkRex (w : Width) (hF3 rBit xBit bBit n8 : Bool) (hw : w ≠ .W8) :
    expectedEosz (.legacy (w == .W16) hF3 (mkRex? (w == .W64) rBit xBit bBit n8)) =
    widthEosz w := by
  unfold mkRex? expectedEosz widthEosz
  by_cases hc : ((w == .W64) || rBit || xBit || bBit || n8) = true
  · simp only [hc, ↓reduceIte]
    cases w with
    | W8 => exact absurd rfl hw
    | W16 | W32 | W64 => rfl
  · have hcf : ((w == .W64) || rBit || xBit || bBit || n8) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true] at hc
    cases w with
    | W8 => exact absurd rfl hw
    | W16 | W32 => rfl
    | W64 => exact absurd (Or.inl (Or.inl (Or.inl (Or.inl (width_beq_refl .W64))))) hc

theorem rmMatches_w8_of_roleOp {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {rm : RegOrMem .W8} {pRm : Rm}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {h66 hF3 wBit rBit : Bool} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = .legacy h66 hF3
      (mkRex? wBit rBit (rmRexXB pRm).1 (rmRexXB pRm).2 (rmNeed8 .W8 pRm)))
    (hmod : p.modrm? = some (g, pRm))
    (hrm : resolveRm (fun _ disp => resRip sz disp) 0 rm = .ok pRm)
    (hrole : RoleOpMatches env (if isMemRm pRm then .mem else .reg8B) o)
    (hmw : ∀ ma, pRm = .mem ma → ∀ m, o.mem? = some m → o.width = "b")
    (hrip : RipResInv resRip pc sz labels) :
    xedRmMatches rm o env pc sz labels := by
  have hrex := rexr_of_legacy_mkRex hfin hsp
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
      have hrex1 : Width.W8 = .W8 → (regHi1 r64 || isLow8Rex r64) = true →
          env.get "REX" = 1 := by
        intro _ hx
        apply rex_eq_1_of_mkRex hfin hsp
        rcases Bool.or_eq_true _ _ |>.mp hx with hhi | hlo
        · simp [rmRexXB, hhi]
        · simp [rmNeed8, width_beq_refl .W8, hlo]
      simp only [isMemRm] at hrole
      exact roleOp_regB_matches (resolveReg64_spec hr) hrexb hmf.2.2
        (by simpa [width_beq_refl .W8] using hrole)
        (fun hbad => absurd rfl hbad) hrex1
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
      exact ⟨m, hm, hxm, hmw ma rfl m hm⟩

theorem regSBMatches_of_mkRex {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {w : Width} {r : Reg w} {r64 : Reg64} {base : UInt8}
    {hF3 rBit xBit e8 : Bool}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hsp : p.spine = .legacy (w == .W16) hF3
      (mkRex? (w == .W64) rBit xBit (regHi1 r64) (rmNeed8 w (.reg r64) || e8)))
    (hsrm : p.srm? = some (base, r64)) (hr : resolveReg64 r = .ok r64)
    (hrole : RoleOpMatches env (if w == .W8 then .reg8SB else .regvSB) o) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  have hrex := rexr_of_legacy_mkRex hfin hsp
  have hsrmF := hfin.2.2.1
  rw [hsrm] at hsrmF
  have heosz : w ≠ .W8 → env.get "EOSZ" = widthEosz w := by
    intro hw
    have he := hfin.1.2.2.2.2.2.1 (by simp [hdf, hf64])
    rw [he, hsp]
    exact expectedEosz_mkRex w hF3 rBit xBit (regHi1 r64) (rmNeed8 w (.reg r64) || e8) hw
  have hrex1 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1 := by
    intro hw hx
    apply rex_eq_1_of_mkRex hfin hsp
    rcases Bool.or_eq_true _ _ |>.mp hx with hhi | hlo
    · simp [hhi]
    · simp [rmNeed8, hw, width_beq_refl .W8, hlo]
  exact roleOp_regSB_matches (resolveReg64_spec hr) hrex.2.2 hsrmF hrole heosz hrex1

/-! ## 2. Descriptors & `hasFormSpec` Membership (`MOV`/`MOVSX`/`MOVZX`/`SETcc`/`CMOVcc`/`LEA`) -/

@[expose] def movRmImmDesc (isW8 isMem : Bool) : XedFormDesc :=
  ⟨⟨"MOV", false, [if isW8 then 0xC6 else 0xC7], none, some (!isMem), some 0,
      none, false, none, 0, if isW8 then .uimm8 else .simmz⟩,
    0, false, false, false, [if isMem then .mem else if isW8 then .reg8B else .regvB, .imm]⟩

@[expose] def movShortImmDesc (isW8 : Bool) : XedFormDesc :=
  ⟨⟨"MOV", false, [], some (if isW8 then 0xB0 else 0xB8), none, none,
      none, false, none, 0, if isW8 then .uimm8 else .uimmv⟩,
    0, false, false, false, [if isW8 then .reg8SB else .regvSB, .imm]⟩

@[expose] def movRegRmDesc (isW8 isMem : Bool) : XedFormDesc :=
  ⟨⟨"MOV", false, [if isW8 then 0x88 else 0x89], none, some (!isMem), none,
      none, false, none, 0, .none⟩,
    0, false, false, false,
    [if isMem then .mem else if isW8 then .reg8B else .regvB,
     if isW8 then .reg8R else .regvR]⟩

@[expose] def movMemSrcDesc (isW8 : Bool) : XedFormDesc :=
  ⟨⟨"MOV", false, [if isW8 then 0x8A else 0x8B], none, some false, none,
      none, false, none, 0, .none⟩,
    0, false, false, false, [if isW8 then .reg8R else .regvR, .mem]⟩

@[expose] def movsxDesc (wSrc : Width) (isW64 isMem : Bool) : XedFormDesc :=
  match wSrc with
  | .W8 =>
    ⟨⟨"MOVSX", false, [0x0F, 0xBE], none, some (!isMem), none,
        none, false, none, 0, .none⟩,
      1, false, false, false, [.regvR, if isMem then .mem else .reg8B]⟩
  | .W16 =>
    if !isMem then
      ⟨⟨"MOVSX", false, [0x0F, 0xBF], none, some true, none, none, false, none, 0, .none⟩,
        1, false, false, false, [.regvR, .reg16B]⟩
    else if isW64 then
      ⟨⟨"MOVSX", false, [0x0F, 0xBF], none, some false, none, none, false, some true, 0, .none⟩,
        1, false, false, false, [.reg64R, .mem]⟩
    else
      ⟨⟨"MOVSX", false, [0x0F, 0xBF], none, some false, none,
          some false, false, some false, 0, .none⟩,
        1, false, false, false, [.reg32R, .mem]⟩
  | _ =>
    if !isMem then
      ⟨⟨"MOVSXD", false, [0x63], none, some true, none, none, false, none, 0, .none⟩,
        0, false, false, false, [.regvR, .regzB]⟩
    else
      ⟨⟨"MOVSXD", false, [0x63], none, some false, none, none, false, some true, 0, .none⟩,
        0, false, false, false, [.reg64R, .mem]⟩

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

private def movDescs_ok : Bool :=
  let c := [ruleChunk14, ruleChunk15]
  [false, true].all (fun w8 =>
    hasFormInChunks c (movShortImmDesc w8) &&
    hasFormInChunks c (movMemSrcDesc w8) &&
    [false, true].all (fun m =>
      hasFormInChunks c (movRmImmDesc w8 m) &&
      hasFormInChunks c (movRegRmDesc w8 m)))

private def movsxZxDescs_ok : Bool :=
  let c := [ruleChunk14, ruleChunk15, ruleChunk16]
  [Width.W8, .W16, .W32].all (fun ws =>
    [false, true].all (fun w64 =>
      [false, true].all (fun m => hasFormInChunks c (movsxDesc ws w64 m)))) &&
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

private theorem movDescs_ok_eq : movDescs_ok = true := by decide
private theorem movsxZxDescs_ok_eq : movsxZxDescs_ok = true := by decide
private theorem ccLeaDescs_ok_eq : ccLeaDescs_ok = true := by decide

private theorem movDescs_ok_parts (w8 : Bool) :
    hasFormInChunks [ruleChunk14, ruleChunk15] (movShortImmDesc w8) = true ∧
    hasFormInChunks [ruleChunk14, ruleChunk15] (movMemSrcDesc w8) = true ∧
    (∀ m, hasFormInChunks [ruleChunk14, ruleChunk15] (movRmImmDesc w8 m) = true ∧
      hasFormInChunks [ruleChunk14, ruleChunk15] (movRegRmDesc w8 m) = true) := by
  have h := movDescs_ok_eq
  simp only [movDescs_ok, Bool.and_eq_true, List.all_eq_true] at h
  have hw := h w8 (by cases w8 <;> simp)
  exact ⟨hw.1.1, hw.1.2, fun m => hw.2 m (by cases m <;> simp)⟩

private theorem movsxZxDescs_ok_parts :
    (∀ ws, ws ∈ [Width.W8, .W16, .W32] → ∀ w64 m,
      hasFormInChunks [ruleChunk14, ruleChunk15, ruleChunk16] (movsxDesc ws w64 m) = true) ∧
    (∀ w16 w64 m,
      hasFormInChunks [ruleChunk14, ruleChunk15, ruleChunk16] (movzxDesc w16 w64 m) = true) := by
  have h := movsxZxDescs_ok_eq
  simp only [movsxZxDescs_ok, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun ws hws w64 m => ((h.1 ws hws) w64 (by cases w64 <;> simp)) m (by cases m <;> simp),
    fun w16 w64 m => ((h.2 w16 (by cases w16 <;> simp)) w64 (by cases w64 <;> simp)) m
      (by cases m <;> simp)⟩

private theorem ccLeaDescs_ok_parts :
    (∀ cc m,
      hasFormInChunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] (setccDesc cc m) = true ∧
      hasFormInChunks [ruleChunk6, ruleChunk7, ruleChunk8, ruleChunk9] (cmovccDesc cc m) = true) ∧
    hasFormInChunks [ruleChunk15] leaDesc = true := by
  have h := ccLeaDescs_ok_eq
  simp only [ccLeaDescs_ok, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun cc m => (h.1 cc (mem_allConds cc)) m (by cases m <;> simp), h.2⟩

theorem hasFormSpec_movRmImm (w8 m : Bool) : hasFormSpec (movRmImmDesc w8 m) = true :=
  hasFormSpec_of_chunks [ruleChunk14, ruleChunk15]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [ruleChunksList])
    ((movDescs_ok_parts w8).2.2 m).1

theorem hasFormSpec_movShortImm (w8 : Bool) : hasFormSpec (movShortImmDesc w8) = true :=
  hasFormSpec_of_chunks [ruleChunk14, ruleChunk15]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [ruleChunksList])
    (movDescs_ok_parts w8).1

theorem hasFormSpec_movRegRm (w8 m : Bool) : hasFormSpec (movRegRmDesc w8 m) = true :=
  hasFormSpec_of_chunks [ruleChunk14, ruleChunk15]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [ruleChunksList])
    ((movDescs_ok_parts w8).2.2 m).2

theorem hasFormSpec_movMemSrc (w8 : Bool) : hasFormSpec (movMemSrcDesc w8) = true :=
  hasFormSpec_of_chunks [ruleChunk14, ruleChunk15]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [ruleChunksList])
    (movDescs_ok_parts w8).2.1

theorem hasFormSpec_movsx {ws : Width} (hws : ws ∈ [Width.W8, .W16, .W32]) (w64 m : Bool) :
    hasFormSpec (movsxDesc ws w64 m) = true :=
  hasFormSpec_of_chunks [ruleChunk14, ruleChunk15, ruleChunk16]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [ruleChunksList])
    (movsxZxDescs_ok_parts.1 ws hws w64 m)

theorem hasFormSpec_movzx (w16 w64 m : Bool) : hasFormSpec (movzxDesc w16 w64 m) = true :=
  hasFormSpec_of_chunks [ruleChunk14, ruleChunk15, ruleChunk16]
    (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp [ruleChunksList])
    (movsxZxDescs_ok_parts.2 w16 w64 m)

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

private theorem spine_legacy_len_le_3 (h66 hF3 : Bool) (rx : Option (Bool × Bool × Bool × Bool)) :
    (encodeSpine (.legacy h66 hF3 rx)).length ≤ 3 := by
  rcases rx with _ | ⟨a, b, c, d⟩
  · cases h66 <;> cases hF3 <;> decide
  · cases h66 <;> cases hF3 <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem movRmImmDesc_memWidth (isW8 isMem : Bool) :
    descExpectedMemWidth (movRmImmDesc isW8 isMem) = (if isW8 then "b" else "v") := by
  cases isW8 <;> cases isMem <;> decide

private theorem movRegRmDesc_memWidth (isW8 isMem : Bool) :
    descExpectedMemWidth (movRegRmDesc isW8 isMem) = (if isW8 then "b" else "v") := by
  cases isW8 <;> cases isMem <;> decide

private theorem movMemSrcDesc_memWidth (isW8 : Bool) :
    descExpectedMemWidth (movMemSrcDesc isW8) = (if isW8 then "b" else "v") := by
  cases isW8 <;> decide

private theorem movsxDesc_memWidth (ws : Width) (w64 isMem : Bool) :
    descExpectedMemWidth (movsxDesc ws w64 isMem) =
      (match ws with | .W8 => "b" | .W16 => "w" | _ => if isMem then "d" else "z") := by
  cases ws <;> cases w64 <;> cases isMem <;> decide

/-! ## 3. `MOV` Soundness (`encodeMovOp_sound`) -/

theorem mov_body_len_eq (w : Width) (dst : Dst w) (src : Operand w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (match src with
      | .imm c => do
        let v ← evalConstInt c
        let bv64 := BitVec.ofInt 64 v
        match dst with
        | .reg dr =>
          let r ← resolveReg64 dr
          if w == Width.W64 && !fitsImm32 bv64 then
            @Except.ok String EncPacket
              { iclass := "MOV",
                spine := .legacy false false (mkRex? true false false (regHi1 r) false),
                opcodes := [], srm? := some (0xB8, r), imm := .u64 bv64 }
          else if w == Width.W64 then do
            let iv ← resolveImmVal w c
            @Except.ok String EncPacket
              { iclass := "MOV", spine := mkLegacySpine .W64 false false (.reg r),
                opcodes := [0xC7], modrm? := some (0#3, .reg r), imm := .u32 iv }
          else do
            let iv ← resolveImmVal w c
            let base : UInt8 := if w == Width.W8 then 0xB0 else 0xB8
            let rex := mkRex? false false false (regHi1 r) (w == Width.W8 && isLow8Rex r)
            @Except.ok String EncPacket
              { iclass := "MOV", spine := .legacy (w == Width.W16) false rex,
                opcodes := [], srm? := some (base, r), imm := mkImmWidth w iv }
        | .mem ma => do
          let iv ← resolveImmVal w c
          let a ← resolveMemAddr rr1 0 ma
          let op : UInt8 := if w == Width.W8 then 0xC6 else 0xC7
          @Except.ok String EncPacket
            { iclass := "MOV", spine := mkLegacySpine w false false (.mem a),
              opcodes := [op], modrm? := some (0#3, .mem a), imm := mkImmWidth w iv }
      | .regOrMem (.reg sr) => do
        let d ← resolveRm rr1 0 dst
        let rs ← resolveReg64 sr
        let op : UInt8 := if w == Width.W8 then 0x88 else 0x89
        let e8 := w == Width.W8 && isLow8Rex rs
        @Except.ok String EncPacket
          { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rs) d e8,
            opcodes := [op], modrm? := some (regLo3 rs, d) }
      | .regOrMem (.mem sa) =>
        match dst with
        | .mem _ => throw "mov cannot have two memory operands"
        | .reg dr => do
          let rd ← resolveReg64 dr
          let a ← resolveMemAddr rr1 0 sa
          let op : UInt8 := if w == Width.W8 then 0x8A else 0x8B
          let e8 := w == Width.W8 && isLow8Rex rd
          @Except.ok String EncPacket
            { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rd) (.mem a) e8,
              opcodes := [op], modrm? := some (regLo3 rd, .mem a) }) = .ok p1 →
    (match src with
      | .imm c => do
        let v ← evalConstInt c
        let bv64 := BitVec.ofInt 64 v
        match dst with
        | .reg dr =>
          let r ← resolveReg64 dr
          if w == Width.W64 && !fitsImm32 bv64 then
            @Except.ok String EncPacket
              { iclass := "MOV",
                spine := .legacy false false (mkRex? true false false (regHi1 r) false),
                opcodes := [], srm? := some (0xB8, r), imm := .u64 bv64 }
          else if w == Width.W64 then do
            let iv ← resolveImmVal w c
            @Except.ok String EncPacket
              { iclass := "MOV", spine := mkLegacySpine .W64 false false (.reg r),
                opcodes := [0xC7], modrm? := some (0#3, .reg r), imm := .u32 iv }
          else do
            let iv ← resolveImmVal w c
            let base : UInt8 := if w == Width.W8 then 0xB0 else 0xB8
            let rex := mkRex? false false false (regHi1 r) (w == Width.W8 && isLow8Rex r)
            @Except.ok String EncPacket
              { iclass := "MOV", spine := .legacy (w == Width.W16) false rex,
                opcodes := [], srm? := some (base, r), imm := mkImmWidth w iv }
        | .mem ma => do
          let iv ← resolveImmVal w c
          let a ← resolveMemAddr rr2 0 ma
          let op : UInt8 := if w == Width.W8 then 0xC6 else 0xC7
          @Except.ok String EncPacket
            { iclass := "MOV", spine := mkLegacySpine w false false (.mem a),
              opcodes := [op], modrm? := some (0#3, .mem a), imm := mkImmWidth w iv }
      | .regOrMem (.reg sr) => do
        let d ← resolveRm rr2 0 dst
        let rs ← resolveReg64 sr
        let op : UInt8 := if w == Width.W8 then 0x88 else 0x89
        let e8 := w == Width.W8 && isLow8Rex rs
        @Except.ok String EncPacket
          { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rs) d e8,
            opcodes := [op], modrm? := some (regLo3 rs, d) }
      | .regOrMem (.mem sa) =>
        match dst with
        | .mem _ => throw "mov cannot have two memory operands"
        | .reg dr => do
          let rd ← resolveReg64 dr
          let a ← resolveMemAddr rr2 0 sa
          let op : UInt8 := if w == Width.W8 then 0x8A else 0x8B
          let e8 := w == Width.W8 && isLow8Rex rd
          @Except.ok String EncPacket
            { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rd) (.mem a) e8,
              opcodes := [op], modrm? := some (regLo3 rd, .mem a) }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  cases src with
  | imm c =>
    dsimp only [bind, Except.bind] at h1 h2
    cases hev : evalConstInt c with
    | error _ => rw [hev] at h1; cases h1
    | ok v =>
      rw [hev] at h1 h2; dsimp only at h1 h2
      cases dst with
      | reg dr =>
        dsimp only at h1 h2
        cases hr : resolveReg64 dr with
        | error _ => rw [hr] at h1; cases h1
        | ok r =>
          rw [hr] at h1 h2; dsimp only at h1 h2
          by_cases h64 : (w == .W64 && !fitsImm32 (BitVec.ofInt 64 v)) = true
          · simp only [h64, ↓reduceIte, Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl
          · have h64f : (w == .W64 && !fitsImm32 (BitVec.ofInt 64 v)) = false :=
              Bool.eq_false_iff.mpr h64
            simp only [h64f, Bool.false_eq_true, ↓reduceIte] at h1 h2
            cases hw64 : (w == .W64) <;>
              simp only [hw64, Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
              (cases hiv : resolveImmVal w c with
               | error _ => rw [hiv] at h1; cases h1
               | ok iv =>
                 rw [hiv] at h1 h2; simp only [Except.ok.injEq] at h1 h2
                 subst h1; subst h2; rfl)
      | mem ma =>
        dsimp only at h1 h2
        cases hiv : resolveImmVal w c with
        | error _ => rw [hiv] at h1; cases h1
        | ok iv =>
          rw [hiv] at h1 h2; dsimp only at h1 h2
          cases ha1 : resolveMemAddr rr1 0 ma with
          | error _ => rw [ha1] at h1; cases h1
          | ok a1 =>
            cases ha2 : resolveMemAddr rr2 0 ma with
            | error _ => rw [ha2] at h2; cases h2
            | ok a2 =>
              rw [ha1] at h1; rw [ha2] at h2; simp only [Except.ok.injEq] at h1 h2
              subst h1; subst h2
              have hs := resolveMemAddr_shape_eq ha1 ha2
              exact encodePacket_shape_len_eq
                (resolveRm_mkLegacySpine_len_eq w false false false (.mem a1) (.mem a2) false false
                  (by simp [rmRexXB, rmNeed8, hs.1]))
                rfl rfl (by simp [encodeRm, hs.2.2 _]) rfl
  | regOrMem rm =>
    cases rm with
    | reg sr =>
      dsimp only [bind, Except.bind] at h1 h2
      cases hd1 : resolveRm rr1 0 dst with
      | error _ => rw [hd1] at h1; cases h1
      | ok d1 =>
        cases hd2 : resolveRm rr2 0 dst with
        | error _ => rw [hd2] at h2; cases h2
        | ok d2 =>
          rw [hd1] at h1; rw [hd2] at h2; dsimp only at h1 h2
          cases hrs : resolveReg64 sr with
          | error _ => rw [hrs] at h1; cases h1
          | ok rs =>
            rw [hrs] at h1 h2; simp only [Except.ok.injEq] at h1 h2
            subst h1; subst h2
            have hs := resolveRm_shape_eq hd1 hd2
            exact encodePacket_shape_len_eq
              (resolveRm_mkLegacySpine_len_eq w false (regHi1 rs) (regHi1 rs) d1 d2
                (w == .W8 && isLow8Rex rs) (w == .W8 && isLow8Rex rs)
                (by rw [hs.1, hs.2.1]))
              rfl rfl (hs.2.2.2.1 _) rfl
    | mem sa =>
      cases dst with
      | mem _ => simp at h1
      | reg dr =>
        dsimp only [bind, Except.bind] at h1 h2
        cases hrd : resolveReg64 dr with
        | error _ => rw [hrd] at h1; cases h1
        | ok rd =>
          rw [hrd] at h1 h2; dsimp only at h1 h2
          cases ha1 : resolveMemAddr rr1 0 sa with
          | error _ => rw [ha1] at h1; cases h1
          | ok a1 =>
            cases ha2 : resolveMemAddr rr2 0 sa with
            | error _ => rw [ha2] at h2; cases h2
            | ok a2 =>
              rw [ha1] at h1; rw [ha2] at h2; simp only [Except.ok.injEq] at h1 h2
              subst h1; subst h2
              have hs := resolveMemAddr_shape_eq ha1 ha2
              exact encodePacket_shape_len_eq
                (resolveRm_mkLegacySpine_len_eq w false (regHi1 rd) (regHi1 rd)
                  (.mem a1) (.mem a2) (w == .W8 && isLow8Rex rd) (w == .W8 && isLow8Rex rd)
                  (by simp [rmRexXB, rmNeed8, hs.1]))
                rfl rfl (by simp [encodeRm, hs.2.2 _]) rfl

private theorem mov_imm_reg_sound {w : Width} {dr : Reg w} {c : ConstExpr}
    {r : Reg64} {v : Int} {p : EncPacket} (tail : List UInt8)
    (hev : evalConstInt c = .ok v) (hr : resolveReg64 dr = .ok r)
    (hk : (if w == Width.W64 && !fitsImm32 (BitVec.ofInt 64 v) then
        @Except.ok String EncPacket
          { iclass := "MOV",
            spine := .legacy false false (mkRex? true false false (regHi1 r) false),
            opcodes := [], srm? := some (0xB8, r), imm := .u64 (BitVec.ofInt 64 v) }
      else if w == Width.W64 then do
        let iv ← resolveImmVal w c
        @Except.ok String EncPacket
          { iclass := "MOV", spine := mkLegacySpine .W64 false false (.reg r),
            opcodes := [0xC7], modrm? := some (0#3, .reg r), imm := .u32 iv }
      else do
        let iv ← resolveImmVal w c
        let base : UInt8 := if w == Width.W8 then 0xB0 else 0xB8
        let rex := mkRex? false false false (regHi1 r) (w == Width.W8 && isLow8Rex r)
        @Except.ok String EncPacket
          { iclass := "MOV", spine := .legacy (w == Width.W16) false rex,
            opcodes := [], srm? := some (base, r), imm := mkImmWidth w iv }) = .ok p)
    {pc : Int64} {labels : Kraken.Label → Int64} :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "MOV" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches dr nm) ∧
        (∃ iv, o1.imm? = some iv ∧ xedImmMatches w (x.env.get "IMM_WIDTH") iv c) := by
  by_cases hbig : (w == .W64 && !fitsImm32 (BitVec.ofInt 64 v)) = true
  · simp only [hbig, ↓reduceIte, Except.ok.injEq] at hk; subst hk
    have hw64 : w = .W64 := width_beq_eq w .W64 |>.mp (Bool.and_eq_true _ _ |>.mp hbig).1
    subst hw64
    let d := movShortImmDesc false
    let pkt : EncPacket :=
      { iclass := "MOV",
        spine := .legacy false false (mkRex? true false false (regHi1 r) false),
        opcodes := [], srm? := some (0xB8, r), imm := .u64 (BitVec.ofInt 64 v) }
    have hrex : mkRex? true false false (regHi1 r) false = some (true, false, false, regHi1 r) := by
      simp [mkRex?]
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by simp [pkt, encodeSpine, hrex])
        (by simp [pkt, encodeImm, u64LE, u32LE])
        (fun h => by simp [pkt] at h)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun _ _ h0 => by simp [pkt] at h0)
        (fun _ => ⟨0xB8, r, rfl,
          by cases r <;> decide, by cases r <;> decide, by decide, by decide⟩)
        (fun _ _ hne => absurd rfl hne)
        (fun _ _ hm => by simp [pkt] at hm) hlen
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
        (by simp [d, movShortImmDesc, hrex])
        (Or.inl rfl) rfl rfl rfl (by simp [pkt, d, movShortImmDesc, expectedEosz, hrex])
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail (hasFormSpec_movShortImm false) hval hmat
        (fun hc => by cases hc)
    have hroles2 : collectOpRoles form.operands = some [.regvSB, .imm] := by
      simpa [d, movShortImmDesc] using hroles
    obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
    have hspEq : pkt.spine = .legacy (Width.W64 == Width.W16) false
        (mkRex? (Width.W64 == Width.W64) false false (regHi1 r)
          (rmNeed8 Width.W64 (.reg r) || false)) := by
      simp [pkt, rmNeed8, width_beq_refl .W64,
        width_beq_false_of_ne (by decide : Width.W64 ≠ .W16),
        width_beq_false_of_ne (by decide : Width.W64 ≠ .W8)]
    rcases ho1 with ⟨ivVal, hivEq, huimm⟩
    have himmU := hfin.2.2.2.2.2
    simp only [ImmEnvAt, pkt] at himmU
    have himmM : xedImmMatches .W64 (env₂.get "IMM_WIDTH") ivVal c := by
      refine ⟨v, hev, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · simp [himmU.2, Width.bits]
      · rw [huimm, himmU.1]; simp only [Width.bits, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
      o0, o1, hopsEq,
      regSBMatches_of_mkRex hfin rfl rfl hspEq rfl hr
        (by simpa [width_beq_false_of_ne (by decide : Width.W64 ≠ .W8)] using ho0),
      ivVal, hivEq, himmM⟩
  · have hbigf : (w == .W64 && !fitsImm32 (BitVec.ofInt 64 v)) = false := Bool.eq_false_iff.mpr hbig
    simp only [hbigf, Bool.false_eq_true, ↓reduceIte] at hk
    by_cases hw64 : w = .W64
    · subst hw64
      simp only [width_beq_refl .W64, ↓reduceIte, bind, Except.bind] at hk
      cases hiv : resolveImmVal .W64 c with
      | error _ => rw [hiv] at hk; cases hk
      | ok iv =>
        rw [hiv] at hk; simp only [Except.ok.injEq] at hk; subst hk
        let d := movRmImmDesc false false
        let pkt : EncPacket :=
          { iclass := "MOV", spine := mkLegacySpine .W64 false false (.reg r),
            opcodes := [0xC7], modrm? := some (0#3, .reg r), imm := .u32 iv }
        have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
          encodePacket_len_bounds (by simp [pkt])
            (by
              have h1 := encodeSpine_legacy_length_le_2 (h66 := Width.W64 == .W16) (hF3 := false)
                (rex? := mkRex? (Width.W64 == Width.W64) false (rmRexXB (.reg r)).1
                  (rmRexXB (.reg r)).2 (rmNeed8 .W64 (.reg r) || false))
                (by decide)
              simp only [pkt, mkLegacySpine, List.length_singleton,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              omega)
            (by simp [pkt, encodeImm, u32LE])
            (fun _ => by
              have h1 := encodeSpine_legacy_length_le_2 (h66 := Width.W64 == .W16) (hF3 := false)
                (rex? := mkRex? (Width.W64 == Width.W64) false (rmRexXB (.reg r)).1
                  (rmRexXB (.reg r)).2 (rmNeed8 .W64 (.reg r) || false))
                (by decide)
              simp only [pkt, mkLegacySpine, encodeImm, u32LE, List.length_cons,
                List.length_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              omega)
        have hval : validPacket pkt = true :=
          validPacket_legacy_std ⟨_, _, _, rfl⟩
            (fun b0 br h0 => by
              simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
              exact ⟨by decide, fun hc => by revert hc; decide⟩)
            (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
            (fun g rm0 hm => by
              simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
              rw [← hm.2]; rfl) hlen
        have hmat : PacketMatchesDesc pkt false false d = true := by
          apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp [d, movRmImmDesc]; exact option_elim_const_true _)
            (Or.inl rfl) rfl rfl rfl
            (by simp [pkt, d, movRmImmDesc, expectedEosz, mkLegacySpine, mkRex?, rmRexXB, rmNeed8,
              width_beq_refl .W64, width_beq_false_of_ne (by decide : Width.W64 ≠ .W16),
              width_beq_false_of_ne (by decide : Width.W64 ≠ .W8)])
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_movRmImm false false) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.regvB, .imm] := by
          simpa [d, movRmImmDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        rcases ho1 with ⟨ivVal, hivEq, huimm⟩
        have himmU := hfin.2.2.2.2.2
        simp only [ImmEnvAt, pkt] at himmU
        have himmM : xedImmMatches .W64 (env₂.get "IMM_WIDTH") ivVal c := by
          rw [himmU.2, huimm, himmU.1]
          simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
        have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
        have hrmM := rmMatches_of_roleOp (resRip := fun _ _ => .ok 0#32)
          (sz := (encodePacket pkt).length) (pc := pc) (labels := labels)
          (rm := (.reg dr : RegOrMem .W64)) hfin rfl rfl rfl rfl
          (by simp [resolveRm, bind, Except.bind, hr])
          (by simpa [isMemRm, width_beq_false_of_ne (by decide : Width.W64 ≠ .W8)] using ho0)
          (fun _ hbad => by cases hbad) (fun _ hbad => by cases hbad)
        exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
          o0, o1, hopsEq, hrmM, ivVal, hivEq, himmM⟩
    · have hw64f : (w == .W64) = false := width_beq_false_of_ne hw64
      simp only [hw64f, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hk
      cases hiv : resolveImmVal w c with
      | error _ => rw [hiv] at hk; cases hk
      | ok iv =>
        rw [hiv] at hk; simp only [Except.ok.injEq] at hk; subst hk
        let isW8 := w == .W8
        let d := movShortImmDesc isW8
        let pkt : EncPacket :=
          { iclass := "MOV",
            spine := .legacy (w == .W16) false
              (mkRex? false false false (regHi1 r) (w == .W8 && isLow8Rex r)),
            opcodes := [], srm? := some (if isW8 then 0xB0 else 0xB8, r),
            imm := mkImmWidth w iv }
        have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
          encodePacket_len_bounds (by simp [pkt])
            (by
              have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
                (rex? := mkRex? false false false (regHi1 r) (w == .W8 && isLow8Rex r))
                (by cases (w == .W16) <;> decide)
              simp only [pkt, List.length_nil, Option.isSome_some, ↓reduceIte] at h1 ⊢
              omega)
            (by cases w <;> simp [pkt, mkImmWidth, encodeImm, u16LE, u32LE])
            (fun h => by simp [pkt] at h)
        have hval : validPacket pkt = true :=
          validPacket_legacy_std ⟨_, _, _, rfl⟩
            (fun _ _ h0 => by simp [pkt] at h0)
            (fun _ => ⟨if isW8 then 0xB0 else 0xB8, r, rfl,
              by cases isW8 <;> cases r <;> decide,
              by cases isW8 <;> cases r <;> decide,
              by cases isW8 <;> decide, by cases isW8 <;> decide⟩)
            (fun _ _ hne => absurd rfl hne)
            (fun _ _ hm => by simp [pkt] at hm) hlen
        have heosz1 : ∀ rx : Bool × Bool × Bool,
            expectedEosz (.legacy true false
              (mkRex? false rx.1 rx.2.1 rx.2.2 (w == .W8 && isLow8Rex r))) = 1 := by
          intro ⟨b1, b2, b3⟩
          cases b1 <;> cases b2 <;> cases b3 <;> cases (w == .W8 && isLow8Rex r) <;> rfl
        have heosz2 : ∀ rx : Bool × Bool × Bool,
            expectedEosz (.legacy false false
              (mkRex? false rx.1 rx.2.1 rx.2.2 (w == .W8 && isLow8Rex r))) = 2 := by
          intro ⟨b1, b2, b3⟩
          cases b1 <;> cases b2 <;> cases b3 <;> cases (w == .W8 && isLow8Rex r) <;> rfl
        have hmat : PacketMatchesDesc pkt false false d = true := by
          apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp [d, movShortImmDesc]; exact option_elim_const_true _)
            (Or.inl rfl) rfl (by cases isW8 <;> rfl) rfl
            (by
              cases w with
              | W8 => simp [pkt, d, movShortImmDesc, isW8, mkImmWidth, width_beq_refl .W8]
              | W16 =>
                simpa [pkt, d, movShortImmDesc, isW8, mkImmWidth,
                  width_beq_refl .W16, width_beq_false_of_ne (by decide : Width.W16 ≠ .W8)] using
                  heosz1 (false, false, regHi1 r)
              | W32 =>
                simpa [pkt, d, movShortImmDesc, isW8, mkImmWidth,
                  width_beq_false_of_ne (by decide : Width.W32 ≠ .W16),
                  width_beq_false_of_ne (by decide : Width.W32 ≠ .W8)] using
                  heosz2 (false, false, regHi1 r)
              | W64 => exact absurd rfl hw64)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_movShortImm isW8) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands =
            some [if isW8 then .reg8SB else .regvSB, .imm] := by
          simpa [d, movShortImmDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hspEq : pkt.spine = .legacy (w == .W16) false
            (mkRex? (w == .W64) false false (regHi1 r) (rmNeed8 w (.reg r) || false)) := by
          simp [pkt, hw64f, rmNeed8]
        rcases ho1 with ⟨ivVal, hivEq, huimm⟩
        have himmU := hfin.2.2.2.2.2
        simp only [ImmEnvAt, pkt] at himmU
        have himmM : xedImmMatches w (env₂.get "IMM_WIDTH") ivVal c := by
          cases w with
          | W8 =>
            simp only [mkImmWidth] at himmU
            rw [himmU.2, huimm, himmU.1]
            simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
          | W16 =>
            simp only [mkImmWidth] at himmU
            rw [himmU.2, huimm, himmU.1]
            simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
          | W32 =>
            simp only [mkImmWidth] at himmU
            rw [himmU.2, huimm, himmU.1]
            simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
          | W64 => exact absurd rfl hw64
        have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
        exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
          o0, o1, hopsEq,
          regSBMatches_of_mkRex hfin rfl rfl hspEq rfl hr ho0,
          ivVal, hivEq, himmM⟩

@[expose] def movImmMemPacket (w : Width) (a : MemAddr) (iv : BitVec 32) : EncPacket :=
  { iclass := "MOV", spine := mkLegacySpine w false false (.mem a),
    opcodes := [if w == Width.W8 then 0xC6 else 0xC7],
    modrm? := some (0#3, .mem a), imm := mkImmWidth w iv }

private theorem mov_imm_mem_sound {w : Width} {ma : AddrExpr} {c : ConstExpr}
    {iv : BitVec 32} {a : MemAddr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hiv : resolveImmVal w c = .ok iv)
    (hma : resolveMemAddr (fun _ disp => resRip (encodePacket (movImmMemPacket w a iv)).length disp)
      0 ma = .ok a)
    (hrip : RipResInv resRip pc (encodePacket (movImmMemPacket w a iv)).length labels) :
    let pkt := movImmMemPacket w a iv
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "MOV" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (∃ m, o0.mem? = some m ∧ xedMemMatches ma m pc (encodePacket pkt).length labels ∧
          xedMemWidthMatches w o0 x.env) ∧
        (∃ iv', o1.imm? = some iv' ∧ xedImmMatches w (x.env.get "IMM_WIDTH") iv' c) := by
  intro pkt
  have hva := validMemAddr_of_resolveMemAddr hma
  have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
    encodePacket_len_bounds (by simp [pkt, movImmMemPacket])
      (by
        have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
          (rex? := mkRex? (w == .W64) false (rmRexXB (.mem a)).1 (rmRexXB (.mem a)).2
            (rmNeed8 w (.mem a) || false))
          (by cases (w == .W16) <;> decide)
        simp only [pkt, movImmMemPacket, mkLegacySpine, List.length_singleton, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega)
      (by cases w <;> simp [pkt, movImmMemPacket, mkImmWidth, encodeImm, u16LE, u32LE])
      (fun _ => by
        have h1 := encodeSpine_legacy_length_le_2 (h66 := w == .W16) (hF3 := false)
          (rex? := mkRex? (w == .W64) false (rmRexXB (.mem a)).1 (rmRexXB (.mem a)).2
            (rmNeed8 w (.mem a) || false))
          (by cases (w == .W16) <;> decide)
        simp only [pkt, movImmMemPacket, mkLegacySpine, mkImmWidth, encodeImm,
          List.length_cons, List.length_nil, Bool.or_false,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases w <;> simp [u16LE, u32LE] <;> omega)
  have hval : validPacket pkt = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt, movImmMemPacket, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        cases (w == .W8) <;> exact ⟨by decide, fun hc => by revert hc; decide⟩)
      (fun h0 => by simp [pkt, movImmMemPacket] at h0)
      (fun _ _ _ hs => by simp [pkt, movImmMemPacket] at hs)
      (fun g rm0 hm => by
        simp only [pkt, movImmMemPacket, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.2]; exact hva) hlen
  let isW8 := w == .W8
  let d := movRmImmDesc isW8 true
  have hmat : PacketMatchesDesc pkt false false d = true := by
    apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
    · cases hw8 : (w == Width.W8) <;>
        simp [d, movRmImmDesc, pkt, movImmMemPacket, isW8, hw8] <;> decide
    · rfl
    · simp [d, movRmImmDesc]; exact option_elim_const_true _
    · exact Or.inl rfl
    · cases (w == .W8) <;> rfl
    · rfl
    · simp [pkt, movImmMemPacket, d, movRmImmDesc]
    · cases w <;>
        simp [pkt, movImmMemPacket, d, movRmImmDesc, isW8, mkImmWidth, widthEosz,
          expectedEosz_mkLegacySpine, width_beq_refl .W8,
          width_beq_false_of_ne (by decide : Width.W16 ≠ .W8),
          width_beq_false_of_ne (by decide : Width.W32 ≠ .W8),
          width_beq_false_of_ne (by decide : Width.W64 ≠ .W8)]
  obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
    encodePacket_decodes_of_desc_w tail (hasFormSpec_movRmImm isW8 true) hval hmat
      (fun hc => by cases hc)
  have hroles2 : collectOpRoles form.operands = some [.mem, .imm] := by
    simpa [d, movRmImmDesc] using hroles
  obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
  rcases ho1 with ⟨ivVal, hivEq, huimm⟩
  have himmU := hfin.2.2.2.2.2
  simp only [ImmEnvAt, pkt, movImmMemPacket] at himmU
  have hpre := prefix_fields_of_final hfin
  have hsp0 : pkt.spine = mkLegacySpine w false false (.mem a) := rfl
  have hoszRep := hpre.2.2.2.1 _ _ _ hsp0
  have hmw0 : ∀ m, o0.mem? = some m → o0.width = (if w == .W8 then "b" else "v") :=
    fun m hm =>
      (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (movRmImmDesc_memWidth ..)
  have hmemM : ∃ m, o0.mem? = some m ∧ xedMemMatches ma m pc (encodePacket pkt).length labels ∧
      xedMemWidthMatches w o0 env₂ :=
    memMatches_of_roleOp hfin rfl rfl rfl rfl hma ho0 hmw0 hrip
  have himmM : xedImmMatches w (env₂.get "IMM_WIDTH") ivVal c := by
    cases w <;> simp only [mkImmWidth] at himmU <;>
      rw [himmU.2, huimm, himmU.1] <;>
      simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
  exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
    o0, o1, hopsEq, hmemM, ivVal, hivEq, himmM⟩

theorem encodeMovOp_sound {w : Width} {dst : Dst w} {src : Operand w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeMovOp w dst src resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      x.len = (encodePacket p).length ∧ x.iclass = "MOV" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels ∧
        xedOpdMatches src o1 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (mov_body_len_eq w dst src)
  cases src with
  | imm c =>
    dsimp only [bind, Except.bind] at hk
    cases hev : evalConstInt c with
    | error _ => rw [hev] at hk; cases hk
    | ok v =>
      rw [hev] at hk; dsimp only at hk
      cases dst with
      | reg dr =>
        dsimp only at hk
        cases hr : resolveReg64 dr with
        | error _ => rw [hr] at hk; cases hk
        | ok r =>
          rw [hr] at hk; dsimp only at hk
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, iv,
            hivEq, himmM⟩ := mov_imm_reg_sound (pc := pc) (labels := labels) tail hev hr hk
          exact ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, iv,
            hivEq, himmM⟩
      | mem ma =>
        dsimp only at hk
        cases hiv : resolveImmVal w c with
        | error _ => rw [hiv] at hk; cases hk
        | ok iv =>
          rw [hiv] at hk; dsimp only at hk
          cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 ma with
          | error _ => rw [ha] at hk; cases hk
          | ok a =>
            rw [ha] at hk; simp only [Except.ok.injEq] at hk; subst hk
            exact mov_imm_mem_sound tail hiv ha hrip
  | regOrMem rm =>
    cases rm with
    | reg sr =>
      dsimp only [bind, Except.bind] at hk
      cases hd : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 dst with
      | error _ => rw [hd] at hk; cases hk
      | ok pD =>
        rw [hd] at hk; dsimp only at hk
        cases hrs : resolveReg64 sr with
        | error _ => rw [hrs] at hk; cases hk
        | ok rs =>
          rw [hrs] at hk; simp only [Except.ok.injEq] at hk; subst hk
          have hvd := validRm_of_resolveRm hd
          let isW8 := w == .W8
          let isMem := isMemRm pD
          let e8 := w == .W8 && isLow8Rex rs
          let d := movRegRmDesc isW8 isMem
          let pkt : EncPacket :=
            { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rs) pD e8,
              opcodes := [if isW8 then 0x88 else 0x89], modrm? := some (regLo3 rs, pD) }
          have hspLen := spine_legacy_len_le_3 (w == .W16) false
            (mkRex? (w == .W64) (regHi1 rs) (rmRexXB pD).1 (rmRexXB pD).2 (rmNeed8 w pD || e8))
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
                rw [← hm.2]; exact hvd) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
            · cases hw8 : isW8 <;> simp [d, movRegRmDesc, pkt, expectedLegacyMap, hw8]
            · rfl
            · simp [d, movRegRmDesc]; exact option_elim_const_true _
            · exact Or.inl rfl
            · cases isW8 <;> rfl
            · rfl
            · cases pD <;> simp [pkt, d, movRegRmDesc, isMem, isMemRm]
            · rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_movRegRm isW8 isMem) hval hmat
              (fun hc => by cases hc)
          have hroles2 : collectOpRoles form.operands =
              some [if isMem then .mem else if isW8 then .reg8B else .regvB,
                if isW8 then .reg8R else .regvR] := by
            simpa [d, movRegRmDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hmw0 : ∀ ma, pD = .mem ma → ∀ m, o0.mem? = some m →
              o0.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (movRegRmDesc_memWidth ..)
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, hopsEq,
            rmMatches_of_roleOp hfin rfl rfl rfl rfl hd ho0 hmw0 (fun _ _ => hrip),
            regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrs
              (fun hw hlo => by simp [e8, hw, width_beq_refl .W8, hlo]) ho1⟩
    | mem sa =>
      cases dst with
      | mem _ => simp at hk
      | reg dr =>
        dsimp only [bind, Except.bind] at hk
        cases hrd : resolveReg64 dr with
        | error _ => rw [hrd] at hk; cases hk
        | ok rd =>
          rw [hrd] at hk; dsimp only at hk
          cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 sa with
          | error _ => rw [ha] at hk; cases hk
          | ok a =>
            rw [ha] at hk; simp only [Except.ok.injEq] at hk; subst hk
            have hva := validMemAddr_of_resolveMemAddr ha
            let isW8 := w == .W8
            let e8 := w == .W8 && isLow8Rex rd
            let d := movMemSrcDesc isW8
            let pkt : EncPacket :=
              { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rd) (.mem a) e8,
                opcodes := [if isW8 then 0x8A else 0x8B], modrm? := some (regLo3 rd, .mem a) }
            have hspLen := spine_legacy_len_le_3 (w == .W16) false
              (mkRex? (w == .W64) (regHi1 rd) (rmRexXB (.mem a)).1 (rmRexXB (.mem a)).2
                (rmNeed8 w (.mem a) || e8))
            have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
              encodePacket_len_bounds (by simp [pkt])
                (by simp only [pkt, mkLegacySpine, List.length_singleton, Option.isSome_none,
                  Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
                (by simp [pkt, encodeImm])
                (fun _ => by
                  simp only [pkt, mkLegacySpine, encodeImm, List.length_singleton,
                    List.length_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢
                  omega)
            have hval : validPacket pkt = true :=
              validPacket_legacy_std ⟨_, _, _, rfl⟩
                (fun b0 br h0 => by
                  simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                  cases isW8 <;> exact ⟨by decide, fun hc => by cases hc⟩)
                (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
                (fun g rm0 hm => by
                  simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                  rw [← hm.2]; exact hva) hlen
            have hmat : PacketMatchesDesc pkt false false d = true := by
              apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
              · cases hw8 : isW8 <;> simp [d, movMemSrcDesc, pkt, expectedLegacyMap, hw8]
              · rfl
              · simp [d, movMemSrcDesc]; exact option_elim_const_true _
              · exact Or.inl rfl
              · cases isW8 <;> rfl
              · rfl
              · simp [pkt, d, movMemSrcDesc]
              · rfl
            obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
              encodePacket_decodes_of_desc_w tail (hasFormSpec_movMemSrc isW8) hval hmat
                (fun hc => by cases hc)
            have hroles2 : collectOpRoles form.operands =
                some [if isW8 then .reg8R else .regvR, .mem] := by
              simpa [d, movMemSrcDesc] using hroles
            obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
            have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
            have hmw1 : ∀ m, o1.mem? = some m → o1.width = (if w == .W8 then "b" else "v") :=
              fun m hm =>
                (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                  (movMemSrcDesc_memWidth ..)
            exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
              o0, o1, hopsEq,
              regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd
                (fun hw hlo => by simp [e8, hw, width_beq_refl .W8, hlo]) ho0,
              memMatches_of_roleOp hfin rfl rfl rfl rfl ha ho1 hmw1 hrip⟩

/-! ## 4. `MOVSX` / `MOVSXD` & `MOVZX` Soundness -/

theorem resolveRm_reg_eq {w : Width} {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d : Nat} {r : Reg w} {m : Rm} (h : resolveRm rr d (RegOrMem.reg r) = .ok m) :
    ∃ r64, resolveReg64 r = .ok r64 ∧ m = .reg r64 := by
  simp only [resolveRm, bind, Except.bind] at h
  cases hr : resolveReg64 r with
  | error _ => rw [hr] at h; cases h
  | ok r64 => rw [hr] at h; simp only [Except.ok.injEq] at h; exact ⟨r64, rfl, h.symm⟩

theorem resolveRm_mem_eq {w : Width} {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d : Nat} {a : AddrExpr} {m : Rm} (h : resolveRm rr d (@RegOrMem.mem w a) = .ok m) :
    ∃ ma, resolveMemAddr rr d a = .ok ma ∧ m = .mem ma := by
  simp only [resolveRm, bind, Except.bind] at h
  cases ha : resolveMemAddr rr d a with
  | error _ => rw [ha] at h; cases h
  | ok ma => rw [ha] at h; simp only [Except.ok.injEq] at h; exact ⟨ma, rfl, h.symm⟩

private theorem option_elim_mkRex_false (r x b n8 : Bool) :
    (mkRex? false r x b n8).elim (Option.all (· == false) (some false))
      (fun rx => Option.all (· == rx.1) (some false)) = true := by
  simp only [mkRex?, Option.all]; split <;> rfl

private theorem option_elim_mkRex_true (r x b n8 : Bool) :
    (mkRex? true r x b n8).elim (Option.all (· == false) (some true))
      (fun rx => Option.all (· == rx.1) (some true)) = true := by
  simp only [mkRex?, Option.all]; rfl

theorem movsx_body_len_eq (w wSrc : Width) (rd : Reg64) (src : RegOrMem wSrc)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let s ← resolveRm rr1 0 src
      let (ic, ops) : String × List UInt8 := match wSrc with
        | .W8 => ("MOVSX", [0x0F, 0xBE])
        | .W16 => ("MOVSX", [0x0F, 0xBF])
        | _ => ("MOVSXD", [0x63])
      let (x, b) := rmRexXB s
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b (rmNeed8 wSrc s)
      @Except.ok String EncPacket
        { iclass := ic, spine := .legacy (w == Width.W16) false rex,
          opcodes := ops, modrm? := some (regLo3 rd, s) }) = .ok p1 →
    (do
      let s ← resolveRm rr2 0 src
      let (ic, ops) : String × List UInt8 := match wSrc with
        | .W8 => ("MOVSX", [0x0F, 0xBE])
        | .W16 => ("MOVSX", [0x0F, 0xBF])
        | _ => ("MOVSXD", [0x63])
      let (x, b) := rmRexXB s
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b (rmNeed8 wSrc s)
      @Except.ok String EncPacket
        { iclass := ic, spine := .legacy (w == Width.W16) false rex,
          opcodes := ops, modrm? := some (regLo3 rd, s) }) = .ok p2 →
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
      refine encodePacket_shape_len_eq ?_ ?_ ?_ ?_ rfl
      · exact hsp
      · rfl
      · rfl
      · exact hs.2.2.2.1 _

theorem encodeMovsxOp_sound {w wSrc : Width} {dst : Dst w} {src : RegOrMem wSrc}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeMovsxOp w wSrc dst src resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ((wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) ∨
      (wSrc = .W32 ∧ w = .W64)) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.iclass = (if wSrc == .W32 then "MOVSXD" else "MOVSX") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels ∧
        (match dst with | .reg _ => True | .mem _ => False) ∧
        xedMovExtSrcMatches src o1 x.env pc (encodePacket p).length labels := by
  cases dst with
  | mem _ => unfold encodeMovsxOp at h; cases h
  | reg dr =>
    unfold encodeMovsxOp at h
    dsimp only [bind, Except.bind] at h
    cases hrd : resolveReg64 dr with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h; dsimp only at h
      have hpair : (wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) ∨
          (wSrc = .W32 ∧ w = .W64) := by
        by_cases hok : ((wSrc == .W8 && w != .W8) || (wSrc == .W16 && (w == .W32 || w == .W64)) ||
            (wSrc == .W32 && w == .W64)) = true
        · revert hok; cases wSrc <;> cases w <;> decide
        · have hokf := Bool.eq_false_iff.mpr hok
          rw [hokf] at h
          cases h
      have hokTrue : ((wSrc == .W8 && w != .W8) || (wSrc == .W16 && (w == .W32 || w == .W64)) ||
          (wSrc == .W32 && w == .W64)) = true := by
        rcases hpair with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, rfl⟩
        · cases w <;> first | exact absurd rfl hw | rfl
        · rcases hw with rfl | rfl <;> rfl
        · rfl
      have hokf : (!((wSrc == .W8 && w != .W8) || (wSrc == .W16 && (w == .W32 || w == .W64)) ||
          (wSrc == .W32 && w == .W64))) = false := by simp [hokTrue]
      simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, hk⟩ := withRipEst_spec h (movsx_body_len_eq w wSrc rd src)
      try dsimp only [bind, Except.bind] at hk
      cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 src with
      | error _ => rw [hs] at hk; cases hk
      | ok pS =>
        rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
        have hvs := validRm_of_resolveRm hs
        let isMem := isMemRm pS
        rcases hpair with ⟨rfl, hw8⟩ | ⟨rfl, hw32_64⟩ | ⟨rfl, rfl⟩
        · let d := movsxDesc .W8 (w == .W64) isMem
          let pkt : EncPacket :=
            { iclass := "MOVSX",
              spine := .legacy (w == .W16) false
                (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W8 pS)),
              opcodes := [0x0F, 0xBE], modrm? := some (regLo3 rd, pS) }
          have hspLen := spine_legacy_len_le_3 (w == .W16) false
            (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W8 pS))
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by simp only [pkt, List.length_cons, List.length_nil, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
              (by simp [pkt, encodeImm])
              (fun _ => by simp only [pkt, encodeImm, List.length_cons, List.length_nil,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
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
              (by simp [d, movsxDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
              (by cases pS <;> simp [pkt, d, movsxDesc, isMem, isMemRm]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_movsx (by simp) _ _) hval hmat
              (fun hc => by cases hc)
          have hroles2 : collectOpRoles form.operands =
              some [.regvR, if isMem then .mem else .reg8B] := by
            simpa [d, movsxDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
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
              (movsxDesc_memWidth .W8 _ _)) hrip
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          exact ⟨Or.inl ⟨rfl, hw8⟩, _, hxd, rfl, rfl,
            hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq, ho0M, trivial,
            by cases src <;> exact ho1M⟩
        · have hw8 : w ≠ .W8 := by rcases hw32_64 with rfl | rfl <;> decide
          let d := movsxDesc .W16 (w == .W64) isMem
          let pkt : EncPacket :=
            { iclass := "MOVSX",
              spine := .legacy (w == .W16) false
                (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W16 pS)),
              opcodes := [0x0F, 0xBF], modrm? := some (regLo3 rd, pS) }
          have hspLen := spine_legacy_len_le_3 (w == .W16) false
            (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W16 pS))
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by simp only [pkt, List.length_cons, List.length_nil, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
              (by simp [pkt, encodeImm])
              (fun _ => by simp only [pkt, encodeImm, List.length_cons, List.length_nil,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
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
              change PacketMatchesDesc pkt false false (movsxDesc .W16 (w == .W64) isMem) = true
              rw [himf]; dsimp only [movsxDesc]
              apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                (by simp; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
                (by simp [pkt, hpS]) rfl
            | mem _ =>
              have himt : isMem = true := by simp [isMem, isMemRm, hpS]
              change PacketMatchesDesc pkt false false (movsxDesc .W16 (w == .W64) isMem) = true
              rw [himt]
              rcases hw32_64 with rfl | rfl
              · simp only [movsxDesc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)]
                apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                  (by simp only [width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)];
                      exact option_elim_mkRex_false _ _ _ _)
                  (Or.inl rfl) rfl rfl (by simp [pkt, hpS]) rfl
              · simp only [movsxDesc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  width_beq_refl .W64]
                apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                  (by simp only [width_beq_refl .W64];
                      exact option_elim_mkRex_true _ _ _ _)
                  (Or.inl rfl) rfl rfl (by simp [pkt, hpS]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_movsx (by simp) _ _) hval hmat
              (fun hc => by cases hc)
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt.spine = _)
          have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rd, pS) from rfl] at hmf
          cases pS with
          | reg r16 =>
            have hism : isMem = false := by simp [isMem, isMemRm]
            have hroles2 : collectOpRoles form.operands = some [.regvR, .reg16B] := by
              simpa [d, movsxDesc, hism] using hroles
            obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
            have heosz : w ≠ .W8 → env₂.get "EOSZ" = widthEosz w := fun hw => by
              have he := hfin.1.2.2.2.2.2.1 (by simp [movsxDesc, hism])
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
              exact ⟨Or.inr (Or.inl ⟨rfl, hw32_64⟩), _, hxd, rfl, rfl,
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
                  simpa [d, movsxDesc, hism,
                    width_beq_false_of_ne (by decide : Width.W32 ≠ .W64)] using hroles
                obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
                obtain ⟨m, hm, hxm⟩ :=
                  roleOp_mem_matches hfin rfl hma hxb (fun c d32 _ _ hr => hrip c d32 hr) ho1
                have hmw1 : o1.width = "w" :=
                  (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                    (movsxDesc_memWidth .W16 _ _)
                exact ⟨Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), _, hxd, rfl, rfl,
                  hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq,
                  roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
                    ⟨rfl, ho0, hrex.1, hmf.2.1⟩,
                  trivial, ⟨m, hm, hxm, hmw1⟩⟩
              · have hroles2 : collectOpRoles form.operands = some [.reg64R, .mem] := by
                  simpa [d, movsxDesc, hism, width_beq_refl .W64] using hroles
                obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
                obtain ⟨m, hm, hxm⟩ :=
                  roleOp_mem_matches hfin rfl hma hxb (fun c d32 _ _ hr => hrip c d32 hr) ho1
                have hmw1 : o1.width = "w" :=
                  (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                    (movsxDesc_memWidth .W16 _ _)
                exact ⟨Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), _, hxd, rfl, rfl,
                  hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq,
                  roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
                    ⟨rfl, ho0, hrex.1, hmf.2.1⟩,
                  trivial, ⟨m, hm, hxm, hmw1⟩⟩
        · let d := movsxDesc .W32 true isMem
          let pkt : EncPacket :=
            { iclass := "MOVSXD",
              spine := .legacy false false
                (mkRex? true (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W32 pS)),
              opcodes := [0x63], modrm? := some (regLo3 rd, pS) }
          have hspLen := spine_legacy_len_le_3 false false
            (mkRex? true (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W32 pS))
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt])
              (by simp only [pkt, List.length_singleton, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
              (by simp [pkt, encodeImm])
              (fun _ => by simp only [pkt, encodeImm, List.length_singleton, List.length_nil,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hspLen ⊢; omega)
          have hval : validPacket pkt = true :=
            validPacket_legacy_std ⟨_, _, _, rfl⟩
              (fun b0 br h0 => by
                simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                exact ⟨by decide, fun hc => by cases hc⟩)
              (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvs) hlen
          have hmat : PacketMatchesDesc pkt false false d = true := by
            cases hpS : pS with
            | reg _ =>
              have himf : isMem = false := by simp [isMem, isMemRm, hpS]
              change PacketMatchesDesc pkt false false (movsxDesc .W32 true isMem) = true
              rw [himf]; dsimp only [movsxDesc]
              apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                (by simp; exact option_elim_const_true _) (Or.inl rfl) rfl rfl
                (by simp [pkt, hpS]) rfl
            | mem _ =>
              have himt : isMem = true := by simp [isMem, isMemRm, hpS]
              change PacketMatchesDesc pkt false false (movsxDesc .W32 true isMem) = true
              rw [himt]; dsimp only [movsxDesc]
              apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
                (option_elim_mkRex_true _ _ _ _)
                (Or.inl rfl) rfl rfl (by simp [pkt, hpS]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_movsx (by simp) _ _) hval hmat
              (fun hc => by cases hc)
          have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt.spine = _)
          have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rd, pS) from rfl] at hmf
          cases src with
          | reg rsrc =>
            obtain ⟨r32, hr32, hpS⟩ := resolveRm_reg_eq hs
            have hism : isMem = false := by simp [isMem, isMemRm, hpS]
            have hroles2 : collectOpRoles form.operands = some [.regvR, .regzB] := by
              simpa [d, movsxDesc, hism] using hroles
            obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
            have heosz : Width.W64 ≠ .W8 → env₂.get "EOSZ" = widthEosz .W64 := fun _ => by
              have he := hfin.1.2.2.2.2.2.1 (by simp [movsxDesc, hism])
              rw [he]; exact expectedEosz_mkRex .W64 false (regHi1 rd) (rmRexXB (.reg r32)).1
                (rmRexXB (.reg r32)).2 (rmNeed8 .W32 (.reg r32)) (by decide)
            have hrexb : env₂.get "REXB" = (if regHi1 r32 then 1 else 0) := by
              have h' := hrex.2.2; rw [hpS, rmRexXB] at h'; exact h'
            have hrmEq : env₂.get "RM" = (regLo3 r32).toNat := by
              simpa [hpS, rmRmVal] using hmf.2.2
            exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), _, hxd, rfl,
              (by simp [movsxDesc, hism, width_beq_refl .W32]),
              hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq,
              roleOp_regR_matches (resolveReg64_spec hrd) hrex.1 hmf.2.1 ho0 heosz
                (fun hbad => by cases hbad),
              trivial,
              roleOp_reg_fixedW_matches (role := .regzB) (resolveReg64_spec hr32)
                ⟨rfl, ho1, hrexb, hrmEq⟩⟩
          | mem sa =>
            obtain ⟨ma, hma, hpS⟩ := resolveRm_mem_eq hs
            have hism : isMem = true := by simp [isMem, isMemRm, hpS]
            have hroles2 : collectOpRoles form.operands = some [.reg64R, .mem] := by
              simpa [d, movsxDesc, hism] using hroles
            obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
            have hxb : env₂.get "REXX" = (if (addrRexXB ma).1 then 1 else 0) ∧
                env₂.get "REXB" = (if (addrRexXB ma).2 then 1 else 0) := by
              have h' := hrex.2; rw [hpS, rmRexXB] at h'; exact h'
            obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin
              (by show pkt.modrm? = some (regLo3 rd, .mem ma); simp [pkt, hpS]) hma hxb
              (fun c d32 _ _ hr => hrip c d32 hr) ho1
            have hmw1 : o1.width = "d" := by
              rw [hism] at hfw
              exact (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                (movsxDesc_memWidth .W32 true true)
            have he3 : env₂.get "EOSZ" = 3 := by
              simpa [pkt, mkRex?, expectedEosz] using
                hfin.1.2.2.2.2.2.1 (by simp [movsxDesc, hism])
            exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), _, hxd, rfl,
              (by simp [movsxDesc, hism, width_beq_refl .W32]),
              hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq,
              roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
                ⟨rfl, ho0, hrex.1, hmf.2.1⟩,
              trivial, ⟨m, hm, hxm, hmw1, he3⟩⟩

end LeanQbe.T.Amd64.AsmV2
