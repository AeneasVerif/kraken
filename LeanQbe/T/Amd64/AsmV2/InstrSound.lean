module

public import LeanQbe.T.Amd64.AsmV2.OpRoleSound

/-!
# Per-Family Instruction Encoding Soundness, Part 1 (`InstrSound`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. Generic descriptor-based `XedKrakenDecodeRel` constructor & `validPacket` helpers.
2. Length-invariance of `withRipEst` callbacks across all non-branch emitters.
3. Kernel-checked `usedDescs` membership proofs (`hasFormSpec = true`) for all emitted forms.
4. `XedKrakenDecodeRel` soundness for ALU, RmGrp, Shift, DoubleShift, BMI2, Bitcnt, and ADX ops.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken

/-! ## 1. `validPacket`, Descriptor Lookup, and RIP-Estimate Length Invariance -/

@[expose] def RipResInv (resRip : Nat → ConstExpr → Except String (BitVec 32))
    (pc : Int64) (sz : Nat) (labels : Kraken.Label → Int64) : Prop :=
  ∀ (c : ConstExpr) (d32 : BitVec 32),
    resRip sz c = .ok d32 →
      match extractRelLabel? c with
      | some sym => pc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v

theorem validMemAddr_of_resolveMemAddr {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {insLen : Nat} {a : AddrExpr} {ma : MemAddr}
    (h : resolveMemAddr resRip insLen a = .ok ma) :
    validMemAddr ma = true := by
  unfold resolveMemAddr at h
  cases hb : a.base with
  | none =>
    cases hi : a.idx with
    | none => rw [hb, hi] at h; cases h
    | some idx =>
      rcases idx with ⟨ri, sc⟩; rw [hb, hi] at h; dsimp only at h
      by_cases hrsp : (ri == .rsp) = true
      · simp [hrsp, bind, Except.bind] at h
      · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
        simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        cases hev : evalConstInt a.disp with
        | error _ => rw [hev] at h; cases h
        | ok v =>
          rw [hev] at h; dsimp only at h
          cases hc : checkSignedBits "idxOnly disp32" 32 v with
          | error _ => rw [hc] at h; cases h
          | ok d32 =>
            rw [hc] at h; simp only [Except.ok.injEq] at h; subst h
            cases ri <;> first | exact absurd hrspF (by decide) | (simp only [validMemAddr]; decide)
  | some b =>
    cases b with
    | rip =>
      cases hi : a.idx with
      | some _ => rw [hb, hi] at h; cases h
      | none =>
        rw [hb, hi] at h; dsimp only [bind, Except.bind] at h
        cases hr : resRip insLen a.disp with
        | error _ => rw [hr] at h; cases h
        | ok d32 => rw [hr] at h; simp only [Except.ok.injEq] at h; subst h; rfl
    | reg rb =>
      cases hi : a.idx with
      | none =>
        rw [hb, hi] at h; dsimp only [bind, Except.bind] at h
        cases hd : resolveDisp rb a.disp with
        | error _ => rw [hd] at h; cases h
        | ok disp =>
          rw [hd] at h; simp only [Except.ok.injEq] at h; subst h
          exact (resolveDisp_spec hd).1
      | some idx =>
        rcases idx with ⟨ri, sc⟩; rw [hb, hi] at h; dsimp only at h
        by_cases hrsp : (ri == .rsp) = true
        · simp [hrsp, bind, Except.bind] at h
        · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
          simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
          cases hd : resolveDisp rb a.disp with
          | error _ => rw [hd] at h; cases h
          | ok disp =>
            rw [hd] at h; simp only [Except.ok.injEq] at h; subst h
            have hvd := (resolveDisp_spec hd).1
            have hne : (ri != .rsp) = true := by
              cases ri <;> first | exact absurd hrspF (by decide) | decide
            cases disp <;> simp only [validMemAddr, Bool.and_eq_true] at hvd ⊢ <;>
              first | exact ⟨hvd, hne⟩ | exact hne

theorem validRm_of_resolveRm {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {insLen : Nat} {w : Width} {rm : RegOrMem w} {pRm : Rm}
    (h : resolveRm resRip insLen rm = .ok pRm) :
    validRm pRm = true := by
  cases rm with
  | reg r =>
    simp only [resolveRm, bind, Except.bind] at h
    cases hr : resolveReg64 r with
    | error _ => rw [hr] at h; cases h
    | ok r64 => rw [hr] at h; simp only [Except.ok.injEq] at h; subst h; rfl
  | mem a =>
    simp only [resolveRm, bind, Except.bind] at h
    cases hm : resolveMemAddr resRip insLen a with
    | error _ => rw [hm] at h; cases h
    | ok ma =>
      rw [hm] at h; simp only [Except.ok.injEq] at h; subst h
      exact validMemAddr_of_resolveMemAddr hm

theorem validPacket_legacy_std {p : EncPacket}
    (hsp : ∃ h66 hF3 rex?, p.spine = .legacy h66 hF3 rex?)
    (hop : ∀ b0 brest, p.opcodes = b0 :: brest →
      isOpcodeHeadByte b0 = true ∧ (b0 = 0x0F → brest ≠ []))
    (hne : p.opcodes = [] →
      ∃ base r, p.srm? = some (base, r) ∧
        let b0 := UInt8.ofNat (base.toNat + (regLo3 r).toNat)
        isOpcodeHeadByte b0 = true ∧ b0 ≠ 0x0F ∧
        base.toNat % 8 = 0 ∧ base.toNat / 8 < 32)
    (hsrm : ∀ base r, p.opcodes ≠ [] → p.srm? = some (base, r) → False)
    (hrm : ∀ g rm, p.modrm? = some (g, rm) → validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15)
    (hnoAdx66F3 : ∀ rx, p.spine = .legacy true true rx → p.opcodes ≠ [0x0F, 0x38, 0xF6] := by
      intro rx hsp0 hop0
      try dsimp +zetaDelta at hsp0 hop0
      first
      | (simp [mkLegacySpine] at hsp0; done)
      | (simp [mkLegacySpine] at hop0; done)
      | (injection hsp0 with _ hf3; cases hf3; done)
      | (cases hop0; done)
      | (injection hop0 with _ htl; cases htl; done)
      | (injection hop0 with _ htl; injection htl with _ htl2; cases htl2; done)
      | (simp_all [mkLegacySpine]; done)) :
    validPacket p = true := by
  unfold validPacket
  rcases hsp with ⟨h66, hF3, rex?, hspEq⟩
  rw [hspEq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hlen⟩
  · cases ho : p.opcodes with
    | nil =>
      rcases hne ho with ⟨base, r, hs, hh, hnf, _⟩
      rw [hs]; simp only [Bool.and_eq_true]
      exact ⟨hh, by simpa [bne] using beq_false_of_ne hnf⟩
    | cons b0 brest =>
      have ⟨hh, h0f⟩ := hop b0 brest ho
      cases brest with
      | nil =>
        have hne0f : (b0 == 0x0F) = false := beq_false_of_ne (fun h => h0f h rfl)
        simp [hh, hne0f]
      | cons b1 br2 =>
        simp [hh]
  · cases h66 <;> cases hF3 <;> try rfl
    simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact hnoAdx66F3 rex? hspEq
  · cases ho : p.opcodes with
    | nil =>
      rcases hne ho with ⟨base, r, hs, _, _, hm, hd⟩
      simp only [hs, Option.all_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hm, hd⟩
    | cons b0 brest =>
      cases hs : p.srm? with
      | none => rfl
      | some sr => exact absurd hs (fun h => hsrm sr.1 sr.2 (by simp [ho]) h)
  · cases hm : p.modrm? with
    | none => rfl
    | some pr => simp only [Option.all_some]; exact hrm pr.1 pr.2 hm

theorem validPacket_vex3_std {p : EncPacket}
    (hsp : ∃ r x b m w v pp, p.spine = .vex3 r x b m w v pp)
    (hop : p.opcodes ≠ [])
    (hsrm : p.srm? = none)
    (hrm : ∀ g rm, p.modrm? = some (g, rm) → validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true := by
  unfold validPacket
  rcases hsp with ⟨r, x, b, m, w, v, pp, hspEq⟩
  rw [hspEq]
  have h1 : (!p.opcodes.isEmpty) = true := by
    cases ho : p.opcodes with | nil => exact absurd ho hop | cons _ _ => rfl
  have h3 : p.modrm?.all (fun (_, rm) => validRm rm) = true := by
    cases hm : p.modrm? with
    | none => rfl
    | some pr => simp only [Option.all_some]; exact hrm pr.1 pr.2 hm
  simp only [h1, hsrm, Option.all_none, h3, hlen.1, hlen.2, Bool.and_true, decide_true]

theorem encodePacket_len_bounds {p : EncPacket}
    (hop : 1 ≤ p.opcodes.length + (if p.srm?.isSome then 1 else 0))
    (hpre : (encodeSpine p.spine).length + p.opcodes.length +
      (if p.srm?.isSome then 1 else 0) ≤ 5)
    (himm : (encodeImm p.imm).length ≤ 8)
    (hmix : p.modrm?.isSome = true →
      (encodeSpine p.spine).length + p.opcodes.length +
      (if p.srm?.isSome then 1 else 0) + (encodeImm p.imm).length ≤ 9) :
    1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 := by
  rw [encodePacket_split]
  have hsrm : (srmBytes p).length = if p.srm?.isSome then 1 else 0 := by
    cases hs : p.srm? <;> simp [srmBytes, hs]
  have hrmLen : (modrmHeadBytes p).length + (modrmTailBytes p).length ≤ 6 := by
    cases hm : p.modrm? with
    | none => simp [modrmHeadBytes, modrmTailBytes, hm]
    | some pr =>
      rcases pr with ⟨g, rm⟩
      have h1 := encodeRm_length_le_6 g rm
      rw [encodeRm_eq] at h1
      simp only [List.length_cons] at h1
      simp only [modrmHeadBytes, modrmTailBytes, hm, List.length_cons, List.length_nil]
      omega
  have hlenEq : (encodeSpine p.spine ++ p.opcodes ++ srmBytes p ++
      modrmHeadBytes p ++ modrmTailBytes p ++ encodeImm p.imm).length =
      (encodeSpine p.spine).length + p.opcodes.length + (srmBytes p).length +
      (modrmHeadBytes p).length + (modrmTailBytes p).length + (encodeImm p.imm).length := by
    simp only [List.length_append, Nat.add_assoc]
  rw [hlenEq, hsrm]
  cases hm : p.modrm? with
  | none =>
    simp only [modrmHeadBytes, modrmTailBytes, hm, List.length_nil]
    omega
  | some pr =>
    have him := hmix (by simp [hm])
    omega

theorem spine_legacy_len_le_3_shared (h66 hF3 : Bool) (rx : Option (Bool × Bool × Bool × Bool)) :
    (encodeSpine (.legacy h66 hF3 rx)).length ≤ 3 := by
  cases h66 <;> cases hF3 <;> cases rx <;> simp [encodeSpine]

theorem mkImmWidth_ne_u64 (w : Width) (iv : BitVec 32) (v : BitVec 64) :
    mkImmWidth w iv ≠ .u64 v := by
  cases w <;> simp [mkImmWidth]

theorem encodePacket_len_bounds_legacy {p : EncPacket}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?)
    (hnotBoth : !(h66 && hF3) = true)
    (hop1 : 1 ≤ p.opcodes.length + (if p.srm?.isSome then 1 else 0))
    (hop2 : p.opcodes.length + (if p.srm?.isSome then 1 else 0) ≤ 3)
    (himm : ∀ v, p.imm ≠ .u64 v) :
    1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 := by
  refine encodePacket_len_bounds hop1 ?_ ?_ ?_
  · rw [hsp]; have := encodeSpine_legacy_length_le_2 (rex? := rex?) hnotBoth; omega
  · exact Nat.le_trans (encodeImm_length_le_4 himm) (by decide)
  · intro _; rw [hsp]
    have h1 := encodeSpine_legacy_length_le_2 (rex? := rex?) hnotBoth
    have h2 := encodeImm_length_le_4 himm
    omega

theorem encodePacket_len_bounds_legacy_2 {p : EncPacket}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?)
    (hop1 : 1 ≤ p.opcodes.length + (if p.srm?.isSome then 1 else 0))
    (hop2 : p.opcodes.length + (if p.srm?.isSome then 1 else 0) ≤ 2)
    (himm : ∀ v, p.imm ≠ .u64 v) :
    1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 := by
  refine encodePacket_len_bounds hop1 ?_ ?_ ?_
  · rw [hsp]; have := spine_legacy_len_le_3_shared h66 hF3 rex?; omega
  · exact Nat.le_trans (encodeImm_length_le_4 himm) (by decide)
  · intro _; rw [hsp]
    have h1 := spine_legacy_len_le_3_shared h66 hF3 rex?
    have h2 := encodeImm_length_le_4 himm
    omega

theorem validPacket_legacy_1op_rm {p : EncPacket} {b0 : UInt8} {g : BitVec 3} {rm : Rm}
    (hsp : ∃ h66 hF3 rex?, p.spine = .legacy h66 hF3 rex?)
    (hop : p.opcodes = [b0]) (hsrm : p.srm? = none)
    (hmod : p.modrm? = some (g, rm))
    (hhead : isOpcodeHeadByte b0 = true) (hne0f : b0 ≠ 0x0F)
    (hrm : validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true :=
  validPacket_legacy_std hsp
    (fun _ _ h => by rw [hop] at h; cases h; exact ⟨hhead, fun h0 => absurd h0 hne0f⟩)
    (fun h => by rw [hop] at h; cases h)
    (fun _ _ _ h => by rw [hsrm] at h; cases h)
    (fun _ _ h => by rw [hmod] at h; cases h; exact hrm) hlen

theorem validPacket_legacy_2op_rm {p : EncPacket} {b1 : UInt8} {g : BitVec 3} {rm : Rm}
    (hsp : ∃ h66 hF3 rex?, p.spine = .legacy h66 hF3 rex?)
    (hop : p.opcodes = [0x0F, b1]) (hsrm : p.srm? = none)
    (hmod : p.modrm? = some (g, rm))
    (hrm : validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true :=
  validPacket_legacy_std hsp
    (fun _ _ h => by
      rw [hop] at h; cases h
      exact ⟨by decide, fun _ hnil => by cases hnil⟩)
    (fun h => by rw [hop] at h; cases h)
    (fun _ _ _ h => by rw [hsrm] at h; cases h)
    (fun _ _ h => by rw [hmod] at h; cases h; exact hrm) hlen

theorem option_elim_mkRex_false_shared (r x b n8 : Bool) :
    (mkRex? false r x b n8).elim (Option.all (· == false) (some false))
      (fun rx => Option.all (· == rx.1) (some false)) = true := by
  simp only [mkRex?, Option.all]; split <;> rfl

theorem option_elim_mkRex_true_shared (r x b n8 : Bool) :
    (mkRex? true r x b n8).elim (Option.all (· == false) (some true))
      (fun rx => Option.all (· == rx.1) (some true)) = true := by
  simp only [mkRex?, Option.all]; rfl

theorem encodePacket_shape_len_eq {p1 p2 : EncPacket}
    (hsp : (encodeSpine p1.spine).length = (encodeSpine p2.spine).length)
    (hop : p1.opcodes.length = p2.opcodes.length)
    (hsrm : p1.srm?.isSome = p2.srm?.isSome)
    (hrm : match p1.modrm?, p2.modrm? with
      | none, none => True
      | some (g1, rm1), some (g2, rm2) => (encodeRm g1 rm1).length = (encodeRm g2 rm2).length
      | _, _ => False)
    (himm : (encodeImm p1.imm).length = (encodeImm p2.imm).length) :
    (encodePacket p1).length = (encodePacket p2).length := by
  simp only [encodePacket, List.length_append, hsp, hop, himm]
  cases h1 : p1.srm? <;> cases h2 : p2.srm?
  all_goals first
    | (simp_all; done)
    | (cases hm1 : p1.modrm? <;> cases hm2 : p2.modrm? <;> simp_all <;> omega)

private theorem encodeSpine_legacy_len (h66 hF3 : Bool)
    (rex? : Option (Bool × Bool × Bool × Bool)) :
    (encodeSpine (.legacy h66 hF3 rex?)).length =
      (if h66 then 1 else 0) + (if hF3 then 1 else 0) + (if rex?.isSome then 1 else 0) := by
  cases h66 <;> cases hF3 <;> cases rex? <;> rfl

theorem mkLegacySpine_len_eq (w1 w2 : Width) (f1 f2 r1 r2 : Bool) (rm1 rm2 : Rm) (e1 e2 : Bool)
    (hrex : (w1 == .W64 || r1 || (rmRexXB rm1).1 || (rmRexXB rm1).2 || (rmNeed8 w1 rm1 || e1)) =
            (w2 == .W64 || r2 || (rmRexXB rm2).1 || (rmRexXB rm2).2 || (rmNeed8 w2 rm2 || e2)))
    (hw16 : (w1 == .W16) = (w2 == .W16)) (hf : f1 = f2) :
    (encodeSpine (mkLegacySpine w1 f1 r1 rm1 e1)).length =
    (encodeSpine (mkLegacySpine w2 f2 r2 rm2 e2)).length := by
  unfold mkLegacySpine mkRex?
  rw [encodeSpine_legacy_len, encodeSpine_legacy_len, hw16, hf]
  congr 1
  cases b1 : (w1 == .W64 || r1 || (rmRexXB rm1).1 || (rmRexXB rm1).2 || (rmNeed8 w1 rm1 || e1)) <;>
    cases b2 : (w2 == .W64 || r2 || (rmRexXB rm2).1 || (rmRexXB rm2).2 || (rmNeed8 w2 rm2 || e2))
  · simp
  · rw [b1, b2] at hrex; cases hrex
  · rw [b1, b2] at hrex; cases hrex
  · simp

/-! ## 2. Parametric Descriptor Definitions & Kernel Verification -/

@[expose] def aluImmDesc (k : AluKind) (isW8 isRax isMem isFits8 : Bool) : XedFormDesc :=
  let (ic, grp) := aluInfo k
  let base := grp.toNat * 8
  if isW8 then
    let isU8Rax := match k with | .or | .xor => true | _ => false
    let isU8Rm := match k with | .and | .xor => true | _ => false
    let ish := if isRax then (if isU8Rax then .uimm8 else .simm8)
               else (if isU8Rm then .uimm8 else .simm8)
    if isRax then
      ⟨⟨ic, false, [UInt8.ofNat (base + 4)], none, none, none, none, false, none, 0, ish⟩,
        0, false, false, false, [.al, .imm]⟩
    else
      ⟨⟨ic, false, [0x80], none, some (!isMem), some grp.toNat, none, false, none, 0, ish⟩,
        0, false, false, false, [if isMem then .mem else .reg8B, .imm]⟩
  else if isFits8 then
    ⟨⟨ic, false, [0x83], none, some (!isMem), some grp.toNat, none, false, none, 0, .simm8⟩,
      0, false, false, false, [if isMem then .mem else .regvB, .imm]⟩
  else if isRax then
    ⟨⟨ic, false, [UInt8.ofNat (base + 5)], none, none, none, none, false, none, 0, .simmz⟩,
      0, false, false, false, [.orAX, .imm]⟩
  else
    ⟨⟨ic, false, [0x81], none, some (!isMem), some grp.toNat, none, false, none, 0, .simmz⟩,
      0, false, false, false, [if isMem then .mem else .regvB, .imm]⟩

@[expose] def aluRegRmDesc (k : AluKind) (isW8 isMem : Bool) : XedFormDesc :=
  let (ic, grp) := aluInfo k
  let base := grp.toNat * 8
  ⟨⟨ic, false, [UInt8.ofNat (if isW8 then base else base + 1)], none, some (!isMem), none,
      none, false, none, 0, .none⟩,
    0, false, false, false,
    [if isMem then .mem else if isW8 then .reg8B else .regvB, if isW8 then .reg8R else .regvR]⟩

@[expose] def aluMemSrcDesc (k : AluKind) (isW8 : Bool) : XedFormDesc :=
  let (ic, grp) := aluInfo k
  let base := grp.toNat * 8
  ⟨⟨ic, false, [UInt8.ofNat (if isW8 then base + 2 else base + 3)], none, some false, none,
      none, false, none, 0, .none⟩,
    0, false, false, false, [if isW8 then .reg8R else .regvR, .mem]⟩

@[simp] theorem aluImmDesc_iclass (k : AluKind) (w8 rax m f8 : Bool) :
    (aluImmDesc k w8 rax m f8).key.iclass = (aluInfo k).1 := by
  cases w8 <;> cases rax <;> cases m <;> cases f8 <;> rfl

@[simp] theorem aluRegRmDesc_iclass (k : AluKind) (w8 m : Bool) :
    (aluRegRmDesc k w8 m).key.iclass = (aluInfo k).1 := rfl

@[simp] theorem aluMemSrcDesc_iclass (k : AluKind) (w8 : Bool) :
    (aluMemSrcDesc k w8).key.iclass = (aluInfo k).1 := rfl

@[simp] theorem aluInfo_iclass_ne_adcx (k : AluKind) : (aluInfo k).1 ≠ "ADCX" := by
  cases k <;> decide

@[simp] theorem aluInfo_iclass_ne_adox (k : AluKind) : (aluInfo k).1 ≠ "ADOX" := by
  cases k <;> decide

@[simp] theorem condIclass_ne_adx (cc : CondCode) :
    "SET" ++ condIclass cc ≠ "ADCX" ∧ "SET" ++ condIclass cc ≠ "ADOX" ∧
    "CMOV" ++ condIclass cc ≠ "ADCX" ∧ "CMOV" ++ condIclass cc ≠ "ADOX" ∧
    "J" ++ condIclass cc ≠ "ADCX" ∧ "J" ++ condIclass cc ≠ "ADOX" := by
  cases cc <;> decide

@[expose] def hasFormInChunks (cs : List (List XedRuleEntry)) (d : XedFormDesc) : Bool :=
  cs.any (fun c => c.any (fun e => eqFormDesc e.desc d))

theorem hasFormSpec_of_chunks (cs : List (List XedRuleEntry)) (hcs : ∀ c ∈ cs, c ∈ ruleChunksList)
    {d : XedFormDesc} (h : hasFormInChunks cs d = true) :
    hasFormSpec d = true := by
  unfold hasFormInChunks at h
  obtain ⟨c, hcMem, hcAny⟩ := List.any_eq_true.mp h
  obtain ⟨e, heMem, heEq⟩ := List.any_eq_true.mp hcAny
  unfold hasFormSpec
  refine List.any_eq_true.mpr ⟨e, ?_, heEq⟩
  exact List.mem_flatten.mpr ⟨c, hcs c hcMem, heMem⟩

syntax "has_form_spec_mem" term (ppSpace term)? : tactic
macro_rules
  | `(tactic| has_form_spec_mem $cs) =>
    `(tactic| exact hasFormSpec_of_chunks $cs
      (fun c hc => by simp only [ruleChunksList, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
                      grind) (by assumption))
  | `(tactic| has_form_spec_mem $cs $pf) =>
    `(tactic| exact hasFormSpec_of_chunks $cs
      (fun c hc => by simp only [ruleChunksList, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
                      grind) $pf)

private theorem aluImmDescs_ok :
    ([AluKind.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp].all fun k =>
      [true, false].all fun a => [true, false].all fun b =>
        [true, false].all fun c => [true, false].all fun d =>
          hasFormInChunks [ruleChunk0, ruleChunk1, ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5]
            (aluImmDesc k a b c d)) = true := by
  decide

private theorem aluRmDescs_ok :
    ([AluKind.add, .or, .adc, .sbb, .and, .sub, .xor, .cmp].all fun k =>
      ([true, false].all fun a => [true, false].all fun b =>
        hasFormInChunks [ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5] (aluRegRmDesc k a b)) &&
      ([true, false].all fun a =>
        hasFormInChunks [ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5] (aluMemSrcDesc k a))) =
      true := by
  decide

theorem hasFormSpec_aluImm (k : AluKind) (isW8 isRax isMem isFits8 : Bool) :
    hasFormSpec (aluImmDesc k isW8 isRax isMem isFits8) = true := by
  have h1 := List.all_eq_true.mp aluImmDescs_ok k (by cases k <;> simp)
  have h2 := List.all_eq_true.mp h1 isW8 (by cases isW8 <;> simp)
  have h3 := List.all_eq_true.mp h2 isRax (by cases isRax <;> simp)
  have h4 := List.all_eq_true.mp h3 isMem (by cases isMem <;> simp)
  have h5 := List.all_eq_true.mp h4 isFits8 (by cases isFits8 <;> simp)
  has_form_spec_mem [ruleChunk0, ruleChunk1, ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5]

theorem hasFormSpec_aluRegRm (k : AluKind) (isW8 isMem : Bool) :
    hasFormSpec (aluRegRmDesc k isW8 isMem) = true := by
  have h1 :=
    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp aluRmDescs_ok k (by cases k <;> simp))).1
  have h2 := List.all_eq_true.mp h1 isW8 (by cases isW8 <;> simp)
  have h3 := List.all_eq_true.mp h2 isMem (by cases isMem <;> simp)
  has_form_spec_mem [ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5]

theorem hasFormSpec_aluMemSrc (k : AluKind) (isW8 : Bool) :
    hasFormSpec (aluMemSrcDesc k isW8) = true := by
  have h1 :=
    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp aluRmDescs_ok k (by cases k <;> simp))).2
  have h2 := List.all_eq_true.mp h1 isW8 (by cases isW8 <;> simp)
  has_form_spec_mem [ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5]

/-! ## 3. Shared Role-to-Kraken Bridge Helpers -/

theorem modrm_fields_of_final {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {g : BitVec 3} {r64 : Reg64}
    (hfin : FinalEnvAt p d isOne isRel env) (hmod : p.modrm? = some (g, .reg r64)) :
    env.get "MOD" = 3 ∧ env.get "REG" = g.toNat ∧ env.get "RM" = (regLo3 r64).toNat := by
  have h := hfin.2.2.2.1
  rw [hmod] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem legacySpine_fields_of_final {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hfin : FinalEnvAt p d isOne isRel env) (hsp : p.spine = .legacy h66 hF3 rex?) :
    (match rex? with
     | none => env.get "REX" = 0 ∧ env.get "REXW" = 0 ∧ env.get "REXR" = 0 ∧
               env.get "REXX" = 0 ∧ env.get "REXB" = 0
     | some (w, r, x, b) =>
       env.get "REX" = 1 ∧ env.get "REXW" = (if w then 1 else 0) ∧
       env.get "REXR" = (if r then 1 else 0) ∧ env.get "REXX" = (if x then 1 else 0) ∧
       env.get "REXB" = (if b then 1 else 0)) := by
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  rcases h with ⟨_, _, _, _, _, _, hrex, hrx⟩
  cases rex? with
  | none =>
    simp only [Option.isSome_none] at hrex
    exact ⟨hrex, hrx.1, hrx.2.1, hrx.2.2.1, hrx.2.2.2⟩
  | some rx =>
    rcases rx with ⟨w, r, x, b⟩
    simp only [Option.isSome_some] at hrex
    exact ⟨hrex, hrx.1, hrx.2.1, hrx.2.2.1, hrx.2.2.2⟩

theorem mkLegacySpine_eosz {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {w : Width} {hF3 rBit : Bool} {rm : Rm} {e8 : Bool}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false)
    (hf64 : d.hasForce64 = false) (hsp : p.spine = mkLegacySpine w hF3 rBit rm e8)
    (hw : w ≠ .W8)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done))) :
    env.get "EOSZ" = widthEosz w := by
  have he := hfin.1.2.2.2.2.2.1 (by simp [hdf, hf64])
  simp only [hnoAdx, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at he
  rw [he, hsp]
  exact expectedEosz_mkLegacySpine w hF3 rBit rm e8 hw

theorem mkLegacySpine_rex_fields {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {w : Width} {hF3 rBit : Bool} {rm : Rm} {e8 : Bool}
    (hfin : FinalEnvAt p d isOne isRel env) (hsp : p.spine = mkLegacySpine w hF3 rBit rm e8) :
    env.get "REXR" = (if rBit then 1 else 0) ∧
    env.get "REXX" = (if (rmRexXB rm).1 then 1 else 0) ∧
    env.get "REXB" = (if (rmRexXB rm).2 then 1 else 0) ∧
    ((w == .W64 || rBit || (rmRexXB rm).1 || (rmRexXB rm).2 || (rmNeed8 w rm || e8)) = true →
      env.get "REX" = 1) := by
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  unfold mkLegacySpine mkRex? at h
  rcases hxb : rmRexXB rm with ⟨x, b⟩
  rw [hxb] at h; dsimp only at h
  rcases h with ⟨_, _, _, _, _, _, hrex, hrx⟩
  by_cases hneed : (w == .W64 || rBit || x || b || (rmNeed8 w rm || e8)) = true
  · simp only [hneed, ↓reduceIte, Option.isSome_some] at hrex hrx
    exact ⟨hrx.2.1, hrx.2.2.1, hrx.2.2.2, fun _ => hrex⟩
  · have hnf : (w == .W64 || rBit || x || b || (rmNeed8 w rm || e8)) = false :=
      Bool.eq_false_iff.mpr hneed
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hrex hrx
    simp only [Bool.or_eq_true, not_or] at hneed
    have hrF : rBit = false := Bool.eq_false_iff.mpr fun hc => hneed.1.1.1.2 hc
    have hxF : x = false := Bool.eq_false_iff.mpr fun hc => hneed.1.1.2 hc
    have hbF : b = false := Bool.eq_false_iff.mpr fun hc => hneed.1.2 hc
    refine ⟨by rw [hrx.2.1, hrF]; rfl, by rw [hrx.2.2.1, hxF]; rfl,
      by rw [hrx.2.2.2, hbF]; rfl, fun hbad => absurd hbad (by simp [hnf])⟩

theorem width_beq_eq (a b : Width) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => absurd h (by decide), fun h => by cases h⟩

theorem width_beq_false_of_ne {a b : Width} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.mpr (mt (width_beq_eq a b).mp h)

theorem width_beq_refl (w : Width) : (w == w) = true := by
  cases w <;> rfl

@[expose] def isMemRm : Rm → Bool
  | .mem _ => true
  | .reg _ => false

theorem vex3_fields_of_final {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {r x b : Bool} {m : BitVec 5} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false)
    (hf64 : d.hasForce64 = false) (hsp : p.spine = .vex3 r x b m w vvvv pp) :
    env.get "EOSZ" = (if w then 3 else 2) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 := by
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  rcases h with ⟨_, _, _, _, _, _, _, hrw, hr, hx, hb, hd3, hd210⟩
  refine ⟨?_, hr, hx, hb, hd3, hd210⟩
  have he := hfin.1.2.2.2.2.2.1 (by simp [hdf, hf64])
  rw [he, hsp, expectedEosz]
  cases w <;> simp [hrw]

theorem rmMatches_of_roleOp {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {w : Width} {rm : RegOrMem w} {pRm : Rm}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {hF3 rBit e8 : Bool} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hsp : p.spine = mkLegacySpine w hF3 rBit pRm e8)
    (hmod : p.modrm? = some (g, pRm))
    (hrm : resolveRm resRip sz rm = .ok pRm)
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
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done))) :
    xedRmMatches rm o env pc sz labels := by
  have hspF := mkLegacySpine_rex_fields hfin hsp
  cases rm with
  | reg r =>
    simp only [resolveRm, bind, Except.bind] at hrm
    cases hr : resolveReg64 r with
    | error _ => rw [hr] at hrm; cases hrm
    | ok r64 =>
      rw [hr] at hrm; simp only [Except.ok.injEq] at hrm; subst hrm
      have hmf := modrm_fields_of_final hfin hmod
      have hrex8 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1 := by
        intro hw hx
        apply hspF.2.2.2
        rcases Bool.or_eq_true _ _ |>.mp hx with hhi | hlo
        · simp [hhi, rmRexXB]
        · simp [hw, width_beq_refl .W8, hlo, rmNeed8]
      have hrexb := hspF.2.2.1
      rw [rmRexXB] at hrexb
      exact roleOp_regB_matches (resolveReg64_spec hr)
        hrexb hmf.2.2 (by simpa [isMemRm] using hrole)
        (fun hw => mkLegacySpine_eosz hfin hdf hf64 hsp hw hnoAdx) hrex8
  | mem a =>
    simp only [resolveRm, bind, Except.bind] at hrm
    cases hma : resolveMemAddr resRip sz a with
    | error _ => rw [hma] at hrm; cases hrm
    | ok ma =>
      rw [hma] at hrm; simp only [Except.ok.injEq] at hrm; subst hrm
      have hrexx := hspF.2.1
      have hrexb := hspF.2.2.1
      rw [rmRexXB] at hrexx hrexb
      obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin hmod hma ⟨hrexx, hrexb⟩
        (fun c d32 _ _ hr => hrip a rfl c d32 hr) (by simpa [isMemRm] using hrole)
      exact ⟨m, hm, hxm, xedMemWidthMatches_of_eosz (hmw ma rfl m hm)
        (fun hw => mkLegacySpine_eosz hfin hdf hf64 hsp hw hnoAdx)⟩

theorem memMatches_of_roleOp {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {a : AddrExpr} {ma : MemAddr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {g : BitVec 3}
    {hF3 rBit e8 : Bool} {w : Width} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hsp : p.spine = mkLegacySpine w hF3 rBit (.mem ma) e8)
    (hmod : p.modrm? = some (g, .mem ma))
    (hma : resolveMemAddr resRip sz a = .ok ma)
    (hrole : RoleOpMatches env .mem o)
    (hmw : ∀ m, o.mem? = some m → o.width = (if w == .W8 then "b" else "v"))
    (hrip : RipResInv resRip pc sz labels)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done))) :
    ∃ m, o.mem? = some m ∧ xedMemMatches a m pc sz labels ∧ xedMemWidthMatches w o env := by
  have hspF := mkLegacySpine_rex_fields hfin hsp
  have hrexx := hspF.2.1
  have hrexb := hspF.2.2.1
  rw [rmRexXB] at hrexx hrexb
  obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin hmod hma ⟨hrexx, hrexb⟩
    (fun c d32 _ _ hr => hrip c d32 hr) hrole
  exact ⟨m, hm, hxm, xedMemWidthMatches_of_eosz (hmw m hm)
    (fun hw => mkLegacySpine_eosz hfin hdf hf64 hsp hw hnoAdx)⟩

theorem regRMatches_of_roleOp {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {w : Width} {r : Reg w} {r64 : Reg64}
    {g : BitVec 3} {pRm : Rm} {hF3 e8 : Bool}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false) (hf64 : d.hasForce64 = false)
    (hsp : p.spine = mkLegacySpine w hF3 (regHi1 r64) pRm e8)
    (hmod : p.modrm? = some (g, pRm)) (hg : g = regLo3 r64) (hr : resolveReg64 r = .ok r64)
    (he8 : w = .W8 → isLow8Rex r64 = true → e8 = true)
    (hrole : RoleOpMatches env (if w == .W8 then .reg8R else .regvR) o)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done))) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  have hspF := mkLegacySpine_rex_fields hfin hsp
  have hmodF := hfin.2.2.2.1
  rw [hmod] at hmodF
  have hreg : env.get "REG" = (regLo3 r64).toNat := by rw [hmodF.2.1, hg]
  have hrex8 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1 := by
    intro hw hx
    apply hspF.2.2.2
    rcases Bool.or_eq_true _ _ |>.mp hx with hhi | hlo
    · simp [hhi]
    · simp [he8 hw hlo]
  cases w with
  | W8 =>
    rw [width_beq_refl] at hrole
    exact roleOp_regR_matches (resolveReg64_spec hr) hspF.1 hreg hrole
      (fun hw => absurd rfl hw) hrex8
  | W16 | W32 | W64 =>
    rw [width_beq_false_of_ne (by decide)] at hrole
    exact roleOp_regR_matches (resolveReg64_spec hr) hspF.1 hreg hrole
      (fun hw => mkLegacySpine_eosz hfin hdf hf64 hsp hw hnoAdx) hrex8

/-! ## 4. Non-Branch `withRipEst` Length Invariance -/

theorem resolveRm_mkLegacySpine_len_eq (w : Width) (hF3 : Bool)
    (r1 r2 : Bool) (rm1 rm2 : Rm) (e1 e2 : Bool)
    (hrex : (w == .W64 || r1 || (rmRexXB rm1).1 || (rmRexXB rm1).2 || (rmNeed8 w rm1 || e1)) =
            (w == .W64 || r2 || (rmRexXB rm2).1 || (rmRexXB rm2).2 || (rmNeed8 w rm2 || e2))) :
    (encodeSpine (mkLegacySpine w hF3 r1 rm1 e1)).length =
    (encodeSpine (mkLegacySpine w hF3 r2 rm2 e2)).length :=
  mkLegacySpine_len_eq w w hF3 hF3 r1 r2 rm1 rm2 e1 e2 hrex rfl rfl

private theorem mkLegacySpine_sameRm_len_eq (w : Width) (hF3 rBit e8 : Bool)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} {i1 i2 : Nat}
    {rm : RegOrMem w} {p1 p2 : Rm}
    (h1 : resolveRm rr1 i1 rm = .ok p1) (h2 : resolveRm rr2 i2 rm = .ok p2) :
    (encodeSpine (mkLegacySpine w hF3 rBit p1 e8)).length =
    (encodeSpine (mkLegacySpine w hF3 rBit p2 e8)).length := by
  have hs := resolveRm_shape_eq h1 h2
  apply resolveRm_mkLegacySpine_len_eq
  rw [hs.1, hs.2.1]

theorem withRipEst_alu_ok {k : AluKind} {w : Width} {dst : Dst w} {src : Operand w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (h : encodeAluOp k w dst src resRip = .ok p) :
    withRipEst (fun rr => do
      let d ← resolveRm rr 0 dst
      match src with
      | .imm c => do let iv ← resolveImmVal w c; .ok (aluImmPacket k w d iv)
      | .regOrMem (.reg sr) => do let rs ← resolveReg64 sr; .ok (aluRegRmPacket k w d rs)
      | .regOrMem (.mem sa) =>
        match d with
        | .mem _ => throw "ALU instruction cannot have two memory operands"
        | .reg rd => do let a ← resolveMemAddr rr 0 sa; .ok (aluMemSrcPacket k w rd a))
      resRip = .ok p := h

theorem alu_body_len_eq (k : AluKind) (w : Width) (dst : Dst w) (src : Operand w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket)
    (h1 : (do
      let d ← resolveRm rr1 0 dst
      match src with
      | .imm c => do let iv ← resolveImmVal w c; .ok (aluImmPacket k w d iv)
      | .regOrMem (.reg sr) => do let rs ← resolveReg64 sr; .ok (aluRegRmPacket k w d rs)
      | .regOrMem (.mem sa) =>
        match d with
        | .mem _ => throw "ALU instruction cannot have two memory operands"
        | .reg rd => do let a ← resolveMemAddr rr1 0 sa; .ok (aluMemSrcPacket k w rd a)) = .ok p1)
    (h2 : (do
      let d ← resolveRm rr2 0 dst
      match src with
      | .imm c => do let iv ← resolveImmVal w c; .ok (aluImmPacket k w d iv)
      | .regOrMem (.reg sr) => do let rs ← resolveReg64 sr; .ok (aluRegRmPacket k w d rs)
      | .regOrMem (.mem sa) =>
        match d with
        | .mem _ => throw "ALU instruction cannot have two memory operands"
        | .reg rd => do let a ← resolveMemAddr rr2 0 sa; .ok (aluMemSrcPacket k w rd a)) = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  dsimp only [bind, Except.bind] at h1 h2
  cases hd1 : resolveRm rr1 0 dst with
  | error _ => rw [hd1] at h1; cases h1
  | ok d1 =>
    cases hd2 : resolveRm rr2 0 dst with
    | error _ => rw [hd2] at h2; cases h2
    | ok d2 =>
      rw [hd1] at h1; rw [hd2] at h2
      obtain ⟨hxb, hn8, _, hrmLen, hrax⟩ := resolveRm_shape_eq hd1 hd2
      cases src with
      | imm c =>
        dsimp only at h1 h2
        cases hiv : resolveImmVal w c with
        | error _ => rw [hiv] at h1; cases h1
        | ok iv =>
          rw [hiv] at h1 h2; simp only [Except.ok.injEq] at h1 h2
          subst h1; subst h2
          unfold aluImmPacket
          by_cases hw8 : w = .W8
          · subst hw8
            rw [hrax]
            cases hb : (d2 == .reg .rax) <;> simp only [↓reduceIte, Bool.false_eq_true]
            · exact encodePacket_shape_len_eq
                (mkLegacySpine_sameRm_len_eq .W8 false false false hd1 hd2)
                rfl rfl (hrmLen _) rfl
            · rfl
          · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
            simp only [hw8f, Bool.false_eq_true, ↓reduceIte]
            by_cases hf : fitsImm8 w iv = true
            · simp only [hf, ↓reduceIte]
              exact encodePacket_shape_len_eq
                (mkLegacySpine_sameRm_len_eq w false false false hd1 hd2)
                rfl rfl (hrmLen _) rfl
            · simp only [hf, Bool.false_eq_true, ↓reduceIte, hrax]
              cases hb : (d2 == .reg .rax) <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                first
                | rfl
                | exact encodePacket_shape_len_eq
                    (mkLegacySpine_sameRm_len_eq w false false false hd1 hd2) rfl rfl (hrmLen _) rfl
      | regOrMem rm =>
        cases rm with
        | reg sr =>
          dsimp only at h1 h2
          cases hrs : resolveReg64 sr with
          | error _ => rw [hrs] at h1; cases h1
          | ok rs =>
            rw [hrs] at h1 h2; simp only [Except.ok.injEq] at h1 h2
            subst h1; subst h2
            exact encodePacket_shape_len_eq
              (mkLegacySpine_sameRm_len_eq w false (regHi1 rs) (w == .W8 && isLow8Rex rs) hd1 hd2)
              rfl rfl (hrmLen _) rfl
        | mem sa =>
          cases dst with
          | mem da =>
            simp only [resolveRm, bind, Except.bind] at hd1
            cases hdm : resolveMemAddr rr1 0 da with
            | error _ => rw [hdm] at hd1; cases hd1
            | ok dma =>
              rw [hdm] at hd1; simp only [Except.ok.injEq] at hd1
              rw [← hd1] at h1; cases h1
          | reg r =>
            simp only [resolveRm, bind, Except.bind] at hd1 hd2
            cases hr : resolveReg64 r with
            | error _ => rw [hr] at hd1; cases hd1
            | ok rd =>
              rw [hr] at hd1 hd2; simp only [Except.ok.injEq] at hd1 hd2
              subst hd1; subst hd2; dsimp only at h1 h2
              cases hm1 : resolveMemAddr rr1 0 sa with
              | error _ => rw [hm1] at h1; cases h1
              | ok a1 =>
                cases hm2 : resolveMemAddr rr2 0 sa with
                | error _ => rw [hm2] at h2; cases h2
                | ok a2 =>
                  rw [hm1] at h1; rw [hm2] at h2; simp only [Except.ok.injEq] at h1 h2
                  subst h1; subst h2
                  have ha := resolveMemAddr_shape_eq hm1 hm2
                  exact encodePacket_shape_len_eq
                    (by
                      apply resolveRm_mkLegacySpine_len_eq
                      rw [rmRexXB, rmRexXB, ha.1]
                      cases w <;> rfl)
                    rfl rfl (ha.2.2 _) rfl

/-! ## 5. Fast `PacketMatchesDesc` Helpers & ALU Soundness -/

private theorem aluImmDesc_props (k : AluKind) (w8 rx mm f8 : Bool) :
    (aluImmDesc k w8 rx mm f8).hasDf64 = false ∧
    (aluImmDesc k w8 rx mm f8).hasForce64 = false ∧
    (aluImmDesc k w8 rx mm f8).key.iclass = (aluInfo k).1 := by
  cases w8 <;> cases rx <;> cases mm <;> cases f8 <;> exact ⟨rfl, rfl, rfl⟩

private theorem aluImmDesc_flags (k : AluKind) (w8 rx mm f8 : Bool) :
    (aluImmDesc k w8 rx mm f8).key.isVex = false ∧
    ((aluImmDesc k w8 rx mm f8).reqNovsr ||
      ((aluImmDesc k w8 rx mm f8).roles.isEmpty &&
        (aluImmDesc k w8 rx mm f8).key.opcodes == [0x90] &&
        (aluImmDesc k w8 rx mm f8).key.iclass == "NOP")) = false ∧
    (aluImmDesc k w8 rx mm f8).key.vexPp = 0 ∧
    (aluImmDesc k w8 rx mm f8).key.reqF3 = false ∧
    (aluImmDesc k w8 rx mm f8).key.req66? = none ∧
    (aluImmDesc k w8 rx mm f8).key.reqRexW? = none := by
  cases w8 <;> cases rx <;> cases mm <;> cases f8 <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem aluImmDesc_roles (k : AluKind) (w8 rx mm f8 : Bool) :
    (aluImmDesc k w8 rx mm f8).roles =
      [if w8 then (if rx then .al else if mm then .mem else .reg8B)
       else if f8 then (if mm then .mem else .regvB)
       else if rx then .orAX else if mm then .mem else .regvB, .imm] := by
  cases w8 <;> cases rx <;> cases mm <;> cases f8 <;> rfl

private theorem aluImmDesc_memWidth (k : AluKind) (w8 f8 : Bool) :
    descExpectedMemWidth (aluImmDesc k w8 false true f8) = (if w8 then "b" else "v") := by
  cases k <;> cases w8 <;> cases f8 <;> decide

private theorem aluRegRmDesc_memWidth (k : AluKind) (w8 isMem : Bool) :
    descExpectedMemWidth (aluRegRmDesc k w8 isMem) = (if w8 then "b" else "v") := by
  cases k <;> cases w8 <;> cases isMem <;> decide

private theorem aluMemSrcDesc_memWidth (k : AluKind) (w8 : Bool) :
    descExpectedMemWidth (aluMemSrcDesc k w8) = (if w8 then "b" else "v") := by
  cases k <;> cases w8 <;> decide

theorem option_elim_const_true {α} (o : Option α) : o.elim true (fun _ => true) = true := by
  cases o <;> rfl

theorem packetMatchesDesc_legacy {p : EncPacket} {isOne isRel : Bool} {d : XedFormDesc}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?)
    (hic : p.iclass = d.key.iclass)
    (hvex : d.key.isVex = false)
    (hnov : (d.reqNovsr ||
      (d.roles.isEmpty && d.key.opcodes == [0x90] && d.key.iclass == "NOP")) = false)
    (hpp : d.key.vexPp = 0)
    (hf3 : d.key.reqF3 = hF3) (hmap : d.mapNo = expectedLegacyMap p.opcodes)
    (h66ok : d.key.req66?.all (· == h66) = true)
    (hwok : rex?.elim (d.key.reqRexW?.all (· == false)) (fun r => d.key.reqRexW?.all (· == r.1)) =
      true)
    (hdf : (d.hasDf64 || d.hasForce64) = false ∨
      (h66 = false ∧ d.key.immShape ≠ .simmz ∧ d.key.immShape ≠ .uimmv))
    (hopc : p.opcodes = d.key.opcodes)
    (hsrm : p.srm?.map Prod.fst = d.key.srmBase?)
    (hmod : (match p.modrm? with
      | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
      | some (reg3, .reg _) =>
        d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
      | some (reg3, .mem _) =>
        d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)) = true)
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
    rcases hdf with hfalse | ⟨hh66, hs1, hs2⟩
    · simp [hfalse]
    · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact Or.inr ⟨⟨by simp [hsp, hh66], hs1⟩, hs2⟩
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
    simp only [Bool.or_eq_false_iff] at hnov
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨hvex, hmap⟩, h66ok⟩, hf3⟩, hpp⟩, ?_⟩, hnov.1⟩
    cases rex? with
    | none => exact hwok
    | some rx =>
      rcases rx with ⟨w, _, _, b⟩
      simp only [Option.elim] at hwok
      simp [hwok, hnov.2]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨by simp [hic], by simp [hopc]⟩, by simp [hsrm]⟩, hmod⟩, hspOk⟩, hdfOk⟩, himm⟩

private theorem expectedEosz_rax (w : Width) (hw : w ≠ .W8) :
    expectedEosz (.legacy (w == .W16) false (mkRex? (w == .W64) false false false false)) =
    widthEosz w := by
  cases w <;> first | exact absurd rfl hw | decide

private theorem expectedLegacyMap_aluImm8Rax (k : AluKind) :
    expectedLegacyMap [UInt8.ofNat ((aluInfo k).2.toNat * 8 + 4)] = 0 := by
  cases k <;> decide

private theorem expectedLegacyMap_aluImmVRax (k : AluKind) :
    expectedLegacyMap [UInt8.ofNat ((aluInfo k).2.toNat * 8 + 5)] = 0 := by
  cases k <;> decide

private theorem expectedLegacyMap_aluRegRm (k : AluKind) (w8 : Bool) :
    expectedLegacyMap [UInt8.ofNat (if w8 then (aluInfo k).2.toNat * 8
      else (aluInfo k).2.toNat * 8 + 1)] = 0 := by
  cases k <;> cases w8 <;> decide

private theorem expectedLegacyMap_aluMemSrc (k : AluKind) (w8 : Bool) :
    expectedLegacyMap [UInt8.ofNat (if w8 then (aluInfo k).2.toNat * 8 + 2
      else (aluInfo k).2.toNat * 8 + 3)] = 0 := by
  cases k <;> cases w8 <;> decide

theorem expectedLegacyMap_singleton (b : UInt8) (hb : b ≠ 0x0F) :
    expectedLegacyMap [b] = 0 := by
  simp only [expectedLegacyMap]
  split
  · exact absurd (List.cons.inj ‹_›).1 hb
  · exact absurd (List.cons.inj ‹_›).1 hb
  · exact absurd (List.cons.inj ‹_›).1 hb
  · rfl

theorem mkImmWidth_eq_u8 {w : Width} {iv : BitVec 32} (hw : w = .W8) :
    mkImmWidth w iv = .u8 (iv.truncate 8) := by subst hw; rfl

theorem mkImmWidth_eq_u16 {w : Width} {iv : BitVec 32} (hw : w = .W16) :
    mkImmWidth w iv = .u16 (iv.truncate 16) := by subst hw; rfl

theorem mkImmWidth_eq_u32 {w : Width} {iv : BitVec 32} (hw : w = .W32 ∨ w = .W64) :
    mkImmWidth w iv = .u32 iv := by rcases hw with rfl | rfl <;> rfl

private theorem isOpcodeHeadByte_aluRegRm (k : AluKind) (w8 : Bool) :
    let b := UInt8.ofNat (if w8 then (aluInfo k).2.toNat * 8 else (aluInfo k).2.toNat * 8 + 1)
    isOpcodeHeadByte b = true ∧ b ≠ 0x0F := by
  cases k <;> cases w8 <;> decide

private theorem isOpcodeHeadByte_aluMemSrc (k : AluKind) (w8 : Bool) :
    let b := UInt8.ofNat (if w8 then (aluInfo k).2.toNat * 8 + 2 else (aluInfo k).2.toNat * 8 + 3)
    isOpcodeHeadByte b = true ∧ b ≠ 0x0F := by
  cases k <;> cases w8 <;> decide

private theorem aluImmPacket_len (k : AluKind) (w : Width) (pRm : Rm) (iv : BitVec 32) :
    1 ≤ (encodePacket (aluImmPacket k w pRm iv)).length ∧
    (encodePacket (aluImmPacket k w pRm iv)).length ≤ 15 := by
  have h0 : (encodeSpine (.legacy false false none)).length = 0 := rfl
  have h1 : (encodeSpine (mkLegacySpine w false false pRm false)).length ≤ 2 :=
    encodeSpine_legacy_length_le_2 (by cases (w == .W16) <;> decide)
  have h1_8 : (encodeSpine (mkLegacySpine .W8 false false pRm false)).length ≤ 2 :=
    encodeSpine_legacy_length_le_2 (by decide)
  have h2 : (encodeSpine
      (.legacy (w == .W16) false (mkRex? (w == .W64) false false false false))).length ≤ 2 :=
    encodeSpine_legacy_length_le_2 (by cases (w == .W16) <;> decide)
  unfold aluImmPacket
  cases (w == .W8) <;> cases fitsImm8 w iv <;> cases (pRm == .reg .rax) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    refine encodePacket_len_bounds (by simp)
      (by simp only [List.length_singleton, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, h0]; omega)
      (by cases w <;> simp [mkImmWidth, encodeImm, u16LE, u32LE])
      (fun hm => ?_)
  all_goals
    have hm' := encodeRm_length_le_6 (aluInfo k).2 pRm
    cases w <;> simp only [mkImmWidth, encodeImm, u16LE, u32LE, List.length_nil,
      List.length_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, h0]
      at h1 h1_8 h2 hm' ⊢ <;>
      omega

private theorem aluImmPacket_valid (k : AluKind) (w : Width) (pRm : Rm) (iv : BitVec 32)
    (hvd : validRm pRm = true) :
    validPacket (aluImmPacket k w pRm iv) = true := by
  have hlen := aluImmPacket_len k w pRm iv
  unfold aluImmPacket at hlen ⊢
  by_cases hw8 : w = .W8
  · subst hw8
    by_cases hr : pRm = .reg .rax
    · subst hr
      simp only [width_beq_refl .W8, ↓reduceIte, beq_self_eq_true] at hlen ⊢
      exact validPacket_legacy_std ⟨false, false, none, rfl⟩
        (fun b0 br h0 => by
          cases h0
          exact ⟨by cases k <;> decide, fun hc => by cases k <;> cases hc⟩)
        (fun h0 => by cases h0) (fun _ _ _ hs => by cases hs) (fun _ _ hm => by cases hm) hlen
    · have hrf : (pRm == .reg .rax) = false := beq_false_of_ne hr
      simp only [width_beq_refl .W8, ↓reduceIte, hrf, Bool.false_eq_true] at hlen ⊢
      exact validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by cases h0; exact ⟨by decide, fun hc => by cases hc⟩)
        (fun h0 => by cases h0) (fun _ _ _ hs => by cases hs)
        (fun g rm hm => by cases hm; exact hvd) hlen
  · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
    by_cases hf : fitsImm8 w iv = true
    · simp only [hw8f, Bool.false_eq_true, ↓reduceIte, hf] at hlen ⊢
      exact validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun b0 br h0 => by cases h0; exact ⟨by decide, fun hc => by cases hc⟩)
        (fun h0 => by cases h0) (fun _ _ _ hs => by cases hs)
        (fun g rm hm => by cases hm; exact hvd) hlen
    · have hff : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hf
      by_cases hr : pRm = .reg .rax
      · subst hr
        simp only [hw8f, Bool.false_eq_true, ↓reduceIte, hff, beq_self_eq_true] at hlen ⊢
        exact validPacket_legacy_std ⟨_, _, _, rfl⟩
          (fun b0 br h0 => by
            cases h0
            exact ⟨by cases k <;> decide, fun hc => by cases k <;> cases hc⟩)
          (fun h0 => by cases h0) (fun _ _ _ hs => by cases hs) (fun _ _ hm => by cases hm) hlen
      · have hrf : (pRm == .reg .rax) = false := beq_false_of_ne hr
        simp only [hw8f, Bool.false_eq_true, ↓reduceIte, hff, hrf, Bool.false_eq_true] at hlen ⊢
        exact validPacket_legacy_std ⟨_, _, _, rfl⟩
          (fun b0 br h0 => by cases h0; exact ⟨by decide, fun hc => by cases hc⟩)
          (fun h0 => by cases h0) (fun _ _ _ hs => by cases hs)
          (fun g rm hm => by cases hm; exact hvd) hlen

private theorem aluImmPacket_iclass (k : AluKind) (w : Width) (pRm : Rm) (iv : BitVec 32) :
    (aluImmPacket k w pRm iv).iclass = (aluInfo k).1 := by
  unfold aluImmPacket
  cases (w == .W8) <;> cases fitsImm8 w iv <;> cases (pRm == .reg .rax) <;> rfl

private theorem encodeAluOp_imm_sound {k : AluKind} {w : Width} {dst : Dst w} {c : ConstExpr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {pc : Int64}
    {labels : Kraken.Label → Int64} {pRm : Rm} {iv : BitVec 32} (tail : List UInt8)
    (hd : resolveRm (fun _ disp => resRip (encodePacket (aluImmPacket k w pRm iv)).length disp)
      0 dst = .ok pRm)
    (hvd : validRm pRm = true) (hiv : resolveImmVal w c = .ok iv)
    (hrip : RipResInv resRip pc (encodePacket (aluImmPacket k w pRm iv)).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket (aluImmPacket k w pRm iv) ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      x.len = (encodePacket (aluImmPacket k w pRm iv)).length ∧
      x.iclass = (aluInfo k).1 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches dst o0 x.env pc (encodePacket (aluImmPacket k w pRm iv)).length labels ∧
        xedOpdMatches (.imm c : Operand w) o1 x.env pc
          (encodePacket (aluImmPacket k w pRm iv)).length labels := by
        let d := aluImmDesc k (w == .W8) (pRm == .reg .rax) (isMemRm pRm) (fitsImm8 w iv)
        have hhas : hasFormSpec d = true := hasFormSpec_aluImm k _ _ _ _
        have hval : validPacket (aluImmPacket k w pRm iv) = true :=
          aluImmPacket_valid k w pRm iv hvd
        have hdProps :=
          aluImmDesc_props k (w == .W8) (pRm == .reg .rax) (isMemRm pRm) (fitsImm8 w iv)
        have hdFlags :=
          aluImmDesc_flags k (w == .W8) (pRm == .reg .rax) (isMemRm pRm) (fitsImm8 w iv)
        have hdRoles :=
          aluImmDesc_roles k (w == .W8) (pRm == .reg .rax) (isMemRm pRm) (fitsImm8 w iv)
        have hmat : PacketMatchesDesc (aluImmPacket k w pRm iv) false false d = true := by
          by_cases hw8 : w = .W8
          · subst hw8
            by_cases hr : pRm = .reg .rax
            · subst hr
              have hsp' : (aluImmPacket k .W8 (.reg .rax) iv).spine = .legacy false false none := by
                simp [aluImmPacket, width_beq_refl .W8]
              apply packetMatchesDesc_legacy hsp'
                ((aluImmPacket_iclass ..).trans hdProps.2.2.symm)
                hdFlags.1 hdFlags.2.1 hdFlags.2.2.1 hdFlags.2.2.2.1
                (by simpa [d, aluImmDesc, aluImmPacket, width_beq_refl .W8] using
                  (expectedLegacyMap_aluImm8Rax k).symm)
                (by rw [hdFlags.2.2.2.2.1]; rfl)
                (by rw [hdFlags.2.2.2.2.2]; exact option_elim_const_true _)
                (Or.inl (by rw [hdProps.1, hdProps.2.1]; rfl))
                (by simp [aluImmDesc, aluImmPacket, width_beq_refl .W8])
              · simp [aluImmDesc, aluImmPacket, width_beq_refl .W8]
              · simp [aluImmDesc, aluImmPacket, width_beq_refl .W8]
              · cases k <;> simp [aluImmDesc, aluImmPacket, width_beq_refl .W8]
            · have hrf : (pRm == .reg .rax) = false := beq_false_of_ne hr
              have hsp' : (aluImmPacket k .W8 pRm iv).spine =
                  .legacy false false (mkRex? false false (rmRexXB pRm).1 (rmRexXB pRm).2
                    (rmNeed8 .W8 pRm)) := by
                simp [aluImmPacket, width_beq_refl .W8, hrf, mkLegacySpine,
                  width_beq_false_of_ne (by decide : Width.W8 ≠ .W16),
                  width_beq_false_of_ne (by decide : Width.W8 ≠ .W64)]
              apply packetMatchesDesc_legacy hsp'
                ((aluImmPacket_iclass ..).trans hdProps.2.2.symm)
                hdFlags.1 hdFlags.2.1 hdFlags.2.2.1 hdFlags.2.2.2.1
                (by simp [aluImmDesc, aluImmPacket, width_beq_refl .W8, hrf]; rfl)
                (by rw [hdFlags.2.2.2.2.1]; rfl)
                (by rw [hdFlags.2.2.2.2.2]; exact option_elim_const_true _)
                (Or.inl (by rw [hdProps.1, hdProps.2.1]; rfl))
                (by simp [aluImmPacket, width_beq_refl .W8, hrf, aluImmDesc])
              · simp [aluImmPacket, width_beq_refl .W8, hrf, aluImmDesc]
              · cases pRm <;> simp [aluImmPacket, aluImmDesc, width_beq_refl .W8, hrf, isMemRm]
              · cases k <;> simp [aluImmDesc, aluImmPacket, width_beq_refl .W8, hrf]
          · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
            have hEosz : expectedEosz (mkLegacySpine w false false pRm false) = widthEosz w :=
              expectedEosz_mkLegacySpine w false false pRm false hw8
            by_cases hf : fitsImm8 w iv = true
            · have hsp' : (aluImmPacket k w pRm iv).spine =
                  .legacy (w == .W16) false (mkRex? (w == .W64) false (rmRexXB pRm).1
                    (rmRexXB pRm).2 (rmNeed8 w pRm)) := by
                simp [aluImmPacket, hw8f, hf, mkLegacySpine]
              apply packetMatchesDesc_legacy hsp'
                ((aluImmPacket_iclass ..).trans hdProps.2.2.symm)
                hdFlags.1 hdFlags.2.1 hdFlags.2.2.1 hdFlags.2.2.2.1
                (by simp [aluImmDesc, hw8f, hf, aluImmPacket]; rfl)
                (by rw [hdFlags.2.2.2.2.1]; rfl)
                (by rw [hdFlags.2.2.2.2.2]; exact option_elim_const_true _)
                (Or.inl (by rw [hdProps.1, hdProps.2.1]; rfl))
                (by simp [aluImmPacket, hw8f, hf, aluImmDesc])
              · simp [aluImmPacket, hw8f, hf, aluImmDesc]
              · cases pRm <;> simp [aluImmPacket, aluImmDesc, hw8f, hf, isMemRm]
              · simp [aluImmDesc, aluImmPacket, hw8f, hf]
            · have hff : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hf
              by_cases hr : pRm = .reg .rax
              · subst hr
                have heoszRax : expectedEosz (.legacy (w == .W16) false
                    (mkRex? (w == .W64) false false false false)) = widthEosz w :=
                  expectedEosz_rax w hw8
                have hsp' : (aluImmPacket k w (.reg .rax) iv).spine =
                    .legacy (w == .W16) false (mkRex? (w == .W64) false false false false) := by
                  simp [aluImmPacket, hw8f, hff]
                apply packetMatchesDesc_legacy hsp'
                  ((aluImmPacket_iclass ..).trans hdProps.2.2.symm)
                  hdFlags.1 hdFlags.2.1 hdFlags.2.2.1 hdFlags.2.2.2.1
                  (by simpa [d, aluImmDesc, aluImmPacket, hw8f, hff] using
                    (expectedLegacyMap_aluImmVRax k).symm)
                  (by rw [hdFlags.2.2.2.2.1]; rfl)
                  (by rw [hdFlags.2.2.2.2.2]; exact option_elim_const_true _)
                  (Or.inl (by rw [hdProps.1, hdProps.2.1]; rfl))
                  (by simp [aluImmPacket, hw8f, hff, aluImmDesc])
                · simp [aluImmPacket, hw8f, hff, aluImmDesc]
                · simp [aluImmPacket, hw8f, hff, aluImmDesc]
                · simp only [aluImmDesc, aluImmPacket, hw8f, hff, beq_self_eq_true, ↓reduceIte,
                    Bool.false_eq_true, heoszRax]
                  cases w with
                  | W8 => exact absurd rfl hw8
                  | W16 => simp [mkImmWidth, widthEosz]
                  | W32 | W64 => simp [mkImmWidth, widthEosz]
              · have hrf : (pRm == .reg .rax) = false := beq_false_of_ne hr
                have hsp' : (aluImmPacket k w pRm iv).spine =
                    .legacy (w == .W16) false (mkRex? (w == .W64) false (rmRexXB pRm).1
                      (rmRexXB pRm).2 (rmNeed8 w pRm)) := by
                  simp [aluImmPacket, hw8f, hff, hrf, mkLegacySpine]
                apply packetMatchesDesc_legacy hsp'
                  ((aluImmPacket_iclass ..).trans hdProps.2.2.symm)
                  hdFlags.1 hdFlags.2.1 hdFlags.2.2.1 hdFlags.2.2.2.1
                  (by simp [aluImmDesc, hw8f, hff, hrf, aluImmPacket]; rfl)
                  (by rw [hdFlags.2.2.2.2.1]; rfl)
                  (by rw [hdFlags.2.2.2.2.2]; exact option_elim_const_true _)
                  (Or.inl (by rw [hdProps.1, hdProps.2.1]; rfl))
                  (by simp [aluImmPacket, hw8f, hff, hrf, aluImmDesc])
                · simp [aluImmPacket, hw8f, hff, hrf, aluImmDesc]
                · cases pRm <;> simp [aluImmPacket, aluImmDesc, hw8f, hff, hrf, isMemRm]
                · simp only [aluImmDesc, aluImmPacket, hw8f, hff, hrf, ↓reduceIte,
                    Bool.false_eq_true, hEosz]
                  cases w with
                  | W8 => exact absurd rfl hw8
                  | W16 => simp [mkImmWidth, widthEosz]
                  | W32 | W64 => simp [mkImmWidth, widthEosz]
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail hhas hval hmat (fun hbad => by cases hbad)
        rw [hdRoles] at hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles
        have hpre := prefix_fields_of_final hfin
        have hoszRep : env₂.get "OSZ" = (if w == .W16 then 1 else 0) ∧ env₂.get "REP" = 0 := by
          by_cases hw8 : w = .W8
          · subst hw8
            by_cases hr : pRm = .reg .rax
            · have hrt : (pRm == .reg .rax) = true := by rw [hr]; simp
              have hsp0 : (aluImmPacket k .W8 pRm iv).spine = .legacy false false none := by
                simp [aluImmPacket, width_beq_refl .W8, hrt]
              exact hpre.2.2.2.1 _ _ _ hsp0
            · have hrf : (pRm == .reg .rax) = false := beq_false_of_ne hr
              have hsp0 : (aluImmPacket k .W8 pRm iv).spine =
                  .legacy (Width.W8 == .W16) false (mkRex? (Width.W8 == .W64) false (rmRexXB pRm).1
                    (rmRexXB pRm).2 (rmNeed8 .W8 pRm || false)) := by
                simp [aluImmPacket, width_beq_refl .W8, hrf, mkLegacySpine]
              simpa using hpre.2.2.2.1 _ _ _ hsp0
          · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
            by_cases hf : fitsImm8 w iv = true
            · have hsp0 : (aluImmPacket k w pRm iv).spine =
                  .legacy (w == .W16) false (mkRex? (w == .W64) false (rmRexXB pRm).1
                    (rmRexXB pRm).2 (rmNeed8 w pRm || false)) := by
                simp [aluImmPacket, hw8f, hf, mkLegacySpine]
              exact hpre.2.2.2.1 _ _ _ hsp0
            · have hff : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hf
              by_cases hr : pRm = .reg .rax
              · have hrt : (pRm == .reg .rax) = true := by rw [hr]; simp
                have hsp0 : (aluImmPacket k w pRm iv).spine =
                    .legacy (w == .W16) false (mkRex? (w == .W64) false false false false) := by
                  simp [aluImmPacket, hw8f, hff, hrt]
                exact hpre.2.2.2.1 _ _ _ hsp0
              · have hrf : (pRm == .reg .rax) = false := beq_false_of_ne hr
                have hsp0 : (aluImmPacket k w pRm iv).spine =
                    .legacy (w == .W16) false (mkRex? (w == .W64) false (rmRexXB pRm).1
                      (rmRexXB pRm).2 (rmNeed8 w pRm || false)) := by
                  simp [aluImmPacket, hw8f, hff, hrf, mkLegacySpine]
                exact hpre.2.2.2.1 _ _ _ hsp0
        have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
            o0.width = (if w == .W8 then "b" else "v") := by
          intro ma hma m hm
          have hrf : (pRm == .reg .rax) = false :=
            beq_false_of_ne (fun hbad => by rw [hma] at hbad; cases hbad)
          have himt : isMemRm pRm = true := by rw [hma]; rfl
          have hd' : d = aluImmDesc k (w == .W8) false true (fitsImm8 w iv) := by
            simp [d, hrf, himt]
          exact (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
            (by rw [hd']; exact aluImmDesc_memWidth k (w == .W8) (fitsImm8 w iv))
        have hrmM : xedRmMatches dst o0 env₂ pc
            (encodePacket (aluImmPacket k w pRm iv)).length labels := by
          by_cases hr : pRm = .reg .rax
          · cases dst with
            | mem ma0 =>
              simp only [resolveRm, bind, Except.bind] at hd
              cases hm0 : resolveMemAddr _ 0 ma0 <;> rw [hm0] at hd <;> simp_all
            | reg dr =>
              have hdReg := hd
              simp only [resolveRm, bind, Except.bind] at hdReg
              cases hdr : resolveReg64 dr with
              | error _ => rw [hdr] at hdReg; cases hdReg
              | ok rd =>
                rw [hdr] at hdReg; simp only [Except.ok.injEq] at hdReg
                have hdrEq : rd = .rax := by
                  have := hdReg.trans hr; cases this; rfl
                subst hdrEq
                have hrt : (pRm == .reg .rax) = true := by rw [hr]; simp
                by_cases hw8 : w = .W8
                · subst hw8
                  have hrole0 : RoleOpMatches env₂ .al o0 := by
                    simpa [width_beq_refl .W8, hrt] using ho0
                  exact roleOp_reg_fixedW_matches (role := .al) (resolveReg64_spec hdr)
                    ⟨rfl, rfl, hrole0⟩
                · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
                  by_cases hf : fitsImm8 w iv = true
                  · have hrole0 : RoleOpMatches env₂ .regvB o0 := by
                      simpa [hw8f, hf, hr, isMemRm] using ho0
                    have hsp2 : (aluImmPacket k w pRm iv).spine =
                        mkLegacySpine w false false pRm false := by
                      simp [aluImmPacket, hw8f, hf]
                    have hmod2 : (aluImmPacket k w pRm iv).modrm? = some ((aluInfo k).2, pRm) := by
                      simp [aluImmPacket, hw8f, hf]
                    exact rmMatches_of_roleOp hfin hdProps.1 hdProps.2.1 hsp2 hmod2 hd
                      (by simpa [isMemRm, hr, hw8f] using hrole0) hmw0 (fun _ _ => hrip)
                  · have hff : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hf
                    have hrole0 : RoleOpMatches env₂ .orAX o0 := by
                      simpa [hw8f, hff, hrt] using ho0
                    have heosz : env₂.get "EOSZ" = widthEosz w := by
                      have he := hfin.1.2.2.2.2.2.1 (by rw [hdProps.1, hdProps.2.1]; rfl)
                      have hnadx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false := by
                        simp +zetaDelta
                      rw [he]
                      simp only [hnadx, aluImmPacket, hw8f, hff, hrt, Bool.false_and,
                        ↓reduceIte, Bool.false_eq_true]
                      exact expectedEosz_rax w hw8
                    exact roleOp_reg_fixedW_matches (role := .orAX) (resolveReg64_spec hdr)
                      ⟨rfl, hrole0, heosz⟩
          · have hrf : (pRm == .reg .rax) = false := beq_false_of_ne hr
            have hrole0 : RoleOpMatches env₂
                (if isMemRm pRm then .mem else if w == .W8 then .reg8B else .regvB)
                o0 := by
              by_cases hw8 : w = .W8
              · subst hw8; cases pRm <;> simpa [width_beq_refl .W8, hrf, isMemRm] using ho0
              · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
                by_cases hf : fitsImm8 w iv = true <;> cases pRm <;>
                  simpa [hrf, hw8f, hf, isMemRm] using ho0
            have hspEq :
                (aluImmPacket k w pRm iv).spine = mkLegacySpine w false false pRm false := by
              by_cases hw8 : w = .W8
              · subst hw8; simp [aluImmPacket, width_beq_refl .W8, hrf]
              · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
                by_cases hf : fitsImm8 w iv = true
                · simp [aluImmPacket, hw8f, hf]
                · have hff : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hf
                  simp [aluImmPacket, hw8f, hff, hrf]
            have hmodEq : (aluImmPacket k w pRm iv).modrm? = some ((aluInfo k).2, pRm) := by
              by_cases hw8 : w = .W8
              · subst hw8; simp [aluImmPacket, width_beq_refl .W8, hrf]
              · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
                by_cases hf : fitsImm8 w iv = true
                · simp [aluImmPacket, hw8f, hf]
                · have hff : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hf
                  simp [aluImmPacket, hw8f, hff, hrf]
            exact rmMatches_of_roleOp hfin hdProps.1 hdProps.2.1
              hspEq hmodEq hd hrole0 hmw0 (fun _ _ => hrip)
        rcases ho1 with ⟨ivVal, hivEq, huimm⟩
        have himmEnv := hfin.2.2.2.2.2
        have hopdM : xedOpdMatches (.imm c : Operand w) o1 env₂
            pc (encodePacket (aluImmPacket k w pRm iv)).length labels := by
          refine ⟨ivVal, hivEq, ?_⟩
          by_cases hw8 : w = .W8
          · subst hw8
            have he2 : (aluImmPacket k .W8 pRm iv).imm = .u8 (iv.truncate 8) := by
              by_cases hr : (pRm == .reg .rax) <;> simp [aluImmPacket, width_beq_refl .W8, hr]
            simp only [ImmEnvAt, he2] at himmEnv
            rw [huimm, himmEnv.1, himmEnv.2]
            simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
          · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
            by_cases hf : fitsImm8 w iv = true
            · have he2 : (aluImmPacket k w pRm iv).imm = .u8 (iv.truncate 8) := by
                simp [aluImmPacket, hw8f, hf]
              simp only [ImmEnvAt, he2] at himmEnv
              rw [huimm, himmEnv.1, himmEnv.2]
              exact fitsImm8_xedImmMatches hiv hf
            · have hff : fitsImm8 w iv = false := Bool.eq_false_iff.mpr hf
              have he2 : (aluImmPacket k w pRm iv).imm = mkImmWidth w iv := by
                by_cases hr : (pRm == .reg .rax) <;> simp [aluImmPacket, hw8f, hff, hr]
              simp only [ImmEnvAt] at himmEnv
              rw [he2] at himmEnv
              cases w with
              | W8 => exact absurd rfl hw8
              | W16 =>
                simp only [mkImmWidth] at himmEnv
                rw [huimm, himmEnv.1, himmEnv.2]
                simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
              | W32 =>
                simp only [mkImmWidth] at himmEnv
                rw [huimm, himmEnv.1, himmEnv.2]
                simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
              | W64 =>
                simp only [mkImmWidth] at himmEnv
                rw [huimm, himmEnv.1, himmEnv.2]
                simpa [mkImmWidth] using mkImmWidth_xedImmMatches hiv
        exact ⟨_, hxd, rfl, hdProps.2.2, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
          o0, o1, hopsEq, hrmM, hopdM⟩

theorem encodeAluOp_sound {k : AluKind} {w : Width} {dst : Dst w} {src : Operand w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeAluOp k w dst src resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      x.len = (encodePacket p).length ∧
      x.iclass = (aluInfo k).1 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if w == .W16 then 1 else 0) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        xedRmMatches dst o0 x.env pc (encodePacket p).length labels ∧
        xedOpdMatches src o1 x.env pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (alu_body_len_eq k w dst src)
  dsimp only [bind, Except.bind] at hk
  cases hd : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 dst with
  | error _ => rw [hd] at hk; cases hk
  | ok pRm =>
    rw [hd] at hk; dsimp only at hk
    have hvd := validRm_of_resolveRm hd
    cases src with
    | imm c =>
      dsimp only at hk
      cases hiv : resolveImmVal w c with
      | error _ => rw [hiv] at hk; cases hk
      | ok iv =>
        rw [hiv] at hk; simp only [Except.ok.injEq] at hk
        subst hk
        exact encodeAluOp_imm_sound tail hd hvd hiv hrip
    | regOrMem rm =>
      cases rm with
      | reg sr =>
        dsimp only at hk
        cases hrs : resolveReg64 sr with
        | error _ => rw [hrs] at hk; cases hk
        | ok rs =>
          rw [hrs] at hk; simp only [Except.ok.injEq] at hk
          subst hk
          let isMem := isMemRm pRm
          let d := aluRegRmDesc k (w == .W8) isMem
          have hhas : hasFormSpec d = true := hasFormSpec_aluRegRm k _ _
          have hlen : 1 ≤ (encodePacket (aluRegRmPacket k w pRm rs)).length ∧
              (encodePacket (aluRegRmPacket k w pRm rs)).length ≤ 15 :=
            encodePacket_len_bounds_legacy_2 rfl (by simp [aluRegRmPacket])
              (by simp [aluRegRmPacket]) (fun _ h => by cases h)
          have hval : validPacket (aluRegRmPacket k w pRm rs) = true :=
            let hb := isOpcodeHeadByte_aluRegRm k (w == .W8)
            validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl hb.1 hb.2 hvd hlen
          have hmat : PacketMatchesDesc (aluRegRmPacket k w pRm rs) false false d = true := by
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
            · simpa [d, aluRegRmDesc, aluRegRmPacket] using
                (expectedLegacyMap_aluRegRm k (w == .W8)).symm
            · rfl
            · simp [d, aluRegRmDesc]; exact option_elim_const_true _
            · exact Or.inl rfl
            · rfl
            · rfl
            · cases pRm <;> simp [aluRegRmPacket, d, aluRegRmDesc, isMem, isMemRm]
            · rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail hhas hval hmat (fun hbad => by cases hbad)
          have hroles2 : collectOpRoles form.operands =
              some [if isMem then .mem else if w == .W8 then .reg8B else .regvB,
                if w == .W8 then .reg8R else .regvR] := by
            simpa [d, aluRegRmDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          have hpre := prefix_fields_of_final hfin
          have hoszRep := hpre.2.2.2.1 _ _ _ rfl
          have hmw0 : ∀ ma, pRm = .mem ma → ∀ m, o0.mem? = some m →
              o0.width = (if w == .W8 then "b" else "v") :=
            fun _ _ m hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (aluRegRmDesc_memWidth ..)
          have hrmM : xedRmMatches dst o0 env₂ pc
              (encodePacket (aluRegRmPacket k w pRm rs)).length labels :=
            rmMatches_of_roleOp hfin rfl rfl rfl rfl hd ho0 hmw0 (fun _ _ => hrip)
          have hregM : ∃ nm, o1.reg? = some nm ∧ xedRegMatches sr nm :=
            regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrs
              (fun hw hlo => by simp [hw, width_beq_refl .W8, hlo]) ho1
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, hopsEq, hrmM, hregM⟩
      | mem sa =>
        cases dst with
        | mem ma0 =>
          simp only [resolveRm, bind, Except.bind] at hd
          cases hm : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 ma0 with
          | error _ => rw [hm] at hd; cases hd
          | ok _ => rw [hm] at hd; simp only [Except.ok.injEq] at hd; rw [← hd] at hk; cases hk
        | reg r =>
          simp only [resolveRm, bind, Except.bind] at hd
          cases hr : resolveReg64 r with
          | error _ => rw [hr] at hd; cases hd
          | ok rd =>
            rw [hr] at hd; simp only [Except.ok.injEq] at hd; subst hd; dsimp only at hk
            cases hma : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 sa with
            | error _ => rw [hma] at hk; cases hk
            | ok ma =>
              rw [hma] at hk; simp only [Except.ok.injEq] at hk; subst hk
              let d := aluMemSrcDesc k (w == .W8)
              have hhas : hasFormSpec d = true := hasFormSpec_aluMemSrc k _
              have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr hma
              have hlen : 1 ≤ (encodePacket (aluMemSrcPacket k w rd ma)).length ∧
                  (encodePacket (aluMemSrcPacket k w rd ma)).length ≤ 15 :=
                encodePacket_len_bounds_legacy_2 rfl (by simp [aluMemSrcPacket])
                  (by simp [aluMemSrcPacket]) (fun _ h => by cases h)
              have hval : validPacket (aluMemSrcPacket k w rd ma) = true :=
                let hb := isOpcodeHeadByte_aluMemSrc k (w == .W8)
                validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl hb.1 hb.2 hva hlen
              have hmat : PacketMatchesDesc (aluMemSrcPacket k w rd ma) false false d = true := by
                apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl
                · simpa [d, aluMemSrcDesc, aluMemSrcPacket] using
                    (expectedLegacyMap_aluMemSrc k (w == .W8)).symm
                · rfl
                · simp [d, aluMemSrcDesc]; exact option_elim_const_true _
                · exact Or.inl rfl
                · rfl
                · rfl
                · simp [aluMemSrcPacket, d, aluMemSrcDesc]
                · rfl
              obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
                encodePacket_decodes_of_desc_w tail hhas hval hmat (fun hbad => by cases hbad)
              have hroles2 : collectOpRoles form.operands =
                  some [if w == .W8 then .reg8R else .regvR, .mem] := by
                simpa [d, aluMemSrcDesc] using hroles
              obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
              have hpre := prefix_fields_of_final hfin
              have hoszRep := hpre.2.2.2.1 _ _ _ rfl
              have hmw1 : ∀ m, o1.mem? = some m → o1.width = (if w == .W8 then "b" else "v") :=
                fun m hm =>
                  (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
                    (aluMemSrcDesc_memWidth ..)
              have ho0M : xedRmMatches (.reg r) o0 env₂ pc
                  (encodePacket (aluMemSrcPacket k w rd ma)).length labels :=
                regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hr
                  (fun hw hlo => by simp [hw, width_beq_refl .W8, hlo]) ho0
              have ho1M : xedOpdMatches (.regOrMem (.mem sa) : Operand w) o1 env₂
                  pc (encodePacket (aluMemSrcPacket k w rd ma)).length labels :=
                memMatches_of_roleOp hfin rfl rfl rfl rfl hma ho1 hmw1 hrip
              exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
                o0, o1, hopsEq, ho0M, ho1M⟩

/-! ## Shared Packet & `mkRex?` Helpers -/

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
  refine ⟨⟨⟨⟨by decide, ?_, ?_⟩, by simp⟩, ?_, ?_⟩, hlen⟩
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
    (hrole : RoleOpMatches env (if w == .W8 then .reg8SB else .regvSB) o)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done))) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  have hrex := rexr_of_legacy_mkRex hfin hsp
  have hsrmF := hfin.2.2.1
  rw [hsrm] at hsrmF
  have heosz : w ≠ .W8 → env.get "EOSZ" = widthEosz w := by
    intro hw
    have he := hfin.1.2.2.2.2.2.1 (by simp [hdf, hf64])
    simp only [hnoAdx, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at he
    rw [he, hsp]
    exact expectedEosz_mkRex w hF3 rBit xBit (regHi1 r64) (rmNeed8 w (.reg r64) || e8) hw
  have hrex1 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1 := by
    intro hw hx
    apply rex_eq_1_of_mkRex hfin hsp
    rcases Bool.or_eq_true _ _ |>.mp hx with hhi | hlo
    · simp [hhi]
    · simp [rmNeed8, hw, width_beq_refl .W8, hlo]
  exact roleOp_regSB_matches (resolveReg64_spec hr) hrex.2.2 hsrmF hrole heosz hrex1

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

end LeanQbe.T.Amd64.AsmV2
