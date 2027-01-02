module

public import LeanQbe.T.Amd64.AsmV2.InstrSound
import LeanQbe.T.Logic.PeelTactics

/-!
# Per-Family Instruction Encoding Soundness, Part 3 (`InstrSound3`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. Kernel-checked `hasFormSpec = true` proofs for `MOV` and `MOVSX`/`MOVSXD`.
2. `XedKrakenDecodeRel` soundness for `encodeMovOp` and `encodeMovsxOp`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64


/-! ## 1. Descriptors & `hasFormSpec` Membership (`MOV`/`MOVSX`/`MOVSXD`) -/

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

@[simp] theorem movsxDesc_iclass_ne_adx (ws : Width) (w64 m : Bool) :
    ((movsxDesc ws w64 m).key.iclass == "ADCX") = false ∧
    ((movsxDesc ws w64 m).key.iclass == "ADOX") = false ∧
    rolesHasVec (movsxDesc ws w64 m).roles = false := by
  cases ws <;> cases w64 <;> cases m <;> decide

@[simp] theorem movRmImmDesc_roles_hasVec (w8 m : Bool) :
    rolesHasVec (movRmImmDesc w8 m).roles = false := by
  cases w8 <;> cases m <;> rfl

@[simp] theorem movShortImmDesc_roles_hasVec (w8 : Bool) :
    rolesHasVec (movShortImmDesc w8).roles = false := by
  cases w8 <;> rfl

@[simp] theorem movRegRmDesc_roles_hasVec (w8 m : Bool) :
    rolesHasVec (movRegRmDesc w8 m).roles = false := by
  cases w8 <;> cases m <;> rfl

@[simp] theorem movMemSrcDesc_roles_hasVec (w8 : Bool) :
    rolesHasVec (movMemSrcDesc w8).roles = false := by
  cases w8 <;> rfl

private theorem movDescs_ok :
    (let c := [ruleChunk14, ruleChunk15]
     [false, true].all (fun w8 =>
       hasFormInChunks c (movShortImmDesc w8) &&
       hasFormInChunks c (movMemSrcDesc w8) &&
       [false, true].all (fun m =>
         hasFormInChunks c (movRmImmDesc w8 m) &&
         hasFormInChunks c (movRegRmDesc w8 m)))) = true := by decide

private theorem movsxDescs_ok :
    (let c := [ruleChunk14, ruleChunk15, ruleChunk16]
     [Width.W8, .W16, .W32].all (fun ws =>
       [false, true].all (fun w64 =>
         [false, true].all (fun m => hasFormInChunks c (movsxDesc ws w64 m))))) = true := by decide

theorem hasFormSpec_movRmImm (w8 m : Bool) : hasFormSpec (movRmImmDesc w8 m) = true := by
  has_form_spec_auto movDescs_ok [ruleChunk14, ruleChunk15]

theorem hasFormSpec_movShortImm (w8 : Bool) : hasFormSpec (movShortImmDesc w8) = true := by
  has_form_spec_auto movDescs_ok [ruleChunk14, ruleChunk15]

theorem hasFormSpec_movRegRm (w8 m : Bool) : hasFormSpec (movRegRmDesc w8 m) = true := by
  has_form_spec_auto movDescs_ok [ruleChunk14, ruleChunk15]

theorem hasFormSpec_movMemSrc (w8 : Bool) : hasFormSpec (movMemSrcDesc w8) = true := by
  has_form_spec_auto movDescs_ok [ruleChunk14, ruleChunk15]

theorem hasFormSpec_movsx {ws : Width} (hws : ws ∈ [Width.W8, .W16, .W32]) (w64 m : Bool) :
    hasFormSpec (movsxDesc ws w64 m) = true := by
  has_form_spec_auto movsxDescs_ok [ruleChunk14, ruleChunk15, ruleChunk16]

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

theorem mov_body_len_eq (w : Width) (dst : Dst w) (src : Operand w) :
    RipLenInv (fun rr =>
      match src with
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
          let a ← resolveMemAddr rr 0 ma
          let op : UInt8 := if w == Width.W8 then 0xC6 else 0xC7
          @Except.ok String EncPacket
            { iclass := "MOV", spine := mkLegacySpine w false false (.mem a),
              opcodes := [op], modrm? := some (0#3, .mem a), imm := mkImmWidth w iv }
      | .regOrMem (.reg sr) => do
        let d ← resolveRm rr 0 dst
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
          let a ← resolveMemAddr rr 0 sa
          let op : UInt8 := if w == Width.W8 then 0x8A else 0x8B
          let e8 := w == Width.W8 && isLow8Rex rd
          @Except.ok String EncPacket
            { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rd) (.mem a) e8,
              opcodes := [op], modrm? := some (regLo3 rd, .mem a) }) := by
  cases src with
  | imm c =>
    refine ripLenInv_bind_const _ _ fun _ _ => ?_
    cases dst with
    | reg _ => exact ripLenInv_const _
    | mem ma =>
      refine ripLenInv_bind_const _ _ fun _ _ =>
        ripLenInv_resolveMemAddr_pure ma _ (fun _ _ hxb =>
          resolveRm_mkLegacySpine_len_eq w false false false _ _ false false
            (by simp [rmRexXB, rmNeed8, hxb])) ⟨0#3, fun _ => rfl⟩
  | regOrMem rm =>
    cases rm with
    | reg sr =>
      refine ripLenInv_resolveRm dst _ fun hxb hn8 _ hlen h1 h2 => ?_
      peel_det [h1, h2]
      all_goals
        simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2
        exact encodePacket_shape_len_eq
          (resolveRm_mkLegacySpine_len_eq w false _ _ _ _ _ _ (by rw [hxb, hn8]))
          rfl rfl (hlen _) rfl
    | mem sa =>
      cases dst with
      | mem _ => exact ripLenInv_const _
      | reg _ =>
        refine ripLenInv_bind_const _ _ fun rd _ =>
          ripLenInv_resolveMemAddr_pure sa _ (fun _ _ hxb =>
            resolveRm_mkLegacySpine_len_eq w false _ _ _ _ _ _
              (by simp [rmRexXB, rmNeed8, hxb])) ⟨regLo3 rd, fun _ => rfl⟩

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
          encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt])
            (fun _ h => by cases h)
        have hval : validPacket pkt = true :=
          validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl (by decide) (by decide) rfl hlen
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
    encodePacket_len_bounds_legacy_2 rfl (by simp [pkt, movImmMemPacket])
      (by simp [pkt, movImmMemPacket]) (mkImmWidth_ne_u64 w iv)
  have hval : validPacket pkt = true := by
    exact validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl
      (by cases (w == .W8) <;> decide) (by cases (w == .W8) <;> decide) hva hlen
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
    peel1 hk => v hev
    cases dst with
    | reg dr =>
      peel1 hk => r hr
      exact mov_imm_reg_sound (pc := pc) (labels := labels) tail hev hr hk
    | mem ma =>
      peel1 hk => iv hiv
      peel1 hk => a ha
      simp only [Except.ok.injEq] at hk; subst hk
      exact mov_imm_mem_sound tail hiv ha hrip
  | regOrMem rm =>
    cases rm with
    | reg sr =>
      peel1 hk => pD hd
      peel1 hk => rs hrs
      simp only [Except.ok.injEq] at hk; subst hk
      have hvd := validRm_of_resolveRm hd
      let isW8 := w == .W8
      let isMem := isMemRm pD
      let e8 := w == .W8 && isLow8Rex rs
      let d := movRegRmDesc isW8 isMem
      let pkt : EncPacket :=
        { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rs) pD e8,
          opcodes := [if isW8 then 0x88 else 0x89], modrm? := some (regLo3 rs, pD) }
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
        encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt])
          (fun _ h => by cases h)
      have hval : validPacket pkt = true :=
        validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl
          (by cases isW8 <;> decide) (by cases isW8 <;> decide) hvd hlen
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
      obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ :=
        nonSuppOps_2 (by simpa [d, movRegRmDesc] using hroles)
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
        peel1 hk => rd hrd
        peel1 hk => a ha
        simp only [Except.ok.injEq] at hk; subst hk
        have hva := validMemAddr_of_resolveMemAddr ha
        let isW8 := w == .W8
        let e8 := w == .W8 && isLow8Rex rd
        let d := movMemSrcDesc isW8
        let pkt : EncPacket :=
          { iclass := "MOV", spine := mkLegacySpine w false (regHi1 rd) (.mem a) e8,
            opcodes := [if isW8 then 0x8A else 0x8B], modrm? := some (regLo3 rd, .mem a) }
        have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
          encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt])
            (fun _ h => by cases h)
        have hval : validPacket pkt = true :=
          validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl
            (by cases isW8 <;> decide) (by cases isW8 <;> decide) hva hlen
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
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ :=
          nonSuppOps_2 (by simpa [d, movMemSrcDesc] using hroles)
        have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
        have hmw1 : ∀ m, o1.mem? = some m → o1.width = (if w == .W8 then "b" else "v") :=
          fun m hm =>
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (movMemSrcDesc_memWidth ..)
        exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
          o0, o1, hopsEq,
          regRMatches_of_roleOp hfin rfl rfl rfl rfl rfl hrd
            (fun hw hlo => by simp [e8, hw, width_beq_refl .W8, hlo]) ho0,
          memMatches_of_roleOp hfin rfl rfl rfl rfl ha ho1 hmw1 hrip⟩

/-! ## 4. `MOVSX` / `MOVSXD` & `MOVZX` Soundness -/

theorem movsx_body_len_eq (w wSrc : Width) (rd : Reg64) (src : RegOrMem wSrc) :
    RipLenInv (fun rr => do
      let s ← resolveRm rr 0 src
      let (ic, ops) : String × List UInt8 := match wSrc with
        | .W8 => ("MOVSX", [0x0F, 0xBE])
        | .W16 => ("MOVSX", [0x0F, 0xBF])
        | _ => ("MOVSXD", [0x63])
      let (x, b) := rmRexXB s
      let rex := mkRex? (w == Width.W64) (regHi1 rd) x b (rmNeed8 wSrc s)
      @Except.ok String EncPacket
        { iclass := ic, spine := .legacy (w == Width.W16) false rex,
          opcodes := ops, modrm? := some (regLo3 rd, s) }) :=
  ripLenInv_resolveRm_pure src _
    (fun _ _ hxb hn8 => by dsimp only [rmRexXB] at hxb ⊢; rw [hxb, hn8])
    ⟨regLo3 rd, fun _ => rfl⟩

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
    unfold encodeMovsxOp at h; dsimp only [bind, Except.bind] at h
    peel1 h => rd hrd
    peel1 h => _ hok
    have hpair : (wSrc = .W8 ∧ w ≠ .W8) ∨ (wSrc = .W16 ∧ (w = .W32 ∨ w = .W64)) ∨
        (wSrc = .W32 ∧ w = .W64) := by
      revert hok; cases wSrc <;> cases w <;> decide
    obtain ⟨_, _, hk⟩ := withRipEst_spec h (movsx_body_len_eq w wSrc rd src)
    peel1 hk => pS hs
    simp only [Except.ok.injEq] at hk; subst hk
    have hvs := validRm_of_resolveRm hs
    let isMem := isMemRm pS
    rcases hpair with ⟨rfl, hw8⟩ | ⟨rfl, hw32_64⟩ | ⟨rfl, rfl⟩
    · let d := movsxDesc .W8 (w == .W64) isMem
      let pkt : EncPacket :=
        { iclass := "MOVSX",
          spine := .legacy (w == .W16) false
            (mkRex? (w == .W64) (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 (rmNeed8 .W8 pS)),
          opcodes := [0x0F, 0xBE], modrm? := some (regLo3 rd, pS) }
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
        encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt])
          (fun _ h => by cases h)
      have hval : validPacket pkt = true := by
        exact validPacket_legacy_2op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl hvs hlen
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
        simp only [movsxDesc_iclass_ne_adx, Bool.false_and, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte] at he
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
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
        encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt])
          (fun _ h => by cases h)
      have hval : validPacket pkt = true := by
        exact validPacket_legacy_2op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl hvs hlen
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
                  exact option_elim_mkRex_false_shared _ _ _ _)
              (Or.inl rfl) rfl rfl (by simp [pkt, hpS]) rfl
          · simp only [movsxDesc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              width_beq_refl .W64]
            apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
              (by simp only [width_beq_refl .W64];
                  exact option_elim_mkRex_true_shared _ _ _ _)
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
                (rolesUseZmm_of_rolesHasVec_false (by simp))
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
                (rolesUseZmm_of_rolesHasVec_false (by simp))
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
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
        encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt])
          (fun _ h => by cases h)
      have hval : validPacket pkt = true :=
        validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl (by decide) (by decide) hvs hlen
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
            (option_elim_mkRex_true_shared _ _ _ _)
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
          simp only [hism, movsxDesc] at he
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
            ⟨rfl, by rw [heosz (by decide)]; decide, ho1, hrexb, hrmEq⟩⟩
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
          (rolesUseZmm_of_rolesHasVec_false (by simp))
        have hmw1 : o1.width = "d" := by
          rw [hism] at hfw
          exact (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans
            (movsxDesc_memWidth .W32 true true)
        have he3 : env₂.get "EOSZ" = 3 := by
          have he := hfin.1.2.2.2.2.2.1 (by simp [movsxDesc, hism])
          simpa [d, hism, movsxDesc, pkt, mkRex?, expectedEosz] using he
        exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), _, hxd, rfl,
          (by simp [movsxDesc, hism, width_beq_refl .W32]),
          hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, o0, o1, hopsEq,
          roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
            ⟨rfl, ho0, hrex.1, hmf.2.1⟩,
          trivial, ⟨m, hm, hxm, hmw1, he3⟩⟩

end LeanQbe.T.Amd64.AsmV2
