module

public import LeanQbe.T.Amd64.AsmV2.InstrSound2

/-!
# Per-Family Instruction Encoding Soundness, Part 5 (`InstrSound5`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. Kernel-checked descriptors & `hasFormSpec` for `BSWAP`, `RORX`, `MULX`,
   indirect `JMP`/`CALL`, `PUSH`, `POP`, `RET_NEAR`, `Jcc`, `JMP rel`, `CALL rel`.
2. Per-family `XedKrakenDecodeRel` soundness (`encodeBswapOp_sound`, `encodeRorxOp_sound`,
   `encodeMulxOp_sound`, `encodeCtrl*_sound`, `encodePushPop_sound`, `encodeRet_sound`,
   `encodePrefetch_sound`, `encodeNop_sound`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken

/-! ## 1. Descriptors & Kernel Verification (`BSWAP`, `RORX`, `MULX`, Ctrl, Branches) -/

@[expose] def bswapDesc : XedFormDesc :=
  ⟨⟨"BSWAP", false, [0x0F], some 0xC8, none, none, none, false, none, 0, .none⟩,
    1, false, false, false, [.regvSB]⟩

@[expose] def rorxDesc (isW64 isMem : Bool) : XedFormDesc :=
  ⟨⟨"RORX", true, [0xF0], none, some (!isMem), none, none, false, some isW64, 2, .uimm8⟩,
    3, false, false, true,
    [if isW64 then .reg64R else .reg32R,
     if isMem then .mem else if isW64 then .reg64B else .reg32B, .imm]⟩

@[expose] def mulxDesc (isW64 isMem : Bool) : XedFormDesc :=
  ⟨⟨"MULX", true, [0xF6], none, some (!isMem), none, none, false, some isW64, 2, .none⟩,
    2, false, false, false,
    [if isW64 then .reg64R else .reg32R, if isW64 then .reg64N else .reg32N,
     if isMem then .mem else if isW64 then .reg64B else .reg32B]⟩

@[expose] def ctrlIndDesc (isCall isMem : Bool) : XedFormDesc :=
  ⟨⟨if isCall then "CALL_NEAR" else "JMP", false, [0xFF], none, some (!isMem),
      some (if isCall then 2 else 4), none, false, none, 0, .none⟩,
    0, true, false, false, [if isMem then .mem else .regvB]⟩

@[expose] def pushPopDesc (isPop : Bool) : XedFormDesc :=
  ⟨⟨if isPop then "POP" else "PUSH", false, [], some (if isPop then 0x58 else 0x50),
      none, none, none, false, none, 0, .none⟩,
    0, true, false, false, [.regvSB]⟩

@[expose] def retDesc : XedFormDesc :=
  ⟨⟨"RET_NEAR", false, [0xC3], none, none, none, none, false, none, 0, .none⟩,
    0, true, false, false, []⟩

@[expose] def jccDesc (cc : CondCode) (isShort : Bool) : XedFormDesc :=
  if isShort then
    ⟨⟨"J" ++ condIclass cc, false, [UInt8.ofNat (0x70 + (encCond cc).toNat)], none, none, none,
        none, false, none, 0, .brdisp8⟩,
      0, false, true, false, [.relbr]⟩
  else
    ⟨⟨"J" ++ condIclass cc, false, [0x0F, UInt8.ofNat (0x80 + (encCond cc).toNat)],
        none, none, none, none, false, none, 0, .brdisp32⟩,
      1, false, true, false, [.relbr]⟩

@[expose] def jmpRelDesc (isShort : Bool) : XedFormDesc :=
  ⟨⟨"JMP", false, [if isShort then 0xEB else 0xE9], none, none, none,
      none, false, none, 0, if isShort then .brdisp8 else .brdisp32⟩,
    0, false, true, false, [.relbr]⟩

@[expose] def callRelDesc : XedFormDesc :=
  ⟨⟨"CALL_NEAR", false, [0xE8], none, none, none, none, false, none, 0, .brdisp32⟩,
    0, true, true, false, [.relbr]⟩

@[simp] theorem ctrlIndDesc_iclass (c m : Bool) :
    (ctrlIndDesc c m).key.iclass = if c then "CALL_NEAR" else "JMP" := rfl

@[simp] theorem pushPopDesc_iclass (p : Bool) :
    (pushPopDesc p).key.iclass = if p then "POP" else "PUSH" := rfl

@[simp] theorem jccDesc_iclass (cc : CondCode) (s : Bool) :
    (jccDesc cc s).key.iclass = "J" ++ condIclass cc := by
  cases s <;> rfl

@[expose] def nop90Desc : XedFormDesc :=
  ⟨⟨"NOP", false, [0x90], none, none, none, none, false, none, 0, .none⟩,
    0, false, false, false, []⟩

@[expose] def nop0f1fMemDesc : XedFormDesc :=
  ⟨⟨"NOP", false, [0x0F, 0x1F], none, some false, none, none, false, none, 0, .none⟩,
    1, false, false, false, [.mem]⟩

private theorem hasFormSpec_nop90 : hasFormSpec nop90Desc = true :=
  hasFormSpec_of_chunks [ruleChunk17]
    (fun _ h => by simp only [List.mem_singleton] at h; subst h; simp [ruleChunksList])
    (by decide)

private theorem hasFormSpec_nop0f1fMem : hasFormSpec nop0f1fMemDesc = true :=
  hasFormSpec_of_chunks [ruleChunk17]
    (fun _ h => by simp only [List.mem_singleton] at h; subst h; simp [ruleChunksList])
    (by decide)

private def miscCtrlBranchDescs_ok : Bool :=
  let c := [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]
  hasFormInChunks c bswapDesc &&
  hasFormInChunks c retDesc &&
  hasFormInChunks c callRelDesc &&
  [false, true].all (fun a =>
    hasFormInChunks c (pushPopDesc a) &&
    hasFormInChunks c (jmpRelDesc a) &&
    [false, true].all (fun b =>
      hasFormInChunks c (rorxDesc a b) &&
      hasFormInChunks c (mulxDesc a b) &&
      hasFormInChunks c (ctrlIndDesc a b))) &&
  allConds.all (fun cc =>
    hasFormInChunks c (jccDesc cc true) && hasFormInChunks c (jccDesc cc false))

private theorem miscCtrlBranchDescs_ok_eq : miscCtrlBranchDescs_ok = true := by decide

private theorem miscCtrlBranchDescs_ok_parts :
    let c := [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]
    hasFormInChunks c bswapDesc = true ∧
    hasFormInChunks c retDesc = true ∧
    hasFormInChunks c callRelDesc = true ∧
    (∀ a, hasFormInChunks c (pushPopDesc a) = true ∧
      hasFormInChunks c (jmpRelDesc a) = true ∧
      ∀ b, hasFormInChunks c (rorxDesc a b) = true ∧
        hasFormInChunks c (mulxDesc a b) = true ∧
        hasFormInChunks c (ctrlIndDesc a b) = true) ∧
    (∀ cc isShort, hasFormInChunks c (jccDesc cc isShort) = true) := by
  have h := miscCtrlBranchDescs_ok_eq
  simp only [miscCtrlBranchDescs_ok, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, fun a => ?_, fun cc isShort => ?_⟩
  · have ha := h.1.2 a (by cases a <;> simp)
    exact ⟨ha.1.1, ha.1.2, fun b =>
      ⟨(ha.2 b (by cases b <;> simp)).1.1,
       (ha.2 b (by cases b <;> simp)).1.2,
       (ha.2 b (by cases b <;> simp)).2⟩⟩
  · cases isShort
    · exact (h.2 cc (mem_allConds cc)).2
    · exact (h.2 cc (mem_allConds cc)).1

private theorem chunksMiscCtrlBranch_in :
    ∀ c ∈ [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16],
      c ∈ ruleChunksList := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ruleChunksList]

theorem hasFormSpec_bswap : hasFormSpec bswapDesc = true := by
  have h := miscCtrlBranchDescs_ok_parts.1
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_ret : hasFormSpec retDesc = true := by
  have h := miscCtrlBranchDescs_ok_parts.2.1
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_callRel : hasFormSpec callRelDesc = true := by
  have h := miscCtrlBranchDescs_ok_parts.2.2.1
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_pushPop (isPop : Bool) : hasFormSpec (pushPopDesc isPop) = true := by
  have h := (miscCtrlBranchDescs_ok_parts.2.2.2.1 isPop).1
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_jmpRel (isShort : Bool) : hasFormSpec (jmpRelDesc isShort) = true := by
  have h := (miscCtrlBranchDescs_ok_parts.2.2.2.1 isShort).2.1
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_rorx (w64 m : Bool) : hasFormSpec (rorxDesc w64 m) = true := by
  have h := ((miscCtrlBranchDescs_ok_parts.2.2.2.1 w64).2.2 m).1
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_mulx (w64 m : Bool) : hasFormSpec (mulxDesc w64 m) = true := by
  have h := ((miscCtrlBranchDescs_ok_parts.2.2.2.1 w64).2.2 m).2.1
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_ctrlInd (isCall m : Bool) : hasFormSpec (ctrlIndDesc isCall m) = true := by
  have h := ((miscCtrlBranchDescs_ok_parts.2.2.2.1 isCall).2.2 m).2.2
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

theorem hasFormSpec_jcc (cc : CondCode) (isShort : Bool) :
    hasFormSpec (jccDesc cc isShort) = true := by
  have h := miscCtrlBranchDescs_ok_parts.2.2.2.2 cc isShort
  has_form_spec_mem [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]

private theorem rorxDesc_memWidth (w64 isMem : Bool) :
    descExpectedMemWidth (rorxDesc w64 isMem) = (if w64 then "q" else "d") := by
  cases w64 <;> cases isMem <;> decide

private theorem mulxDesc_memWidth (w64 isMem : Bool) :
    descExpectedMemWidth (mulxDesc w64 isMem) = (if w64 then "q" else "d") := by
  cases w64 <;> cases isMem <;> decide

private theorem ctrlIndDesc_memWidth (isCall isMem : Bool) :
    descExpectedMemWidth (ctrlIndDesc isCall isMem) = "v" := by
  cases isCall <;> cases isMem <;> decide

@[expose] def prefetchDesc (hint : PrefetchLevel) : XedFormDesc :=
  ⟨⟨match hint with | .t0 => "PREFETCHT0" | .t1 => "PREFETCHT1",
      false, [0x0F, 0x18], none, some false,
      some (match hint with | .t0 => 1 | .t1 => 2), none, false, none, 0, .none⟩,
    1, false, false, false, [.mem]⟩

@[simp] theorem prefetchDesc_iclass_ne_adx (hint : PrefetchLevel) :
    ((prefetchDesc hint).key.iclass == "ADCX") = false ∧
    ((prefetchDesc hint).key.iclass == "ADOX") = false := by
  cases hint <;> decide

theorem hasFormSpec_prefetch (hint : PrefetchLevel) :
    hasFormSpec (prefetchDesc hint) = true := by
  apply hasFormSpec_of_chunks [ruleChunk17]
  · intro c hc; simp only [List.mem_singleton] at hc; subst hc
    simp [ruleChunksList]
  · cases hint <;> decide

private theorem prefetchDesc_memWidth (hint : PrefetchLevel) :
    descExpectedMemWidth (prefetchDesc hint) = "mprefetch" := by
  cases hint <;> decide

/-! ## 2. `BSWAP`, `RORX`, and `MULX` Soundness -/

theorem encodeBswapOp_sound {w : Width} {d : Reg w} {p : EncPacket} (tail : List UInt8)
    (h : (do
      if w != Width.W32 && w != Width.W64 then throw "bswap requires W32/W64"
      let rd ← resolveReg64 d
      @Except.ok String EncPacket
        { iclass := "BSWAP",
          spine := .legacy false false
            (mkRex? (w == Width.W64) false false (regHi1 rd) false),
          opcodes := [0x0F], srm? := some (0xC8, rd) }) = .ok p) :
    (w = .W32 ∨ w = .W64) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "BSWAP" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) := by
  by_cases hw32_64 : w = .W32 ∨ w = .W64
  · have hok : (w != Width.W32 && w != Width.W64) = false := by
      rcases hw32_64 with rfl | rfl <;> decide
    rw [hok] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hrd : resolveReg64 d with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h; simp only [Except.ok.injEq] at h; subst h
      let pkt : EncPacket :=
        { iclass := "BSWAP",
          spine := .legacy false false (mkRex? (w == .W64) false false (regHi1 rd) false),
          opcodes := [0x0F], srm? := some (0xC8, rd) }
      have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
        encodePacket_len_bounds (by simp [pkt])
          (by
            have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
              (rex? := mkRex? (w == .W64) false false (regHi1 rd) false) (by decide)
            simp only [pkt, List.length_singleton, Option.isSome_some, ↓reduceIte] at h1 ⊢
            omega)
          (by simp [pkt, encodeImm]) (fun hm => by simp [pkt] at hm)
      have hval : validPacket pkt = true :=
        validPacket_legacy_0f_srm ⟨_, _, _, rfl⟩ rfl
          ⟨0xC8, rd, rfl, by cases rd <;> decide, by cases rd <;> decide, by decide, by decide⟩
          rfl hlen
      have hmat : PacketMatchesDesc pkt false false bswapDesc = true :=
        packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
          (by simp [bswapDesc]; exact option_elim_const_true _) (Or.inl rfl) rfl rfl rfl rfl
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail hasFormSpec_bswap hval hmat (fun hc => by cases hc)
      have hroles1 : collectOpRoles form.operands = some [.regvSB] := by
        simpa [bswapDesc] using hroles
      obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
      have hspEq : pkt.spine = .legacy (w == .W16) false
          (mkRex? (w == .W64) false false (regHi1 rd) (rmNeed8 w (.reg rd) || false)) := by
        rcases hw32_64 with rfl | rfl <;> rfl
      have hw8f : (w == .W8) = false := by rcases hw32_64 with rfl | rfl <;> rfl
      have ho0M := regSBMatches_of_mkRex hfin rfl rfl hspEq rfl hrd (by simpa [hw8f] using ho0)
      have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
      exact ⟨hw32_64, _, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
        o0, hopsEq, ho0M⟩
  · have hbad : (w != .W32 && w != .W64) = true := by
      cases w with
      | W8 => decide | W16 => decide
      | W32 => exact absurd (Or.inl rfl) hw32_64 | W64 => exact absurd (Or.inr rfl) hw32_64
    simp only [hbad, ↓reduceIte] at h; cases h

theorem rorx_body_len_eq (w : Width) (rd : Reg64) (s : RegOrMem w) (imm : BitVec 8)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let srm ← resolveRm rr1 0 s
      let (x, b) := rmRexXB srm
      @Except.ok String EncPacket
        { iclass := "RORX", spine := .vex3 (regHi1 rd) x b 3#5 (w == Width.W64) 0#4 3#2,
          opcodes := [0xF0], modrm? := some (regLo3 rd, srm), imm := .u8 imm }) = .ok p1 →
    (do
      let srm ← resolveRm rr2 0 s
      let (x, b) := rmRexXB srm
      @Except.ok String EncPacket
        { iclass := "RORX", spine := .vex3 (regHi1 rd) x b 3#5 (w == Width.W64) 0#4 3#2,
          opcodes := [0xF0], modrm? := some (regLo3 rd, srm), imm := .u8 imm }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 s with
  | error _ => rw [hs1] at h1; cases h1
  | ok s1 =>
    cases hs2 : resolveRm rr2 0 s with
    | error _ => rw [hs2] at h2; cases h2
    | ok s2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      exact encodePacket_shape_len_eq rfl rfl rfl ((resolveRm_shape_eq hs1 hs2).2.2.2.1 _) rfl

theorem encodeRorxOp_sound {w : Width} {d : Reg w} {s : RegOrMem w} {c : ConstExpr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : (do
      if w != Width.W32 && w != Width.W64 then throw "rorx requires W32/W64"
      let rd ← resolveReg64 d
      let imm ← resolveImm8Const "rorx" c
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        let (x, b) := rmRexXB srm
        @Except.ok String EncPacket
          { iclass := "RORX", spine := .vex3 (regHi1 rd) x b 3#5 (w == Width.W64) 0#4 3#2,
            opcodes := [0xF0], modrm? := some (regLo3 rd, srm), imm := .u8 imm }) resRip) = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    (w = .W32 ∨ w = .W64) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "RORX" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s o1 x.env pc (encodePacket p).length labels ∧
        evalConstInt c = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat := by
  by_cases hw32_64 : w = .W32 ∨ w = .W64
  · have hok : (w != .W32 && w != .W64) = false := by
      rcases hw32_64 with rfl | rfl <;> decide
    simp only [hok, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hrd : resolveReg64 d with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h; dsimp only at h
      cases him : resolveImm8Const "rorx" c with
      | error _ => rw [him] at h; cases h
      | ok imm =>
        rw [him] at h; dsimp only at h
        obtain ⟨n, hev, hge, hlt, hvn⟩ := resolveImm8Const_spec him
        obtain ⟨_, _, hk⟩ := withRipEst_spec h (rorx_body_len_eq w rd s imm)
        cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 s with
        | error _ => rw [hs] at hk; cases hk
        | ok pS =>
          rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
          have hvs := validRm_of_resolveRm hs
          let isMem := isMemRm pS
          let fd := rorxDesc (w == .W64) isMem
          let pkt : EncPacket :=
            { iclass := "RORX",
              spine := .vex3 (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 3#5 (w == .W64) 0#4 3#2,
              opcodes := [0xF0], modrm? := some (regLo3 rd, pS), imm := .u8 imm }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt]) (by simp [pkt, encodeSpine])
              (by simp [pkt, encodeImm]) (fun _ => by simp [pkt, encodeSpine, encodeImm])
          have hval : validPacket pkt = true :=
            validPacket_vex3_std ⟨_, _, _, _, _, _, _, rfl⟩ (by simp [pkt]) rfl
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvs) hlen
          have hmat : PacketMatchesDesc pkt false false fd = true :=
            packetMatchesDesc_vex3 rfl rfl rfl rfl rfl rfl (by simp [fd, rorxDesc]) rfl
              (Or.inr rfl) (Or.inl rfl) rfl rfl
              (by cases pS <;> simp [pkt, fd, rorxDesc, isMem, isMemRm]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_rorx _ _) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [if w == .W64 then .reg64R else .reg32R,
                if isMem then .mem else if w == .W64 then .reg64B else .reg32B, .imm] := by
            simpa [fd, rorxDesc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vex3_fields_of_final hfin rfl rfl (by rfl : pkt.spine = _)
          have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rd, pS) from rfl] at hmf
          have ho0M : ∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm := by
            rcases hw32_64 with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
                ⟨rfl, ho0, hvf.2.1, hmf.2.1⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
                ⟨rfl, ho0, hvf.2.1, hmf.2.1⟩
          have hmw1 : ∀ ma, pS = .mem ma → ∀ mem, o1.mem? = some mem →
              o1.width = (if w == .W64 then "q" else "d") :=
            fun _ _ mem hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (rorxDesc_memWidth ..)
          have ho1M := rmMatches_of_fixedW_vex3 hfin rfl rfl hw32_64 rfl rfl rfl hs ho1 hmw1 hrip
          rcases ho2 with ⟨ivVal, hivEq, huimm⟩
          have himmU := hfin.2.2.2.2.2
          simp only [ImmEnvAt, pkt] at himmU
          have ho2Eq : o2.imm? = some n.toNat := by
            rw [hivEq, huimm, himmU.1, hvn]
          have hpre := prefix_fields_of_final hfin
          have hoszRep := hpre.2.2.2.2 _ _ _ _ _ _ _ rfl
          exact ⟨hw32_64, _, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, o2, n, hopsEq, ho0M, ho1M, hev, hge, hlt, ho2Eq⟩
  · have hbad : (w != .W32 && w != .W64) = true := by
      cases w with
      | W8 => decide | W16 => decide
      | W32 => exact absurd (Or.inl rfl) hw32_64 | W64 => exact absurd (Or.inr rfl) hw32_64
    simp only [hbad, ↓reduceIte] at h; cases h

theorem mulx_body_len_eq (w : Width) (rhi rlo : Reg64) (s : RegOrMem w)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let srm ← resolveRm rr1 0 s
      let (x, b) := rmRexXB srm
      @Except.ok String EncPacket
        { iclass := "MULX",
          spine := .vex3 (regHi1 rhi) x b 2#5 (w == Width.W64) (encReg64 rlo) 3#2,
          opcodes := [0xF6], modrm? := some (regLo3 rhi, srm) }) = .ok p1 →
    (do
      let srm ← resolveRm rr2 0 s
      let (x, b) := rmRexXB srm
      @Except.ok String EncPacket
        { iclass := "MULX",
          spine := .vex3 (regHi1 rhi) x b 2#5 (w == Width.W64) (encReg64 rlo) 3#2,
          opcodes := [0xF6], modrm? := some (regLo3 rhi, srm) }) = .ok p2 →
    (encodePacket p1).length = (encodePacket p2).length := by
  intro h1 h2
  dsimp only [bind, Except.bind] at h1 h2
  cases hs1 : resolveRm rr1 0 s with
  | error _ => rw [hs1] at h1; cases h1
  | ok s1 =>
    cases hs2 : resolveRm rr2 0 s with
    | error _ => rw [hs2] at h2; cases h2
    | ok s2 =>
      rw [hs1] at h1; rw [hs2] at h2; simp only [Except.ok.injEq] at h1 h2
      subst h1; subst h2
      exact encodePacket_shape_len_eq rfl rfl rfl ((resolveRm_shape_eq hs1 hs2).2.2.2.1 _) rfl

theorem encodeMulxOp_sound {w : Width} {hi lo : Reg w} {s : RegOrMem w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : (do
      if w != Width.W32 && w != Width.W64 then throw "mulx requires W32/W64"
      let rhi ← resolveReg64 hi; let rlo ← resolveReg64 lo
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        let (x, b) := rmRexXB srm
        @Except.ok String EncPacket
          { iclass := "MULX",
            spine := .vex3 (regHi1 rhi) x b 2#5 (w == Width.W64) (encReg64 rlo) 3#2,
            opcodes := [0xF6], modrm? := some (regLo3 rhi, srm) }) resRip) = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    (w = .W32 ∨ w = .W64) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = "MULX" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches hi nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedRegMatches lo nm) ∧
        xedFixedRmMatches s o2 x.env pc (encodePacket p).length labels := by
  by_cases hw32_64 : w = .W32 ∨ w = .W64
  · have hok : (w != .W32 && w != .W64) = false := by
      rcases hw32_64 with rfl | rfl <;> decide
    simp only [hok, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hhi : resolveReg64 hi with
    | error _ => rw [hhi] at h; cases h
    | ok rhi =>
      rw [hhi] at h; dsimp only at h
      cases hlo : resolveReg64 lo with
      | error _ => rw [hlo] at h; cases h
      | ok rlo =>
        rw [hlo] at h; dsimp only at h
        obtain ⟨_, _, hk⟩ := withRipEst_spec h (mulx_body_len_eq w rhi rlo s)
        cases hs : resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 s with
        | error _ => rw [hs] at hk; cases hk
        | ok pS =>
          rw [hs] at hk; simp only [Except.ok.injEq] at hk; subst hk
          have hvs := validRm_of_resolveRm hs
          let isMem := isMemRm pS
          let fd := mulxDesc (w == .W64) isMem
          let pkt : EncPacket :=
            { iclass := "MULX",
              spine := .vex3 (regHi1 rhi) (rmRexXB pS).1 (rmRexXB pS).2 2#5 (w == .W64)
                (encReg64 rlo) 3#2,
              opcodes := [0xF6], modrm? := some (regLo3 rhi, pS) }
          have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
            encodePacket_len_bounds (by simp [pkt]) (by simp [pkt, encodeSpine])
              (by simp [pkt, encodeImm]) (fun _ => by simp [pkt, encodeSpine, encodeImm])
          have hval : validPacket pkt = true :=
            validPacket_vex3_std ⟨_, _, _, _, _, _, _, rfl⟩ (by simp [pkt]) rfl
              (fun g rm0 hm => by
                simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
                rw [← hm.2]; exact hvs) hlen
          have hmat : PacketMatchesDesc pkt false false fd = true :=
            packetMatchesDesc_vex3 rfl rfl rfl rfl rfl rfl (by simp [fd, mulxDesc]) rfl
              (Or.inl rfl) (Or.inl rfl) rfl rfl
              (by cases pS <;> simp [pkt, fd, mulxDesc, isMem, isMemRm]) rfl
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_mulx _ _) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [if w == .W64 then .reg64R else .reg32R,
                if w == .W64 then .reg64N else .reg32N,
                if isMem then .mem else if w == .W64 then .reg64B else .reg32B] := by
            simpa [fd, mulxDesc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vex3_fields_of_final hfin rfl rfl (by rfl : pkt.spine = _)
          have hmf := hfin.2.2.2.1; rw [show pkt.modrm? = some (regLo3 rhi, pS) from rfl] at hmf
          have ho0M : ∃ nm, o0.reg? = some nm ∧ xedRegMatches hi nm := by
            rcases hw32_64 with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hhi)
                ⟨rfl, ho0, hvf.2.1, hmf.2.1⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hhi)
                ⟨rfl, ho0, hvf.2.1, hmf.2.1⟩
          have ho1M : ∃ nm, o1.reg? = some nm ∧ xedRegMatches lo nm := by
            rcases hw32_64 with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32N) (resolveReg64_spec hlo)
                ⟨rfl, ho1, hvf.2.2.2.2.1, hvf.2.2.2.2.2⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64N) (resolveReg64_spec hlo)
                ⟨rfl, ho1, hvf.2.2.2.2.1, hvf.2.2.2.2.2⟩
          have hmw2 : ∀ ma, pS = .mem ma → ∀ mem, o2.mem? = some mem →
              o2.width = (if w == .W64 then "q" else "d") :=
            fun _ _ mem hm =>
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (mulxDesc_memWidth ..)
          have ho2M := rmMatches_of_fixedW_vex3 hfin rfl rfl hw32_64 rfl rfl rfl hs ho2 hmw2 hrip
          have hpre := prefix_fields_of_final hfin
          have hoszRep := hpre.2.2.2.2 _ _ _ _ _ _ _ rfl
          exact ⟨hw32_64, _, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
  · have hbad : (w != .W32 && w != .W64) = true := by
      cases w with
      | W8 => decide | W16 => decide
      | W32 => exact absurd (Or.inl rfl) hw32_64 | W64 => exact absurd (Or.inr rfl) hw32_64
    simp only [hbad, ↓reduceIte] at h; cases h

/-! ## 3. Indirect `JMP`/`CALL`, `PUSH`, `POP`, `RET_NEAR` Soundness -/

theorem encodeCtrlRegInd_sound (isCall : Bool) {r : Reg .W64} {p : EncPacket}
    (h : (do
      let rr ← resolveReg64 r
      @Except.ok String EncPacket
        { iclass := if isCall then "CALL_NEAR" else "JMP",
          spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
          opcodes := [0xFF], modrm? := some (if isCall then 2#3 else 4#3, .reg rr) }) = .ok p)
    (tail : List UInt8) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (if isCall then "CALL_NEAR" else "JMP") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 nm, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.reg? = some nm ∧ xedRegMatches r nm := by
  dsimp only [bind, Except.bind] at h
  cases hr : resolveReg64 r with
  | error _ => rw [hr] at h; cases h
  | ok rr =>
    rw [hr] at h; simp only [Except.ok.injEq] at h; subst h
    let d := ctrlIndDesc isCall false
    let pkt : EncPacket :=
      { iclass := if isCall then "CALL_NEAR" else "JMP",
        spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
        opcodes := [0xFF], modrm? := some (if isCall then 2#3 else 4#3, .reg rr) }
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt]) (fun _ h => by cases h)
    have hval : validPacket pkt = true := by
      exact validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl (by decide) (by decide) rfl hlen
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
        (by simp [d, ctrlIndDesc]; exact option_elim_const_true _)
        (Or.inr ⟨rfl, by cases isCall <;> decide, by cases isCall <;> decide⟩) rfl rfl
        (by cases isCall <;> simp [pkt, d, ctrlIndDesc]) rfl
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail (hasFormSpec_ctrlInd isCall false) hval hmat
        (fun hc => by cases hc)
    have hroles1 : collectOpRoles form.operands = some [.regvB] := by
      simpa [d, ctrlIndDesc] using hroles
    obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
    have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt.spine = _)
    have hmf := hfin.2.2.2.1
    rw [show pkt.modrm? = some (if isCall then 2#3 else 4#3, .reg rr) from rfl] at hmf
    have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin (by rfl : pkt.spine = _)
    have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 (by simp [ctrlIndDesc]) hoszRep.1
    have heosz : Width.W64 ≠ .W8 → env₂.get "EOSZ" = widthEosz .W64 := fun _ => he3
    obtain ⟨nm, hnm, hxm⟩ := roleOp_regB_matches (resolveReg64_spec hr) hrex.2.2 hmf.2.2 ho0 heosz
      (fun hbad => by cases hbad)
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, hp66, he3,
      o0, nm, hopsEq, hnm, hxm⟩

theorem ctrlMemInd_body_len_eq (isCall : Bool) (a : AddrExpr)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let ma ← resolveMemAddr rr1 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := if isCall then "CALL_NEAR" else "JMP",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0xFF], modrm? := some (if isCall then 2#3 else 4#3, .mem ma) }) = .ok p1 →
    (do
      let ma ← resolveMemAddr rr2 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := if isCall then "CALL_NEAR" else "JMP",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0xFF], modrm? := some (if isCall then 2#3 else 4#3, .mem ma) }) = .ok p2 →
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
      have hsp : (encodeSpine (.legacy false false
          (mkRex? false false (addrRexXB ma1).1 (addrRexXB ma1).2 false))).length =
          (encodeSpine (.legacy false false
            (mkRex? false false (addrRexXB ma2).1 (addrRexXB ma2).2 false))).length := by
        rw [ha.1]
      exact encodePacket_shape_len_eq hsp rfl rfl (ha.2.2 _) rfl

theorem encodeCtrlMemInd_sound (isCall : Bool) {a : AddrExpr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := if isCall then "CALL_NEAR" else "JMP",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0xFF], modrm? := some (if isCall then 2#3 else 4#3, .mem ma) })
        resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (if isCall then "CALL_NEAR" else "JMP") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧
      ∃ o0 m, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.mem? = some m ∧ xedMemMatches a m pc (encodePacket p).length labels ∧
        xedMemWidthMatches .W64 o0 x.env := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (ctrlMemInd_body_len_eq isCall a)
  dsimp only [bind, Except.bind] at hk
  cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
  | error _ => rw [ha] at hk; cases hk
  | ok ma =>
    rw [ha] at hk; simp only [Except.ok.injEq] at hk; subst hk
    have hva := validMemAddr_of_resolveMemAddr ha
    let d := ctrlIndDesc isCall true
    let pkt : EncPacket :=
      { iclass := if isCall then "CALL_NEAR" else "JMP",
        spine := .legacy false false (mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false),
        opcodes := [0xFF], modrm? := some (if isCall then 2#3 else 4#3, .mem ma) }
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds_legacy_2 rfl (by simp [pkt]) (by simp [pkt]) (fun _ h => by cases h)
    have hval : validPacket pkt = true := by
      exact validPacket_legacy_1op_rm ⟨_, _, _, rfl⟩ rfl rfl rfl (by decide) (by decide) hva hlen
    have hmat : PacketMatchesDesc pkt false false d = true := by
      apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
        (by simp [d, ctrlIndDesc]; exact option_elim_const_true _)
        (Or.inr ⟨rfl, by cases isCall <;> decide, by cases isCall <;> decide⟩) rfl rfl
        (by cases isCall <;> simp [pkt, d, ctrlIndDesc]) rfl
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail (hasFormSpec_ctrlInd isCall true) hval hmat
        (fun hc => by cases hc)
    have hroles1 : collectOpRoles form.operands = some [.mem] := by
      simpa [d, ctrlIndDesc] using hroles
    obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 hroles1
    have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt.spine = _)
    obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin rfl ha ⟨hrex.2.1, hrex.2.2⟩
      (fun c d32 _ _ hr => hrip c d32 hr) ho0
    have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin (by rfl : pkt.spine = _)
    have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 (by simp [ctrlIndDesc]) hoszRep.1
    have hmw : o0.width = "v" :=
      (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (ctrlIndDesc_memWidth ..)
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, hp66,
      o0, m, hopsEq, hm, hxm, hmw, he3⟩

theorem prefetch_body_len_eq (hint : PrefetchLevel) (a : AddrExpr)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let ma ← resolveMemAddr rr1 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := match hint with | .t0 => "PREFETCHT0" | .t1 => "PREFETCHT1",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0x0F, 0x18],
          modrm? := some (match hint with | .t0 => 1#3 | .t1 => 2#3, .mem ma) }) = .ok p1 →
    (do
      let ma ← resolveMemAddr rr2 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := match hint with | .t0 => "PREFETCHT0" | .t1 => "PREFETCHT1",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0x0F, 0x18],
          modrm? := some (match hint with | .t0 => 1#3 | .t1 => 2#3, .mem ma) }) = .ok p2 →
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
      have hsp : (encodeSpine (.legacy false false
          (mkRex? false false (addrRexXB ma1).1 (addrRexXB ma1).2 false))).length =
          (encodeSpine (.legacy false false
            (mkRex? false false (addrRexXB ma2).1 (addrRexXB ma2).2 false))).length := by
        rw [ha.1]
      exact encodePacket_shape_len_eq hsp rfl rfl (ha.2.2 _) rfl

private def prefetchReg3 : PrefetchLevel → BitVec 3
  | .t0 => 1#3
  | .t1 => 2#3

private theorem encodePrefetch_ok_core (hint : PrefetchLevel) {a : AddrExpr} {ma : MemAddr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (pkt : EncPacket)
    (hpkt : pkt =
      { iclass := (prefetchDesc hint).key.iclass,
        spine := .legacy false false (mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false),
        opcodes := [0x0F, 0x18],
        modrm? := some (prefetchReg3 hint, .mem ma) })
    (ha : resolveMemAddr (fun _ disp => resRip (encodePacket pkt).length disp) 0 a = .ok ma)
    (hrip : RipResInv resRip pc (encodePacket pkt).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧
      x.iclass = (prefetchDesc hint).key.iclass ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 m, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.mem? = some m ∧ o0.width = "mprefetch" ∧
        xedMemMatches a m pc (encodePacket pkt).length labels := by
  subst hpkt
  have hva := validMemAddr_of_resolveMemAddr ha
  let d := prefetchDesc hint
  let pkt0 : EncPacket :=
    { iclass := (prefetchDesc hint).key.iclass,
      spine := .legacy false false (mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false),
      opcodes := [0x0F, 0x18],
      modrm? := some (prefetchReg3 hint, .mem ma) }
  have hlen : 1 ≤ (encodePacket pkt0).length ∧ (encodePacket pkt0).length ≤ 15 :=
    encodePacket_len_bounds (by simp [pkt0])
      (by
        have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
          (rex? := mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false) (by decide)
        simp only [pkt0, List.length_cons, List.length_nil, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega)
      (by simp [pkt0, encodeImm])
      (fun _ => by
        have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
          (rex? := mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false) (by decide)
        simp only [pkt0, encodeImm, List.length_cons, List.length_nil,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega)
  have hval : validPacket pkt0 = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt0, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        exact ⟨by decide, fun _ => by simp⟩)
      (fun h0 => by simp [pkt0] at h0) (fun _ _ _ hs => by simp [pkt0] at hs)
      (fun g rm0 hm => by
        simp only [pkt0, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.2]; exact hva) hlen
  have hmat : PacketMatchesDesc pkt0 false false d = true := by
    apply packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp [d, prefetchDesc]; exact option_elim_const_true _)
      (Or.inr ⟨rfl, by cases hint <;> decide, by cases hint <;> decide⟩) rfl rfl
      (by cases hint <;> simp [pkt0, d, prefetchDesc, prefetchReg3]) rfl
  obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
    encodePacket_decodes_of_desc_w tail (hasFormSpec_prefetch hint) hval hmat
      (fun hc => by cases hc)
  have hroles1 : collectOpRoles form.operands = some [.mem] := by
    simpa [d, prefetchDesc] using hroles
  obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 hroles1
  have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt0.spine = _)
  obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin rfl ha ⟨hrex.2.1, hrex.2.2⟩
    (fun c d32 _ _ hr => hrip c d32 hr) ho0
  have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
  have hmw : o0.width = "mprefetch" :=
    (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (prefetchDesc_memWidth hint)
  exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
    o0, m, hopsEq, hm, hmw, hxm⟩

theorem encodePrefetch_sound (hint : PrefetchLevel) {a : AddrExpr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := match hint with | .t0 => "PREFETCHT0" | .t1 => "PREFETCHT1",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0x0F, 0x18],
          modrm? := some (match hint with | .t0 => 1#3 | .t1 => 2#3, .mem ma) })
        resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.iclass = (match hint with | .t0 => "PREFETCHT0" | .t1 => "PREFETCHT1") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 m, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.mem? = some m ∧ o0.width = "mprefetch" ∧
        xedMemMatches a m pc (encodePacket p).length labels := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h (prefetch_body_len_eq hint a)
  dsimp only [bind, Except.bind] at hk
  cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
  | error _ => rw [ha] at hk; cases hk
  | ok ma =>
    rw [ha] at hk; simp only [Except.ok.injEq] at hk
    have hpkt : p =
      { iclass := (prefetchDesc hint).key.iclass,
        spine := .legacy false false (mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false),
        opcodes := [0x0F, 0x18],
        modrm? := some (prefetchReg3 hint, .mem ma) } := by
      cases hint <;> exact hk.symm
    have hcore := encodePrefetch_ok_core hint tail p hpkt ha hrip
    cases hint <;> exact hcore

theorem encodePushPop_sound (isPop : Bool) {r : Reg .W64} {p : EncPacket}
    (h : (do
      let rr ← resolveReg64 r
      @Except.ok String EncPacket
        { iclass := if isPop then "POP" else "PUSH",
          spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
          opcodes := [], srm? := some (if isPop then 0x58 else 0x50, rr) }) = .ok p)
    (tail : List UInt8) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (if isPop then "POP" else "PUSH") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      ∃ o0 nm, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.reg? = some nm ∧ xedRegMatches r nm := by
  dsimp only [bind, Except.bind] at h
  cases hr : resolveReg64 r with
  | error _ => rw [hr] at h; cases h
  | ok rr =>
    rw [hr] at h; simp only [Except.ok.injEq] at h; subst h
    let d := pushPopDesc isPop
    let pkt : EncPacket :=
      { iclass := if isPop then "POP" else "PUSH",
        spine := .legacy false false (mkRex? false false false (regHi1 rr) false),
        opcodes := [], srm? := some (if isPop then 0x58 else 0x50, rr) }
    have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
      encodePacket_len_bounds (by simp [pkt])
        (by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
            (rex? := mkRex? false false false (regHi1 rr) false) (by decide)
          simp only [pkt, List.length_nil, Option.isSome_some, ↓reduceIte] at h1 ⊢
          omega)
        (by simp [pkt, encodeImm]) (fun hm => by simp [pkt] at hm)
    have hval : validPacket pkt = true :=
      validPacket_legacy_std ⟨_, _, _, rfl⟩
        (fun _ _ h0 => by simp [pkt] at h0)
        (fun _ => ⟨if isPop then 0x58 else 0x50, rr, rfl,
          by cases isPop <;> cases rr <;> decide, by cases isPop <;> cases rr <;> decide,
          by cases isPop <;> decide, by cases isPop <;> decide⟩)
        (fun _ _ hne => absurd rfl hne) (fun _ _ hm => by simp [pkt] at hm) hlen
    have hmat : PacketMatchesDesc pkt false false d = true :=
      packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
        (by simp [d, pushPopDesc]; exact option_elim_const_true _)
        (Or.inr ⟨rfl, by cases isPop <;> decide, by cases isPop <;> decide⟩)
        rfl (by cases isPop <;> rfl) rfl rfl
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail (hasFormSpec_pushPop isPop) hval hmat
        (fun hc => by cases hc)
    have hroles1 : collectOpRoles form.operands = some [.regvSB] := by
      simpa [d, pushPopDesc] using hroles
    obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
    have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt.spine = _)
    have hsrmF := hfin.2.2.1; rw [show pkt.srm? = some (_, rr) from rfl] at hsrmF
    have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
    have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 (by simp [pushPopDesc]) hoszRep.1
    have heosz : Width.W64 ≠ .W8 → env₂.get "EOSZ" = widthEosz .W64 := fun _ => he3
    obtain ⟨nm, hnm, hxm⟩ := roleOp_regSB_matches (resolveReg64_spec hr) hrex.2.2 hsrmF ho0 heosz
      (fun hbad => by cases hbad)
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, he3,
      o0, nm, hopsEq, hnm, hxm⟩

theorem encodeRet_sound (tail : List UInt8) :
    let pkt : EncPacket :=
      { iclass := "RET_NEAR", spine := .legacy false false none, opcodes := [0xC3] }
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "RET_NEAR" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0 ∧ x.env.get "EOSZ" = 3 ∧
      x.ops.filter (fun o => o.vis != "SUPP") = [] := by
  intro pkt
  have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 := by
    simp [pkt, encodePacket, encodeSpine, encodeImm]
  have hval : validPacket pkt = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        exact ⟨by decide, fun hc => by cases hc⟩)
      (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
      (fun _ _ hm => by simp [pkt] at hm) hlen
  have hmat : PacketMatchesDesc pkt false false retDesc = true :=
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inr ⟨rfl, by decide, by decide⟩) rfl rfl rfl rfl
  obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
    encodePacket_decodes_of_desc tail hasFormSpec_ret hval hmat (fun hc => by cases hc)
  have hroles0 : collectOpRoles form.operands = some [] := by simpa [retDesc] using hroles
  have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
  have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin rfl
  have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 rfl hoszRep.1
  exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, hp66, he3,
    nonSuppOps_0 (env := env₂) hroles0⟩

private theorem encodeNop12_sound (is2 : Bool) (tail : List UInt8) :
    let pkt : EncPacket :=
      { iclass := "NOP", spine := .legacy is2 false none, opcodes := [0x90] }
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "NOP" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if is2 then 1 else 0) ∧
      x.env.get "EOSZ" = (if is2 then 1 else 2) ∧
      x.ops.filter (fun o => o.vis != "SUPP") = [] := by
  intro pkt
  have hval : validPacket pkt = true := by cases is2 <;> decide
  have hmat : PacketMatchesDesc pkt false false nop90Desc = true := by cases is2 <;> decide
  obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
    encodePacket_decodes_of_desc tail hasFormSpec_nop90 hval hmat (fun hc => by cases hc)
  have hroles0 : collectOpRoles form.operands = some [] := by simpa [nop90Desc] using hroles
  have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
  have heosz : env₂.get "EOSZ" = (if is2 then 1 else 2) := by
    have he := hfin.1.2.2.2.2.2.1 (by simp [nop90Desc])
    cases is2 <;> simpa [nop90Desc, pkt, expectedEosz] using he
  exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, heosz,
    nonSuppOps_0 (env := env₂) hroles0⟩

private theorem encodeNop39_sound (h66 : Bool) (ma : MemAddr)
    (hvalMa : validMemAddr ma = true) (tail : List UInt8) :
    let pkt : EncPacket :=
      { iclass := "NOP", spine := .legacy h66 false none,
        opcodes := [0x0F, 0x1F], modrm? := some (0#3, .mem ma) }
    ∃ x, XedDecodes (ByteArray.mk (encodePacket pkt ++ tail).toArray) x ∧
      x.len = (encodePacket pkt).length ∧ x.iclass = "NOP" ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧
      x.env.get "OSZ" = (if h66 then 1 else 0) ∧
      x.env.get "EOSZ" = (if h66 then 1 else 2) ∧
      ∃ o0 m, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.mem? = some m ∧ o0.width = "v" := by
  intro pkt
  have hlen : 1 ≤ (encodePacket pkt).length ∧ (encodePacket pkt).length ≤ 15 :=
    encodePacket_len_bounds (by simp [pkt])
      (by cases h66 <;> simp [pkt, encodeSpine])
      (by simp [pkt, encodeImm])
      (fun _ => by cases h66 <;> simp [pkt, encodeSpine, encodeImm])
  have hval : validPacket pkt = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl, rfl⟩
        exact ⟨by decide, fun _ h => by cases h⟩)
      (fun h0 => by simp [pkt] at h0) (fun _ _ _ hs => by simp [pkt] at hs)
      (fun _ rm0 hm => by
        simp only [pkt, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.2]; simpa [validRm] using hvalMa) hlen
  have hmat : PacketMatchesDesc pkt false false nop0f1fMemDesc = true :=
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Or.inl rfl) rfl rfl rfl rfl
  obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
    encodePacket_decodes_of_desc_w tail hasFormSpec_nop0f1fMem hval hmat (fun hc => by cases hc)
  have hroles1 : collectOpRoles form.operands = some [.mem] := by
    simpa [nop0f1fMemDesc] using hroles
  obtain ⟨o0, hopsEq, ho0⟩ := nonSuppOps_1 (env := env₂) hroles1
  rcases ho0 with ⟨m, hm, _⟩
  have hmw : o0.width = "v" :=
    (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (by decide)
  have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
  have heosz : env₂.get "EOSZ" = (if h66 then 1 else 2) := by
    have he := hfin.1.2.2.2.2.2.1 (by simp [nop0f1fMemDesc])
    cases h66 <;> simpa [nop0f1fMemDesc, pkt, expectedEosz] using he
  exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, heosz,
    o0, m, hopsEq, hm, hmw⟩

theorem encodeNop_sound {len : Nat} {pkt : EncPacket} (tail : List UInt8)
    (h : encodeNopPacket len = .ok pkt)
    {pc : Int64} {labels : Kraken.Label → Int64} :
    XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length
      (.regular .W64 .W64 (.nop len)) pc labels := by
  match len with
  | 1 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, hops⟩ :=
      encodeNop12_sound false tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun _ => ⟨hops, hosz, heosz⟩, fun h3 => by omega⟩
  | 2 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, hops⟩ :=
      encodeNop12_sound true tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun _ => ⟨hops, hosz, heosz⟩, fun h3 => by omega⟩
  | 3 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, o0, m, hops, hm, hmw⟩ :=
      encodeNop39_sound false (.baseDisp .rax .none) rfl tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun h2 => by omega, fun _ => ⟨o0, m, hops, hm, hmw, hosz, heosz⟩⟩
  | 4 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, o0, m, hops, hm, hmw⟩ :=
      encodeNop39_sound false (.baseDisp .rax (.disp8 0#8)) rfl tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun h2 => by omega, fun _ => ⟨o0, m, hops, hm, hmw, hosz, heosz⟩⟩
  | 5 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, o0, m, hops, hm, hmw⟩ :=
      encodeNop39_sound false (.sib .rax .rax .W8 (.disp8 0#8)) rfl tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun h2 => by omega, fun _ => ⟨o0, m, hops, hm, hmw, hosz, heosz⟩⟩
  | 6 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, o0, m, hops, hm, hmw⟩ :=
      encodeNop39_sound true (.sib .rax .rax .W8 (.disp8 0#8)) rfl tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun h2 => by omega, fun _ => ⟨o0, m, hops, hm, hmw, hosz, heosz⟩⟩
  | 7 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, o0, m, hops, hm, hmw⟩ :=
      encodeNop39_sound false (.baseDisp .rax (.disp32 0#32)) rfl tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun h2 => by omega, fun _ => ⟨o0, m, hops, hm, hmw, hosz, heosz⟩⟩
  | 8 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, o0, m, hops, hm, hmw⟩ :=
      encodeNop39_sound false (.sib .rax .rax .W8 (.disp32 0#32)) rfl tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun h2 => by omega, fun _ => ⟨o0, m, hops, hm, hmw, hosz, heosz⟩⟩
  | 9 =>
    simp only [encodeNopPacket, Except.ok.injEq] at h; subst h
    obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, heosz, o0, m, hops, hm, hmw⟩ :=
      encodeNop39_sound true (.sib .rax .rax .W8 (.disp32 0#32)) rfl tail
    exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by omega, by omega, rfl, hic,
      fun h2 => by omega, fun _ => ⟨o0, m, hops, hm, hmw, hosz, heosz⟩⟩
  | 0 | _ + 10 => simp [encodeNopPacket] at h

/-! ## 5. SSE2 `MOVUPS` Soundness -/

@[expose] def movupsDesc (isStore isReg : Bool) : XedFormDesc :=
  ⟨⟨"MOVUPS", false, [0x0F, if isStore then 0x11 else 0x10], none, some isReg, none,
      some false, false, none, 0, .none⟩,
    1, false, false, false,
    if isStore then (if isReg then [.xmmB, .xmmR] else [.mem, .xmmR])
    else (if isReg then [.xmmR, .xmmB] else [.xmmR, .mem])⟩

private theorem hasFormSpec_movups (isStore isReg : Bool) :
    hasFormSpec (movupsDesc isStore isReg) = true := by
  apply hasFormSpec_of_chunks [ruleChunk17]
  · intro c hc; simp only [List.mem_singleton] at hc; subst hc
    simp [ruleChunksList]
  · cases isStore <;> cases isReg <;> decide

private theorem movupsDesc_memWidth (isStore isReg : Bool) :
    descExpectedMemWidth (movupsDesc isStore isReg) = "ps" := by
  cases isStore <;> cases isReg <;> decide

private theorem xmmToReg64_matches {r : RegMm} {r64 : Reg64}
    (h : xmmToReg64? r = some r64) :
    xedXmmRegMatches r
      (xmmNames.getD ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat) "XMM0") := by
  unfold xedXmmRegMatches
  cases r <;> simp [xmmToReg64?] at h <;> subst h <;> decide

theorem movups_mem_body_len_eq (isStore : Bool) (r64 : Reg64) (a : AddrExpr)
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket) :
    (do
      let ma ← resolveMemAddr rr1 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := "MOVUPS",
          spine := .legacy false false (mkRex? false (regHi1 r64) x b false),
          opcodes := [0x0F, if isStore then 0x11 else 0x10],
          modrm? := some (regLo3 r64, .mem ma) }) = .ok p1 →
    (do
      let ma ← resolveMemAddr rr2 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := "MOVUPS",
          spine := .legacy false false (mkRex? false (regHi1 r64) x b false),
          opcodes := [0x0F, if isStore then 0x11 else 0x10],
          modrm? := some (regLo3 r64, .mem ma) }) = .ok p2 →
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
      have hsp : (encodeSpine (.legacy false false
          (mkRex? false (regHi1 r64) (addrRexXB ma1).1 (addrRexXB ma1).2 false))).length =
          (encodeSpine (.legacy false false
            (mkRex? false (regHi1 r64) (addrRexXB ma2).1 (addrRexXB ma2).2 false))).length := by
        rw [ha.1]
      simp only [encodePacket, encodeRm, List.length_append, hsp, ha.2]

private theorem encodeMovups_mem_core (isStore : Bool) {r : RegMm} {r64 : Reg64} {a : AddrExpr}
    {ma : MemAddr} {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hr : xmmToReg64? r = some r64) (p : EncPacket)
    (hpkt : p =
      { iclass := "MOVUPS",
        spine := .legacy false false
          (mkRex? false (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 false),
        opcodes := [0x0F, if isStore then 0x11 else 0x10],
        modrm? := some (regLo3 r64, .mem ma) })
    (ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a = .ok ma)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    let d : AvxRegOrMem .W128 := if isStore then .mem a else .avx (.xmm r)
    let s : AvxRegOrMem .W128 := if isStore then .avx (.xmm r) else .mem a
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.movups d s)) pc labels := by
  subst hpkt
  let pkt0 : EncPacket :=
    { iclass := "MOVUPS",
      spine := .legacy false false
        (mkRex? false (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 false),
      opcodes := [0x0F, if isStore then 0x11 else 0x10],
      modrm? := some (regLo3 r64, .mem ma) }
  have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
  have hlen : 1 ≤ (encodePacket pkt0).length ∧ (encodePacket pkt0).length ≤ 15 :=
    encodePacket_len_bounds (by simp [pkt0])
      (by
        have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
          (rex? := mkRex? false (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 false) (by decide)
        simp only [pkt0, List.length_cons, List.length_nil, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega)
      (by simp [pkt0, encodeImm])
      (fun _ => by
        have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
          (rex? := mkRex? false (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 false) (by decide)
        simp only [pkt0, encodeImm, List.length_cons, List.length_nil,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        omega)
  have hval : validPacket pkt0 = true :=
    validPacket_legacy_std ⟨_, _, _, rfl⟩
      (fun b0 br h0 => by
        simp only [pkt0, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
        exact ⟨by decide, fun _ => by simp⟩)
      (fun h0 => by simp [pkt0] at h0) (fun _ _ _ hs => by simp [pkt0] at hs)
      (fun _ rm0 hm => by
        simp only [pkt0, Option.some.injEq, Prod.mk.injEq] at hm
        rw [← hm.2]; exact hva) hlen
  let desc := movupsDesc isStore false
  have hmat : PacketMatchesDesc pkt0 false false desc = true := by
    apply packetMatchesDesc_legacy rfl rfl rfl (by cases isStore <;> rfl) rfl rfl
      (by cases isStore <;> rfl) rfl
      (by simp [desc, movupsDesc]; exact option_elim_const_true _)
      (Or.inr ⟨rfl, by cases isStore <;> decide, by cases isStore <;> decide⟩) rfl rfl rfl rfl
  obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
    encodePacket_decodes_of_desc_w tail (hasFormSpec_movups isStore false) hval hmat
      (fun hc => by cases hc)
  have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt0.spine = _)
  have hreg := hfin.2.2.2.1; rw [show pkt0.modrm? = some (regLo3 r64, .mem ma) from rfl] at hreg
  have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
  have hxmm : xedXmmRegMatches r (xmmNames.getD (env₂.get "REXR" * 8 + env₂.get "REG") "XMM0") := by
    rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hr
  cases isStore
  · have hroles2 : collectOpRoles form.operands = some [.xmmR, .mem] := by
      simpa [desc, movupsDesc] using hroles
    obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
    obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin rfl ha ⟨hrex.2.1, hrex.2.2⟩
      (fun c d32 _ _ hrr => hrip c d32 hrr) ho1
    have hmw : o1.width = "ps" :=
      (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (movupsDesc_memWidth false false)
    exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2⟩, rfl, hoszRep.1, trivial,
      o0, o1, hopsEq, ⟨_, ho0, hxmm⟩, ⟨m, hm, hmw, hxm⟩⟩
  · have hroles2 : collectOpRoles form.operands = some [.mem, .xmmR] := by
      simpa [desc, movupsDesc] using hroles
    obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
    obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin rfl ha ⟨hrex.2.1, hrex.2.2⟩
      (fun c d32 _ _ hrr => hrip c d32 hrr) ho0
    have hmw : o0.width = "ps" :=
      (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (movupsDesc_memWidth true false)
    exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2⟩, rfl, hoszRep.1, trivial,
      o0, o1, hopsEq, ⟨m, hm, hmw, hxm⟩, ⟨_, ho1, hxmm⟩⟩

theorem encodeMovups_sound {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeMovups resRip d s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.movups d s)) pc labels := by
  match d, s with
  | .avx (.xmm rd), .avx (.xmm rs) =>
    unfold encodeMovups at h
    cases hd : xmmToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      cases hs : xmmToReg64? rs with
      | none => simp [hd, hs] at h
      | some r64s =>
        simp only [hd, hs, Except.ok.injEq] at h; subst h
        let pkt0 : EncPacket :=
          { iclass := "MOVUPS",
            spine := .legacy false false (mkRex? false (regHi1 r64d) false (regHi1 r64s) false),
            opcodes := [0x0F, 0x10], modrm? := some (regLo3 r64d, .reg r64s) }
        have hlen : 1 ≤ (encodePacket pkt0).length ∧ (encodePacket pkt0).length ≤ 15 :=
          encodePacket_len_bounds (by simp [pkt0])
            (by
              have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
                (rex? := mkRex? false (regHi1 r64d) false (regHi1 r64s) false) (by decide)
              simp only [pkt0, List.length_cons, List.length_nil, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              omega)
            (by simp [pkt0, encodeImm])
            (fun _ => by
              have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
                (rex? := mkRex? false (regHi1 r64d) false (regHi1 r64s) false) (by decide)
              simp only [pkt0, encodeImm, List.length_cons, List.length_nil,
                Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              omega)
        have hval : validPacket pkt0 = true :=
          validPacket_legacy_std ⟨_, _, _, rfl⟩
            (fun b0 br h0 => by
              simp only [pkt0, List.cons.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
              exact ⟨by decide, fun _ => by simp⟩)
            (fun h0 => by simp [pkt0] at h0) (fun _ _ _ hs0 => by simp [pkt0] at hs0)
            (fun _ rm0 hm => by
              simp only [pkt0, Option.some.injEq, Prod.mk.injEq] at hm
              rw [← hm.2]; rfl) hlen
        let desc := movupsDesc false true
        have hmat : PacketMatchesDesc pkt0 false false desc = true :=
          packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
            (by simp [desc, movupsDesc]; exact option_elim_const_true _)
            (Or.inr ⟨rfl, by decide, by decide⟩) rfl rfl rfl rfl
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_movups false true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.xmmR, .xmmB] := by
          simpa [desc, movupsDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hrex := rexr_of_legacy_mkRex hfin (by rfl : pkt0.spine = _)
        have hreg := hfin.2.2.2.1
        rw [show pkt0.modrm? = some (regLo3 r64d, .reg r64s) from rfl] at hreg
        have hpre := prefix_fields_of_final hfin; have hoszRep := hpre.2.2.2.1 _ _ _ rfl
        have hxdM :
            xedXmmRegMatches rd (xmmNames.getD (env₂.get "REXR" * 8 + env₂.get "REG") "XMM0") := by
          rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hd
        have hxsM :
            xedXmmRegMatches rs (xmmNames.getD (env₂.get "REXB" * 8 + env₂.get "RM") "XMM0") := by
          rw [hrex.2.2, hreg.2.2]; exact xmmToReg64_matches hs
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2⟩, rfl, hoszRep.1, trivial,
          o0, o1, hopsEq, ⟨_, ho0, hxdM⟩, ⟨_, ho1, hxsM⟩⟩
  | .avx (.xmm rd), .mem a =>
    unfold encodeMovups at h
    cases hd : xmmToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      simp only [hd] at h
      obtain ⟨_, _, hk⟩ := withRipEst_spec h (movups_mem_body_len_eq false r64d a)
      dsimp only [bind, Except.bind] at hk
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk; cases hk
      | ok ma =>
        rw [ha] at hk; simp only [Except.ok.injEq] at hk
        exact encodeMovups_mem_core false tail hd p hk.symm ha hrip
  | .mem a, .avx (.xmm rs) =>
    unfold encodeMovups at h
    cases hs : xmmToReg64? rs with
    | none => simp [hs] at h
    | some r64s =>
      simp only [hs] at h
      obtain ⟨_, _, hk⟩ := withRipEst_spec h (movups_mem_body_len_eq true r64s a)
      dsimp only [bind, Except.bind] at hk
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk; cases hk
      | ok ma =>
        rw [ha] at hk; simp only [Except.ok.injEq] at hk
        exact encodeMovups_mem_core true tail hs p hk.symm ha hrip
  | .mem _, .mem _ => simp [encodeMovups] at h

end LeanQbe.T.Amd64.AsmV2
