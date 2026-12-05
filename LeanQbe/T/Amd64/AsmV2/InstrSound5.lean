module

public import LeanQbe.T.Amd64.AsmV2.InstrSound4

/-!
# Per-Family Instruction Encoding Soundness, Part 5 (`InstrSound5`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves:
1. Kernel-checked descriptors & `hasFormSpec` for `BSWAP`, `RORX`, `MULX`,
   indirect `JMP`/`CALL`, `PUSH`, `POP`, `RET_NEAR`, `Jcc`, `JMP rel`, `CALL rel`.
2. Per-family `XedKrakenDecodeRel` soundness & unified `encodeNonBranchPacket_sound`.
   and unified `encodeNonBranchPacket_sound`.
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

theorem hasFormSpec_bswap : hasFormSpec bswapDesc = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in miscCtrlBranchDescs_ok_parts.1

theorem hasFormSpec_ret : hasFormSpec retDesc = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in miscCtrlBranchDescs_ok_parts.2.1

theorem hasFormSpec_callRel : hasFormSpec callRelDesc = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in miscCtrlBranchDescs_ok_parts.2.2.1

theorem hasFormSpec_pushPop (isPop : Bool) : hasFormSpec (pushPopDesc isPop) = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in (miscCtrlBranchDescs_ok_parts.2.2.2.1 isPop).1

theorem hasFormSpec_jmpRel (isShort : Bool) : hasFormSpec (jmpRelDesc isShort) = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in (miscCtrlBranchDescs_ok_parts.2.2.2.1 isShort).2.1

theorem hasFormSpec_rorx (w64 m : Bool) : hasFormSpec (rorxDesc w64 m) = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in
    ((miscCtrlBranchDescs_ok_parts.2.2.2.1 w64).2.2 m).1

theorem hasFormSpec_mulx (w64 m : Bool) : hasFormSpec (mulxDesc w64 m) = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in
    ((miscCtrlBranchDescs_ok_parts.2.2.2.1 w64).2.2 m).2.1

theorem hasFormSpec_ctrlInd (isCall m : Bool) : hasFormSpec (ctrlIndDesc isCall m) = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in
    ((miscCtrlBranchDescs_ok_parts.2.2.2.1 isCall).2.2 m).2.2

theorem hasFormSpec_jcc (cc : CondCode) (isShort : Bool) :
    hasFormSpec (jccDesc cc isShort) = true :=
  hasFormSpec_of_chunks _ chunksMiscCtrlBranch_in
    (miscCtrlBranchDescs_ok_parts.2.2.2.2 cc isShort)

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
      x.env.get "OSZ" = 0 ∧ x.env.get "EOSZ" = 3 ∧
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
      encodePacket_len_bounds (by simp [pkt])
        (by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
            (rex? := mkRex? false false false (regHi1 rr) false) (by decide)
          simp only [pkt, List.length_singleton, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
        (by simp [pkt, encodeImm])
        (fun _ => by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
            (rex? := mkRex? false false false (regHi1 rr) false) (by decide)
          simp only [pkt, encodeImm, List.length_singleton, List.length_nil,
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
          rw [← hm.2]; rfl) hlen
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
    have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 (by simp [ctrlIndDesc]) hoszRep.1
    have heosz : Width.W64 ≠ .W8 → env₂.get "EOSZ" = widthEosz .W64 := fun _ => he3
    obtain ⟨nm, hnm, hxm⟩ := roleOp_regB_matches (resolveReg64_spec hr) hrex.2.2 hmf.2.2 ho0 heosz
      (fun hbad => by cases hbad)
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, he3,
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
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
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
      encodePacket_len_bounds (by simp [pkt])
        (by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
            (rex? := mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false) (by decide)
          simp only [pkt, List.length_singleton, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          omega)
        (by simp [pkt, encodeImm])
        (fun _ => by
          have h1 := encodeSpine_legacy_length_le_2 (h66 := false) (hF3 := false)
            (rex? := mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false) (by decide)
          simp only [pkt, encodeImm, List.length_singleton, List.length_nil,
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
    have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 (by simp [ctrlIndDesc]) hoszRep.1
    have hmw : o0.width = "v" :=
      (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (ctrlIndDesc_memWidth ..)
    exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1,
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
      x.env.get "OSZ" = 0 ∧ x.env.get "EOSZ" = 3 ∧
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
  have he3 : env₂.get "EOSZ" = 3 := hfin.2.1 rfl hoszRep.1
  exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, he3,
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
    cases is2 <;> simpa [pkt, expectedEosz] using he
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
    cases h66 <;> simpa [pkt, expectedEosz] using he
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

/-! ## 4. Unified `encodeNonBranchPacket` Soundness -/

private theorem encodeAdxKind_sound {isO : Bool} {w : Width} {d : Reg w} {s : RegOrMem w}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : (do
      if w != Width.W32 && w != Width.W64 then throw "adcx/adox requires W32/W64"
      let rd ← resolveReg64 d
      withRipEst (fun rr => do
        let srm ← resolveRm rr 0 s
        let (x, b) := rmRexXB srm
        let rex := mkRex? (w == Width.W64) (regHi1 rd) x b false
        .ok { iclass := if isO then "ADOX" else "ADCX",
              spine := .legacy (!isO) isO rex,
              opcodes := [0x0F, 0x38, 0xF6], modrm? := some (regLo3 rd, srm) }) resRip) = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    (w = .W32 ∨ w = .W64) ∧
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      let ops := x.ops.filter (fun o => o.vis != "SUPP")
      x.len = (encodePacket p).length ∧ x.iclass = (if isO then "ADOX" else "ADCX") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = (if isO then 3 else 0) ∧
      x.env.get "OSZ" = (if isO then 0 else 1) ∧
      ∃ o0 o1, ops = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) ∧
        xedFixedRmMatches s o1 x.env pc (encodePacket p).length labels := by
  by_cases hw32_64 : w = .W32 ∨ w = .W64
  · have hok : (w != .W32 && w != .W64) = false := by
      rcases hw32_64 with rfl | rfl <;> decide
    rw [hok] at h; dsimp only at h
    cases hrd : resolveReg64 d with
    | error _ => rw [hrd] at h; cases h
    | ok rd =>
      rw [hrd] at h
      obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
        encodeAdxOp_sound (isO := isO) tail hw32_64 hrd h hrip
      exact ⟨hw32_64, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
        o0, o1, hopsEq, ho0M, ho1M⟩
  · have hbad : (w != .W32 && w != .W64) = true := by
      cases w with
      | W8 => decide | W16 => decide
      | W32 => exact absurd (Or.inl rfl) hw32_64 | W64 => exact absurd (Or.inr rfl) hw32_64
    dsimp only [bind, Except.bind] at h
    rw [hbad] at h; cases h

theorem encodeNonBranchPacket_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {ins : Instr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeNonBranchPacket resRip ins = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length ins pc labels := by
  cases ins with
  | avx _ _ _ => unfold encodeNonBranchPacket at h; cases h
  | regular aw w op =>
    cases aw with
    | W8 | W16 | W32 => unfold encodeNonBranchPacket at h; cases h
    | W64 =>
      cases op with
      | add d s | or d s | adc d s | sbb d s | and d s | sub d s | xor d s | cmp d s =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAluOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | not d | neg d | mul d | imul1 d | div d | idiv d | inc d | dec d =>
        unfold encodeNonBranchPacket at h
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
          encodeRmGrp_sound tail (by decide)
            (fun m => hasFormSpec_rmGrp (w == .W8) m (by simp)) (by decide) (by decide) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, hopsEq, ho0M⟩
      | rol d c | ror d c | shl d c | shr d c | sar d c =>
        unfold encodeNonBranchPacket at h
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeShiftOp_sound tail (by decide)
            (fun w8 m ic io => hasFormSpec_shift w8 m ic io (by simp)) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | shld d s c | shrd d s c =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw8, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeDoubleShiftOp_sound tail (by decide)
            (fun m ic => hasFormSpec_doubleShift m ic (by simp)) (by decide) (by decide) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | shlx d s1 s2 | sarx d s1 s2 | shrx d s1 s2 =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeBmi2ShiftOp_sound tail (by decide)
            (fun m => hasFormSpec_bmi2 (w == .W64) m (by decide)) h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | popcnt d s | tzcnt d s | lzcnt d s =>
        unfold encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8; cases h
        · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
          simp only [hw8f, Bool.false_eq_true, ↓reduceIte] at h
          cases hrd : resolveReg64 d with
          | error _ => rw [hrd] at h; cases h
          | ok rd =>
            rw [hrd] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
              encodeBitcntOp_sound tail (by decide) (fun m => hasFormSpec_bitcnt m (by simp))
                (by decide) hw8 hrd h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
              o0, o1, hopsEq, ho0M, ho1M⟩
      | adcx d s =>
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAdxKind_sound (isO := false) tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | adox d s =>
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeAdxKind_sound (isO := true) tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | mov d s =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeMovOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | movsx d s =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hp, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, hopsEq, ho0M, hdR, ho1M⟩ :=
          encodeMovsxOp_sound tail h hrip
        cases d with
        | reg _ =>
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hp, hic, hosz,
            o0, o1, hopsEq, ho0M, trivial, ho1M⟩
        | mem _ => exact False.elim hdR
      | movzx d s =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hp, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, hopsEq, ho0M, hdR, ho1M⟩ :=
          encodeMovzxOp_sound tail h hrip
        cases d with
        | reg _ =>
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hp, hic, hosz,
            o0, o1, hopsEq, ho0M, trivial, ho1M⟩
        | mem _ => exact False.elim hdR
      | setcc cc d =>
        unfold encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8
          have hwf : (Width.W8 != .W8) = false := rfl
          rw [hwf] at h
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
            encodeSetccPacket_sound tail h hrip
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, o0, hopsEq, ho0M⟩
        · have hbad : (w != .W8) = true := by simp [bne, width_beq_false_of_ne hw8]
          simp only [hbad, ↓reduceIte] at h; cases h
      | cmovcc cc d s =>
        unfold encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8; cases h
        · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
          simp only [hw8f, Bool.false_eq_true, ↓reduceIte] at h
          cases hrd : resolveReg64 d with
          | error _ => rw [hrd] at h; cases h
          | ok rd =>
            rw [hrd] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
              encodeCmovccPacket_sound tail hw8 hrd h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
              o0, o1, hopsEq, ho0M, ho1M⟩
      | lea d a =>
        unfold encodeNonBranchPacket at h
        dsimp only [bind, Except.bind] at h
        by_cases hw8 : w = .W8
        · subst hw8; cases h
        · have hw8f : (w == .W8) = false := width_beq_false_of_ne hw8
          simp only [hw8f, Bool.false_eq_true, ↓reduceIte] at h
          cases hrd : resolveReg64 d with
          | error _ => rw [hrd] at h; cases h
          | ok rd =>
            rw [hrd] at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
              encodeLeaPacket_sound tail hw8 hrd h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz,
              o0, o1, hopsEq, ho0M, ho1M⟩
      | test a b =>
        obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, o1, hopsEq, ho0M, ho1M⟩ :=
          encodeTestOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hic, hosz, o0, o1, hopsEq, ho0M, ho1M⟩
      | imul b1 d s =>
        cases b1 with
        | some _ => unfold encodeNonBranchPacket at h; cases h
        | none =>
          cases d with
          | mem _ => unfold encodeNonBranchPacket at h; cases h
          | reg dr =>
            unfold encodeNonBranchPacket at h
            obtain ⟨hw8, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, hrest⟩ :=
              encodeImul2Op_sound tail h hrip
            cases s with
            | regOrMem _ =>
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz, hrest⟩
            | imm _ =>
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw8, hic, hosz, hrest⟩
      | bswap d =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, o0, hopsEq, ho0M⟩ :=
          encodeBswapOp_sound tail h
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz, o0, hopsEq, ho0M⟩
      | rorx d s c =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, n, hopsEq, ho0M, ho1M, hev, hge, hlt, ho2Eq⟩ :=
          encodeRorxOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, n, hopsEq, ho0M, ho1M, hev, hge, hlt, ho2Eq⟩
      | mulx hi lo s =>
        unfold encodeNonBranchPacket at h
        obtain ⟨hw, x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
            o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩ :=
          encodeMulxOp_sound tail h hrip
        exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, hw, hic, hosz,
          o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
      | jmp tgt =>
        cases tgt with
        | rel _ => unfold encodeNonBranchPacket at h; cases h
        | reg r =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodeCtrlRegInd_sound false h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
        | mem a =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
                o0, m, hopsEq, hm, hxm, hmw⟩ :=
              encodeCtrlMemInd_sound false tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz,
              o0, m, hopsEq, hm, hxm, hmw⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
      | call tgt =>
        cases tgt with
        | rel _ => unfold encodeNonBranchPacket at h; cases h
        | reg r =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodeCtrlRegInd_sound true h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
        | mem a =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
                o0, m, hopsEq, hm, hxm, hmw⟩ :=
              encodeCtrlMemInd_sound true tail h hrip
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz,
              o0, m, hopsEq, hm, hxm, hmw⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
      | push opd =>
        cases opd with
        | imm _ => unfold encodeNonBranchPacket at h; cases h
        | regOrMem rm =>
          cases rm with
          | mem _ => unfold encodeNonBranchPacket at h; cases h
          | reg r =>
            unfold encodeNonBranchPacket at h
            by_cases hw64 : w = .W64
            · subst hw64
              simp only at h
              obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                  o0, nm, hopsEq, hnm, hxm⟩ :=
                encodePushPop_sound false h tail
              exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩
            · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
              simp only [hbad, ↓reduceIte] at h; cases h
      | pop dst =>
        cases dst with
        | mem _ => unfold encodeNonBranchPacket at h; cases h
        | reg r =>
          unfold encodeNonBranchPacket at h
          by_cases hw64 : w = .W64
          · subst hw64
            simp only at h
            obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3,
                o0, nm, hopsEq, hnm, hxm⟩ :=
              encodePushPop_sound true h tail
            exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3,
              o0, nm, hopsEq, hnm, hxm⟩
          · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
            simp only [hbad, ↓reduceIte] at h; cases h
      | ret =>
        unfold encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          simp only at h
          cases h
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz, he3, hops0⟩ :=
            encodeRet_sound tail
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, hic, hosz, he3, hops0⟩
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [hbad, ↓reduceIte] at h; cases h
      | prefetch hint a =>
        unfold encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          simp only at h
          obtain ⟨x, hxd, hl, hic, hasz, hseg, hlock, hrep, hosz,
              o0, m, hopsEq, hm, hmw, hxm⟩ :=
            encodePrefetch_sound hint tail h hrip
          exact ⟨x, hxd, hl, ⟨hasz, hseg, hlock, hrep⟩, rfl, by cases hint <;> exact hic, hosz,
            o0, m, hopsEq, hm, hmw, hxm⟩
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [hbad, ↓reduceIte] at h; cases h
      | nop len =>
        unfold encodeNonBranchPacket at h
        by_cases hw64 : w = .W64
        · subst hw64
          simp only at h
          exact encodeNop_sound tail h
        · have hbad : (w != .W64) = true := by simp [bne, width_beq_false_of_ne hw64]
          simp only [hbad, ↓reduceIte] at h; cases h
      | jcc _ _ | movs _ | stos _ | rcl _ _ | rcr _ _ | cld | std | nopalign _ _ =>
        unfold encodeNonBranchPacket at h; cases h

end LeanQbe.T.Amd64.AsmV2
