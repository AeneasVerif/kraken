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

open Kraken.X64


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

@[simp] theorem rorxDesc_roles (w64 m : Bool) :
    rolesHasVec (rorxDesc w64 m).roles = false ∧ rolesUseYmm (rorxDesc w64 m).roles = false := by
  cases w64 <;> cases m <;> decide

@[simp] theorem mulxDesc_roles (w64 m : Bool) :
    rolesHasVec (mulxDesc w64 m).roles = false ∧ rolesUseYmm (mulxDesc w64 m).roles = false := by
  cases w64 <;> cases m <;> decide

@[simp] theorem ctrlIndDesc_roles (c m : Bool) :
    rolesHasVec (ctrlIndDesc c m).roles = false := by
  cases c <;> cases m <;> rfl

@[simp] theorem pushPopDesc_roles (p : Bool) :
    rolesHasVec (pushPopDesc p).roles = false := by
  cases p <;> rfl

@[simp] theorem jccDesc_roles (cc : CondCode) (s : Bool) :
    rolesHasVec (jccDesc cc s).roles = false := by
  cases s <;> rfl

@[simp] theorem jmpRelDesc_roles (s : Bool) :
    rolesHasVec (jmpRelDesc s).roles = false := by
  cases s <;> rfl

@[expose] def nop90Desc : XedFormDesc :=
  ⟨⟨"NOP", false, [0x90], none, none, none, none, false, none, 0, .none⟩,
    0, false, false, false, []⟩

@[expose] def nop0f1fMemDesc : XedFormDesc :=
  ⟨⟨"NOP", false, [0x0F, 0x1F], none, some false, none, none, false, none, 0, .none⟩,
    1, false, false, false, [.mem]⟩

@[expose] def movupsDesc (isStore isReg : Bool) : XedFormDesc :=
  ⟨⟨"MOVUPS", false, [0x0F, if isStore then 0x11 else 0x10], none, some isReg, none,
      some false, false, none, 0, .none⟩,
    1, false, false, false,
    if isStore then (if isReg then [.xmmB, .xmmR] else [.mem, .xmmR])
    else (if isReg then [.xmmR, .xmmB] else [.xmmR, .mem])⟩

@[expose] def prefetchDesc (hint : PrefetchLevel) : XedFormDesc :=
  ⟨⟨match hint with | .t0 => "PREFETCHT0" | _ => "PREFETCHT1",
      false, [0x0F, 0x18], none, some false,
      some (match hint with | .t0 => 1 | _ => 2), none, false, none, 0, .none⟩,
    1, false, false, false, [.mem]⟩

@[simp] theorem prefetchDesc_iclass_ne_adx (hint : PrefetchLevel) :
    ((prefetchDesc hint).key.iclass == "ADCX") = false ∧
    ((prefetchDesc hint).key.iclass == "ADOX") = false ∧
    rolesHasVec (prefetchDesc hint).roles = false := by
  cases hint <;> decide

private theorem chunk17Descs_ok :
    (let c := [ruleChunk17]
     hasFormInChunks c nop90Desc &&
     hasFormInChunks c nop0f1fMemDesc &&
     hasFormInChunks c (prefetchDesc .t0) &&
     hasFormInChunks c (prefetchDesc .t1) &&
     [false, true].all (fun s => [false, true].all (fun r =>
       hasFormInChunks c (movupsDesc s r)))) = true := by decide

private theorem hasFormSpec_chunk17 {d : XedFormDesc}
    (h : hasFormInChunks [ruleChunk17] d = true) : hasFormSpec d = true :=
  hasFormSpec_of_chunks [ruleChunk17] (fun _ hc => by
    cases List.mem_singleton.mp hc
    unfold ruleChunksList; repeat first | exact List.Mem.head _ | apply List.Mem.tail) h

private theorem chunk17Descs_unpacked :
    let c := [ruleChunk17]
    hasFormInChunks c nop90Desc = true ∧ hasFormInChunks c nop0f1fMemDesc = true ∧
    hasFormInChunks c (prefetchDesc .t0) = true ∧ hasFormInChunks c (prefetchDesc .t1) = true ∧
    ∀ s r : Bool, hasFormInChunks c (movupsDesc s r) = true := by
  have h := chunk17Descs_ok
  simp only [Bool.and_eq_true, List.all_eq_true, ball_false_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem hasFormSpec_nop90 : hasFormSpec nop90Desc = true :=
  hasFormSpec_chunk17 chunk17Descs_unpacked.1

private theorem hasFormSpec_nop0f1fMem : hasFormSpec nop0f1fMemDesc = true :=
  hasFormSpec_chunk17 chunk17Descs_unpacked.2.1

theorem hasFormSpec_prefetch (hint : PrefetchLevel) : hasFormSpec (prefetchDesc hint) = true := by
  cases hint with
  | t0 => exact hasFormSpec_chunk17 chunk17Descs_unpacked.2.2.1
  | _ => exact hasFormSpec_chunk17 chunk17Descs_unpacked.2.2.2.1

private theorem hasFormSpec_movups (isStore isReg : Bool) :
    hasFormSpec (movupsDesc isStore isReg) = true :=
  hasFormSpec_chunk17 (chunk17Descs_unpacked.2.2.2.2 isStore isReg)

private theorem miscCtrlBranchDescs_ok :
    (let c := [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]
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
       [true, false].all (fun s => hasFormInChunks c (jccDesc cc s)))) = true := by decide

private theorem hasFormSpec_chunks6 {d : XedFormDesc}
    (h : hasFormInChunks
      [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16] d = true) :
    hasFormSpec d = true :=
  hasFormSpec_of_chunks
    [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16] (fun _ hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold ruleChunksList; repeat first | exact List.Mem.head _ | apply List.Mem.tail)) h

private theorem miscCtrlBranchDescs_unpacked :
    let c := [ruleChunk6, ruleChunk7, ruleChunk9, ruleChunk14, ruleChunk15, ruleChunk16]
    hasFormInChunks c bswapDesc = true ∧ hasFormInChunks c retDesc = true ∧
    hasFormInChunks c callRelDesc = true ∧
    (∀ a : Bool, hasFormInChunks c (pushPopDesc a) = true ∧
      hasFormInChunks c (jmpRelDesc a) = true ∧
      ∀ b : Bool, hasFormInChunks c (rorxDesc a b) = true ∧
        hasFormInChunks c (mulxDesc a b) = true ∧
        hasFormInChunks c (ctrlIndDesc a b) = true) ∧
    (∀ cc : CondCode, ∀ s : Bool, hasFormInChunks c (jccDesc cc s) = true) := by
  have h := miscCtrlBranchDescs_ok
  simp only [Bool.and_eq_true, List.all_eq_true, ball_false_true, ball_true_false,
    ball_allConds] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2,
    fun a => ⟨(h.1.2 a).1.1, (h.1.2 a).1.2, fun b => ⟨((h.1.2 a).2 b).1.1, ((h.1.2 a).2 b).1.2,
      ((h.1.2 a).2 b).2⟩⟩, h.2⟩

theorem hasFormSpec_bswap : hasFormSpec bswapDesc = true :=
  hasFormSpec_chunks6 miscCtrlBranchDescs_unpacked.1
theorem hasFormSpec_ret : hasFormSpec retDesc = true :=
  hasFormSpec_chunks6 miscCtrlBranchDescs_unpacked.2.1
theorem hasFormSpec_callRel : hasFormSpec callRelDesc = true :=
  hasFormSpec_chunks6 miscCtrlBranchDescs_unpacked.2.2.1
theorem hasFormSpec_pushPop (isPop : Bool) : hasFormSpec (pushPopDesc isPop) = true :=
  hasFormSpec_chunks6 (miscCtrlBranchDescs_unpacked.2.2.2.1 isPop).1
theorem hasFormSpec_jmpRel (isShort : Bool) : hasFormSpec (jmpRelDesc isShort) = true :=
  hasFormSpec_chunks6 (miscCtrlBranchDescs_unpacked.2.2.2.1 isShort).2.1
theorem hasFormSpec_rorx (w64 m : Bool) : hasFormSpec (rorxDesc w64 m) = true :=
  hasFormSpec_chunks6 ((miscCtrlBranchDescs_unpacked.2.2.2.1 w64).2.2 m).1
theorem hasFormSpec_mulx (w64 m : Bool) : hasFormSpec (mulxDesc w64 m) = true :=
  hasFormSpec_chunks6 ((miscCtrlBranchDescs_unpacked.2.2.2.1 w64).2.2 m).2.1
theorem hasFormSpec_ctrlInd (isCall m : Bool) : hasFormSpec (ctrlIndDesc isCall m) = true :=
  hasFormSpec_chunks6 ((miscCtrlBranchDescs_unpacked.2.2.2.1 isCall).2.2 m).2.2
theorem hasFormSpec_jcc (cc : CondCode) (isShort : Bool) :
    hasFormSpec (jccDesc cc isShort) = true :=
  hasFormSpec_chunks6 (miscCtrlBranchDescs_unpacked.2.2.2.2 cc isShort)

private theorem rorxDesc_memWidth (w64 isMem : Bool) :
    descExpectedMemWidth (rorxDesc w64 isMem) = (if w64 then "q" else "d") := by
  cases w64 <;> cases isMem <;> rfl
private theorem mulxDesc_memWidth (w64 isMem : Bool) :
    descExpectedMemWidth (mulxDesc w64 isMem) = (if w64 then "q" else "d") := by
  cases w64 <;> cases isMem <;> rfl
private theorem ctrlIndDesc_memWidth (isCall isMem : Bool) :
    descExpectedMemWidth (ctrlIndDesc isCall isMem) = "v" := by cases isCall <;> cases isMem <;> rfl
private theorem prefetchDesc_memWidth (hint : PrefetchLevel) :
    descExpectedMemWidth (prefetchDesc hint) = "mprefetch" := by cases hint <;> rfl
private theorem movupsDesc_memWidth (isStore isReg : Bool) :
    descExpectedMemWidth (movupsDesc isStore isReg) = "ps" := by
  cases isStore <;> cases isReg <;> rfl
private theorem movupsDesc_isRefining66 (isStore isReg : Bool) :
    isRefining66Iclass (movupsDesc isStore isReg).key.iclass = false := by
  cases isStore <;> cases isReg <;> rfl

/-! ## 1b. Shared CPS Decode & Validation Helpers -/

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

private theorem width_w32_or_w64_of_guard {w : Width}
    (h : (w != .W32 && w != .W64) = false) : w = .W32 ∨ w = .W64 := by
  cases w with
  | W8 | W16 => cases h
  | W32 => exact Or.inl rfl
  | W64 => exact Or.inr rfl

private theorem withRipEst_bind_rm_cps {w : Width} {rm : RegOrMem w}
    {body : Rm → Except String EncPacket}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (hinv : RipLenInv (fun rr => resolveRm rr 0 rm >>= body))
    (h : withRipEst (fun rr => resolveRm rr 0 rm >>= body) resRip = .ok p) {P : Prop}
    (k : ∀ r, resolveRm (fun _ disp => resRip (encodePacket p).length disp) 0 rm = .ok r →
      body r = .ok p → P) : P := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h hinv; exact except_bind_ok_cps hk k

private theorem withRipEst_bind_mem_cps {a : AddrExpr}
    {body : MemAddr → Except String EncPacket}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (hinv : RipLenInv (fun rr => resolveMemAddr rr 0 a >>= body))
    (h : withRipEst (fun rr => resolveMemAddr rr 0 a >>= body) resRip = .ok p) {P : Prop}
    (k : ∀ ma, resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a = .ok ma →
      body ma = .ok p → P) : P := by
  obtain ⟨_, _, hk⟩ := withRipEst_spec h hinv; exact except_bind_ok_cps hk k

private theorem imm_none_ne_u64 : ∀ v, Imm.none ≠ .u64 v := fun _ h => nomatch h

private theorem valid_legacy_2op_rm_eq {p : EncPacket} {ic : String}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)} {b1 : UInt8} {g : BitVec 3}
    {rm : Rm} (hp : p = EncPacket.mk ic (.legacy h66 hF3 rex?) [0x0F, b1] none (some (g, rm)) .none)
    (hrm : validRm rm = true) : validPacket p = true := by
  subst hp; exact validPacket_legacy_2op_rm ⟨h66, hF3, rex?, rfl⟩ rfl rfl rfl hrm
    (encodePacket_len_bounds_legacy_2 rfl (Nat.le_succ _) (Nat.le_refl _) imm_none_ne_u64)

private theorem valid_legacy_1op_rm_eq {p : EncPacket} {ic : String}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)} {b0 : UInt8} {g : BitVec 3}
    {rm : Rm} (hp : p = EncPacket.mk ic (.legacy h66 hF3 rex?) [b0] none (some (g, rm)) .none)
    (hhead : isOpcodeHeadByte b0 = true) (hne0f : b0 ≠ 0x0F) (hrm : validRm rm = true) :
    validPacket p = true := by
  subst hp; exact validPacket_legacy_1op_rm ⟨h66, hF3, rex?, rfl⟩ rfl rfl rfl hhead hne0f hrm
    (encodePacket_len_bounds_legacy_2 rfl (Nat.le_refl _) (Nat.le_succ _) imm_none_ne_u64)

private theorem valid_vex3_1op_rm_eq {p : EncPacket} {ic : String}
    {r x b w : Bool} {map : BitVec 5} {vvvv : BitVec 4} {pp : BitVec 2}
    {opc : UInt8} {g : BitVec 3} {rm : Rm} {imm : Imm}
    (hp : p = EncPacket.mk ic (.vex3 r x b map w vvvv pp) [opc] none (some (g, rm)) imm)
    (himm : (encodeImm imm).length ≤ 1) (hrm : validRm rm = true) : validPacket p = true := by
  subst hp
  exact validPacket_vex3_std ⟨r, x, b, map, w, vvvv, pp, rfl⟩ (fun h => nomatch h) rfl
    (fun _ _ hm => by cases Prod.mk.inj (Option.some.inj hm) |>.2; exact hrm)
    (encodePacket_len_bounds (Nat.le_refl _) (Nat.le_succ _)
      (Nat.le_trans himm (by decide))
      (fun _ => Nat.le_trans (Nat.add_le_add_left himm 4) (by decide)))

private theorem decode_w_cps {p : EncPacket} {d : XedFormDesc} (tail : List UInt8)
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

private theorem decode_cps {p : EncPacket} {d : XedFormDesc} (tail : List UInt8)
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

private theorem mk_vex3_decoded {p : EncPacket} {d : XedFormDesc} {form : XedForm}
    {env : FieldEnv} {r x b w : Bool} {map : BitVec 5} {vvvv : BitVec 4} {pp : BitVec 2}
    {ic : String} {tail : List UInt8} {Q : XedDecodedInst → Prop}
    (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
      { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
        env := env, ops := evalFormOperands form env })
    (hfin : FinalEnvAt p d false false env)
    (hsp : p.spine = .vex3 r x b map w vvvv pp) (hic : d.key.iclass = ic)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false)
    (hnoVec66 : (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) = false)
    (hQ : Q
      { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
        env := env, ops := evalFormOperands form env }) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧ Q x := by
  have hpre := prefix_fields_of_final hfin hnoAdx hnoVec66
  have hoszRep := hpre.2.2.2.2 r x b map w vvvv pp hsp
  exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2, hoszRep.1, hQ⟩

private theorem regR_fixedW_matches {w : Width} {r : Reg w} {rd : Reg64} {env : FieldEnv}
    {o : XedDecOp} (hw : w = .W32 ∨ w = .W64) (hr : resolveReg64 r = .ok rd)
    (ho : RoleOpMatches env (if w == .W64 then .reg64R else .reg32R) o)
    (hrx : env.get "REXR" = if regHi1 rd then 1 else 0) (hrg : env.get "REG" = (regLo3 rd).toNat) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  rcases hw with rfl | rfl
  · exact roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hr) ⟨rfl, ho, hrx, hrg⟩
  · exact roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hr) ⟨rfl, ho, hrx, hrg⟩

private theorem regN_fixedW_matches {w : Width} {r : Reg w} {rd : Reg64} {env : FieldEnv}
    {o : XedDecOp} (hw : w = .W32 ∨ w = .W64) (hr : resolveReg64 r = .ok rd)
    (ho : RoleOpMatches env (if w == .W64 then .reg64N else .reg32N) o)
    (hd3 : env.get "VEXDEST3" = ((15 - (encReg64 rd).toNat) / 8) % 2)
    (hd210 : env.get "VEXDEST210" = (15 - (encReg64 rd).toNat) % 8) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  rcases hw with rfl | rfl
  · exact roleOp_reg_fixedW_matches (role := .reg32N) (resolveReg64_spec hr) ⟨rfl, ho, hd3, hd210⟩
  · exact roleOp_reg_fixedW_matches (role := .reg64N) (resolveReg64_spec hr) ⟨rfl, ho, hd3, hd210⟩

/-! ## 2. `BSWAP`, `RORX`, and `MULX` Soundness -/

private theorem valid_bswap_eq {p : EncPacket} {w : Width} {rd : Reg64}
    (hp : p = EncPacket.mk "BSWAP"
      (.legacy false false (mkRex? (w == .W64) false false (regHi1 rd) false))
      [0x0F] (some (0xC8, rd)) none .none) :
    validPacket p = true ∧ PacketMatchesDesc p false false bswapDesc = true := by
  subst hp
  refine ⟨validPacket_legacy_0f_srm ⟨_, _, _, rfl⟩ rfl
      ⟨0xC8, rd, rfl, by cases rd <;> decide, by cases rd <;> decide, by decide, by decide⟩ rfl
      (encodePacket_len_bounds_legacy_2 rfl (Nat.le_succ _) (Nat.le_refl _) imm_none_ne_u64),
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
      (option_elim_const_true _) (Or.inl rfl) rfl rfl rfl rfl⟩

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
        (∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm) :=
  except_guard_ok_cps h fun hok h => except_bind_ok_cps h fun rd hrd hk => by
    have hw32_64 := width_w32_or_w64_of_guard hok
    have hp := (Except.ok.inj hk).symm
    have hv := valid_bswap_eq hp
    have hsp := congrArg EncPacket.spine hp
    have hspEq : p.spine = .legacy (w == .W16) false
        (mkRex? (w == .W64) false false (regHi1 rd) (rmNeed8 w (.reg rd) || false)) := by
      rcases hw32_64 with rfl | rfl <;> exact hsp
    have hw8f : (w == .W8) = false := by rcases hw32_64 with rfl | rfl <;> rfl
    exact ⟨hw32_64, decode_cps tail hasFormSpec_bswap hv.1 hv.2
      fun _ env₂ hxd hfin hroles =>
      ops1_cps env₂ hroles fun o0 hopsEq ho0 =>
        mk_legacy_decoded hxd hfin hsp rfl rfl rfl rfl
          ⟨o0, hopsEq, regSBMatches_of_mkRex hfin rfl rfl hspEq (congrArg EncPacket.srm? hp) hrd
            (by rw [hw8f]; exact ho0) rfl rfl⟩⟩

theorem rorx_body_len_eq (w : Width) (rd : Reg64) (s : RegOrMem w) (imm : BitVec 8) :
    RipLenInv (fun rr => do
      let srm ← resolveRm rr 0 s
      let (x, b) := rmRexXB srm
      @Except.ok String EncPacket
        { iclass := "RORX", spine := .vex3 (regHi1 rd) x b 3#5 (w == Width.W64) 0#4 3#2,
          opcodes := [0xF0], modrm? := some (regLo3 rd, srm), imm := .u8 imm }) :=
  ripLenInv_resolveRm_pure s _ (fun _ _ _ _ => rfl) ⟨regLo3 rd, fun _ => rfl⟩

private theorem pmd_rorx {p : EncPacket} {w : Width} {rd : Reg64} {pS : Rm} {imm : BitVec 8}
    (hp : p = EncPacket.mk "RORX"
      (.vex3 (regHi1 rd) (rmRexXB pS).1 (rmRexXB pS).2 3#5 (w == .W64) 0#4 3#2)
      [0xF0] none (some (regLo3 rd, pS)) (.u8 imm)) :
    PacketMatchesDesc p false false (rorxDesc (w == .W64) (isMemRm pS)) = true := by
  subst hp
  exact packetMatchesDesc_vex3 rfl rfl rfl rfl rfl rfl (by cases (w == .W64) <;> rfl) rfl
    (Or.inr rfl) (Or.inl rfl) rfl rfl (by cases pS <;> rfl) rfl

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
        evalConstInt c = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat :=
  except_guard_ok_cps h fun hok h => except_bind_ok_cps h fun rd hrd h =>
    except_bind_ok_cps h fun imm him h =>
    withRipEst_bind_rm_cps (rorx_body_len_eq w rd s imm) h fun pS hs hk => by
      have hw32_64 := width_w32_or_w64_of_guard hok
      obtain ⟨n, hev, hge, hlt, hvn⟩ := resolveImm8Const_spec him
      have hp := (Except.ok.inj hk).symm
      have hsp := congrArg EncPacket.spine hp
      have hmod := congrArg EncPacket.modrm? hp
      have hrolesW := rorxDesc_roles (w == .W64) (isMemRm pS)
      refine ⟨hw32_64, decode_w_cps tail (hasFormSpec_rorx _ _)
        (valid_vex3_1op_rm_eq hp (Nat.le_refl _) (validRm_of_resolveRm hs)) (pmd_rorx hp)
        fun _ env₂ hxd hfin hroles hfw =>
        ops3_cps env₂ hroles fun o0 o1 o2 hopsEq ho0 ho1 ho2 =>
          mk_vex3_decoded hxd hfin hsp rfl rfl (by rw [hrolesW.1]; rfl) ?_⟩
      have hvf := vex3_fields_of_final hfin rfl rfl hsp
      have hmf := hfin.2.2.2.1; rw [hmod] at hmf
      rcases ho2 with ⟨ivVal, hivEq, huimm⟩
      have himmU := hfin.2.2.2.2.2; rw [ImmEnvAt, congrArg EncPacket.imm hp] at himmU
      exact ⟨o0, o1, o2, n, hopsEq,
        regR_fixedW_matches hw32_64 hrd ho0 hvf.2.1 hmf.2.1,
        rmMatches_of_fixedW_vex3 hfin rfl rfl hw32_64 rfl hsp hmod hs ho1
          (fun _ _ mem hm =>
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (rorxDesc_memWidth ..))
          hrip (rolesUseZmm_of_rolesHasVec_false hrolesW.1),
        hev, hge, hlt, by rw [hivEq, huimm, himmU.1, hvn]⟩

theorem mulx_body_len_eq (w : Width) (rhi rlo : Reg64) (s : RegOrMem w) :
    RipLenInv (fun rr => do
      let srm ← resolveRm rr 0 s
      let (x, b) := rmRexXB srm
      @Except.ok String EncPacket
        { iclass := "MULX",
          spine := .vex3 (regHi1 rhi) x b 2#5 (w == Width.W64) (encReg64 rlo) 3#2,
          opcodes := [0xF6], modrm? := some (regLo3 rhi, srm) }) :=
  ripLenInv_resolveRm_pure s _ (fun _ _ _ _ => rfl) ⟨regLo3 rhi, fun _ => rfl⟩

private theorem pmd_mulx {p : EncPacket} {w : Width} {rhi rlo : Reg64} {pS : Rm}
    (hp : p = EncPacket.mk "MULX"
      (.vex3 (regHi1 rhi) (rmRexXB pS).1 (rmRexXB pS).2 2#5 (w == .W64) (encReg64 rlo) 3#2)
      [0xF6] none (some (regLo3 rhi, pS)) .none) :
    PacketMatchesDesc p false false (mulxDesc (w == .W64) (isMemRm pS)) = true := by
  subst hp
  exact packetMatchesDesc_vex3 rfl rfl rfl rfl rfl rfl (by cases (w == .W64) <;> rfl) rfl
    (Or.inl rfl) (Or.inl rfl) rfl rfl (by cases pS <;> rfl) rfl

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
        xedFixedRmMatches s o2 x.env pc (encodePacket p).length labels :=
  except_guard_ok_cps h fun hok h => except_bind_ok_cps h fun rhi hhi h =>
    except_bind_ok_cps h fun rlo hlo h =>
    withRipEst_bind_rm_cps (mulx_body_len_eq w rhi rlo s) h fun pS hs hk => by
      have hw32_64 := width_w32_or_w64_of_guard hok
      have hp := (Except.ok.inj hk).symm
      have hsp := congrArg EncPacket.spine hp
      have hmod := congrArg EncPacket.modrm? hp
      have hrolesW := mulxDesc_roles (w == .W64) (isMemRm pS)
      refine ⟨hw32_64, decode_w_cps tail (hasFormSpec_mulx _ _)
        (valid_vex3_1op_rm_eq hp (Nat.zero_le _) (validRm_of_resolveRm hs)) (pmd_mulx hp)
        fun _ env₂ hxd hfin hroles hfw =>
        ops3_cps env₂ hroles fun o0 o1 o2 hopsEq ho0 ho1 ho2 =>
          mk_vex3_decoded hxd hfin hsp rfl rfl (by rw [hrolesW.1]; rfl) ?_⟩
      have hvf := vex3_fields_of_final hfin rfl rfl hsp
      have hmf := hfin.2.2.2.1; rw [hmod] at hmf
      exact ⟨o0, o1, o2, hopsEq,
        regR_fixedW_matches hw32_64 hhi ho0 hvf.2.1 hmf.2.1,
        regN_fixedW_matches hw32_64 hlo ho1 hvf.2.2.2.2.1 hvf.2.2.2.2.2,
        rmMatches_of_fixedW_vex3 hfin rfl rfl hw32_64 rfl hsp hmod hs ho2
          (fun _ _ mem hm =>
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (mulxDesc_memWidth ..))
          hrip (rolesUseZmm_of_rolesHasVec_false hrolesW.1)⟩

/-! ## 3. Indirect `JMP`/`CALL`, `PUSH`, `POP`, `RET_NEAR` Soundness -/

private theorem pmd_ctrlInd {p : EncPacket} {isCall : Bool} {rm : Rm}
    {rex? : Option (Bool × Bool × Bool × Bool)}
    (hp : p = EncPacket.mk (if isCall then "CALL_NEAR" else "JMP")
      (.legacy false false rex?) [0xFF] none (some (if isCall then 2#3 else 4#3, rm)) .none) :
    PacketMatchesDesc p false false (ctrlIndDesc isCall (isMemRm rm)) = true := by
  subst hp
  exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
    (option_elim_const_true _) (Or.inr ⟨rfl, (fun h => nomatch h), (fun h => nomatch h)⟩)
    rfl rfl (by cases isCall <;> cases rm <;> rfl) rfl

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
        o0.reg? = some nm ∧ xedRegMatches r nm :=
  except_bind_ok_cps h fun rr hr hk => by
    have hp := (Except.ok.inj hk).symm
    have hsp := congrArg EncPacket.spine hp
    refine decode_cps tail (hasFormSpec_ctrlInd isCall false)
      (valid_legacy_1op_rm_eq hp rfl (by decide) rfl) (pmd_ctrlInd hp)
      fun _ env₂ hxd hfin hroles =>
      ops1_cps env₂ hroles fun o0 hopsEq ho0 =>
        mk_legacy_decoded hxd hfin hsp rfl rfl (by cases isCall <;> rfl)
          (by rw [ctrlIndDesc_roles]; rfl) ?_
    have hrex := rexr_of_legacy_mkRex hfin hsp
    have hmf := hfin.2.2.2.1; rw [congrArg EncPacket.modrm? hp] at hmf
    have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin hsp
    have he3 : env₂.get "EOSZ" = 3 :=
      hfin.2.1 rfl ((prefix_fields_of_final hfin (by cases isCall <;> rfl)
        (by rw [ctrlIndDesc_roles]; rfl)).2.2.2.1 _ _ _ hsp).1
    obtain ⟨nm, hnm, hxm⟩ := roleOp_regB_matches (resolveReg64_spec hr) hrex.2.2 hmf.2.2 ho0
      (fun _ => he3) (fun hbad => nomatch hbad)
    exact ⟨hp66, he3, o0, nm, hopsEq, hnm, hxm⟩

theorem ctrlMemInd_body_len_eq (isCall : Bool) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := if isCall then "CALL_NEAR" else "JMP",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0xFF], modrm? := some (if isCall then 2#3 else 4#3, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨if isCall then 2#3 else 4#3, fun _ => rfl⟩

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
        xedMemWidthMatches .W64 o0 x.env :=
  withRipEst_bind_mem_cps (ctrlMemInd_body_len_eq isCall a) h fun ma ha hk => by
    have hp := (Except.ok.inj hk).symm
    have hsp := congrArg EncPacket.spine hp
    refine decode_w_cps tail (hasFormSpec_ctrlInd isCall true)
      (valid_legacy_1op_rm_eq (rm := .mem ma) hp rfl (by decide)
        (validMemAddr_of_resolveMemAddr ha)) (pmd_ctrlInd hp)
      fun _ env₂ hxd hfin hroles hfw =>
      ops1_cps env₂ hroles fun o0 hopsEq ho0 =>
        mk_legacy_decoded hxd hfin hsp rfl rfl (by cases isCall <;> rfl)
          (by rw [ctrlIndDesc_roles]; rfl) ?_
    have hrex := rexr_of_legacy_mkRex hfin hsp
    obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (congrArg EncPacket.modrm? hp) ha
      ⟨hrex.2.1, hrex.2.2⟩ (fun c d32 _ _ hr => hrip c d32 hr) ho0 (by cases isCall <;> rfl)
    have hp66 : env₂.get "PREFIX66" = 0 := prefix66_of_final hfin hsp
    have he3 : env₂.get "EOSZ" = 3 :=
      hfin.2.1 rfl ((prefix_fields_of_final hfin (by cases isCall <;> rfl)
        (by rw [ctrlIndDesc_roles]; rfl)).2.2.2.1 _ _ _ hsp).1
    have hmw : o0.width = "v" :=
      (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (ctrlIndDesc_memWidth ..)
    exact ⟨hp66, o0, m, hopsEq, hm, hxm, hmw, he3⟩

theorem prefetch_body_len_eq (hint : PrefetchLevel) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := match hint with | .t0 => "PREFETCHT0" | _ => "PREFETCHT1",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0x0F, 0x18],
          modrm? := some (match hint with | .t0 => 1#3 | _ => 2#3, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨match hint with | .t0 => 1#3 | _ => 2#3, fun _ => rfl⟩

private def prefetchReg3 : PrefetchLevel → BitVec 3
  | .t0 => 1#3
  | _ => 2#3

private theorem pmd_prefetch {p : EncPacket} {hint : PrefetchLevel} {ma : MemAddr}
    (hp : p = EncPacket.mk (prefetchDesc hint).key.iclass
      (.legacy false false (mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false))
      [0x0F, 0x18] none (some (prefetchReg3 hint, .mem ma)) .none) :
    PacketMatchesDesc p false false (prefetchDesc hint) = true := by
  subst hp
  exact packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl
    (by cases hint <;> exact option_elim_const_true _)
    (Or.inr ⟨rfl, by cases hint <;> decide, by cases hint <;> decide⟩)
    rfl rfl (by cases hint <;> rfl) rfl

private theorem encodePrefetch_ok_core (hint : PrefetchLevel) {a : AddrExpr} {ma : MemAddr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8) (p : EncPacket)
    (hp : p = EncPacket.mk (prefetchDesc hint).key.iclass
      (.legacy false false (mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false))
      [0x0F, 0x18] none (some (prefetchReg3 hint, .mem ma)) .none)
    (ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a = .ok ma)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (prefetchDesc hint).key.iclass ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 m, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.mem? = some m ∧ o0.width = "mprefetch" ∧
        xedMemMatches a m pc (encodePacket p).length labels := by
  have hsp := congrArg EncPacket.spine hp
  have hne := prefetchDesc_iclass_ne_adx hint
  refine decode_w_cps tail (hasFormSpec_prefetch hint)
    (valid_legacy_2op_rm_eq (rm := .mem ma) hp (validMemAddr_of_resolveMemAddr ha))
    (pmd_prefetch hp) fun _ env₂ hxd hfin hroles hfw =>
    ops1_cps env₂ hroles fun o0 hopsEq ho0 =>
      mk_legacy_decoded hxd hfin hsp rfl rfl (by rw [hne.1, hne.2.1]; rfl)
        (by rw [hne.2.2]; rfl) ?_
  have hrex := rexr_of_legacy_mkRex hfin hsp
  obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (congrArg EncPacket.modrm? hp) ha
    ⟨hrex.2.1, hrex.2.2⟩ (fun c d32 _ _ hr => hrip c d32 hr) ho0 (by cases hint <;> rfl)
  exact ⟨o0, m, hopsEq, hm,
    (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans (prefetchDesc_memWidth hint), hxm⟩

theorem encodePrefetch_sound (hint : PrefetchLevel) {a : AddrExpr}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : withRipEst (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := match hint with | .t0 => "PREFETCHT0" | _ => "PREFETCHT1",
          spine := .legacy false false (mkRex? false false x b false),
          opcodes := [0x0F, 0x18],
          modrm? := some (match hint with | .t0 => 1#3 | _ => 2#3, .mem ma) })
        resRip = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x, XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.iclass = (match hint with | .t0 => "PREFETCHT0" | _ => "PREFETCHT1") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 m, x.ops.filter (fun o => o.vis != "SUPP") = [o0] ∧
        o0.mem? = some m ∧ o0.width = "mprefetch" ∧
        xedMemMatches a m pc (encodePacket p).length labels :=
  withRipEst_bind_mem_cps (prefetch_body_len_eq hint a) h fun ma ha hk => by
    have hp : p = EncPacket.mk (prefetchDesc hint).key.iclass
        (.legacy false false (mkRex? false false (addrRexXB ma).1 (addrRexXB ma).2 false))
        [0x0F, 0x18] none (some (prefetchReg3 hint, .mem ma)) .none := by
      cases hint <;> exact (Except.ok.inj hk).symm
    have hcore := encodePrefetch_ok_core hint tail p hp ha hrip
    cases hint <;> exact hcore

private theorem valid_pushPop_eq {p : EncPacket} {isPop : Bool} {rr : Reg64}
    (hp : p = EncPacket.mk (if isPop then "POP" else "PUSH")
      (.legacy false false (mkRex? false false false (regHi1 rr) false))
      [] (some (if isPop then 0x58 else 0x50, rr)) none .none) :
    validPacket p = true ∧ PacketMatchesDesc p false false (pushPopDesc isPop) = true := by
  subst hp
  refine ⟨validPacket_legacy_std ⟨_, _, _, rfl⟩ (fun _ _ h0 => nomatch h0)
      (fun _ => ⟨if isPop then 0x58 else 0x50, rr, rfl,
        by cases isPop <;> cases rr <;> decide, by cases isPop <;> cases rr <;> decide,
        by cases isPop <;> decide, by cases isPop <;> decide⟩)
      (fun _ _ hne => absurd rfl hne) (fun _ _ hm => nomatch hm)
      (encodePacket_len_bounds_legacy_2 rfl (Nat.le_refl _) (Nat.le_succ _) imm_none_ne_u64),
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl (option_elim_const_true _)
      (Or.inr ⟨rfl, by cases isPop <;> decide, by cases isPop <;> decide⟩)
      rfl (by cases isPop <;> rfl) rfl rfl⟩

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
        o0.reg? = some nm ∧ xedRegMatches r nm :=
  except_bind_ok_cps h fun rr hr hk => by
    have hp := (Except.ok.inj hk).symm
    have hv := valid_pushPop_eq hp
    have hsp := congrArg EncPacket.spine hp
    refine decode_cps tail (hasFormSpec_pushPop isPop) hv.1 hv.2
      fun _ env₂ hxd hfin hroles =>
      ops1_cps env₂ hroles fun o0 hopsEq ho0 =>
        mk_legacy_decoded hxd hfin hsp rfl rfl (by cases isPop <;> rfl)
          (by rw [pushPopDesc_roles]; rfl) ?_
    have hrex := rexr_of_legacy_mkRex hfin hsp
    have hsrmF := hfin.2.2.1; rw [congrArg EncPacket.srm? hp] at hsrmF
    have he3 : env₂.get "EOSZ" = 3 :=
      hfin.2.1 rfl ((prefix_fields_of_final hfin (by cases isPop <;> rfl)
        (by rw [pushPopDesc_roles]; rfl)).2.2.2.1 _ _ _ hsp).1
    obtain ⟨nm, hnm, hxm⟩ := roleOp_regSB_matches (resolveReg64_spec hr) hrex.2.2 hsrmF ho0
      (fun _ => he3) (fun hbad => nomatch hbad)
    exact ⟨he3, o0, nm, hopsEq, hnm, hxm⟩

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
  refine decode_cps tail hasFormSpec_ret (by decide) (by decide) fun _ env₂ hxd hfin hroles =>
    mk_legacy_decoded hxd hfin rfl rfl rfl rfl rfl
      ⟨prefix66_of_final hfin rfl,
        hfin.2.1 rfl ((prefix_fields_of_final hfin rfl rfl).2.2.2.1 _ _ _ rfl).1,
        nonSuppOps_0 (env := env₂) hroles⟩

private theorem encodeNop12_rel (len : Nat) (is2 : Bool) (tail : List UInt8)
    {pc : Int64} {labels : Kraken.Label → Int64}
    (h1 : 1 ≤ len) (h9 : len ≤ 9) (h3 : ¬(3 ≤ len)) (his2 : (len == 2) = is2)
    (hlen : (encodePacket
      (EncPacket.mk "NOP" (.legacy is2 false none) [0x90] none none .none)).length = len)
    (aw w : Width) (hnop : nopLen? aw w = some len) :
    let pkt := EncPacket.mk "NOP" (.legacy is2 false none) [0x90] none none .none
    XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length
      (.regular aw w .nop) pc labels := by
  intro pkt
  refine decode_cps (p := pkt) tail hasFormSpec_nop90
    (by cases is2 <;> decide) (by cases is2 <;> decide) fun _ env₂ hxd hfin hroles => ?_
  have hpre := prefix_fields_of_final hfin rfl rfl
  have hoszRep := hpre.2.2.2.1 is2 false none rfl
  have heosz : env₂.get "EOSZ" = (if is2 then 1 else 2) := by
    have he := hfin.1.2.2.2.2.2.1 rfl
    cases is2 <;> exact he
  refine ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, by cases aw <;> cases w <;> exact hoszRep.2⟩,
    ?_⟩
  simp only [hnop]
  exact ⟨h1, h9, hlen, rfl,
    fun _ => ⟨nonSuppOps_0 (env := env₂) hroles, by rw [his2]; exact hoszRep.1,
      by rw [his2]; exact heosz⟩,
    fun h => absurd h h3⟩

private theorem encodeNop39_rel (len : Nat) (h66 : Bool) (ma : MemAddr)
    (hvalMa : validMemAddr ma = true) (tail : List UInt8)
    {pc : Int64} {labels : Kraken.Label → Int64}
    (h1 : 1 ≤ len) (h9 : len ≤ 9) (h2 : ¬(len ≤ 2)) (hh66 : (len == 6 || len == 9) = h66)
    (hlen : (encodePacket
      (EncPacket.mk "NOP" (.legacy h66 false none) [0x0F, 0x1F] none (some (0#3, .mem ma))
        .none)).length = len)
    (aw w : Width) (hnop : nopLen? aw w = some len) :
    let pkt := EncPacket.mk "NOP" (.legacy h66 false none) [0x0F, 0x1F] none (some (0#3, .mem ma))
      .none
    XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length
      (.regular aw w .nop) pc labels := by
  intro pkt
  have hmat : PacketMatchesDesc pkt false false nop0f1fMemDesc = true :=
    packetMatchesDesc_legacy rfl rfl rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) rfl rfl rfl rfl
  refine decode_w_cps tail hasFormSpec_nop0f1fMem
    (valid_legacy_2op_rm_eq (rm := .mem ma) rfl hvalMa) hmat
    fun _ env₂ hxd hfin hroles hfw => ops1_cps env₂ hroles fun o0 hopsEq ho0 => ?_
  rcases ho0 with ⟨m, hm, _⟩
  have hmw : o0.width = "v" :=
    (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans rfl
  have hpre := prefix_fields_of_final hfin rfl rfl
  have hoszRep := hpre.2.2.2.1 h66 false none rfl
  have heosz : env₂.get "EOSZ" = (if h66 then 1 else 2) := by
    have he := hfin.1.2.2.2.2.2.1 rfl
    cases h66 <;> exact he
  refine ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, by cases aw <;> cases w <;> exact hoszRep.2⟩,
    ?_⟩
  simp only [hnop]
  exact ⟨h1, h9, hlen, rfl,
    fun h => absurd h h2,
    fun _ => ⟨o0, m, hopsEq, hm, hmw, by rw [hh66]; exact hoszRep.1, by rw [hh66]; exact heosz⟩⟩

theorem encodeNop_sound {aw w : Width} {len : Nat} {pkt : EncPacket} (tail : List UInt8)
    (hnop : nopLen? aw w = some len)
    (h : encodeNopPacket len = .ok pkt)
    {pc : Int64} {labels : Kraken.Label → Int64} :
    XedKrakenDecodeRel (encodePacket pkt ++ tail) (encodePacket pkt).length
      (.regular aw w .nop) pc labels := by
  match len with
  | 1 =>
    cases Except.ok.inj h
    exact encodeNop12_rel 1 false tail (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 2 =>
    cases Except.ok.inj h
    exact encodeNop12_rel 2 true tail (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 3 =>
    cases Except.ok.inj h
    exact encodeNop39_rel 3 false (.baseDisp .rax .none) rfl tail
      (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 4 =>
    cases Except.ok.inj h
    exact encodeNop39_rel 4 false (.baseDisp .rax (.disp8 0#8)) rfl tail
      (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 5 =>
    cases Except.ok.inj h
    exact encodeNop39_rel 5 false (.sib .rax .rax .W8 (.disp8 0#8)) rfl tail
      (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 6 =>
    cases Except.ok.inj h
    exact encodeNop39_rel 6 true (.sib .rax .rax .W8 (.disp8 0#8)) rfl tail
      (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 7 =>
    cases Except.ok.inj h
    exact encodeNop39_rel 7 false (.baseDisp .rax (.disp32 0#32)) rfl tail
      (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 8 =>
    cases Except.ok.inj h
    exact encodeNop39_rel 8 false (.sib .rax .rax .W8 (.disp32 0#32)) rfl tail
      (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 9 =>
    cases Except.ok.inj h
    exact encodeNop39_rel 9 true (.sib .rax .rax .W8 (.disp32 0#32)) rfl tail
      (by decide) (by decide) (by decide) rfl rfl aw w hnop
  | 0 | _ + 10 => cases h

/-! ## 5. SSE2 `MOVUPS` Soundness -/

private theorem xmmToReg64_matches {r : RegMm} {r64 : Reg64}
    (h : xmmToReg64? r = some r64) :
    xedXmmRegMatches r
      (xmmNames.getD ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat) "XMM0") := by
  unfold xedXmmRegMatches
  cases r <;> first | (cases h; decide) | cases h

theorem movups_mem_body_len_eq (isStore : Bool) (r64 : Reg64) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := "MOVUPS",
          spine := .legacy false false (mkRex? false (regHi1 r64) x b false),
          opcodes := [0x0F, if isStore then 0x11 else 0x10],
          modrm? := some (regLo3 r64, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨regLo3 r64, fun _ => rfl⟩

private theorem pmd_movups {p : EncPacket} {isStore isReg : Bool}
    {rex? : Option (Bool × Bool × Bool × Bool)} {g : BitVec 3} {rm : Rm}
    (hp : p = EncPacket.mk "MOVUPS" (.legacy false false rex?)
      [0x0F, if isStore then 0x11 else 0x10] none (some (g, rm)) .none)
    (hrm : isMemRm rm = !isReg) :
    PacketMatchesDesc p false false (movupsDesc isStore isReg) = true := by
  subst hp
  exact packetMatchesDesc_legacy rfl rfl rfl (by cases isStore <;> cases isReg <;> rfl) rfl rfl
    (by cases isStore <;> rfl) rfl (option_elim_const_true _) (Or.inl rfl) rfl rfl
    (by cases rm <;> cases isReg <;> first | rfl | cases hrm) rfl
    (by cases isStore <;> cases isReg <;> rfl)

private theorem encodeMovups_mem_core (isStore : Bool) {r : RegMm} {r64 : Reg64} {a : AddrExpr}
    {ma : MemAddr} {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hr : xmmToReg64? r = some r64) (p : EncPacket)
    (hp : p = EncPacket.mk "MOVUPS"
      (.legacy false false (mkRex? false (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 false))
      [0x0F, if isStore then 0x11 else 0x10] none (some (regLo3 r64, .mem ma)) .none)
    (ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a = .ok ma)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    let d : AvxRegOrMem .W128 := if isStore then .mem a else .avx (.xmm r)
    let s : AvxRegOrMem .W128 := if isStore then .avx (.xmm r) else .mem a
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.movups d s)) pc labels := by
  have hsp := congrArg EncPacket.spine hp
  have hmod := congrArg EncPacket.modrm? hp
  refine decode_w_cps tail (hasFormSpec_movups isStore false)
    (valid_legacy_2op_rm_eq (rm := .mem ma) hp (validMemAddr_of_resolveMemAddr ha))
    (pmd_movups hp rfl) fun _ env₂ hxd hfin hroles hfw => ?_
  have hrex := rexr_of_legacy_mkRex hfin hsp
  have hreg := hfin.2.2.2.1; rw [hmod] at hreg
  have hpre := prefix_fields_of_final hfin rfl
    (by rw [movupsDesc_isRefining66]; exact Bool.and_false _)
  have hoszRep := hpre.2.2.2.1 false false _ hsp
  have hxmm : xedXmmRegMatches r (xmmNames.getD (env₂.get "REXR" * 8 + env₂.get "REG") "XMM0") := by
    rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hr
  cases isStore
  · refine ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 => ?_
    obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin hmod ha ⟨hrex.2.1, hrex.2.2⟩
      (fun c d32 _ _ hrr => hrip c d32 hrr) ho1 rfl
    exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2⟩, rfl, hoszRep.1, trivial,
      o0, o1, hopsEq, ⟨_, ho0, hxmm⟩,
      ⟨m, hm, (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans rfl, hxm⟩⟩
  · refine ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 => ?_
    obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin hmod ha ⟨hrex.2.1, hrex.2.2⟩
      (fun c d32 _ _ hrr => hrip c d32 hrr) ho0 rfl
    exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2⟩, rfl, hoszRep.1, trivial,
      o0, o1, hopsEq,
      ⟨m, hm, (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans rfl, hxm⟩,
      ⟨_, ho1, hxmm⟩⟩

private theorem encodeMovups_reg_core {rd rs : RegMm} {r64d r64s : Reg64} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (hd : xmmToReg64? rd = some r64d) (hs : xmmToReg64? rs = some r64s)
    (hp : p = EncPacket.mk "MOVUPS"
      (.legacy false false (mkRex? false (regHi1 r64d) false (regHi1 r64s) false))
      [0x0F, 0x10] none (some (regLo3 r64d, .reg r64s)) .none) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.movups (.avx (.xmm rd)) (.avx (.xmm rs)))) pc labels := by
  have hsp := congrArg EncPacket.spine hp
  have hmod := congrArg EncPacket.modrm? hp
  refine decode_cps tail (hasFormSpec_movups false true)
    (valid_legacy_2op_rm_eq hp rfl) (pmd_movups hp rfl) fun _ env₂ hxd hfin hroles =>
    ops2_cps env₂ hroles fun o0 o1 hopsEq ho0 ho1 => ?_
  have hrex := rexr_of_legacy_mkRex hfin hsp
  have hreg := hfin.2.2.2.1; rw [hmod] at hreg
  have hpre := prefix_fields_of_final hfin rfl rfl
  have hoszRep := hpre.2.2.2.1 false false _ hsp
  exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hoszRep.2⟩, rfl, hoszRep.1, trivial,
    o0, o1, hopsEq,
    ⟨_, ho0, by rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
    ⟨_, ho1, by rw [hrex.2.2, hreg.2.2]; exact xmmToReg64_matches hs⟩⟩

theorem encodeMovups_sound {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeMovups resRip d s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.movups d s)) pc labels := by
  rcases d with ⟨dr⟩ | a <;> rcases s with ⟨sr⟩ | b
  · cases dr; cases sr; rename_i rd rs
    dsimp only [encodeMovups] at h
    cases hd : xmmToReg64? rd with
    | none => rw [hd] at h; cases h
    | some r64d =>
      rw [hd] at h
      cases hs : xmmToReg64? rs with
      | none => rw [hs] at h; cases h
      | some r64s =>
        rw [hs] at h; exact encodeMovups_reg_core tail hd hs (Except.ok.inj h).symm
  · cases dr; rename_i rd
    dsimp only [encodeMovups] at h
    cases hd : xmmToReg64? rd with
    | none => rw [hd] at h; cases h
    | some r64d =>
      rw [hd] at h
      exact withRipEst_bind_mem_cps (movups_mem_body_len_eq false r64d b) h fun _ ha hk =>
        encodeMovups_mem_core false tail hd p (Except.ok.inj hk).symm ha hrip
  · cases sr; rename_i rs
    dsimp only [encodeMovups] at h
    cases hs : xmmToReg64? rs with
    | none => rw [hs] at h; cases h
    | some r64s =>
      rw [hs] at h
      exact withRipEst_bind_mem_cps (movups_mem_body_len_eq true r64s a) h fun _ ha hk =>
        encodeMovups_mem_core true tail hs p (Except.ok.inj hk).symm ha hrip
  · cases h

end LeanQbe.T.Amd64.AsmV2
