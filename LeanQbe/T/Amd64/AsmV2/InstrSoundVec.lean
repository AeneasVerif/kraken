module

public import LeanQbe.T.Amd64.AsmV2.InstrSoundVecF64
public import LeanQbe.T.Amd64.AsmV2.InstrSoundVecAvx2
public import LeanQbe.T.Amd64.AsmV2.InstrSoundVecEvex
import LeanQbe.T.Logic.PeelTactics

/-!
# SSE4.2 / SHA & VEX AVX / AVX2 Instruction Encoding Soundness (`InstrSoundVec`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves length-invariance, RIP-zero
progress, and `XedKrakenDecodeRel` soundness (`encodeAvxPacket_sound`) for all supported
`Kraken.X64` SSE/SSE2/SSSE3/SSE4.1/SHA (`W128`) and VEX AVX/AVX2 (`W128` + `W256`) operations.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64


/-! ## 1. Legacy SSE & AVX2 Packet Validity and Operand Role Bridge Helpers -/

private theorem validPacket_legacy_ops_rm {p : EncPacket} {g : BitVec 3} {rm : Rm}
    {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy h66 hF3 rex?)
    (hnotBoth : !(h66 && hF3) = true)
    (hsrm : p.srm? = none)
    (hmod : p.modrm? = some (g, rm))
    (hops : (!p.opcodes.isEmpty && isOpcodeHeadByte (p.opcodes.headD 0) &&
      !(p.opcodes == [0x0F])) = true)
    (hrm : validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hops
  refine validPacket_legacy_std ⟨h66, hF3, rex?, hsp⟩
    (fun b0 br ho => ?_)
    (fun ho => by simp [ho] at hops)
    (fun _ _ _ hs0 => by rw [hsrm] at hs0; cases hs0)
    (fun _ rm0 hm => by rw [hmod] at hm; cases hm; exact hrm) hlen
    (fun _ hbad _ => by rw [hsp] at hbad; cases hbad; simp at hnotBoth)
  have hhd : isOpcodeHeadByte b0 = true := by simpa [ho] using hops.1.2
  refine ⟨hhd, fun h0f hnil => ?_⟩
  subst h0f; subst hnil
  exact hops.2 ho

theorem prefix_fields_of_final_sse {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {h66 hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = .legacy h66 hF3 rex?)
    (href : h66 = true → rolesHasVec d.roles = true ∧ isRefining66Iclass d.key.iclass = true) :
    env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0 ∧ env.get "LOCK" = 0 ∧
    env.get "OSZ" = 0 ∧ env.get "PREFIX66" = (if h66 then 1 else 0) ∧
    env.get "REP" = (if hF3 then 3 else 0) := by
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  refine ⟨hfin.1.2.2.1.2.1, hfin.1.2.2.1.2.2, hfin.1.2.2.1.1, ?_, h.2.2.2.1.2, h.2.2.2.2.2.1⟩
  have hosz := h.2.2.2.2.1
  cases h66
  · simpa using hosz
  · obtain ⟨hv, hr⟩ := href rfl
    simpa [hv, hr] using hosz

private theorem ymmToReg64_matches {r : RegMm} {r64 : Reg64} (h : xmmToReg64? r = some r64) :
    xedYmmRegMatches r
      (ymmNames.getD ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat) "YMM0") := by
  unfold xedYmmRegMatches
  cases r <;> dsimp only [xmmToReg64?] at h <;> cases h <;> decide

private theorem roleOp_avxRegR_matches {aw : AvxWidth} {reg : AvxReg aw} {r64 : Reg64}
    {env : FieldEnv} {o : XedDecOp}
    (haw : aw = .W128 ∨ aw = .W256)
    (hr : avxRegToReg64? reg = some r64)
    (hrr : env.get "REXR" = (if regHi1 r64 then 1 else 0))
    (hreg : env.get "REG" = (regLo3 r64).toNat)
    (hrole : RoleOpMatches env (if aw == .W256 then .ymmR else .xmmR) o) :
    ∃ nm, o.reg? = some nm ∧ xedAvxRegMatches reg nm := by
  rcases haw with rfl | rfl
  · cases reg with | xmm r =>
    simp only [show (AvxWidth.W128 == .W256) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      RoleOpMatches] at hrole
    rw [hrr, hreg] at hrole
    exact ⟨_, hrole, xmmToReg64_matches hr⟩
  · cases reg with | ymm r =>
    simp only [show (AvxWidth.W256 == .W256) = true from rfl, ↓reduceIte, RoleOpMatches] at hrole
    rw [hrr, hreg] at hrole
    exact ⟨_, hrole, ymmToReg64_matches hr⟩

private theorem roleOp_avxRegB_matches {aw : AvxWidth} {reg : AvxReg aw} {r64 : Reg64}
    {env : FieldEnv} {o : XedDecOp}
    (haw : aw = .W128 ∨ aw = .W256)
    (hr : avxRegToReg64? reg = some r64)
    (hrb : env.get "REXB" = (if regHi1 r64 then 1 else 0))
    (hrm : env.get "RM" = (regLo3 r64).toNat)
    (hrole : RoleOpMatches env (if aw == .W256 then .ymmB else .xmmB) o) :
    ∃ nm, o.reg? = some nm ∧ xedAvxRegMatches reg nm := by
  rcases haw with rfl | rfl
  · cases reg with | xmm r =>
    simp only [show (AvxWidth.W128 == .W256) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      RoleOpMatches] at hrole
    rw [hrb, hrm] at hrole
    exact ⟨_, hrole, xmmToReg64_matches hr⟩
  · cases reg with | ymm r =>
    simp only [show (AvxWidth.W256 == .W256) = true from rfl, ↓reduceIte, RoleOpMatches] at hrole
    rw [hrb, hrm] at hrole
    exact ⟨_, hrole, ymmToReg64_matches hr⟩

private theorem roleOp_avxRegN_matches {aw : AvxWidth} {reg : AvxReg aw} {r64 : Reg64}
    {env : FieldEnv} {o : XedDecOp}
    (haw : aw = .W128 ∨ aw = .W256)
    (hr : avxRegToReg64? reg = some r64)
    (hd3 : env.get "VEXDEST3" = ((15 - (encReg64 r64).toNat) / 8) % 2)
    (hd210 : env.get "VEXDEST210" = (15 - (encReg64 r64).toNat) % 8)
    (hrole : RoleOpMatches env (if aw == .W256 then .ymmN else .xmmN) o) :
    ∃ nm, o.reg? = some nm ∧ xedAvxRegMatches reg nm := by
  rcases haw with rfl | rfl
  · cases reg with | xmm r =>
    simp only [show (AvxWidth.W128 == .W256) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      RoleOpMatches] at hrole
    rw [hd3, hd210, vex_vvvv_reg64_idx] at hrole
    exact ⟨_, hrole, xmmToReg64_matches hr⟩
  · cases reg with | ymm r =>
    simp only [show (AvxWidth.W256 == .W256) = true from rfl, ↓reduceIte, RoleOpMatches] at hrole
    rw [hd3, hd210, vex_vvvv_reg64_idx] at hrole
    exact ⟨_, hrole, ymmToReg64_matches hr⟩

private theorem xedAvx128RmMatches_of_ps {rm : AvxRegOrMem .W128} {o : XedDecOp}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (h : xedAvxRmMatches "ps" rm o pc sz labels) :
    xedAvx128RmMatches rm o pc sz labels := by
  match rm with
  | .avx (.xmm _) => exact h
  | .mem _ => exact h

/-! ## 2. Vector Descriptors & Kernel Membership Verification (`vecDescs_ok`) -/

@[expose] def sseMoveInfo : Nat → String × Bool × Bool × UInt8 × UInt8 × String
  | 0 => ("MOVAPS", false, false, 0x28, 0x29, "ps")
  | 1 => ("MOVDQU", false, true, 0x6F, 0x7F, "dq")
  | _ => ("MOVDQA", true, false, 0x6F, 0x7F, "dq")

@[expose] def sseBinNoImmInfo : Nat → String × Bool × List UInt8 × Nat × String
  | 0 => ("ADDPS", false, [0x0F, 0x58], 1, "ps")
  | 1 => ("SUBPS", false, [0x0F, 0x5C], 1, "ps")
  | 2 => ("PADDD", true, [0x0F, 0xFE], 1, "dq")
  | 3 => ("PSHUFB", true, [0x0F, 0x38, 0x00], 2, "dq")
  | 4 => ("SHA256RNDS2", false, [0x0F, 0x38, 0xCB], 2, "dq")
  | 5 => ("SHA256MSG1", false, [0x0F, 0x38, 0xCC], 2, "dq")
  | _ => ("SHA256MSG2", false, [0x0F, 0x38, 0xCD], 2, "dq")

@[expose] def sseBinImmInfo : Nat → String × List UInt8 × Nat
  | 0 => ("PSHUFD", [0x0F, 0x70], 1)
  | 1 => ("PALIGNR", [0x0F, 0x3A, 0x0F], 3)
  | _ => ("PBLENDW", [0x0F, 0x3A, 0x0E], 3)

@[expose] def sseMoveDesc (kind : Nat) (isStore isReg : Bool) : XedFormDesc :=
  let (ic, _, reqF3, opLoad, opStore, _) := sseMoveInfo kind
  let req66 := match kind with | 0 => some false | 1 => none | _ => some true
  ⟨⟨ic, false, [0x0F, if isStore then opStore else opLoad], none, some isReg, none,
      req66, reqF3, none, 0, .none⟩,
    1, false, false, false,
    if isStore then (if isReg then [.xmmB, .xmmR] else [.mem, .xmmR])
    else (if isReg then [.xmmR, .xmmB] else [.xmmR, .mem])⟩

@[expose] def sseBinNoImmDesc (kind : Nat) (isReg : Bool) : XedFormDesc :=
  let (ic, h66, ops, mp, _) := sseBinNoImmInfo kind
  ⟨⟨ic, false, ops, none, some isReg, none, some h66, false, none, 0, .none⟩,
    mp, false, false, false, if isReg then [.xmmR, .xmmB] else [.xmmR, .mem]⟩

@[expose] def sseBinImmDesc (kind : Nat) (isReg : Bool) : XedFormDesc :=
  let (ic, ops, mp) := sseBinImmInfo kind
  ⟨⟨ic, false, ops, none, some isReg, none, some true, false, none, 0, .uimm8⟩,
    mp, false, false, false, if isReg then [.xmmR, .xmmB, .imm] else [.xmmR, .mem, .imm]⟩

@[expose] def vzeroupperDesc : XedFormDesc :=
  ⟨⟨"VZEROUPPER", true, [0x77], none, none, none, none, false, none, 0, .none⟩,
    1, false, false, true, []⟩

@[expose] def vmovqRegDesc : XedFormDesc :=
  ⟨⟨"VMOVQ", true, [0x7E], none, some true, none, none, false, none, 3, .none⟩,
    1, false, false, true, [.xmmR, .xmmB]⟩

@[expose] def vexGprXferDesc (isOut isW64 isReg : Bool) : XedFormDesc :=
  let gprRole : OpRole := if isW64 then .reg64B else .reg32B
  let opc : UInt8 :=
    if !isReg && isW64 then (if isOut then 0xD6 else 0x7E)
    else (if isOut then 0x7E else 0x6E)
  let reqW : Option Bool := if !isReg && isW64 then none else some (isReg && isW64)
  let pp : Nat := if !isReg && isW64 && !isOut then 3 else 1
  ⟨⟨if isW64 then "VMOVQ" else "VMOVD", true, [opc], none,
      some isReg, none, none, false, reqW, pp, .none⟩,
    1, false, false, true,
    if isOut then [if isReg then gprRole else .mem, .xmmR]
    else [.xmmR, if isReg then gprRole else .mem]⟩

@[expose] def vexMoveDesc (isDqu is256 isStore isReg : Bool) : XedFormDesc :=
  let ic := if isDqu then "VMOVDQU" else "VMOVUPS"
  let opc : UInt8 :=
    if isDqu then (if isStore then 0x7F else 0x6F) else (if isStore then 0x11 else 0x10)
  let rR : OpRole := if is256 then .ymmR else .xmmR
  let rB : OpRole := if is256 then .ymmB else .xmmB
  ⟨⟨ic, true, [opc], none, some isReg, none, none, false, none, if isDqu then 3 else 0, .none⟩,
    1, false, false, true,
    if isStore then [if isReg then rB else .mem, rR] else [rR, if isReg then rB else .mem]⟩

@[expose] def vpadddDesc (is256 isReg : Bool) : XedFormDesc :=
  let rR : OpRole := if is256 then .ymmR else .xmmR
  let rN : OpRole := if is256 then .ymmN else .xmmN
  let rB : OpRole := if is256 then .ymmB else .xmmB
  ⟨⟨"VPADDD", true, [0xFE], none, some isReg, none, none, false, none, 1, .none⟩,
    1, false, false, false, [rR, rN, if isReg then rB else .mem]⟩

@[expose] def vpsrldDesc (is256 : Bool) : XedFormDesc :=
  ⟨⟨"VPSRLD", true, [0x72], none, some true, some 2, none, false, none, 1, .uimm8⟩,
    1, false, false, false, if is256 then [.ymmN, .ymmB, .imm] else [.xmmN, .xmmB, .imm]⟩

private theorem vecDescs_ok :
    (let c := [ruleChunkVecSse, ruleChunkVecAvx]
     hasFormInChunks c vzeroupperDesc &&
     hasFormInChunks c vmovqRegDesc &&
     ([0, 1, 2].all fun k => [false, true].all fun s => [false, true].all fun r =>
       hasFormInChunks c (sseMoveDesc k s r)) &&
     ([0, 1, 2, 3, 4, 5, 6].all fun k => [false, true].all fun r =>
       hasFormInChunks c (sseBinNoImmDesc k r)) &&
     ([0, 1, 2].all fun k => [false, true].all fun r =>
       hasFormInChunks c (sseBinImmDesc k r)) &&
     ([false, true].all fun a => [false, true].all fun b => [false, true].all fun r =>
       hasFormInChunks c (vexGprXferDesc a b r)) &&
     ([false, true].all fun d => [false, true].all fun y =>
       [false, true].all fun s => [false, true].all fun r =>
         hasFormInChunks c (vexMoveDesc d y s r)) &&
     ([false, true].all fun y => [false, true].all fun r =>
       hasFormInChunks c (vpadddDesc y r)) &&
     ([false, true].all fun y => hasFormInChunks c (vpsrldDesc y))) = true := by
  decide

private theorem hasFormSpec_vzeroupper : hasFormSpec vzeroupperDesc = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_vmovqReg : hasFormSpec vmovqRegDesc = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_sseMove {k : Nat} (hk : k ∈ [0, 1, 2]) (s r : Bool) :
    hasFormSpec (sseMoveDesc k s r) = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_sseBinNoImm {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5, 6]) (r : Bool) :
    hasFormSpec (sseBinNoImmDesc k r) = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_sseBinImm {k : Nat} (hk : k ∈ [0, 1, 2]) (r : Bool) :
    hasFormSpec (sseBinImmDesc k r) = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_vexGprXfer (a b r : Bool) :
    hasFormSpec (vexGprXferDesc a b r) = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_vexMove (d y s r : Bool) :
    hasFormSpec (vexMoveDesc d y s r) = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_vpaddd (y r : Bool) :
    hasFormSpec (vpadddDesc y r) = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

private theorem hasFormSpec_vpsrld (y : Bool) :
    hasFormSpec (vpsrldDesc y) = true := by
  has_form_spec_auto vecDescs_ok [ruleChunkVecSse, ruleChunkVecAvx]

/-! ## 3. `RipLenInv` & Length Invariance (`encodeAvxPacket_len_eq`, `_ok_zero_of_ok`) -/

theorem sseMove_mem_body_len_eq (ic : String) (h66 hF3 : Bool) (opc : UInt8)
    (r64 : Reg64) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := ic,
          spine := .legacy h66 hF3 (mkRex? false (regHi1 r64) x b false),
          opcodes := [0x0F, opc], modrm? := some (regLo3 r64, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨regLo3 r64, fun _ => rfl⟩

theorem sseBin_mem_body_len_eq (ic : String) (h66 : Bool) (opcodes : List UInt8)
    (pktImm : Imm) (r64 : Reg64) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := ic,
          spine := .legacy h66 false (mkRex? false (regHi1 r64) x b false),
          opcodes, modrm? := some (regLo3 r64, .mem ma), imm := pktImm }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨regLo3 r64, fun _ => rfl⟩

theorem vexMove_mem_body_len_eq (ic : String) (pp : BitVec 2) (opc : UInt8)
    (l : Bool) (r64 : Reg64) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := ic,
          spine := .vexAvx (regHi1 r64) x b 1#5 false 0#4 l pp,
          opcodes := [opc], modrm? := some (regLo3 r64, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨regLo3 r64, fun _ => rfl⟩

theorem vpaddd_mem_body_len_eq (l : Bool) (r64d r64n : Reg64) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := "VPADDD",
          spine := .vexAvx (regHi1 r64d) x b 1#5 false (encReg64 r64n) l 1#2,
          opcodes := [0xFE], modrm? := some (regLo3 r64d, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨regLo3 r64d, fun _ => rfl⟩

private theorem encodeSseMove_len_eq (ic : String) (h66 hF3 : Bool) (opL opS : UInt8)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeSseMove ic h66 hF3 opL opS rr1 d s = .ok p1)
    (h2 : encodeSseMove ic h66 hF3 opL opS rr2 d s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeSseMove at h1 h2
  match d, s with
  | .avx (.xmm _), .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
  | .avx (.xmm rd), .mem a =>
    cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
    exact withRipEst_ok_len_inv (sseMove_mem_body_len_eq ic h66 hF3 opL _ a) h1 h2
  | .mem a, .avx (.xmm rs) =>
    cases hs : xmmToReg64? rs <;> simp [hs] at h1 h2
    exact withRipEst_ok_len_inv (sseMove_mem_body_len_eq ic h66 hF3 opS _ a) h1 h2
  | .mem _, .mem _ => cases h1

private theorem encodeSseBinOp_len_eq (ic : String) (h66 : Bool) (ops : List UInt8)
    (imm? : Option ConstExpr)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeSseBinOp ic h66 ops imm? rr1 d s = .ok p1)
    (h2 : encodeSseBinOp ic h66 ops imm? rr2 d s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeSseBinOp at h1 h2
  match d with
  | .mem _ => cases h1
  | .avx (.xmm rd) =>
    cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
    cases imm? with
    | none =>
      dsimp only [bind, Except.bind] at h1 h2
      match s with
      | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
      | .mem a =>
        exact withRipEst_ok_len_inv (sseBin_mem_body_len_eq ic h66 ops .none _ a) h1 h2
    | some c =>
      dsimp only [bind, Except.bind] at h1 h2
      cases hi : resolveImm8Const ic c
      · rw [hi] at h1; cases h1
      · rw [hi] at h1 h2; dsimp only at h1 h2
        match s with
        | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
        | .mem a =>
          exact withRipEst_ok_len_inv (sseBin_mem_body_len_eq ic h66 ops _ _ a) h1 h2

private theorem encodeVexMove_len_eq (ic : String) (pp : BitVec 2) (opL opS : UInt8)
    (aw : AvxWidth) {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem aw} {p1 p2 : EncPacket}
    (h1 : encodeVexMove ic pp opL opS aw rr1 d s = .ok p1)
    (h2 : encodeVexMove ic pp opL opS aw rr2 d s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVexMove at h1 h2
  cases haw : (aw != .W128 && aw != .W256)
  · simp only [haw, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
    match d, s with
    | .avx _, .avx _ => rw [h1] at h2; cases h2; rfl
    | .avx rd, .mem a =>
      cases hd : avxRegToReg64? rd <;> simp [hd] at h1 h2
      exact withRipEst_ok_len_inv (vexMove_mem_body_len_eq ic pp opL (aw == .W256) _ a) h1 h2
    | .mem a, .avx rs =>
      cases hs : avxRegToReg64? rs <;> simp [hs] at h1 h2
      exact withRipEst_ok_len_inv (vexMove_mem_body_len_eq ic pp opS (aw == .W256) _ a) h1 h2
    | .mem _, .mem _ => cases h1
  · rw [haw] at h1; cases h1

private theorem encodeVpaddd_len_eq (aw : AvxWidth)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s1 s2 : AvxRegOrMem aw} {p1 p2 : EncPacket}
    (h1 : encodeVpaddd aw rr1 d s1 s2 = .ok p1)
    (h2 : encodeVpaddd aw rr2 d s1 s2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVpaddd at h1 h2
  cases haw : (aw != .W128 && aw != .W256)
  · simp only [haw, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
    match d, s1 with
    | .mem _, _ | .avx _, .mem _ => cases h1
    | .avx rd, .avx r1 =>
      cases hd : avxRegToReg64? rd <;> simp [hd] at h1 h2
      cases h1r : avxRegToReg64? r1 <;> simp [h1r] at h1 h2
      match s2 with
      | .avx _ => rw [h1] at h2; cases h2; rfl
      | .mem a =>
        exact withRipEst_ok_len_inv (vpaddd_mem_body_len_eq (aw == .W256) _ _ a) h1 h2
  · rw [haw] at h1; cases h1

theorem encodeAvxPacket_len_eq
    (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32))
    (aw : AvxWidth) (op : AvxOperation aw) (p1 p2 : EncPacket)
    (h1 : encodeAvxPacket rr1 aw op = .ok p1)
    (h2 : encodeAvxPacket rr2 aw op = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  cases aw with
  | W512 =>
    cases op with
    | vmovdqu32 d s | vmovupd d s =>
      unfold encodeAvxPacket at h1 h2; exact encodeEvexMove_len_eq _ _ _ _ _ h1 h2
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vpandq rd r1 s2 | vpxorq rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeEvexPd3_len_eq _ _ _ _ h1 h2
    | vpternlog n d s2 s3 imm =>
      cases n <;> try (cases h1; done)
      unfold encodeAvxPacket at h1 h2; exact encodeEvexTernlogD_len_eq h1 h2
    | vpsrl n d s sc | vpsll n d s sc =>
      cases n with
      | W8 | W16 => cases h1
      | W32 =>
        cases sc with
        | regOrMem _ => cases h1
        | imm8 _ => unfold encodeAvxPacket encodeVpsrld at h1; cases h1
      | W64 =>
        cases d with | mem _ => cases h1 | avx rd =>
        cases rd with | zmm _ =>
        cases s with | mem _ => cases h1 | avx rs =>
        cases rs with | zmm _ =>
        cases sc with | regOrMem _ => cases h1 | imm8 _ =>
        unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
    | vbroadcastsd rd s =>
      cases rd with | zmm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeEvexBroadcastSd_len_eq h1 h2
    | vinsertf64x4 rd r1 s2 imm =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeEvexInsert64x4_len_eq h1 h2
    | vextractf64x4 d rs imm =>
      cases rs with | zmm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeEvexExtract64x4_len_eq h1 h2
    | vpand d s1 _ | vpxor d s1 _ =>
      cases d <;> cases s1 <;>
        (unfold encodeAvxPacket at h1; try (unfold encodeVexPd3 at h1); cases h1)
    | vpcmpeq n d s1 _ =>
      cases n <;> try (cases h1; done)
      cases d <;> cases s1 <;>
        (unfold encodeAvxPacket at h1; try (unfold encodeVexPd3 at h1); cases h1)
    | vpadd n _ _ _ =>
      cases n <;> (unfold encodeAvxPacket at h1; try (unfold encodeVpaddd at h1); cases h1)
    | _ => cases h1
  | W256 =>
    cases op with
    | vmovups d s | vmovdqu d s =>
      unfold encodeAvxPacket at h1 h2
      exact encodeVexMove_len_eq _ _ _ _ .W256 h1 h2
    | vpadd n d s1 s2 =>
      cases n <;> try (cases h1; done)
      unfold encodeAvxPacket at h1 h2
      exact encodeVpaddd_len_eq .W256 h1 h2
    | vpsrl n d s sc =>
      cases n with
      | W32 =>
        cases sc with | regOrMem _ => cases h1 | imm8 _ =>
        unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | W64 =>
        cases d with | mem _ => cases h1 | avx _ =>
        cases s with | mem _ => cases h1 | avx _ =>
        cases sc with | regOrMem _ => cases h1 | imm8 _ =>
        unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | W8 | W16 => cases h1
    | vpsll n d s sc =>
      cases n <;> try (cases h1; done)
      cases d with | mem _ => cases h1 | avx _ =>
      cases s with | mem _ => cases h1 | avx _ =>
      cases sc with | regOrMem _ => cases h1 | imm8 _ =>
      unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
    | vpand d s1 s2 | vpxor d s1 s2 =>
      cases d with | mem _ => cases h1 | avx _ =>
      cases s1 with | mem _ => cases h1 | avx _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVexPd3_len_eq _ _ _ _ .W256 h1 h2
    | vpcmpeq n d s1 s2 =>
      cases n <;> try (cases h1; done)
      cases d with | mem _ => cases h1 | avx _ =>
      cases s1 with | mem _ => cases h1 | avx _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVexPd3_len_eq _ _ _ _ .W256 h1 h2
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      unfold encodeAvxPacket at h1 h2; exact encodeVexPd3_len_eq _ _ _ _ .W256 h1 h2
    | vbroadcastsd rd s =>
      cases rd with | ymm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVbroadcastsd_len_eq h1 h2
    | vcvtps2pd rd s =>
      cases rd with | ymm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVcvtps2pd_len_eq h1 h2
    | vinsertf128 rd r1 s2 imm =>
      cases rd with | ymm _ => cases r1 with | ymm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVinsertf128_len_eq h1 h2
    | vextractf128 d rs imm =>
      cases rs with | ymm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVextractf128_len_eq h1 h2
    | _ => cases h1
  | W128 =>
    cases op with
    | movups d s =>
      unfold encodeAvxPacket encodeMovups at h1 h2
      match d, s with
      | .avx (.xmm _), .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
      | .avx (.xmm rd), .mem a =>
        cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
        exact withRipEst_ok_len_inv (movups_mem_body_len_eq false _ a) h1 h2
      | .mem a, .avx (.xmm rs) =>
        cases hs : xmmToReg64? rs <;> simp [hs] at h1 h2
        exact withRipEst_ok_len_inv (movups_mem_body_len_eq true _ a) h1 h2
      | .mem _, .mem _ => cases h1
    | movaps d s | movdqu d s | movdqa d s =>
      unfold encodeAvxPacket at h1 h2
      exact encodeSseMove_len_eq _ _ _ _ _ h1 h2
    | addps d s | subps d s | pshufb d s
    | sha256rnds2 d s | sha256msg1 d s | sha256msg2 d s
    | pshufd d s _ | palignr d s _ | pblendw d s _ =>
      unfold encodeAvxPacket at h1 h2
      exact encodeSseBinOp_len_eq _ _ _ _ h1 h2
    | padd n d s =>
      cases n <;> try (cases h1; done)
      unfold encodeAvxPacket at h1 h2
      exact encodeSseBinOp_len_eq _ _ _ _ h1 h2
    | vmovIn n rd s =>
      cases rd with | xmm rx =>
      dsimp only [encodeAvxPacket, encodeVexGprXfer] at h1 h2
      cases hn : (n != .W32 && n != .W64)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
        cases hx : xmmToReg64? rx <;> simp [hx] at h1 h2
        match s with
        | .reg _ => rw [h1] at h2; cases h2; rfl
        | .mem a =>
          exact withRipEst_ok_len_inv (vexMove_mem_body_len_eq _ _ _ false _ a) h1 h2
      · rw [hn] at h1; cases h1
    | vmovOut n d rs =>
      cases rs with | xmm rx =>
      dsimp only [encodeAvxPacket, encodeVexGprXfer] at h1 h2
      cases hn : (n != .W32 && n != .W64)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
        cases hx : xmmToReg64? rx <;> simp [hx] at h1 h2
        match d with
        | .reg _ => rw [h1] at h2; cases h2; rfl
        | .mem a =>
          exact withRipEst_ok_len_inv (vexMove_mem_body_len_eq _ _ _ false _ a) h1 h2
      · rw [hn] at h1; cases h1
    | vmovq rd rs =>
      cases rd with | xmm _ => cases rs with | xmm _ =>
      unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
    | vzeroupper =>
      unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
    | vmovups d s | vmovdqu d s =>
      unfold encodeAvxPacket at h1 h2
      exact encodeVexMove_len_eq _ _ _ _ .W128 h1 h2
    | vpadd n d s1 s2 =>
      cases n <;> try (cases h1; done)
      unfold encodeAvxPacket at h1 h2
      exact encodeVpaddd_len_eq .W128 h1 h2
    | vpsrl n d s sc =>
      cases n with
      | W32 =>
        cases sc with | regOrMem _ => cases h1 | imm8 _ =>
        unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | W64 =>
        cases d with | mem _ => cases h1 | avx _ =>
        cases s with | mem _ => cases h1 | avx _ =>
        cases sc with | regOrMem _ => cases h1 | imm8 _ =>
        unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
      | W8 | W16 => cases h1
    | vpsll n d s sc =>
      cases n <;> try (cases h1; done)
      cases d with | mem _ => cases h1 | avx _ =>
      cases s with | mem _ => cases h1 | avx _ =>
      cases sc with | regOrMem _ => cases h1 | imm8 _ =>
      unfold encodeAvxPacket at h1 h2; rw [h1] at h2; cases h2; rfl
    | vaddsd rd r1 s2 | vsubsd rd r1 s2 | vmulsd rd r1 s2
    | vdivsd rd r1 s2 | vsqrtsd rd r1 s2 | vfmadd231sd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVexScalar3_len_eq _ _ _ _ _ h1 h2
    | vucomisd r1 s2 =>
      cases r1 with | xmm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVucomisd_len_eq h1 h2
    | vcvtsi2sd n rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVcvtsi2sd_len_eq n h1 h2
    | vcvttsd2si n rd s =>
      unfold encodeAvxPacket at h1 h2; exact encodeVcvttsd2si_len_eq n h1 h2
    | vpand d s1 s2 | vpxor d s1 s2 =>
      cases d with | mem _ => cases h1 | avx _ =>
      cases s1 with | mem _ => cases h1 | avx _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVexPd3_len_eq _ _ _ _ .W128 h1 h2
    | vpcmpeq n d s1 s2 =>
      cases n <;> try (cases h1; done)
      cases d with | mem _ => cases h1 | avx _ =>
      cases s1 with | mem _ => cases h1 | avx _ =>
      unfold encodeAvxPacket at h1 h2; exact encodeVexPd3_len_eq _ _ _ _ .W128 h1 h2
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      unfold encodeAvxPacket at h1 h2; exact encodeVexPd3_len_eq _ _ _ _ .W128 h1 h2
    | _ => cases h1

theorem encodeAvxPacket_ok_zero_of_ok
    {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {aw : AvxWidth} {op : AvxOperation aw} {p : EncPacket}
    (h : encodeAvxPacket rr aw op = .ok p) :
    ∃ p0, encodeAvxPacket (fun _ _ => .ok 0#32) aw op = .ok p0 := by
  have hSseMove : ∀ ic h66 hF3 opL opS d s,
      encodeSseMove ic h66 hF3 opL opS rr d s = .ok p →
      ∃ p0, encodeSseMove ic h66 hF3 opL opS (fun _ _ => .ok 0#32) d s = .ok p0 := by
    intro ic h66 hF3 opL opS d s hm
    unfold encodeSseMove at hm ⊢
    match d, s with
    | .avx (.xmm _), .avx (.xmm _) => exact ⟨p, hm⟩
    | .avx (.xmm rd), .mem _ =>
      cases hd : xmmToReg64? rd <;> simp [hd] at hm ⊢; exact withRipEst_ok_zero hm
    | .mem _, .avx (.xmm rs) =>
      cases hs : xmmToReg64? rs <;> simp [hs] at hm ⊢; exact withRipEst_ok_zero hm
    | .mem _, .mem _ => cases hm
  have hSseBin : ∀ ic h66 ops imm? d s,
      encodeSseBinOp ic h66 ops imm? rr d s = .ok p →
      ∃ p0, encodeSseBinOp ic h66 ops imm? (fun _ _ => .ok 0#32) d s = .ok p0 := by
    intro ic h66 ops imm? d s hm
    unfold encodeSseBinOp at hm ⊢
    match d with
    | .mem _ => cases hm
    | .avx (.xmm rd) =>
      cases hd : xmmToReg64? rd <;> simp [hd] at hm ⊢
      cases imm? with
      | none =>
        dsimp only [bind, Except.bind] at hm ⊢
        match s with
        | .avx (.xmm _) => exact ⟨p, hm⟩
        | .mem _ => exact withRipEst_ok_zero hm
      | some c =>
        dsimp only [bind, Except.bind] at hm ⊢
        cases hi : resolveImm8Const ic c
        · rw [hi] at hm; cases hm
        · rw [hi] at hm; dsimp only at hm ⊢
          match s with
          | .avx (.xmm _) => exact ⟨p, hm⟩
          | .mem _ => exact withRipEst_ok_zero hm
  have hVexMove : ∀ ic pp opL opS (w0 : AvxWidth) (d s : AvxRegOrMem w0),
      encodeVexMove ic pp opL opS w0 rr d s = .ok p →
      ∃ p0, encodeVexMove ic pp opL opS w0 (fun _ _ => .ok 0#32) d s = .ok p0 := by
    intro ic pp opL opS w0 d s hm
    unfold encodeVexMove at hm ⊢
    cases hw0 : (w0 != .W128 && w0 != .W256)
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hm ⊢
      match d, s with
      | .avx _, .avx _ => exact ⟨p, hm⟩
      | .avx rd, .mem _ =>
        cases hd : avxRegToReg64? rd <;> simp [hd] at hm ⊢; exact withRipEst_ok_zero hm
      | .mem _, .avx rs =>
        cases hs : avxRegToReg64? rs <;> simp [hs] at hm ⊢; exact withRipEst_ok_zero hm
      | .mem _, .mem _ => cases hm
    · rw [hw0] at hm; cases hm
  have hVpaddd : ∀ (w0 : AvxWidth) (d s1 s2 : AvxRegOrMem w0),
      encodeVpaddd w0 rr d s1 s2 = .ok p →
      ∃ p0, encodeVpaddd w0 (fun _ _ => .ok 0#32) d s1 s2 = .ok p0 := by
    intro w0 d s1 s2 hm
    unfold encodeVpaddd at hm ⊢
    cases hw0 : (w0 != .W128 && w0 != .W256)
    · simp only [hw0, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hm ⊢
      match d, s1 with
      | .mem _, _ | .avx _, .mem _ => cases hm
      | .avx rd, .avx r1 =>
        cases hd : avxRegToReg64? rd <;> simp [hd] at hm ⊢
        cases h1r : avxRegToReg64? r1 <;> simp [h1r] at hm ⊢
        match s2 with
        | .avx _ => exact ⟨p, hm⟩
        | .mem _ => exact withRipEst_ok_zero hm
    · rw [hw0] at hm; cases hm
  cases aw with
  | W512 =>
    cases op with
    | vmovdqu32 d s | vmovupd d s =>
      unfold encodeAvxPacket at h ⊢; exact encodeEvexMove_ok_zero _ _ _ _ _ h
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vpandq rd r1 s2 | vpxorq rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeEvexPd3_ok_zero _ _ _ _ h
    | vpternlog n d s2 s3 imm =>
      cases n <;> try (cases h; done)
      unfold encodeAvxPacket at h ⊢; exact encodeEvexTernlogD_ok_zero h
    | vpsrl n d s sc | vpsll n d s sc =>
      cases n with
      | W8 | W16 => cases h
      | W32 =>
        cases sc with
        | regOrMem _ => cases h
        | imm8 _ => unfold encodeAvxPacket encodeVpsrld at h; cases h
      | W64 =>
        cases d with | mem _ => cases h | avx rd =>
        cases rd with | zmm _ =>
        cases s with | mem _ => cases h | avx rs =>
        cases rs with | zmm _ =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
    | vbroadcastsd rd s =>
      cases rd with | zmm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeEvexBroadcastSd_ok_zero h
    | vinsertf64x4 rd r1 s2 imm =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeEvexInsert64x4_ok_zero h
    | vextractf64x4 d rs imm =>
      cases rs with | zmm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeEvexExtract64x4_ok_zero h
    | vpand d s1 _ | vpxor d s1 _ =>
      cases d <;> cases s1 <;>
        (unfold encodeAvxPacket at h; try (unfold encodeVexPd3 at h); cases h)
    | vpcmpeq n d s1 _ =>
      cases n <;> try (cases h; done)
      cases d <;> cases s1 <;>
        (unfold encodeAvxPacket at h; try (unfold encodeVexPd3 at h); cases h)
    | vpadd n _ _ _ =>
      cases n <;> (unfold encodeAvxPacket at h; try (unfold encodeVpaddd at h); cases h)
    | _ => cases h
  | W256 =>
    cases op with
    | vmovups d s | vmovdqu d s =>
      unfold encodeAvxPacket at h ⊢; exact hVexMove _ _ _ _ .W256 d s h
    | vpadd n d s1 s2 =>
      cases n <;> try (cases h; done)
      unfold encodeAvxPacket at h ⊢; exact hVpaddd .W256 d s1 s2 h
    | vpsrl n d s sc =>
      cases n with
      | W32 =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
      | W64 =>
        cases d with | mem _ => cases h | avx _ =>
        cases s with | mem _ => cases h | avx _ =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
      | W8 | W16 => cases h
    | vpsll n d s sc =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s with | mem _ => cases h | avx _ =>
      cases sc with | regOrMem _ => cases h | imm8 _ =>
      unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
    | vpand d s1 s2 | vpxor d s1 s2 =>
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVexPd3_ok_zero _ _ _ _ .W256 h
    | vpcmpeq n d s1 s2 =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVexPd3_ok_zero _ _ _ _ .W256 h
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      unfold encodeAvxPacket at h ⊢; exact encodeVexPd3_ok_zero _ _ _ _ .W256 h
    | vbroadcastsd rd s =>
      cases rd with | ymm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVbroadcastsd_ok_zero h
    | vcvtps2pd rd s =>
      cases rd with | ymm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVcvtps2pd_ok_zero h
    | vinsertf128 rd r1 s2 imm =>
      cases rd with | ymm _ => cases r1 with | ymm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVinsertf128_ok_zero h
    | vextractf128 d rs imm =>
      cases rs with | ymm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVextractf128_ok_zero h
    | _ => cases h
  | W128 =>
    cases op with
    | movups d s =>
      unfold encodeAvxPacket encodeMovups at h ⊢
      match d, s with
      | .avx (.xmm _), .avx (.xmm _) => exact ⟨p, h⟩
      | .avx (.xmm rd), .mem _ =>
        cases hd : xmmToReg64? rd <;> simp [hd] at h ⊢; exact withRipEst_ok_zero h
      | .mem _, .avx (.xmm rs) =>
        cases hs : xmmToReg64? rs <;> simp [hs] at h ⊢; exact withRipEst_ok_zero h
      | .mem _, .mem _ => cases h
    | movaps d s | movdqu d s | movdqa d s =>
      unfold encodeAvxPacket at h ⊢; exact hSseMove _ _ _ _ _ d s h
    | addps d s | subps d s | pshufb d s
    | sha256rnds2 d s | sha256msg1 d s | sha256msg2 d s
    | pshufd d s _ | palignr d s _ | pblendw d s _ =>
      unfold encodeAvxPacket at h ⊢; exact hSseBin _ _ _ _ d s h
    | padd n d s =>
      cases n <;> try (cases h; done)
      unfold encodeAvxPacket at h ⊢; exact hSseBin _ _ _ _ d s h
    | vmovIn n rd s =>
      cases rd with | xmm rx =>
      dsimp only [encodeAvxPacket, encodeVexGprXfer] at h ⊢
      cases hn : (n != .W32 && n != .W64)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
        cases hx : xmmToReg64? rx <;> simp [hx] at h ⊢
        match s with
        | .reg _ => exact ⟨p, h⟩
        | .mem _ => exact withRipEst_ok_zero h
      · rw [hn] at h; cases h
    | vmovOut n d rs =>
      cases rs with | xmm rx =>
      dsimp only [encodeAvxPacket, encodeVexGprXfer] at h ⊢
      cases hn : (n != .W32 && n != .W64)
      · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
        cases hx : xmmToReg64? rx <;> simp [hx] at h ⊢
        match d with
        | .reg _ => exact ⟨p, h⟩
        | .mem _ => exact withRipEst_ok_zero h
      · rw [hn] at h; cases h
    | vmovq rd rs =>
      cases rd with | xmm _ => cases rs with | xmm _ =>
      unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
    | vzeroupper => unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
    | vmovups d s | vmovdqu d s =>
      unfold encodeAvxPacket at h ⊢; exact hVexMove _ _ _ _ .W128 d s h
    | vpadd n d s1 s2 =>
      cases n <;> try (cases h; done)
      unfold encodeAvxPacket at h ⊢; exact hVpaddd .W128 d s1 s2 h
    | vpsrl n d s sc =>
      cases n with
      | W32 =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
      | W64 =>
        cases d with | mem _ => cases h | avx _ =>
        cases s with | mem _ => cases h | avx _ =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
      | W8 | W16 => cases h
    | vpsll n d s sc =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s with | mem _ => cases h | avx _ =>
      cases sc with | regOrMem _ => cases h | imm8 _ =>
      unfold encodeAvxPacket at h ⊢; exact ⟨p, h⟩
    | vaddsd rd r1 s2 | vsubsd rd r1 s2 | vmulsd rd r1 s2
    | vdivsd rd r1 s2 | vsqrtsd rd r1 s2 | vfmadd231sd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVexScalar3_ok_zero _ _ _ _ _ h
    | vucomisd r1 s2 =>
      cases r1 with | xmm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVucomisd_ok_zero h
    | vcvtsi2sd n rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVcvtsi2sd_ok_zero n h
    | vcvttsd2si n rd s =>
      unfold encodeAvxPacket at h ⊢; exact encodeVcvttsd2si_ok_zero n h
    | vpand d s1 s2 | vpxor d s1 s2 =>
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVexPd3_ok_zero _ _ _ _ .W128 h
    | vpcmpeq n d s1 s2 =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      unfold encodeAvxPacket at h ⊢; exact encodeVexPd3_ok_zero _ _ _ _ .W128 h
    | vaddpd rd r1 s2 | vsubpd rd r1 s2 | vmulpd rd r1 s2 | vfmadd231pd rd r1 s2
    | vunpcklpd rd r1 s2 | vunpckhpd rd r1 s2 =>
      unfold encodeAvxPacket at h ⊢; exact encodeVexPd3_ok_zero _ _ _ _ .W128 h
    | _ => cases h

/-! ## 4. Legacy SSE4.2 / SHA Family Soundness -/

private theorem sseMoveDesc_props {k : Nat} (hk : k ∈ [0, 1, 2]) (isStore isReg : Bool) :
    let (ic, h66, hF3, opL, opS, memW) := sseMoveInfo k
    let d := sseMoveDesc k isStore isReg
    d.key.iclass = ic ∧ d.key.isVex = false ∧ d.reqNovsr = false ∧
    d.key.vexPp = 0 ∧ d.key.reqF3 = hF3 ∧
    d.mapNo = expectedLegacyMap [0x0F, if isStore then opS else opL] ∧
    d.key.req66?.all (· == h66) = true ∧ d.key.reqRexW? = none ∧
    (d.hasDf64 || d.hasForce64) = false ∧
    d.key.opcodes = [0x0F, if isStore then opS else opL] ∧
    d.key.srmBase? = none ∧ d.key.modIs3? = some isReg ∧ d.key.regFixed? = none ∧
    d.key.immShape = .none ∧ descExpectedMemWidth d = memW ∧
    !(h66 && hF3) = true ∧
    (h66 = true → rolesHasVec d.roles = true ∧ isRefining66Iclass d.key.iclass = true) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> cases isStore <;> cases isReg <;> decide

private theorem encodeSseMove_core {k : Nat} (hk : k ∈ [0, 1, 2])
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeSseMove (sseMoveInfo k).1 (sseMoveInfo k).2.1 (sseMoveInfo k).2.2.1
          (sseMoveInfo k).2.2.2.1 (sseMoveInfo k).2.2.2.2.1 resRip d s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (sseMoveInfo k).1 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = (if (sseMoveInfo k).2.2.1 then 3 else 0) ∧
      x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = (if (sseMoveInfo k).2.1 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedAvxRmMatches (sseMoveInfo k).2.2.2.2.2 d o0 pc (encodePacket p).length labels ∧
        xedAvxRmMatches (sseMoveInfo k).2.2.2.2.2 s o1 pc (encodePacket p).length labels := by
  let ic := (sseMoveInfo k).1
  let h66 := (sseMoveInfo k).2.1
  let hF3 := (sseMoveInfo k).2.2.1
  let opL := (sseMoveInfo k).2.2.2.1
  let opS := (sseMoveInfo k).2.2.2.2.1
  let memW := (sseMoveInfo k).2.2.2.2.2
  have hmemCore : ∀ (isStore : Bool) (r : RegMm) (r64 : Reg64) (a : AddrExpr) (ma : MemAddr),
      xmmToReg64? r = some r64 →
      p = { iclass := ic,
            spine := .legacy h66 hF3
              (mkRex? false (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 false),
            opcodes := [0x0F, if isStore then opS else opL],
            modrm? := some (regLo3 r64, .mem ma) } →
      resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a = .ok ma →
      ∃ x : XedDecodedInst,
        XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
        x.len = (encodePacket p).length ∧ x.iclass = ic ∧
        x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
        x.env.get "REP" = (if hF3 then 3 else 0) ∧
        x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = (if h66 then 1 else 0) ∧
        ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
          xedAvxRmMatches memW (if isStore then .mem a else .avx (.xmm r)) o0
            pc (encodePacket p).length labels ∧
          xedAvxRmMatches memW (if isStore then .avx (.xmm r) else .mem a) o1
            pc (encodePacket p).length labels := by
    intro isStore r r64 a ma hr hpkt ha
    have hpr := sseMoveDesc_props hk isStore false; dsimp only at hpr
    rcases hpr with ⟨hic, hvex, hnov, hpp, hf3, hmap, h66ok, hrw, hdf, hopc, hsrm, hmod, hrf,
      himm, hmwD, hnb, href⟩
    have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
    have hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 :=
      encodePacket_len_bounds_legacy (p := p) (by rw [hpkt]) hnb (by simp [hpkt]) (by simp [hpkt])
        (fun _ hbad => by simp [hpkt] at hbad)
    have hval : validPacket p = true :=
      validPacket_legacy_2op_rm (p := p) (rm := .mem ma) ⟨_, _, _, by rw [hpkt]⟩
        (by rw [hpkt]) (by rw [hpkt]) (by rw [hpkt]) hva hlen
    let desc := sseMoveDesc k isStore false
    have hmat : PacketMatchesDesc p false false desc = true :=
      packetMatchesDesc_legacy (p := p) (by rw [hpkt]) (by rw [hpkt, hic]) hvex
        (by simp [desc, sseMoveDesc]) hpp hf3 (by rw [hpkt]; exact hmap) h66ok
        (by rw [hrw]; exact option_elim_const_true _) (Or.inl hdf)
        (by rw [hpkt, hopc]) (by rw [hpkt, hsrm]; rfl)
        (by rw [hpkt, hmod, hrf]; rfl) (by rw [hpkt, himm]; rfl)
            (by first | rfl | cases isStore <;> rfl)
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail (hasFormSpec_sseMove hk isStore false) hval hmat
        (fun hc => by cases hc)
    have hrex := rexr_of_legacy_mkRex hfin (by rw [hpkt])
    have hreg := hfin.2.2.2.1; rw [show p.modrm? = some (regLo3 r64, .mem ma) by rw [hpkt]] at hreg
    have hpre := prefix_fields_of_final_sse hfin (by rw [hpkt]) href
    have hxmm :
        xedXmmRegMatches r (xmmNames.getD (env₂.get "REXR" * 8 + env₂.get "REG") "XMM0") := by
      rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hr
    cases isStore
    · have hroles2 : collectOpRoles form.operands = some [.xmmR, .mem] := by
        simpa [desc, sseMoveDesc] using hroles
      obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
      obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha ⟨hrex.2.1, hrex.2.2⟩
        (fun c d32 _ _ hrr => hrip c d32 hrr) ho1 rfl
      have hmw : o1.width = memW :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hmwD
      exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2,
        hpre.2.2.2.1, hpre.2.2.2.2.1, o0, o1, hopsEq, ⟨_, ho0, hxmm⟩, ⟨m, hm, hmw, hxm⟩⟩
    · have hroles2 : collectOpRoles form.operands = some [.mem, .xmmR] := by
        simpa [desc, sseMoveDesc] using hroles
      obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
      obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha ⟨hrex.2.1, hrex.2.2⟩
        (fun c d32 _ _ hrr => hrip c d32 hrr) ho0 rfl
      have hmw : o0.width = memW :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hmwD
      exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2,
        hpre.2.2.2.1, hpre.2.2.2.2.1, o0, o1, hopsEq, ⟨m, hm, hmw, hxm⟩, ⟨_, ho1, hxmm⟩⟩
  match d, s with
  | .avx (.xmm rd), .avx (.xmm rs) =>
    unfold encodeSseMove at h
    cases hd : xmmToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      cases hs : xmmToReg64? rs with
      | none => simp [hd, hs] at h
      | some r64s =>
        simp only [hd, hs, Except.ok.injEq] at h
        have hpkt := h.symm
        have hpr := sseMoveDesc_props hk false true; dsimp only at hpr
        rcases hpr with ⟨hic, hvex, hnov, hpp, hf3, hmap, h66ok, hrw, hdf, hopc, hsrm, hmod, hrf,
          himm, _, hnb, href⟩
        have hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 :=
          encodePacket_len_bounds_legacy (p := p) (by rw [hpkt]) hnb
            (by simp [hpkt]) (by simp [hpkt]) (fun _ hbad => by simp [hpkt] at hbad)
        have hval : validPacket p = true :=
          validPacket_legacy_2op_rm (p := p) ⟨_, _, _, by rw [hpkt]⟩ (by rw [hpkt]) (by rw [hpkt])
            (by rw [hpkt]) rfl hlen
        let desc := sseMoveDesc k false true
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_legacy (p := p) (by rw [hpkt]) (by rw [hpkt, hic]) hvex
            (by simp [desc, sseMoveDesc]) hpp hf3 (by rw [hpkt]; exact hmap) h66ok
            (by rw [hrw]; exact option_elim_const_true _) (Or.inl hdf)
            (by rw [hpkt, hopc]; rfl) (by rw [hpkt, hsrm]; rfl)
            (by rw [hpkt, hmod, hrf]; rfl) (by rw [hpkt, himm]; rfl)
            (by first | rfl | cases isStore <;> rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_sseMove hk false true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.xmmR, .xmmB] := by
          simpa [desc, sseMoveDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hrex := rexr_of_legacy_mkRex hfin (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_sse hfin (by rw [hpkt]) href
        have hxdM :
            xedXmmRegMatches rd (xmmNames.getD (env₂.get "REXR" * 8 + env₂.get "REG") "XMM0") := by
          rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hd
        have hxsM :
            xedXmmRegMatches rs (xmmNames.getD (env₂.get "REXB" * 8 + env₂.get "RM") "XMM0") := by
          rw [hrex.2.2, hreg.2.2]; exact xmmToReg64_matches hs
        exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2,
          hpre.2.2.2.1, hpre.2.2.2.2.1, o0, o1, hopsEq, ⟨_, ho0, hxdM⟩, ⟨_, ho1, hxsM⟩⟩
  | .avx (.xmm rd), .mem a =>
    unfold encodeSseMove at h
    cases hd : xmmToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      simp only [hd] at h
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h (sseMove_mem_body_len_eq ic h66 hF3 opL r64d a)
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        exact hmemCore false rd r64d a ma hd hk'.symm ha
  | .mem a, .avx (.xmm rs) =>
    unfold encodeSseMove at h
    cases hs : xmmToReg64? rs with
    | none => simp [hs] at h
    | some r64s =>
      simp only [hs] at h
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h (sseMove_mem_body_len_eq ic h66 hF3 opS r64s a)
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        exact hmemCore true rs r64s a ma hs hk'.symm ha
  | .mem _, .mem _ => simp [encodeSseMove] at h

private theorem sseBinNoImmDesc_props {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5, 6]) (isReg : Bool) :
    let (ic, h66, ops, _, memW) := sseBinNoImmInfo k
    let d := sseBinNoImmDesc k isReg
    d.key.iclass = ic ∧ d.key.isVex = false ∧ d.reqNovsr = false ∧
    d.key.vexPp = 0 ∧ d.key.reqF3 = false ∧
    d.mapNo = expectedLegacyMap ops ∧
    d.key.req66?.all (· == h66) = true ∧ d.key.reqRexW? = none ∧
    (d.hasDf64 || d.hasForce64) = false ∧
    d.key.opcodes = ops ∧ d.key.srmBase? = none ∧
    d.key.modIs3? = some isReg ∧ d.key.regFixed? = none ∧
    d.key.immShape = .none ∧ descExpectedMemWidth d = memW ∧
    1 ≤ ops.length ∧ ops.length ≤ 3 ∧
    (!ops.isEmpty && isOpcodeHeadByte (ops.headD 0) && !(ops == [0x0F])) = true ∧
    (h66 = true → rolesHasVec d.roles = true ∧ isRefining66Iclass d.key.iclass = true) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases isReg <;> decide

private theorem encodeSseBinNoImm_core {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5, 6])
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeSseBinOp (sseBinNoImmInfo k).1 (sseBinNoImmInfo k).2.1
          (sseBinNoImmInfo k).2.2.1 none resRip (.avx (.xmm rd)) s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (sseBinNoImmInfo k).1 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      x.env.get "PREFIX66" = (if (sseBinNoImmInfo k).2.1 then 1 else 0) ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
        xedAvxRmMatches (sseBinNoImmInfo k).2.2.2.2 s o1 pc (encodePacket p).length labels := by
  let ic := (sseBinNoImmInfo k).1
  let h66 := (sseBinNoImmInfo k).2.1
  let ops := (sseBinNoImmInfo k).2.2.1
  let memW := (sseBinNoImmInfo k).2.2.2.2
  unfold encodeSseBinOp at h
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    simp only [hd, bind, Except.bind] at h
    match s with
    | .avx (.xmm rs) =>
      cases hs : xmmToReg64? rs with
      | none => simp [hs] at h
      | some r64s =>
        simp only [hs, Except.ok.injEq] at h
        have hpkt := h.symm
        have hpr := sseBinNoImmDesc_props hk true; dsimp only at hpr
        rcases hpr with ⟨hic, hvex, hnov, hpp, hf3, hmap, h66ok, hrw, hdf, hopc, hsrm, hmod,
          hrf, himm, _, hl1, hl3, hhead, href⟩
        have hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 :=
          encodePacket_len_bounds_legacy (p := p) (by rw [hpkt]) (by simp)
            (by rw [hpkt]; simpa using hl1) (by rw [hpkt]; simpa using hl3)
            (fun _ hb => by simp [hpkt] at hb)
        have hval : validPacket p = true :=
          validPacket_legacy_ops_rm (p := p) (by rw [hpkt]) (by simp) (by rw [hpkt])
            (by rw [hpkt]) (by rw [hpkt]; exact hhead) rfl hlen
        let desc := sseBinNoImmDesc k true
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_legacy (p := p) (by rw [hpkt]) (by rw [hpkt, hic]) hvex
            (by simp [desc, sseBinNoImmDesc]) hpp hf3 (by rw [hpkt]; exact hmap) h66ok
            (by rw [hrw]; exact option_elim_const_true _) (Or.inl hdf)
            (by rw [hpkt, hopc]) (by rw [hpkt, hsrm]; rfl)
            (by rw [hpkt, hmod, hrf]; rfl) (by rw [hpkt, himm]; rfl)
            (by first | rfl | cases isStore <;> rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_sseBinNoImm hk true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.xmmR, .xmmB] := by
          simpa [desc, sseBinNoImmDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hrex := rexr_of_legacy_mkRex hfin (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_sse hfin (by rw [hpkt]) href
        exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2,
          hpre.2.2.2.1, hpre.2.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
          ⟨_, ho1, by rw [hrex.2.2, hreg.2.2]; exact xmmToReg64_matches hs⟩⟩
    | .mem a =>
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h (sseBin_mem_body_len_eq ic h66 ops .none r64d a)
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        have hpkt := hk'.symm
        have hpr := sseBinNoImmDesc_props hk false; dsimp only at hpr
        rcases hpr with ⟨hic, hvex, hnov, hpp, hf3, hmap, h66ok, hrw, hdf, hopc, hsrm, hmod,
          hrf, himm, hmwD, hl1, hl3, hhead, href⟩
        have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
        have hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 :=
          encodePacket_len_bounds_legacy (p := p) (by rw [hpkt]) (by simp)
            (by rw [hpkt]; simpa using hl1) (by rw [hpkt]; simpa using hl3)
            (fun _ hb => by simp [hpkt] at hb)
        have hval : validPacket p = true :=
          validPacket_legacy_ops_rm (p := p) (rm := .mem ma) (by rw [hpkt]) (by simp)
            (by rw [hpkt]) (by rw [hpkt]) (by rw [hpkt]; exact hhead) hva hlen
        let desc := sseBinNoImmDesc k false
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_legacy (p := p) (by rw [hpkt]) (by rw [hpkt, hic]) hvex
            (by simp [desc, sseBinNoImmDesc]) hpp hf3 (by rw [hpkt]; exact hmap) h66ok
            (by rw [hrw]; exact option_elim_const_true _) (Or.inl hdf)
            (by rw [hpkt, hopc]) (by rw [hpkt, hsrm]; rfl)
            (by rw [hpkt, hmod, hrf]; rfl) (by rw [hpkt, himm]; rfl)
            (by first | rfl | cases isStore <;> rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_sseBinNoImm hk false) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.xmmR, .mem] := by
          simpa [desc, sseBinNoImmDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hrex := rexr_of_legacy_mkRex hfin (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
        have hpre := prefix_fields_of_final_sse hfin (by rw [hpkt]) href
        obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha ⟨hrex.2.1, hrex.2.2⟩
          (fun c d32 _ _ hrr => hrip c d32 hrr) ho1 rfl
        have hmw : o1.width = memW :=
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hmwD
        exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2,
          hpre.2.2.2.1, hpre.2.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
          ⟨m, hm, hmw, hxm⟩⟩

private theorem sseBinImmDesc_props {k : Nat} (hk : k ∈ [0, 1, 2]) (isReg : Bool) :
    let (ic, ops, _) := sseBinImmInfo k
    let d := sseBinImmDesc k isReg
    d.key.iclass = ic ∧ d.key.isVex = false ∧ d.reqNovsr = false ∧
    d.key.vexPp = 0 ∧ d.key.reqF3 = false ∧
    d.mapNo = expectedLegacyMap ops ∧
    d.key.req66?.all (· == true) = true ∧ d.key.reqRexW? = none ∧
    (d.hasDf64 || d.hasForce64) = false ∧
    d.key.opcodes = ops ∧ d.key.srmBase? = none ∧
    d.key.modIs3? = some isReg ∧ d.key.regFixed? = none ∧
    d.key.immShape = .uimm8 ∧ descExpectedMemWidth d = "dq" ∧
    1 ≤ ops.length ∧ ops.length ≤ 3 ∧
    (!ops.isEmpty && isOpcodeHeadByte (ops.headD 0) && !(ops == [0x0F])) = true ∧
    (rolesHasVec d.roles = true ∧ isRefining66Iclass d.key.iclass = true) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> cases isReg <;> decide

private theorem encodeSseBinImm_core {k : Nat} (hk : k ∈ [0, 1, 2])
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {imm : ConstExpr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeSseBinOp (sseBinImmInfo k).1 true (sseBinImmInfo k).2.1
          (some imm) resRip (.avx (.xmm rd)) s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (sseBinImmInfo k).1 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 1 ∧
      ∃ o0 o1 o2 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
        xedAvxRmMatches "dq" s o1 pc (encodePacket p).length labels ∧
        evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat := by
  let ic := (sseBinImmInfo k).1
  let ops := (sseBinImmInfo k).2.1
  unfold encodeSseBinOp at h
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    simp only [hd, bind, Except.bind] at h
    cases him : resolveImm8Const ic imm with
    | error _ => rw [him] at h; cases h
    | ok imm8 =>
      rw [him] at h; dsimp only at h
      obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
      match s with
      | .avx (.xmm rs) =>
        cases hs : xmmToReg64? rs with
        | none => simp [hs] at h
        | some r64s =>
          simp only [hs, Except.ok.injEq] at h
          have hpkt := h.symm
          have hpr := sseBinImmDesc_props hk true; dsimp only at hpr
          rcases hpr with ⟨hic, hvex, hnov, hpp, hf3, hmap, h66ok, hrw, hdf, hopc, hsrm, hmod,
            hrf, himm, _, hl1, hl3, hhead, href⟩
          have hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 :=
            encodePacket_len_bounds_legacy (p := p) (by rw [hpkt]) (by simp)
              (by rw [hpkt]; simpa using hl1) (by rw [hpkt]; simpa using hl3)
              (fun _ hb => by simp [hpkt] at hb)
          have hval : validPacket p = true :=
            validPacket_legacy_ops_rm (p := p) (by rw [hpkt]) (by simp) (by rw [hpkt])
              (by rw [hpkt]) (by rw [hpkt]; exact hhead) rfl hlen
          let desc := sseBinImmDesc k true
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_legacy (p := p) (by rw [hpkt]) (by rw [hpkt, hic]) hvex
              (by simp [desc, sseBinImmDesc]) hpp hf3 (by rw [hpkt]; exact hmap) h66ok
              (by rw [hrw]; exact option_elim_const_true _) (Or.inl hdf)
              (by rw [hpkt, hopc]) (by rw [hpkt, hsrm]; rfl)
              (by rw [hpkt, hmod, hrf]; rfl) (by rw [hpkt, himm]; rfl)
              (by first | rfl | cases isStore <;> rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
            encodePacket_decodes_of_desc tail (hasFormSpec_sseBinImm hk true) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands = some [.xmmR, .xmmB, .imm] := by
            simpa [desc, sseBinImmDesc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hrex := rexr_of_legacy_mkRex hfin (by rw [hpkt])
          have hreg := modrm_fields_of_final hfin (by rw [hpkt])
          have hpre := prefix_fields_of_final_sse hfin (by rw [hpkt]) (fun _ => href)
          have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
          obtain ⟨iv, hiv, hivEq⟩ := ho2
          exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2,
            hpre.2.2.2.1, hpre.2.2.2.2.1, o0, o1, o2, n, hopsEq,
            ⟨_, ho0, by rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
            ⟨_, ho1, by rw [hrex.2.2, hreg.2.2]; exact xmmToReg64_matches hs⟩,
            hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩
      | .mem a =>
        obtain ⟨_, _, hk'⟩ :=
          withRipEst_spec h (sseBin_mem_body_len_eq ic true ops (.u8 imm8) r64d a)
        try dsimp only [bind, Bind.bind, Except.bind] at hk'
        cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
        | error _ => rw [ha] at hk'; cases hk'
        | ok ma =>
          rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
          have hpkt := hk'.symm
          have hpr := sseBinImmDesc_props hk false; dsimp only at hpr
          rcases hpr with ⟨hic, hvex, hnov, hpp, hf3, hmap, h66ok, hrw, hdf, hopc, hsrm, hmod,
            hrf, himm, hmwD, hl1, hl3, hhead, href⟩
          have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
          have hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 :=
            encodePacket_len_bounds_legacy (p := p) (by rw [hpkt]) (by simp)
              (by rw [hpkt]; simpa using hl1) (by rw [hpkt]; simpa using hl3)
              (fun _ hb => by simp [hpkt] at hb)
          have hval : validPacket p = true :=
            validPacket_legacy_ops_rm (p := p) (rm := .mem ma) (by rw [hpkt]) (by simp)
              (by rw [hpkt]) (by rw [hpkt]) (by rw [hpkt]; exact hhead) hva hlen
          let desc := sseBinImmDesc k false
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_legacy (p := p) (by rw [hpkt]) (by rw [hpkt, hic]) hvex
              (by simp [desc, sseBinImmDesc]) hpp hf3 (by rw [hpkt]; exact hmap) h66ok
              (by rw [hrw]; exact option_elim_const_true _) (Or.inl hdf)
              (by rw [hpkt, hopc]) (by rw [hpkt, hsrm]; rfl)
              (by rw [hpkt, hmod, hrf]; rfl) (by rw [hpkt, himm]; rfl)
              (by first | rfl | cases isStore <;> rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_sseBinImm hk false) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands = some [.xmmR, .mem, .imm] := by
            simpa [desc, sseBinImmDesc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hrex := rexr_of_legacy_mkRex hfin (by rw [hpkt])
          have hreg := hfin.2.2.2.1
          rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
          have hpre := prefix_fields_of_final_sse hfin (by rw [hpkt]) (fun _ => href)
          obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha ⟨hrex.2.1, hrex.2.2⟩
            (fun c d32 _ _ hrr => hrip c d32 hrr) ho1 rfl
          have hmw : o1.width = "dq" :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hmwD
          have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
          obtain ⟨iv, hiv, hivEq⟩ := ho2
          exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2.2,
            hpre.2.2.2.1, hpre.2.2.2.2.1, o0, o1, o2, n, hopsEq,
            ⟨_, ho0, by rw [hrex.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
            ⟨m, hm, hmw, hxm⟩, hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

/-! ## 5. VEX AVX / AVX2 Family Soundness (`W128` + `W256`) -/

private theorem vexMoveDesc_props (isDqu is256 isStore isReg : Bool) :
    let d := vexMoveDesc isDqu is256 isStore isReg
    d.key.iclass = (if isDqu then "VMOVDQU" else "VMOVUPS") ∧
    rolesUseYmm d.roles = is256 ∧
    d.key.vexPp = decodeVexPp ((if isDqu then (2#2 : BitVec 2) else 0#2).toNat) ∧
    descExpectedMemWidth d = (if is256 then "qq" else "dq") := by
  cases isDqu <;> cases is256 <;> cases isStore <;> cases isReg <;> decide

private theorem encodeVexMove_core (isDqu : Bool) {aw : AvxWidth}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem aw} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVexMove (if isDqu then "VMOVDQU" else "VMOVUPS")
          (if isDqu then 2#2 else 0#2)
          (if isDqu then 0x6F else 0x10)
          (if isDqu then 0x7F else 0x11) aw resRip d s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    let ic := if isDqu then "VMOVDQU" else "VMOVUPS"
    let memW := if aw == .W256 then "qq" else "dq"
    (aw = .W128 ∨ aw = .W256) ∧
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = ic ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        xedAvxRmMatches memW d o0 pc (encodePacket p).length labels ∧
        xedAvxRmMatches memW s o1 pc (encodePacket p).length labels := by
  have haw : aw = .W128 ∨ aw = .W256 := by
    cases aw
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases h
  refine ⟨haw, ?_⟩
  let ic := if isDqu then "VMOVDQU" else "VMOVUPS"
  let pp : BitVec 2 := if isDqu then 2#2 else 0#2
  let opL : UInt8 := if isDqu then 0x6F else 0x10
  let opS : UInt8 := if isDqu then 0x7F else 0x11
  let l := aw == .W256
  let memW := if l then "qq" else "dq"
  have hmemCore : ∀ (isStore : Bool) (reg : AvxReg aw) (r64 : Reg64) (a : AddrExpr) (ma : MemAddr),
      avxRegToReg64? reg = some r64 →
      p = { iclass := ic,
            spine := .vexAvx (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 1#5 false 0#4 l pp,
            opcodes := [if isStore then opS else opL],
            modrm? := some (regLo3 r64, .mem ma) } →
      resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a = .ok ma →
      ∃ x : XedDecodedInst,
        XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
        x.len = (encodePacket p).length ∧ x.iclass = ic ∧
        x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
        x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
        ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
          xedAvxRmMatches memW (if isStore then .mem a else .avx reg) o0
            pc (encodePacket p).length labels ∧
          xedAvxRmMatches memW (if isStore then .avx reg else .mem a) o1
            pc (encodePacket p).length labels := by
    intro isStore reg r64 a ma hr hpkt ha
    have hpr := vexMoveDesc_props isDqu l isStore false
    have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
    have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
      (by rw [hpkt]) (by simp [hpkt, encodeImm])
    have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
      (by simp [hpkt]) (by rw [hpkt])
      (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
    let desc := vexMoveDesc isDqu l isStore false
    have hopc : p.opcodes = desc.key.opcodes := by
      rw [hpkt]; cases isDqu <;> cases isStore <;> rfl
    have hmat : PacketMatchesDesc p false false desc = true :=
      packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; exact hpr.1.symm)
        rfl rfl hpr.2.1 rfl rfl rfl hpr.2.2.1 (Or.inr rfl) rfl hopc
        (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
    obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
      encodePacket_decodes_of_desc_w tail (hasFormSpec_vexMove isDqu l isStore false) hval hmat
        (fun hc => by cases hc)
    have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
    have hreg := hfin.2.2.2.1; rw [show p.modrm? = some (regLo3 r64, .mem ma) by rw [hpkt]] at hreg
    have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
    cases isStore
    · have hroles2 : collectOpRoles form.operands =
          some [if l then .ymmR else .xmmR, .mem] := by
        simpa [desc, vexMoveDesc] using hroles
      obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
      have hrM := roleOp_avxRegR_matches haw hr hvf.2.2.1 hreg.2.1 ho0
      obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
        ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1
        (by cases l <;> rfl)
      have hmw : o1.width = memW :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hpr.2.2.2
      exact ⟨_, hxd, rfl, hpr.1, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
        o0, o1, hopsEq, hrM, ⟨m, hm, hmw, hxm⟩⟩
    · have hroles2 : collectOpRoles form.operands =
          some [.mem, if l then .ymmR else .xmmR] := by
        simpa [desc, vexMoveDesc] using hroles
      obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
      have hrM := roleOp_avxRegR_matches haw hr hvf.2.2.1 hreg.2.1 ho1
      obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
        ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho0
        (by cases l <;> rfl)
      have hmw : o0.width = memW :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hpr.2.2.2
      exact ⟨_, hxd, rfl, hpr.1, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
        o0, o1, hopsEq, ⟨m, hm, hmw, hxm⟩, hrM⟩
  unfold encodeVexMove at h
  have hawOk : (aw != .W128 && aw != .W256) = false := by rcases haw with rfl | rfl <;> rfl
  simp only [hawOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  match d, s with
  | .avx rd, .avx rs =>
    cases hd : avxRegToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      cases hs : avxRegToReg64? rs with
      | none => simp [hd, hs] at h
      | some r64s =>
        simp only [hd, hs, Except.ok.injEq] at h
        have hpkt := h.symm
        have hpr := vexMoveDesc_props isDqu l false true
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        let desc := vexMoveDesc isDqu l false true
        have hopc : p.opcodes = desc.key.opcodes := by rw [hpkt]; cases isDqu <;> rfl
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; exact hpr.1.symm)
            rfl rfl hpr.2.1 rfl rfl rfl hpr.2.2.1 (Or.inr rfl) rfl hopc
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_vexMove isDqu l false true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands =
            some [if l then .ymmR else .xmmR, if l then .ymmB else .xmmB] := by
          simpa [desc, vexMoveDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        exact ⟨_, hxd, rfl, hpr.1, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
          o0, o1, hopsEq,
          roleOp_avxRegR_matches haw hd hvf.2.2.1 hreg.2.1 ho0,
          roleOp_avxRegB_matches haw hs hvf.2.2.2.2.1 hreg.2.2 ho1⟩
  | .avx rd, .mem a =>
    cases hd : avxRegToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      simp only [hd] at h
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h (vexMove_mem_body_len_eq ic pp opL l r64d a)
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        exact hmemCore false rd r64d a ma hd hk'.symm ha
  | .mem a, .avx rs =>
    cases hs : avxRegToReg64? rs with
    | none => simp [hs] at h
    | some r64s =>
      simp only [hs] at h
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h (vexMove_mem_body_len_eq ic pp opS l r64s a)
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        exact hmemCore true rs r64s a ma hs hk'.symm ha
  | .mem _, .mem _ => cases h

private theorem vexGprXferDesc_props (isOut isW64 isReg : Bool) :
    let d := vexGprXferDesc isOut isW64 isReg
    rolesUseYmm d.roles = false ∧
    descExpectedMemWidth d = (if isW64 then "q" else "d") := by
  cases isOut <;> cases isW64 <;> cases isReg <;> decide

private theorem encodeVexGprXfer_core (isOut : Bool) {n : Width}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rx : RegMm} {gprRm : RegOrMem n} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVexGprXfer isOut n resRip rx gprRm = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    (n = .W32 ∨ n = .W64) ∧
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.iclass = (if n == .W64 then "VMOVQ" else "VMOVD") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
        (if isOut then
          xedVexGprRmMatches gprRm o0 pc (encodePacket p).length labels ∧
            (∃ nm, o1.reg? = some nm ∧ xedXmmRegMatches rx nm)
         else
          (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rx nm) ∧
            xedVexGprRmMatches gprRm o1 pc (encodePacket p).length labels) := by
  have hn : n = .W32 ∨ n = .W64 := by
    cases n
    · cases h
    · cases h
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨hn, ?_⟩
  unfold encodeVexGprXfer at h
  have hnOk : (n != .W32 && n != .W64) = false := by rcases hn with rfl | rfl <;> rfl
  simp only [hnOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  cases hx : xmmToReg64? rx with
  | none => simp [hx] at h
  | some r64x =>
    simp only [hx] at h
    let isW64 := n == .W64
    let ic := if isW64 then "VMOVQ" else "VMOVD"
    match gprRm with
    | .reg rg =>
      dsimp only [bind, Except.bind] at h
      cases hrg : resolveReg64 rg with
      | error _ => rw [hrg] at h; cases h
      | ok r64g =>
        rw [hrg] at h; simp only [Except.ok.injEq] at h
        have hpkt := h.symm
        have hpr := vexGprXferDesc_props isOut isW64 true
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        let desc := vexGprXferDesc isOut isW64 true
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
            rfl rfl hpr.1 rfl rfl (by simp [desc, vexGprXferDesc, isW64]) rfl
            (Or.inr rfl) rfl (by rw [hpkt]; cases isOut <;> rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_vexGprXfer isOut isW64 true) hval hmat
            (fun hc => by cases hc)
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        have hxmm :
            xedXmmRegMatches rx (xmmNames.getD (env₂.get "REXR" * 8 + env₂.get "REG") "XMM0") := by
          rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hx
        cases isOut
        · have hroles2 : collectOpRoles form.operands =
              some [.xmmR, if isW64 then .reg64B else .reg32B] := by
            simpa [desc, vexGprXferDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          have hgM : ∃ nm, o1.reg? = some nm ∧ xedRegMatches rg nm := by
            rcases hn with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32B) (resolveReg64_spec hrg)
                ⟨rfl, ho1, hvf.2.2.2.2.1, hreg.2.2⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64B) (resolveReg64_spec hrg)
                ⟨rfl, ho1, hvf.2.2.2.2.1, hreg.2.2⟩
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, hopsEq, ⟨_, ho0, hxmm⟩, hgM⟩
        · have hroles2 : collectOpRoles form.operands =
              some [if isW64 then .reg64B else .reg32B, .xmmR] := by
            simpa [desc, vexGprXferDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          have hgM : ∃ nm, o0.reg? = some nm ∧ xedRegMatches rg nm := by
            rcases hn with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32B) (resolveReg64_spec hrg)
                ⟨rfl, ho0, hvf.2.2.2.2.1, hreg.2.2⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64B) (resolveReg64_spec hrg)
                ⟨rfl, ho0, hvf.2.2.2.2.1, hreg.2.2⟩
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, hopsEq, hgM, ⟨_, ho1, hxmm⟩⟩
    | .mem a =>
      let opc : UInt8 :=
        if isW64 then (if isOut then 0xD6 else 0x7E) else (if isOut then 0x7E else 0x6E)
      let pp : BitVec 2 := if isW64 then (if isOut then 1#2 else 2#2) else 1#2
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h (vexMove_mem_body_len_eq ic pp opc false r64x a)
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        have hpkt := hk'.symm
        have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
        have hpr := vexGprXferDesc_props isOut isW64 false
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
        let desc := vexGprXferDesc isOut isW64 false
        have hwok : desc.key.reqRexW?.all (· == false) = true := by
          rcases hn with rfl | rfl <;> cases isOut <;> decide
        have hpp : desc.key.vexPp = decodeVexPp pp.toNat := by
          rcases hn with rfl | rfl <;> cases isOut <;> decide
        have hopc : p.opcodes = desc.key.opcodes := by
          rw [hpkt]; rcases hn with rfl | rfl <;> cases isOut <;> rfl
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
            rfl rfl hpr.1 rfl rfl hwok hpp (Or.inr rfl) rfl hopc (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_vexGprXfer isOut isW64 false) hval hmat
            (fun hc => by cases hc)
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 r64x, .mem ma) by rw [hpkt]] at hreg
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        have hxmm :
            xedXmmRegMatches rx (xmmNames.getD (env₂.get "REXR" * 8 + env₂.get "REG") "XMM0") := by
          rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hx
        cases isOut
        · have hroles2 : collectOpRoles form.operands = some [.xmmR, .mem] := by
            simpa [desc, vexGprXferDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
            ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1 rfl
          have hmw : o1.width = (if isW64 then "q" else "d") :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hpr.2
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, hopsEq, ⟨_, ho0, hxmm⟩, ⟨m, hm, hmw, hxm⟩⟩
        · have hroles2 : collectOpRoles form.operands = some [.mem, .xmmR] := by
            simpa [desc, vexGprXferDesc] using hroles
          obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
          obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
            ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho0 rfl
          have hmw : o0.width = (if isW64 then "q" else "d") :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hpr.2
          exact ⟨_, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, hopsEq, ⟨m, hm, hmw, hxm⟩, ⟨_, ho1, hxmm⟩⟩

private theorem encodeVpaddd_sound {aw : AvxWidth}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d s1 s2 : AvxRegOrMem aw} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVpaddd aw resRip d s1 s2 = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 aw (.vpadd .W32 d s1 s2)) pc labels := by
  have haw : aw = .W128 ∨ aw = .W256 := by
    cases aw
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases h
  unfold encodeVpaddd at h
  have hawOk : (aw != .W128 && aw != .W256) = false := by rcases haw with rfl | rfl <;> rfl
  simp only [hawOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  match d, s1 with
  | .mem _, _ | .avx _, .mem _ => cases h
  | .avx rd, .avx r1 =>
    cases hd : avxRegToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      cases h1 : avxRegToReg64? r1 with
      | none => simp [hd, h1] at h
      | some r64n =>
        simp only [hd, h1] at h
        let l := aw == .W256
        match s2 with
        | .avx r2 =>
          cases h2 : avxRegToReg64? r2 with
          | none => simp [h2] at h
          | some r64s =>
            simp only [h2, Except.ok.injEq] at h
            have hpkt := h.symm
            have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
              (by rw [hpkt]) (by simp [hpkt, encodeImm])
            have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
              (by simp [hpkt]) (by rw [hpkt])
              (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
            let desc := vpadddDesc l true
            have hymm : rolesUseYmm desc.roles = l := by
              have h0 : ∀ b, rolesUseYmm (vpadddDesc b true).roles = b := by
                intro b; cases b <;> decide
              exact h0 l
            have hmat : PacketMatchesDesc p false false desc = true :=
              packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hymm
                rfl rfl rfl rfl (Or.inl rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
                (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
              encodePacket_decodes_of_desc tail (hasFormSpec_vpaddd l true) hval hmat
                (fun hc => by cases hc)
            have hroles3 : collectOpRoles form.operands =
                some [if l then .ymmR else .xmmR, if l then .ymmN else .xmmN,
                      if l then .ymmB else .xmmB] := by
              simpa [desc, vpadddDesc] using hroles
            obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
            have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
            have hreg := modrm_fields_of_final hfin (by rw [hpkt])
            have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
            have ho0M := roleOp_avxRegR_matches haw hd hvf.2.2.1 hreg.2.1 ho0
            have ho1M := roleOp_avxRegN_matches haw h1 hvf.2.2.2.2.2.1 hvf.2.2.2.2.2.2 ho1
            have ho2M := roleOp_avxRegB_matches haw h2 hvf.2.2.2.2.1 hreg.2.2 ho2
            rcases haw with rfl | rfl <;>
              exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
                by simp, rfl, hpre.2.2.2.1, o0, o1, o2, hopsEq, ho0M, ho1M, ho2M⟩
        | .mem a =>
          obtain ⟨_, _, hk'⟩ := withRipEst_spec h (vpaddd_mem_body_len_eq l r64d r64n a)
          try dsimp only [bind, Bind.bind, Except.bind] at hk'
          cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
          | error _ => rw [ha] at hk'; cases hk'
          | ok ma =>
            rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
            have hpkt := hk'.symm
            have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
            have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
              (by rw [hpkt]) (by simp [hpkt, encodeImm])
            have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
              (by simp [hpkt]) (by rw [hpkt])
              (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
            let desc := vpadddDesc l false
            have hymm : rolesUseYmm desc.roles = l := by
              have h0 : ∀ b, rolesUseYmm (vpadddDesc b false).roles = b := by
                intro b; cases b <;> decide
              exact h0 l
            have hmwD : descExpectedMemWidth desc = (if l then "qq" else "dq") := by
              have h0 : ∀ b, descExpectedMemWidth (vpadddDesc b false) =
                  (if b then "qq" else "dq") := by
                intro b; cases b <;> decide
              exact h0 l
            have hmat : PacketMatchesDesc p false false desc = true :=
              packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hymm
                rfl rfl rfl rfl (Or.inl rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
                (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
              encodePacket_decodes_of_desc_w tail (hasFormSpec_vpaddd l false) hval hmat
                (fun hc => by cases hc)
            have hroles3 : collectOpRoles form.operands =
                some [if l then .ymmR else .xmmR, if l then .ymmN else .xmmN, .mem] := by
              simpa [desc, vpadddDesc] using hroles
            obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
            have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
            have hreg := hfin.2.2.2.1
            rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
            have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
            obtain ⟨m, hm, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
              ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2
              (by cases l <;> rfl)
            have hmw : o2.width = (if l then "qq" else "dq") :=
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hm).trans hmwD
            have ho0M := roleOp_avxRegR_matches haw hd hvf.2.2.1 hreg.2.1 ho0
            have ho1M := roleOp_avxRegN_matches haw h1 hvf.2.2.2.2.2.1 hvf.2.2.2.2.2.2 ho1
            rcases haw with rfl | rfl <;>
              exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
                by simp, rfl, hpre.2.2.2.1, o0, o1, o2, hopsEq, ho0M, ho1M, ⟨m, hm, hmw, hxm⟩⟩

private theorem encodeVpsrld_sound {aw : AvxWidth}
    {d s : AvxRegOrMem aw} {imm : ConstExpr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVpsrld aw d s imm = .ok p) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 aw (.vpsrl .W32 d s (.imm8 imm))) pc labels := by
  have haw : aw = .W128 ∨ aw = .W256 := by
    cases aw
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases h
  unfold encodeVpsrld at h
  have hawOk : (aw != .W128 && aw != .W256) = false := by rcases haw with rfl | rfl <;> rfl
  simp only [hawOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  match d, s with
  | .mem _, _ | .avx _, .mem _ => cases h
  | .avx rd, .avx rs =>
    cases hd : avxRegToReg64? rd with
    | none => simp [hd] at h
    | some r64d =>
      cases hs : avxRegToReg64? rs with
      | none => simp [hd, hs] at h
      | some r64s =>
        simp only [hd, hs] at h
        cases him : resolveImm8Const "vpsrld" imm with
        | error _ => rw [him] at h; cases h
        | ok imm8 =>
          rw [him] at h; simp only [Except.ok.injEq] at h
          have hpkt := h.symm
          obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
          let l := aw == .W256
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
          let desc := vpsrldDesc l
          have hymm : rolesUseYmm desc.roles = l := by
            have h0 : ∀ b, rolesUseYmm (vpsrldDesc b).roles = b := by
              intro b; cases b <;> decide
            exact h0 l
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hymm
              rfl rfl rfl rfl (Or.inl rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
            encodePacket_decodes_of_desc tail (hasFormSpec_vpsrld l) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [if l then .ymmN else .xmmN, if l then .ymmB else .xmmB, .imm] := by
            have h0 : ∀ b, (vpsrldDesc b).roles =
                [if b then .ymmN else .xmmN, if b then .ymmB else .xmmB, .imm] := by
              intro b; cases b <;> rfl
            simpa [desc, h0 l] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := modrm_fields_of_final hfin (by rw [hpkt])
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
          obtain ⟨iv, hiv, hivEq⟩ := ho2
          have ho0M := roleOp_avxRegN_matches haw hd hvf.2.2.2.2.2.1 hvf.2.2.2.2.2.2 ho0
          have ho1M := roleOp_avxRegB_matches haw hs hvf.2.2.2.2.1 hreg.2.2 ho1
          rcases haw with rfl | rfl <;>
            exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
              by simp, rfl, hpre.2.2.2.1, o0, o1, o2, n, hopsEq, ho0M, ho1M,
              hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

private theorem encodeVmovqReg_sound {rd rs : RegMm} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : (do
      let some r64d := xmmToReg64? rd | throw "vmovq requires XMM0..XMM15"
      let some r64s := xmmToReg64? rs | throw "vmovq requires XMM0..XMM15"
      @Except.ok String EncPacket
        { iclass := "VMOVQ",
          spine := .vexAvx (regHi1 r64d) false (regHi1 r64s) 1#5 false 0#4 false 2#2,
          opcodes := [0x7E], modrm? := some (regLo3 r64d, .reg r64s) }) = .ok p) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs))) pc labels := by
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    cases hs : xmmToReg64? rs with
    | none => simp [hd, hs] at h
    | some r64s =>
      simp only [hd, hs, Except.ok.injEq] at h
      have hpkt := h.symm
      have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
        (by rw [hpkt]) (by simp [hpkt, encodeImm])
      have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
        (by simp [hpkt]) (by rw [hpkt])
        (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
      have hmat : PacketMatchesDesc p false false vmovqRegDesc = true :=
        packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
          rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail hasFormSpec_vmovqReg hval hmat (fun hc => by cases hc)
      have hroles2 : collectOpRoles form.operands = some [.xmmR, .xmmB] := by
        simpa [vmovqRegDesc] using hroles
      obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
      have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
      have hreg := modrm_fields_of_final hfin (by rw [hpkt])
      have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
      exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
        rfl, hpre.2.2.2.1, o0, o1, hopsEq,
        ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
        ⟨_, ho1, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches hs⟩⟩

private theorem encodeVzeroupper_sound {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : p = { iclass := "VZEROUPPER",
               spine := .vexAvx false false false 1#5 false 0#4 false 0#2,
               opcodes := [0x77] }) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 .vzeroupper) pc labels := by
  have hlen := encodePacket_len_bounds_vexAvx p (by rw [h]) (by simp [h])
    (by rw [h]) (by simp [h, encodeImm])
  have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [h]⟩
    (by simp [h]) (by rw [h]) (fun _ _ hm => by simp [h] at hm) hlen
  have hmat : PacketMatchesDesc p false false vzeroupperDesc = true :=
    packetMatchesDesc_vexAvx (p := p) (by rw [h]; rfl) (by rw [h]; rfl) rfl rfl rfl
      rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [h]; rfl) (by rw [h]; rfl)
      (by rw [h]; rfl) (by rw [h]; rfl)
  obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
    encodePacket_decodes_of_desc tail hasFormSpec_vzeroupper hval hmat (fun hc => by cases hc)
  have hroles0 : collectOpRoles form.operands = some [] := by
    simpa [vzeroupperDesc] using hroles
  have hpre := prefix_fields_of_final_vexAvx hfin (by rw [h])
  exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
    rfl, hpre.2.2.2.1, nonSuppOps_0 (env := env₂) hroles0⟩

/-! ## 6. Unified `encodeAvxPacket_sound` -/

theorem encodeAvxPacket_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {aw : AvxWidth} {op : AvxOperation aw} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeAvxPacket resRip aw op = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 aw op) pc labels := by
  cases aw with
  | W512 =>
    cases op with
    | vmovdqu32 d s =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, _, o0, oMask, o1, hops, hmsk, hm0, hm1⟩ :=
        encodeEvexMove_core false tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, oMask, o1, hops, hmsk, hm0, hm1⟩
    | vmovupd d s =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, _, o0, oMask, o1, hops, hmsk, hm0, hm1⟩ :=
        encodeEvexMove_core true tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, oMask, o1, hops, hmsk, hm0, hm1⟩
    | vaddpd rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩ :=
        encodeEvexPd3_core (k := 0) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩
    | vsubpd rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩ :=
        encodeEvexPd3_core (k := 1) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩
    | vmulpd rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩ :=
        encodeEvexPd3_core (k := 2) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩
    | vfmadd231pd rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩ :=
        encodeEvexPd3_core (k := 3) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩
    | vpandq rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩ :=
        encodeEvexPd3_core (k := 4) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩
    | vpxorq rd r1 s2 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      obtain ⟨x, hxd, hl, ha0, hs0, hl0, hr0, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩ :=
        encodeEvexPd3_core (k := 5) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, oMask, o1, o2,
        hops, hmsk, hm0, hm1, hm2⟩
    | vpternlog n d s2 s3 imm =>
      cases n <;> try (cases h; done)
      exact encodeEvexTernlogD_sound tail h hrip
    | vpsrl n d s sc =>
      cases n with
      | W8 | W16 => cases h
      | W32 =>
        cases sc with
        | regOrMem _ => cases h
        | imm8 _ => unfold encodeAvxPacket encodeVpsrld at h; cases h
      | W64 =>
        cases d with | mem _ => cases h | avx rd =>
        cases rd with | zmm _ =>
        cases s with | mem _ => cases h | avx rs =>
        cases rs with | zmm _ =>
        cases sc with | regOrMem _ => cases h | imm8 imm =>
        exact encodeEvexShiftQ_sound false tail h
    | vpsll n d s sc =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx rd =>
      cases rd with | zmm _ =>
      cases s with | mem _ => cases h | avx rs =>
      cases rs with | zmm _ =>
      cases sc with | regOrMem _ => cases h | imm8 imm =>
      exact encodeEvexShiftQ_sound true tail h
    | vbroadcastsd rd s =>
      cases rd with | zmm _ => exact encodeEvexBroadcastSd_sound tail h hrip
    | vinsertf64x4 rd r1 s2 imm =>
      cases rd with | zmm _ => cases r1 with | zmm _ => exact encodeEvexInsert64x4_sound tail h hrip
    | vextractf64x4 d rs imm =>
      cases rs with | zmm _ => exact encodeEvexExtract64x4_sound tail h hrip
    | vpand d s1 _ | vpxor d s1 _ =>
      cases d <;> cases s1 <;>
        (unfold encodeAvxPacket at h; try (unfold encodeVexPd3 at h); cases h)
    | vpcmpeq n d s1 _ =>
      cases n <;> try (cases h; done)
      cases d <;> cases s1 <;>
        (unfold encodeAvxPacket at h; try (unfold encodeVexPd3 at h); cases h)
    | vpadd n _ _ _ =>
      cases n <;> (unfold encodeAvxPacket at h; try (unfold encodeVpaddd at h); cases h)
    | _ => cases h
  | W256 =>
    cases op with
    | vmovups d s =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, hops, hm0, hm1⟩ :=
        encodeVexMove_core false tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, o1, hops, hm0, hm1⟩
    | vmovdqu d s =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, hops, hm0, hm1⟩ :=
        encodeVexMove_core true tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, o1, hops, hm0, hm1⟩
    | vpadd n d s1 s2 =>
      cases n <;> try (cases h; done)
      exact encodeVpaddd_sound tail h hrip
    | vpsrl n d s sc =>
      cases n with
      | W32 =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        exact encodeVpsrld_sound tail h
      | W64 =>
        cases d with | mem _ => cases h | avx _ =>
        cases s with | mem _ => cases h | avx _ =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0,
          o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩ :=
          encodeVexShiftQ_core false tail h
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
          o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩
      | W8 | W16 => cases h
    | vpsll n d s sc =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s with | mem _ => cases h | avx _ =>
      cases sc with | regOrMem _ => cases h | imm8 _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0,
        o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩ :=
        encodeVexShiftQ_core true tail h
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
        o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩
    | vpand d s1 s2 =>
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 0) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vpxor d s1 s2 =>
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 1) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vpcmpeq n d s1 s2 =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 2) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vaddpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 3) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vsubpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 4) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vmulpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 5) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vfmadd231pd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 6) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vunpcklpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 7) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vunpckhpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 8) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vbroadcastsd rd s =>
      cases rd with | ymm _ => exact encodeVbroadcastsd_sound tail h hrip
    | vcvtps2pd rd s =>
      cases rd with | ymm _ => exact encodeVcvtps2pd_sound tail h hrip
    | vinsertf128 rd r1 s2 imm =>
      cases rd with | ymm _ => cases r1 with | ymm _ => exact encodeVinsertf128_sound tail h hrip
    | vextractf128 d rs imm =>
      cases rs with | ymm _ => exact encodeVextractf128_sound tail h hrip
    | _ => cases h
  | W128 =>
    cases op with
    | movups d s => exact encodeMovups_sound tail h hrip
    | movaps d s =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, _, o0, o1, hops, hm0, hm1⟩ :=
        encodeSseMove_core (k := 0) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, o1, hops, xedAvx128RmMatches_of_ps hm0, xedAvx128RmMatches_of_ps hm1⟩
    | movdqu d s =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, _, o0, o1, hops, hm0, hm1⟩ :=
        encodeSseMove_core (k := 1) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, o1, hops, hm0, hm1⟩
    | movdqa d s =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, hp66, o0, o1, hops, hm0, hm1⟩ :=
        encodeSseMove_core (k := 2) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, hp66,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, o1, hops, hm0, hm1⟩
    | addps d s =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, _, o0, o1, hops, hm0, hm1⟩ :=
          encodeSseBinNoImm_core (k := 0) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, hops, hm0,
          xedAvx128RmMatches_of_ps hm1⟩
    | subps d s =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, _, o0, o1, hops, hm0, hm1⟩ :=
          encodeSseBinNoImm_core (k := 1) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, hops, hm0,
          xedAvx128RmMatches_of_ps hm1⟩
    | padd n d s =>
      cases n <;> try (cases h; done)
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, hp66, o0, o1, hops, hm0, hm1⟩ :=
          encodeSseBinNoImm_core (k := 2) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, hp66, o0, o1, hops, hm0, hm1⟩
    | pshufb d s =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, hp66, o0, o1, hops, hm0, hm1⟩ :=
          encodeSseBinNoImm_core (k := 3) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, hp66, o0, o1, hops, hm0, hm1⟩
    | sha256rnds2 d s =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, _, o0, o1, hops, hm0, hm1⟩ :=
          encodeSseBinNoImm_core (k := 4) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, hops, hm0, hm1⟩
    | sha256msg1 d s =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, _, o0, o1, hops, hm0, hm1⟩ :=
          encodeSseBinNoImm_core (k := 5) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, hops, hm0, hm1⟩
    | sha256msg2 d s =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, _, o0, o1, hops, hm0, hm1⟩ :=
          encodeSseBinNoImm_core (k := 6) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, hops, hm0, hm1⟩
    | pshufd d s imm =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, hp66, hbody⟩ :=
          encodeSseBinImm_core (k := 0) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, hp66, hbody⟩
    | palignr d s imm =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, hp66, hbody⟩ :=
          encodeSseBinImm_core (k := 1) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, hp66, hbody⟩
    | pblendw d s imm =>
      match d with
      | .mem _ => cases h
      | .avx (.xmm _) =>
        dsimp only [encodeAvxPacket] at h
        obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, hp66, hbody⟩ :=
          encodeSseBinImm_core (k := 2) (by decide) tail h hrip
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, hp66, hbody⟩
    | vmovIn n rd s =>
      cases rd with | xmm rx =>
      obtain ⟨hn, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, hops, hm0, hm1⟩ :=
        encodeVexGprXfer_core false tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hn, hic, ho0, o0, o1, hops, hm0, hm1⟩
    | vmovOut n d rs =>
      cases rs with | xmm rx =>
      obtain ⟨hn, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, hops, hm0, hm1⟩ :=
        encodeVexGprXfer_core true tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hn, hic, ho0, o0, o1, hops, hm0, hm1⟩
    | vmovq rd rs =>
      cases rd with | xmm _ => cases rs with | xmm _ =>
      exact encodeVmovqReg_sound tail h
    | vzeroupper =>
      unfold encodeAvxPacket at h; simp only [Except.ok.injEq] at h
      exact encodeVzeroupper_sound tail h.symm
    | vmovups d s =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, hops, hm0, hm1⟩ :=
        encodeVexMove_core false tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, o1, hops, hm0, hm1⟩
    | vmovdqu d s =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, hops, hm0, hm1⟩ :=
        encodeVexMove_core true tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
        (by cases d <;> cases s <;> first | exact trivial | cases h),
        o0, o1, hops, hm0, hm1⟩
    | vpadd n d s1 s2 =>
      cases n <;> try (cases h; done)
      exact encodeVpaddd_sound tail h hrip
    | vpsrl n d s sc =>
      cases n with
      | W32 =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        exact encodeVpsrld_sound tail h
      | W64 =>
        cases d with | mem _ => cases h | avx _ =>
        cases s with | mem _ => cases h | avx _ =>
        cases sc with | regOrMem _ => cases h | imm8 _ =>
        obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0,
          o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩ :=
          encodeVexShiftQ_core false tail h
        exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
          o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩
      | W8 | W16 => cases h
    | vpsll n d s sc =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s with | mem _ => cases h | avx _ =>
      cases sc with | regOrMem _ => cases h | imm8 _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0,
        o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩ :=
        encodeVexShiftQ_core true tail h
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0,
        o0, o1, o2, n, hops, hm0, hm1, hev, h0, h256, hi⟩
    | vaddsd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexScalar3_core (k := 0) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vsubsd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexScalar3_core (k := 1) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vmulsd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexScalar3_core (k := 2) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vdivsd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexScalar3_core (k := 3) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vsqrtsd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexScalar3_core (k := 4) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vfmadd231sd rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      obtain ⟨x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexScalar3_core (k := 5) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vucomisd r1 s2 =>
      cases r1 with | xmm _ => exact encodeVucomisd_sound tail h hrip
    | vcvtsi2sd n rd r1 s2 =>
      cases rd with | xmm _ => cases r1 with | xmm _ => exact encodeVcvtsi2sd_sound tail h hrip
    | vcvttsd2si n rd s => exact encodeVcvttsd2si_sound tail h hrip
    | vpand d s1 s2 =>
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 0) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vpxor d s1 s2 =>
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 1) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vpcmpeq n d s1 s2 =>
      cases n <;> try (cases h; done)
      cases d with | mem _ => cases h | avx _ =>
      cases s1 with | mem _ => cases h | avx _ =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 2) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vaddpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 3) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vsubpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 4) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vmulpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 5) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vfmadd231pd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 6) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vunpcklpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 7) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | vunpckhpd rd r1 s2 =>
      obtain ⟨haw, x, hxd, hl, hic, ha0, hs0, hl0, hr0, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩ :=
        encodeVexPd3_core (k := 8) (by decide) tail h hrip
      exact ⟨x, hxd, hl, ⟨ha0, hs0, hl0, hr0⟩, haw, hic, ho0, o0, o1, o2, hops, hm0, hm1, hm2⟩
    | _ => cases h

end LeanQbe.T.Amd64.AsmV2
