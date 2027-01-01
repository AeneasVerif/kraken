module

public import LeanQbe.T.Amd64.AsmV2.InstrSoundVecF64
import LeanQbe.T.Logic.PeelTactics

/-!
# VEX128/VEX256 Bitwise & Packed `f64` Encoding Soundness (`InstrSoundVecAvx2`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves length-invariance, RIP-zero
progress, and `XedKrakenDecodeRel` soundness for the 13 AVX/AVX2/FMA3 operations:
`vpand`, `vpxor`, `vpcmpeqd`, `vpsrlq`, `vpsllq`, `vaddpd`, `vsubpd`, `vmulpd`,
`vfmadd231pd`, `vbroadcastsd`, `vunpcklpd`, `vinsertf128`, `vextractf128`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken Kraken.X64

/-! ## 1. Shared AVX2 Operand & Role Helpers -/

private theorem ymmToReg64_matches {r : RegMm} {r64 : Reg64} (h : xmmToReg64? r = some r64) :
    xedYmmRegMatches r
      (ymmNames.getD ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat) "YMM0") := by
  unfold xedYmmRegMatches
  cases r <;> dsimp only [xmmToReg64?] at h <;> cases h <;> decide

private theorem roleOp_avxRegR {aw : AvxWidth} {reg : AvxReg aw} {r64 : Reg64}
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
    exact ⟨_, hrole, by rw [hrr, hreg]; exact xmmToReg64_matches hr⟩
  · cases reg with | ymm r =>
    simp only [RoleOpMatches] at hrole
    exact ⟨_, hrole, by rw [hrr, hreg]; exact ymmToReg64_matches hr⟩

private theorem roleOp_avxRegB {aw : AvxWidth} {reg : AvxReg aw} {r64 : Reg64}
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
    exact ⟨_, hrole, by rw [hrb, hrm]; exact xmmToReg64_matches hr⟩
  · cases reg with | ymm r =>
    simp only [RoleOpMatches] at hrole
    exact ⟨_, hrole, by rw [hrb, hrm]; exact ymmToReg64_matches hr⟩

private theorem roleOp_avxRegN {aw : AvxWidth} {reg : AvxReg aw} {r64 : Reg64}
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
    exact ⟨_, hrole, by rw [hd3, hd210, vex_vvvv_reg64_idx]; exact xmmToReg64_matches hr⟩
  · cases reg with | ymm r =>
    simp only [RoleOpMatches] at hrole
    exact ⟨_, hrole, by rw [hd3, hd210, vex_vvvv_reg64_idx]; exact ymmToReg64_matches hr⟩

/-! ## 2. Descriptors & Kernel Membership (`avx2Descs_ok`) -/

@[expose] def vexPd3Info : Nat → String × BitVec 5 × Bool × UInt8
  | 0 => ("VPAND",       1#5, false, 0xDB)
  | 1 => ("VPXOR",       1#5, false, 0xEF)
  | 2 => ("VPCMPEQD",    1#5, false, 0x76)
  | 3 => ("VADDPD",      1#5, false, 0x58)
  | 4 => ("VSUBPD",      1#5, false, 0x5C)
  | 5 => ("VMULPD",      1#5, false, 0x59)
  | 6 => ("VFMADD231PD", 2#5, true,  0xB8)
  | 7 => ("VUNPCKLPD",   1#5, false, 0x14)
  | _ => ("VUNPCKHPD",   1#5, false, 0x15)

@[expose] def vexPd3Desc (k : Nat) (isYmm isReg : Bool) : XedFormDesc :=
  let (ic, m, w, opc) := vexPd3Info k
  let rR := if isYmm then OpRole.ymmR else .xmmR
  let rN := if isYmm then OpRole.ymmN else .xmmN
  let rB := if isReg then (if isYmm then OpRole.ymmB else .xmmB) else .mem
  ⟨⟨ic, true, [opc], none, some isReg, none, none, false,
      if w then some true else none, 1, .none⟩,
    m.toNat, false, false, false, [rR, rN, rB]⟩

@[expose] def vexShiftQDesc (isLeft isYmm : Bool) : XedFormDesc :=
  ⟨⟨if isLeft then "VPSLLQ" else "VPSRLQ", true, [0x73], none, some true,
      some (if isLeft then 6 else 2), none, false, none, 1, .uimm8⟩,
    1, false, false, false,
    [if isYmm then .ymmN else .xmmN, if isYmm then .ymmB else .xmmB, .imm]⟩

@[expose] def vbroadcastsdDesc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VBROADCASTSD", true, [0x19], none, some isReg, none, none, false,
      some false, 1, .none⟩,
    2, false, false, true, [.ymmR, if isReg then .xmmB else .mem]⟩

@[expose] def vcvtps2pdDesc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VCVTPS2PD", true, [0x5A], none, some isReg, none, none, false,
      none, 0, .none⟩,
    1, false, false, true, [.ymmR, if isReg then .xmmB else .mem]⟩

@[expose] def vinsertf128Desc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VINSERTF128", true, [0x18], none, some isReg, none, none, false,
      some false, 1, .uimm8⟩,
    3, false, false, false, [.ymmR, .ymmN, if isReg then .xmmB else .mem, .imm]⟩

@[expose] def vextractf128Desc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VEXTRACTF128", true, [0x19], none, some isReg, none, none, false,
      some false, 1, .uimm8⟩,
    3, false, false, true, [if isReg then .xmmB else .mem, .ymmR, .imm]⟩

private theorem avx2BitDescs_ok :
    (let c := [ruleChunkVecAvx2Bit]
     ([0, 1, 2].all fun k => [false, true].all fun y => [false, true].all fun r =>
       hasFormInChunks c (vexPd3Desc k y r)) &&
     ([false, true].all fun l => [false, true].all fun y =>
       hasFormInChunks c (vexShiftQDesc l y))) = true := by
  decide

private theorem avx2PdDescs_ok :
    (let c := [ruleChunkVecAvx2Pd]
     ([3, 4, 5, 6, 7, 8].all fun k => [false, true].all fun y => [false, true].all fun r =>
       hasFormInChunks c (vexPd3Desc k y r)) &&
     ([false, true].all fun r => hasFormInChunks c (vbroadcastsdDesc r)) &&
     ([false, true].all fun r => hasFormInChunks c (vcvtps2pdDesc r)) &&
     ([false, true].all fun r => hasFormInChunks c (vinsertf128Desc r)) &&
     ([false, true].all fun r => hasFormInChunks c (vextractf128Desc r))) = true := by
  decide

private theorem hasFormSpec_vexPd3_bit {k : Nat} (hk : k ∈ [0, 1, 2])
    (y r : Bool) : hasFormSpec (vexPd3Desc k y r) = true := by
  has_form_spec_auto avx2BitDescs_ok [ruleChunkVecAvx2Bit]

private theorem hasFormSpec_vexPd3_pd {k : Nat} (hk : k ∈ [3, 4, 5, 6, 7, 8])
    (y r : Bool) : hasFormSpec (vexPd3Desc k y r) = true := by
  has_form_spec_auto avx2PdDescs_ok [ruleChunkVecAvx2Pd]

private theorem hasFormSpec_vexPd3 {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8])
    (y r : Bool) : hasFormSpec (vexPd3Desc k y r) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasFormSpec_vexPd3_bit (by decide) y r
  · exact hasFormSpec_vexPd3_bit (by decide) y r
  · exact hasFormSpec_vexPd3_bit (by decide) y r
  · exact hasFormSpec_vexPd3_pd (by decide) y r
  · exact hasFormSpec_vexPd3_pd (by decide) y r
  · exact hasFormSpec_vexPd3_pd (by decide) y r
  · exact hasFormSpec_vexPd3_pd (by decide) y r
  · exact hasFormSpec_vexPd3_pd (by decide) y r
  · exact hasFormSpec_vexPd3_pd (by decide) y r

private theorem hasFormSpec_vexShiftQ (l y : Bool) :
    hasFormSpec (vexShiftQDesc l y) = true := by
  has_form_spec_auto avx2BitDescs_ok [ruleChunkVecAvx2Bit]

private theorem hasFormSpec_vbroadcastsd (r : Bool) :
    hasFormSpec (vbroadcastsdDesc r) = true := by
  has_form_spec_auto avx2PdDescs_ok [ruleChunkVecAvx2Pd]

private theorem hasFormSpec_vcvtps2pd (r : Bool) :
    hasFormSpec (vcvtps2pdDesc r) = true := by
  has_form_spec_auto avx2PdDescs_ok [ruleChunkVecAvx2Pd]

private theorem hasFormSpec_vinsertf128 (r : Bool) :
    hasFormSpec (vinsertf128Desc r) = true := by
  has_form_spec_auto avx2PdDescs_ok [ruleChunkVecAvx2Pd]

private theorem hasFormSpec_vextractf128 (r : Bool) :
    hasFormSpec (vextractf128Desc r) = true := by
  has_form_spec_auto avx2PdDescs_ok [ruleChunkVecAvx2Pd]

/-! ## 3. `RipLenInv`, Length Invariance, & Zero-RIP Progress -/

theorem vexAvx_mem_imm_body_len_eq (ic : String) (m : BitVec 5) (w : Bool) (vvvv : BitVec 4)
    (l : Bool) (pp : BitVec 2) (opc : UInt8) (r64d : Reg64) (a : AddrExpr) (imm8 : BitVec 8) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := ic,
          spine := .vexAvx (regHi1 r64d) x b m w vvvv l pp,
          opcodes := [opc], modrm? := some (regLo3 r64d, .mem ma), imm := .u8 imm8 }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨regLo3 r64d, fun _ => rfl⟩

theorem encodeVexPd3_len_eq (ic : String) (m : BitVec 5) (w : Bool) (opc : UInt8) (aw : AvxWidth)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : AvxReg aw} {s2 : AvxRegOrMem aw} {p1 p2 : EncPacket}
    (h1 : encodeVexPd3 ic m w opc aw rr1 rd r1 s2 = .ok p1)
    (h2 : encodeVexPd3 ic m w opc aw rr2 rd r1 s2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVexPd3 at h1 h2
  cases haw : (aw != .W128 && aw != .W256)
  · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h1 h2
    cases hd : avxRegToReg64? rd <;> simp [hd] at h1 h2
    cases h1r : avxRegToReg64? r1 <;> simp [h1r] at h1 h2
    match s2 with
    | .avx _ => rw [h1] at h2; cases h2; rfl
    | .mem a =>
      exact withRipEst_ok_len_inv
        (vexAvx_mem_body_len_eq ic m w _ (aw == .W256) 1#2 opc _ a) h1 h2
  · rw [haw] at h1; cases h1

theorem encodeVbroadcastsd_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeVbroadcastsd rr1 rd s = .ok p1) (h2 : encodeVbroadcastsd rr2 rd s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVbroadcastsd at h1 h2
  cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
  match s with
  | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv
      (vexAvx_mem_body_len_eq "VBROADCASTSD" 2#5 false 0#4 true 1#2 0x19 _ a) h1 h2

theorem encodeVcvtps2pd_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeVcvtps2pd rr1 rd s = .ok p1) (h2 : encodeVcvtps2pd rr2 rd s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVcvtps2pd at h1 h2
  cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
  match s with
  | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv
      (vexAvx_mem_body_len_eq "VCVTPS2PD" 1#5 false 0#4 true 0#2 0x5A _ a) h1 h2

theorem encodeVinsertf128_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W128} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeVinsertf128 rr1 rd r1 s2 imm = .ok p1)
    (h2 : encodeVinsertf128 rr2 rd r1 s2 imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVinsertf128 at h1 h2
  cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
  cases h1r : xmmToReg64? r1 <;> simp [h1r] at h1 h2
  cases him : resolveImm8Const "vinsertf128" imm with
  | error _ => rw [him] at h1; cases h1
  | ok imm8 =>
    rw [him] at h1 h2; dsimp only [bind, Except.bind] at h1 h2
    match s2 with
    | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
    | .mem a =>
      exact withRipEst_ok_len_inv
        (vexAvx_mem_imm_body_len_eq "VINSERTF128" 3#5 false _ true 1#2 0x18 _ a imm8) h1 h2

theorem encodeVextractf128_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W128} {rs : RegMm} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeVextractf128 rr1 d rs imm = .ok p1)
    (h2 : encodeVextractf128 rr2 d rs imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVextractf128 at h1 h2
  cases hs : xmmToReg64? rs <;> simp [hs] at h1 h2
  cases him : resolveImm8Const "vextractf128" imm with
  | error _ => rw [him] at h1; cases h1
  | ok imm8 =>
    rw [him] at h1 h2; dsimp only [bind, Except.bind] at h1 h2
    match d with
    | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
    | .mem a =>
      exact withRipEst_ok_len_inv
        (vexAvx_mem_imm_body_len_eq "VEXTRACTF128" 3#5 false 0#4 true 1#2 0x19 _ a imm8) h1 h2

theorem encodeVexPd3_ok_zero (ic : String) (m : BitVec 5) (w : Bool) (opc : UInt8) (aw : AvxWidth)
    {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : AvxReg aw} {s2 : AvxRegOrMem aw} {p : EncPacket}
    (h : encodeVexPd3 ic m w opc aw rr rd r1 s2 = .ok p) :
    ∃ p0, encodeVexPd3 ic m w opc aw (fun _ _ => .ok 0#32) rd r1 s2 = .ok p0 := by
  unfold encodeVexPd3 at h ⊢
  cases haw : (aw != .W128 && aw != .W256)
  · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hd : avxRegToReg64? rd <;> simp [hd] at h ⊢
    cases h1r : avxRegToReg64? r1 <;> simp [h1r] at h ⊢
    match s2 with
    | .avx _ => exact ⟨p, h⟩
    | .mem _ => exact withRipEst_ok_zero h
  · rw [haw] at h; cases h

theorem encodeVbroadcastsd_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    (h : encodeVbroadcastsd rr rd s = .ok p) :
    ∃ p0, encodeVbroadcastsd (fun _ _ => .ok 0#32) rd s = .ok p0 := by
  unfold encodeVbroadcastsd at h ⊢
  cases hd : xmmToReg64? rd <;> simp [hd] at h ⊢
  match s with
  | .avx (.xmm _) => exact ⟨p, h⟩
  | .mem _ => exact withRipEst_ok_zero h

theorem encodeVcvtps2pd_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    (h : encodeVcvtps2pd rr rd s = .ok p) :
    ∃ p0, encodeVcvtps2pd (fun _ _ => .ok 0#32) rd s = .ok p0 := by
  unfold encodeVcvtps2pd at h ⊢
  cases hd : xmmToReg64? rd <;> simp [hd] at h ⊢
  match s with
  | .avx (.xmm _) => exact ⟨p, h⟩
  | .mem _ => exact withRipEst_ok_zero h

theorem encodeVinsertf128_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W128} {imm : ConstExpr} {p : EncPacket}
    (h : encodeVinsertf128 rr rd r1 s2 imm = .ok p) :
    ∃ p0, encodeVinsertf128 (fun _ _ => .ok 0#32) rd r1 s2 imm = .ok p0 := by
  unfold encodeVinsertf128 at h ⊢
  cases hd : xmmToReg64? rd <;> simp [hd] at h ⊢
  cases h1r : xmmToReg64? r1 <;> simp [h1r] at h ⊢
  cases him : resolveImm8Const "vinsertf128" imm with
  | error _ => simp only [him, bind, Except.bind] at h; cases h
  | ok imm8 =>
    simp only [him, bind, Except.bind] at h ⊢
    match s2 with
    | .avx (.xmm _) => exact ⟨p, h⟩
    | .mem _ => exact withRipEst_ok_zero h

theorem encodeVextractf128_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W128} {rs : RegMm} {imm : ConstExpr} {p : EncPacket}
    (h : encodeVextractf128 rr d rs imm = .ok p) :
    ∃ p0, encodeVextractf128 (fun _ _ => .ok 0#32) d rs imm = .ok p0 := by
  unfold encodeVextractf128 at h ⊢
  cases hs : xmmToReg64? rs <;> simp [hs] at h ⊢
  cases him : resolveImm8Const "vextractf128" imm with
  | error _ => simp only [him, bind, Except.bind] at h; cases h
  | ok imm8 =>
    simp only [him, bind, Except.bind] at h ⊢
    match d with
    | .avx (.xmm _) => exact ⟨p, h⟩
    | .mem _ => exact withRipEst_ok_zero h

/-! ## 4. Per-Family AVX2 Encoding Soundness Theorems -/

private theorem vexPd3Desc_props {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8])
    (isYmm isReg : Bool) :
    let (ic, m, w, opc) := vexPd3Info k
    let d := vexPd3Desc k isYmm isReg
    d.key.iclass = ic ∧ d.mapNo = m.toNat ∧ rolesUseYmm d.roles = isYmm ∧
    d.key.reqRexW?.all (· == w) = true ∧ d.key.vexPp = decodeVexPp (1#2).toNat ∧
    d.key.opcodes = [opc] ∧ descExpectedMemWidth d = (if isYmm then "qq" else "dq") := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases isYmm <;> cases isReg <;> decide

theorem encodeVexPd3_core {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8]) {aw : AvxWidth}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : AvxReg aw} {s2 : AvxRegOrMem aw} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVexPd3 (vexPd3Info k).1 (vexPd3Info k).2.1 (vexPd3Info k).2.2.1
          (vexPd3Info k).2.2.2 aw resRip rd r1 s2 = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    (aw = .W128 ∨ aw = .W256) ∧
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (vexPd3Info k).1 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r1 nm) ∧
        xedAvxRmMatches (if aw == .W256 then "qq" else "dq") s2 o2 pc
          (encodePacket p).length labels := by
  have haw : aw = .W128 ∨ aw = .W256 := by
    cases aw <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
  let ic := (vexPd3Info k).1
  let m := (vexPd3Info k).2.1
  let w := (vexPd3Info k).2.2.1
  let opc := (vexPd3Info k).2.2.2
  let l := aw == .W256
  unfold encodeVexPd3 at h
  have hawOk : (aw != .W128 && aw != .W256) = false := by rcases haw with rfl | rfl <;> rfl
  simp only [hawOk, Bool.false_eq_true, ↓reduceIte] at h
  cases hd : avxRegToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    cases h1 : avxRegToReg64? r1 with
    | none => simp [hd, h1] at h
    | some r64n =>
      simp only [hd, h1] at h
      match s2 with
      | .avx r2 =>
        cases h2 : avxRegToReg64? r2 with
        | none => simp [h2] at h
        | some r64s =>
          simp only [h2, Except.ok.injEq] at h
          have hpkt := h.symm
          have hpr := vexPd3Desc_props hk l true; dsimp only at hpr
          rcases hpr with ⟨hic, hmap, hymm, hwok, hpp, hopc, _⟩
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
          let desc := vexPd3Desc k l true
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; exact hic.symm)
              rfl hmap hymm rfl rfl hwok hpp (Or.inl rfl) rfl (by rw [hpkt]; exact hopc.symm)
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
            encodePacket_decodes_of_desc tail (hasFormSpec_vexPd3 hk l true) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [if l then .ymmR else .xmmR, if l then .ymmN else .xmmN,
                    if l then .ymmB else .xmmB] := by
            simpa [desc, vexPd3Desc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := modrm_fields_of_final hfin (by rw [hpkt])
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          exact ⟨haw, _, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, o2, hopsEq,
            roleOp_avxRegR haw hd hvf.2.2.1 hreg.2.1 ho0,
            roleOp_avxRegN haw h1 hvf.2.2.2.2.2.1 hvf.2.2.2.2.2.2 ho1,
            roleOp_avxRegB haw h2 hvf.2.2.2.2.1 hreg.2.2 ho2⟩
      | .mem a =>
        obtain ⟨_, _, hk'⟩ :=
          withRipEst_spec h (vexAvx_mem_body_len_eq ic m w (encReg64 r64n) l 1#2 opc r64d a)
        try dsimp only [bind, Bind.bind, Except.bind] at hk'
        cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
        | error _ => rw [ha] at hk'; cases hk'
        | ok ma =>
          rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
          have hpkt := hk'.symm
          have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
          have hpr := vexPd3Desc_props hk l false; dsimp only at hpr
          rcases hpr with ⟨hic, hmap, hymm, hwok, hpp, hopc, hmwD⟩
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
          let desc := vexPd3Desc k l false
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; exact hic.symm)
              rfl hmap hymm rfl rfl hwok hpp (Or.inl rfl) rfl (by rw [hpkt]; exact hopc.symm)
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_vexPd3 hk l false) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [if l then .ymmR else .xmmR, if l then .ymmN else .xmmN, .mem] := by
            simpa [desc, vexPd3Desc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := hfin.2.2.2.1
          rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
            ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2
            (by cases l <;> rfl)
          have hmw : o2.width = (if l then "qq" else "dq") :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans hmwD
          exact ⟨haw, _, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, o2, hopsEq,
            roleOp_avxRegR haw hd hvf.2.2.1 hreg.2.1 ho0,
            roleOp_avxRegN haw h1 hvf.2.2.2.2.2.1 hvf.2.2.2.2.2.2 ho1,
            ⟨mem, hmem, hmw, hxm⟩⟩

theorem encodeVexShiftQ_core (isLeft : Bool) {aw : AvxWidth}
    {rd rs : AvxReg aw} {imm : ConstExpr} {p : EncPacket} (tail : List UInt8)
    (h : encodeVexShiftQ (if isLeft then "VPSLLQ" else "VPSRLQ")
          (if isLeft then 6#3 else 2#3) aw rd rs imm = .ok p) :
    (aw = .W128 ∨ aw = .W256) ∧
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (if isLeft then "VPSLLQ" else "VPSRLQ") ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches rs nm) ∧
        evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat := by
  have haw : aw = .W128 ∨ aw = .W256 := by
    cases aw <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
  unfold encodeVexShiftQ at h
  have hawOk : (aw != .W128 && aw != .W256) = false := by rcases haw with rfl | rfl <;> rfl
  simp only [hawOk, Bool.false_eq_true, ↓reduceIte] at h
  cases hd : avxRegToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    cases hs : avxRegToReg64? rs with
    | none => simp [hd, hs] at h
    | some r64s =>
      simp only [hd, hs] at h
      cases him : resolveImm8Const (if isLeft then "VPSLLQ" else "VPSRLQ") imm with
      | error _ => rw [him] at h; cases h
      | ok imm8 =>
        rw [him] at h; dsimp only [bind, Except.bind] at h
        simp only [Except.ok.injEq] at h
        have hpkt := h.symm
        obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
        let l := aw == .W256
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        let desc := vexShiftQDesc isLeft l
        have hymm : rolesUseYmm desc.roles = l := by
          have h0 : ∀ b1 b2, rolesUseYmm (vexShiftQDesc b1 b2).roles = b2 := by
            intro b1 b2; cases b1 <;> cases b2 <;> decide
          exact h0 isLeft l
        have hregFixed : (match p.modrm? with
          | none => desc.key.modIs3?.isNone && desc.key.regFixed?.isNone
          | some (reg3, .reg _) =>
            desc.key.modIs3? == some true && desc.key.regFixed?.all (· == reg3.toNat)
          | some (reg3, .mem _) =>
            desc.key.modIs3? == some false && desc.key.regFixed?.all (· == reg3.toNat)) = true := by
          rw [hpkt]
          have h0 : ∀ b1 b2,
              ((vexShiftQDesc b1 b2).key.modIs3? == some true &&
                (vexShiftQDesc b1 b2).key.regFixed?.all
                  (· == (if b1 then (6#3 : BitVec 3) else 2#3).toNat)) = true := by
            intro b1 b2; cases b1 <;> cases b2 <;> decide
          exact h0 isLeft l
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hymm
            rfl rfl rfl rfl (Or.inl rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            hregFixed (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_vexShiftQ isLeft l) hval hmat
            (fun hc => by cases hc)
        have hroles3 : collectOpRoles form.operands =
            some [if l then .ymmN else .xmmN, if l then .ymmB else .xmmB, .imm] := by
          simpa [desc, vexShiftQDesc] using hroles
        obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
        obtain ⟨iv, hiv, hivEq⟩ := ho2
        exact ⟨haw, _, hxd, rfl, rfl, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
          o0, o1, o2, n, hopsEq,
          roleOp_avxRegN haw hd hvf.2.2.2.2.2.1 hvf.2.2.2.2.2.2 ho0,
          roleOp_avxRegB haw hs hvf.2.2.2.2.1 hreg.2.2 ho1,
          hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

theorem encodeVbroadcastsd_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVbroadcastsd resRip rd s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W256 (.vbroadcastsd (.ymm rd) s)) pc labels := by
  unfold encodeVbroadcastsd at h
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    simp only [hd] at h
    match s with
    | .avx (.xmm rs) =>
      cases hs : xmmToReg64? rs with
      | none => simp [hs] at h
      | some r64s =>
        simp only [hs, Except.ok.injEq] at h
        have hpkt := h.symm
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        have hmat : PacketMatchesDesc p false false (vbroadcastsdDesc true) = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
            rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_vbroadcastsd true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.ymmR, .xmmB] := by
          simpa [vbroadcastsdDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          rfl, hpre.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hd⟩,
          ⟨_, ho1, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches hs⟩⟩
    | .mem a =>
      obtain ⟨_, _, hk'⟩ :=
        withRipEst_spec h (vexAvx_mem_body_len_eq "VBROADCASTSD" 2#5 false 0#4 true 1#2 0x19 r64d a)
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
        have hmat : PacketMatchesDesc p false false (vbroadcastsdDesc false) = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
            rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_vbroadcastsd false) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.ymmR, .mem] := by
          simpa [vbroadcastsdDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
          ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1
        have hmw : o1.width = "q" :=
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          rfl, hpre.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hd⟩,
          ⟨mem, hmem, hmw, hxm⟩⟩

theorem encodeVcvtps2pd_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVcvtps2pd resRip rd s = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W256 (.vcvtps2pd (.ymm rd) s)) pc labels := by
  unfold encodeVcvtps2pd at h
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    simp only [hd] at h
    match s with
    | .avx (.xmm rs) =>
      cases hs : xmmToReg64? rs with
      | none => simp [hs] at h
      | some r64s =>
        simp only [hs, Except.ok.injEq] at h
        have hpkt := h.symm
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        have hmat : PacketMatchesDesc p false false (vcvtps2pdDesc true) = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
            rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_vcvtps2pd true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.ymmR, .xmmB] := by
          simpa [vcvtps2pdDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          rfl, hpre.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hd⟩,
          ⟨_, ho1, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches hs⟩⟩
    | .mem a =>
      obtain ⟨_, _, hk'⟩ :=
        withRipEst_spec h (vexAvx_mem_body_len_eq "VCVTPS2PD" 1#5 false 0#4 true 0#2 0x5A r64d a)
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
        have hmat : PacketMatchesDesc p false false (vcvtps2pdDesc false) = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
            rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_vcvtps2pd false) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.ymmR, .mem] := by
          simpa [vcvtps2pdDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
          ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1
        have hmw : o1.width = "dq" :=
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          rfl, hpre.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hd⟩,
          ⟨mem, hmem, hmw, hxm⟩⟩

theorem encodeVinsertf128_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W128} {imm : ConstExpr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVinsertf128 resRip rd r1 s2 imm = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W256 (.vinsertf128 (.ymm rd) (.ymm r1) s2 imm)) pc labels := by
  unfold encodeVinsertf128 at h
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    cases h1 : xmmToReg64? r1 with
    | none => simp [hd, h1] at h
    | some r64n =>
      simp only [hd, h1] at h
      cases him : resolveImm8Const "vinsertf128" imm with
      | error _ => rw [him] at h; cases h
      | ok imm8 =>
        rw [him] at h; dsimp only [bind, Except.bind] at h
        obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
        match s2 with
        | .avx (.xmm rs) =>
          cases hs : xmmToReg64? rs with
          | none => simp [hs] at h
          | some r64s =>
            simp only [hs, Except.ok.injEq] at h
            have hpkt := h.symm
            have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
              (by rw [hpkt]) (by simp [hpkt, encodeImm])
            have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
              (by simp [hpkt]) (by rw [hpkt])
              (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
            have hmat : PacketMatchesDesc p false false (vinsertf128Desc true) = true :=
              packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
                rfl rfl rfl rfl (Or.inl rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
                (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
              encodePacket_decodes_of_desc tail (hasFormSpec_vinsertf128 true) hval hmat
                (fun hc => by cases hc)
            have hroles4 : collectOpRoles form.operands = some [.ymmR, .ymmN, .xmmB, .imm] := by
              simpa [vinsertf128Desc] using hroles
            obtain ⟨o0, o1, o2, o3, hopsEq, ho0, ho1, ho2, ho3⟩ := nonSuppOps_4 hroles4
            have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
            have hreg := modrm_fields_of_final hfin (by rw [hpkt])
            have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
            have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
            obtain ⟨iv, hiv, hivEq⟩ := ho3
            exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
              rfl, hpre.2.2.2.1, o0, o1, o2, o3, n, hopsEq,
              ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hd⟩,
              ⟨_, ho1, by rw [hvf.2.2.2.2.2.1, hvf.2.2.2.2.2.2, vex_vvvv_reg64_idx]
                          exact ymmToReg64_matches h1⟩,
              ⟨_, ho2, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches hs⟩,
              hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩
        | .mem a =>
          obtain ⟨_, _, hk'⟩ :=
            withRipEst_spec h
              (vexAvx_mem_imm_body_len_eq "VINSERTF128" 3#5 false (encReg64 r64n)
                true 1#2 0x18 r64d a imm8)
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
            have hmat : PacketMatchesDesc p false false (vinsertf128Desc false) = true :=
              packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
                rfl rfl rfl rfl (Or.inl rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
                (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
              encodePacket_decodes_of_desc_w tail (hasFormSpec_vinsertf128 false) hval hmat
                (fun hc => by cases hc)
            have hroles4 : collectOpRoles form.operands = some [.ymmR, .ymmN, .mem, .imm] := by
              simpa [vinsertf128Desc] using hroles
            obtain ⟨o0, o1, o2, o3, hopsEq, ho0, ho1, ho2, ho3⟩ := nonSuppOps_4 hroles4
            have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
            have hreg := hfin.2.2.2.1
            rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
            have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
            have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
            obtain ⟨iv, hiv, hivEq⟩ := ho3
            obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
              ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2
            have hmw : o2.width = "dq" :=
              (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
            exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
              rfl, hpre.2.2.2.1, o0, o1, o2, o3, n, hopsEq,
              ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hd⟩,
              ⟨_, ho1, by rw [hvf.2.2.2.2.2.1, hvf.2.2.2.2.2.2, vex_vvvv_reg64_idx]
                          exact ymmToReg64_matches h1⟩,
              ⟨mem, hmem, hmw, hxm⟩,
              hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

theorem encodeVextractf128_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W128} {rs : RegMm} {imm : ConstExpr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVextractf128 resRip d rs imm = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W256 (.vextractf128 d (.ymm rs) imm)) pc labels := by
  unfold encodeVextractf128 at h
  cases hs : xmmToReg64? rs with
  | none => simp [hs] at h
  | some r64s =>
    simp only [hs] at h
    cases him : resolveImm8Const "vextractf128" imm with
    | error _ => rw [him] at h; cases h
    | ok imm8 =>
      rw [him] at h; dsimp only [bind, Except.bind] at h
      obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
      match d with
      | .avx (.xmm rd) =>
        cases hd : xmmToReg64? rd with
        | none => simp [hd] at h
        | some r64d =>
          simp only [hd, Except.ok.injEq] at h
          have hpkt := h.symm
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
          have hmat : PacketMatchesDesc p false false (vextractf128Desc true) = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
              rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
            encodePacket_decodes_of_desc tail (hasFormSpec_vextractf128 true) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands = some [.xmmB, .ymmR, .imm] := by
            simpa [vextractf128Desc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := modrm_fields_of_final hfin (by rw [hpkt])
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
          obtain ⟨iv, hiv, hivEq⟩ := ho2
          exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
            rfl, hpre.2.2.2.1, o0, o1, o2, n, hopsEq,
            ⟨_, ho0, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches hd⟩,
            ⟨_, ho1, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hs⟩,
            hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩
      | .mem a =>
        obtain ⟨_, _, hk'⟩ :=
          withRipEst_spec h
            (vexAvx_mem_imm_body_len_eq "VEXTRACTF128" 3#5 false 0#4 true 1#2 0x19 r64s a imm8)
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
          have hmat : PacketMatchesDesc p false false (vextractf128Desc false) = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
              rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_vextractf128 false) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands = some [.mem, .ymmR, .imm] := by
            simpa [vextractf128Desc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := hfin.2.2.2.1
          rw [show p.modrm? = some (regLo3 r64s, .mem ma) by rw [hpkt]] at hreg
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
          obtain ⟨iv, hiv, hivEq⟩ := ho2
          obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
            ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho0
          have hmw : o0.width = "dq" :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
          exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
            rfl, hpre.2.2.2.1, o0, o1, o2, n, hopsEq,
            ⟨mem, hmem, hmw, hxm⟩,
            ⟨_, ho1, by rw [hvf.2.2.1, hreg.2.1]; exact ymmToReg64_matches hs⟩,
            hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

end LeanQbe.T.Amd64.AsmV2
