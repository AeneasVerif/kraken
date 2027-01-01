module

public import LeanQbe.T.Amd64.AsmV2.InstrSound2
public import LeanQbe.T.Amd64.AsmV2.InstrSound5
import LeanQbe.T.Logic.PeelTactics

/-!
# VEX Scalar `f64` Instruction Encoding Soundness (`InstrSoundVecF64`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Houses the shared `.vexAvx` packet-validity,
matching, and operand-bridge lemmas plus length-invariance, RIP-zero progress, and
`XedKrakenDecodeRel` soundness for all 9 scalar `f64` VEX128 operations (`vaddsd`, `vsubsd`,
`vmulsd`, `vdivsd`, `vsqrtsd`, `vfmadd231sd`, `vucomisd`, `vcvtsi2sd`, `vcvttsd2si`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken Kraken.X64

/-! ## 1. Shared `.vexAvx` Packet Validity, Matching, and Operand Bridge Helpers -/

theorem encodeSpine_vexAvx_len_le_3 (r x b : Bool) (m : BitVec 5)
    (w : Bool) (v : BitVec 4) (l : Bool) (pp : BitVec 2) :
    (encodeSpine (.vexAvx r x b m w v l pp)).length ≤ 3 := by
  dsimp only [encodeSpine]
  split <;> simp

theorem validPacket_vexAvx_std {p : EncPacket}
    (hsp : ∃ r x b m w v l pp, p.spine = .vexAvx r x b m w v l pp)
    (hop : p.opcodes ≠ [])
    (hsrm : p.srm? = none)
    (hrm : ∀ g rm, p.modrm? = some (g, rm) → validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true := by
  unfold validPacket
  rcases hsp with ⟨r, x, b, m, w, v, l, pp, hspEq⟩
  rw [hspEq]
  have h1 : (!p.opcodes.isEmpty) = true := by
    cases ho : p.opcodes with | nil => exact absurd ho hop | cons _ _ => rfl
  have h3 : p.modrm?.all (fun (_, rm) => validRm rm) = true := by
    cases hm : p.modrm? with
    | none => rfl
    | some pr => simp only [Option.all_some]; exact hrm pr.1 pr.2 hm
  simp only [h1, hsrm, Option.all_none, h3, hlen.1, hlen.2, Bool.and_true, decide_true]

theorem packetMatchesDesc_vexAvx {p : EncPacket} {d : XedFormDesc}
    {r x b : Bool} {mmmmm : BitVec 5} {w : Bool} {vvvv : BitVec 4} {l : Bool} {pp : BitVec 2}
    (hsp : p.spine = .vexAvx r x b mmmmm w vvvv l pp)
    (hic : p.iclass = d.key.iclass)
    (hvex : d.key.isVex = true) (hmap : d.mapNo = mmmmm.toNat)
    (hymm : rolesUseYmm d.roles = l)
    (h66 : d.key.req66? = none) (hf3 : d.key.reqF3 = false)
    (hwok : d.key.reqRexW?.all (· == w) = true)
    (hpp : d.key.vexPp = decodeVexPp pp.toNat)
    (hnov : d.reqNovsr = false ∨ vvvv = 0#4)
    (hdf : (d.hasDf64 || d.hasForce64) = false)
    (hopc : p.opcodes = d.key.opcodes)
    (hsrm : p.srm?.map Prod.fst = d.key.srmBase?)
    (hmod : (match p.modrm? with
      | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
      | some (reg3, .reg _) =>
        d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
      | some (reg3, .mem _) =>
        d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)) = true)
    (himm : (match p.imm, d.key.immShape with
      | .none, .none => true | .u8 _, .simm8 => true | .u8 _, .uimm8 => true
      | _, _ => false) = true) :
    PacketMatchesDesc p false false d = true := by
  unfold PacketMatchesDesc
  have hnov' : (!d.reqNovsr || vvvv == 0#4) = true := by
    rcases hnov with hf | hv <;> simp [*]
  rw [hsp]
  simp only [Bool.false_eq_true, ↓reduceIte, hdf, Bool.not_false, Bool.true_or, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨by simp [hic], by simp [hopc]⟩, by simp [hsrm]⟩, hmod⟩, ?_⟩, trivial⟩, ?_⟩
  · simp only [Bool.not_eq_true', beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨hvex, hmap⟩, hymm⟩, by simp [h66]⟩, hf3⟩, hwok⟩, hpp⟩, hnov'⟩
  · cases hi : p.imm <;> cases hs : d.key.immShape <;> simp [hi, hs] at himm ⊢

theorem vexAvx_fields_of_final {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {r x b : Bool} {m : BitVec 5} {w : Bool} {vvvv : BitVec 4}
    {l : Bool} {pp : BitVec 2}
    (hfin : FinalEnvAt p d isOne isRel env) (hdf : d.hasDf64 = false)
    (hf64 : d.hasForce64 = false) (hsp : p.spine = .vexAvx r x b m w vvvv l pp) :
    env.get "EOSZ" = (if w then 3 else 2) ∧
    env.get "REXW" = (if w then 1 else 0) ∧
    env.get "REXR" = (if r then 1 else 0) ∧
    env.get "REXX" = (if x then 1 else 0) ∧
    env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 := by
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  rcases h with ⟨_, _, _, _, _, _, _, hrw, hr, hx, hb, hd3, hd210⟩
  refine ⟨?_, hrw, hr, hx, hb, hd3, hd210⟩
  have he := hfin.1.2.2.2.2.2.1 (by simp [hdf, hf64])
  rw [he, hsp, expectedEosz]
  cases w <;> simp [hrw]

theorem prefix_fields_of_final_vexAvx {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {r x b : Bool} {m : BitVec 5} {w : Bool} {vvvv : BitVec 4}
    {l : Bool} {pp : BitVec 2}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hsp : p.spine = .vexAvx r x b m w vvvv l pp) :
    env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0 ∧ env.get "LOCK" = 0 ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 := by
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  exact ⟨hfin.1.2.2.1.2.1, hfin.1.2.2.1.2.2, hfin.1.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem xmmToReg64_matches {r : RegMm} {r64 : Reg64} (h : xmmToReg64? r = some r64) :
    xedXmmRegMatches r
      (xmmNames.getD ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat) "XMM0") := by
  unfold xedXmmRegMatches
  cases r <;> dsimp only [xmmToReg64?] at h <;> cases h <;> decide

theorem vex_vvvv_reg64_idx (r64 : Reg64) :
    15 - ((((15 - (encReg64 r64).toNat) / 8) % 2 * 8 +
      (15 - (encReg64 r64).toNat) % 8) % 16) =
    (if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat := by
  cases r64 <;> decide

theorem withRipEst_ok_len_inv
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} {p1 p2 : EncPacket}
    (hinv : RipLenInv mk)
    (h1 : withRipEst mk rr1 = .ok p1) (h2 : withRipEst mk rr2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  obtain ⟨p0, h0, hk1⟩ := withRipEst_spec h1 hinv
  obtain ⟨_, _, hk2⟩ := withRipEst_spec h2 hinv
  exact (hinv _ _ _ _ hk1 h0).trans (hinv _ _ _ _ h0 hk2)

theorem withRipEst_ok_zero
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {rr : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (h : withRipEst mk rr = .ok p) :
    ∃ p0, withRipEst mk (fun _ _ => .ok 0#32) = .ok p0 := by
  unfold withRipEst at h ⊢
  dsimp only [bind, Except.bind] at h ⊢
  cases h0 : mk (fun _ _ => .ok 0#32) with
  | error _ => rw [h0] at h; cases h
  | ok p0 => exact ⟨p0, rfl⟩

theorem encodePacket_len_bounds_vexAvx (p : EncPacket)
    {r x b : Bool} {m : BitVec 5} {w : Bool} {v : BitVec 4} {l : Bool} {pp : BitVec 2}
    (hsp : p.spine = .vexAvx r x b m w v l pp)
    (hop : p.opcodes.length = 1) (hsrm : p.srm? = none)
    (himm : (encodeImm p.imm).length ≤ 1) :
    1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 := by
  have hsl := encodeSpine_vexAvx_len_le_3 r x b m w v l pp
  refine encodePacket_len_bounds ?_ ?_ ?_ ?_
  · rw [hop]; omega
  · rw [hsp, hop, hsrm]; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
  · omega
  · intro _; rw [hsp, hop, hsrm]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## 2. VEX Scalar `f64` Descriptors & Kernel Membership (`f64Descs_ok`) -/

@[expose] def vexF64Bin3Info : Nat → String × BitVec 5 × Bool × BitVec 2 × UInt8
  | 0 => ("VADDSD",      1#5, false, 3#2, 0x58)
  | 1 => ("VSUBSD",      1#5, false, 3#2, 0x5C)
  | 2 => ("VMULSD",      1#5, false, 3#2, 0x59)
  | 3 => ("VDIVSD",      1#5, false, 3#2, 0x5E)
  | 4 => ("VSQRTSD",     1#5, false, 3#2, 0x51)
  | _ => ("VFMADD231SD", 2#5, true,  1#2, 0xB9)

@[expose] def vexF64Bin3Desc (k : Nat) (isReg : Bool) : XedFormDesc :=
  let (ic, m, w, pp, opc) := vexF64Bin3Info k
  ⟨⟨ic, true, [opc], none, some isReg, none, none, false,
      if w then some true else none, decodeVexPp pp.toNat, .none⟩,
    m.toNat, false, false, false, [.xmmR, .xmmN, if isReg then .xmmB else .mem]⟩

@[expose] def vucomisdDesc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VUCOMISD", true, [0x2E], none, some isReg, none, none, false, none, 1, .none⟩,
    1, false, false, true, [.xmmR, if isReg then .xmmB else .mem]⟩

@[expose] def vcvtsi2sdDesc (isW64 isReg : Bool) : XedFormDesc :=
  ⟨⟨"VCVTSI2SD", true, [0x2A], none, some isReg, none, none, false, some isW64, 2, .none⟩,
    1, false, false, false,
    [.xmmR, .xmmN, if isReg then (if isW64 then .reg64B else .reg32B) else .mem]⟩

@[expose] def vcvttsd2siDesc (isW64 isReg : Bool) : XedFormDesc :=
  ⟨⟨"VCVTTSD2SI", true, [0x2C], none, some isReg, none, none, false, some isW64, 2, .none⟩,
    1, false, false, true,
    [if isW64 then .reg64R else .reg32R, if isReg then .xmmB else .mem]⟩

private theorem f64Descs_ok :
    (let c := [ruleChunkVecF64]
     ([0, 1, 2, 3, 4, 5].all fun k => [false, true].all fun r =>
       hasFormInChunks c (vexF64Bin3Desc k r)) &&
     ([false, true].all fun r => hasFormInChunks c (vucomisdDesc r)) &&
     ([false, true].all fun w => [false, true].all fun r =>
       hasFormInChunks c (vcvtsi2sdDesc w r)) &&
     ([false, true].all fun w => [false, true].all fun r =>
       hasFormInChunks c (vcvttsd2siDesc w r))) = true := by
  decide

private theorem hasFormSpec_vexF64Bin3 {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5]) (r : Bool) :
    hasFormSpec (vexF64Bin3Desc k r) = true := by
  has_form_spec_auto f64Descs_ok [ruleChunkVecF64]

private theorem hasFormSpec_vucomisd (r : Bool) :
    hasFormSpec (vucomisdDesc r) = true := by
  has_form_spec_auto f64Descs_ok [ruleChunkVecF64]

private theorem hasFormSpec_vcvtsi2sd (w r : Bool) :
    hasFormSpec (vcvtsi2sdDesc w r) = true := by
  has_form_spec_auto f64Descs_ok [ruleChunkVecF64]

private theorem hasFormSpec_vcvttsd2si (w r : Bool) :
    hasFormSpec (vcvttsd2siDesc w r) = true := by
  has_form_spec_auto f64Descs_ok [ruleChunkVecF64]

/-! ## 3. `RipLenInv`, Length Invariance, & Zero-RIP Progress -/

theorem vexAvx_mem_body_len_eq (ic : String) (m : BitVec 5) (w : Bool) (vvvv : BitVec 4)
    (l : Bool) (pp : BitVec 2) (opc : UInt8) (r64d : Reg64) (a : AddrExpr) :
    RipLenInv (fun rr => do
      let ma ← resolveMemAddr rr 0 a
      let (x, b) := addrRexXB ma
      @Except.ok String EncPacket
        { iclass := ic,
          spine := .vexAvx (regHi1 r64d) x b m w vvvv l pp,
          opcodes := [opc], modrm? := some (regLo3 r64d, .mem ma) }) :=
  ripLenInv_resolveMemAddr_pure a _ (fun _ _ hxb => by dsimp only [addrRexXB] at hxb ⊢; rw [hxb])
    ⟨regLo3 r64d, fun _ => rfl⟩

theorem encodeVexScalar3_len_eq (ic : String) (m : BitVec 5) (w : Bool) (pp : BitVec 2)
    (opc : UInt8) {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeVexScalar3 ic m w pp opc rr1 rd r1 s2 = .ok p1)
    (h2 : encodeVexScalar3 ic m w pp opc rr2 rd r1 s2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVexScalar3 at h1 h2
  cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
  cases h1r : xmmToReg64? r1 <;> simp [h1r] at h1 h2
  match s2 with
  | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv (vexAvx_mem_body_len_eq ic m w _ false pp opc _ a) h1 h2

theorem encodeVucomisd_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {r1 : RegMm} {s2 : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeVucomisd rr1 r1 s2 = .ok p1) (h2 : encodeVucomisd rr2 r1 s2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVucomisd at h1 h2
  cases hd : xmmToReg64? r1 <;> simp [hd] at h1 h2
  match s2 with
  | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv
      (vexAvx_mem_body_len_eq "VUCOMISD" 1#5 false 0#4 false 1#2 0x2E _ a) h1 h2

theorem encodeVcvtsi2sd_len_eq (n : Width) {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : RegOrMem n} {p1 p2 : EncPacket}
    (h1 : encodeVcvtsi2sd n rr1 rd r1 s2 = .ok p1)
    (h2 : encodeVcvtsi2sd n rr2 rd r1 s2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVcvtsi2sd at h1 h2
  cases hn : (n != .W32 && n != .W64)
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
    cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2
    cases h1r : xmmToReg64? r1 <;> simp [h1r] at h1 h2
    match s2 with
    | .reg _ => rw [h1] at h2; cases h2; rfl
    | .mem a =>
      exact withRipEst_ok_len_inv
        (vexAvx_mem_body_len_eq "VCVTSI2SD" 1#5 (n == .W64) _ false 3#2 0x2A _ a) h1 h2
  · rw [hn] at h1; cases h1

theorem encodeVcvttsd2si_len_eq (n : Width) {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {dst : Reg n} {src : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeVcvttsd2si n rr1 dst src = .ok p1)
    (h2 : encodeVcvttsd2si n rr2 dst src = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeVcvttsd2si at h1 h2
  cases hn : (n != .W32 && n != .W64)
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
    cases hd : resolveReg64 dst with
    | error _ => rw [hd] at h1; cases h1
    | ok r64d =>
      rw [hd] at h1 h2; dsimp only at h1 h2
      match src with
      | .avx (.xmm _) => rw [h1] at h2; cases h2; rfl
      | .mem a =>
        exact withRipEst_ok_len_inv
          (vexAvx_mem_body_len_eq "VCVTTSD2SI" 1#5 (n == .W64) 0#4 false 3#2 0x2C r64d a) h1 h2
  · rw [hn] at h1; cases h1

theorem encodeVexScalar3_ok_zero (ic : String) (m : BitVec 5) (w : Bool) (pp : BitVec 2)
    (opc : UInt8) {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W128} {p : EncPacket}
    (h : encodeVexScalar3 ic m w pp opc rr rd r1 s2 = .ok p) :
    ∃ p0, encodeVexScalar3 ic m w pp opc (fun _ _ => .ok 0#32) rd r1 s2 = .ok p0 := by
  unfold encodeVexScalar3 at h ⊢
  cases hd : xmmToReg64? rd <;> simp [hd] at h ⊢
  cases h1r : xmmToReg64? r1 <;> simp [h1r] at h ⊢
  match s2 with
  | .avx (.xmm _) => exact ⟨p, h⟩
  | .mem _ => exact withRipEst_ok_zero h

theorem encodeVucomisd_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {r1 : RegMm} {s2 : AvxRegOrMem .W128} {p : EncPacket}
    (h : encodeVucomisd rr r1 s2 = .ok p) :
    ∃ p0, encodeVucomisd (fun _ _ => .ok 0#32) r1 s2 = .ok p0 := by
  unfold encodeVucomisd at h ⊢
  cases hd : xmmToReg64? r1 <;> simp [hd] at h ⊢
  match s2 with
  | .avx (.xmm _) => exact ⟨p, h⟩
  | .mem _ => exact withRipEst_ok_zero h

theorem encodeVcvtsi2sd_ok_zero (n : Width) {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : RegOrMem n} {p : EncPacket}
    (h : encodeVcvtsi2sd n rr rd r1 s2 = .ok p) :
    ∃ p0, encodeVcvtsi2sd n (fun _ _ => .ok 0#32) rd r1 s2 = .ok p0 := by
  unfold encodeVcvtsi2sd at h ⊢
  cases hn : (n != .W32 && n != .W64)
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
    cases hd : xmmToReg64? rd <;> simp [hd] at h ⊢
    cases h1r : xmmToReg64? r1 <;> simp [h1r] at h ⊢
    match s2 with
    | .reg _ => exact ⟨p, h⟩
    | .mem _ => exact withRipEst_ok_zero h
  · rw [hn] at h; cases h

theorem encodeVcvttsd2si_ok_zero (n : Width) {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {dst : Reg n} {src : AvxRegOrMem .W128} {p : EncPacket}
    (h : encodeVcvttsd2si n rr dst src = .ok p) :
    ∃ p0, encodeVcvttsd2si n (fun _ _ => .ok 0#32) dst src = .ok p0 := by
  unfold encodeVcvttsd2si at h ⊢
  cases hn : (n != .W32 && n != .W64)
  · simp only [hn, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h ⊢
    cases hd : resolveReg64 dst with
    | error _ => rw [hd] at h; cases h
    | ok _ =>
      rw [hd] at h; dsimp only at h ⊢
      match src with
      | .avx (.xmm _) => exact ⟨p, h⟩
      | .mem _ => exact withRipEst_ok_zero h
  · rw [hn] at h; cases h

/-! ## 4. Per-Family VEX Scalar `f64` Soundness Theorems -/

private theorem vexF64Bin3Desc_props {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5]) (isReg : Bool) :
    let (ic, m, w, pp, opc) := vexF64Bin3Info k
    let d := vexF64Bin3Desc k isReg
    d.key.iclass = ic ∧ d.mapNo = m.toNat ∧ rolesUseYmm d.roles = false ∧
    d.key.reqRexW?.all (· == w) = true ∧ d.key.vexPp = decodeVexPp pp.toNat ∧
    d.key.opcodes = [opc] ∧ descExpectedMemWidth d = "q" := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> cases isReg <;> decide

theorem encodeVexScalar3_core {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5])
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVexScalar3 (vexF64Bin3Info k).1 (vexF64Bin3Info k).2.1
          (vexF64Bin3Info k).2.2.1 (vexF64Bin3Info k).2.2.2.1
          (vexF64Bin3Info k).2.2.2.2 resRip rd r1 s2 = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧ x.iclass = (vexF64Bin3Info k).1 ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedXmmRegMatches r1 nm) ∧
        xedAvxRmMatches "q" s2 o2 pc (encodePacket p).length labels := by
  let ic := (vexF64Bin3Info k).1
  let m := (vexF64Bin3Info k).2.1
  let w := (vexF64Bin3Info k).2.2.1
  let pp := (vexF64Bin3Info k).2.2.2.1
  let opc := (vexF64Bin3Info k).2.2.2.2
  unfold encodeVexScalar3 at h
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    cases h1 : xmmToReg64? r1 with
    | none => simp [hd, h1] at h
    | some r64n =>
      simp only [hd, h1] at h
      match s2 with
      | .avx (.xmm r2) =>
        cases h2 : xmmToReg64? r2 with
        | none => simp [h2] at h
        | some r64s =>
          simp only [h2, Except.ok.injEq] at h
          have hpkt := h.symm
          have hpr := vexF64Bin3Desc_props hk true; dsimp only at hpr
          rcases hpr with ⟨hic, hmap, hymm, hwok, hpp, hopc, _⟩
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
          let desc := vexF64Bin3Desc k true
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; exact hic.symm)
              rfl hmap hymm rfl rfl hwok hpp (Or.inl rfl) rfl (by rw [hpkt]; exact hopc.symm)
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
            encodePacket_decodes_of_desc tail (hasFormSpec_vexF64Bin3 hk true) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands = some [.xmmR, .xmmN, .xmmB] := by
            simpa [desc, vexF64Bin3Desc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := modrm_fields_of_final hfin (by rw [hpkt])
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, o2, hopsEq,
            ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
            ⟨_, ho1, by rw [hvf.2.2.2.2.2.1, hvf.2.2.2.2.2.2, vex_vvvv_reg64_idx]
                        exact xmmToReg64_matches h1⟩,
            ⟨_, ho2, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches h2⟩⟩
      | .mem a =>
        obtain ⟨_, _, hk'⟩ :=
          withRipEst_spec h (vexAvx_mem_body_len_eq ic m w (encReg64 r64n) false pp opc r64d a)
        try dsimp only [bind, Bind.bind, Except.bind] at hk'
        cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
        | error _ => rw [ha] at hk'; cases hk'
        | ok ma =>
          rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
          have hpkt := hk'.symm
          have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
          have hpr := vexF64Bin3Desc_props hk false; dsimp only at hpr
          rcases hpr with ⟨hic, hmap, hymm, hwok, hpp, hopc, hmwD⟩
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
          let desc := vexF64Bin3Desc k false
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; exact hic.symm)
              rfl hmap hymm rfl rfl hwok hpp (Or.inl rfl) rfl (by rw [hpkt]; exact hopc.symm)
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_vexF64Bin3 hk false) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands = some [.xmmR, .xmmN, .mem] := by
            simpa [desc, vexF64Bin3Desc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := hfin.2.2.2.1
          rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
            ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2 rfl
          have hmw : o2.width = "q" :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans hmwD
          exact ⟨_, hxd, rfl, hic, hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2, hpre.2.2.2.1,
            o0, o1, o2, hopsEq,
            ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
            ⟨_, ho1, by rw [hvf.2.2.2.2.2.1, hvf.2.2.2.2.2.2, vex_vvvv_reg64_idx]
                        exact xmmToReg64_matches h1⟩,
            ⟨mem, hmem, hmw, hxm⟩⟩

theorem encodeVucomisd_sound
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {r1 : RegMm} {s2 : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVucomisd resRip r1 s2 = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.vucomisd (.xmm r1) s2)) pc labels := by
  unfold encodeVucomisd at h
  cases hd : xmmToReg64? r1 with
  | none => simp [hd] at h
  | some r64d =>
    simp only [hd] at h
    match s2 with
    | .avx (.xmm r2) =>
      cases hs : xmmToReg64? r2 with
      | none => simp [hs] at h
      | some r64s =>
        simp only [hs, Except.ok.injEq] at h
        have hpkt := h.symm
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        have hmat : PacketMatchesDesc p false false (vucomisdDesc true) = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
            rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_vucomisd true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.xmmR, .xmmB] := by
          simpa [vucomisdDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          rfl, hpre.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
          ⟨_, ho1, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches hs⟩⟩
    | .mem a =>
      obtain ⟨_, _, hk'⟩ :=
        withRipEst_spec h (vexAvx_mem_body_len_eq "VUCOMISD" 1#5 false 0#4 false 1#2 0x2E r64d a)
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
        have hmat : PacketMatchesDesc p false false (vucomisdDesc false) = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
            rfl rfl rfl rfl (Or.inr rfl) rfl (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_vucomisd false) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands = some [.xmmR, .mem] := by
          simpa [vucomisdDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
          ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1 rfl
        have hmw : o1.width = "q" :=
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          rfl, hpre.2.2.2.1, o0, o1, hopsEq,
          ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
          ⟨mem, hmem, hmw, hxm⟩⟩

private theorem vcvtsi2sdDesc_props (isW64 isReg : Bool) :
    let d := vcvtsi2sdDesc isW64 isReg
    rolesUseYmm d.roles = false ∧
    descExpectedMemWidth d = (if isW64 then "q" else "d") := by
  cases isW64 <;> cases isReg <;> decide

theorem encodeVcvtsi2sd_sound {n : Width}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : RegOrMem n} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVcvtsi2sd n resRip rd r1 s2 = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.vcvtsi2sd n (.xmm rd) (.xmm r1) s2)) pc labels := by
  have hn : n = .W32 ∨ n = .W64 := by
    cases n <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
  unfold encodeVcvtsi2sd at h
  have hnOk : (n != .W32 && n != .W64) = false := by rcases hn with rfl | rfl <;> rfl
  simp only [hnOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  cases hd : xmmToReg64? rd with
  | none => simp [hd] at h
  | some r64d =>
    cases h1 : xmmToReg64? r1 with
    | none => simp [hd, h1] at h
    | some r64n =>
      simp only [hd, h1] at h
      let isW64 := n == .W64
      match s2 with
      | .reg rg =>
        dsimp only at h
        cases hrg : resolveReg64 rg with
        | error _ => rw [hrg] at h; cases h
        | ok r64s =>
          rw [hrg] at h; simp only [Except.ok.injEq] at h
          have hpkt := h.symm
          have hpr := vcvtsi2sdDesc_props isW64 true
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
          let desc := vcvtsi2sdDesc isW64 true
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hpr.1
              rfl rfl (by simp [desc, vcvtsi2sdDesc, isW64]) rfl (Or.inl rfl) rfl
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
            encodePacket_decodes_of_desc tail (hasFormSpec_vcvtsi2sd isW64 true) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands =
              some [.xmmR, .xmmN, if isW64 then .reg64B else .reg32B] := by
            simpa [desc, vcvtsi2sdDesc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := modrm_fields_of_final hfin (by rw [hpkt])
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          have hgM : ∃ nm, o2.reg? = some nm ∧ xedRegMatches rg nm := by
            rcases hn with rfl | rfl
            · exact roleOp_reg_fixedW_matches (role := .reg32B) (resolveReg64_spec hrg)
                ⟨rfl, ho2, hvf.2.2.2.2.1, hreg.2.2⟩
            · exact roleOp_reg_fixedW_matches (role := .reg64B) (resolveReg64_spec hrg)
                ⟨rfl, ho2, hvf.2.2.2.2.1, hreg.2.2⟩
          exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
            hn, rfl, hpre.2.2.2.1, o0, o1, o2, hopsEq,
            ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
            ⟨_, ho1, by rw [hvf.2.2.2.2.2.1, hvf.2.2.2.2.2.2, vex_vvvv_reg64_idx]
                        exact xmmToReg64_matches h1⟩,
            hgM⟩
      | .mem a =>
        obtain ⟨_, _, hk'⟩ :=
          withRipEst_spec h
            (vexAvx_mem_body_len_eq "VCVTSI2SD" 1#5 isW64 (encReg64 r64n) false 3#2 0x2A r64d a)
        try dsimp only [bind, Bind.bind, Except.bind] at hk'
        cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
        | error _ => rw [ha] at hk'; cases hk'
        | ok ma =>
          rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
          have hpkt := hk'.symm
          have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
          have hpr := vcvtsi2sdDesc_props isW64 false
          have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
            (by rw [hpkt]) (by simp [hpkt, encodeImm])
          have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
            (by simp [hpkt]) (by rw [hpkt])
            (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
          let desc := vcvtsi2sdDesc isW64 false
          have hmat : PacketMatchesDesc p false false desc = true :=
            packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hpr.1
              rfl rfl (by simp [desc, vcvtsi2sdDesc, isW64]) rfl (Or.inl rfl) rfl
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_vcvtsi2sd isW64 false) hval hmat
              (fun hc => by cases hc)
          have hroles3 : collectOpRoles form.operands = some [.xmmR, .xmmN, .mem] := by
            simpa [desc, vcvtsi2sdDesc] using hroles
          obtain ⟨o0, o1, o2, hopsEq, ho0, ho1, ho2⟩ := nonSuppOps_3 hroles3
          have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
          have hreg := hfin.2.2.2.1
          rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
          have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
          obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
            ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2 rfl
          have hmw : o2.width = (if isW64 then "q" else "d") :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans hpr.2
          exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
            hn, rfl, hpre.2.2.2.1, o0, o1, o2, hopsEq,
            ⟨_, ho0, by rw [hvf.2.2.1, hreg.2.1]; exact xmmToReg64_matches hd⟩,
            ⟨_, ho1, by rw [hvf.2.2.2.2.2.1, hvf.2.2.2.2.2.2, vex_vvvv_reg64_idx]
                        exact xmmToReg64_matches h1⟩,
            ⟨mem, hmem, hmw, hxm⟩⟩

private theorem vcvttsd2siDesc_props (isW64 isReg : Bool) :
    let d := vcvttsd2siDesc isW64 isReg
    rolesUseYmm d.roles = false ∧ descExpectedMemWidth d = "q" := by
  cases isW64 <;> cases isReg <;> decide

theorem encodeVcvttsd2si_sound {n : Width}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {dst : Reg n} {src : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8)
    (h : encodeVcvttsd2si n resRip dst src = .ok p)
    (hrip : RipResInv resRip pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W128 (.vcvttsd2si n dst src)) pc labels := by
  have hn : n = .W32 ∨ n = .W64 := by
    cases n <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h
  unfold encodeVcvttsd2si at h
  have hnOk : (n != .W32 && n != .W64) = false := by rcases hn with rfl | rfl <;> rfl
  simp only [hnOk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
  cases hrd : resolveReg64 dst with
  | error _ => rw [hrd] at h; cases h
  | ok r64d =>
    rw [hrd] at h; dsimp only at h
    let isW64 := n == .W64
    match src with
    | .avx (.xmm rs) =>
      cases hs : xmmToReg64? rs with
      | none => simp [hs] at h
      | some r64s =>
        simp only [hs, Except.ok.injEq] at h
        have hpkt := h.symm
        have hpr := vcvttsd2siDesc_props isW64 true
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        let desc := vcvttsd2siDesc isW64 true
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hpr.1
            rfl rfl (by simp [desc, vcvttsd2siDesc, isW64]) rfl (Or.inr rfl) rfl
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_vcvttsd2si isW64 true) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands =
            some [if isW64 then .reg64R else .reg32R, .xmmB] := by
          simpa [desc, vcvttsd2siDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        have hdM : ∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm := by
          rcases hn with rfl | rfl
          · exact roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
              ⟨rfl, ho0, hvf.2.2.1, hreg.2.1⟩
          · exact roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
              ⟨rfl, ho0, hvf.2.2.1, hreg.2.1⟩
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          hn, rfl, hpre.2.2.2.1, o0, o1, hopsEq, hdM,
          ⟨_, ho1, by rw [hvf.2.2.2.2.1, hreg.2.2]; exact xmmToReg64_matches hs⟩⟩
    | .mem a =>
      obtain ⟨_, _, hk'⟩ :=
        withRipEst_spec h
          (vexAvx_mem_body_len_eq "VCVTTSD2SI" 1#5 isW64 0#4 false 3#2 0x2C r64d a)
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddr (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        have hpkt := hk'.symm
        have hva : validMemAddr ma = true := validMemAddr_of_resolveMemAddr ha
        have hpr := vcvttsd2siDesc_props isW64 false
        have hlen := encodePacket_len_bounds_vexAvx p (by rw [hpkt]) (by simp [hpkt])
          (by rw [hpkt]) (by simp [hpkt, encodeImm])
        have hval := validPacket_vexAvx_std (p := p) ⟨_, _, _, _, _, _, _, _, by rw [hpkt]⟩
          (by simp [hpkt]) (by rw [hpkt])
          (fun _ rm0 hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
        let desc := vcvttsd2siDesc isW64 false
        have hmat : PacketMatchesDesc p false false desc = true :=
          packetMatchesDesc_vexAvx (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl) rfl rfl hpr.1
            rfl rfl (by simp [desc, vcvttsd2siDesc, isW64]) rfl (Or.inr rfl) rfl
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_vcvttsd2si isW64 false) hval hmat
            (fun hc => by cases hc)
        have hroles2 : collectOpRoles form.operands =
            some [if isW64 then .reg64R else .reg32R, .mem] := by
          simpa [desc, vcvttsd2siDesc] using hroles
        obtain ⟨o0, o1, hopsEq, ho0, ho1⟩ := nonSuppOps_2 hroles2
        have hvf := vexAvx_fields_of_final hfin rfl rfl (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 r64d, .mem ma) by rw [hpkt]] at hreg
        have hpre := prefix_fields_of_final_vexAvx hfin (by rw [hpkt])
        have hdM : ∃ nm, o0.reg? = some nm ∧ xedRegMatches dst nm := by
          rcases hn with rfl | rfl
          · exact roleOp_reg_fixedW_matches (role := .reg32R) (resolveReg64_spec hrd)
              ⟨rfl, ho0, hvf.2.2.1, hreg.2.1⟩
          · exact roleOp_reg_fixedW_matches (role := .reg64R) (resolveReg64_spec hrd)
              ⟨rfl, ho0, hvf.2.2.1, hreg.2.1⟩
        obtain ⟨mem, hmem, hxm⟩ := roleOp_mem_matches hfin (by rw [hpkt]) ha
          ⟨hvf.2.2.2.1, hvf.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1
          (by cases isW64 <;> rfl)
        have hmw : o1.width = "q" :=
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans hpr.2
        exact ⟨_, hxd, rfl, ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.2⟩,
          hn, rfl, hpre.2.2.2.1, o0, o1, hopsEq, hdM, ⟨mem, hmem, hmw, hxm⟩⟩

end LeanQbe.T.Amd64.AsmV2
