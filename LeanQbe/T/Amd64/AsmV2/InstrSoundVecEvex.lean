module

public import LeanQbe.T.Amd64.AsmV2.InstrSoundVecAvx2
import LeanQbe.T.Logic.PeelTactics

/-!
# EVEX-512 AVX-512F Encoding Soundness (`InstrSoundVecEvex`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Proves length-invariance, RIP-zero
progress, and `XedKrakenDecodeRel` soundness for all 14 EVEX-512 operations:
`vmovdqu32`, `vmovupd`, `vaddpd`, `vsubpd`, `vmulpd`, `vfmadd231pd`, `vpandq`, `vpxorq`,
`vpternlogd`, `vpsrlq`, `vpsllq`, `vbroadcastsd`, `vinsertf64x4`, `vextractf64x4`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

open Kraken

/-! ## 1. Shared EVEX-512 Operand, Length & Spine Helpers -/

private theorem zmmToReg64_matches {r : RegMm} {r64 : Reg64} (h : xmmToReg64? r = some r64) :
    xedZmmRegMatches r
      (zmmNames.getD
        (0 * 16 + ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat)) "ZMM0") := by
  unfold xedZmmRegMatches
  cases r <;> dsimp only [xmmToReg64?] at h <;> cases h <;> decide

private theorem ymm32ToReg64_matches {r : RegMm} {r64 : Reg64} (h : xmmToReg64? r = some r64) :
    xedYmmRegMatches r
      (ymm32Names.getD (0 * 16 + ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat))
        "YMM0") := by
  unfold xedYmmRegMatches
  cases r <;> dsimp only [xmmToReg64?] at h <;> cases h <;> decide

private theorem xmm32ToReg64_matches {r : RegMm} {r64 : Reg64} (h : xmmToReg64? r = some r64) :
    xedXmmRegMatches r
      (xmm32Names.getD (0 * 16 + ((if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat))
        "XMM0") := by
  unfold xedXmmRegMatches
  cases r <;> dsimp only [xmmToReg64?] at h <;> cases h <;> decide

private theorem encodePacket_len_bounds_evex (p : EncPacket)
    {r x b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hsp : p.spine = mkEvex512Spine r x b map w vvvv pp)
    (hop : p.opcodes.length = 1) (hsrm : p.srm? = none)
    (himm : (encodeImm p.imm).length ≤ 1) :
    1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 := by
  have h1 : (encodeSpine p.spine).length = 4 := by rw [hsp]; rfl
  unfold encodePacket; rw [hsrm]
  simp only [List.length_append, List.length_nil, Nat.add_zero, h1]
  cases p.modrm? with
  | none => dsimp only; simp only [List.length_nil]; omega
  | some pr =>
    have hrm := encodeRm_length_le_6 pr.1 pr.2
    dsimp only; omega

private theorem validPacket_evex_std {p : EncPacket}
    {r x b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hsp : p.spine = mkEvex512Spine r x b map w vvvv pp)
    (hmap : map.toNat < 4) (hop : p.opcodes.isEmpty = false)
    (hsrm : p.srm? = none)
    (hrm : ∀ reg3 rm, p.modrm? = some (reg3, rm) → validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true := by
  unfold validPacket
  rw [hsp, hsrm]
  dsimp only [mkEvex512Spine, Option.all]
  simp only [hop, Bool.not_false, hmap, decide_true, Bool.and_true, Bool.true_and,
    hlen.1, hlen.2]
  cases hm : p.modrm? with
  | none => rfl
  | some pr => exact hrm pr.1 pr.2 hm

private theorem packetMatchesDesc_evex {p : EncPacket} {d : XedFormDesc}
    {r x b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hsp : p.spine = mkEvex512Spine r x b map w vvvv pp)
    (hic : p.iclass = d.key.iclass) (hop : p.opcodes = d.key.opcodes)
    (hnotVex : d.key.isVex = false) (hzmm : rolesUseZmm d.roles = true)
    (hmap : d.mapNo = map.toNat) (h66 : d.key.req66? = none) (hf3 : d.key.reqF3 = false)
    (hw : d.key.reqRexW?.all (· == w) = true) (hpp : d.key.vexPp = decodeVexPp pp.toNat)
    (hnovsr : d.reqNovsr = false ∨ vvvv = 0#4)
    (hdf : d.hasDf64 = false ∧ d.hasForce64 = false)
    (hsrm : p.srm?.map Prod.fst = d.key.srmBase?)
    (hmod : (match p.modrm? with
      | none => d.key.modIs3?.isNone && d.key.regFixed?.isNone
      | some (reg3, .reg _) => d.key.modIs3? == some true && d.key.regFixed?.all (· == reg3.toNat)
      | some (reg3, .mem _) =>
        d.key.modIs3? == some false && d.key.regFixed?.all (· == reg3.toNat)) = true)
    (himm : (match p.imm, d.key.immShape with
      | .none, .none => true | .u8 _, .uimm8 => true | _, _ => false) = true) :
    PacketMatchesDesc p false false d = true := by
  unfold PacketMatchesDesc
  have hnv : (!d.reqNovsr || (vvvv == 0#4 && !false)) = true := by
    rcases hnovsr with h | h <;> simp [h]
  have hi2 : (match p.imm, d.key.immShape with
      | .none, .none => true | .u8 _, .simm8 => true | .u8 _, .uimm8 => true
      | .u16 _, .simmz => expectedEosz (mkEvex512Spine r x b map w vvvv pp) == 1
      | .u32 _, .simmz => expectedEosz (mkEvex512Spine r x b map w vvvv pp) != 1
      | .u16 _, .uimmv => expectedEosz (mkEvex512Spine r x b map w vvvv pp) == 1
      | .u32 _, .uimmv => expectedEosz (mkEvex512Spine r x b map w vvvv pp) == 2
      | .u64 _, .uimmv => expectedEosz (mkEvex512Spine r x b map w vvvv pp) == 3
      | _, _ => false) = true := by
    cases hp : p.imm <;> cases hs : d.key.immShape <;> simp [hp, hs] at himm ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, hsp, mkEvex512Spine, hic, hop, hnotVex, hzmm,
    hmap, h66, hf3, hw, hpp, hdf.1, hdf.2, hsrm, beq_self_eq_true, Option.isNone_none,
    Bool.not_false, Bool.or_self, Bool.and_true, Bool.true_and, Bool.true_or]
  have hnv' : (!d.reqNovsr || vvvv == 0#4) = true := by rcases hnovsr with h | h <;> simp [h]
  have hi2' : (match p.imm, d.key.immShape with
      | .none, .none => true | .u8 _, .simm8 => true | .u8 _, .uimm8 => true
      | .u16 _, .simmz =>
        expectedEosz (.evex r false x b map w vvvv false pp false 2#2 false 0#3) == 1
      | .u32 _, .simmz =>
        expectedEosz (.evex r false x b map w vvvv false pp false 2#2 false 0#3) != 1
      | .u16 _, .uimmv =>
        expectedEosz (.evex r false x b map w vvvv false pp false 2#2 false 0#3) == 1
      | .u32 _, .uimmv =>
        expectedEosz (.evex r false x b map w vvvv false pp false 2#2 false 0#3) == 2
      | .u64 _, .uimmv =>
        expectedEosz (.evex r false x b map w vvvv false pp false 2#2 false 0#3) == 3
      | _, _ => false) = true := hi2
  simp only [Bool.and_eq_true]
  exact ⟨⟨by exact hmod, hnv'⟩, hi2'⟩

private theorem evex_fields_of_final {p : EncPacket} {d : XedFormDesc} {env : FieldEnv}
    {r x b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hfin : FinalEnvAt p d false false env)
    (hsp : p.spine = mkEvex512Spine r x b map w vvvv pp) :
    env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0 ∧ env.get "LOCK" = 0 ∧
    env.get "OSZ" = 0 ∧ env.get "REP" = 0 ∧
    env.get "REXR" = (if r then 1 else 0) ∧ env.get "REXR4" = 0 ∧
    env.get "REXX" = (if x then 1 else 0) ∧ env.get "REXB" = (if b then 1 else 0) ∧
    env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 ∧
    env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 ∧
    env.get "VEXDEST4" = 0 ∧ env.get "ZEROING" = 0 ∧ env.get "BCRC" = 0 ∧
    env.get "MASK" = 0 := by
  have h1 := hfin.1
  rcases h1 with ⟨_, _, ⟨hl, hasz, hseg⟩, _, _, _, hspin⟩
  rw [hsp] at hspin
  dsimp only [mkEvex512Spine] at hspin
  rcases hspin with ⟨_, _, _, hosz, hrep, _, _, _, hrr, hrr4, hrx, hrb,
    hd3, hd210, hv4, _, hz, hbc, hmsk⟩
  exact ⟨hasz, hseg, hl, hosz, hrep, hrr, hrr4, hrx, hrb, hd3, hd210, hv4, hz, hbc, hmsk⟩

private theorem resolveMemAddrScaled_len_eq {scale : Nat}
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)} {insLen : Nat}
    {a : AddrExpr} {ma1 ma2 : MemAddr}
    (h1 : resolveMemAddrScaled scale rr1 insLen a = .ok ma1)
    (h2 : resolveMemAddrScaled scale rr2 insLen a = .ok ma2) (reg3 : BitVec 3) :
    (encodeMemAddr reg3 ma1).length = (encodeMemAddr reg3 ma2).length := by
  unfold resolveMemAddrScaled at h1 h2
  cases hb : a.base with
  | none =>
    cases hi : a.idx with
    | none => rw [hb, hi] at h1; cases h1
    | some idx =>
      rw [hb, hi] at h1 h2; rcases idx with ⟨ri, sc⟩
      by_cases hrsp : (ri == .rsp) = true
      · simp [hrsp, bind, Except.bind] at h1
      · simp only [Bool.eq_false_iff.mpr hrsp, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind] at h1 h2
        cases hev : evalConstInt a.disp with
        | error _ => rw [hev] at h1; cases h1
        | ok v =>
          rw [hev] at h1 h2; dsimp only at h1 h2
          cases hc : checkSignedBits "idxOnly disp32" 32 v with
          | error _ => rw [hc] at h1; cases h1
          | ok d32 =>
            rw [hc] at h1 h2; simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl
  | some b =>
    cases b with
    | rip =>
      cases hi : a.idx with
      | some _ => rw [hb, hi] at h1; cases h1
      | none =>
        rw [hb, hi] at h1 h2; simp only [bind, Except.bind] at h1 h2
        cases hr1 : rr1 insLen a.disp <;> rw [hr1] at h1 <;> try (cases h1; done)
        cases hr2 : rr2 insLen a.disp <;> rw [hr2] at h2 <;> try (cases h2; done)
        simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2
        simp [encodeMemAddr, u32LE]
    | reg rb =>
      cases hi : a.idx with
      | none =>
        rw [hb, hi] at h1 h2; simp only [bind, Except.bind] at h1 h2
        cases hd : resolveDispScaled scale rb a.disp with
        | error _ => rw [hd] at h1; cases h1
        | ok disp =>
          rw [hd] at h1 h2; simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl
      | some idx =>
        rw [hb, hi] at h1 h2; rcases idx with ⟨ri, sc⟩
        by_cases hrsp : (ri == .rsp) = true
        · simp [hrsp, bind, Except.bind] at h1
        · simp only [Bool.eq_false_iff.mpr hrsp, Bool.false_eq_true, ↓reduceIte,
            bind, Except.bind] at h1 h2
          cases hd : resolveDispScaled scale rb a.disp with
          | error _ => rw [hd] at h1; cases h1
          | ok disp =>
            rw [hd] at h1 h2; simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl

private theorem validMemAddr_of_resolveMemAddrScaled {scale : Nat}
    {rr : Nat → ConstExpr → Except String (BitVec 32)} {insLen : Nat}
    {a : AddrExpr} {ma : MemAddr}
    (h : resolveMemAddrScaled scale rr insLen a = .ok ma) :
    validMemAddr ma = true := by
  unfold resolveMemAddrScaled at h
  cases hb : a.base with
  | none =>
    cases hi : a.idx with
    | none => rw [hb, hi] at h; cases h
    | some idx =>
      rw [hb, hi] at h; rcases idx with ⟨ri, sc⟩
      by_cases hrsp : (ri == .rsp) = true
      · simp [hrsp, bind, Except.bind] at h
      · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
        simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        cases hev : evalConstInt a.disp <;> rw [hev] at h <;> try (cases h; done)
        dsimp only at h
        cases hc : checkSignedBits "idxOnly disp32" 32 _ <;> rw [hc] at h <;> try (cases h; done)
        simp only [Except.ok.injEq] at h; subst h; simp [validMemAddr, bne, hrspF]
  | some b =>
    cases b with
    | rip =>
      cases hi : a.idx with
      | some _ => rw [hb, hi] at h; cases h
      | none =>
        rw [hb, hi] at h; simp only [bind, Except.bind] at h
        cases hr : rr insLen a.disp <;> rw [hr] at h <;> try (cases h; done)
        simp only [Except.ok.injEq] at h; subst h; rfl
    | reg rb =>
      cases hi : a.idx with
      | none =>
        rw [hb, hi] at h; simp only [bind, Except.bind] at h
        cases hd : resolveDispScaled scale rb a.disp <;> rw [hd] at h <;> try (cases h; done)
        simp only [Except.ok.injEq] at h; subst h; exact (resolveDispScaled_spec hd).1
      | some idx =>
        rw [hb, hi] at h; rcases idx with ⟨ri, sc⟩
        by_cases hrsp : (ri == .rsp) = true
        · simp [hrsp, bind, Except.bind] at h
        · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
          simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
          cases hd : resolveDispScaled scale rb a.disp with
          | error _ => rw [hd] at h; cases h
          | ok disp =>
            rw [hd] at h; simp only [Except.ok.injEq] at h; subst h
            have hvd := (resolveDispScaled_spec hd).1
            cases disp <;> simp only [validMemAddr, Bool.and_eq_true] at hvd ⊢
            · exact ⟨hvd, by simp [bne, hrspF]⟩
            · simp [bne, hrspF]
            · simp [bne, hrspF]

private theorem evex_mem_body_len_eq (ic : String) (scale : Nat)
    (map : BitVec 3) (w : Bool) (vvvv : BitVec 4) (pp : BitVec 2) (opc : UInt8)
    (r64d : Reg64) (a : AddrExpr) (imm : Imm := .none) :
    ∀ (rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)) (p1 p2 : EncPacket),
      (do
        let ma ← resolveMemAddrScaled scale rr1 0 a
        let (x, b) := addrRexXB ma
        Except.ok (EncPacket.mk ic (mkEvex512Spine (regHi1 r64d) x b map w vvvv pp)
          [opc] none (some (regLo3 r64d, .mem ma)) imm)) =
        .ok p1 →
      (do
        let ma ← resolveMemAddrScaled scale rr2 0 a
        let (x, b) := addrRexXB ma
        Except.ok (EncPacket.mk ic (mkEvex512Spine (regHi1 r64d) x b map w vvvv pp)
          [opc] none (some (regLo3 r64d, .mem ma)) imm)) =
        .ok p2 →
      (encodePacket p1).length = (encodePacket p2).length := by
  intro rr1 rr2 p1 p2 h1 h2
  simp only [bind, Bind.bind, Except.bind] at h1 h2
  cases ha1 : resolveMemAddrScaled scale rr1 0 a <;> rw [ha1] at h1 <;> try (cases h1; done)
  cases ha2 : resolveMemAddrScaled scale rr2 0 a <;> rw [ha2] at h2 <;> try (cases h2; done)
  simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2
  have hml := resolveMemAddrScaled_len_eq ha1 ha2 (regLo3 r64d)
  simp only [encodePacket, encodeSpine, mkEvex512Spine, encodeRm, List.length_append,
    List.length_cons, List.length_nil]
  omega

/-! ## 2. EVEX Descriptors & Kernel Membership (`evexDescs_ok`) -/

@[expose] def evexMoveDesc (isUpd : Bool) (kind : Nat) : XedFormDesc :=
  let ic := if isUpd then "VMOVUPD" else "VMOVDQU32"
  let opc : UInt8 :=
    if isUpd then (if kind == 2 then 0x11 else 0x10)
    else (if kind == 2 then 0x7F else 0x6F)
  let pp := if isUpd then 1 else 3
  let roles : List OpRole :=
    if kind == 0 then [.zmmR, .mask1, .zmmB]
    else if kind == 1 then [.zmmR, .mask1, .mem]
    else [.mem, .mask1, .zmmR]
  ⟨⟨ic, false, [opc], none, some (kind == 0), none, none, false, some isUpd, pp, .none⟩,
    1, false, false, true, roles⟩

@[expose] def evexPd3Info : Nat → String × BitVec 3 × Bool × UInt8
  | 0 => ("VADDPD",      1#3, true, 0x58)
  | 1 => ("VSUBPD",      1#3, true, 0x5C)
  | 2 => ("VMULPD",      1#3, true, 0x59)
  | 3 => ("VFMADD231PD", 2#3, true, 0xB8)
  | 4 => ("VPANDQ",      1#3, true, 0xDB)
  | _ => ("VPXORQ",      1#3, true, 0xEF)

@[expose] def evexPd3Desc (k : Nat) (isReg : Bool) : XedFormDesc :=
  let (ic, m, w, opc) := evexPd3Info k
  ⟨⟨ic, false, [opc], none, some isReg, none, none, false, some w, 1, .none⟩,
    m.toNat, false, false, false, [.zmmR, .mask1, .zmmN, if isReg then .zmmB else .mem]⟩

@[expose] def evexTernlogDDesc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VPTERNLOGD", false, [0x25], none, some isReg, none, none, false, some false, 1, .uimm8⟩,
    3, false, false, false, [.zmmR, .mask1, .zmmN, if isReg then .zmmB else .mem, .imm]⟩

@[expose] def evexShiftQDesc (isLeft : Bool) : XedFormDesc :=
  ⟨⟨if isLeft then "VPSLLQ" else "VPSRLQ", false, [0x73], none, some true,
      some (if isLeft then 6 else 2), none, false, some true, 1, .uimm8⟩,
    1, false, false, false, [.zmmN, .mask1, .zmmB, .imm]⟩

@[expose] def evexBroadcastSdDesc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VBROADCASTSD", false, [0x19], none, some isReg, none, none, false, some true, 1, .none⟩,
    2, false, false, true, [.zmmR, .mask1, if isReg then .xmmB3 else .mem]⟩

@[expose] def evexInsert64x4Desc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VINSERTF64X4", false, [0x1A], none, some isReg, none, none, false, some true, 1, .uimm8⟩,
    3, false, false, false, [.zmmR, .mask1, .zmmN, if isReg then .ymmB3 else .mem, .imm]⟩

@[expose] def evexExtract64x4Desc (isReg : Bool) : XedFormDesc :=
  ⟨⟨"VEXTRACTF64X4", false, [0x1B], none, some isReg, none, none, false, some true, 1, .uimm8⟩,
    3, false, false, true, [if isReg then .ymmB3 else .mem, .mask1, .zmmR, .imm]⟩

private theorem evexDescs_ok :
    (let c := [ruleChunkVecEvex]
     ([false, true].all fun u => [0, 1, 2].all fun k =>
       hasFormInChunks c (evexMoveDesc u k)) &&
     ([0, 1, 2, 3, 4, 5].all fun k => [false, true].all fun r =>
       hasFormInChunks c (evexPd3Desc k r)) &&
     ([false, true].all fun r => hasFormInChunks c (evexTernlogDDesc r)) &&
     ([false, true].all fun l => hasFormInChunks c (evexShiftQDesc l)) &&
     ([false, true].all fun r => hasFormInChunks c (evexBroadcastSdDesc r)) &&
     ([false, true].all fun r => hasFormInChunks c (evexInsert64x4Desc r)) &&
     ([false, true].all fun r => hasFormInChunks c (evexExtract64x4Desc r))) = true := by
  decide

private theorem hasFormSpec_evexMove (u : Bool) {k : Nat} (hk : k ∈ [0, 1, 2]) :
    hasFormSpec (evexMoveDesc u k) = true := by
  has_form_spec_auto evexDescs_ok [ruleChunkVecEvex]

private theorem hasFormSpec_evexPd3 {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5]) (r : Bool) :
    hasFormSpec (evexPd3Desc k r) = true := by
  has_form_spec_auto evexDescs_ok [ruleChunkVecEvex]

private theorem hasFormSpec_evexTernlogD (r : Bool) :
    hasFormSpec (evexTernlogDDesc r) = true := by
  has_form_spec_auto evexDescs_ok [ruleChunkVecEvex]

private theorem hasFormSpec_evexShiftQ (l : Bool) :
    hasFormSpec (evexShiftQDesc l) = true := by
  has_form_spec_auto evexDescs_ok [ruleChunkVecEvex]

private theorem hasFormSpec_evexBroadcastSd (r : Bool) :
    hasFormSpec (evexBroadcastSdDesc r) = true := by
  has_form_spec_auto evexDescs_ok [ruleChunkVecEvex]

private theorem hasFormSpec_evexInsert64x4 (r : Bool) :
    hasFormSpec (evexInsert64x4Desc r) = true := by
  has_form_spec_auto evexDescs_ok [ruleChunkVecEvex]

private theorem hasFormSpec_evexExtract64x4 (r : Bool) :
    hasFormSpec (evexExtract64x4Desc r) = true := by
  has_form_spec_auto evexDescs_ok [ruleChunkVecEvex]

/-! ## 3. Length Invariance & RIP-Zero Progress -/

theorem encodeEvexMove_len_eq (ic : String) (w : Bool) (pp : BitVec 2) (opL opS : UInt8)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W512} {p1 p2 : EncPacket}
    (h1 : encodeEvexMove ic w pp opL opS rr1 d s = .ok p1)
    (h2 : encodeEvexMove ic w pp opL opS rr2 d s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexMove at h1 h2
  match d, s with
  | .avx (.zmm rd), .avx (.zmm rs) =>
    cases hd : xmmToReg64? rd <;> cases hs : xmmToReg64? rs <;> simp [hd, hs] at h1 h2
    subst h1; subst h2; rfl
  | .avx (.zmm rd), .mem a =>
    cases hd : xmmToReg64? rd <;> simp only [hd] at h1 h2 <;> try (cases h1; done)
    exact withRipEst_ok_len_inv (evex_mem_body_len_eq ic 64 1#3 w 0#4 pp opL _ a) h1 h2
  | .mem a, .avx (.zmm rs) =>
    cases hs : xmmToReg64? rs <;> simp only [hs] at h1 h2 <;> try (cases h1; done)
    exact withRipEst_ok_len_inv (evex_mem_body_len_eq ic 64 1#3 w 0#4 pp opS _ a) h1 h2
  | .mem _, .mem _ => cases h1

theorem encodeEvexPd3_len_eq (ic : String) (map : BitVec 3) (w : Bool) (opc : UInt8)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W512} {p1 p2 : EncPacket}
    (h1 : encodeEvexPd3 ic map w opc rr1 rd r1 s2 = .ok p1)
    (h2 : encodeEvexPd3 ic map w opc rr2 rd r1 s2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexPd3 at h1 h2
  cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r1 <;>
    simp only [hd, hn] at h1 h2 <;> try (cases h1; done)
  match s2 with
  | .avx (.zmm r2) =>
    cases hs : xmmToReg64? r2 <;> simp [hs] at h1 h2
    subst h1; subst h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv (evex_mem_body_len_eq ic 64 map w (encReg64 _) 1#2 opc _ a) h1 h2

theorem encodeEvexTernlogD_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s2 s3 : AvxRegOrMem .W512} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeEvexTernlogD rr1 d s2 s3 imm = .ok p1)
    (h2 : encodeEvexTernlogD rr2 d s2 s3 imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexTernlogD at h1 h2
  match d, s2 with
  | .avx (.zmm rd), .avx (.zmm r2) =>
    cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r2 <;>
      simp only [hd, hn, bind, Except.bind] at h1 h2 <;> try (cases h1; done)
    cases hi : resolveImm8Const "vpternlogd" imm <;> rw [hi] at h1 h2 <;> try (cases h1; done)
    match s3 with
    | .avx (.zmm r3) =>
      cases hs : xmmToReg64? r3 <;> simp [hs] at h1 h2; subst h1; subst h2; rfl
    | .mem a =>
      exact withRipEst_ok_len_inv
        (evex_mem_body_len_eq "VPTERNLOGD" 64 3#3 false (encReg64 _) 1#2 0x25 _ a (.u8 _)) h1 h2
  | .mem _, _ => cases h1
  | .avx (.zmm _), .mem _ => cases h1

theorem encodeEvexBroadcastSd_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeEvexBroadcastSd rr1 rd s = .ok p1)
    (h2 : encodeEvexBroadcastSd rr2 rd s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexBroadcastSd at h1 h2
  cases hd : xmmToReg64? rd <;> simp only [hd] at h1 h2 <;> try (cases h1; done)
  match s with
  | .avx (.xmm rs) =>
    cases hs : xmmToReg64? rs <;> simp [hs] at h1 h2; subst h1; subst h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv
      (evex_mem_body_len_eq "VBROADCASTSD" 8 2#3 true 0#4 1#2 0x19 _ a) h1 h2

theorem encodeEvexInsert64x4_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W256} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeEvexInsert64x4 rr1 rd r1 s2 imm = .ok p1)
    (h2 : encodeEvexInsert64x4 rr2 rd r1 s2 imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexInsert64x4 at h1 h2
  cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r1 <;>
    simp only [hd, hn, bind, Except.bind] at h1 h2 <;> try (cases h1; done)
  cases hi : resolveImm8Const "vinsertf64x4" imm <;> rw [hi] at h1 h2 <;> try (cases h1; done)
  match s2 with
  | .avx (.ymm rs) =>
    cases hs : xmmToReg64? rs <;> simp [hs] at h1 h2; subst h1; subst h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv
      (evex_mem_body_len_eq "VINSERTF64X4" 32 3#3 true (encReg64 _) 1#2 0x1A _ a (.u8 _)) h1 h2

theorem encodeEvexExtract64x4_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W256} {rs : RegMm} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeEvexExtract64x4 rr1 d rs imm = .ok p1)
    (h2 : encodeEvexExtract64x4 rr2 d rs imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexExtract64x4 at h1 h2
  cases hs : xmmToReg64? rs <;> simp only [hs, bind, Except.bind] at h1 h2 <;> try (cases h1; done)
  cases hi : resolveImm8Const "vextractf64x4" imm <;> rw [hi] at h1 h2 <;> try (cases h1; done)
  match d with
  | .avx (.ymm rd) =>
    cases hd : xmmToReg64? rd <;> simp [hd] at h1 h2; subst h1; subst h2; rfl
  | .mem a =>
    exact withRipEst_ok_len_inv
      (evex_mem_body_len_eq "VEXTRACTF64X4" 32 3#3 true 0#4 1#2 0x1B _ a (.u8 _)) h1 h2

theorem encodeEvexMove_ok_zero (ic : String) (w : Bool) (pp : BitVec 2) (opL opS : UInt8)
    {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W512} {p : EncPacket}
    (h : encodeEvexMove ic w pp opL opS rr d s = .ok p) :
    ∃ p0, encodeEvexMove ic w pp opL opS (fun _ _ => .ok 0#32) d s = .ok p0 := by
  unfold encodeEvexMove at h ⊢
  match d, s with
  | .avx (.zmm rd), .avx (.zmm rs) => exact ⟨p, h⟩
  | .avx (.zmm rd), .mem a =>
    cases hd : xmmToReg64? rd <;> simp only [hd] at h ⊢ <;> try (cases h; done)
    exact withRipEst_ok_zero h
  | .mem a, .avx (.zmm rs) =>
    cases hs : xmmToReg64? rs <;> simp only [hs] at h ⊢ <;> try (cases h; done)
    exact withRipEst_ok_zero h
  | .mem _, .mem _ => cases h

theorem encodeEvexPd3_ok_zero (ic : String) (map : BitVec 3) (w : Bool) (opc : UInt8)
    {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W512} {p : EncPacket}
    (h : encodeEvexPd3 ic map w opc rr rd r1 s2 = .ok p) :
    ∃ p0, encodeEvexPd3 ic map w opc (fun _ _ => .ok 0#32) rd r1 s2 = .ok p0 := by
  unfold encodeEvexPd3 at h ⊢
  cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r1 <;>
    simp only [hd, hn] at h ⊢ <;> try (cases h; done)
  match s2 with
  | .avx (.zmm _) => exact ⟨p, h⟩
  | .mem _ => exact withRipEst_ok_zero h

theorem encodeEvexTernlogD_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d s2 s3 : AvxRegOrMem .W512} {imm : ConstExpr} {p : EncPacket}
    (h : encodeEvexTernlogD rr d s2 s3 imm = .ok p) :
    ∃ p0, encodeEvexTernlogD (fun _ _ => .ok 0#32) d s2 s3 imm = .ok p0 := by
  unfold encodeEvexTernlogD at h ⊢
  match d, s2 with
  | .avx (.zmm rd), .avx (.zmm r2) =>
    cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r2 <;>
      simp only [hd, hn, bind, Except.bind] at h ⊢ <;> try (cases h; done)
    cases hi : resolveImm8Const "vpternlogd" imm with
    | error _ => rw [hi] at h; cases h
    | ok _ =>
      simp only [hi] at h ⊢
      match s3 with
      | .avx (.zmm _) => exact ⟨p, h⟩
      | .mem _ => exact withRipEst_ok_zero h
  | .mem _, _ => cases h
  | .avx (.zmm _), .mem _ => cases h

theorem encodeEvexBroadcastSd_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    (h : encodeEvexBroadcastSd rr rd s = .ok p) :
    ∃ p0, encodeEvexBroadcastSd (fun _ _ => .ok 0#32) rd s = .ok p0 := by
  unfold encodeEvexBroadcastSd at h ⊢
  cases hd : xmmToReg64? rd <;> simp only [hd] at h ⊢ <;> try (cases h; done)
  match s with
  | .avx (.xmm _) => exact ⟨p, h⟩
  | .mem _ => exact withRipEst_ok_zero h

theorem encodeEvexInsert64x4_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W256} {imm : ConstExpr} {p : EncPacket}
    (h : encodeEvexInsert64x4 rr rd r1 s2 imm = .ok p) :
    ∃ p0, encodeEvexInsert64x4 (fun _ _ => .ok 0#32) rd r1 s2 imm = .ok p0 := by
  unfold encodeEvexInsert64x4 at h ⊢
  cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r1 <;>
    simp only [hd, hn, bind, Except.bind] at h ⊢ <;> try (cases h; done)
  cases hi : resolveImm8Const "vinsertf64x4" imm with
  | error _ => rw [hi] at h; cases h
  | ok _ =>
    simp only [hi] at h ⊢
    match s2 with
    | .avx (.ymm _) => exact ⟨p, h⟩
    | .mem _ => exact withRipEst_ok_zero h

theorem encodeEvexExtract64x4_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W256} {rs : RegMm} {imm : ConstExpr} {p : EncPacket}
    (h : encodeEvexExtract64x4 rr d rs imm = .ok p) :
    ∃ p0, encodeEvexExtract64x4 (fun _ _ => .ok 0#32) d rs imm = .ok p0 := by
  unfold encodeEvexExtract64x4 at h ⊢
  cases hs : xmmToReg64? rs <;> simp only [hs, bind, Except.bind] at h ⊢ <;> try (cases h; done)
  cases hi : resolveImm8Const "vextractf64x4" imm with
  | error _ => rw [hi] at h; cases h
  | ok _ =>
    simp only [hi] at h ⊢
    match d with
    | .avx (.ymm _) => exact ⟨p, h⟩
    | .mem _ => exact withRipEst_ok_zero h

/-! ## 4. Per-Emitter `XedKrakenDecodeRel` Soundness Proofs -/

theorem encodeEvexMove_core (isUpd : Bool)
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W512} {p : EncPacket} {pc : Int64} {labels : Kraken.Label → Int64}
    (tail : List UInt8 := [])
    (h : encodeEvexMove (if isUpd then "VMOVUPD" else "VMOVDQU32") isUpd
      (if isUpd then 1#2 else 2#2) (if isUpd then 0x10 else 0x6F)
      (if isUpd then 0x11 else 0x7F) resRip d s = .ok p)
    (hrip : ∀ c d32, resRip (encodePacket p).length c = .ok d32 →
      match extractRelLabel? c with
      | some sym =>
        pc + Int64.ofNat (encodePacket p).length + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    let ic := if isUpd then "VMOVUPD" else "VMOVDQU32"
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.iclass = ic ∧ x.env.get "OSZ" = 0 ∧
      (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
      ∃ o0 oMask o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1] ∧
        xedEvexUnmasked x oMask ∧
        xedAvxRmMatches "zd" d o0 pc (encodePacket p).length labels ∧
        xedAvxRmMatches "zd" s o1 pc (encodePacket p).length labels := by
  unfold encodeEvexMove at h
  match d, s with
  | .avx (.zmm rd), .avx (.zmm rs) =>
    cases hd : xmmToReg64? rd <;> cases hs : xmmToReg64? rs <;>
      simp only [hd, hs, Except.ok.injEq] at h <;> try (cases h; done)
    have hpkt := h.symm
    have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
      (by simp [hpkt, encodeImm])
    have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
      (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
    have hmat : PacketMatchesDesc p false false (evexMoveDesc isUpd 0) = true := by
      cases isUpd <;> exact packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
        (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩
        (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail (hasFormSpec_evexMove isUpd (by decide)) hval hmat
        (fun hc => by cases hc)
    have hroles3 : collectOpRoles form.operands = some [.zmmR, .mask1, .zmmB] := by
      simpa [evexMoveDesc] using hroles
    obtain ⟨o0, oMask, o1, hopsEq, ho0, hoM, ho1⟩ := nonSuppOps_3 hroles3
    have hvf := evex_fields_of_final hfin (by rw [hpkt])
    have hreg := modrm_fields_of_final hfin (by rw [hpkt])
    refine ⟨_, hxd, rfl, hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1, rfl, hvf.2.2.2.1, trivial,
      o0, oMask, o1, hopsEq, ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
        hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_, ?_⟩
    · exact ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩
    · exact ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1, hreg.2.2]
                        exact zmmToReg64_matches hs⟩
  | .avx (.zmm rd), .mem a =>
    cases hd : xmmToReg64? rd <;> simp only [hd] at h <;> try (cases h; done)
    obtain ⟨_, _, hk'⟩ := withRipEst_spec h
      (evex_mem_body_len_eq _ 64 1#3 isUpd 0#4 _ _ _ a)
    try dsimp only [bind, Bind.bind, Except.bind] at hk'
    cases ha : resolveMemAddrScaled 64 (fun _ disp => resRip (encodePacket p).length disp) 0 a with
    | error _ => rw [ha] at hk'; cases hk'
    | ok ma =>
      rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
      have hpkt := hk'.symm
      have hva := validMemAddr_of_resolveMemAddrScaled ha
      have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
        (by simp [hpkt, encodeImm])
      have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
        (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
      have hmat : PacketMatchesDesc p false false (evexMoveDesc isUpd 1) = true := by
        cases isUpd <;> exact packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
          (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩
          (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
      obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
        encodePacket_decodes_of_desc_w tail (hasFormSpec_evexMove isUpd (by decide)) hval hmat
          (fun hc => by cases hc)
      have hroles3 : collectOpRoles form.operands = some [.zmmR, .mask1, .mem] := by
        simpa [evexMoveDesc] using hroles
      obtain ⟨o0, oMask, o1, hopsEq, ho0, hoM, ho1⟩ := nonSuppOps_3 hroles3
      have hvf := evex_fields_of_final hfin (by rw [hpkt])
      have hreg := hfin.2.2.2.1
      rw [show p.modrm? = some (regLo3 _, .mem ma) by rw [hpkt]] at hreg
      obtain ⟨mem, hmem, hxm⟩ := mem_matches_of_role_scaled hfin (by rw [hpkt]) ha
        ⟨hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1
        (by cases isUpd <;> decide) (by cases isUpd <;> decide)
      have hmw : o1.width = "zd" :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by cases isUpd <;> decide)
      refine ⟨_, hxd, rfl, hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1, rfl, hvf.2.2.2.1, trivial,
        o0, oMask, o1, hopsEq, ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
          hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_,
        ⟨mem, hmem, hmw, hxm⟩⟩
      exact ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩
  | .mem a, .avx (.zmm rs) =>
    cases hs : xmmToReg64? rs <;> simp only [hs] at h <;> try (cases h; done)
    obtain ⟨_, _, hk'⟩ := withRipEst_spec h
      (evex_mem_body_len_eq _ 64 1#3 isUpd 0#4 _ _ _ a)
    try dsimp only [bind, Bind.bind, Except.bind] at hk'
    cases ha : resolveMemAddrScaled 64 (fun _ disp => resRip (encodePacket p).length disp) 0 a with
    | error _ => rw [ha] at hk'; cases hk'
    | ok ma =>
      rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
      have hpkt := hk'.symm
      have hva := validMemAddr_of_resolveMemAddrScaled ha
      have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
        (by simp [hpkt, encodeImm])
      have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
        (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
      have hmat : PacketMatchesDesc p false false (evexMoveDesc isUpd 2) = true := by
        cases isUpd <;> exact packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
          (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩
          (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
      obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
        encodePacket_decodes_of_desc_w tail (hasFormSpec_evexMove isUpd (by decide)) hval hmat
          (fun hc => by cases hc)
      have hroles3 : collectOpRoles form.operands = some [.mem, .mask1, .zmmR] := by
        simpa [evexMoveDesc] using hroles
      obtain ⟨o0, oMask, o1, hopsEq, ho0, hoM, ho1⟩ := nonSuppOps_3 hroles3
      have hvf := evex_fields_of_final hfin (by rw [hpkt])
      have hreg := hfin.2.2.2.1
      rw [show p.modrm? = some (regLo3 _, .mem ma) by rw [hpkt]] at hreg
      obtain ⟨mem, hmem, hxm⟩ := mem_matches_of_role_scaled hfin (by rw [hpkt]) ha
        ⟨hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho0
        (by cases isUpd <;> decide) (by cases isUpd <;> decide)
      have hmw : o0.width = "zd" :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by cases isUpd <;> decide)
      refine ⟨_, hxd, rfl, hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1, rfl, hvf.2.2.2.1, trivial,
        o0, oMask, o1, hopsEq, ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
          hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨mem, hmem, hmw, hxm⟩, ?_⟩
      exact ⟨_, ho1, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hs⟩
  | .mem _, .mem _ => cases h

theorem encodeEvexPd3_core {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5])
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W512} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8 := [])
    (h : encodeEvexPd3 (evexPd3Info k).1 (evexPd3Info k).2.1 (evexPd3Info k).2.2.1
      (evexPd3Info k).2.2.2 resRip rd r1 s2 = .ok p)
    (hrip : ∀ c d32, resRip (encodePacket p).length c = .ok d32 →
      match extractRelLabel? c with
      | some sym =>
        pc + Int64.ofNat (encodePacket p).length + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.iclass = (evexPd3Info k).1 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 oMask o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2] ∧
        xedEvexUnmasked x oMask ∧
        (∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches r1 nm) ∧
        xedAvxRmMatches "vv" s2 o2 pc (encodePacket p).length labels := by
  have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; exact hk
  have hmapLt : (evexPd3Info k).2.1.toNat < 4 := by
    rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold encodeEvexPd3 at h
  cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r1 <;>
    simp only [hd, hn] at h <;> try (cases h; done)
  match s2 with
  | .avx (.zmm r2) =>
    cases hs : xmmToReg64? r2 <;> simp only [hs, Except.ok.injEq] at h <;> try (cases h; done)
    have hpkt := h.symm
    have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
      (by simp [hpkt, encodeImm])
    have hval := validPacket_evex_std (p := p) (by rw [hpkt]) hmapLt (by simp [hpkt])
      (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
    have hmat : PacketMatchesDesc p false false (evexPd3Desc k true) = true := by
      rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact packetMatchesDesc_evex (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩
          (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail (hasFormSpec_evexPd3 hk true) hval hmat
        (fun hc => by cases hc)
    have hroles4 : collectOpRoles form.operands = some [.zmmR, .mask1, .zmmN, .zmmB] := by
      simpa [evexPd3Desc] using hroles
    obtain ⟨o0, oMask, o1, o2, hopsEq, ho0, hoM, ho1, ho2⟩ := nonSuppOps_4 hroles4
    have hvf := evex_fields_of_final hfin (by rw [hpkt])
    have hreg := modrm_fields_of_final hfin (by rw [hpkt])
    refine ⟨_, hxd, rfl, hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1, rfl, hvf.2.2.2.1,
      o0, oMask, o1, o2, hopsEq,
      ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
        hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_, ?_, ?_⟩
    · exact ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩
    · exact ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.1,
        hvf.2.2.2.2.2.2.2.2.2.2.1, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩
    · exact ⟨_, ho2, by rw [hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1, hreg.2.2]
                        exact zmmToReg64_matches hs⟩
  | .mem a =>
    obtain ⟨_, _, hk'⟩ := withRipEst_spec h
      (evex_mem_body_len_eq _ 64 _ _ (encReg64 _) 1#2 _ _ a)
    try dsimp only [bind, Bind.bind, Except.bind] at hk'
    cases ha : resolveMemAddrScaled 64 (fun _ disp => resRip (encodePacket p).length disp) 0 a with
    | error _ => rw [ha] at hk'; cases hk'
    | ok ma =>
      rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
      have hpkt := hk'.symm
      have hva := validMemAddr_of_resolveMemAddrScaled ha
      have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
        (by simp [hpkt, encodeImm])
      have hval := validPacket_evex_std (p := p) (by rw [hpkt]) hmapLt (by simp [hpkt])
        (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
      have hmat : PacketMatchesDesc p false false (evexPd3Desc k false) = true := by
        rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact packetMatchesDesc_evex (p := p) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
      obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
        encodePacket_decodes_of_desc_w tail (hasFormSpec_evexPd3 hk false) hval hmat
          (fun hc => by cases hc)
      have hroles4 : collectOpRoles form.operands = some [.zmmR, .mask1, .zmmN, .mem] := by
        simpa [evexPd3Desc] using hroles
      obtain ⟨o0, oMask, o1, o2, hopsEq, ho0, hoM, ho1, ho2⟩ := nonSuppOps_4 hroles4
      have hvf := evex_fields_of_final hfin (by rw [hpkt])
      have hreg := hfin.2.2.2.1
      rw [show p.modrm? = some (regLo3 _, .mem ma) by rw [hpkt]] at hreg
      obtain ⟨mem, hmem, hxm⟩ := mem_matches_of_role_scaled hfin (by rw [hpkt]) ha
        ⟨hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2
        (by rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      have hmw : o2.width = "vv" :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans
          (by rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      refine ⟨_, hxd, rfl, hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1, rfl, hvf.2.2.2.1,
        o0, oMask, o1, o2, hopsEq,
        ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
          hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, ?_, ?_,
        ⟨mem, hmem, hmw, hxm⟩⟩
      · exact ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩
      · exact ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.1,
          hvf.2.2.2.2.2.2.2.2.2.2.1, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩

theorem encodeEvexTernlogD_sound {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d s2 s3 : AvxRegOrMem .W512} {imm : ConstExpr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8 := [])
    (h : encodeEvexTernlogD resRip d s2 s3 imm = .ok p)
    (hrip : ∀ c d32, resRip (encodePacket p).length c = .ok d32 →
      match extractRelLabel? c with
      | some sym =>
        pc + Int64.ofNat (encodePacket p).length + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vpternlogd d s2 s3 imm)) pc labels := by
  unfold encodeEvexTernlogD at h
  match d, s2 with
  | .mem _, _ => cases h
  | .avx (.zmm _), .mem _ => cases h
  | .avx (.zmm rd), .avx (.zmm r2) =>
    cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r2 <;>
      simp only [hd, hn, bind, Except.bind] at h <;> try (cases h; done)
    cases him : resolveImm8Const "vpternlogd" imm with
    | error _ => rw [him] at h; cases h
    | ok imm8 =>
      rw [him] at h; dsimp only at h
      obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
      match s3 with
      | .avx (.zmm r3) =>
        cases hs : xmmToReg64? r3 <;> simp only [hs, Except.ok.injEq] at h <;> try (cases h; done)
        have hpkt := h.symm
        have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
          (by simp [hpkt, encodeImm])
        have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
          (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
        have hmat : PacketMatchesDesc p false false (evexTernlogDDesc true) = true :=
          packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
          encodePacket_decodes_of_desc tail (hasFormSpec_evexTernlogD true) hval hmat
            (fun hc => by cases hc)
        have hroles5 : collectOpRoles form.operands = some [.zmmR, .mask1, .zmmN, .zmmB, .imm] := by
          simpa [evexTernlogDDesc] using hroles
        obtain ⟨o0, oMask, o1, o2, o3, hopsEq, ho0, hoM, ho1, ho2, ho3⟩ := nonSuppOps_5 hroles5
        have hvf := evex_fields_of_final hfin (by rw [hpkt])
        have hreg := modrm_fields_of_final hfin (by rw [hpkt])
        have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
        obtain ⟨iv, hiv, hivEq⟩ := ho3
        exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
          o0, oMask, o1, o2, o3, n, hopsEq,
          ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
            hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩,
          ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.1,
            hvf.2.2.2.2.2.2.2.2.2.2.1, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩,
          ⟨_, ho2, by rw [hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1, hreg.2.2]
                      exact zmmToReg64_matches hs⟩,
          hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩
      | .mem a =>
        obtain ⟨_, _, hk'⟩ := withRipEst_spec h
          (evex_mem_body_len_eq "VPTERNLOGD" 64 3#3 false (encReg64 _) 1#2 0x25 _ a (.u8 imm8))
        try dsimp only [bind, Bind.bind, Except.bind] at hk'
        cases ha : resolveMemAddrScaled 64
            (fun _ disp => resRip (encodePacket p).length disp) 0 a with
        | error _ => rw [ha] at hk'; cases hk'
        | ok ma =>
          rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
          have hpkt := hk'.symm
          have hva := validMemAddr_of_resolveMemAddrScaled ha
          have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
            (by simp [hpkt, encodeImm])
          have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
            (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
          have hmat : PacketMatchesDesc p false false (evexTernlogDDesc false) = true :=
            packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
              (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩
              (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
          obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
            encodePacket_decodes_of_desc_w tail (hasFormSpec_evexTernlogD false) hval hmat
              (fun hc => by cases hc)
          have hroles5 :
              collectOpRoles form.operands = some [.zmmR, .mask1, .zmmN, .mem, .imm] := by
            simpa [evexTernlogDDesc] using hroles
          obtain ⟨o0, oMask, o1, o2, o3, hopsEq, ho0, hoM, ho1, ho2, ho3⟩ := nonSuppOps_5 hroles5
          have hvf := evex_fields_of_final hfin (by rw [hpkt])
          have hreg := hfin.2.2.2.1
          rw [show p.modrm? = some (regLo3 _, .mem ma) by rw [hpkt]] at hreg
          have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
          obtain ⟨iv, hiv, hivEq⟩ := ho3
          obtain ⟨mem, hmem, hxm⟩ := mem_matches_of_role_scaled hfin (by rw [hpkt]) ha
            ⟨hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2
          have hmw : o2.width = "vv" :=
            (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
          exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
            o0, oMask, o1, o2, o3, n, hopsEq,
            ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
              hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
            ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩,
            ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.1,
              hvf.2.2.2.2.2.2.2.2.2.2.1, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩,
            ⟨mem, hmem, hmw, hxm⟩,
            hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

theorem encodeEvexShiftQ_sound (isLeft : Bool) {rd rs : RegMm} {imm : ConstExpr}
    {p : EncPacket} {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8 := [])
    (h : encodeEvexShiftQ (if isLeft then "VPSLLQ" else "VPSRLQ")
      (if isLeft then 6#3 else 2#3) rd rs imm = .ok p) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (if isLeft then .vpsllq (.zmm rd) (.zmm rs) imm
        else .vpsrlq (.zmm rd) (.zmm rs) imm)) pc labels := by
  unfold encodeEvexShiftQ at h
  cases hd : xmmToReg64? rd <;> cases hs : xmmToReg64? rs <;>
    simp only [hd, hs, bind, Except.bind] at h <;> try (cases h; done)
  cases him : resolveImm8Const (if isLeft then "VPSLLQ" else "VPSRLQ") imm with
  | error _ => rw [him] at h; cases h
  | ok imm8 =>
    rw [him] at h; simp only [Except.ok.injEq] at h
    have hpkt := h.symm
    obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
    have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
      (by simp [hpkt, encodeImm])
    have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
      (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
    have hmat : PacketMatchesDesc p false false (evexShiftQDesc isLeft) = true := by
      cases isLeft <;> exact packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
        (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩
        (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail (hasFormSpec_evexShiftQ isLeft) hval hmat
        (fun hc => by cases hc)
    have hroles4 : collectOpRoles form.operands = some [.zmmN, .mask1, .zmmB, .imm] := by
      simpa [evexShiftQDesc] using hroles
    obtain ⟨o0, oMask, o1, o2, hopsEq, ho0, hoM, ho1, ho2⟩ := nonSuppOps_4 hroles4
    have hvf := evex_fields_of_final hfin (by rw [hpkt])
    have hreg := modrm_fields_of_final hfin (by rw [hpkt])
    have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
    obtain ⟨iv, hiv, hivEq⟩ := ho2
    cases isLeft <;>
      exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
        o0, oMask, o1, o2, n, hopsEq,
        ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
          hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨_, ho0, by rw [hvf.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.1,
          hvf.2.2.2.2.2.2.2.2.2.2.1, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hd⟩,
        ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1, hreg.2.2]
                    exact zmmToReg64_matches hs⟩,
        hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

theorem encodeEvexBroadcastSd_sound {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8 := [])
    (h : encodeEvexBroadcastSd resRip rd s = .ok p)
    (hrip : ∀ c d32, resRip (encodePacket p).length c = .ok d32 →
      match extractRelLabel? c with
      | some sym =>
        pc + Int64.ofNat (encodePacket p).length + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vbroadcastsd (.zmm rd) s)) pc labels := by
  unfold encodeEvexBroadcastSd at h
  cases hd : xmmToReg64? rd <;> simp only [hd] at h <;> try (cases h; done)
  match s with
  | .avx (.xmm rs) =>
    cases hs : xmmToReg64? rs <;> simp only [hs, Except.ok.injEq] at h <;> try (cases h; done)
    have hpkt := h.symm
    have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
      (by simp [hpkt, encodeImm])
    have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
      (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
    have hmat : PacketMatchesDesc p false false (evexBroadcastSdDesc true) = true :=
      packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
        (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩
        (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
    obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
      encodePacket_decodes_of_desc tail (hasFormSpec_evexBroadcastSd true) hval hmat
        (fun hc => by cases hc)
    have hroles3 : collectOpRoles form.operands = some [.zmmR, .mask1, .xmmB3] := by
      simpa [evexBroadcastSdDesc] using hroles
    obtain ⟨o0, oMask, o1, hopsEq, ho0, hoM, ho1⟩ := nonSuppOps_3 hroles3
    have hvf := evex_fields_of_final hfin (by rw [hpkt])
    have hreg := modrm_fields_of_final hfin (by rw [hpkt])
    exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
      o0, oMask, o1, hopsEq,
      ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
        hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩,
      ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1, hreg.2.2]
                  exact xmm32ToReg64_matches hs⟩⟩
  | .mem a =>
    obtain ⟨_, _, hk'⟩ := withRipEst_spec h
      (evex_mem_body_len_eq "VBROADCASTSD" 8 2#3 true 0#4 1#2 0x19 _ a)
    try dsimp only [bind, Bind.bind, Except.bind] at hk'
    cases ha : resolveMemAddrScaled 8 (fun _ disp => resRip (encodePacket p).length disp) 0 a with
    | error _ => rw [ha] at hk'; cases hk'
    | ok ma =>
      rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
      have hpkt := hk'.symm
      have hva := validMemAddr_of_resolveMemAddrScaled ha
      have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
        (by simp [hpkt, encodeImm])
      have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
        (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
      have hmat : PacketMatchesDesc p false false (evexBroadcastSdDesc false) = true :=
        packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
          (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩
          (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
      obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
        encodePacket_decodes_of_desc_w tail (hasFormSpec_evexBroadcastSd false) hval hmat
          (fun hc => by cases hc)
      have hroles3 : collectOpRoles form.operands = some [.zmmR, .mask1, .mem] := by
        simpa [evexBroadcastSdDesc] using hroles
      obtain ⟨o0, oMask, o1, hopsEq, ho0, hoM, ho1⟩ := nonSuppOps_3 hroles3
      have hvf := evex_fields_of_final hfin (by rw [hpkt])
      have hreg := hfin.2.2.2.1
      rw [show p.modrm? = some (regLo3 _, .mem ma) by rw [hpkt]] at hreg
      obtain ⟨mem, hmem, hxm⟩ := mem_matches_of_role_scaled hfin (by rw [hpkt]) ha
        ⟨hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho1
      have hmw : o1.width = "q" :=
        (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
      exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
        o0, oMask, o1, hopsEq,
        ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
          hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩,
        ⟨mem, hmem, hmw, hxm⟩⟩

theorem encodeEvexInsert64x4_sound {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W256} {imm : ConstExpr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8 := [])
    (h : encodeEvexInsert64x4 resRip rd r1 s2 imm = .ok p)
    (hrip : ∀ c d32, resRip (encodePacket p).length c = .ok d32 →
      match extractRelLabel? c with
      | some sym =>
        pc + Int64.ofNat (encodePacket p).length + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vinsertf64x4 (.zmm rd) (.zmm r1) s2 imm)) pc labels := by
  unfold encodeEvexInsert64x4 at h
  cases hd : xmmToReg64? rd <;> cases hn : xmmToReg64? r1 <;>
    simp only [hd, hn, bind, Except.bind] at h <;> try (cases h; done)
  cases him : resolveImm8Const "vinsertf64x4" imm with
  | error _ => rw [him] at h; cases h
  | ok imm8 =>
    rw [him] at h; dsimp only at h
    obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
    match s2 with
    | .avx (.ymm rs) =>
      cases hs : xmmToReg64? rs <;> simp only [hs, Except.ok.injEq] at h <;> try (cases h; done)
      have hpkt := h.symm
      have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
        (by simp [hpkt, encodeImm])
      have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
        (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
      have hmat : PacketMatchesDesc p false false (evexInsert64x4Desc true) = true :=
        packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
          (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩
          (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail (hasFormSpec_evexInsert64x4 true) hval hmat
          (fun hc => by cases hc)
      have hroles5 : collectOpRoles form.operands = some [.zmmR, .mask1, .zmmN, .ymmB3, .imm] := by
        simpa [evexInsert64x4Desc] using hroles
      obtain ⟨o0, oMask, o1, o2, o3, hopsEq, ho0, hoM, ho1, ho2, ho3⟩ := nonSuppOps_5 hroles5
      have hvf := evex_fields_of_final hfin (by rw [hpkt])
      have hreg := modrm_fields_of_final hfin (by rw [hpkt])
      have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
      obtain ⟨iv, hiv, hivEq⟩ := ho3
      exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
        o0, oMask, o1, o2, o3, n, hopsEq,
        ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
          hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩,
        ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.1,
          hvf.2.2.2.2.2.2.2.2.2.2.1, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩,
        ⟨_, ho2, by rw [hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1, hreg.2.2]
                    exact ymm32ToReg64_matches hs⟩,
        hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩
    | .mem a =>
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h
        (evex_mem_body_len_eq "VINSERTF64X4" 32 3#3 true (encReg64 _) 1#2 0x1A _ a (.u8 imm8))
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddrScaled 32
          (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        have hpkt := hk'.symm
        have hva := validMemAddr_of_resolveMemAddrScaled ha
        have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
          (by simp [hpkt, encodeImm])
        have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
          (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
        have hmat : PacketMatchesDesc p false false (evexInsert64x4Desc false) = true :=
          packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_evexInsert64x4 false) hval hmat
            (fun hc => by cases hc)
        have hroles5 : collectOpRoles form.operands = some [.zmmR, .mask1, .zmmN, .mem, .imm] := by
          simpa [evexInsert64x4Desc] using hroles
        obtain ⟨o0, oMask, o1, o2, o3, hopsEq, ho0, hoM, ho1, ho2, ho3⟩ := nonSuppOps_5 hroles5
        have hvf := evex_fields_of_final hfin (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 _, .mem ma) by rw [hpkt]] at hreg
        have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
        obtain ⟨iv, hiv, hivEq⟩ := ho3
        obtain ⟨mem, hmem, hxm⟩ := mem_matches_of_role_scaled hfin (by rw [hpkt]) ha
          ⟨hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho2
        have hmw : o2.width = "qq" :=
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
        exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
          o0, oMask, o1, o2, o3, n, hopsEq,
          ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
            hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨_, ho0, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hd⟩,
          ⟨_, ho1, by rw [hvf.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.1,
            hvf.2.2.2.2.2.2.2.2.2.2.1, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩,
          ⟨mem, hmem, hmw, hxm⟩,
          hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

theorem encodeEvexExtract64x4_sound {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W256} {rs : RegMm} {imm : ConstExpr} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8 := [])
    (h : encodeEvexExtract64x4 resRip d rs imm = .ok p)
    (hrip : ∀ c d32, resRip (encodePacket p).length c = .ok d32 →
      match extractRelLabel? c with
      | some sym =>
        pc + Int64.ofNat (encodePacket p).length + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vextractf64x4 d (.zmm rs) imm)) pc labels := by
  unfold encodeEvexExtract64x4 at h
  cases hs : xmmToReg64? rs <;> simp only [hs, bind, Except.bind] at h <;> try (cases h; done)
  cases him : resolveImm8Const "vextractf64x4" imm with
  | error _ => rw [him] at h; cases h
  | ok imm8 =>
    rw [him] at h; dsimp only at h
    obtain ⟨n, hev, h0, h256, hnEq⟩ := resolveImm8Const_spec him
    match d with
    | .avx (.ymm rd) =>
      cases hd : xmmToReg64? rd <;> simp only [hd, Except.ok.injEq] at h <;> try (cases h; done)
      have hpkt := h.symm
      have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
        (by simp [hpkt, encodeImm])
      have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
        (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; rfl) hlen
      have hmat : PacketMatchesDesc p false false (evexExtract64x4Desc true) = true :=
        packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
          (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩
          (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
      obtain ⟨form, env₂, hxd, hfin, hroles⟩ :=
        encodePacket_decodes_of_desc tail (hasFormSpec_evexExtract64x4 true) hval hmat
          (fun hc => by cases hc)
      have hroles4 : collectOpRoles form.operands = some [.ymmB3, .mask1, .zmmR, .imm] := by
        simpa [evexExtract64x4Desc] using hroles
      obtain ⟨o0, oMask, o1, o2, hopsEq, ho0, hoM, ho1, ho2⟩ := nonSuppOps_4 hroles4
      have hvf := evex_fields_of_final hfin (by rw [hpkt])
      have hreg := modrm_fields_of_final hfin (by rw [hpkt])
      have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
      obtain ⟨iv, hiv, hivEq⟩ := ho2
      exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
        o0, oMask, o1, o2, n, hopsEq,
        ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
          hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨_, ho0, by rw [hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1, hreg.2.2]
                    exact ymm32ToReg64_matches hd⟩,
        ⟨_, ho1, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hs⟩,
        hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩
    | .mem a =>
      obtain ⟨_, _, hk'⟩ := withRipEst_spec h
        (evex_mem_body_len_eq "VEXTRACTF64X4" 32 3#3 true 0#4 1#2 0x1B _ a (.u8 imm8))
      try dsimp only [bind, Bind.bind, Except.bind] at hk'
      cases ha : resolveMemAddrScaled 32
          (fun _ disp => resRip (encodePacket p).length disp) 0 a with
      | error _ => rw [ha] at hk'; cases hk'
      | ok ma =>
        rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
        have hpkt := hk'.symm
        have hva := validMemAddr_of_resolveMemAddrScaled ha
        have hlen := encodePacket_len_bounds_evex p (by rw [hpkt]) (by simp [hpkt]) (by rw [hpkt])
          (by simp [hpkt, encodeImm])
        have hval := validPacket_evex_std (p := p) (by rw [hpkt]) (by decide) (by simp [hpkt])
          (by rw [hpkt]) (fun _ _ hm => by simp [hpkt] at hm; rw [← hm.2]; exact hva) hlen
        have hmat : PacketMatchesDesc p false false (evexExtract64x4Desc false) = true :=
          packetMatchesDesc_evex (p := p) (by rw [hpkt]) (by rw [hpkt]; rfl)
            (by rw [hpkt]; rfl) rfl rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩
            (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        obtain ⟨form, env₂, hxd, hfin, hroles, hfw⟩ :=
          encodePacket_decodes_of_desc_w tail (hasFormSpec_evexExtract64x4 false) hval hmat
            (fun hc => by cases hc)
        have hroles4 : collectOpRoles form.operands = some [.mem, .mask1, .zmmR, .imm] := by
          simpa [evexExtract64x4Desc] using hroles
        obtain ⟨o0, oMask, o1, o2, hopsEq, ho0, hoM, ho1, ho2⟩ := nonSuppOps_4 hroles4
        have hvf := evex_fields_of_final hfin (by rw [hpkt])
        have hreg := hfin.2.2.2.1
        rw [show p.modrm? = some (regLo3 _, .mem ma) by rw [hpkt]] at hreg
        have himmE := hfin.2.2.2.2.2; simp only [ImmEnvAt, hpkt] at himmE
        obtain ⟨iv, hiv, hivEq⟩ := ho2
        obtain ⟨mem, hmem, hxm⟩ := mem_matches_of_role_scaled hfin (by rw [hpkt]) ha
          ⟨hvf.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.1⟩ (fun c d32 _ _ hrr => hrip c d32 hrr) ho0
        have hmw : o0.width = "qq" :=
          (mem_width_of_evalForm hfw (by rw [hopsEq]; simp) hmem).trans (by decide)
        exact ⟨_, hxd, rfl, ⟨hvf.1, hvf.2.1, hvf.2.2.1, hvf.2.2.2.2.1⟩, rfl, hvf.2.2.2.1,
          o0, oMask, o1, o2, n, hopsEq,
          ⟨by rw [hoM, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
            hvf.2.2.2.2.2.2.2.2.2.2.2.2.1, hvf.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
          ⟨mem, hmem, hmw, hxm⟩,
          ⟨_, ho1, by
              rw [hvf.2.2.2.2.2.2.1, hvf.2.2.2.2.2.1, hreg.2.1]; exact zmmToReg64_matches hs⟩,
          hev, h0, h256, by rw [hiv, hivEq, himmE.1, hnEq]⟩

end LeanQbe.T.Amd64.AsmV2
