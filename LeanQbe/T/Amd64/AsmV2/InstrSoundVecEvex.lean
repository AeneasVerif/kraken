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

open Kraken Kraken.X64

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

private theorem xmm_ok_cps {α : Type} {r : RegMm} {msg : String} {f : Reg64 → Except String α}
    {v : α} (h : (match xmmToReg64? r with | some r64 => f r64 | _ => throw msg) = .ok v)
    {P : Prop} (k : ∀ r64, xmmToReg64? r = some r64 → f r64 = .ok v → P) : P := by
  cases hr : xmmToReg64? r with
  | none => rw [hr] at h; cases h
  | some r64 => rw [hr] at h; exact k r64 hr h

private theorem bind_ok_cps {α β : Type} {e : Except String α} {f : α → Except String β} {v : β}
    (h : (e >>= f) = .ok v) {P : Prop} (k : ∀ a, e = .ok a → f a = .ok v → P) : P := by
  cases he : e with
  | error _ => rw [he] at h; cases h
  | ok a => rw [he] at h; exact k a he h

private theorem encodePacket_len_bounds_evex (p : EncPacket)
    {r x b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hsp : p.spine = mkEvex512Spine r x b map w vvvv pp)
    (hop : p.opcodes.length = 1) (hsrm : p.srm? = none)
    (himm : (encodeImm p.imm).length ≤ 1) :
    1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15 := by
  have h1 : (encodeSpine p.spine).length = 4 := by rw [hsp]; rfl
  unfold encodePacket; rw [hsrm]
  simp only [List.length_append, List.length_nil, Nat.add_zero, h1, hop]
  cases p.modrm? with
  | none =>
    dsimp only; simp only [List.length_nil, Nat.add_zero]
    exact ⟨Nat.le_trans (by decide : 1 ≤ 4 + 1) (Nat.le_add_right _ _),
      Nat.le_trans (Nat.add_le_add_left himm 5) (by decide)⟩
  | some pr =>
    have hrm := encodeRm_length_le_6 pr.1 pr.2
    dsimp only
    exact ⟨Nat.le_trans (by decide : 1 ≤ 4 + 1)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hrm 5) himm) (by decide)⟩

private theorem validPacket_evex_std {p : EncPacket}
    {r x b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hsp : p.spine = mkEvex512Spine r x b map w vvvv pp)
    (hmap : map.toNat < 4) (hop : p.opcodes.isEmpty = false)
    (hsrm : p.srm? = none)
    (hrm : ∀ reg3 rm, p.modrm? = some (reg3, rm) → validRm rm = true)
    (hlen : 1 ≤ (encodePacket p).length ∧ (encodePacket p).length ≤ 15) :
    validPacket p = true := by
  unfold validPacket; rw [hsp, hsrm]
  dsimp only [mkEvex512Spine, Option.all]
  simp only [hop, Bool.not_false, hmap, decide_true, Bool.and_true, Bool.true_and, hlen.1, hlen.2]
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
    (himm : (p.imm = .none ∧ d.key.immShape = .none) ∨
      (∃ v, p.imm = .u8 v ∧ d.key.immShape = .uimm8)) :
    PacketMatchesDesc p false false d = true := by
  unfold PacketMatchesDesc
  rw [hsp, hic, hop, hnotVex, hzmm, hmap, h66, hf3, hpp, hdf.1, hdf.2, hsrm]
  dsimp only [mkEvex512Spine]
  rw [hw]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.isNone_none,
    Bool.not_false, Bool.or_self, Bool.and_true, Bool.true_and, Bool.true_or]
  have hnv' : (!d.reqNovsr || vvvv == 0#4) = true := by
    rcases hnovsr with h | h <;> simp only [h, Bool.not_false, Bool.true_or, beq_self_eq_true,
      Bool.or_true]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hmod, hnv'⟩, by rcases himm with ⟨h1, h2⟩ | ⟨v, h1, h2⟩ <;> rw [h1, h2]⟩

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
      cases hrsp : (ri == .rsp)
      · simp only [hrsp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
        cases hev : evalConstInt a.disp <;> rw [hev] at h1 h2 <;> try (cases h1; done)
        dsimp only at h1 h2
        cases hc : checkSignedBits "idxOnly disp32" 32 _ <;>
          rw [hc] at h1 h2 <;> try (cases h1; done)
        simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl
      · simp only [hrsp, ↓reduceIte, bind, Except.bind] at h1; cases h1
  | some b =>
    cases b with
    | rip =>
      cases hi : a.idx with
      | some _ => rw [hb, hi] at h1; cases h1
      | none =>
        rw [hb, hi] at h1 h2; simp only [bind, Except.bind] at h1 h2
        cases hr1 : rr1 insLen a.disp <;> rw [hr1] at h1 <;> try (cases h1; done)
        cases hr2 : rr2 insLen a.disp <;> rw [hr2] at h2 <;> try (cases h2; done)
        simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl
    | reg rb =>
      cases hi : a.idx with
      | none =>
        rw [hb, hi] at h1 h2; simp only [bind, Except.bind] at h1 h2
        cases hd : resolveDispScaled scale rb a.disp <;> rw [hd] at h1 h2 <;> try (cases h1; done)
        simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl
      | some idx =>
        rw [hb, hi] at h1 h2; rcases idx with ⟨ri, sc⟩
        cases hrsp : (ri == .rsp)
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
          cases hd : resolveDispScaled scale rb a.disp <;> rw [hd] at h1 h2 <;> try (cases h1; done)
          simp only [Except.ok.injEq] at h1 h2; subst h1; subst h2; rfl
        · simp only [hrsp, ↓reduceIte, bind, Except.bind] at h1; cases h1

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
      cases hrsp : (ri == .rsp)
      · simp only [hrsp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        cases hev : evalConstInt a.disp <;> rw [hev] at h <;> try (cases h; done)
        dsimp only at h
        cases hc : checkSignedBits "idxOnly disp32" 32 _ <;> rw [hc] at h <;> try (cases h; done)
        simp only [Except.ok.injEq] at h; subst h
        simp only [validMemAddr, bne, hrsp, Bool.not_false]
      · simp only [hrsp, ↓reduceIte, bind, Except.bind] at h; cases h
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
        cases hrsp : (ri == .rsp)
        · simp only [hrsp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
          cases hd : resolveDispScaled scale rb a.disp with
          | error _ => rw [hd] at h; cases h
          | ok disp =>
            rw [hd] at h; simp only [Except.ok.injEq] at h; subst h
            have hvd := (resolveDispScaled_spec hd).1
            cases disp <;>
              simp only [validMemAddr, bne, hrsp, Bool.not_false, Bool.and_true] at hvd ⊢
            exact hvd
        · simp only [hrsp, ↓reduceIte, bind, Except.bind] at h; cases h

private theorem evex_mem_body_len_eq (ic : String) (scale : Nat)
    (map : BitVec 3) (w : Bool) (vvvv : BitVec 4) (pp : BitVec 2) (opc : UInt8)
    (r64d : Reg64) (a : AddrExpr) (imm : Imm) :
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
  rw [hml]

private theorem evex_fields_cps {p : EncPacket} {d : XedFormDesc} {env : FieldEnv}
    {r x b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    (hfin : FinalEnvAt p d false false env)
    (hsp : p.spine = mkEvex512Spine r x b map w vvvv pp) {P : Prop}
    (k : (env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0 ∧ env.get "LOCK" = 0 ∧ env.get "REP" = 0) →
      env.get "OSZ" = 0 →
      (∀ oMask, RoleOpMatches env .mask1 oMask →
        ∀ x0 : XedDecodedInst, x0.env = env → xedEvexUnmasked x0 oMask) →
      env.get "REXR" = (if r then 1 else 0) → env.get "REXR4" = 0 →
      env.get "REXX" = (if x then 1 else 0) → env.get "REXB" = (if b then 1 else 0) →
      env.get "VEXDEST4" = 0 → env.get "VEXDEST3" = ((15 - vvvv.toNat) / 8) % 2 →
      env.get "VEXDEST210" = (15 - vvvv.toNat) % 8 → P) : P := by
  have h1 := hfin.1
  have hpref := h1.2.2.1
  have hspin := h1.2.2.2.2.2.2
  rw [hsp] at hspin; dsimp only [mkEvex512Spine] at hspin
  exact k ⟨hpref.2.1, hpref.2.2, hpref.1, hspin.2.2.2.2.1⟩ hspin.2.2.2.1
    (fun oMask hoM x0 hx => ⟨by rw [hoM, hspin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl,
      by rw [hx]; exact hspin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hx]; exact hspin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    hspin.2.2.2.2.2.2.2.2.1 hspin.2.2.2.2.2.2.2.2.2.1
    hspin.2.2.2.2.2.2.2.2.2.2.1 hspin.2.2.2.2.2.2.2.2.2.2.2.1
    hspin.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hspin.2.2.2.2.2.2.2.2.2.2.2.2.1
    hspin.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem evex_decode_reg_cps {p : EncPacket} {d : XedFormDesc}
    {ic : String} {r b : Bool} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    {opc : UInt8} {reg3 : BitVec 3} {rm : Reg64} {imm : Imm} (tail : List UInt8)
    (hpkt : p = EncPacket.mk ic (mkEvex512Spine r false b map w vvvv pp) [opc] none
      (some (reg3, .reg rm)) imm)
    (hmap : map.toNat < 4) (himm : (encodeImm imm).length ≤ 1)
    (hspec : hasFormSpec d = true) (hmat : PacketMatchesDesc p false false d = true) {P : Prop}
    (k : ∀ (form : XedForm) (env₂ : FieldEnv),
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
        { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
          env := env₂, ops := evalFormOperands form env₂ } →
      FinalEnvAt p d false false env₂ →
      collectOpRoles form.operands = some d.roles →
      (env₂.get "ASZ" = 0 ∧ env₂.get "SEG_OVD" = 0 ∧ env₂.get "LOCK" = 0 ∧ env₂.get "REP" = 0) →
      env₂.get "OSZ" = 0 →
      (∀ oMask, RoleOpMatches env₂ .mask1 oMask →
        ∀ x0 : XedDecodedInst, x0.env = env₂ → xedEvexUnmasked x0 oMask) →
      (∀ (rd : RegMm) (r64 : Reg64), xmmToReg64? rd = some r64 → r = regHi1 r64 →
        reg3 = regLo3 r64 → ∀ o, RoleOpMatches env₂ .zmmR o →
        ∃ nm, o.reg? = some nm ∧ xedZmmRegMatches rd nm) →
      (∀ (r1 : RegMm) (r64 : Reg64), xmmToReg64? r1 = some r64 → vvvv = encReg64 r64 →
        ∀ o, RoleOpMatches env₂ .zmmN o → ∃ nm, o.reg? = some nm ∧ xedZmmRegMatches r1 nm) →
      (∀ (rs : RegMm), xmmToReg64? rs = some rm → b = regHi1 rm →
        (∀ o, RoleOpMatches env₂ .zmmB o → ∃ nm, o.reg? = some nm ∧ xedZmmRegMatches rs nm) ∧
        (∀ o, RoleOpMatches env₂ .ymmB3 o → ∃ nm, o.reg? = some nm ∧ xedYmmRegMatches rs nm) ∧
        (∀ o, RoleOpMatches env₂ .xmmB3 o → ∃ nm, o.reg? = some nm ∧ xedXmmRegMatches rs nm)) →
      P) : P := by
  have hsp : p.spine = mkEvex512Spine r false b map w vvvv pp := hpkt ▸ rfl
  have hlen := encodePacket_len_bounds_evex p hsp (hpkt ▸ rfl) (hpkt ▸ rfl) (hpkt ▸ himm)
  have hval := validPacket_evex_std hsp hmap (hpkt ▸ rfl) (hpkt ▸ rfl)
    (fun _ _ hm => by
      rw [hpkt] at hm; rcases Prod.mk.inj (Option.some.inj hm) with ⟨_, rfl⟩; rfl) hlen
  obtain ⟨form, env₂, hdec⟩ :=
    encodePacket_decodes_of_desc tail hspec hval hmat (fun hc => nomatch hc)
  have hreg := modrm_fields_of_final hdec.2.1 (by rw [hpkt])
  refine evex_fields_cps hdec.2.1 hsp fun hhead hosz hmsk hrr hrr4 hrx hrb hv4 hd3 hd210 =>
    k form env₂ hdec.1 hdec.2.1 hdec.2.2 hhead hosz hmsk
      (fun rd r64 hd hr hrg o ho =>
        ⟨_, ho, by rw [hrr4, hrr, hreg.2.1, hr, hrg]; exact zmmToReg64_matches hd⟩)
      (fun r1 r64 hn hv o ho =>
        ⟨_, ho, by rw [hv4, hd3, hd210, hv, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩)
      (fun rs hs hb =>
        ⟨fun o ho => ⟨_, ho, by rw [hrx, hrb, hreg.2.2, hb]; exact zmmToReg64_matches hs⟩,
         fun o ho => ⟨_, ho, by rw [hrx, hrb, hreg.2.2, hb]; exact ymm32ToReg64_matches hs⟩,
         fun o ho => ⟨_, ho, by rw [hrx, hrb, hreg.2.2, hb]; exact xmm32ToReg64_matches hs⟩⟩)

private theorem evex_decode_mem_cps {p : EncPacket} {d : XedFormDesc}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {ic : String} {scale : Nat} {map : BitVec 3} {w : Bool} {vvvv : BitVec 4} {pp : BitVec 2}
    {opc : UInt8} {r64 : Reg64} {a : AddrExpr} {imm : Imm}
    {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8) (wStr : String)
    (h : withRipEst (fun rr => do
      let ma ← resolveMemAddrScaled scale rr 0 a
      let (x, b) := addrRexXB ma
      Except.ok (EncPacket.mk ic (mkEvex512Spine (regHi1 r64) x b map w vvvv pp)
        [opc] none (some (regLo3 r64, .mem ma)) imm)) resRip = .ok p)
    (hrip : ∀ c d32, resRip (encodePacket p).length c = .ok d32 →
      match extractRelLabel? c with
      | some sym =>
        pc + Int64.ofNat (encodePacket p).length + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v)
    (hmap : map.toNat < 4) (himm : (encodeImm imm).length ≤ 1)
    (hspec : hasFormSpec d = true)
    (hmat : ∀ ma, p = EncPacket.mk ic
      (mkEvex512Spine (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 map w vvvv pp)
      [opc] none (some (regLo3 r64, .mem ma)) imm → PacketMatchesDesc p false false d = true)
    (hdz : rolesUseZmm d.roles = true) (hsc : descExpectedDispScale d.key.iclass = scale)
    (hwd : descExpectedMemWidth d = wStr) {P : Prop}
    (k : ∀ (form : XedForm) (env₂ : FieldEnv),
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
        { len := (encodePacket p).length, iclass := d.key.iclass, iform := form.iform,
          env := env₂, ops := evalFormOperands form env₂ } →
      FinalEnvAt p d false false env₂ → p.imm = imm →
      collectOpRoles form.operands = some d.roles →
      (env₂.get "ASZ" = 0 ∧ env₂.get "SEG_OVD" = 0 ∧ env₂.get "LOCK" = 0 ∧ env₂.get "REP" = 0) →
      env₂.get "OSZ" = 0 →
      (∀ oMask, RoleOpMatches env₂ .mask1 oMask →
        ∀ x0 : XedDecodedInst, x0.env = env₂ → xedEvexUnmasked x0 oMask) →
      (∀ (rd : RegMm), xmmToReg64? rd = some r64 → ∀ o, RoleOpMatches env₂ .zmmR o →
        ∃ nm, o.reg? = some nm ∧ xedZmmRegMatches rd nm) →
      (∀ (r1 : RegMm) (r64n : Reg64), xmmToReg64? r1 = some r64n → vvvv = encReg64 r64n →
        ∀ o, RoleOpMatches env₂ .zmmN o → ∃ nm, o.reg? = some nm ∧ xedZmmRegMatches r1 nm) →
      (∀ o, RoleOpMatches env₂ .mem o →
        o ∈ (evalFormOperands form env₂).filter (fun o => o.vis != "SUPP") →
        ∃ mem, o.mem? = some mem ∧ o.width = wStr ∧
          xedMemMatches a mem pc (encodePacket p).length labels) →
      P) : P := by
  obtain ⟨_, _, hk'⟩ :=
    withRipEst_spec h (evex_mem_body_len_eq ic scale map w vvvv pp opc r64 a imm)
  dsimp only [bind, Bind.bind, Except.bind] at hk'
  cases ha : resolveMemAddrScaled scale (fun _ disp => resRip (encodePacket p).length disp) 0 a with
  | error _ => rw [ha] at hk'; cases hk'
  | ok ma =>
    rw [ha] at hk'; simp only [Except.ok.injEq] at hk'
    have hpkt := hk'.symm
    have hsp : p.spine =
        mkEvex512Spine (regHi1 r64) (addrRexXB ma).1 (addrRexXB ma).2 map w vvvv pp := hpkt ▸ rfl
    have hva := validMemAddr_of_resolveMemAddrScaled ha
    have hlen := encodePacket_len_bounds_evex p hsp (hpkt ▸ rfl) (hpkt ▸ rfl) (hpkt ▸ himm)
    have hval := validPacket_evex_std hsp hmap (hpkt ▸ rfl) (hpkt ▸ rfl)
      (fun _ _ hm => by
        rw [hpkt] at hm; rcases Prod.mk.inj (Option.some.inj hm) with ⟨_, rfl⟩; exact hva) hlen
    obtain ⟨form, env₂, hdec⟩ :=
      encodePacket_decodes_of_desc_w tail hspec hval (hmat ma hpkt) (fun hc => nomatch hc)
    have hreg := hdec.2.1.2.2.2.1
    rw [show p.modrm? = some (regLo3 r64, .mem ma) from hpkt ▸ rfl] at hreg
    refine evex_fields_cps hdec.2.1 hsp fun hhead hosz hmsk hrr hrr4 hrx hrb hv4 hd3 hd210 =>
      k form env₂ hdec.1 hdec.2.1 (hpkt ▸ rfl) hdec.2.2.1 hhead hosz hmsk
        (fun rd hd o ho => ⟨_, ho, by rw [hrr4, hrr, hreg.2.1]; exact zmmToReg64_matches hd⟩)
        (fun r1 r64n hn hv o ho =>
          ⟨_, ho, by rw [hv4, hd3, hd210, hv, vex_vvvv_reg64_idx]; exact zmmToReg64_matches hn⟩)
        (fun o ho hmemIn => by
          obtain ⟨mem, hm⟩ := mem_matches_of_role_scaled hdec.2.1 (by rw [hpkt]) ha ⟨hrx, hrb⟩
            (fun c d32 _ _ hrr' => hrip c d32 hrr') ho hdz hsc
          exact ⟨mem, hm.1, (mem_width_of_evalForm hdec.2.2.2 hmemIn hm.1).trans hwd, hm.2⟩)

private theorem evex_imm8_cps {p : EncPacket} {d : XedFormDesc} {env : FieldEnv} {o : XedDecOp}
    {imm : ConstExpr} {imm8 : BitVec 8} {msg : String}
    (hfin : FinalEnvAt p d false false env) (hpi : p.imm = .u8 imm8)
    (ho : RoleOpMatches env .imm o) (him : resolveImm8Const msg imm = .ok imm8) {P : Prop}
    (k : ∀ n : Int, evalConstInt imm = .ok n → 0 ≤ n → n < 256 →
      o.imm? = some n.toNat → P) : P := by
  obtain ⟨n, hsp⟩ := resolveImm8Const_spec him
  obtain ⟨iv, hiv⟩ := ho
  have himmE := hfin.2.2.2.2.2; unfold ImmEnvAt at himmE; rw [hpi] at himmE; dsimp only at himmE
  exact k n hsp.1 hsp.2.1 hsp.2.2.1 (by rw [hiv.1, hiv.2, himmE.1, hsp.2.2.2])

private theorem ops3_cps {form : XedForm} {env : FieldEnv} {r0 r1 r2 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1, r2]) {P : Prop}
    (k : ∀ o0 o1 o2, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1, o2] →
      RoleOpMatches env r0 o0 → RoleOpMatches env r1 o1 → RoleOpMatches env r2 o2 → P) : P := by
  obtain ⟨o0, o1, o2, h⟩ := nonSuppOps_3 (env := env) hc
  exact k o0 o1 o2 h.1 h.2.1 h.2.2.1 h.2.2.2

private theorem ops4_cps {form : XedForm} {env : FieldEnv} {r0 r1 r2 r3 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1, r2, r3]) {P : Prop}
    (k : ∀ o0 o1 o2 o3,
      (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1, o2, o3] →
      RoleOpMatches env r0 o0 → RoleOpMatches env r1 o1 →
      RoleOpMatches env r2 o2 → RoleOpMatches env r3 o3 → P) : P := by
  obtain ⟨o0, o1, o2, o3, h⟩ := nonSuppOps_4 (env := env) hc
  exact k o0 o1 o2 o3 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

private theorem ops5_cps {form : XedForm} {env : FieldEnv} {r0 r1 r2 r3 r4 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1, r2, r3, r4]) {P : Prop}
    (k : ∀ o0 o1 o2 o3 o4,
      (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1, o2, o3, o4] →
      RoleOpMatches env r0 o0 → RoleOpMatches env r1 o1 → RoleOpMatches env r2 o2 →
      RoleOpMatches env r3 o3 → RoleOpMatches env r4 o4 → P) : P := by
  obtain ⟨o0, o1, o2, o3, o4, h⟩ := nonSuppOps_5 (env := env) hc
  exact k o0 o1 o2 o3 o4 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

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

private theorem hasFormSpec_evex_of_inChunk {d : XedFormDesc}
    (h : hasFormInChunks [ruleChunkVecEvex] d = true) : hasFormSpec d = true :=
  hasFormSpec_of_chunks [ruleChunkVecEvex] (fun _ hc => by
    cases List.mem_singleton.mp hc
    unfold ruleChunksList; repeat first | exact List.Mem.head _ | apply List.Mem.tail) h

private theorem evexDescs_unpacked :
    (∀ u : Bool, ∀ k ∈ [0, 1, 2], hasFormInChunks [ruleChunkVecEvex] (evexMoveDesc u k) = true) ∧
    (∀ k ∈ [0, 1, 2, 3, 4, 5], ∀ r : Bool,
      hasFormInChunks [ruleChunkVecEvex] (evexPd3Desc k r) = true) ∧
    (∀ r : Bool, hasFormInChunks [ruleChunkVecEvex] (evexTernlogDDesc r) = true) ∧
    (∀ l : Bool, hasFormInChunks [ruleChunkVecEvex] (evexShiftQDesc l) = true) ∧
    (∀ r : Bool, hasFormInChunks [ruleChunkVecEvex] (evexBroadcastSdDesc r) = true) ∧
    (∀ r : Bool, hasFormInChunks [ruleChunkVecEvex] (evexInsert64x4Desc r) = true) ∧
    (∀ r : Bool, hasFormInChunks [ruleChunkVecEvex] (evexExtract64x4Desc r) = true) := by
  have h := evexDescs_ok
  simp only [Bool.and_eq_true, List.all_eq_true, ball_false_true] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## 3. Length Invariance & RIP-Zero Progress -/

theorem encodeEvexMove_len_eq (ic : String) (w : Bool) (pp : BitVec 2) (opL opS : UInt8)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W512} {p1 p2 : EncPacket}
    (h1 : encodeEvexMove ic w pp opL opS rr1 d s = .ok p1)
    (h2 : encodeEvexMove ic w pp opL opS rr2 d s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexMove at h1 h2
  rcases d with ⟨dr⟩ | a <;> rcases s with ⟨sr⟩ | b
  · cases dr; cases sr; dsimp only at h1 h2
    refine xmm_ok_cps h1 fun _ hd1 h1' => xmm_ok_cps h1' fun _ hs1 h1'' => ?_
    rw [hd1, hs1] at h2; cases Except.ok.inj h1''; cases Except.ok.inj h2; rfl
  · cases dr; dsimp only at h1 h2; refine xmm_ok_cps h1 fun _ hd1 h1' => ?_; rw [hd1] at h2
    exact withRipEst_ok_len_inv (evex_mem_body_len_eq ic 64 1#3 w 0#4 pp opL _ b .none) h1' h2
  · cases sr; dsimp only at h1 h2; refine xmm_ok_cps h1 fun _ hs1 h1' => ?_; rw [hs1] at h2
    exact withRipEst_ok_len_inv (evex_mem_body_len_eq ic 64 1#3 w 0#4 pp opS _ a .none) h1' h2
  · cases h1

theorem encodeEvexPd3_len_eq (ic : String) (map : BitVec 3) (w : Bool) (opc : UInt8)
    {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W512} {p1 p2 : EncPacket}
    (h1 : encodeEvexPd3 ic map w opc rr1 rd r1 s2 = .ok p1)
    (h2 : encodeEvexPd3 ic map w opc rr2 rd r1 s2 = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexPd3 at h1 h2
  refine xmm_ok_cps h1 fun _ hd1 h1' => xmm_ok_cps h1' fun _ hn1 h1'' => ?_
  rw [hd1, hn1] at h2
  rcases s2 with ⟨sr⟩ | a
  · cases sr; dsimp only at h1'' h2; refine xmm_ok_cps h1'' fun _ hs1 h1''' => ?_
    rw [hs1] at h2; cases Except.ok.inj h1'''; cases Except.ok.inj h2; rfl
  · exact withRipEst_ok_len_inv (evex_mem_body_len_eq ic 64 map w (encReg64 _) 1#2 opc _ a .none)
      h1'' h2

theorem encodeEvexTernlogD_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d s2 s3 : AvxRegOrMem .W512} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeEvexTernlogD rr1 d s2 s3 imm = .ok p1)
    (h2 : encodeEvexTernlogD rr2 d s2 s3 imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexTernlogD at h1 h2
  rcases d with ⟨dr⟩ | _ <;> try (cases h1; done)
  cases dr
  rcases s2 with ⟨s2r⟩ | _ <;> try (cases h1; done)
  cases s2r
  dsimp only at h1 h2
  refine xmm_ok_cps h1 fun _ hd1 h1' => xmm_ok_cps h1' fun _ hn1 h1'' =>
    bind_ok_cps h1'' fun _ him1 h1''' => ?_
  rw [hd1, hn1] at h2; simp only [bind, Except.bind, him1] at h2
  rcases s3 with ⟨s3r⟩ | a
  · cases s3r; dsimp only at h1''' h2; refine xmm_ok_cps h1''' fun _ hs1 h1'''' => ?_
    rw [hs1] at h2; cases Except.ok.inj h1''''; cases Except.ok.inj h2; rfl
  · exact withRipEst_ok_len_inv
      (evex_mem_body_len_eq "VPTERNLOGD" 64 3#3 false (encReg64 _) 1#2 0x25 _ a (.u8 _)) h1''' h2

theorem encodeEvexBroadcastSd_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p1 p2 : EncPacket}
    (h1 : encodeEvexBroadcastSd rr1 rd s = .ok p1)
    (h2 : encodeEvexBroadcastSd rr2 rd s = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexBroadcastSd at h1 h2
  refine xmm_ok_cps h1 fun _ hd1 h1' => ?_; rw [hd1] at h2
  rcases s with ⟨sr⟩ | a
  · cases sr; dsimp only at h1' h2; refine xmm_ok_cps h1' fun _ hs1 h1'' => ?_
    rw [hs1] at h2; cases Except.ok.inj h1''; cases Except.ok.inj h2; rfl
  · exact withRipEst_ok_len_inv
      (evex_mem_body_len_eq "VBROADCASTSD" 8 2#3 true 0#4 1#2 0x19 _ a .none) h1' h2

theorem encodeEvexInsert64x4_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W256} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeEvexInsert64x4 rr1 rd r1 s2 imm = .ok p1)
    (h2 : encodeEvexInsert64x4 rr2 rd r1 s2 imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexInsert64x4 at h1 h2
  refine xmm_ok_cps h1 fun _ hd1 h1' => xmm_ok_cps h1' fun _ hn1 h1'' =>
    bind_ok_cps h1'' fun _ him1 h1''' => ?_
  rw [hd1, hn1] at h2; simp only [bind, Except.bind, him1] at h2
  rcases s2 with ⟨sr⟩ | a
  · cases sr; dsimp only at h1''' h2; refine xmm_ok_cps h1''' fun _ hs1 h1'''' => ?_
    rw [hs1] at h2; cases Except.ok.inj h1''''; cases Except.ok.inj h2; rfl
  · exact withRipEst_ok_len_inv
      (evex_mem_body_len_eq "VINSERTF64X4" 32 3#3 true (encReg64 _) 1#2 0x1A _ a (.u8 _)) h1''' h2

theorem encodeEvexExtract64x4_len_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W256} {rs : RegMm} {imm : ConstExpr} {p1 p2 : EncPacket}
    (h1 : encodeEvexExtract64x4 rr1 d rs imm = .ok p1)
    (h2 : encodeEvexExtract64x4 rr2 d rs imm = .ok p2) :
    (encodePacket p1).length = (encodePacket p2).length := by
  unfold encodeEvexExtract64x4 at h1 h2
  refine xmm_ok_cps h1 fun _ hs1 h1' => bind_ok_cps h1' fun _ him1 h1'' => ?_
  rw [hs1] at h2; simp only [bind, Except.bind, him1] at h2
  rcases d with ⟨dr⟩ | a
  · cases dr; dsimp only at h1'' h2; refine xmm_ok_cps h1'' fun _ hd1 h1''' => ?_
    rw [hd1] at h2; cases Except.ok.inj h1'''; cases Except.ok.inj h2; rfl
  · exact withRipEst_ok_len_inv
      (evex_mem_body_len_eq "VEXTRACTF64X4" 32 3#3 true 0#4 1#2 0x1B _ a (.u8 _)) h1'' h2

theorem encodeEvexMove_ok_zero (ic : String) (w : Bool) (pp : BitVec 2) (opL opS : UInt8)
    {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d s : AvxRegOrMem .W512} {p : EncPacket}
    (h : encodeEvexMove ic w pp opL opS rr d s = .ok p) :
    ∃ p0, encodeEvexMove ic w pp opL opS (fun _ _ => .ok 0#32) d s = .ok p0 := by
  unfold encodeEvexMove at h ⊢
  rcases d with ⟨dr⟩ | _ <;> rcases s with ⟨sr⟩ | _
  · cases dr; cases sr; exact ⟨p, h⟩
  · cases dr; dsimp only at h ⊢
    refine xmm_ok_cps h fun _ hd h' => ?_; rw [hd]; exact withRipEst_ok_zero h'
  · cases sr; dsimp only at h ⊢
    refine xmm_ok_cps h fun _ hs h' => ?_; rw [hs]; exact withRipEst_ok_zero h'
  · cases h

theorem encodeEvexPd3_ok_zero (ic : String) (map : BitVec 3) (w : Bool) (opc : UInt8)
    {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W512} {p : EncPacket}
    (h : encodeEvexPd3 ic map w opc rr rd r1 s2 = .ok p) :
    ∃ p0, encodeEvexPd3 ic map w opc (fun _ _ => .ok 0#32) rd r1 s2 = .ok p0 := by
  unfold encodeEvexPd3 at h ⊢
  refine xmm_ok_cps h fun _ hd h' => xmm_ok_cps h' fun _ hn h'' => ?_; rw [hd, hn]
  rcases s2 with ⟨sr⟩ | _
  · cases sr; exact ⟨p, h''⟩
  · exact withRipEst_ok_zero h''

theorem encodeEvexTernlogD_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d s2 s3 : AvxRegOrMem .W512} {imm : ConstExpr} {p : EncPacket}
    (h : encodeEvexTernlogD rr d s2 s3 imm = .ok p) :
    ∃ p0, encodeEvexTernlogD (fun _ _ => .ok 0#32) d s2 s3 imm = .ok p0 := by
  unfold encodeEvexTernlogD at h ⊢
  rcases d with ⟨dr⟩ | _ <;> try (cases h; done)
  cases dr
  rcases s2 with ⟨s2r⟩ | _ <;> try (cases h; done)
  cases s2r
  dsimp only at h ⊢
  refine xmm_ok_cps h fun _ hd h' => xmm_ok_cps h' fun _ hn h'' =>
    bind_ok_cps h'' fun _ him h''' => ?_
  rw [hd, hn]; simp only [bind, Except.bind, him]
  rcases s3 with ⟨s3r⟩ | _
  · cases s3r; exact ⟨p, h'''⟩
  · exact withRipEst_ok_zero h'''

theorem encodeEvexBroadcastSd_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd : RegMm} {s : AvxRegOrMem .W128} {p : EncPacket}
    (h : encodeEvexBroadcastSd rr rd s = .ok p) :
    ∃ p0, encodeEvexBroadcastSd (fun _ _ => .ok 0#32) rd s = .ok p0 := by
  unfold encodeEvexBroadcastSd at h ⊢
  refine xmm_ok_cps h fun _ hd h' => ?_; rw [hd]
  rcases s with ⟨sr⟩ | _
  · cases sr; exact ⟨p, h'⟩
  · exact withRipEst_ok_zero h'

theorem encodeEvexInsert64x4_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W256} {imm : ConstExpr} {p : EncPacket}
    (h : encodeEvexInsert64x4 rr rd r1 s2 imm = .ok p) :
    ∃ p0, encodeEvexInsert64x4 (fun _ _ => .ok 0#32) rd r1 s2 imm = .ok p0 := by
  unfold encodeEvexInsert64x4 at h ⊢
  refine xmm_ok_cps h fun _ hd h' => xmm_ok_cps h' fun _ hn h'' =>
    bind_ok_cps h'' fun _ him h''' => ?_
  rw [hd, hn]; simp only [bind, Except.bind, him]
  rcases s2 with ⟨sr⟩ | _
  · cases sr; exact ⟨p, h'''⟩
  · exact withRipEst_ok_zero h'''

theorem encodeEvexExtract64x4_ok_zero {rr : Nat → ConstExpr → Except String (BitVec 32)}
    {d : AvxDst .W256} {rs : RegMm} {imm : ConstExpr} {p : EncPacket}
    (h : encodeEvexExtract64x4 rr d rs imm = .ok p) :
    ∃ p0, encodeEvexExtract64x4 (fun _ _ => .ok 0#32) d rs imm = .ok p0 := by
  unfold encodeEvexExtract64x4 at h ⊢
  refine xmm_ok_cps h fun _ hs h' => bind_ok_cps h' fun _ him h'' => ?_
  rw [hs]; simp only [bind, Except.bind, him]
  rcases d with ⟨dr⟩ | _
  · cases dr; exact ⟨p, h''⟩
  · exact withRipEst_ok_zero h''

/-! ## 4. Per-Emitter `XedKrakenDecodeRel` Soundness Proofs -/

private theorem packetMatchesDesc_evexMove (isUpd : Bool) (kind : Nat)
    {p : EncPacket} {r x b : Bool} {rm : Rm} {reg3 : BitVec 3}
    (hsp : p = EncPacket.mk (if isUpd then "VMOVUPD" else "VMOVDQU32")
      (mkEvex512Spine r x b 1#3 isUpd 0#4 (if isUpd then 1#2 else 2#2))
      [if isUpd then (if kind == 2 then 0x11 else 0x10) else (if kind == 2 then 0x7F else 0x6F)]
      none (some (reg3, rm)) .none)
    (hkind : (kind = 0 ∧ ∃ r0, rm = .reg r0) ∨ ((kind = 1 ∨ kind = 2) ∧ ∃ ma, rm = .mem ma)) :
    PacketMatchesDesc p false false (evexMoveDesc isUpd kind) = true := by
  have hmod : (match p.modrm? with
    | none => (evexMoveDesc isUpd kind).key.modIs3?.isNone &&
        (evexMoveDesc isUpd kind).key.regFixed?.isNone
    | some (reg3, .reg _) => (evexMoveDesc isUpd kind).key.modIs3? == some true &&
        (evexMoveDesc isUpd kind).key.regFixed?.all (· == reg3.toNat)
    | some (reg3, .mem _) => (evexMoveDesc isUpd kind).key.modIs3? == some false &&
        (evexMoveDesc isUpd kind).key.regFixed?.all (· == reg3.toNat)) = true := by
    rw [hsp]; rcases hkind with ⟨rfl, r0, rfl⟩ | ⟨hk, ma, rfl⟩
    · rfl
    · rcases hk with rfl | rfl <;> rfl
  refine packetMatchesDesc_evex (p := p) (by rw [hsp]) (by rw [hsp]; rfl) (by rw [hsp]; rfl) rfl
    (by rcases hkind with ⟨rfl, _⟩ | ⟨rfl | rfl, _⟩ <;> rfl) rfl rfl rfl
    (by cases isUpd <;> rfl) (by cases isUpd <;> rfl) (Or.inr rfl) ⟨rfl, rfl⟩
    (by rw [hsp]; rfl) hmod (Or.inl ⟨by rw [hsp], rfl⟩)

private theorem mk_evexMove_rel (isUpd : Bool) {d s : AvxRegOrMem .W512} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} {tail : List UInt8} {Q : Prop}
    (x : XedDecodedInst) (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x)
    (hlen : x.len = (encodePacket p).length)
    (hhead : x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0)
    (hic : x.iclass = if isUpd then "VMOVUPD" else "VMOVDQU32") (hosz : x.env.get "OSZ" = 0)
    (hnm : Q)
    (o0 oMask o1 : XedDecOp) (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1])
    (hmsk : xedEvexUnmasked x oMask)
    (h0 : xedAvxRmMatches "zd" d o0 pc (encodePacket p).length labels)
    (h1 : xedAvxRmMatches "zd" s o1 pc (encodePacket p).length labels) :
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.iclass = (if isUpd then "VMOVUPD" else "VMOVDQU32") ∧
      x.env.get "OSZ" = 0 ∧ Q ∧
      ∃ o0 oMask o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1] ∧
        xedEvexUnmasked x oMask ∧
        xedAvxRmMatches "zd" d o0 pc (encodePacket p).length labels ∧
        xedAvxRmMatches "zd" s o1 pc (encodePacket p).length labels :=
  ⟨x, hxd, hlen, hhead.1, hhead.2.1, hhead.2.2.1, hhead.2.2.2, hic, hosz, hnm,
    o0, oMask, o1, hops, hmsk, h0, h1⟩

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
  rcases d with ⟨dr⟩ | a <;> rcases s with ⟨sr⟩ | b
  · cases dr; cases sr; rename_i rd rs; dsimp only at h
    refine xmm_ok_cps h fun r64d hd h' => xmm_ok_cps h' fun r64s hs h'' => ?_
    have hpkt := (Except.ok.inj h'').symm
    refine evex_decode_reg_cps tail hpkt (by decide) (by decide)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.1 isUpd 0 (by decide)))
      (packetMatchesDesc_evexMove isUpd 0 hpkt (Or.inl ⟨rfl, _, rfl⟩))
      fun form env₂ hxd _ hroles hhead hosz hmsk hR _ hB =>
        ops3_cps hroles fun o0 oMask o1 hops ho0 hoM ho1 =>
          mk_evexMove_rel isUpd _ hxd rfl hhead rfl hosz trivial o0 oMask o1 hops
            (hmsk oMask hoM _ rfl) (hR rd r64d hd rfl rfl o0 ho0) ((hB rs hs rfl).1 o1 ho1)
  · cases dr; rename_i rd; dsimp only at h
    refine xmm_ok_cps h fun r64d hd h' => ?_
    refine evex_decode_mem_cps tail "zd" h' hrip (by decide) (by decide)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.1 isUpd 1 (by decide)))
      (fun ma hp => packetMatchesDesc_evexMove isUpd 1 hp (Or.inr ⟨Or.inl rfl, ma, rfl⟩))
      rfl (by cases isUpd <;> decide) (by cases isUpd <;> decide)
      fun form env₂ hxd _ _ hroles hhead hosz hmsk hR _ hMem =>
        ops3_cps hroles fun o0 oMask o1 hops ho0 hoM ho1 =>
          mk_evexMove_rel isUpd _ hxd rfl hhead rfl hosz trivial o0 oMask o1 hops
            (hmsk oMask hoM _ rfl) (hR rd hd o0 ho0) (hMem o1 ho1 (by rw [hops]; simp))
  · cases sr; rename_i rs; dsimp only at h
    refine xmm_ok_cps h fun r64s hs h' => ?_
    refine evex_decode_mem_cps tail "zd" h' hrip (by decide) (by decide)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.1 isUpd 2 (by decide)))
      (fun ma hp => packetMatchesDesc_evexMove isUpd 2 hp (Or.inr ⟨Or.inr rfl, ma, rfl⟩))
      rfl (by cases isUpd <;> decide) (by cases isUpd <;> decide)
      fun form env₂ hxd _ _ hroles hhead hosz hmsk hR _ hMem =>
        ops3_cps hroles fun o0 oMask o1 hops ho0 hoM ho1 =>
          mk_evexMove_rel isUpd _ hxd rfl hhead rfl hosz trivial o0 oMask o1 hops
            (hmsk oMask hoM _ rfl) (hMem o0 ho0 (by rw [hops]; simp)) (hR rs hs o1 ho1)
  · cases h

private theorem packetMatchesDesc_evexPd3 {k : Nat} (hk : k ∈ [0, 1, 2, 3, 4, 5]) (isReg : Bool)
    {p : EncPacket} {r x b : Bool} {vvvv : BitVec 4} {rm : Rm} {reg3 : BitVec 3}
    (hp : p = EncPacket.mk (evexPd3Info k).1
      (mkEvex512Spine r x b (evexPd3Info k).2.1 (evexPd3Info k).2.2.1 vvvv 1#2)
      [(evexPd3Info k).2.2.2] none (some (reg3, rm)) .none)
    (hrm : (isReg = true ∧ ∃ r0, rm = .reg r0) ∨ (isReg = false ∧ ∃ ma, rm = .mem ma)) :
    PacketMatchesDesc p false false (evexPd3Desc k isReg) = true := by
  have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; exact hk
  have hmod : (match p.modrm? with
    | none => (evexPd3Desc k isReg).key.modIs3?.isNone &&
        (evexPd3Desc k isReg).key.regFixed?.isNone
    | some (reg3, .reg _) => (evexPd3Desc k isReg).key.modIs3? == some true &&
        (evexPd3Desc k isReg).key.regFixed?.all (· == reg3.toNat)
    | some (reg3, .mem _) => (evexPd3Desc k isReg).key.modIs3? == some false &&
        (evexPd3Desc k isReg).key.regFixed?.all (· == reg3.toNat)) = true := by
    rw [hp]; rcases hrm with ⟨rfl, r0, rfl⟩ | ⟨rfl, ma, rfl⟩ <;> rfl
  refine packetMatchesDesc_evex (p := p) (by rw [hp]; rfl) (by rw [hp]; rfl) (by rw [hp]; rfl) rfl
    (by cases isReg <;> rfl) rfl rfl rfl
    (by rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) rfl
    (Or.inl rfl) ⟨rfl, rfl⟩ (by rw [hp]; rfl) hmod (Or.inl ⟨by rw [hp], rfl⟩)

private theorem mk_evexPd3_rel (k : Nat) {rd r1 : RegMm} {s2 : AvxRegOrMem .W512} {p : EncPacket}
    {pc : Int64} {labels : Kraken.Label → Int64} {tail : List UInt8}
    (x : XedDecodedInst) (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x)
    (hlen : x.len = (encodePacket p).length)
    (hhead : x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0)
    (hic : x.iclass = (evexPd3Info k).1) (hosz : x.env.get "OSZ" = 0)
    (o0 oMask o1 o2 : XedDecOp)
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2])
    (hmsk : xedEvexUnmasked x oMask)
    (h0 : ∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm)
    (h1 : ∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches r1 nm)
    (h2 : xedAvxRmMatches "vv" s2 o2 pc (encodePacket p).length labels) :
    ∃ x : XedDecodedInst,
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x ∧
      x.len = (encodePacket p).length ∧
      x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧ x.env.get "LOCK" = 0 ∧
      x.env.get "REP" = 0 ∧ x.iclass = (evexPd3Info k).1 ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 oMask o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2] ∧
        xedEvexUnmasked x oMask ∧
        (∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches r1 nm) ∧
        xedAvxRmMatches "vv" s2 o2 pc (encodePacket p).length labels :=
  ⟨x, hxd, hlen, hhead.1, hhead.2.1, hhead.2.2.1, hhead.2.2.2, hic, hosz,
    o0, oMask, o1, o2, hops, hmsk, h0, h1, h2⟩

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
  refine xmm_ok_cps h fun r64d hd h' => xmm_ok_cps h' fun r64n hn h'' => ?_
  rcases s2 with ⟨sr⟩ | a
  · cases sr; rename_i r2; dsimp only at h''
    refine xmm_ok_cps h'' fun r64s hs h''' => ?_
    have hpkt := (Except.ok.inj h''').symm
    refine evex_decode_reg_cps tail hpkt hmapLt (by decide)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.1 k hk true))
      (packetMatchesDesc_evexPd3 hk true hpkt (Or.inl ⟨rfl, _, rfl⟩))
      fun form env₂ hxd _ hroles hhead hosz hmsk hR hN hB =>
        ops4_cps hroles fun o0 oMask o1 o2 hops ho0 hoM ho1 ho2 =>
          mk_evexPd3_rel k _ hxd rfl hhead rfl hosz o0 oMask o1 o2 hops (hmsk oMask hoM _ rfl)
            (hR rd r64d hd rfl rfl o0 ho0) (hN r1 r64n hn rfl o1 ho1) ((hB r2 hs rfl).1 o2 ho2)
  · refine evex_decode_mem_cps tail "vv" h'' hrip hmapLt (by decide)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.1 k hk false))
      (fun ma hp => packetMatchesDesc_evexPd3 hk false hp (Or.inr ⟨rfl, ma, rfl⟩))
      rfl (by rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      fun form env₂ hxd _ _ hroles hhead hosz hmsk hR hN hMem =>
        ops4_cps hroles fun o0 oMask o1 o2 hops ho0 hoM ho1 ho2 =>
          mk_evexPd3_rel k _ hxd rfl hhead rfl hosz o0 oMask o1 o2 hops (hmsk oMask hoM _ rfl)
            (hR rd hd o0 ho0) (hN r1 r64n hn rfl o1 ho1) (hMem o2 ho2 (by rw [hops]; simp))

private theorem mk_ternlogD_rel {p : EncPacket} {tail : List UInt8}
    {rd r2 : RegMm} {s3 : AvxRegOrMem .W512} {imm : ConstExpr}
    {pc : Int64} {labels : Kraken.Label → Int64}
    (x : XedDecodedInst) (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x)
    (hlen : x.len = (encodePacket p).length)
    (hhead : x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0)
    (hic : x.iclass = "VPTERNLOGD") (hosz : x.env.get "OSZ" = 0)
    (o0 oMask o1 o2 o3 : XedDecOp) (n : Int)
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2, o3])
    (hmsk : xedEvexUnmasked x oMask)
    (h0 : ∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm)
    (h1 : ∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches r2 nm)
    (h2 : xedAvxRmMatches "vv" s3 o2 pc (encodePacket p).length labels)
    (hev : evalConstInt imm = .ok n) (hlo : 0 ≤ n) (hhi : n < 256) (himm : o3.imm? = some n.toNat) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vpternlog .W32 (.avx (.zmm rd)) (.avx (.zmm r2)) s3 imm)) pc labels :=
  ⟨x, hxd, hlen, hhead, hic, hosz, o0, oMask, o1, o2, o3, n, hops, hmsk, h0, h1, h2,
    hev, hlo, hhi, himm⟩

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
      (.avx .W64 .W512 (.vpternlog .W32 d s2 s3 imm)) pc labels := by
  unfold encodeEvexTernlogD at h
  rcases d with ⟨dr⟩ | _ <;> try (cases h; done)
  cases dr; rename_i rd
  rcases s2 with ⟨s2r⟩ | _ <;> try (cases h; done)
  cases s2r; rename_i r2
  dsimp only at h
  refine xmm_ok_cps h fun r64d hd h' => xmm_ok_cps h' fun r64n hn h'' =>
    bind_ok_cps h'' fun imm8 him h''' => ?_
  rcases s3 with ⟨s3r⟩ | a
  · cases s3r; rename_i r3; dsimp only at h'''
    refine xmm_ok_cps h''' fun r64s hs h4 => ?_
    have hpkt := (Except.ok.inj h4).symm
    have hmat : PacketMatchesDesc p false false (evexTernlogDDesc true) = true :=
      packetMatchesDesc_evex (by rw [hpkt]) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
        rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩ (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        (Or.inr ⟨imm8, by rw [hpkt], rfl⟩)
    refine evex_decode_reg_cps tail hpkt (by decide) (Nat.le_refl 1)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.1 true)) hmat
      fun form env₂ hxd hfin hroles hhead hosz hmsk hR hN hB =>
        ops5_cps hroles fun o0 oMask o1 o2 o3 hops ho0 hoM ho1 ho2 ho3 =>
          evex_imm8_cps hfin (by rw [hpkt]) ho3 him fun n hev h0 h256 himmEq =>
            mk_ternlogD_rel _ hxd rfl hhead rfl hosz o0 oMask o1 o2 o3 n hops
              (hmsk oMask hoM _ rfl) (hR rd r64d hd rfl rfl o0 ho0) (hN r2 r64n hn rfl o1 ho1)
              ((hB r3 hs rfl).1 o2 ho2) hev h0 h256 himmEq
  · refine evex_decode_mem_cps tail "vv" h''' hrip (by decide) (Nat.le_refl 1)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.1 false))
      (fun ma hp => packetMatchesDesc_evex (by rw [hp]) (by rw [hp]; rfl) (by rw [hp]; rfl) rfl
        rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩ (by rw [hp]; rfl) (by rw [hp]; rfl)
        (Or.inr ⟨imm8, by rw [hp], rfl⟩))
      rfl (by decide) (by decide)
      fun form env₂ hxd hfin hpi hroles hhead hosz hmsk hR hN hMem =>
        ops5_cps hroles fun o0 oMask o1 o2 o3 hops ho0 hoM ho1 ho2 ho3 =>
          evex_imm8_cps hfin hpi ho3 him fun n hev h0 h256 himmEq =>
            mk_ternlogD_rel _ hxd rfl hhead rfl hosz o0 oMask o1 o2 o3 n hops
              (hmsk oMask hoM _ rfl) (hR rd hd o0 ho0) (hN r2 r64n hn rfl o1 ho1)
              (hMem o2 ho2 (by rw [hops]; simp)) hev h0 h256 himmEq

private theorem mk_shiftQ_rel (isLeft : Bool) {p : EncPacket} {tail : List UInt8}
    {rd rs : RegMm} {imm : ConstExpr} {pc : Int64} {labels : Kraken.Label → Int64}
    (x : XedDecodedInst) (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x)
    (hlen : x.len = (encodePacket p).length)
    (hhead : x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0)
    (hic : x.iclass = if isLeft then "VPSLLQ" else "VPSRLQ") (hosz : x.env.get "OSZ" = 0)
    (o0 oMask o1 o2 : XedDecOp) (n : Int)
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2])
    (hmsk : xedEvexUnmasked x oMask)
    (h0 : ∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm)
    (h1 : ∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches rs nm)
    (hev : evalConstInt imm = .ok n) (hlo : 0 ≤ n) (hhi : n < 256) (himm : o2.imm? = some n.toNat) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (if isLeft then .vpsll .W64 (.avx (.zmm rd)) (.avx (.zmm rs)) (.imm8 imm)
        else .vpsrl .W64 (.avx (.zmm rd)) (.avx (.zmm rs)) (.imm8 imm))) pc labels := by
  cases isLeft <;>
    exact ⟨x, hxd, hlen, hhead, hic, hosz, o0, oMask, o1, o2, n, hops, hmsk, h0, h1,
      hev, hlo, hhi, himm⟩

theorem encodeEvexShiftQ_sound (isLeft : Bool) {rd rs : RegMm} {imm : ConstExpr}
    {p : EncPacket} {pc : Int64} {labels : Kraken.Label → Int64} (tail : List UInt8 := [])
    (h : encodeEvexShiftQ (if isLeft then "VPSLLQ" else "VPSRLQ")
      (if isLeft then 6#3 else 2#3) rd rs imm = .ok p) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (if isLeft then .vpsll .W64 (.avx (.zmm rd)) (.avx (.zmm rs)) (.imm8 imm)
        else .vpsrl .W64 (.avx (.zmm rd)) (.avx (.zmm rs)) (.imm8 imm))) pc labels := by
  unfold encodeEvexShiftQ at h
  refine xmm_ok_cps h fun r64d hd h' => xmm_ok_cps h' fun r64s hs h'' =>
    bind_ok_cps h'' fun imm8 him h''' => ?_
  have hpkt := (Except.ok.inj h''').symm
  have hmat : PacketMatchesDesc p false false (evexShiftQDesc isLeft) = true :=
    packetMatchesDesc_evex (by rw [hpkt]) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl rfl
      rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩ (by rw [hpkt]; rfl)
      (by rw [hpkt]; cases isLeft <;> rfl) (Or.inr ⟨imm8, by rw [hpkt], rfl⟩)
  refine evex_decode_reg_cps tail hpkt (by decide) (Nat.le_refl 1)
    (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.2.1 isLeft)) hmat
    fun form env₂ hxd hfin hroles hhead hosz hmsk _ hN hB =>
      ops4_cps hroles fun o0 oMask o1 o2 hops ho0 hoM ho1 ho2 =>
        evex_imm8_cps hfin (by rw [hpkt]) ho2 him fun n hev h0 h256 himmEq =>
          mk_shiftQ_rel isLeft _ hxd rfl hhead rfl hosz o0 oMask o1 o2 n hops
            (hmsk oMask hoM _ rfl) (hN rd r64d hd rfl o0 ho0) ((hB rs hs rfl).1 o1 ho1)
            hev h0 h256 himmEq

private theorem mk_broadcastSd_rel {p : EncPacket} {tail : List UInt8}
    {rd : RegMm} {s : AvxRegOrMem .W128} {pc : Int64} {labels : Kraken.Label → Int64}
    (x : XedDecodedInst) (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x)
    (hlen : x.len = (encodePacket p).length)
    (hhead : x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0)
    (hic : x.iclass = "VBROADCASTSD") (hosz : x.env.get "OSZ" = 0)
    (o0 oMask o1 : XedDecOp) (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1])
    (hmsk : xedEvexUnmasked x oMask)
    (h0 : ∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm)
    (h1 : xedAvxRmMatches "q" s o1 pc (encodePacket p).length labels) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vbroadcastsd (.zmm rd) s)) pc labels :=
  ⟨x, hxd, hlen, hhead, hic, hosz, o0, oMask, o1, hops, hmsk, h0, h1⟩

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
  refine xmm_ok_cps h fun r64d hd h' => ?_
  rcases s with ⟨sr⟩ | a
  · cases sr; rename_i rs; dsimp only at h'
    refine xmm_ok_cps h' fun r64s hs h'' => ?_
    have hpkt := (Except.ok.inj h'').symm
    have hmat : PacketMatchesDesc p false false (evexBroadcastSdDesc true) = true :=
      packetMatchesDesc_evex (by rw [hpkt]) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
        rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩ (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        (Or.inl ⟨by rw [hpkt], rfl⟩)
    refine evex_decode_reg_cps tail hpkt (by decide) (by decide)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.2.2.1 true)) hmat
      fun form env₂ hxd _ hroles hhead hosz hmsk hR _ hB =>
        ops3_cps hroles fun o0 oMask o1 hops ho0 hoM ho1 =>
          mk_broadcastSd_rel _ hxd rfl hhead rfl hosz o0 oMask o1 hops (hmsk oMask hoM _ rfl)
            (hR rd r64d hd rfl rfl o0 ho0) ((hB rs hs rfl).2.2 o1 ho1)
  · refine evex_decode_mem_cps tail "q" h' hrip (by decide) (by decide)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.2.2.1 false))
      (fun ma hp => packetMatchesDesc_evex (by rw [hp]) (by rw [hp]; rfl) (by rw [hp]; rfl) rfl
        rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩ (by rw [hp]; rfl) (by rw [hp]; rfl)
        (Or.inl ⟨by rw [hp], rfl⟩))
      rfl (by decide) (by decide)
      fun form env₂ hxd _ _ hroles hhead hosz hmsk hR _ hMem =>
        ops3_cps hroles fun o0 oMask o1 hops ho0 hoM ho1 =>
          mk_broadcastSd_rel _ hxd rfl hhead rfl hosz o0 oMask o1 hops (hmsk oMask hoM _ rfl)
            (hR rd hd o0 ho0) (hMem o1 ho1 (by rw [hops]; simp))

private theorem mk_insert64x4_rel {p : EncPacket} {tail : List UInt8}
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W256} {imm : ConstExpr}
    {pc : Int64} {labels : Kraken.Label → Int64}
    (x : XedDecodedInst) (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x)
    (hlen : x.len = (encodePacket p).length)
    (hhead : x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0)
    (hic : x.iclass = "VINSERTF64X4") (hosz : x.env.get "OSZ" = 0)
    (o0 oMask o1 o2 o3 : XedDecOp) (n : Int)
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2, o3])
    (hmsk : xedEvexUnmasked x oMask)
    (h0 : ∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches rd nm)
    (h1 : ∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches r1 nm)
    (h2 : xedAvxRmMatches "qq" s2 o2 pc (encodePacket p).length labels)
    (hev : evalConstInt imm = .ok n) (hlo : 0 ≤ n) (hhi : n < 256) (himm : o3.imm? = some n.toNat) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vinsertf64x4 (.zmm rd) (.zmm r1) s2 imm)) pc labels :=
  ⟨x, hxd, hlen, hhead, hic, hosz, o0, oMask, o1, o2, o3, n, hops, hmsk, h0, h1, h2,
    hev, hlo, hhi, himm⟩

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
  refine xmm_ok_cps h fun r64d hd h' => xmm_ok_cps h' fun r64n hn h'' =>
    bind_ok_cps h'' fun imm8 him h''' => ?_
  rcases s2 with ⟨sr⟩ | a
  · cases sr; rename_i rs; dsimp only at h'''
    refine xmm_ok_cps h''' fun r64s hs h4 => ?_
    have hpkt := (Except.ok.inj h4).symm
    have hmat : PacketMatchesDesc p false false (evexInsert64x4Desc true) = true :=
      packetMatchesDesc_evex (by rw [hpkt]) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
        rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩ (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        (Or.inr ⟨imm8, by rw [hpkt], rfl⟩)
    refine evex_decode_reg_cps tail hpkt (by decide) (Nat.le_refl 1)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.2.2.2.1 true)) hmat
      fun form env₂ hxd hfin hroles hhead hosz hmsk hR hN hB =>
        ops5_cps hroles fun o0 oMask o1 o2 o3 hops ho0 hoM ho1 ho2 ho3 =>
          evex_imm8_cps hfin (by rw [hpkt]) ho3 him fun n hev h0 h256 himmEq =>
            mk_insert64x4_rel _ hxd rfl hhead rfl hosz o0 oMask o1 o2 o3 n hops
              (hmsk oMask hoM _ rfl) (hR rd r64d hd rfl rfl o0 ho0) (hN r1 r64n hn rfl o1 ho1)
              ((hB rs hs rfl).2.1 o2 ho2) hev h0 h256 himmEq
  · refine evex_decode_mem_cps tail "qq" h''' hrip (by decide) (Nat.le_refl 1)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.2.2.2.1 false))
      (fun ma hp => packetMatchesDesc_evex (by rw [hp]) (by rw [hp]; rfl) (by rw [hp]; rfl) rfl
        rfl rfl rfl rfl rfl rfl (Or.inl rfl) ⟨rfl, rfl⟩ (by rw [hp]; rfl) (by rw [hp]; rfl)
        (Or.inr ⟨imm8, by rw [hp], rfl⟩))
      rfl (by decide) (by decide)
      fun form env₂ hxd hfin hpi hroles hhead hosz hmsk hR hN hMem =>
        ops5_cps hroles fun o0 oMask o1 o2 o3 hops ho0 hoM ho1 ho2 ho3 =>
          evex_imm8_cps hfin hpi ho3 him fun n hev h0 h256 himmEq =>
            mk_insert64x4_rel _ hxd rfl hhead rfl hosz o0 oMask o1 o2 o3 n hops
              (hmsk oMask hoM _ rfl) (hR rd hd o0 ho0) (hN r1 r64n hn rfl o1 ho1)
              (hMem o2 ho2 (by rw [hops]; simp)) hev h0 h256 himmEq

private theorem mk_extract64x4_rel {p : EncPacket} {tail : List UInt8}
    {d : AvxDst .W256} {rs : RegMm} {imm : ConstExpr}
    {pc : Int64} {labels : Kraken.Label → Int64}
    (x : XedDecodedInst) (hxd : XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray) x)
    (hlen : x.len = (encodePacket p).length)
    (hhead : x.env.get "ASZ" = 0 ∧ x.env.get "SEG_OVD" = 0 ∧
      x.env.get "LOCK" = 0 ∧ x.env.get "REP" = 0)
    (hic : x.iclass = "VEXTRACTF64X4") (hosz : x.env.get "OSZ" = 0)
    (o0 oMask o1 o2 : XedDecOp) (n : Int)
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2])
    (hmsk : xedEvexUnmasked x oMask)
    (h0 : xedAvxRmMatches "qq" d o0 pc (encodePacket p).length labels)
    (h1 : ∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches rs nm)
    (hev : evalConstInt imm = .ok n) (hlo : 0 ≤ n) (hhi : n < 256) (himm : o2.imm? = some n.toNat) :
    XedKrakenDecodeRel (encodePacket p ++ tail) (encodePacket p).length
      (.avx .W64 .W512 (.vextractf64x4 d (.zmm rs) imm)) pc labels :=
  ⟨x, hxd, hlen, hhead, hic, hosz, o0, oMask, o1, o2, n, hops, hmsk, h0, h1,
    hev, hlo, hhi, himm⟩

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
  refine xmm_ok_cps h fun r64s hs h' => bind_ok_cps h' fun imm8 him h'' => ?_
  rcases d with ⟨dr⟩ | a
  · cases dr; rename_i rd; dsimp only at h''
    refine xmm_ok_cps h'' fun r64d hd h''' => ?_
    have hpkt := (Except.ok.inj h''').symm
    have hmat : PacketMatchesDesc p false false (evexExtract64x4Desc true) = true :=
      packetMatchesDesc_evex (by rw [hpkt]) (by rw [hpkt]; rfl) (by rw [hpkt]; rfl) rfl rfl rfl
        rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩ (by rw [hpkt]; rfl) (by rw [hpkt]; rfl)
        (Or.inr ⟨imm8, by rw [hpkt], rfl⟩)
    refine evex_decode_reg_cps tail hpkt (by decide) (Nat.le_refl 1)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.2.2.2.2 true)) hmat
      fun form env₂ hxd hfin hroles hhead hosz hmsk hR _ hB =>
        ops4_cps hroles fun o0 oMask o1 o2 hops ho0 hoM ho1 ho2 =>
          evex_imm8_cps hfin (by rw [hpkt]) ho2 him fun n hev h0 h256 himmEq =>
            mk_extract64x4_rel _ hxd rfl hhead rfl hosz o0 oMask o1 o2 n hops
              (hmsk oMask hoM _ rfl) ((hB rd hd rfl).2.1 o0 ho0)
              (hR rs r64s hs rfl rfl o1 ho1) hev h0 h256 himmEq
  · refine evex_decode_mem_cps tail "qq" h'' hrip (by decide) (Nat.le_refl 1)
      (hasFormSpec_evex_of_inChunk (evexDescs_unpacked.2.2.2.2.2.2 false))
      (fun ma hp => packetMatchesDesc_evex (by rw [hp]) (by rw [hp]; rfl) (by rw [hp]; rfl) rfl
        rfl rfl rfl rfl rfl rfl (Or.inr rfl) ⟨rfl, rfl⟩ (by rw [hp]; rfl) (by rw [hp]; rfl)
        (Or.inr ⟨imm8, by rw [hp], rfl⟩))
      rfl (by decide) (by decide)
      fun form env₂ hxd hfin hpi hroles hhead hosz hmsk hR _ hMem =>
        ops4_cps hroles fun o0 oMask o1 o2 hops ho0 hoM ho1 ho2 =>
          evex_imm8_cps hfin hpi ho2 him fun n hev h0 h256 himmEq =>
            mk_extract64x4_rel _ hxd rfl hhead rfl hosz o0 oMask o1 o2 n hops
              (hmsk oMask hoM _ rfl) (hMem o0 ho0 (by rw [hops]; simp))
              (hR rs hs o1 ho1) hev h0 h256 himmEq

end LeanQbe.T.Amd64.AsmV2
