module

public import LeanQbe.T.Arm64.AsmV2.SoundCore

/-!
# AArch64 NEON & FP-GPR Per-Instruction `AsmV2` Soundness (`Neon`, `<= std3`)

Constructive, strictly `<= std3` (`0` `bv_decide`, `0` `native_decide`, `0` `sorry`) per-instruction
soundness for all 18 `Kraken.AArch64.NeonOp` constructors (`32` official Arm `ISA_A64_xml` rows)
plus shared `selectMemScalar_sound` and `selectMemUnscaled_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2

local syntax "slots_fit!" (ppSpace term)? : tactic
local macro_rules
  | `(tactic| slots_fit! $hf:term) => `(tactic| (rw [$hf:term]; slots_fit!))
  | `(tactic| slots_fit!) =>
    `(tactic| repeat' (first
      | exact SlotsFit.nil
      | refine SlotsFit.cons rfl (by first
          | assumption | exact BitVec.isLt _ | exact regZrCode_lt32 _ | exact regSpCode_lt32 _
          | exact vRegCode_lt32 _ | exact immShiftCode_lt2 _ | exact shiftTypeCode_lt4 _
          | exact extendTypeCode_lt8 _ | exact condCode_lt16 _ | decide | (dsimp only; omega)) ?_))

public theorem encodeMemSBit_sound {scale sBit : Nat} {amt : MemExtendAmount}
    (h : encodeMemSBit scale amt = .ok sBit) :
    sBit < 2 ∧ memExtendSBitMatches scale sBit amt := by
  unfold encodeMemSBit at h
  split at h <;> first
    | contradiction
    | (simp only [Except.ok.injEq] at h; subst h; simp [memExtendSBitMatches])

public theorem selectMemScalar_sound (posOp regOp : ArmXmlOp) (w : RegWidth) (scale : Nat)
    {rtCode : Nat}
    (hpos : ∃ r, findRow posOp w = some r ∧ r.op = posOp ∧ r.width = w ∧
      r.fields = [⟨.imm12, 10, 12⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧ r.cond = .none)
    (hreg : ∃ r, findRow regOp w = some r ∧ r.op = regOp ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.option, 13, 3⟩, ⟨.sBit, 12, 1⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧
      r.cond = .memExtOpt)
    (hscale : 0 < scale) (hrt : rtCode < 32)
    {a : AddrExpr} {row : ArmXmlRow} {env : FieldEnv}
    (h : selectMemScalar posOp regOp w scale rtCode a = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      memScalarMatches posOp regOp w scale rtCode a dec := by
  unfold selectMemScalar at h
  rcases a with ⟨base, offA⟩
  dsimp only at h
  cases offA with
  | imm im =>
    rcases im with ⟨immE, idx⟩
    cases idx with
    | some _ => simp at h
    | none =>
      simp only [bind, Except.bind] at h
      cases hev : evalConstInt immE with
      | error _ => simp [hev] at h
      | ok off =>
        simp only [hev] at h
        split at h
        · contradiction
        · rename_i hok
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Int.ofNat_eq_natCast] at hok
          have hge0 : 0 ≤ off := by omega
          have hle : off ≤ Int.ofNat (4095 * scale) := by simp only [Int.ofNat_eq_natCast]; omega
          have hmod : off % Int.ofNat scale = 0 := by
            simp only [Int.ofNat_eq_natCast]
            by_cases h0 : off % (scale : Int) = 0
            · exact h0
            · exact absurd (Or.inr h0) hok
          rcases hpos with ⟨r, hf, hop, hw, hfields, hcond⟩
          have hdiv : off.toNat / scale < 4096 := by
            have hmul : off.toNat ≤ 4095 * scale := by omega
            exact Nat.lt_succ_of_le ((Nat.div_le_iff_le_mul_add_pred hscale).mpr (by omega))
          have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
          have hrec : off = Int.ofNat (off.toNat / scale * scale) := by
            simp only [Int.ofNat_eq_natCast] at hmod ⊢
            have hoffN : (off.toNat : Int) = off := by omega
            have hmodI : ((off.toNat % scale : Nat) : Int) = 0 := by
              rw [Int.natCast_emod, hoffN]; exact hmod
            have hm : off.toNat % scale = 0 := Int.ofNat.inj hmodI
            have hd := Nat.div_add_mod off.toNat scale
            rw [hm, Nat.add_zero, Nat.mul_comm] at hd; omega
          exact ⟨_, hdec, hw, by simp [FieldEnv.fget], Or.inl ⟨hop, by simp [FieldEnv.fget],
            immE, off, rfl, hev, by simpa [FieldEnv.fget] using hrec⟩⟩
  | reg re =>
    simp only [bind, Except.bind] at h
    by_cases hwm : (re.reg.w != expectedMemRegWidth re.ext.type) = true
    · simp [hwm] at h
    · simp only [hwm, Bool.false_eq_true, ↓reduceIte] at h
      have hweq : re.reg.w = expectedMemRegWidth re.ext.type := by
        cases hq : re.reg.w == expectedMemRegWidth re.ext.type
        · simp [bne, hq] at hwm
        · exact regWidth_eq_of_beq hq
      cases hs : encodeMemSBit scale re.ext.amount with
      | error _ => simp [hs] at h
      | ok sBit =>
        simp only [hs] at h
        have ⟨hs2, hsMatch⟩ := encodeMemSBit_sound hs
        have ⟨hopt8, hoptOk⟩ := memExtendTypeCode_mem re.ext.type
        rcases hreg with ⟨r, hf, hop, hw, hfields, hcond⟩
        have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
          (by simpa [hcond, evalCond, FieldEnv.fget] using hoptOk)
        exact ⟨_, hdec, hw, by simp [FieldEnv.fget], Or.inr ⟨hop, by simp [FieldEnv.fget],
          re.reg, re.ext, rfl, hweq, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
          by simpa [FieldEnv.fget] using hsMatch⟩⟩

public theorem selectMemUnscaled_sound (op : ArmXmlOp) (w : RegWidth) {rtCode : Nat}
    (hrow : ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.imm9, 12, 9⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧ r.cond = .none)
    (hrt : rtCode < 32) {u : UnscaledAddrExpr} {row : ArmXmlRow} {env : FieldEnv}
    (h : selectMemUnscaled op w rtCode u = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      memUnscaledMatches op w rtCode u dec := by
  unfold selectMemUnscaled at h; simp only [bind, Except.bind] at h
  cases hev : evalConstInt u.imm with
  | error _ => simp [hev] at h
  | ok off =>
    simp only [hev] at h
    cases hchk : checkSignedBits "unscaled mem offset" 9 off with
    | error _ => simp [hchk] at h
    | ok imm9 =>
      simp only [hchk] at h
      have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) hchk
      rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
      exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
        off, hev, by simpa [FieldEnv.fget, signedUnscaledImm] using hse.symm⟩

/-- Unpack a guarded `if c then match throw msg with ... else k = .ok res` branch. -/
private theorem except_ite_match_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {res : α}
    (h : (if c then match (throw e : Except String Unit) with
      | Except.error err => Except.error err | Except.ok _ => k else k) = .ok res) :
    ¬ c ∧ k = .ok res := by
  by_cases hc : c
  · simp [hc, throw, MonadExcept.throw] at h
  · simp [hc] at h; exact ⟨hc, h⟩

/-- Direct per-instruction soundness for all 18 `Kraken.AArch64.NeonOp` operations. -/
public theorem selectNeonEncoding_sound {pc : Nat}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {op : NeonOp} {row : ArmXmlRow} {env : FieldEnv}
    (hsel : selectNeonEncoding op = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      ArmMatchesKraken dec ⟨.W64, .NEON op⟩ pc labels poolAddr := by
  cases op with
  | VLDR mw vt a =>
    cases mw with
    | w64 =>
      exact selectMemScalar_sound .vldr64Pos .vldr64Reg .W64 8
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (vRegCode_lt32 vt) hsel
    | w128 =>
      exact selectMemScalar_sound .vldr128Pos .vldr128Reg .W64 16
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (vRegCode_lt32 vt) hsel
  | VSTR mw vt a =>
    cases mw with
    | w64 =>
      exact selectMemScalar_sound .vstr64Pos .vstr64Reg .W64 8
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (vRegCode_lt32 vt) hsel
    | w128 =>
      exact selectMemScalar_sound .vstr128Pos .vstr128Reg .W64 16
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (by omega) (vRegCode_lt32 vt) hsel
  | VLDUR mw vt u =>
    cases mw with
    | w64 =>
      exact selectMemUnscaled_sound .vldur64 .W64
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (vRegCode_lt32 vt) hsel
    | w128 =>
      exact selectMemUnscaled_sound .vldur128 .W64
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (vRegCode_lt32 vt) hsel
  | VSTUR mw vt u =>
    cases mw with
    | w64 =>
      exact selectMemUnscaled_sound .vstur64 .W64
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (vRegCode_lt32 vt) hsel
    | w128 =>
      exact selectMemUnscaled_sound .vstur128 .W64
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (vRegCode_lt32 vt) hsel
  | VADD arr vd vn vm | VSUB arr vd vn vm =>
    cases arr <;> (
      dsimp only [selectNeonEncoding] at hsel
      have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
      exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
        by simp [FieldEnv.fget]⟩)
  | VBIT2 bitOp vd vn vm =>
    cases bitOp <;> (
      dsimp only [selectNeonEncoding] at hsel
      have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
      exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
        by simp [FieldEnv.fget]⟩)
  | VMVN vd vn | FMOV_D_X vd vn | FMOV_X_D vd vn | INS_D1_X vd vn | UMOV_X_D1 vd vn =>
    dsimp only [selectNeonEncoding] at hsel
    have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
    exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩
  | ZIP1_2D vd vn vm | BSL_16B vd vn vm =>
    dsimp only [selectNeonEncoding] at hsel
    have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
    exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
      by simp [FieldEnv.fget]⟩
  | SHL_I arr vd vn sh =>
    cases arr <;> (
      dsimp only [selectNeonEncoding, bind, Except.bind] at hsel
      obtain ⟨hrg, hsel⟩ := except_ite_match_ok hsel
      have hlt : _ := Nat.lt_of_not_le hrg
      have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
      exact ⟨_, hdec, rfl, rfl, hlt, by simp [FieldEnv.fget],
        by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩)
  | USHR_I arr vd vn sh =>
    cases arr with
    | v4s =>
      dsimp only [selectNeonEncoding, bind, Except.bind] at hsel
      obtain ⟨hrg, hsel⟩ := except_ite_match_ok hsel
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrg
      have hsub : 32 - sh < 2 ^ 5 := by omega
      have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
      exact ⟨_, hdec, rfl, rfl, by omega, by omega,
        by simp only [FieldEnv.fget, ↓reduceIte]; omega,
        by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩
    | v2d =>
      dsimp only [selectNeonEncoding, bind, Except.bind] at hsel
      obtain ⟨hrg, hsel⟩ := except_ite_match_ok hsel
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hrg
      have hsub : 64 - sh < 2 ^ 6 := by omega
      have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
      exact ⟨_, hdec, rfl, rfl, by omega, by omega,
        by simp only [FieldEnv.fget, ↓reduceIte]; omega,
        by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩
  | UMOV_W_S xd vn idx =>
    dsimp only [selectNeonEncoding, bind, Except.bind] at hsel
    obtain ⟨hrg, hsel⟩ := except_ite_match_ok hsel
    have hlt : idx < 4 := Nat.lt_of_not_le hrg
    have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
    exact ⟨_, hdec, rfl, rfl, hlt, by simp [FieldEnv.fget],
      by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩
  | EXT_16B vd vn vm imm4 =>
    dsimp only [selectNeonEncoding, bind, Except.bind] at hsel
    obtain ⟨hrg, hsel⟩ := except_ite_match_ok hsel
    have hlt : imm4 < 16 := Nat.lt_of_not_le hrg
    have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
    exact ⟨_, hdec, rfl, rfl, hlt, by simp [FieldEnv.fget],
      by simp [FieldEnv.fget], by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩

end LeanQbe.T.Arm64.AsmV2
