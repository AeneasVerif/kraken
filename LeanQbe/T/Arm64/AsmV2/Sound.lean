module

public import LeanQbe.T.Arm64.AsmV2.SoundCore
import Std.Data.HashMap.Lemmas

/-!
# Per-Instruction & 2-Pass Assembler Soundness (`Sound`)

Constructive, strictly `<= std3` (ZERO `bv_decide`, ZERO `native_decide`, ZERO `sorry`) proofs:
1. Direct per-instruction soundness (`encodeInstr_sound`) proving every encoded 32-bit word
   decodes under `ArmXmlSpec` and satisfies `ArmMatchesKraken` directly against `Kraken.AArch64`.
2. 2-pass `assembleArm64` soundness (`assembleArm64_sound`) covering all instructions, optional
   `RelaxChoices` NOP pads, labels, and deduplicated 8B-aligned literal pool entries.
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
          | exact immShiftCode_lt2 _ | exact shiftTypeCode_lt4 _ | exact extendTypeCode_lt8 _
          | exact condCode_lt16 _ | decide | (dsimp only; omega)) ?_))

/-! ## 4. Direct Per-Instruction Soundness (`encodeInstr_sound`) -/

private theorem resolveAddSubImm12_sound
    {resolvePage? : Option (String → Except String (Int × Nat))}
    {labels : String → Option Nat} {pc : Nat}
    (hPage : ∀ rp l pg lo, resolvePage? = some rp → rp l = .ok (pg, lo) →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧
        pg = Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096) ∧ lo = tgtPc % 4096)
    {shift : ImmShift} {c : ConstExpr} {imm12 : Nat}
    (h : resolveAddSubImm12 resolvePage? shift c = .ok imm12) :
    imm12 < 4096 ∧
      ((∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat imm12) ∨
       (shift = .S0 ∧ ∃ l tgtPc, c = .lo12 (.label l) ∧ labels l = some tgtPc ∧
         imm12 = tgtPc % 4096)) := by
  cases c with
  | lo12 inner =>
    cases inner with
    | label l =>
      unfold resolveAddSubImm12 at h
      cases hgp : resolvePage? with
      | none =>
        rw [hgp] at h
        have ⟨hlt, v, hv, hveq⟩ := resolveUImm_sound h
        exact ⟨hlt, Or.inl ⟨v, hv, hveq⟩⟩
      | some rp =>
        rw [hgp] at h
        cases shift with
        | S12 =>
          have ⟨hlt, v, hv, hveq⟩ := resolveUImm_sound h
          exact ⟨hlt, Or.inl ⟨v, hv, hveq⟩⟩
        | S0 =>
          dsimp only [bind, Except.bind] at h
          cases hrp : rp l with
          | error _ => simp [hrp] at h
          | ok pair =>
            rcases pair with ⟨pg, lo⟩
            simp only [hrp] at h
            split at h
            · rename_i hlt
              simp only [Except.ok.injEq] at h
              subst h
              obtain ⟨tgtPc, hlab, _, hlo⟩ := hPage rp l pg lo hgp hrp
              exact ⟨hlt, Or.inr ⟨rfl, l, tgtPc, rfl, hlab, hlo⟩⟩
            · cases h
    | _ =>
      unfold resolveAddSubImm12 at h
      have ⟨hlt, v, hv, hveq⟩ := resolveUImm_sound h
      exact ⟨hlt, Or.inl ⟨v, hv, hveq⟩⟩
  | _ =>
    unfold resolveAddSubImm12 at h
    have ⟨hlt, v, hv, hveq⟩ := resolveUImm_sound h
    exact ⟨hlt, Or.inl ⟨v, hv, hveq⟩⟩

private theorem selectAddSubEPage_sound {immOp extOp : ArmXmlOp}
    (himm : ∀ w, ∃ r, findRow immOp w = some r ∧ r.op = immOp ∧ r.width = w ∧
      r.fields = [⟨.sh, 22, 1⟩, ⟨.imm12, 10, 12⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    (hext : ∀ w, ∃ r, findRow extOp w = some r ∧ r.op = extOp ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.option, 13, 3⟩, ⟨.imm3, 10, 3⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = .imm3Le4)
    {w : RegWidth} {rdCode rnCode : Nat} (hrd : rdCode < 32) (hrn : rnCode < 32)
    {rhs : ExtOrImmReg} {row : ArmXmlRow} {env : FieldEnv}
    {resolvePage? : Option (String → Except String (Int × Nat))}
    {labels : String → Option Nat} {pc : Nat}
    (hPage : ∀ rp l pg lo, resolvePage? = some rp → rp l = .ok (pg, lo) →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧
        pg = Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096) ∧ lo = tgtPc % 4096)
    (h : selectAddSubE immOp extOp w rdCode rnCode rhs resolvePage? = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      addSubEPageMatches immOp extOp w rdCode rnCode rhs dec labels := by
  cases rhs with
  | imm im =>
    unfold selectAddSubE at h; simp only [bind, Except.bind] at h
    cases hu : resolveAddSubImm12 resolvePage? im.shift im.imm with
    | error _ => simp [hu] at h
    | ok imm12 =>
      simp only [hu] at h
      have ⟨hlt, hmatch⟩ := resolveAddSubImm12_sound hPage hu
      rcases himm w with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
      refine ⟨_, hdec, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget], hop,
        by simp [FieldEnv.fget], ?_⟩
      rcases hmatch with ⟨v, hv, hveq⟩ | ⟨hsh, l, tgtPc, himmEq, hlab, hlo⟩
      · exact Or.inl ⟨v, hv, by simpa [FieldEnv.fget] using hveq⟩
      · exact Or.inr ⟨hsh, l, tgtPc, himmEq, hlab, by simpa [FieldEnv.fget] using hlo⟩
  | ext er =>
    unfold selectAddSubE at h; simp only [bind, Except.bind] at h
    by_cases hwm : (er.reg.w != expectedExtRegWidth w er.ext.type) = true
    · simp [hwm] at h
    · simp only [hwm, Bool.false_eq_true, ↓reduceIte] at h
      have hweq : er.reg.w = expectedExtRegWidth w er.ext.type := by
        cases hq : er.reg.w == expectedExtRegWidth w er.ext.type
        · simp [bne, hq] at hwm
        · exact regWidth_eq_of_beq hq
      rcases hext w with ⟨r, hf, hop, hw, hfields, hcond⟩
      have ha4 := extendAmtCode_le4 er.ext.amount
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
        (by simp [hcond, evalCond, FieldEnv.fget]; omega)
      exact ⟨_, hdec, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget], hop, hweq,
        by simp [FieldEnv.fget], by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩

private theorem selectAddSubE_sound {immOp extOp : ArmXmlOp}
    (himm : ∀ w, ∃ r, findRow immOp w = some r ∧ r.op = immOp ∧ r.width = w ∧
      r.fields = [⟨.sh, 22, 1⟩, ⟨.imm12, 10, 12⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    (hext : ∀ w, ∃ r, findRow extOp w = some r ∧ r.op = extOp ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.option, 13, 3⟩, ⟨.imm3, 10, 3⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = .imm3Le4)
    {w : RegWidth} {rdCode rnCode : Nat} (hrd : rdCode < 32) (hrn : rnCode < 32)
    {rhs : ExtOrImmReg} {row : ArmXmlRow} {env : FieldEnv}
    (h : selectAddSubE immOp extOp w rdCode rnCode rhs none = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      addSubEMatches immOp extOp w rdCode rnCode rhs dec := by
  obtain ⟨dec, hdec, hm⟩ := selectAddSubEPage_sound (pc := 0) (labels := fun _ => none)
    himm hext hrd hrn (fun _ _ _ _ hc => by cases hc) h
  refine ⟨dec, hdec, ?_⟩
  rcases hm with ⟨hw, hrd', hrn', hm⟩
  cases rhs with
  | imm im =>
    rcases hm with ⟨hop, hsh, hok | ⟨_, _, _, _, hnone, _⟩⟩
    · exact ⟨hw, hrd', hrn', hop, hsh, hok⟩
    · cases hnone
  | ext er => exact ⟨hw, hrd', hrn', hm⟩

private theorem selectLogImm_sound (op : ArmXmlOp)
    (hrow32 : ∃ r, findRow op .W32 = some r ∧ r.op = op ∧ r.width = .W32 ∧
      r.fields = [⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = .logImm32)
    (hrow64 : ∃ r, findRow op .W64 = some r ∧ r.op = op ∧ r.width = .W64 ∧
      r.fields = [⟨.n, 22, 1⟩, ⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = .logImm64)
    {w : RegWidth} {rdCode rnCode : Nat} (hrd : rdCode < 32) (hrn : rnCode < 32)
    {c : ConstExpr} {row : ArmXmlRow} {env : FieldEnv}
    (h : selectLogImm op w rdCode rnCode c = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧
      dec.vals.fget .rd = rdCode ∧ dec.vals.fget .rn = rnCode ∧ logImmMatches w dec c := by
  unfold selectLogImm at h; simp only [bind, Except.bind] at h
  cases hc : evalConstInt c with
  | error _ => simp [hc] at h
  | ok v =>
    simp only [hc] at h
    cases w
    · dsimp only at h
      cases he : encodeLogicalImm .W32 ((BitVec.ofInt 64 v).setWidth 32 |>.setWidth 64) with
      | none => simp [he] at h
      | some triple =>
        rcases triple with ⟨n, immr, imms⟩; simp only [he] at h
        have hdb := decodeBitMask_encodeLogicalImm .W32 _ n immr imms he
        have hn0 := encodeLogicalImm_w32_n_zero _ n immr imms he; subst hn0
        rcases hrow32 with ⟨r, hf, hop, hw, hfields, hcond⟩
        have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
          (by simp [hcond, evalCond, FieldEnv.fget, BitVec.ofNat_toNat, hdb])
        exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
          v, hc, by simpa [FieldEnv.fget, BitVec.ofNat_toNat] using hdb⟩
    · dsimp only at h
      cases he : encodeLogicalImm .W64 (BitVec.ofInt 64 v) with
      | none => simp [he] at h
      | some triple =>
        rcases triple with ⟨n, immr, imms⟩; simp only [he] at h
        have hdb := decodeBitMask_encodeLogicalImm .W64 _ n immr imms he
        rcases hrow64 with ⟨r, hf, hop, hw, hfields, hcond⟩
        have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
          (by simp [hcond, evalCond, FieldEnv.fget, BitVec.ofNat_toNat, hdb])
        exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
          v, hc, by simpa [FieldEnv.fget, BitVec.ofNat_toNat] using hdb⟩

private theorem selectShiftReg_sound {op : ArmXmlOp} {allowRor : Bool}
    (hrow : ∀ w, ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.shift, 22, 2⟩, ⟨.rm, 16, 5⟩, ⟨.imm6, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = if allowRor then (if w == .W32 then .imm6Lt32 else .none) else .shiftNoRor w)
    {w : RegWidth} {rd rn : RegOrZr w} {sr : ShiftRegExpr w}
    {row : ArmXmlRow} {env : FieldEnv}
    (h : selectShiftReg op allowRor rd rn sr = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      shiftRegMatches op allowRor rd rn sr dec := by
  unfold selectShiftReg at h; simp only [bind, Except.bind] at h
  by_cases hror : (!allowRor && sr.shift == .ROR) = true
  · simp [hror] at h
  · simp only [hror, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · contradiction
    · rename_i hrg
      simp only [Bool.or_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast] at hrg
      have ha_lo : 0 ≤ sr.amount.toInt := by omega
      have ha_hi : sr.amount.toInt < (w.bits : Int) := by omega
      have ha_nat : sr.amount.toInt.toNat < w.bits := by omega
      have hwb : w.bits ≤ 64 := by cases w <;> decide
      rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hnoror : allowRor = false → sr.shift ≠ .ROR := by
        intro ha hs; subst ha; rw [hs] at hror
        have hrr : (ShiftType.ROR == ShiftType.ROR) = true := rfl
        simp [hrr] at hror
      have hcondOk : evalCond r.cond
          [(.shift, shiftTypeCode sr.shift), (.rm, regZrCode sr.reg),
           (.imm6, sr.amount.toInt.toNat), (.rn, regZrCode rn), (.rd, regZrCode rd)] = true := by
        rw [hcond]
        cases allowRor
        · have hne : sr.shift ≠ .ROR := hnoror rfl
          have hshne : shiftTypeCode sr.shift ≠ 3 := by
            cases hs : sr.shift <;> simp_all [shiftTypeCode]
          cases w
          · simp only [evalCond, FieldEnv.fget, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true,
              decide_eq_true_eq, ↓reduceIte, reduceCtorEq]
            exact ⟨hshne, Or.inr ha_nat⟩
          · simp only [evalCond, FieldEnv.fget, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true,
              ↓reduceIte, reduceCtorEq]
            exact ⟨hshne, Or.inl rfl⟩
        · cases w
          · have hw32 : (RegWidth.W32 == RegWidth.W32) = true := rfl
            simp only [hw32, ↓reduceIte, evalCond, FieldEnv.fget, decide_eq_true_eq, reduceCtorEq]
            exact ha_nat
          · have hw64 : (RegWidth.W64 == RegWidth.W32) = false := rfl
            simp only [hw64, Bool.false_eq_true, ↓reduceIte, evalCond]
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) hcondOk
      exact ⟨_, hdec, hop, hw, hnoror,
        by simp only [FieldEnv.fget, ↓reduceIte, reduceCtorEq],
        by simp only [FieldEnv.fget, ↓reduceIte, reduceCtorEq],
        by simp only [FieldEnv.fget, ↓reduceIte, reduceCtorEq],
        by simp only [FieldEnv.fget, ↓reduceIte],
        by simp only [FieldEnv.fget, ↓reduceIte, reduceCtorEq]; exact ha_nat,
        by simp only [FieldEnv.fget, ↓reduceIte, reduceCtorEq, Int.ofNat_eq_natCast]; omega⟩

private theorem selectPairMem_sound {isLoad : Bool} {offOp preOp postOp : ArmXmlOp}
    (hoff : ∀ w, ∃ r, findRow offOp w = some r ∧ r.op = offOp ∧ r.width = w ∧
      r.fields = [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧
      r.cond = if isLoad then .ldpNoOverlap else .none)
    (hpre : ∀ w, ∃ r, findRow preOp w = some r ∧ r.op = preOp ∧ r.width = w ∧
      r.fields = [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧
      r.cond = if isLoad then .ldpWbNoOverlap else .stpWbNoOverlap)
    (hpost : ∀ w, ∃ r, findRow postOp w = some r ∧ r.op = postOp ∧ r.width = w ∧
      r.fields = [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧
      r.cond = if isLoad then .ldpWbNoOverlap else .stpWbNoOverlap)
    {w : RegWidth} {rt1 rt2 : RegOrZr w} {a : AddrExpr} {row : ArmXmlRow} {env : FieldEnv}
    (h : selectPairMem isLoad offOp preOp postOp w rt1 rt2 a = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      pairMemMatches isLoad offOp preOp postOp w rt1 rt2 a dec := by
  unfold selectPairMem at h
  rcases a with ⟨base, offA⟩
  dsimp only at h
  cases offA with
  | reg _ => simp at h
  | imm im =>
    rcases im with ⟨immE, idx⟩
    simp only [bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i hldp
      have hldpNe : isLoad = true → regZrCode rt1 ≠ regZrCode rt2 := by
        intro hl heq
        exact hldp (by simp [hl, heq])
      split at h
      · contradiction
      · rename_i hwb
        have hwbNe : idx.isSome = true → regSpCode base ≠ 31 →
            regZrCode rt1 ≠ regSpCode base ∧ regZrCode rt2 ≠ regSpCode base := by
          intro hi hrn
          constructor <;> intro heq <;> exact hwb (by simp [hi, hrn, heq])
        cases hev : evalConstInt immE with
        | error _ => simp [hev] at h
        | ok off =>
          simp only [hev] at h
          have hrowIdx : ∃ r, findRow (pairMemOpForIndex offOp preOp postOp idx) w = some r ∧
              r.op = pairMemOpForIndex offOp preOp postOp idx ∧ r.width = w ∧
              r.fields = [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧
              r.cond = (match idx with
                | none => if isLoad then .ldpNoOverlap else .none
                | some _ => if isLoad then .ldpWbNoOverlap else .stpWbNoOverlap) := by
            cases idx with
            | none => exact hoff w
            | some i => cases i with | Pre => exact hpre w | Post => exact hpost w
          have hsc : ∀ sc : Nat, sc = (if w == .W64 then 8 else 4) →
              (do if off % Int.ofNat sc != 0 then
                    throw s!"pair offset {off} not aligned to {sc}"
                  let imm7 ← checkSignedBits "pair offset" 7 (off / Int.ofNat sc)
                  emitRow (pairMemOpForIndex offOp preOp postOp idx) w [(.imm7, imm7),
                    (.rt2, regZrCode rt2), (.rn, regSpCode base), (.rt, regZrCode rt1)]) =
                .ok (row, env) →
              ∃ dec, decodeWord (packWord row env) = some dec ∧
                pairMemMatches isLoad offOp preOp postOp w rt1 rt2
                  { base := base, off := .imm { imm := immE, index := idx } } dec := by
            intro sc hscEq h'
            simp only [bind, Except.bind] at h'
            split at h'
            · contradiction
            · rename_i hmod
              have hrem : off % Int.ofNat sc = 0 := by
                by_cases h0 : off % Int.ofNat sc = 0
                · exact h0
                · exact absurd (bne_iff_ne.mpr h0) hmod
              split at h'
              · contradiction
              · rename_i imm7 hchk
                have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) hchk
                rcases hrowIdx with ⟨r, hf, hop, hw, hfields, hcond⟩
                have hcondOk : evalCond r.cond [(.imm7, imm7), (.rt2, regZrCode rt2),
                    (.rn, regSpCode base), (.rt, regZrCode rt1)] = true := by
                  rw [hcond]
                  cases idx with
                  | none =>
                    cases isLoad with
                    | false => rfl
                    | true =>
                      simp only [↓reduceIte, evalCond, FieldEnv.fget, bne_iff_ne]
                      exact hldpNe rfl
                  | some _ =>
                    cases isLoad with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, evalCond, FieldEnv.fget,
                        Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne]
                      by_cases hrn : regSpCode base = 31
                      · exact Or.inl hrn
                      · exact Or.inr (hwbNe rfl hrn)
                    | true =>
                      simp only [↓reduceIte, evalCond, FieldEnv.fget, Bool.and_eq_true,
                        Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
                      refine ⟨hldpNe rfl, ?_⟩
                      by_cases hrn : regSpCode base = 31
                      · exact Or.inl hrn
                      · exact Or.inr (hwbNe rfl hrn)
                have hdec := emitRow_decode_ok hf h' (by slots_fit! hfields) hcondOk
                have hmul : off = signedPairDelta (if w == .W64 then 8 else 4) imm7 := by
                  unfold signedPairDelta; rw [hse, ← hscEq]
                  simp only [Int.ofNat_eq_natCast] at hrem ⊢
                  have hpos : sc = 8 ∨ sc = 4 := by
                    rw [hscEq]; cases w
                    · exact Or.inr rfl
                    · exact Or.inl rfl
                  rcases hpos with rfl | rfl <;> omega
                exact ⟨_, hdec, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
                  by simp [FieldEnv.fget], hldpNe, immE, idx, off, rfl, hwbNe, hop, hev,
                  by simpa [FieldEnv.fget] using hmul⟩
          exact hsc (if w == .W64 then 8 else 4) rfl h

private theorem encodeMemSBit_sound {scale sBit : Nat} {amt : MemExtendAmount}
    (h : encodeMemSBit scale amt = .ok sBit) :
    sBit < 2 ∧ memExtendSBitMatches scale sBit amt := by
  unfold encodeMemSBit at h
  split at h <;> first
    | contradiction
    | (simp only [Except.ok.injEq] at h; subst h; simp [memExtendSBitMatches])

private theorem selectMemScalar_sound (posOp regOp : ArmXmlOp) (w : RegWidth) (scale : Nat)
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

private theorem selectMemUnscaled_sound (op : ArmXmlOp) (w : RegWidth) {rtCode : Nat}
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

private theorem resolveAdrTarget_sound {pc : Nat} {labels : String → Option Nat}
    {resolveLabel : String → Except String Int}
    (hLbl : ∀ sym delta, resolveLabel sym = .ok delta →
      ∃ tgtPc : Nat, labels sym = some tgtPc ∧ delta = (tgtPc : Int) - (pc : Int))
    {tgt : ConstExpr} {raw : Nat}
    (h : resolveAdrTarget resolveLabel tgt = .ok raw) :
    raw < 2 ^ 21 ∧ adrTargetMatches (raw / 4) (raw % 4) pc labels tgt := by
  have hrec : (raw / 4) * 4 + raw % 4 = raw := by omega
  cases tgt with
  | label l =>
    unfold resolveAdrTarget at h; simp only [bind, Except.bind] at h
    cases hr : resolveLabel l with
    | error _ => simp [hr] at h
    | ok delta =>
      simp only [hr] at h
      have ⟨tgtPc, hlab, hdelta⟩ := hLbl l delta hr
      have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
      refine ⟨hlt, tgtPc, hlab, ?_⟩
      unfold signedAdrDelta; rw [hrec, hse, hdelta]; omega
  | int64 i =>
    unfold resolveAdrTarget at h
    have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
    refine ⟨hlt, ?_⟩
    unfold adrTargetMatches signedAdrDelta; rw [hrec, hse]
  | _ => simp [resolveAdrTarget] at h

private theorem resolveAdrpTarget_sound
    {resolvePage? : Option (String → Except String (Int × Nat))}
    {pc : Nat} {labels : String → Option Nat}
    (hPage : ∀ rp l pg lo, resolvePage? = some rp → rp l = .ok (pg, lo) →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧
        pg = Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096) ∧ lo = tgtPc % 4096)
    {tgt : ConstExpr} {raw : Nat}
    (h : resolveAdrpTarget resolvePage? tgt = .ok raw) :
    raw < 2 ^ 21 ∧ adrpTargetPageMatches (raw / 4) (raw % 4) pc labels tgt := by
  have hrec : (raw / 4) * 4 + raw % 4 = raw := by omega
  cases tgt with
  | int64 i =>
    unfold resolveAdrpTarget at h; simp only [bind, Except.bind] at h
    split at h
    · contradiction
    · rename_i hmod
      have hrem : i.toInt % 4096 = 0 := by
        by_cases h0 : i.toInt % 4096 = 0
        · exact h0
        · exact absurd (bne_iff_ne.mpr h0) hmod
      have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
      refine ⟨hlt, ?_⟩
      unfold adrpTargetPageMatches signedAdrDelta; rw [hrec, hse]; omega
  | label l =>
    unfold resolveAdrpTarget at h
    cases hgp : resolvePage? with
    | none => rw [hgp] at h; cases h
    | some rp =>
      rw [hgp] at h; dsimp only [bind, Except.bind] at h
      cases hrp : rp l with
      | error _ => simp [hrp] at h
      | ok pair =>
        rcases pair with ⟨pg, lo⟩
        simp only [hrp] at h
        have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
        obtain ⟨tgtPc, hlab, hpg, _⟩ := hPage rp l pg lo hgp hrp
        refine ⟨hlt, tgtPc, hlab, ?_⟩
        unfold signedAdrDelta; rw [hrec, hse, hpg]
  | _ => simp [resolveAdrpTarget] at h

private theorem selectMovWide_sound (op : ArmXmlOp)
    (h32 : ∃ r, findRow op .W32 = some r ∧ r.op = op ∧ r.width = .W32 ∧
      r.fields = [⟨.hw, 21, 1⟩, ⟨.imm16, 5, 16⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    (h64 : ∃ r, findRow op .W64 = some r ∧ r.op = op ∧ r.width = .W64 ∧
      r.fields = [⟨.hw, 21, 2⟩, ⟨.imm16, 5, 16⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {rd : RegOrZr w} {c : ConstExpr} {sh : MovShift w}
    {name : String} {row : ArmXmlRow} {env : FieldEnv}
    (h : (do let imm16 ← resolveUImm name 65536 c
             emitRow op w [(.hw, movShiftCode sh), (.imm16, imm16), (.rd, regZrCode rd)]) =
      .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .hw = movShiftCode sh ∧
      ∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm16) := by
  simp only [bind, Except.bind] at h
  cases hu : resolveUImm name 65536 c with
  | error _ => simp [hu] at h
  | ok imm16 =>
    simp only [hu] at h
    have ⟨hlt, v, hv, hveq⟩ := resolveUImm_sound hu
    have hsh := movShiftCode_lt sh
    cases w
    · rcases h32 with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
      exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
        v, hv, by simpa [FieldEnv.fget] using hveq⟩
    · rcases h64 with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
      exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
        v, hv, by simpa [FieldEnv.fget] using hveq⟩

private theorem selectBitfield_sound {op : ArmXmlOp}
    (hrow : ∀ w, ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.immr, 16, 6⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = if w == .W32 then .immrImmsLt32 else .none)
    {w : RegWidth} {rd rn : RegOrZr w} {immr imms : Nat} {msg : String}
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do if immr >= w.bits || imms >= w.bits then throw msg
             emitRow op w [(.immr, immr), (.imms, imms),
               (.rn, regZrCode rn), (.rd, regZrCode rd)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .immr = immr ∧
      dec.vals.fget .imms = imms ∧ immr < w.bits ∧ imms < w.bits := by
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i hrg
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hrg
    have hwb : w.bits ≤ 64 := by cases w <;> decide
    rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
      (by
        rw [hcond]
        cases w
        · have hw32 : (RegWidth.W32 == RegWidth.W32) = true := rfl
          simp only [hw32, ↓reduceIte, evalCond, FieldEnv.fget, Bool.and_eq_true,
            decide_eq_true_eq, reduceCtorEq]
          simp [RegWidth.bits, MemWidth.bits] at hrg; omega
        · have hw64 : (RegWidth.W64 == RegWidth.W32) = false := rfl
          simp only [hw64, Bool.false_eq_true, ↓reduceIte, evalCond])
    exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
      by simp [FieldEnv.fget], by simp [FieldEnv.fget], by omega, by omega⟩

private theorem selectTbz_sound (op : ArmXmlOp)
    (hrow : ∃ r, findRow op .W64 = some r ∧ r.op = op ∧ r.width = .W64 ∧
      r.fields = [⟨.b5, 31, 1⟩, ⟨.b40, 19, 5⟩, ⟨.imm14, 5, 14⟩, ⟨.rt, 0, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {rt : RegOrZr w} {bit pc : Nat} {tgt : ConstExpr} {name msg : String}
    {resolveLabel : String → Except String Int} {labels : String → Option Nat}
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do if bit >= w.bits then throw msg
             let imm14 ← resolveTarget name 14 resolveLabel tgt
             emitRow op .W64 [(.b5, bit / 32), (.b40, bit % 32),
               (.imm14, imm14), (.rt, regZrCode rt)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ bit < 64 ∧ (w = .W32 → bit < 32) ∧
      dec.vals.fget .b5 * 32 + dec.vals.fget .b40 = bit ∧
      dec.vals.fget .rt = regZrCode rt ∧
      pcRelTargetMatches 14 (dec.vals.fget .imm14) pc labels tgt := by
  simp only [bind, Except.bind] at h
  split at h
  · contradiction
  · rename_i hrg
    have hlt64 : bit < 64 := by cases w <;> simp [RegWidth.bits, MemWidth.bits] at hrg <;> omega
    cases ht : resolveTarget name 14 resolveLabel tgt with
    | error _ => simp [ht] at h
    | ok imm14 =>
      simp only [ht] at h
      have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
      rcases hrow with ⟨r, hf, hop, _, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
      exact ⟨_, hdec, hop, hlt64,
        fun hw => by subst hw; simp [RegWidth.bits, MemWidth.bits] at hrg; omega,
        by simp [FieldEnv.fget]; omega, by simp [FieldEnv.fget],
        by simpa [FieldEnv.fget] using hm⟩

private theorem selectDp3Reg_sound {op : ArmXmlOp}
    (hrow : ∀ w, ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {rd rn rm : RegOrZr w} {row : ArmXmlRow} {env : FieldEnv}
    (h : emitRow op w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)] =
      .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm := by
  rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
  exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
    by simp [FieldEnv.fget]⟩

private theorem selectCondSel_sound {op : ArmXmlOp}
    (hrow : ∀ w, ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {rd rn rm : RegOrZr w} {cc : CondCode} {row : ArmXmlRow} {env : FieldEnv}
    (h : emitRow op w [(.rm, regZrCode rm), (.cond, condCode cc),
      (.rn, regZrCode rn), (.rd, regZrCode rd)] = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
      dec.vals.fget .cond = condCode cc := by
  rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
  exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
    by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩

private theorem selectDp1Reg_sound {op : ArmXmlOp}
    (hrow : ∀ w, ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {rd rn : RegOrZr w} {row : ArmXmlRow} {env : FieldEnv}
    (h : emitRow op w [(.rn, regZrCode rn), (.rd, regZrCode rd)] = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn := by
  rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
  exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩

private theorem selectDp4Reg_sound (op : ArmXmlOp) (w : RegWidth)
    (hrow : ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.ra, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w1 w2 w3 w4 : RegWidth} {rd : RegOrZr w1} {rn : RegOrZr w2} {rm : RegOrZr w3}
    {ra : RegOrZr w4} {row : ArmXmlRow} {env : FieldEnv}
    (h : emitRow op w [(.rm, regZrCode rm), (.ra, regZrCode ra),
      (.rn, regZrCode rn), (.rd, regZrCode rd)] = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
      dec.vals.fget .ra = regZrCode ra := by
  rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by simp [hcond, evalCond])
  exact ⟨_, hdec, hop, hw, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
    by simp [FieldEnv.fget], by simp [FieldEnv.fget]⟩

/-- General per-instruction soundness with optional 4 KiB page-relative target resolver
(`resolvePage?`) for `ADRP (.label sym)` and `ADD :lo12:sym`. -/
public theorem encodeInstr_sound_withPage
    (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int)
    (resolvePage? : Option (String → Except String (Int × Nat)))
    (pc : Nat) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int))
    (hPage : ∀ rp l pg lo, resolvePage? = some rp → rp l = .ok (pg, lo) →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧
        pg = Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096) ∧ lo = tgtPc % 4096)
    (ins : Instr) (w32 : BitVec 32)
    (henc : encodeInstr resolveLabel resolvePool ins resolvePage? = .ok w32) :
    ∃ dec, decodeWord w32 = some dec ∧ ArmMatchesKrakenPage dec ins pc labels poolAddr := by
  unfold encodeInstr at henc; simp only [bind, Except.bind] at henc
  cases hsel : selectEncoding resolveLabel resolvePool ins resolvePage? with
  | error _ => simp [hsel] at henc
  | ok re =>
    rcases re with ⟨row, env⟩; simp only [hsel, Except.ok.injEq] at henc; subst henc
    rcases ins with ⟨w, op⟩
    cases op with
    | ADD_e rd rn rhs =>
      refine selectAddSubEPage_sound (pc := pc)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regSpCode_lt32 rd) (regSpCode_lt32 rn) hPage hsel
    | ADDS_e rd rn rhs =>
      refine selectAddSubE_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regZrCode_lt32 rd) (regSpCode_lt32 rn) hsel
    | SUB_e rd rn rhs =>
      refine selectAddSubE_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regSpCode_lt32 rd) (regSpCode_lt32 rn) hsel
    | SUBS_e rd rn rhs =>
      refine selectAddSubE_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regZrCode_lt32 rd) (regSpCode_lt32 rn) hsel
    | AND_i rd rn c =>
      refine selectLogImm_sound .andImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regSpCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | ORR_i rd rn c =>
      refine selectLogImm_sound .orrImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regSpCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | EOR_i rd rn c =>
      refine selectLogImm_sound .eorImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regSpCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | ANDS_i rd rn c =>
      refine selectLogImm_sound .andsImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regZrCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | MOVN rd c sh =>
      refine selectMovWide_sound .movn ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | MOVZ rd c sh =>
      refine selectMovWide_sound .movz ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | MOVK rd c sh =>
      refine selectMovWide_sound .movk ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | SBFM rd rn immr imms =>
      refine selectBitfield_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | UBFM rd rn immr imms =>
      refine selectBitfield_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | EXTR rd rn rm lsb =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      split at hsel
      · contradiction
      · rename_i hrg
        cases w
        · simp [RegWidth.bits, MemWidth.bits] at hrg
          have hw32 : (RegWidth.W32 == RegWidth.W32) = true := rfl
          have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!)
            (by simp [mkExtr, hw32, evalCond, FieldEnv.fget]; omega)
          exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
            by simp [FieldEnv.fget], by simp [FieldEnv.fget],
            by simp [RegWidth.bits, MemWidth.bits]; omega⟩
        · simp [RegWidth.bits, MemWidth.bits] at hrg
          have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
          exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
            by simp [FieldEnv.fget], by simp [FieldEnv.fget],
            by simp [RegWidth.bits, MemWidth.bits]; omega⟩
    | ADR dst tgt =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      cases ht : resolveAdrTarget resolveLabel tgt with
      | error _ => simp [ht] at hsel
      | ok raw =>
        simp only [ht] at hsel
        have ⟨hlt, hm⟩ := resolveAdrTarget_sound hLbl ht
        have hdec := emitRow_decode_ok (r := _) rfl hsel
          (SlotsFit.cons rfl (by dsimp only; omega)
            (.cons rfl (by dsimp only; omega) (.cons rfl (regZrCode_lt32 _) .nil)))
          rfl
        exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simpa [FieldEnv.fget] using hm⟩
    | ADRP dst tgt =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      cases ht : resolveAdrpTarget resolvePage? tgt with
      | error _ => simp [ht] at hsel
      | ok raw =>
        simp only [ht] at hsel
        have ⟨hlt, hm⟩ := resolveAdrpTarget_sound hPage ht
        have hdec := emitRow_decode_ok (r := _) rfl hsel
          (SlotsFit.cons rfl (by dsimp only; omega)
            (.cons rfl (by dsimp only; omega) (.cons rfl (regZrCode_lt32 _) .nil)))
          rfl
        exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simpa [FieldEnv.fget] using hm⟩
    | B tgt =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      cases ht : resolveTarget "B" 26 resolveLabel tgt with
      | error _ => simp [ht] at hsel
      | ok imm26 =>
        simp only [ht] at hsel
        have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
        have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
        exact ⟨_, hdec, rfl, by simpa [FieldEnv.fget] using hm⟩
    | BL tgt =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      cases ht : resolveTarget "BL" 26 resolveLabel tgt with
      | error _ => simp [ht] at hsel
      | ok imm26 =>
        simp only [ht] at hsel
        have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
        have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
        exact ⟨_, hdec, rfl, by simpa [FieldEnv.fget] using hm⟩
    | B_cond cc tgt =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      cases ht : resolveTarget "B_cond" 19 resolveLabel tgt with
      | error _ => simp [ht] at hsel
      | ok imm19 =>
        simp only [ht] at hsel
        have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
        have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
        exact ⟨_, hdec, rfl, by simp [FieldEnv.fget], by simpa [FieldEnv.fget] using hm⟩
    | CBZ rt tgt =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      cases ht : resolveTarget "CBZ" 19 resolveLabel tgt with
      | error _ => simp [ht] at hsel
      | ok imm19 =>
        simp only [ht] at hsel
        have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
        cases w <;> (
          have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
          exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simpa [FieldEnv.fget] using hm⟩)
    | CBNZ rt tgt =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      cases ht : resolveTarget "CBNZ" 19 resolveLabel tgt with
      | error _ => simp [ht] at hsel
      | ok imm19 =>
        simp only [ht] at hsel
        have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
        cases w <;> (
          have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
          exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simpa [FieldEnv.fget] using hm⟩)
    | TBZ rt bit tgt =>
      refine selectTbz_sound .tbz ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hsel
    | TBNZ rt bit tgt =>
      refine selectTbz_sound .tbnz ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hsel
    | BR rn | BLR rn | RET rn =>
      dsimp only [selectEncoding] at hsel
      have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
      exact ⟨_, hdec, rfl, by simp [FieldEnv.fget]⟩
    | NOP =>
      dsimp only [selectEncoding] at hsel
      have hdec := emitRow_decode_ok (r := _) rfl hsel SlotsFit.nil rfl
      exact ⟨_, hdec, rfl⟩
    | LDR rt src =>
      cases src with
      | addr a =>
        refine selectMemScalar_sound .ldrPos .ldrReg w w.bytes
          (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
          (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
          (by cases w <;> decide) (regZrCode_lt32 rt) hsel
      | lit l =>
        dsimp only [selectEncoding, bind, Except.bind] at hsel
        cases ht : resolveLitTarget resolveLabel resolvePool l with
        | error _ => simp [ht] at hsel
        | ok imm19 =>
          simp only [ht] at hsel
          have ⟨hlt, hm⟩ := resolveLitTarget_sound hLbl hPool ht
          cases w <;> (
            have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
            exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simpa [FieldEnv.fget] using hm⟩)
    | STR rt a =>
      refine selectMemScalar_sound .strPos .strReg w w.bytes
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> decide) (regZrCode_lt32 rt) hsel
    | PRFM prfop a =>
      refine selectMemScalar_sound .prfmPos .prfmReg .W64 8
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (by cases prfop <;> decide) hsel
    | LDP rt1 rt2 a =>
      refine selectPairMem_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | STP rt1 rt2 a =>
      refine selectPairMem_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | LDRB rt a =>
      refine selectMemScalar_sound .ldrbPos .ldrbReg .W32 1
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | STRB rt a =>
      refine selectMemScalar_sound .strbPos .strbReg .W32 1
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | LDRSB rt a =>
      refine selectMemScalar_sound .ldrsbPos .ldrsbReg w 1
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (by decide) (regZrCode_lt32 rt) hsel
    | LDRH rt a =>
      refine selectMemScalar_sound .ldrhPos .ldrhReg .W32 2
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | STRH rt a =>
      refine selectMemScalar_sound .strhPos .strhReg .W32 2
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | LDRSH rt a =>
      refine selectMemScalar_sound .ldrshPos .ldrshReg w 2
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (by decide) (regZrCode_lt32 rt) hsel
    | LDRSW rt src =>
      cases src with
      | addr a =>
        refine selectMemScalar_sound .ldrswPos .ldrswReg .W64 4
          ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
          (by decide) (regZrCode_lt32 rt) hsel
      | lit l =>
        dsimp only [selectEncoding, bind, Except.bind] at hsel
        cases ht : resolveLitTarget resolveLabel resolvePool l with
        | error _ => simp [ht] at hsel
        | ok imm19 =>
          simp only [ht] at hsel
          have ⟨hlt, hm⟩ := resolveLitTarget_sound hLbl hPool ht
          have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
          exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simpa [FieldEnv.fget] using hm⟩
    | LDUR rt u =>
      refine selectMemUnscaled_sound .ldur w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | STUR rt u =>
      refine selectMemUnscaled_sound .stur w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | LDURB rt u =>
      refine selectMemUnscaled_sound .ldurb .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | STURB rt u =>
      refine selectMemUnscaled_sound .sturb .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | LDURSB rt u =>
      refine selectMemUnscaled_sound .ldursb w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | LDURH rt u =>
      refine selectMemUnscaled_sound .ldurh .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | STURH rt u =>
      refine selectMemUnscaled_sound .sturh .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | LDURSH rt u =>
      refine selectMemUnscaled_sound .ldursh w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | LDURSW rt u =>
      refine selectMemUnscaled_sound .ldursw .W64
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | ADD_s rd rn sr | ADDS_s rd rn sr | SUB_s rd rn sr | SUBS_s rd rn sr
    | AND_s rd rn sr | ORR_s rd rn sr | ORN_s rd rn sr | EOR_s rd rn sr | ANDS_s rd rn sr =>
      refine selectShiftReg_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | ADCS rd rn rm | SBCS rd rn rm | UDIV rd rn rm | SDIV rd rn rm
    | LSLV rd rn rm | LSRV rd rn rm | ASRV rd rn rm | RORV rd rn rm =>
      refine selectDp3Reg_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | CCMP_reg rn rm nzcv cc =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      split at hsel
      · contradiction
      · rename_i hrg
        cases w <;> (
          have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
          exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
            by simp [FieldEnv.fget], by simp [FieldEnv.fget], by omega⟩)
    | CCMP_imm rn imm5 nzcv cc | CCMN_imm rn imm5 nzcv cc =>
      dsimp only [selectEncoding, bind, Except.bind] at hsel
      split at hsel
      · contradiction
      · rename_i hrg
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hrg
        cases w <;> (
          have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
          exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
            by simp [FieldEnv.fget], by simp [FieldEnv.fget], by omega, by omega⟩)
    | CSEL rd rn rm cc | CSINC rd rn rm cc | CSINV rd rn rm cc | CSNEG rd rn rm cc =>
      refine selectCondSel_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | RBIT rd rn | REV16 rd rn | REV rd rn | CLZ rd rn | CLS rd rn =>
      refine selectDp1Reg_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | MADD rd rn rm ra =>
      refine selectDp4Reg_sound .madd w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | MSUB rd rn rm ra =>
      refine selectDp4Reg_sound .msub w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | SMADDL rd rn rm ra =>
      refine selectDp4Reg_sound .smaddl .W64 ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | UMADDL rd rn rm ra =>
      refine selectDp4Reg_sound .umaddl .W64 ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | SMULH rd rn rm | UMULH rd rn rm =>
      dsimp only [selectEncoding] at hsel
      have hdec := emitRow_decode_ok (r := _) rfl hsel (by slots_fit!) rfl
      exact ⟨_, hdec, rfl, rfl, by simp [FieldEnv.fget], by simp [FieldEnv.fget],
        by simp [FieldEnv.fget]⟩
    | LDPSW _ _ _ | ADC _ _ _ | SBC _ _ _ | SMSUBL _ _ _ _
    | UMSUBL _ _ _ _ | BIC_s _ _ _ | EON_s _ _ _ | BICS_s _ _ _ | BFM _ _ _ _ | REV32 _ _
    | CCMN_reg _ _ _ _ =>
      dsimp only [selectEncoding] at hsel
      cases hsel

private theorem noPageRelInstr_of_encodeInstr_none_local
    {resolveLabel : String → Except String Int}
    {resolvePool : ConstExpr → Except String Int}
    {ins : Instr} {w32 : BitVec 32}
    (henc : encodeInstr resolveLabel resolvePool ins none = .ok w32) :
    noPageRelInstr ins = true := by
  rcases ins with ⟨w, op⟩
  cases op with
  | ADRP dst tgt =>
    cases tgt with
    | label _ => simp [encodeInstr, selectEncoding, resolveAdrpTarget, bind, Except.bind] at henc
    | _ => rfl
  | ADD_e rd rn rhs =>
    cases rhs with
    | ext _ => rfl
    | imm im =>
      rcases im with ⟨imm, sh⟩
      cases imm with
      | lo12 inner =>
        cases inner with
        | label _ =>
          cases sh <;>
            simp [encodeInstr, selectEncoding, selectAddSubE, resolveAddSubImm12,
              resolveUImm, evalConstInt, bind, Except.bind] at henc
        | _ => rfl
      | _ => rfl
  | _ => rfl

/-- Every 32-bit word emitted by `encodeInstr` (without page-relative label resolution) decodes
under `ArmXmlSpec` and directly satisfies non-page-relative `ArmMatchesKraken` against
`Kraken.AArch64.Instr`. -/
public theorem encodeInstr_sound
    (resolveLabel : String → Except String Int)
    (resolvePool : ConstExpr → Except String Int)
    (pc : Nat) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int))
    (ins : Instr) (w32 : BitVec 32)
    (henc : encodeInstr resolveLabel resolvePool ins = .ok w32) :
    ∃ dec, decodeWord w32 = some dec ∧ ArmMatchesKraken dec ins pc labels poolAddr := by
  obtain ⟨dec, hdec, hmk⟩ := encodeInstr_sound_withPage resolveLabel resolvePool none pc labels
    poolAddr hLbl hPool (fun _ _ _ _ h => by cases h) ins w32 henc
  exact ⟨dec, hdec,
    armMatchesKrakenPage_to_plain (noPageRelInstr_of_encodeInstr_none_local henc) hmk⟩

/-! ## 6. Pass 1 & Pass 2 Invariants and End-to-End `assembleArm64_sound` -/

/-- Lookup a label offset in `blob.labels`. -/
@[expose] public def lookupLabel (labels : List (String × Nat)) (name : String) : Option Nat :=
  (labels.find? (fun p => p.1 == name)).map Prod.snd

/-- Lookup the byte address of a literal-pool constant in `blob`. -/
@[expose] public def lookupPoolAddr (blob : Arm64CodeBlob) (u : UInt64) : Option Nat :=
  (blob.poolEntries.idxOf? u).map fun slot => blob.poolStart + 8 * slot

/-- Inductive soundness witness over a directive stream `dirs` starting at byte offset `pc`:
every instruction word in `bytes` decodes under `ArmXmlSpec` and matches `Kraken.AArch64` via
`ArmMatchesKraken`, and every inserted `RelaxChoices` pad word decodes as `NOP_HI_hints`. -/
@[expose] public def DirsBytesSound (choices : RelaxChoices) (bytes : ByteArray)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat) :
    List Directive → Nat → Prop
  | [], _ => True
  | .label l :: rest, pc =>
    let pad := choices.padNopsBeforeLabel l
    (∀ k < pad, decodeWord (readU32LE bytes (pc + 4 * k)) =
      some { encId := "NOP_HI_hints", op := .nop, width := .W64, vals := [] }) ∧
    labels l = some (pc + 4 * pad) ∧
    DirsBytesSound choices bytes labels poolAddr rest (pc + 4 * pad)
  | .instr ins :: rest, pc =>
    (∃ dec, decodeWord (readU32LE bytes pc) = some dec ∧
      ArmMatchesKraken dec ins pc labels poolAddr) ∧
    DirsBytesSound choices bytes labels poolAddr rest (pc + 4)
  | .byteArray _ :: _, _ => False
  | .word _ _ :: _, _ => False

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) counterpart of `DirsBytesSound` using
`ArmMatchesKrakenPage` (for `assembleArm64Ro`, which emits `ADRP + ADD :lo12:` label references). -/
@[expose] public def DirsBytesSoundPage (choices : RelaxChoices) (bytes : ByteArray)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat) :
    List Directive → Nat → Prop
  | [], _ => True
  | .label l :: rest, pc =>
    let pad := choices.padNopsBeforeLabel l
    (∀ k < pad, decodeWord (readU32LE bytes (pc + 4 * k)) =
      some { encId := "NOP_HI_hints", op := .nop, width := .W64, vals := [] }) ∧
    labels l = some (pc + 4 * pad) ∧
    DirsBytesSoundPage choices bytes labels poolAddr rest (pc + 4 * pad)
  | .instr ins :: rest, pc =>
    (∃ dec, decodeWord (readU32LE bytes pc) = some dec ∧
      ArmMatchesKrakenPage dec ins pc labels poolAddr) ∧
    DirsBytesSoundPage choices bytes labels poolAddr rest (pc + 4)
  | .byteArray _ :: _, _ => False
  | .word _ _ :: _, _ => False

private def Pass1Inv (st : Pass1State) : Prop :=
  st.pc % 4 = 0 ∧
  (st.labelsRev.map Prod.fst).Nodup ∧
  (∀ l off, (l, off) ∈ st.labelsRev → off % 4 = 0 ∧ off ≤ st.pc) ∧
  (∀ l, st.labelsMap.get? l = lookupLabel st.labelsRev.reverse l)

private theorem lookupLabel_append_new {xs : List (String × Nat)} {l : String} {off : Nat}
    (hnot : l ∉ xs.map Prod.fst) (k : String) :
    lookupLabel (xs ++ [(l, off)]) k = if l == k then some off else lookupLabel xs k := by
  induction xs with
  | nil =>
    simp only [List.nil_append, lookupLabel, List.find?]
    by_cases h : l == k <;> simp [h]
  | cons p rest ih =>
    simp only [List.cons_append, lookupLabel, List.find?]
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    by_cases hp : p.1 == k
    · have hlk : (l == k) = false := by
        rw [beq_iff_eq] at hp; rw [beq_eq_false_iff_ne]
        intro heq; exact hnot.1 (heq.trans hp.symm)
      simp [hp, hlk]
    · simp only [hp]; exact ih hnot.2

private theorem pass1Aux_inv (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st st' : Pass1State),
      Pass1Inv st → pass1Aux choices dirs st = .ok st' → Pass1Inv st'
  | [], st, st', hinv, h => by simp [pass1Aux] at h; subst h; exact hinv
  | d :: rest, st, st', hinv, h => by
    rcases hinv with ⟨hpc4, hnd, hoffs, hmap⟩
    cases d with
    | label l =>
      simp only [pass1Aux] at h
      by_cases hempty : l.isEmpty = true
      · simp [hempty] at h
      · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hcont : st.labelsMap.contains l = true
        · simp [hcont] at h
        · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at h
          have hgetNone : st.labelsMap.get? l = none := by
            change st.labelsMap[l]? = none
            exact Std.HashMap.getElem?_eq_none
              (fun hmem => hcont (Std.HashMap.mem_iff_contains.mp hmem))
          have hnotMem : l ∉ st.labelsRev.map Prod.fst := by
            intro hm
            have hmrev : l ∈ st.labelsRev.reverse.map Prod.fst := by
              rw [List.map_reverse, List.mem_reverse]; exact hm
            rw [List.mem_map] at hmrev
            rcases hmrev with ⟨⟨l', off'⟩, hmem', rfl⟩
            have hsome : (st.labelsRev.reverse.find? (fun p => p.1 == l')).isSome = true := by
              rw [List.find?_isSome]; exact ⟨(l', off'), hmem', by simp⟩
            have heq := hmap l'
            rw [hgetNone] at heq; simp only [lookupLabel] at heq
            cases hf : st.labelsRev.reverse.find? (fun p => p.1 == l') with
            | none => simp [hf] at hsome
            | some _ => simp [hf] at heq
          have hnotRev : l ∉ st.labelsRev.reverse.map Prod.fst := by
            rw [List.map_reverse, List.mem_reverse]; exact hnotMem
          refine pass1Aux_inv choices rest _ st' ?_ h
          refine ⟨by dsimp only; omega, ?_, ?_, ?_⟩
          · rw [List.map_cons, List.nodup_cons]; exact ⟨hnotMem, hnd⟩
          · intro l' off' hmem'
            rcases List.mem_cons.mp hmem' with heq | hm'
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; dsimp only; omega
            · have ⟨h4, hle⟩ := hoffs l' off' hm'; exact ⟨h4, by dsimp only; omega⟩
          · intro k
            rw [List.reverse_cons, lookupLabel_append_new hnotRev k, ← hmap k]
            exact Std.HashMap.get?_insert
    | instr ins =>
      simp only [pass1Aux] at h
      cases hp : isPoolLoad ins with
      | none =>
        simp only [hp] at h
        refine pass1Aux_inv choices rest _ st' ?_ h
        exact ⟨by dsimp only; omega, hnd, fun l' off' hm =>
          let ⟨h4, hle⟩ := hoffs l' off' hm; ⟨h4, by dsimp only; omega⟩, hmap⟩
      | some expr =>
        simp only [hp, bind, Except.bind] at h
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at h
        | ok v =>
          simp only [hev] at h
          split at h
          · refine pass1Aux_inv choices rest _ st' ?_ h
            exact ⟨by dsimp only; omega, hnd, fun l' off' hm =>
              let ⟨h4, hle⟩ := hoffs l' off' hm; ⟨h4, by dsimp only; omega⟩, hmap⟩
          · refine pass1Aux_inv choices rest _ st' ?_ h
            exact ⟨by dsimp only; omega, hnd, fun l' off' hm =>
              let ⟨h4, hle⟩ := hoffs l' off' hm; ⟨h4, by dsimp only; omega⟩, hmap⟩
    | byteArray _ => simp [pass1Aux] at h
    | word _ _ => simp [pass1Aux] at h

private theorem pass1Aux_label_recorded (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st st' : Pass1State) (l : String) (off : Nat),
      (l, off) ∈ st.labelsRev → pass1Aux choices dirs st = .ok st' → (l, off) ∈ st'.labelsRev
  | [], st, st', _, _, hmem, h => by simp [pass1Aux] at h; subst h; exact hmem
  | d :: rest, st, st', l, off, hmem, h => by
    cases d with
    | label l' =>
      simp only [pass1Aux] at h
      split at h; · contradiction
      split at h; · contradiction
      exact pass1Aux_label_recorded choices rest _ st' l off (List.mem_cons_of_mem _ hmem) h
    | instr ins =>
      simp only [pass1Aux] at h
      cases hp : isPoolLoad ins with
      | none =>
        simp only [hp] at h
        refine pass1Aux_label_recorded choices rest _ st' l off ?_ h
        exact hmem
      | some expr =>
        simp only [hp, bind, Except.bind] at h
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at h
        | ok _ =>
          simp only [hev] at h
          split at h <;> (refine pass1Aux_label_recorded choices rest _ st' l off ?_ h; exact hmem)
    | byteArray _ => simp [pass1Aux] at h
    | word _ _ => simp [pass1Aux] at h

private theorem pass1Aux_pc_eq (choices : RelaxChoices)
    (rPage? : Option (Nat → String → Except String (Int × Nat)) := none) :
    ∀ (dirs : List Directive) (st st' : Pass1State)
      (resolveLabelAt : Nat → String → Except String Int)
      (resolvePoolAt : Nat → ConstExpr → Except String Int)
      (buf buf' : ByteArray) (endPc : Nat),
      pass1Aux choices dirs st = .ok st' →
      pass2Aux choices resolveLabelAt resolvePoolAt dirs st.pc buf rPage? = .ok (endPc, buf') →
      buf.size = st.pc →
      endPc = st'.pc ∧ buf'.size = st'.pc
  | [], st, st', _, _, buf, buf', endPc, h1, h2, hsz => by
    simp only [pass1Aux, Except.ok.injEq] at h1
    simp only [pass2Aux, Except.ok.injEq, Prod.mk.injEq] at h2
    rcases h1 with rfl; rcases h2 with ⟨rfl, rfl⟩; exact ⟨rfl, hsz⟩
  | d :: rest, st, st', rLbl, rPool, buf, buf', endPc, h1, h2, hsz => by
    cases d with
    | label l =>
      simp only [pass1Aux] at h1
      split at h1; · contradiction
      split at h1; · contradiction
      simp only [pass2Aux] at h2
      exact pass1Aux_pc_eq choices rPage? rest _ st' rLbl rPool _ buf' endPc h1 h2
        (by rw [size_pushNops, hsz])
    | instr ins =>
      simp only [pass2Aux] at h2; simp only [bind, Except.bind] at h2
      cases henc : encodeInstr (rLbl st.pc) (rPool st.pc) ins (rPage?.map fun f => f st.pc) with
      | error _ => simp [henc] at h2
      | ok word =>
        simp only [henc] at h2
        simp only [pass1Aux] at h1
        cases hp : isPoolLoad ins with
        | none =>
          simp only [hp] at h1
          exact pass1Aux_pc_eq choices rPage? rest _ st' rLbl rPool _ buf' endPc h1 h2
            (by rw [size_pushU32LE, hsz])
        | some expr =>
          simp only [hp, bind, Except.bind] at h1
          cases hev : evalConstInt expr with
          | error _ => simp [hev] at h1
          | ok _ =>
            simp only [hev] at h1
            split at h1 <;>
              exact pass1Aux_pc_eq choices rPage? rest _ st' rLbl rPool _ buf' endPc h1 h2
                (by rw [size_pushU32LE, hsz])
    | byteArray _ => simp [pass1Aux] at h1
    | word _ _ => simp [pass1Aux] at h1

private theorem pass2Aux_read_lt (choices : RelaxChoices)
    (rLbl : Nat → String → Except String Int)
    (rPool : Nat → ConstExpr → Except String Int)
    (rPage? : Option (Nat → String → Except String (Int × Nat)) := none) :
    ∀ (dirs : List Directive) (curPc : Nat) (buf buf' : ByteArray) (endPc off : Nat),
      pass2Aux choices rLbl rPool dirs curPc buf rPage? = .ok (endPc, buf') →
      off + 4 ≤ buf.size →
      readU32LE buf' off = readU32LE buf off
  | [], _, buf, buf', _, _, h, _ => by
    simp only [pass2Aux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; rfl
  | d :: rest, curPc, buf, buf', endPc, off, h, hle => by
    cases d with
    | label l =>
      simp only [pass2Aux] at h
      rw [pass2Aux_read_lt choices rLbl rPool rPage? rest _ _ buf' endPc off h
        (by rw [size_pushNops]; omega), readU32LE_pushNops_lt _ buf hle]
    | instr ins =>
      simp only [pass2Aux] at h; simp only [bind, Except.bind] at h
      cases henc : encodeInstr (rLbl curPc) (rPool curPc) ins (rPage?.map fun f => f curPc) with
      | error _ => simp [henc] at h
      | ok word =>
        simp only [henc] at h
        rw [pass2Aux_read_lt choices rLbl rPool rPage? rest _ _ buf' endPc off h
          (by rw [size_pushU32LE]; omega), readU32LE_pushU32LE_lt buf word hle]
    | byteArray _ => simp [pass2Aux] at h
    | word _ _ => simp [pass2Aux] at h

private theorem nopWord_decode :
    decodeWord nopWord =
      some { encId := "NOP_HI_hints", op := .nop, width := .W64, vals := [] } := by
  let r : ArmXmlRow :=
    { encId := "NOP_HI_hints", op := .nop, width := .W64,
      fixedMask := 0xffffffff#32, fixedVal := 0xd503201f#32, fields := [], cond := .none }
  have hf : findRow .nop .W64 = some r := rfl
  exact decodeWord_packWord _ [] (findRow_mem hf) rfl (fun _ h => nomatch h) rfl

private theorem lookupLabel_of_mem_nodup {xs : List (String × Nat)}
    (hnd : (xs.map Prod.fst).Nodup) {l : String} {off : Nat} (hmem : (l, off) ∈ xs) :
    lookupLabel xs l = some off := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hm
    · simp [lookupLabel, List.find?]
    · have hne : (p.1 == l) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; exact hnd.1 (heq ▸ List.mem_map_of_mem hm)
      simp only [lookupLabel, List.find?, hne]
      exact ih hnd.2 hm

private theorem pass2Aux_sound (choices : RelaxChoices)
    (stEnd : Pass1State)
    (rLbl : Nat → String → Except String Int)
    (rPool : Nat → ConstExpr → Except String Int)
    (rPage? : Option (Nat → String → Except String (Int × Nat)))
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (hLabelsMem : ∀ l off, (l, off) ∈ stEnd.labelsRev → labels l = some off)
    (hLbl : ∀ pc l d, rLbl pc l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ pc expr d, rPool pc expr = .ok d →
      ∃ v : Int, evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int))
    (hPage : ∀ pc rp l pg lo, rPage? = some rp → rp pc l = .ok (pg, lo) →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧
        pg = Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096) ∧ lo = tgtPc % 4096) :
    ∀ (dirs : List Directive) (st : Pass1State) (buf buf' : ByteArray) (endPc : Nat),
      pass1Aux choices dirs st = .ok stEnd →
      pass2Aux choices rLbl rPool dirs st.pc buf rPage? = .ok (endPc, buf') →
      buf.size = st.pc →
      DirsBytesSoundPage choices buf' labels poolAddr dirs st.pc
  | [], _, _, _, _, _, _, _ => trivial
  | d :: rest, st, buf, buf', endPc, h1, h2, hsz => by
    cases d with
    | label l =>
      simp only [pass1Aux] at h1
      split at h1; · contradiction
      split at h1; · contradiction
      simp only [pass2Aux] at h2
      have hrec : (l, st.pc + 4 * choices.padNopsBeforeLabel l) ∈ stEnd.labelsRev :=
        pass1Aux_label_recorded choices rest _ stEnd l _ (by simp) h1
      refine ⟨?_, hLabelsMem _ _ hrec, ?_⟩
      · intro k hk
        have hlt : st.pc + 4 * k + 4 ≤ (pushNops (choices.padNopsBeforeLabel l) buf).size := by
          rw [size_pushNops, hsz]; omega
        rw [pass2Aux_read_lt choices rLbl rPool rPage? rest _ _ buf' endPc _ h2 hlt,
          ← hsz, readU32LE_pushNops_slot _ buf hk]
        exact nopWord_decode
      · exact pass2Aux_sound choices stEnd rLbl rPool rPage? labels poolAddr hLabelsMem hLbl hPool
          hPage rest _ _ buf' endPc h1 h2 (by rw [size_pushNops, hsz])
    | instr ins =>
      simp only [pass2Aux] at h2; simp only [bind, Except.bind] at h2
      cases henc : encodeInstr (rLbl st.pc) (rPool st.pc) ins (rPage?.map fun f => f st.pc) with
      | error _ => simp [henc] at h2
      | ok word =>
        simp only [henc] at h2
        have hread : readU32LE buf' st.pc = word := by
          have hlt : st.pc + 4 ≤ (pushU32LE buf word).size := by
            rw [size_pushU32LE, hsz]; exact Nat.le_refl _
          rw [pass2Aux_read_lt choices rLbl rPool rPage? rest _ _ buf' endPc st.pc h2 hlt,
            ← hsz, readU32LE_pushU32LE_eq]
        have hins := encodeInstr_sound_withPage (rLbl st.pc) (rPool st.pc)
          (rPage?.map fun f => f st.pc) st.pc labels poolAddr (hLbl st.pc) (hPool st.pc)
          (fun rp l pg lo hmap hrp => by
            cases hrP : rPage? with
            | none => simp [hrP] at hmap
            | some f =>
              simp only [hrP, Option.map_some, Option.some.injEq] at hmap
              subst hmap
              exact hPage st.pc f l pg lo hrP hrp)
          ins word henc
        refine ⟨by rwa [hread], ?_⟩
        simp only [pass1Aux] at h1
        cases hp : isPoolLoad ins with
        | none =>
          simp only [hp] at h1
          exact pass2Aux_sound choices stEnd rLbl rPool rPage? labels poolAddr hLabelsMem hLbl hPool
            hPage rest _ _ buf' endPc h1 h2 (by rw [size_pushU32LE, hsz])
        | some expr =>
          simp only [hp, bind, Except.bind] at h1
          cases hev : evalConstInt expr with
          | error _ => simp [hev] at h1
          | ok _ =>
            simp only [hev] at h1
            split at h1 <;>
              exact pass2Aux_sound choices stEnd rLbl rPool rPage? labels poolAddr hLabelsMem hLbl
                hPool hPage rest _ _ buf' endPc h1 h2 (by rw [size_pushU32LE, hsz])
    | byteArray _ => simp [pass1Aux] at h1
    | word _ _ => simp [pass1Aux] at h1

private theorem pass1Aux_pc_le (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st stEnd : Pass1State),
      pass1Aux choices dirs st = .ok stEnd → st.pc ≤ stEnd.pc
  | [], st, stEnd, h => by simp [pass1Aux] at h; subst h; omega
  | d :: rest, st, stEnd, h => by
    cases d with
    | label l =>
      simp only [pass1Aux] at h
      split at h; · contradiction
      split at h; · contradiction
      have := pass1Aux_pc_le choices rest _ stEnd h; dsimp only at this; omega
    | instr ins =>
      simp only [pass1Aux] at h
      cases hp : isPoolLoad ins with
      | none =>
        simp only [hp] at h
        have := pass1Aux_pc_le choices rest _ stEnd h
        dsimp only at this; omega
      | some expr =>
        simp only [hp, bind, Except.bind] at h
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at h
        | ok _ =>
          simp only [hev] at h
          split at h <;> (have := pass1Aux_pc_le choices rest _ stEnd h; dsimp only at this; omega)
    | byteArray _ => simp [pass1Aux] at h
    | word _ _ => simp [pass1Aux] at h

private theorem dirsBytesSoundPage_ext (choices : RelaxChoices) (buf1 buf2 : ByteArray)
    (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat) (bound : Nat)
    (hread : ∀ off, off + 4 ≤ bound → readU32LE buf2 off = readU32LE buf1 off) :
    ∀ (dirs : List Directive) (st stEnd : Pass1State),
      pass1Aux choices dirs st = .ok stEnd →
      stEnd.pc ≤ bound →
      DirsBytesSoundPage choices buf1 labels poolAddr dirs st.pc →
      DirsBytesSoundPage choices buf2 labels poolAddr dirs st.pc
  | [], _, _, _, _, _ => trivial
  | d :: rest, st, stEnd, h1, hbd, hsound => by
    cases d with
    | label l =>
      simp only [pass1Aux] at h1
      split at h1; · contradiction
      split at h1; · contradiction
      rcases hsound with ⟨hnops, hlbl, hrest⟩
      have hle := pass1Aux_pc_le choices rest _ stEnd h1; dsimp only at hle
      refine ⟨fun k hk => ?_, hlbl,
        dirsBytesSoundPage_ext choices buf1 buf2 labels poolAddr bound hread rest _ stEnd h1 hbd
          hrest⟩
      rw [hread _ (by omega)]; exact hnops k hk
    | instr ins =>
      rcases hsound with ⟨hins, hrest⟩
      simp only [pass1Aux] at h1
      cases hp : isPoolLoad ins with
      | none =>
        simp only [hp] at h1
        have hle := pass1Aux_pc_le choices rest _ stEnd h1; dsimp only at hle
        refine ⟨by rw [hread _ (by omega)]; exact hins,
          dirsBytesSoundPage_ext choices buf1 buf2 labels poolAddr bound hread
            rest _ stEnd h1 hbd hrest⟩
      | some expr =>
        simp only [hp, bind, Except.bind] at h1
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at h1
        | ok _ =>
          simp only [hev] at h1
          split at h1 <;> (
            have hle := pass1Aux_pc_le choices rest _ stEnd h1; dsimp only at hle
            exact ⟨by rw [hread _ (by omega)]; exact hins,
              dirsBytesSoundPage_ext choices buf1 buf2 labels poolAddr bound hread rest _ stEnd h1
                hbd hrest⟩)
    | byteArray _ => simp [pass1Aux] at h1
    | word _ _ => simp [pass1Aux] at h1

private theorem dirsBytesSound_of_page_none (choices : RelaxChoices)
    (rLbl : Nat → String → Except String Int) (rPool : Nat → ConstExpr → Except String Int)
    (bytes : ByteArray) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat) :
    ∀ (dirs : List Directive) (pc : Nat) (buf buf' : ByteArray) (endPc : Nat),
      pass2Aux choices rLbl rPool dirs pc buf none = .ok (endPc, buf') →
      DirsBytesSoundPage choices bytes labels poolAddr dirs pc →
      DirsBytesSound choices bytes labels poolAddr dirs pc
  | [], _, _, _, _, _, _ => trivial
  | .label l :: rest, pc, buf, buf', endPc, h2, ⟨hnops, hlbl, hrest⟩ => by
    simp only [pass2Aux] at h2
    exact ⟨hnops, hlbl,
      dirsBytesSound_of_page_none choices rLbl rPool bytes labels poolAddr rest _ _ buf' endPc
        h2 hrest⟩
  | .instr ins :: rest, pc, buf, buf', endPc, h2, ⟨⟨dec, hdec, hm⟩, hrest⟩ => by
    simp only [pass2Aux, bind, Except.bind, Option.map_none] at h2
    cases henc : encodeInstr (rLbl pc) (rPool pc) ins none with
    | error _ => simp [henc] at h2
    | ok word =>
      simp only [henc] at h2
      exact ⟨⟨dec, hdec,
          armMatchesKrakenPage_to_plain (noPageRelInstr_of_encodeInstr_none_local henc) hm⟩,
        dirsBytesSound_of_page_none choices rLbl rPool bytes labels poolAddr rest _ _ buf' endPc
          h2 hrest⟩
  | .byteArray _ :: _, _, _, _, _, _, h => False.elim h
  | .word _ _ :: _, _, _, _, _, _, h => False.elim h

private theorem list_idxOf?_getElem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length), xs.idxOf? xs[i] = some i
  | [], _, _, hi => nomatch hi
  | x :: xs, hnd, 0, _ => by
    simp only [List.getElem_cons_zero, List.idxOf?, List.findIdx?]
    unfold List.findIdx?.go
    simp
  | x :: xs, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hlt : i < xs.length := by simpa using hi
    have hne : (x == xs[i]) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      exact hnd.1 (heq ▸ List.getElem_mem hlt)
    have hgo : ∀ (k : Nat) (ys : List α) (p : α → Bool),
        List.findIdx?.go p ys (k + 1) = (List.findIdx?.go p ys k).map (· + 1) := by
      intro k ys p
      induction ys generalizing k with
      | nil => rfl
      | cons y ys' ih =>
        unfold List.findIdx?.go
        cases p y <;> simp [ih]
    simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?]
    conv => lhs; unfold List.findIdx?.go
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [hgo 0 xs (fun a => a == xs[i])]
    have ih := list_idxOf?_getElem xs hnd.2 i hlt
    simp only [List.idxOf?, List.findIdx?] at ih
    rw [ih]; rfl

private theorem idxOf?_getElem_of_nodup_pool (poolVals : Array UInt64)
    (hnd : poolVals.toList.Nodup) {slot : Nat} (hlt : slot < poolVals.size) {u : UInt64}
    (heq : poolVals[slot] = u) :
    poolVals.toList.idxOf? u = some slot := by
  have hlen : slot < poolVals.toList.length := by simpa using hlt
  have hget : poolVals.toList[slot] = u := by simpa using heq
  rw [← hget]
  exact list_idxOf?_getElem poolVals.toList hnd slot hlen

private def Pass1PoolInv (st : Pass1State) : Prop :=
  st.poolVals.toList.Nodup ∧
  ∀ u, st.poolMap.contains u = true ↔ u ∈ st.poolVals.toList

private theorem pass1Aux_poolInv (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st st' : Pass1State),
      Pass1PoolInv st → pass1Aux choices dirs st = .ok st' → Pass1PoolInv st'
  | [], st, st', hinv, h => by simp [pass1Aux] at h; subst h; exact hinv
  | d :: rest, st, st', hinv, h => by
    cases d with
    | label l =>
      simp only [pass1Aux] at h
      split at h; · contradiction
      split at h; · contradiction
      refine pass1Aux_poolInv choices rest _ st' ?_ h; exact hinv
    | instr ins =>
      simp only [pass1Aux] at h
      cases hp : isPoolLoad ins with
      | none => simp only [hp] at h; refine pass1Aux_poolInv choices rest _ st' ?_ h; exact hinv
      | some expr =>
        simp only [hp, bind, Except.bind] at h
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at h
        | ok v =>
          simp only [hev] at h
          by_cases hcont : st.poolMap.contains (UInt64.ofBitVec (BitVec.ofInt 64 v)) = true
          · simp only [hcont, ↓reduceIte] at h
            refine pass1Aux_poolInv choices rest _ st' ?_ h; exact hinv
          · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at h
            have hnotMem : UInt64.ofBitVec (BitVec.ofInt 64 v) ∉ st.poolVals.toList := by
              intro hm; exact hcont ((hinv.2 _).mpr hm)
            refine pass1Aux_poolInv choices rest _ st' ⟨?_, ?_⟩ h
            · rw [Array.toList_push, List.nodup_append]
              exact ⟨hinv.1, List.Pairwise.cons (fun _ h => nomatch h) .nil, fun x hx y hy => by
                simp only [List.mem_singleton] at hy; subst hy; intro rfl; exact hnotMem hx⟩
            · intro u
              rw [Array.toList_push, List.mem_append, List.mem_singleton,
                Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hinv.2 u]
              constructor
              · intro hc; rcases hc with rfl | hm; exact Or.inr rfl; exact Or.inl hm
              · intro hm; rcases hm with hm | rfl; exact Or.inr hm; exact Or.inl rfl
    | byteArray _ => simp [pass1Aux] at h
    | word _ _ => simp [pass1Aux] at h

/-- End-to-end soundness of the 2-pass AArch64 assembler (`assembleArm64`) grounded directly in
official Arm `ISA_A64_xml` (`ArmXmlSpec`) and `ArmMatchesKraken` (`<= std3`, `0` `bv_decide`). -/
public theorem assembleArm64_sound (dirs : List Directive) (choices : RelaxChoices)
    (blob : Arm64CodeBlob) (h : assembleArm64 dirs choices = .ok blob) :
    blob.bytes.size = blob.poolStart + 8 * blob.poolEntries.length ∧
    blob.codeEnd % 4 = 0 ∧
    (blob.poolEntries ≠ [] → blob.poolStart % 8 = 0) ∧
    (blob.labels.map Prod.fst).Nodup ∧
    (∀ l off, (l, off) ∈ blob.labels → off % 4 = 0 ∧ off ≤ blob.codeEnd) ∧
    DirsBytesSound choices blob.bytes (lookupLabel blob.labels) (lookupPoolAddr blob) dirs 0 ∧
    (∀ (s : Nat) (hs : s < blob.poolEntries.length),
      readU64LE blob.bytes (blob.poolStart + 8 * s) = blob.poolEntries[s]) := by
  unfold assembleArm64 at h; simp only [bind, Except.bind] at h
  cases h1 : pass1Aux choices dirs {} with
  | error _ => simp [h1] at h
  | ok st =>
    simp only [h1] at h
    have hinv0 : Pass1Inv {} :=
      ⟨by decide, List.nodup_nil, (fun _ _ hm => nomatch hm), fun l => by simp [lookupLabel]⟩
    have hinv := pass1Aux_inv choices dirs {} st hinv0 h1
    have hpinv := pass1Aux_poolInv choices dirs {} st ⟨List.nodup_nil, fun u => by simp⟩ h1
    rcases hinv with ⟨hpc4, hndRev, hoffsRev, hmapEq⟩
    split at h
    · contradiction
    · rename_i res h2
      rcases res with ⟨endPc, codeBuf⟩
      have ⟨hendPc, hcodeSz⟩ := pass1Aux_pc_eq choices none dirs {} st _ _ ByteArray.empty codeBuf
        endPc h1 h2 rfl
      subst hendPc
      simp only [bne_self_eq_false, hcodeSz, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hpadSz :
          (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
            else codeBuf).size =
          if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then st.pc + 4 else st.pc := by
        split <;> simp [size_pushU32LE, hcodeSz]
      have hnd : (st.labelsRev.reverse.map Prod.fst).Nodup := by
        rw [List.map_reverse]
        exact List.pairwise_reverse.mpr (hndRev.imp fun hne => Ne.symm hne)
      have hbytesSz :
          (emitPool st.poolVals.toList
            (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
              else codeBuf)).size =
          (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then st.pc + 4 else st.pc) +
            8 * st.poolVals.toList.length := by
        rw [size_emitPool, hpadSz]
      have hpool8 : st.poolVals.toList ≠ [] →
          (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then st.pc + 4 else st.pc) % 8 =
            0 := by
        intro hne
        have hne' : st.poolVals.isEmpty = false := by
          cases hsz : st.poolVals.size with
          | zero =>
            have : st.poolVals.toList = [] := by
              rw [← List.length_eq_zero_iff, Array.length_toList]; exact hsz
            exact absurd this hne
          | succ _ => simp [Array.isEmpty, hsz]
        by_cases hm8 : st.pc % 8 = 0
        · simp [hne', hm8]
        · have : (st.pc % 8 != 0) = true := by simp [hm8]
          simp only [hne', Bool.not_false, this, Bool.and_self, ↓reduceIte]; omega
      have hreadFinal : ∀ off, off + 4 ≤ st.pc →
          readU32LE (emitPool st.poolVals.toList
            (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
              else codeBuf)) off = readU32LE codeBuf off := by
        intro off hoff
        rw [readU32LE_emitPool_lt _ _ (by rw [hpadSz]; split <;> omega)]
        split
        · exact readU32LE_pushU32LE_lt codeBuf 0#32 (by rw [hcodeSz]; omega)
        · rfl
      let finalBlob : Arm64CodeBlob :=
        { core := LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 (emitPool st.poolVals.toList
            (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
              else codeBuf)),
          codeEnd := st.pc,
          poolStart := if !st.poolVals.isEmpty && (st.pc % 8 != 0) then st.pc + 4 else st.pc,
          needPadWord := !st.poolVals.isEmpty && (st.pc % 8 != 0),
          poolEntries := st.poolVals.toList, labels := st.labelsRev.reverse }
      have hcodeSound : DirsBytesSoundPage choices codeBuf (lookupLabel st.labelsRev.reverse)
          (lookupPoolAddr finalBlob) dirs 0 := by
        refine pass2Aux_sound choices st _ _ none _ _
          (fun l off hm => lookupLabel_of_mem_nodup hnd (List.mem_reverse.mpr hm))
          ?hrLbl ?hrPool (fun _ _ _ _ _ h => by cases h) dirs {} ByteArray.empty codeBuf st.pc
          h1 h2 rfl
        · intro pc l d hr
          cases hg : st.labelsMap.get? l with
          | none =>
            have hg' : st.labelsMap[l]? = none := hg
            simp [hg'] at hr
          | some tgt =>
            have hg' : st.labelsMap[l]? = some tgt := hg
            simp [hg'] at hr
            exact ⟨tgt, (hmapEq l).symm.trans hg, hr.symm⟩
        · intro pc expr d hr
          cases hev : evalConstInt expr with
          | error _ => simp [hev] at hr
          | ok v =>
            simp only [hev] at hr
            split at hr
            · contradiction
            · rename_i slot hg
              split at hr
              · rename_i hslt
                split at hr
                · rename_i hequ
                  simp only [Except.ok.injEq] at hr
                  have heq' : st.poolVals[slot] = UInt64.ofBitVec (BitVec.ofInt 64 v) :=
                    beq_iff_eq.mp hequ
                  have hidx := idxOf?_getElem_of_nodup_pool st.poolVals hpinv.1 hslt heq'
                  refine ⟨v, rfl,
                    (if !st.poolVals.isEmpty && (st.pc % 8 != 0) then st.pc + 4 else st.pc) +
                      8 * slot, ?_, ?_⟩
                  · simp [lookupPoolAddr, finalBlob, hidx]
                  · rw [← hr, Nat.mul_comm]; rfl
                · contradiction
              · contradiction
      refine ⟨hbytesSz, hpc4, hpool8, hnd,
        fun l off hm => hoffsRev l off (List.mem_reverse.mp hm),
        dirsBytesSound_of_page_none choices _ _ _ _ _ dirs 0 ByteArray.empty codeBuf st.pc h2
          (dirsBytesSoundPage_ext choices codeBuf _ _ _ st.pc hreadFinal dirs {} st h1
            (Nat.le_refl _) hcodeSound),
        fun s hs => by
          have := readU64LE_emitPool_slot st.poolVals.toList
            (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
              else codeBuf) s hs
          rwa [hpadSz] at this⟩

/-- Lookup the byte address of a literal-pool constant in an `Arm64RoBlob`. -/
@[expose] public def lookupPoolAddrRo (blob : Arm64RoBlob) (u : UInt64) : Option Nat :=
  (blob.poolEntries.idxOf? u).map fun slot => blob.poolStart + 8 * slot

private theorem byteAt_append_lt (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  have hi' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  unfold byteAt
  simp only [hi, hi', ↓reduceDIte]
  exact congrArg UInt8.toNat (ByteArray.getElem_append_left hi)

private theorem readU32LE_append_lt (a b : ByteArray) {off : Nat} (h : off + 4 ≤ a.size) :
    readU32LE (a ++ b) off = readU32LE a off := by
  unfold readU32LE
  rw [byteAt_append_lt a b (by omega), byteAt_append_lt a b (by omega),
    byteAt_append_lt a b (by omega), byteAt_append_lt a b (by omega)]

private theorem readU64LE_append_lt (a b : ByteArray) {off : Nat} (h : off + 8 ≤ a.size) :
    readU64LE (a ++ b) off = readU64LE a off := by
  unfold readU64LE
  rw [readU32LE_append_lt a b (by omega), readU32LE_append_lt a b (by omega)]

private theorem size_appendZeroBytes (buf : ByteArray) (n : Nat) :
    (LeanQbe.T.appendZeroBytes buf n).size = buf.size + n := by
  unfold LeanQbe.T.appendZeroBytes
  by_cases h0 : n = 0
  · subst h0; simp
  · have hne : (n == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ByteArray.size_append]
    change buf.size + (Array.replicate n 0).size = buf.size + n
    rw [Array.size_replicate]

private theorem readU32LE_appendZeroBytes_lt (buf : ByteArray) (n : Nat) {off : Nat}
    (h : off + 4 ≤ buf.size) :
    readU32LE (LeanQbe.T.appendZeroBytes buf n) off = readU32LE buf off := by
  unfold LeanQbe.T.appendZeroBytes
  split
  · rfl
  · exact readU32LE_append_lt buf _ h

private theorem readU64LE_appendZeroBytes_lt (buf : ByteArray) (n : Nat) {off : Nat}
    (h : off + 8 ≤ buf.size) :
    readU64LE (LeanQbe.T.appendZeroBytes buf n) off = readU64LE buf off := by
  unfold LeanQbe.T.appendZeroBytes
  split
  · rfl
  · exact readU64LE_append_lt buf _ h

private theorem byteArray_extract_append_suffix (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract a.size (a.size + b.size)).size = b.size
    rw [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hiL hiR
    have hiR' : i < b.size := hiR
    have hiL' : i < ((a ++ b).extract a.size (a.size + b.size)).size := hiL
    change ((a ++ b).extract a.size (a.size + b.size))[i] = b[i]
    rw [ByteArray.getElem_extract hiL']
    have hge : a.size ≤ a.size + i := Nat.le_add_right _ _
    have hlt : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    rw [ByteArray.getElem_append_right hge]
    congr 1; omega

private theorem foldl_insert_get? (xs : List (String × Nat)) (m : Std.HashMap String Nat)
    (hnd : (xs.map Prod.fst).Nodup)
    (hdisj : ∀ p ∈ xs, m.contains p.1 = false) :
    ∀ k, (xs.foldl (fun acc p => acc.insert p.1 p.2) m).get? k =
      match m.get? k with
      | some v => some v
      | none => lookupLabel xs k := by
  induction xs generalizing m with
  | nil =>
    intro k
    simp only [List.foldl_nil, lookupLabel, List.find?, Option.map_none]
    cases m.get? k <;> rfl
  | cons p rest ih =>
    intro k
    simp only [List.foldl_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    have hdisj' : ∀ q ∈ rest, (m.insert p.1 p.2).contains q.1 = false := by
      intro q hq
      rw [Std.HashMap.contains_insert, Bool.or_eq_false_iff]
      refine ⟨?_, hdisj q (List.mem_cons_of_mem _ hq)⟩
      rw [beq_eq_false_iff_ne]
      intro heq
      exact hnd.1 (heq ▸ List.mem_map_of_mem hq)
    rw [ih (m.insert p.1 p.2) hnd.2 hdisj' k]
    have hpNotM : m.get? p.1 = none := by
      have hc := hdisj p List.mem_cons_self
      cases hg : m.get? p.1 with
      | none => rfl
      | some v =>
        have : m.contains p.1 = true := by
          have h1 : m[p.1]? = some v := hg
          rw [Std.HashMap.contains_eq_isSome_getElem?, h1]; rfl
        rw [this] at hc; cases hc
    rw [Std.HashMap.get?_insert]
    simp only [lookupLabel, List.find?]
    by_cases hpk : (p.1 == k) = true
    · have heq : p.1 = k := beq_iff_eq.mp hpk
      subst heq
      simp only [hpk, ↓reduceIte, hpNotM, Option.map_some]
    · have hpkf : (p.1 == k) = false := Bool.eq_false_iff.mpr hpk
      simp only [hpkf, Bool.false_eq_true, ↓reduceIte]

private theorem lookupLabel_append (xs ys : List (String × Nat)) (k : String) :
    lookupLabel (xs ++ ys) k =
      match lookupLabel xs k with
      | some v => some v
      | none => lookupLabel ys k := by
  induction xs with
  | nil => simp [lookupLabel]
  | cons p rest ih =>
    simp only [List.cons_append, lookupLabel, List.find?]
    cases h : (p.1 == k)
    · simp only; exact ih
    · simp

private theorem alignUp_ge_local (n a : Nat) : n ≤ LeanQbe.T.alignUp n a := by
  unfold LeanQbe.T.alignUp
  by_cases ha0 : (a == 0) = true
  · simp [ha0]
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
    by_cases hr0 : (n % a == 0) = true
    · simp [hr0]
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < a := Nat.pos_of_ne_zero (by simpa using ha0)
      have hmod : n % a < a := Nat.mod_lt n hpos
      omega

private theorem packRodataImageAux_names :
    ∀ (maxAl : Nat) (buf : ByteArray) (acc : List LeanQbe.T.RodataEntry)
      (ds : List LeanQbe.T.RodataDef) (pr : LeanQbe.T.PackedRodata),
      LeanQbe.T.packRodataImageAux maxAl buf acc ds = .ok pr →
      pr.entries.map (·.name) = (acc.reverse.map (·.name)) ++ ds.map (·.name)
  | _, _, acc, [], pr, h => by
    simp only [LeanQbe.T.packRodataImageAux, Except.ok.injEq] at h
    subst h; simp
  | maxAl, buf, acc, d :: ds, pr, h => by
    unfold LeanQbe.T.packRodataImageAux at h
    split at h; · cases h
    have ih := packRodataImageAux_names _ _ _ ds pr h
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using ih

private theorem packRodataImage_names_nodup {ds : List LeanQbe.T.RodataDef}
    {pr : LeanQbe.T.PackedRodata} (h : LeanQbe.T.packRodataImage ds = .ok pr) :
    (pr.entries.map (·.name)).Nodup := by
  unfold LeanQbe.T.packRodataImage at h
  split at h; · cases h
  rename_i hnd
  split at h; · cases h
  have hnames := packRodataImageAux_names 1 ByteArray.empty [] ds pr h
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at hnames
  rw [hnames]
  simp only [Bool.not_eq_true'] at hnd
  have htrue : LeanQbe.T.listNodup (ds.map LeanQbe.T.RodataDef.name) = true := by
    cases hb : LeanQbe.T.listNodup (ds.map LeanQbe.T.RodataDef.name) <;> simp_all
  have rec_nodup : ∀ (xs : List String), LeanQbe.T.listNodup xs = true → xs.Nodup := by
    intro xs; induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons x rest ih =>
      intro h0
      simp only [LeanQbe.T.listNodup, Bool.and_eq_true, Bool.not_eq_true'] at h0
      refine List.nodup_cons.mpr ⟨?_, ih h0.2⟩
      intro hmem
      have hc : rest.contains x = true := List.contains_iff_mem.mpr hmem
      rw [h0.1] at hc; cases hc
  exact rec_nodup _ htrue

/-- End-to-end soundness of `assembleArm64Ro`: every code instruction in `dirs` decodes under
official Arm `ISA_A64_xml` (`ArmXmlSpec`) and satisfies `ArmMatchesKrakenPage` against
`blob.allLabels` (covering both `.text` labels and `.rodata` symbols for 4 KiB page-aligned
`ADRP + ADD :lo12:`), every pool entry is preserved verbatim, and
`blob.bytes.extract blob.roStart blob.bytes.size = blob.roBytes`. -/
public theorem assembleArm64Ro_sound (dirs : List Directive) (rodata : List LeanQbe.T.RodataDef)
    (choices : RelaxChoices) (blob : Arm64RoBlob)
    (h : assembleArm64Ro dirs rodata choices = .ok blob) :
    blob.codeEnd ≤ blob.poolStart ∧
    blob.poolStart + 8 * blob.poolEntries.length ≤ blob.roStart ∧
    blob.bytes.size = blob.roStart + blob.roBytes.size ∧
    blob.bytes.extract blob.roStart blob.bytes.size = blob.roBytes ∧
    blob.codeEnd % 4 = 0 ∧
    (blob.allLabels.map Prod.fst).Nodup ∧
    DirsBytesSoundPage choices blob.bytes (lookupLabel blob.allLabels) (lookupPoolAddrRo blob)
      dirs 0 ∧
    (∀ (s : Nat) (hs : s < blob.poolEntries.length),
      readU64LE blob.bytes (blob.poolStart + 8 * s) = blob.poolEntries[s]) := by
  unfold assembleArm64Ro at h; simp only [bind, Except.bind] at h
  cases hpk : LeanQbe.T.packRodataImage rodata with
  | error _ => simp [hpk] at h
  | ok packed =>
    simp only [hpk] at h
    cases h1 : pass1Aux choices dirs {} with
    | error _ => simp [h1] at h
    | ok st =>
      simp only [h1] at h
      let poolStart :=
        if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then st.pc + 4 else st.pc
      let poolEnd := poolStart + 8 * st.poolVals.size
      let roStart := LeanQbe.T.alignUp poolEnd (max 8 packed.maxAlign)
      let roLabels := packed.entries.map fun e => (e.name, roStart + e.offset)
      by_cases hCol : roLabels.any (fun p => st.labelsMap.contains p.1) = true
      · simp only [poolStart, poolEnd, roStart, roLabels, hCol, ↓reduceIte,
          throw, throwThe, MonadExceptOf.throw] at h
        cases h
      · have hnoCol : roLabels.any (fun p => st.labelsMap.contains p.1) = false :=
          Bool.eq_false_iff.mpr hCol
        simp only [poolStart, poolEnd, roStart, roLabels] at hnoCol
        simp only [hnoCol, Bool.false_eq_true, ↓reduceIte] at h
        have hinv0 : Pass1Inv {} :=
          ⟨by decide, List.nodup_nil, (fun _ _ hm => nomatch hm), fun l => by simp [lookupLabel]⟩
        have hinv := pass1Aux_inv choices dirs {} st hinv0 h1
        have hpinv := pass1Aux_poolInv choices dirs {} st ⟨List.nodup_nil, fun u => by simp⟩ h1
        rcases hinv with ⟨hpc4, hndRev, hoffsRev, hmapEq⟩
        split at h
        · contradiction
        · rename_i res h2
          rcases res with ⟨endPc, codeBuf⟩
          have ⟨hendPc, hcodeSz⟩ := pass1Aux_pc_eq choices (some _) dirs {} st _ _ ByteArray.empty
            codeBuf endPc h1 h2 rfl
          subst hendPc
          simp only [bne_self_eq_false, hcodeSz, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hpadSz :
              (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                else codeBuf).size = poolStart := by
            dsimp only [poolStart]
            cases (!st.poolVals.isEmpty && (st.pc % 8 != 0))
            · simp [hcodeSz]
            · simp [size_pushU32LE, hcodeSz]
          have hpoolBufSz :
              (emitPool st.poolVals.toList
                (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                  else codeBuf)).size = poolEnd := by
            rw [size_emitPool, hpadSz]; simp [poolEnd]
          have hroLe : poolEnd ≤ roStart := alignUp_ge_local poolEnd (max 8 packed.maxAlign)
          have hpreSz :
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                    else codeBuf)) (roStart - poolEnd)).size = roStart := by
            rw [size_appendZeroBytes, hpoolBufSz]; omega
          have hbytesSz :
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                    else codeBuf)) (roStart - poolEnd) ++ packed.bytes).size =
                roStart + packed.bytes.size := by
            rw [ByteArray.size_append, hpreSz]
          have hroExt :
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                    else codeBuf)) (roStart - poolEnd) ++ packed.bytes).extract roStart
                (roStart + packed.bytes.size) = packed.bytes := by
            have h1 := byteArray_extract_append_suffix
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                    else codeBuf)) (roStart - poolEnd))
              packed.bytes
            rwa [hpreSz] at h1
          have hndCode : (st.labelsRev.reverse.map Prod.fst).Nodup := by
            rw [List.map_reverse]
            exact List.pairwise_reverse.mpr (hndRev.imp fun hne => Ne.symm hne)
          have hndRo : (roLabels.map Prod.fst).Nodup := by
            have := packRodataImage_names_nodup hpk
            simpa [roLabels, List.map_map, Function.comp_def] using this
          have hdisjMap : ∀ p ∈ roLabels, st.labelsMap.contains p.1 = false := by
            intro p hp
            by_cases hc : st.labelsMap.contains p.1 = true
            · exact absurd (List.any_eq_true.mpr ⟨p, hp, hc⟩) hCol
            · exact Bool.eq_false_iff.mpr hc
          have hndAll : ((st.labelsRev.reverse ++ roLabels).map Prod.fst).Nodup := by
            rw [List.map_append, List.nodup_append]
            refine ⟨hndCode, hndRo, fun x hxCode y hyRo heq => ?_⟩
            subst heq
            obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hyRo
            obtain ⟨q, hqMem, hqEq⟩ := List.mem_map.mp hxCode
            have hlk := lookupLabel_of_mem_nodup hndCode hqMem
            rw [hqEq] at hlk
            have hget : st.labelsMap.get? p.1 = some q.2 := (hmapEq p.1).trans hlk
            have hcont : st.labelsMap.contains p.1 = true := by
              have h1 : st.labelsMap[p.1]? = some q.2 := hget
              rw [Std.HashMap.contains_eq_isSome_getElem?, h1]; rfl
            have hfalse := hdisjMap p hpMem
            rw [hcont] at hfalse; cases hfalse
          have hallMapEq : ∀ k,
              (roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap).get? k =
                lookupLabel (st.labelsRev.reverse ++ roLabels) k := by
            intro k
            rw [foldl_insert_get? roLabels st.labelsMap hndRo hdisjMap k, hmapEq k,
              lookupLabel_append]
          have hcodeLePool : st.pc ≤ poolStart := by
            dsimp only [poolStart]
            cases (!st.poolVals.isEmpty && (st.pc % 8 != 0)) <;> simp
          have hpoolLePoolEnd : poolStart ≤ poolEnd := by dsimp only [poolEnd]; omega
          have hreadFinal : ∀ off, off + 4 ≤ st.pc →
              readU32LE (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                    else codeBuf)) (roStart - poolEnd) ++ packed.bytes) off =
                readU32LE codeBuf off := by
            intro off hoff
            rw [readU32LE_append_lt _ _ (by rw [hpreSz]; omega)]
            rw [readU32LE_appendZeroBytes_lt _ _ (by rw [hpoolBufSz]; omega)]
            rw [readU32LE_emitPool_lt _ _ (by rw [hpadSz]; omega)]
            cases (!st.poolVals.isEmpty && (st.pc % 8 != 0))
            · rfl
            · exact readU32LE_pushU32LE_lt codeBuf 0#32 (by rw [hcodeSz]; omega)
          let finalBlob : Arm64RoBlob :=
            { core := LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64
                (LeanQbe.T.appendZeroBytes
                  (emitPool st.poolVals.toList
                    (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then
                      pushU32LE codeBuf 0#32
                      else codeBuf)) (roStart - poolEnd) ++ packed.bytes),
              codeEnd := st.pc,
              poolStart,
              needPadWord := !st.poolVals.isEmpty && (st.pc % 8 != 0),
              poolEntries := st.poolVals.toList,
              roStart,
              roBytes := packed.bytes,
              codeLabels := st.labelsRev.reverse,
              roEntries :=
                packed.entries.map fun e => (e.name, roStart + e.offset, e.size, e.align),
              allLabels := st.labelsRev.reverse ++ roLabels }
          have hcodeSound : DirsBytesSoundPage choices codeBuf
              (lookupLabel (st.labelsRev.reverse ++ roLabels))
              (lookupPoolAddrRo finalBlob) dirs 0 := by
            refine pass2Aux_sound choices st _ _ (some _) _ _
              (fun l off hm => lookupLabel_of_mem_nodup hndAll
                (List.mem_append_left _ (List.mem_reverse.mpr hm)))
              ?hrLbl ?hrPool ?hrPage dirs {} ByteArray.empty codeBuf st.pc h1 h2 rfl
            · intro pc l d hr
              change (match (roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap).get? l with
                | some tgtPc => Except.ok ((tgtPc : Int) - (pc : Int))
                | none => _) = Except.ok d at hr
              cases hg : (roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap).get? l with
              | none => rw [hg] at hr; cases hr
              | some tgt =>
                rw [hg] at hr; simp only [Except.ok.injEq] at hr
                exact ⟨tgt, (hallMapEq l).symm.trans hg, hr.symm⟩
            · intro pc expr d hr
              cases hev : evalConstInt expr with
              | error _ => simp [hev] at hr
              | ok v =>
                simp only [hev] at hr
                split at hr; · contradiction
                · rename_i slot hg
                  split at hr
                  · rename_i hslt
                    split at hr
                    · rename_i hequ
                      simp only [Except.ok.injEq] at hr
                      have heq' : st.poolVals[slot] = UInt64.ofBitVec (BitVec.ofInt 64 v) :=
                        beq_iff_eq.mp hequ
                      have hidx := idxOf?_getElem_of_nodup_pool st.poolVals hpinv.1 hslt heq'
                      refine ⟨v, rfl, poolStart + 8 * slot, ?_, ?_⟩
                      · simp [lookupPoolAddrRo, finalBlob, hidx]
                      · rw [← hr]
                        change Int.ofNat (poolStart + slot * 8) - Int.ofNat pc =
                          Int.ofNat (poolStart + 8 * slot) - Int.ofNat pc
                        rw [Nat.mul_comm]
                    · contradiction
                  · contradiction
            · intro pc rp l pg lo hopt hr
              simp only [Option.some.injEq] at hopt; subst hopt
              change (match (roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap).get? l with
                | some tgtPc =>
                  Except.ok (Int.ofNat (tgtPc / 4096) - Int.ofNat (pc / 4096), tgtPc % 4096)
                | none => _) = Except.ok (pg, lo) at hr
              cases hg : (roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap).get? l with
              | none => rw [hg] at hr; cases hr
              | some tgt =>
                rw [hg] at hr; simp only [Except.ok.injEq, Prod.mk.injEq] at hr
                exact ⟨tgt, (hallMapEq l).symm.trans hg, hr.1.symm, hr.2.symm⟩
          refine ⟨hcodeLePool, by change poolStart + 8 * st.poolVals.size ≤ roStart; exact hroLe,
            hbytesSz, ?_, hpc4, hndAll,
            dirsBytesSoundPage_ext choices codeBuf _ _ _ st.pc hreadFinal dirs {} st h1
              (Nat.le_refl _) hcodeSound,
            fun s hs => ?_⟩
          · dsimp only [Arm64RoBlob.bytes, LeanQbe.T.Asm.CodeBlob.mkChecked]
            rw [hbytesSz]; exact hroExt
          · dsimp only [Arm64RoBlob.bytes, LeanQbe.T.Asm.CodeBlob.mkChecked]
            have hs' : s < st.poolVals.size := by simpa using hs
            rw [readU64LE_append_lt _ _ (by rw [hpreSz]; dsimp only [poolEnd] at hroLe ⊢; omega)]
            rw [readU64LE_appendZeroBytes_lt _ _ (by rw [hpoolBufSz]; dsimp only [poolEnd]; omega)]
            have hslot := readU64LE_emitPool_slot st.poolVals.toList
              (if (!st.poolVals.isEmpty && (st.pc % 8 != 0)) = true then pushU32LE codeBuf 0#32
                else codeBuf) s hs
            rwa [hpadSz] at hslot

end LeanQbe.T.Arm64.AsmV2
