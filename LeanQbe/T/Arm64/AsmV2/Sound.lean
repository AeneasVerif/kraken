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

open Kraken.AArch64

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

private theorem resolveAddSubImm12_uimm {c : ConstExpr} {imm12 : Nat}
    {shift : ImmShift} {labels : String → Option Nat}
    (h : resolveUImm "add/sub imm12" 4096 c = .ok imm12) :
    imm12 < 4096 ∧
      ((∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat imm12) ∨
       (shift = .S0 ∧ ∃ l tgtPc, c = .lo12 (.label l) ∧ labels l = some tgtPc ∧
         imm12 = tgtPc % 4096)) :=
  let ⟨hlt, v, hv, hveq⟩ := resolveUImm_sound h
  ⟨hlt, Or.inl ⟨v, hv, hveq⟩⟩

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
      cases hgp : resolvePage? with
      | none =>
        rw [hgp] at h
        exact resolveAddSubImm12_uimm h
      | some rp =>
        rw [hgp] at h
        cases shift with
        | S12 => exact resolveAddSubImm12_uimm h
        | S0 =>
          change Except.bind (rp l) _ = .ok imm12 at h
          cases hrp : rp l with
          | error _ => rw [hrp] at h; cases h
          | ok pair =>
            rcases pair with ⟨pg, lo⟩
            rw [hrp] at h; dsimp only [Except.bind] at h
            by_cases hlt : lo < 4096
            · simp only [hlt, ↓reduceIte] at h
              injection h with h; subst h
              obtain ⟨tgtPc, hlab, _, hlo⟩ := hPage rp l pg lo hgp hrp
              exact ⟨hlt, Or.inr ⟨rfl, l, tgtPc, rfl, hlab, hlo⟩⟩
            · simp only [hlt, ↓reduceIte] at h; cases h
    | int64 _ | after_current_instruction
    | add _ _ | sub _ _ | pg_hi21 _ | lo12 _ =>
      exact resolveAddSubImm12_uimm h
  | label _ | int64 _ | after_current_instruction
  | add _ _ | sub _ _ | pg_hi21 _ =>
    exact resolveAddSubImm12_uimm h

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
    rcases im with ⟨immE, sh⟩
    change Except.bind (resolveAddSubImm12 resolvePage? sh immE) _ = .ok (row, env) at h
    cases hu : resolveAddSubImm12 resolvePage? sh immE with
    | error _ => rw [hu] at h; cases h
    | ok imm12 =>
      rw [hu] at h
      have ⟨hlt, hmatch⟩ := resolveAddSubImm12_sound hPage hu
      rcases himm w with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
      refine ⟨_, hdec, hw, rfl, rfl, hop, rfl, ?_⟩
      rcases hmatch with ⟨v, hv, hveq⟩ | ⟨hsh, l, tgtPc, himmEq, hlab, hlo⟩
      · exact Or.inl ⟨v, hv, hveq⟩
      · exact Or.inr ⟨hsh, l, tgtPc, himmEq, hlab, hlo⟩
  | ext er =>
    rcases er with ⟨reg, ext⟩
    change (if (reg.w != expectedExtRegWidth w ext.type) = true then _ else _) =
      Except.ok (row, env) at h
    cases hwm : (reg.w != expectedExtRegWidth w ext.type) with
    | true => rw [hwm] at h; cases h
    | false =>
      rw [hwm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hweq : reg.w = expectedExtRegWidth w ext.type := by
        cases hq : reg.w == expectedExtRegWidth w ext.type
        · change (!(reg.w == expectedExtRegWidth w ext.type)) = false at hwm
          rw [hq] at hwm; cases hwm
        · exact regWidth_eq_of_beq hq
      rcases hext w with ⟨r, hf, hop, hw, hfields, hcond⟩
      have ha4 := extendAmtCode_le4 ext.amount
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
        (by rw [hcond]; exact decide_eq_true ha4)
      exact ⟨_, hdec, hw, rfl, rfl, hop, hweq, rfl, rfl, rfl⟩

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
  change Except.bind (evalConstInt c) _ = .ok (row, env) at h
  cases hc : evalConstInt c with
  | error _ => rw [hc] at h; cases h
  | ok v =>
    rw [hc] at h
    cases w
    · dsimp only [Except.bind] at h
      cases he : encodeLogicalImm .W32 ((BitVec.ofInt 64 v).setWidth 32 |>.setWidth 64) with
      | none => rw [he] at h; cases h
      | some triple =>
        rcases triple with ⟨n, immr, imms⟩; rw [he] at h
        have hdb := decodeBitMask_encodeLogicalImm .W32 _ n immr imms he
        have hn0 := encodeLogicalImm_w32_n_zero _ n immr imms he; subst hn0
        rcases hrow32 with ⟨r, hf, hop, hw, hfields, hcond⟩
        have hdb' : decodeBitMask .W32 0#1 (BitVec.ofNat 6 immr.toNat)
            (BitVec.ofNat 6 imms.toNat) =
            some ((BitVec.ofInt 64 v).setWidth 32 |>.setWidth 64) := by
          simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hdb
        have hcondOk : evalCond r.cond
            [(.immr, immr.toNat), (.imms, imms.toNat), (.rn, rnCode), (.rd, rdCode)] = true := by
          rw [hcond]
          change (decodeBitMask .W32 0#1 (BitVec.ofNat 6 immr.toNat)
            (BitVec.ofNat 6 imms.toNat)).isSome = true
          rw [hdb']; rfl
        have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) hcondOk
        exact ⟨_, hdec, hop, hw, rfl, rfl, v, hc, hdb'⟩
    · dsimp only [Except.bind] at h
      cases he : encodeLogicalImm .W64 (BitVec.ofInt 64 v) with
      | none => rw [he] at h; cases h
      | some triple =>
        rcases triple with ⟨n, immr, imms⟩; rw [he] at h
        have hdb := decodeBitMask_encodeLogicalImm .W64 _ n immr imms he
        rcases hrow64 with ⟨r, hf, hop, hw, hfields, hcond⟩
        have hdb' : decodeBitMask .W64 (BitVec.ofNat 1 n.toNat) (BitVec.ofNat 6 immr.toNat)
            (BitVec.ofNat 6 imms.toNat) = some (BitVec.ofInt 64 v) := by
          simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hdb
        have hcondOk : evalCond r.cond [(.n, n.toNat), (.immr, immr.toNat),
            (.imms, imms.toNat), (.rn, rnCode), (.rd, rdCode)] = true := by
          rw [hcond]
          change (decodeBitMask .W64 (BitVec.ofNat 1 n.toNat) (BitVec.ofNat 6 immr.toNat)
            (BitVec.ofNat 6 imms.toNat)).isSome = true
          rw [hdb']; rfl
        have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) hcondOk
        exact ⟨_, hdec, hop, hw, rfl, rfl, v, hc, hdb'⟩

private theorem selectShiftReg_sound {op : ArmXmlOp} {allowRor : Bool}
    (hrow : ∀ w, ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.shift, 22, 2⟩, ⟨.rm, 16, 5⟩, ⟨.imm6, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = if allowRor then (if w == .W32 then .imm6Lt32 else .none) else .shiftNoRor w)
    {w : RegWidth} {rd rn : RegOrZr w} {sr : ShiftRegExpr w}
    {row : ArmXmlRow} {env : FieldEnv}
    (h : selectShiftReg op allowRor rd rn sr = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      shiftRegMatches op allowRor rd rn sr dec := by
  change (if (!allowRor && sr.shift == .ROR) = true then _
    else if (sr.amount.toInt < 0 || sr.amount.toInt >= Int.ofNat w.bits) = true then _
    else _) = Except.ok (row, env) at h
  cases hror : (!allowRor && sr.shift == .ROR) with
  | true => rw [hror] at h; cases h
  | false =>
    rw [hror] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hrg : (sr.amount.toInt < 0 || sr.amount.toInt >= Int.ofNat w.bits) with
    | true => rw [hrg] at h; cases h
    | false =>
      rw [hrg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
        Int.ofNat_eq_natCast] at hrg
      have ha_lo : 0 ≤ sr.amount.toInt := by omega
      have ha_hi : sr.amount.toInt < (w.bits : Int) := by omega
      have ha_nat : sr.amount.toInt.toNat < w.bits := by omega
      have hwb : w.bits ≤ 64 := by cases w <;> decide
      rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hnoror : allowRor = false → sr.shift ≠ .ROR := by
        intro ha hs; subst ha; rw [hs] at hror; cases hror
      have hcondOk : evalCond r.cond
          [(.shift, shiftTypeCode sr.shift), (.rm, regZrCode sr.reg),
           (.imm6, sr.amount.toInt.toNat), (.rn, regZrCode rn), (.rd, regZrCode rd)] = true := by
        rw [hcond]
        cases allowRor
        · have hne : sr.shift ≠ .ROR := hnoror rfl
          have hshne : shiftTypeCode sr.shift ≠ 3 := by
            cases hs : sr.shift with
            | LSL | LSR | ASR => decide
            | ROR => exact False.elim (hne hs)
          cases w
          · change (shiftTypeCode sr.shift != 3 &&
              (false || decide (sr.amount.toInt.toNat < 32))) = true
            rw [Bool.false_or, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨hshne, ha_nat⟩
          · change (shiftTypeCode sr.shift != 3 && (true || _)) = true
            rw [Bool.true_or, Bool.and_true, bne_iff_ne]
            exact hshne
        · cases w
          · change decide (sr.amount.toInt.toNat < 32) = true
            exact decide_eq_true ha_nat
          · rfl
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) hcondOk
      exact ⟨_, hdec, hop, hw, hnoror, rfl, rfl, rfl, rfl, ha_nat,
        by change sr.amount.toInt = (sr.amount.toInt.toNat : Int); omega⟩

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
  rcases a with ⟨base, offA⟩
  cases offA with
  | reg _ => cases h
  | imm im =>
    rcases im with ⟨immE, idx⟩
    let t1 := regZrCode rt1
    let t2 := regZrCode rt2
    let rn := regSpCode base
    change (if (isLoad && t1 == t2) = true then _
      else if (idx.isSome && rn != 31 && (t1 == rn || t2 == rn)) = true then _
      else _) = Except.ok (row, env) at h
    cases hldp : (isLoad && t1 == t2) with
    | true => rw [hldp] at h; cases h
    | false =>
      rw [hldp] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hldpNe : isLoad = true → t1 ≠ t2 := by
        intro hl heq
        have hb : (isLoad && t1 == t2) = true := by
          rw [hl, Bool.true_and, beq_iff_eq]; exact heq
        rw [hb] at hldp; cases hldp
      cases hwb : (idx.isSome && rn != 31 && (t1 == rn || t2 == rn)) with
      | true => rw [hwb] at h; cases h
      | false =>
        rw [hwb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hwbNe : idx.isSome = true → rn ≠ 31 → t1 ≠ rn ∧ t2 ≠ rn := by
          intro hi hrn
          have hne31 : (rn != 31) = true := bne_iff_ne.mpr hrn
          rw [hi, hne31, Bool.true_and, Bool.true_and, Bool.or_eq_false_iff,
            beq_eq_false_iff_ne, beq_eq_false_iff_ne] at hwb
          exact hwb
        change Except.bind (evalConstInt immE) _ = Except.ok (row, env) at h
        cases hev : evalConstInt immE with
        | error _ => rw [hev] at h; cases h
        | ok off =>
          rw [hev] at h; dsimp only [Except.bind] at h
          let sc : Nat := if w == .W64 then 8 else 4
          change (if (off % Int.ofNat sc != 0) = true then _
            else Except.bind (checkSignedBits "pair offset" 7 (off / Int.ofNat sc)) _) =
            Except.ok (row, env) at h
          cases hmod : (off % Int.ofNat sc != 0) with
          | true => rw [hmod] at h; cases h
          | false =>
            rw [hmod] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hrem : off % Int.ofNat sc = 0 := by
              cases hq : off % Int.ofNat sc == 0
              · change (!(off % Int.ofNat sc == 0)) = false at hmod
                rw [hq] at hmod; cases hmod
              · exact beq_iff_eq.mp hq
            cases hchk : checkSignedBits "pair offset" 7 (off / Int.ofNat sc) with
            | error _ => rw [hchk] at h; cases h
            | ok imm7 =>
              rw [hchk] at h
              have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) hchk
              have hrowIdx : ∃ r, findRow (pairMemOpForIndex offOp preOp postOp idx) w = some r ∧
                  r.op = pairMemOpForIndex offOp preOp postOp idx ∧ r.width = w ∧
                  r.fields = [⟨.imm7, 15, 7⟩, ⟨.rt2, 10, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧
                  r.cond = (match idx with
                    | none => if isLoad then .ldpNoOverlap else .none
                    | some _ => if isLoad then .ldpWbNoOverlap else .stpWbNoOverlap) := by
                cases idx with
                | none => exact hoff w
                | some i => cases i with | Pre => exact hpre w | Post => exact hpost w
              rcases hrowIdx with ⟨r, hf, hop, hw, hfields, hcond⟩
              have hcondOk : evalCond r.cond
                  [(.imm7, imm7), (.rt2, t2), (.rn, rn), (.rt, t1)] = true := by
                rw [hcond]
                cases idx with
                | none =>
                  cases isLoad with
                  | false => rfl
                  | true =>
                    change (t1 != t2) = true
                    exact bne_iff_ne.mpr (hldpNe rfl)
                | some _ =>
                  cases isLoad with
                  | false =>
                    change (rn == 31 || (t1 != rn && t2 != rn)) = true
                    rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
                    by_cases hrn : rn = 31
                    · exact Or.inl hrn
                    · exact Or.inr (hwbNe rfl hrn)
                  | true =>
                    change (t1 != t2 && (rn == 31 || (t1 != rn && t2 != rn))) = true
                    rw [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq,
                      Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
                    refine ⟨hldpNe rfl, ?_⟩
                    by_cases hrn : rn = 31
                    · exact Or.inl hrn
                    · exact Or.inr (hwbNe rfl hrn)
              have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) hcondOk
              have hmul : off = signedPairDelta sc imm7 := by
                unfold signedPairDelta; rw [hse]
                simp only [Int.ofNat_eq_natCast] at hrem ⊢
                have hpos : sc = 8 ∨ sc = 4 := by
                  dsimp only [sc]; cases w
                  · exact Or.inr rfl
                  · exact Or.inl rfl
                rcases hpos with hsc | hsc <;> (rw [hsc] at hse hrem ⊢; omega)
              exact ⟨_, hdec, hw, rfl, rfl, rfl, hldpNe, immE, idx, off, rfl, hwbNe, hop, hev,
                hmul⟩

private theorem encodeMemSBit_sound {scale sBit : Nat} {amt : MemExtendAmount}
    (hscale : scale = 1 ∨ scale = 2 ∨ scale = 4 ∨ scale = 8)
    (h : encodeMemSBit scale amt = .ok sBit) :
    sBit < 2 ∧ memExtendSBitMatches scale sBit amt := by
  (rcases hscale with rfl | rfl | rfl | rfl <;> cases amt <;> cases h) <;>
    first | exact ⟨by decide, rfl⟩ | exact ⟨by decide, Or.inr rfl⟩

private theorem selectMemScalar_sound (posOp regOp : ArmXmlOp) (w : RegWidth) (scale : Nat)
    {rtCode : Nat}
    (hpos : ∃ r, findRow posOp w = some r ∧ r.op = posOp ∧ r.width = w ∧
      r.fields = [⟨.imm12, 10, 12⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧ r.cond = .none)
    (hreg : ∃ r, findRow regOp w = some r ∧ r.op = regOp ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.option, 13, 3⟩, ⟨.sBit, 12, 1⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧
      r.cond = .memExtOpt)
    (hscale : scale = 1 ∨ scale = 2 ∨ scale = 4 ∨ scale = 8) (hrt : rtCode < 32)
    {a : AddrExpr} {row : ArmXmlRow} {env : FieldEnv}
    (h : selectMemScalar posOp regOp w scale rtCode a = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      memScalarMatches posOp regOp w scale rtCode a dec := by
  have hscalePos : 0 < scale := by rcases hscale with rfl | rfl | rfl | rfl <;> decide
  rcases a with ⟨base, offA⟩
  cases offA with
  | imm im =>
    rcases im with ⟨immE, idx⟩
    cases idx with
    | some _ => cases h
    | none =>
      change Except.bind (evalConstInt immE) _ = .ok (row, env) at h
      cases hev : evalConstInt immE with
      | error _ => rw [hev] at h; cases h
      | ok off =>
        rw [hev] at h; dsimp only [Except.bind] at h
        let maxOff : Int := Int.ofNat (4095 * scale)
        change (if (off < 0 || off > maxOff || off % Int.ofNat scale != 0) = true then _
          else _) = Except.ok (row, env) at h
        cases hbad : (off < 0 || off > maxOff || off % Int.ofNat scale != 0) with
        | true => rw [hbad] at h; cases h
        | false =>
          rw [hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not,
            decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad
          have hge0 : 0 ≤ off := by omega
          have hle : off ≤ Int.ofNat (4095 * scale) := by
            dsimp only [maxOff] at hbad; omega
          have hmod : off % Int.ofNat scale = 0 := hbad.2
          rcases hpos with ⟨r, hf, hop, hw, hfields, hcond⟩
          have hdiv : off.toNat / scale < 4096 := by
            simp only [Int.ofNat_eq_natCast] at hle
            have hmul : off.toNat ≤ 4095 * scale := by omega
            exact Nat.lt_succ_of_le ((Nat.div_le_iff_le_mul_add_pred hscalePos).mpr (by omega))
          have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
          have hrec : off = Int.ofNat (off.toNat / scale * scale) := by
            simp only [Int.ofNat_eq_natCast] at hmod ⊢
            have hoffN : (off.toNat : Int) = off := by omega
            have hmodI : ((off.toNat % scale : Nat) : Int) = 0 := by
              rw [Int.natCast_emod, hoffN]; exact hmod
            have hm : off.toNat % scale = 0 := Int.ofNat.inj hmodI
            have hd := Nat.div_add_mod off.toNat scale
            rw [hm, Nat.add_zero, Nat.mul_comm] at hd; omega
          exact ⟨_, hdec, hw, rfl, Or.inl ⟨hop, rfl, immE, off, rfl, hev, hrec⟩⟩
  | reg re =>
    rcases re with ⟨reg, ext⟩
    change (if (reg.w != expectedMemRegWidth ext.type) = true then _
      else Except.bind (encodeMemSBit scale ext.amount) _) = Except.ok (row, env) at h
    cases hwm : (reg.w != expectedMemRegWidth ext.type) with
    | true => rw [hwm] at h; cases h
    | false =>
      rw [hwm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hweq : reg.w = expectedMemRegWidth ext.type := by
        cases hq : reg.w == expectedMemRegWidth ext.type
        · change (!(reg.w == expectedMemRegWidth ext.type)) = false at hwm
          rw [hq] at hwm; cases hwm
        · exact regWidth_eq_of_beq hq
      cases hs : encodeMemSBit scale ext.amount with
      | error _ => rw [hs] at h; cases h
      | ok sBit =>
        rw [hs] at h
        have ⟨hs2, hsMatch⟩ := encodeMemSBit_sound hscale hs
        have ⟨hopt8, hoptOk⟩ := memExtendTypeCode_mem ext.type
        rcases hreg with ⟨r, hf, hop, hw, hfields, hcond⟩
        have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
          (by rw [hcond]; exact hoptOk)
        exact ⟨_, hdec, hw, rfl, Or.inr ⟨hop, rfl, reg, ext, rfl, hweq, rfl, rfl, hsMatch⟩⟩

private theorem selectMemUnscaled_sound (op : ArmXmlOp) (w : RegWidth) {rtCode : Nat}
    (hrow : ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.imm9, 12, 9⟩, ⟨.rn, 5, 5⟩, ⟨.rt, 0, 5⟩] ∧ r.cond = .none)
    (hrt : rtCode < 32) {u : UnscaledAddrExpr} {row : ArmXmlRow} {env : FieldEnv}
    (h : selectMemUnscaled op w rtCode u = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      memUnscaledMatches op w rtCode u dec := by
  change Except.bind (evalConstInt u.imm) _ = .ok (row, env) at h
  cases hev : evalConstInt u.imm with
  | error _ => rw [hev] at h; cases h
  | ok off =>
    rw [hev] at h; dsimp only [Except.bind] at h
    cases hchk : checkSignedBits "unscaled mem offset" 9 off with
    | error _ => rw [hchk] at h; cases h
    | ok imm9 =>
      rw [hchk] at h
      have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) hchk
      rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
      exact ⟨_, hdec, hop, hw, rfl, rfl, off, hev, hse.symm⟩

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
    change Except.bind (resolveLabel l) _ = .ok raw at h
    cases hr : resolveLabel l with
    | error _ => rw [hr] at h; cases h
    | ok delta =>
      rw [hr] at h; dsimp only [Except.bind] at h
      have ⟨tgtPc, hlab, hdelta⟩ := hLbl l delta hr
      have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
      refine ⟨hlt, tgtPc, hlab, ?_⟩
      unfold signedAdrDelta; rw [hrec, hse, hdelta]; omega
  | int64 i =>
    have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
    refine ⟨hlt, ?_⟩
    show signedAdrDelta (raw / 4) (raw % 4) = i.toInt
    unfold signedAdrDelta; rw [hrec, hse]
  | after_current_instruction
  | add _ _ | sub _ _ | pg_hi21 _ | lo12 _ =>
    cases h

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
    change (if (i.toInt % 4096 != 0) = true then _
      else checkSignedBits "ADRP" 21 (i.toInt / 4096)) = Except.ok raw at h
    cases hmod : (i.toInt % 4096 != 0) with
    | true => rw [hmod] at h; cases h
    | false =>
      rw [hmod] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hrem : i.toInt % 4096 = 0 := bne_eq_false_iff_eq.mp hmod
      have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
      refine ⟨hlt, ?_⟩
      show signedAdrDelta (raw / 4) (raw % 4) * 4096 = i.toInt
      unfold signedAdrDelta; rw [hrec, hse]; omega
  | label l =>
    cases hgp : resolvePage? with
    | none => rw [hgp] at h; cases h
    | some rp =>
      rw [hgp] at h
      change Except.bind (rp l) _ = .ok raw at h
      cases hrp : rp l with
      | error _ => rw [hrp] at h; cases h
      | ok pair =>
        rcases pair with ⟨pg, lo⟩
        rw [hrp] at h; dsimp only [Except.bind] at h
        have ⟨hlt, hse⟩ := checkSignedBits_sound (by omega) h
        obtain ⟨tgtPc, hlab, hpg, _⟩ := hPage rp l pg lo hgp hrp
        refine ⟨hlt, tgtPc, hlab, ?_⟩
        unfold signedAdrDelta; rw [hrec, hse, hpg]
  | after_current_instruction
  | add _ _ | sub _ _ | pg_hi21 _ | lo12 _ =>
    cases h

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
  change Except.bind (resolveUImm name 65536 c) _ = .ok (row, env) at h
  cases hu : resolveUImm name 65536 c with
  | error _ => rw [hu] at h; cases h
  | ok imm16 =>
    rw [hu] at h; dsimp only [Except.bind] at h
    have ⟨hlt, v, hv, hveq⟩ := resolveUImm_sound hu
    have hsh := movShiftCode_lt sh
    cases w
    · rcases h32 with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
      exact ⟨_, hdec, hop, hw, rfl, rfl, v, hv, hveq⟩
    · rcases h64 with ⟨r, hf, hop, hw, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
      exact ⟨_, hdec, hop, hw, rfl, rfl, v, hv, hveq⟩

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
  change (if (immr >= w.bits || imms >= w.bits) = true then _ else _) = Except.ok (row, env) at h
  cases hrg : (immr >= w.bits || imms >= w.bits) with
  | true => rw [hrg] at h; cases h
  | false =>
    rw [hrg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hrg
    have hwb : w.bits ≤ 64 := by cases w <;> decide
    rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
      (by
        rw [hcond]
        cases w
        · change (decide (immr < 32) && decide (imms < 32)) = true
          change ¬immr ≥ 32 ∧ ¬imms ≥ 32 at hrg
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
        · rfl)
    exact ⟨_, hdec, hop, hw, rfl, rfl, rfl, rfl, by omega, by omega⟩

private theorem selectExtr_sound
    (hrow : ∀ w, ∃ r, findRow .extr w = some r ∧ r.op = .extr ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.imms, 10, 6⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧
      r.cond = if w == .W32 then .immsLt32 else .none)
    {w : RegWidth} {rd rn rm : RegOrZr w} {lsb : Nat} {row : ArmXmlRow} {env : FieldEnv}
    (h : (do if lsb >= w.bits then throw "EXTR lsb out of range"
             emitRow .extr w [(.rm, regZrCode rm), (.imms, lsb),
               (.rn, regZrCode rn), (.rd, regZrCode rd)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = .extr ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
      dec.vals.fget .imms = lsb ∧ lsb < w.bits := by
  by_cases hrg : lsb ≥ w.bits
  · simp only [hrg, ↓reduceIte] at h; cases h
  · simp only [hrg, ↓reduceIte] at h
    have hwb : w.bits ≤ 64 := by cases w <;> decide
    rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields)
      (by
        rw [hcond]
        cases w
        · change decide (lsb < 32) = true
          change ¬lsb ≥ 32 at hrg
          exact decide_eq_true (by omega)
        · rfl)
    exact ⟨_, hdec, hop, hw, rfl, rfl, rfl, rfl, by omega⟩

private theorem selectPcRel21_sound (op : ArmXmlOp)
    (hrow : ∃ r, findRow op .W64 = some r ∧ r.op = op ∧ r.width = .W64 ∧
      r.fields = [⟨.immlo, 29, 2⟩, ⟨.immhi, 5, 19⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {dst : RegOrZr w} {res : Except String Nat} {P : Nat → Nat → Prop}
    (hres : ∀ raw, res = .ok raw → raw < 2 ^ 21 ∧ P (raw / 4) (raw % 4))
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do let raw ← res
             emitRow op .W64 [(.immlo, raw % 4), (.immhi, raw / 4), (.rd, regZrCode dst)]) =
      .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
      P (dec.vals.fget .immhi) (dec.vals.fget .immlo) := by
  change Except.bind res _ = .ok (row, env) at h
  cases ht : res with
  | error _ => rw [ht] at h; cases h
  | ok raw =>
    rw [ht] at h; dsimp only [Except.bind] at h
    have ⟨hlt, hm⟩ := hres raw ht
    rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h
      (by
        rw [hfields]
        exact SlotsFit.cons rfl (by dsimp only; omega)
          (.cons rfl (by dsimp only; omega) (.cons rfl (regZrCode_lt32 _) .nil)))
      (by rw [hcond]; rfl)
    exact ⟨_, hdec, hop, hw, rfl, hm⟩

private theorem selectBranch26_sound (op : ArmXmlOp)
    (hrow : ∃ r, findRow op .W64 = some r ∧ r.op = op ∧ r.width = .W64 ∧
      r.fields = [⟨.imm26, 0, 26⟩] ∧ r.cond = .none)
    {pc : Nat} {tgt : ConstExpr} {name : String}
    {resolveLabel : String → Except String Int} {labels : String → Option Nat}
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do emitRow op .W64 [(.imm26, ← resolveTarget name 26 resolveLabel tgt)]) =
      .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ pcRelTargetMatches 26 (dec.vals.fget .imm26) pc labels tgt := by
  change Except.bind (resolveTarget name 26 resolveLabel tgt) _ = .ok (row, env) at h
  cases ht : resolveTarget name 26 resolveLabel tgt with
  | error _ => rw [ht] at h; cases h
  | ok imm26 =>
    rw [ht] at h; dsimp only [Except.bind] at h
    have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
    rcases hrow with ⟨r, hf, hop, _, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
    exact ⟨_, hdec, hop, hm⟩

private theorem selectBCond_sound
    (hrow : ∃ r, findRow .bCond .W64 = some r ∧ r.op = .bCond ∧ r.width = .W64 ∧
      r.fields = [⟨.imm19, 5, 19⟩, ⟨.cond, 0, 4⟩] ∧ r.cond = .none)
    {cc : CondCode} {pc : Nat} {tgt : ConstExpr}
    {resolveLabel : String → Except String Int} {labels : String → Option Nat}
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do let imm19 ← resolveTarget "B_cond" 19 resolveLabel tgt
             emitRow .bCond .W64 [(.imm19, imm19), (.cond, condCode cc)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = .bCond ∧ dec.vals.fget .cond = condCode cc ∧
      pcRelTargetMatches 19 (dec.vals.fget .imm19) pc labels tgt := by
  change Except.bind (resolveTarget "B_cond" 19 resolveLabel tgt) _ = .ok (row, env) at h
  cases ht : resolveTarget "B_cond" 19 resolveLabel tgt with
  | error _ => rw [ht] at h; cases h
  | ok imm19 =>
    rw [ht] at h; dsimp only [Except.bind] at h
    have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
    rcases hrow with ⟨r, hf, hop, _, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
    exact ⟨_, hdec, hop, rfl, hm⟩

private theorem selectCbz_sound (op : ArmXmlOp) (w : RegWidth)
    (hrow : ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] ∧ r.cond = .none)
    {rt : RegOrZr w} {pc : Nat} {tgt : ConstExpr} {name : String}
    {resolveLabel : String → Except String Int} {labels : String → Option Nat}
    (hLbl : ∀ l d, resolveLabel l = .ok d →
      ∃ tgtPc : Nat, labels l = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do let imm19 ← resolveTarget name 19 resolveLabel tgt
             emitRow op w [(.imm19, imm19), (.rt, regZrCode rt)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
      pcRelTargetMatches 19 (dec.vals.fget .imm19) pc labels tgt := by
  change Except.bind (resolveTarget name 19 resolveLabel tgt) _ = .ok (row, env) at h
  cases ht : resolveTarget name 19 resolveLabel tgt with
  | error _ => rw [ht] at h; cases h
  | ok imm19 =>
    rw [ht] at h; dsimp only [Except.bind] at h
    have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
    rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
    exact ⟨_, hdec, hop, hw, rfl, hm⟩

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
  by_cases hrg : bit ≥ w.bits
  · simp only [hrg, ↓reduceIte] at h; cases h
  · simp only [hrg, ↓reduceIte] at h
    have hlt64 : bit < 64 := by
      cases w
      · change ¬bit ≥ 32 at hrg; omega
      · change ¬bit ≥ 64 at hrg; omega
    change Except.bind (resolveTarget name 14 resolveLabel tgt) _ = Except.ok (row, env) at h
    cases ht : resolveTarget name 14 resolveLabel tgt with
    | error _ => rw [ht] at h; cases h
    | ok imm14 =>
      rw [ht] at h
      have ⟨hlt, hm⟩ := resolveTarget_sound (by omega) hLbl ht
      rcases hrow with ⟨r, hf, hop, _, hfields, hcond⟩
      have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
      exact ⟨_, hdec, hop, hlt64,
        fun hw => by subst hw; change ¬bit ≥ 32 at hrg; omega,
        by change bit / 32 * 32 + bit % 32 = bit; omega, rfl, hm⟩

private theorem selectBrReg_sound (op : ArmXmlOp)
    (hrow : ∃ r, findRow op .W64 = some r ∧ r.op = op ∧ r.width = .W64 ∧
      r.fields = [⟨.rn, 5, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {rn : RegOrZr w} {row : ArmXmlRow} {env : FieldEnv}
    (h : emitRow op .W64 [(.rn, regZrCode rn)] = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.vals.fget .rn = regZrCode rn := by
  rcases hrow with ⟨r, hf, hop, _, hfields, hcond⟩
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
  exact ⟨_, hdec, hop, rfl⟩

private theorem selectLoadLit_sound (op : ArmXmlOp) (w : RegWidth)
    (hrow : ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.imm19, 5, 19⟩, ⟨.rt, 0, 5⟩] ∧ r.cond = .none)
    {w1 : RegWidth} {rt : RegOrZr w1} {l : Literal} {pc : Nat}
    {resolveLabel : String → Except String Int}
    {resolvePool : ConstExpr → Except String Int}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (hLbl : ∀ s d, resolveLabel s = .ok d →
      ∃ tgtPc : Nat, labels s = some tgtPc ∧ d = (tgtPc : Int) - (pc : Int))
    (hPool : ∀ expr d, resolvePool expr = .ok d →
      ∃ v : Int, evalConstInt expr = .ok v ∧
        ∃ addr : Nat, poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
          d = (addr : Int) - (pc : Int))
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do let imm19 ← resolveLitTarget resolveLabel resolvePool l
             emitRow op w [(.imm19, imm19), (.rt, regZrCode rt)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
      litTargetMatches (dec.vals.fget .imm19) pc labels poolAddr l := by
  change Except.bind (resolveLitTarget resolveLabel resolvePool l) _ = .ok (row, env) at h
  cases ht : resolveLitTarget resolveLabel resolvePool l with
  | error _ => rw [ht] at h; cases h
  | ok imm19 =>
    rw [ht] at h; dsimp only [Except.bind] at h
    have ⟨hlt, hm⟩ := resolveLitTarget_sound hLbl hPool ht
    rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
    exact ⟨_, hdec, hop, hw, rfl, hm⟩

private theorem selectCcmpReg_sound (w : RegWidth)
    (hrow : ∃ r, findRow .ccmpReg w = some r ∧ r.op = .ccmpReg ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] ∧ r.cond = .none)
    {rn rm : RegOrZr w} {nzcv : Nat} {cc : CondCode} {row : ArmXmlRow} {env : FieldEnv}
    (h : (do if nzcv >= 16 then throw "CCMP_reg nzcv out of range"
             emitRow .ccmpReg w [(.rm, regZrCode rm), (.cond, condCode cc),
               (.rn, regZrCode rn), (.nzcv, nzcv)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = .ccmpReg ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
      dec.vals.fget .rm = regZrCode rm ∧ dec.vals.fget .cond = condCode cc ∧
      dec.vals.fget .nzcv = nzcv ∧ nzcv < 16 := by
  by_cases hrg : nzcv ≥ 16
  · simp only [hrg, ↓reduceIte] at h; cases h
  · simp only [hrg, ↓reduceIte] at h
    rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
    exact ⟨_, hdec, hop, hw, rfl, rfl, rfl, rfl, by omega⟩

private theorem selectCcmpImm_sound (op : ArmXmlOp) (w : RegWidth)
    (hrow : ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.imm5, 16, 5⟩, ⟨.cond, 12, 4⟩, ⟨.rn, 5, 5⟩, ⟨.nzcv, 0, 4⟩] ∧ r.cond = .none)
    {rn : RegOrZr w} {imm5 nzcv : Nat} {cc : CondCode} {msg : String}
    {row : ArmXmlRow} {env : FieldEnv}
    (h : (do if imm5 >= 32 || nzcv >= 16 then throw msg
             emitRow op w [(.imm5, imm5), (.cond, condCode cc),
               (.rn, regZrCode rn), (.nzcv, nzcv)]) = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
      dec.vals.fget .imm5 = imm5 ∧ dec.vals.fget .cond = condCode cc ∧
      dec.vals.fget .nzcv = nzcv ∧ imm5 < 32 ∧ nzcv < 16 := by
  change (if (imm5 >= 32 || nzcv >= 16) = true then _ else _) = Except.ok (row, env) at h
  cases hrg : (imm5 >= 32 || nzcv >= 16) with
  | true => rw [hrg] at h; cases h
  | false =>
    rw [hrg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at hrg
    rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
    have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
    exact ⟨_, hdec, hop, hw, rfl, rfl, rfl, rfl, by omega, by omega⟩

private theorem selectDp3Reg_sound (op : ArmXmlOp) (w : RegWidth)
    (hrow : ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.rm, 16, 5⟩, ⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w1 w2 w3 : RegWidth} {rd : RegOrZr w1} {rn : RegOrZr w2} {rm : RegOrZr w3}
    {row : ArmXmlRow} {env : FieldEnv}
    (h : emitRow op w [(.rm, regZrCode rm), (.rn, regZrCode rn), (.rd, regZrCode rd)] =
      .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm := by
  rcases hrow with ⟨r, hf, hop, hw, hfields, hcond⟩
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
  exact ⟨_, hdec, hop, hw, rfl, rfl, rfl⟩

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
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
  exact ⟨_, hdec, hop, hw, rfl, rfl, rfl, rfl⟩

private theorem selectDp1Reg_sound {op : ArmXmlOp}
    (hrow : ∀ w, ∃ r, findRow op w = some r ∧ r.op = op ∧ r.width = w ∧
      r.fields = [⟨.rn, 5, 5⟩, ⟨.rd, 0, 5⟩] ∧ r.cond = .none)
    {w : RegWidth} {rd rn : RegOrZr w} {row : ArmXmlRow} {env : FieldEnv}
    (h : emitRow op w [(.rn, regZrCode rn), (.rd, regZrCode rd)] = .ok (row, env)) :
    ∃ dec, decodeWord (packWord row env) = some dec ∧
      dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn := by
  rcases hrow w with ⟨r, hf, hop, hw, hfields, hcond⟩
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
  exact ⟨_, hdec, hop, hw, rfl, rfl⟩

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
  have hdec := emitRow_decode_ok hf h (by slots_fit! hfields) (by rw [hcond]; rfl)
  exact ⟨_, hdec, hop, hw, rfl, rfl, rfl, rfl⟩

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
  change Except.bind (selectEncoding resolveLabel resolvePool ins resolvePage?) _ = .ok w32 at henc
  cases hsel : selectEncoding resolveLabel resolvePool ins resolvePage? with
  | error _ => rw [hsel] at henc; cases henc
  | ok re =>
    rcases re with ⟨row, env⟩; rw [hsel] at henc; injection henc with henc; subst henc
    rcases ins with ⟨w, op⟩
    cases op with
    | ADD_e rd rn rhs =>
      exact selectAddSubEPage_sound (pc := pc)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regSpCode_lt32 rd) (regSpCode_lt32 rn) hPage hsel
    | ADDS_e rd rn rhs =>
      exact selectAddSubE_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regZrCode_lt32 rd) (regSpCode_lt32 rn) hsel
    | SUB_e rd rn rhs =>
      exact selectAddSubE_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regSpCode_lt32 rd) (regSpCode_lt32 rn) hsel
    | SUBS_e rd rn rhs =>
      exact selectAddSubE_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (regZrCode_lt32 rd) (regSpCode_lt32 rn) hsel
    | AND_i rd rn c =>
      exact selectLogImm_sound .andImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regSpCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | ORR_i rd rn c =>
      exact selectLogImm_sound .orrImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regSpCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | EOR_i rd rn c =>
      exact selectLogImm_sound .eorImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regSpCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | ANDS_i rd rn c =>
      exact selectLogImm_sound .andsImm ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (regZrCode_lt32 rd) (regZrCode_lt32 rn) hsel
    | MOVN rd c sh =>
      exact selectMovWide_sound .movn ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | MOVZ rd c sh =>
      exact selectMovWide_sound .movz ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | MOVK rd c sh =>
      exact selectMovWide_sound .movk ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | SBFM rd rn immr imms =>
      exact selectBitfield_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | UBFM rd rn immr imms =>
      exact selectBitfield_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | EXTR rd rn rm lsb =>
      exact selectExtr_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | ADR dst tgt =>
      exact selectPcRel21_sound (P := fun hi lo => adrTargetMatches hi lo pc labels tgt) .adr
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => resolveAdrTarget_sound hLbl) hsel
    | ADRP dst tgt =>
      exact selectPcRel21_sound (P := fun hi lo => adrpTargetPageMatches hi lo pc labels tgt) .adrp
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => resolveAdrpTarget_sound hPage) hsel
    | B tgt =>
      exact selectBranch26_sound .b ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hsel
    | BL tgt =>
      exact selectBranch26_sound .bl ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hsel
    | B_cond cc tgt =>
      exact selectBCond_sound ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hsel
    | CBZ rt tgt =>
      exact selectCbz_sound .cbz w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hLbl hsel
    | CBNZ rt tgt =>
      exact selectCbz_sound .cbnz w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hLbl hsel
    | TBZ rt bit tgt =>
      exact selectTbz_sound .tbz ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hsel
    | TBNZ rt bit tgt =>
      exact selectTbz_sound .tbnz ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hsel
    | BR rn =>
      exact selectBrReg_sound .br ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | BLR rn =>
      exact selectBrReg_sound .blr ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | RET rn =>
      exact selectBrReg_sound .ret ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | NOP =>
      have hsel' : emitRow .nop .W64 [] = .ok (row, env) := hsel
      have hdec := emitRow_decode_ok (r := _) rfl hsel' SlotsFit.nil rfl
      exact ⟨_, hdec, rfl⟩
    | LDR rt src =>
      cases src with
      | addr a =>
        exact selectMemScalar_sound .ldrPos .ldrReg w w.bytes
          (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
          (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
          (by cases w <;> decide) (regZrCode_lt32 rt) hsel
      | lit l =>
        exact selectLoadLit_sound .ldrLit w
          (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hLbl hPool hsel
    | STR rt a =>
      exact selectMemScalar_sound .strPos .strReg w w.bytes
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> decide) (regZrCode_lt32 rt) hsel
    | PRFM prfop a =>
      exact selectMemScalar_sound .prfmPos .prfmReg .W64 8
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (by cases prfop <;> decide) hsel
    | LDP rt1 rt2 a =>
      exact selectPairMem_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | STP rt1 rt2 a =>
      exact selectPairMem_sound
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | LDRB rt a =>
      exact selectMemScalar_sound .ldrbPos .ldrbReg .W32 1
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | STRB rt a =>
      exact selectMemScalar_sound .strbPos .strbReg .W32 1
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | LDRSB rt a =>
      exact selectMemScalar_sound .ldrsbPos .ldrsbReg w 1
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (by decide) (regZrCode_lt32 rt) hsel
    | LDRH rt a =>
      exact selectMemScalar_sound .ldrhPos .ldrhReg .W32 2
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | STRH rt a =>
      exact selectMemScalar_sound .strhPos .strhReg .W32 2
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) (regZrCode_lt32 rt) hsel
    | LDRSH rt a =>
      exact selectMemScalar_sound .ldrshPos .ldrshReg w 2
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩)
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (by decide) (regZrCode_lt32 rt) hsel
    | LDRSW rt src =>
      cases src with
      | addr a =>
        exact selectMemScalar_sound .ldrswPos .ldrswReg .W64 4
          ⟨_, rfl, rfl, rfl, rfl, rfl⟩ ⟨_, rfl, rfl, rfl, rfl, rfl⟩
          (by decide) (regZrCode_lt32 rt) hsel
      | lit l =>
        exact selectLoadLit_sound .ldrswLit .W64 ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hLbl hPool hsel
    | LDUR rt u =>
      exact selectMemUnscaled_sound .ldur w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | STUR rt u =>
      exact selectMemUnscaled_sound .stur w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | LDURB rt u =>
      exact selectMemUnscaled_sound .ldurb .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | STURB rt u =>
      exact selectMemUnscaled_sound .sturb .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | LDURSB rt u =>
      exact selectMemUnscaled_sound .ldursb w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | LDURH rt u =>
      exact selectMemUnscaled_sound .ldurh .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | STURH rt u =>
      exact selectMemUnscaled_sound .sturh .W32
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | LDURSH rt u =>
      exact selectMemUnscaled_sound .ldursh w
        (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) (regZrCode_lt32 rt) hsel
    | LDURSW rt u =>
      exact selectMemUnscaled_sound .ldursw .W64
        ⟨_, rfl, rfl, rfl, rfl, rfl⟩ (regZrCode_lt32 rt) hsel
    | ADD_s rd rn sr | ADDS_s rd rn sr | SUB_s rd rn sr | SUBS_s rd rn sr
    | AND_s rd rn sr | ORR_s rd rn sr | ORN_s rd rn sr | EOR_s rd rn sr | ANDS_s rd rn sr =>
      exact selectShiftReg_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | ADCS rd rn rm =>
      exact selectDp3Reg_sound .adcs w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | SBCS rd rn rm =>
      exact selectDp3Reg_sound .sbcs w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | UDIV rd rn rm =>
      exact selectDp3Reg_sound .udiv w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | SDIV rd rn rm =>
      exact selectDp3Reg_sound .sdiv w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | LSLV rd rn rm =>
      exact selectDp3Reg_sound .lslv w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | LSRV rd rn rm =>
      exact selectDp3Reg_sound .lsrv w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | ASRV rd rn rm =>
      exact selectDp3Reg_sound .asrv w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | RORV rd rn rm =>
      exact selectDp3Reg_sound .rorv w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | CCMP_reg rn rm nzcv cc =>
      exact selectCcmpReg_sound w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | CCMP_imm rn imm5 nzcv cc =>
      exact selectCcmpImm_sound .ccmpImm w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | CCMN_imm rn imm5 nzcv cc =>
      exact selectCcmpImm_sound .ccmnImm w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | CSEL rd rn rm cc | CSINC rd rn rm cc | CSINV rd rn rm cc | CSNEG rd rn rm cc =>
      exact selectCondSel_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | RBIT rd rn | REV16 rd rn | REV rd rn | CLZ rd rn | CLS rd rn =>
      exact selectDp1Reg_sound (fun w => by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | MADD rd rn rm ra =>
      exact selectDp4Reg_sound .madd w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | MSUB rd rn rm ra =>
      exact selectDp4Reg_sound .msub w (by cases w <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩) hsel
    | SMADDL rd rn rm ra =>
      exact selectDp4Reg_sound .smaddl .W64 ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | UMADDL rd rn rm ra =>
      exact selectDp4Reg_sound .umaddl .W64 ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | SMULH rd rn rm =>
      exact selectDp3Reg_sound .smulh .W64 ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | UMULH rd rn rm =>
      exact selectDp3Reg_sound .umulh .W64 ⟨_, rfl, rfl, rfl, rfl, rfl⟩ hsel
    | LDPSW _ _ _ | ADC _ _ _ | SBC _ _ _ | SMSUBL _ _ _ _
    | UMSUBL _ _ _ _ | BIC_s _ _ _ | EON_s _ _ _ | BICS_s _ _ _ | BFM _ _ _ _ | REV32 _ _
    | CCMN_reg _ _ _ _ | DMB _ | DSB _ | ISB =>
      cases hsel

private theorem noPageRelInstr_of_encodeInstr_none_local
    {resolveLabel : String → Except String Int}
    {resolvePool : ConstExpr → Except String Int}
    {ins : Instr} {w32 : BitVec 32}
    (henc : encodeInstr resolveLabel resolvePool ins none = .ok w32) :
    noPageRelInstr ins = true := by
  rcases ins with ⟨w, op⟩
  cases op with
  | ADRP _ tgt =>
    cases tgt with
    | label _ => cases henc
    | int64 _ | after_current_instruction
    | add _ _ | sub _ _ | pg_hi21 _ | lo12 _ => rfl
  | ADD_e _ _ rhs =>
    cases rhs with
    | ext _ => rfl
    | imm im =>
      rcases im with ⟨imm, sh⟩
      cases imm with
      | lo12 inner =>
        cases inner with
        | label _ => cases sh <;> cases henc
        | int64 _ | after_current_instruction
        | add _ _ | sub _ _ | pg_hi21 _ | lo12 _ => rfl
      | label _ | int64 _ | after_current_instruction
      | add _ _ | sub _ _ | pg_hi21 _ => rfl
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
  | .align _ _ :: _, _ | .nop _ :: _, _ | .nops _ :: _, _ => False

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
  | .align _ _ :: _, _ | .nop _ :: _, _ | .nops _ :: _, _ => False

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
    cases (l == k) <;> rfl
  | cons p rest ih =>
    simp only [List.cons_append, lookupLabel, List.find?]
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    cases hp : (p.1 == k) with
    | true =>
      have hlk : (l == k) = false := by
        rw [beq_iff_eq] at hp; rw [beq_eq_false_iff_ne]
        intro heq; exact hnot.1 (heq.trans hp.symm)
      rw [hlk]; rfl
    | false => exact ih hnot.2

private theorem pass1Aux_label_step {choices : RelaxChoices} {l : String}
    {rest : List Directive} {st st' : Pass1State}
    (h : pass1Aux choices (.label l :: rest) st = .ok st') :
    l.isEmpty = false ∧
    st.labelsMap.contains l = false ∧
    pass1Aux choices rest {
      st with
      pc := st.pc + 4 * choices.padNopsBeforeLabel l
      labelsMap := st.labelsMap.insert l (st.pc + 4 * choices.padNopsBeforeLabel l)
      labelsRev := (l, st.pc + 4 * choices.padNopsBeforeLabel l) :: st.labelsRev
    } = .ok st' := by
  change (if l.isEmpty = true then _ else if st.labelsMap.contains l = true then _ else _) =
    Except.ok st' at h
  cases hempty : l.isEmpty with
  | true => rw [hempty] at h; cases h
  | false =>
    rw [hempty] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hcont : st.labelsMap.contains l with
    | true => rw [hcont] at h; cases h
    | false =>
      rw [hcont] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨rfl, rfl, h⟩

private theorem pass1Aux_instr_step {choices : RelaxChoices} {ins : Instr}
    {rest : List Directive} {st st' : Pass1State}
    (h : pass1Aux choices (.instr ins :: rest) st = .ok st') :
    ∃ st1 : Pass1State,
      st1.pc = st.pc + 4 ∧
      st1.labelsMap = st.labelsMap ∧
      st1.labelsRev = st.labelsRev ∧
      pass1Aux choices rest st1 = .ok st' := by
  cases hp : isPoolLoad ins with
  | none =>
    change (match isPoolLoad ins with | some expr => _ | none => _) = Except.ok st' at h
    rw [hp] at h
    exact ⟨{ st with pc := st.pc + 4 }, rfl, rfl, rfl, h⟩
  | some expr =>
    change (match isPoolLoad ins with | some expr => _ | none => _) = Except.ok st' at h
    rw [hp] at h; dsimp only at h
    change Except.bind (evalConstInt expr) _ = Except.ok st' at h
    cases hev : evalConstInt expr with
    | error _ => rw [hev] at h; cases h
    | ok v =>
      rw [hev] at h; dsimp only [Except.bind] at h
      cases hc : st.poolMap.contains (UInt64.ofBitVec (BitVec.ofInt 64 v)) with
      | true =>
        rw [hc] at h; simp only [↓reduceIte] at h
        exact ⟨{ st with pc := st.pc + 4 }, rfl, rfl, rfl, h⟩
      | false =>
        rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨_, ?_, ?_, ?_, h⟩ <;> rfl

private theorem pass1Aux_inv (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st st' : Pass1State),
      Pass1Inv st → pass1Aux choices dirs st = .ok st' → Pass1Inv st'
  | [], st, st', hinv, h => by injection h with h; subst h; exact hinv
  | d :: rest, st, st', hinv, h => by
    rcases hinv with ⟨hpc4, hnd, hoffs, hmap⟩
    cases d with
    | label l =>
      rcases pass1Aux_label_step h with ⟨_, hcont, h⟩
      have hgetNone : st.labelsMap.get? l = none := by
        change st.labelsMap[l]? = none
        exact Std.HashMap.getElem?_eq_none
          (fun hmem => Bool.noConfusion
            (hcont.symm.trans (Std.HashMap.mem_iff_contains.mp hmem)))
      have hnotMem : l ∉ st.labelsRev.map Prod.fst := by
        intro hm
        have hmrev : l ∈ st.labelsRev.reverse.map Prod.fst := by
          rw [List.map_reverse, List.mem_reverse]; exact hm
        rw [List.mem_map] at hmrev
        rcases hmrev with ⟨⟨l', off'⟩, hmem', rfl⟩
        have hsome : (st.labelsRev.reverse.find? (fun p => p.1 == l')).isSome = true := by
          rw [List.find?_isSome]; exact ⟨(l', off'), hmem', beq_self_eq_true l'⟩
        have heq := hmap l'
        rw [hgetNone] at heq; change none = Option.map Prod.snd _ at heq
        cases hf : st.labelsRev.reverse.find? (fun p => p.1 == l') with
        | none => rw [hf] at hsome; cases hsome
        | some _ => rw [hf] at heq; cases heq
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
        dsimp only
        rw [List.reverse_cons, lookupLabel_append_new hnotRev k, ← hmap k]
        exact Std.HashMap.get?_insert
    | instr ins =>
      rcases pass1Aux_instr_step h with ⟨st1, hpc1, hmap1, hrev1, h⟩
      refine pass1Aux_inv choices rest st1 st' ?_ h
      refine ⟨by rw [hpc1]; omega, by rw [hrev1]; exact hnd, ?_, ?_⟩
      · intro l' off' hm
        rw [hrev1] at hm
        have ⟨h4, hle⟩ := hoffs l' off' hm
        exact ⟨h4, by rw [hpc1]; omega⟩
      · intro l'
        rw [hmap1, hrev1]; exact hmap l'
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h

private theorem pass1Aux_label_recorded (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st st' : Pass1State) (l : String) (off : Nat),
      (l, off) ∈ st.labelsRev → pass1Aux choices dirs st = .ok st' → (l, off) ∈ st'.labelsRev
  | [], _, _, _, _, hmem, h => by injection h with h; subst h; exact hmem
  | d :: rest, st, st', l, off, hmem, h => by
    cases d with
    | label l' =>
      rcases pass1Aux_label_step h with ⟨_, _, h⟩
      exact pass1Aux_label_recorded choices rest _ st' l off (List.mem_cons_of_mem _ hmem) h
    | instr ins =>
      rcases pass1Aux_instr_step h with ⟨st1, _, _, hrev1, h⟩
      exact pass1Aux_label_recorded choices rest st1 st' l off (hrev1.symm ▸ hmem) h
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h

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
    injection h1 with h1; subst h1
    injection h2 with h2; injection h2 with hpc hbuf; subst hpc; subst hbuf
    exact ⟨rfl, hsz⟩
  | d :: rest, st, st', rLbl, rPool, buf, buf', endPc, h1, h2, hsz => by
    cases d with
    | label l =>
      rcases pass1Aux_label_step h1 with ⟨_, _, h1⟩
      exact pass1Aux_pc_eq choices rPage? rest _ st' rLbl rPool _ buf' endPc h1 h2
        (by rw [size_pushNops, hsz])
    | instr ins =>
      change Except.bind (encodeInstr (rLbl st.pc) (rPool st.pc) ins (rPage?.map fun f => f st.pc))
        _ = .ok (endPc, buf') at h2
      cases henc : encodeInstr (rLbl st.pc) (rPool st.pc) ins (rPage?.map fun f => f st.pc) with
      | error _ => rw [henc] at h2; cases h2
      | ok word =>
        rw [henc] at h2; dsimp only [Except.bind] at h2
        rcases pass1Aux_instr_step h1 with ⟨st1, hpc1, _, _, h1⟩
        rw [← hpc1] at h2
        exact pass1Aux_pc_eq choices rPage? rest st1 st' rLbl rPool _ buf' endPc h1 h2
          (by rw [size_pushU32LE, hsz, hpc1])
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h1

private theorem pass2Aux_read_lt (choices : RelaxChoices)
    (rLbl : Nat → String → Except String Int)
    (rPool : Nat → ConstExpr → Except String Int)
    (rPage? : Option (Nat → String → Except String (Int × Nat)) := none) :
    ∀ (dirs : List Directive) (curPc : Nat) (buf buf' : ByteArray) (endPc off : Nat),
      pass2Aux choices rLbl rPool dirs curPc buf rPage? = .ok (endPc, buf') →
      off + 4 ≤ buf.size →
      readU32LE buf' off = readU32LE buf off
  | [], _, _, _, _, _, h, _ => by
    injection h with h; injection h with _ hbuf; subst hbuf; rfl
  | d :: rest, curPc, buf, buf', endPc, off, h, hle => by
    cases d with
    | label l =>
      rw [pass2Aux_read_lt choices rLbl rPool rPage? rest _ _ buf' endPc off h
        (by rw [size_pushNops]; omega), readU32LE_pushNops_lt _ buf hle]
    | instr ins =>
      change Except.bind
        (encodeInstr (rLbl curPc) (rPool curPc) ins (rPage?.map fun f => f curPc)) _ =
        .ok (endPc, buf') at h
      cases henc : encodeInstr (rLbl curPc) (rPool curPc) ins (rPage?.map fun f => f curPc) with
      | error _ => rw [henc] at h; cases h
      | ok word =>
        rw [henc] at h; dsimp only [Except.bind] at h
        rw [pass2Aux_read_lt choices rLbl rPool rPage? rest _ _ buf' endPc off h
          (by rw [size_pushU32LE]; omega), readU32LE_pushU32LE_lt buf word hle]
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h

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
    · simp only [lookupLabel, List.find?, beq_self_eq_true, Option.map_some]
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
      rcases pass1Aux_label_step h1 with ⟨_, _, h1⟩
      have hrec : (l, st.pc + 4 * choices.padNopsBeforeLabel l) ∈ stEnd.labelsRev :=
        pass1Aux_label_recorded choices rest _ stEnd l _ List.mem_cons_self h1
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
      change Except.bind
        (encodeInstr (rLbl st.pc) (rPool st.pc) ins (rPage?.map fun f => f st.pc)) _ =
        .ok (endPc, buf') at h2
      cases henc : encodeInstr (rLbl st.pc) (rPool st.pc) ins (rPage?.map fun f => f st.pc) with
      | error _ => rw [henc] at h2; cases h2
      | ok word =>
        rw [henc] at h2; dsimp only [Except.bind] at h2
        have hread : readU32LE buf' st.pc = word := by
          have hlt : st.pc + 4 ≤ (pushU32LE buf word).size := by
            rw [size_pushU32LE, hsz]; exact Nat.le_refl _
          rw [pass2Aux_read_lt choices rLbl rPool rPage? rest _ _ buf' endPc st.pc h2 hlt,
            ← hsz, readU32LE_pushU32LE_eq]
        have hins := encodeInstr_sound_withPage (rLbl st.pc) (rPool st.pc)
          (rPage?.map fun f => f st.pc) st.pc labels poolAddr (hLbl st.pc) (hPool st.pc)
          (fun rp l pg lo hmap hrp => by
            cases hrP : rPage? with
            | none => rw [hrP] at hmap; cases hmap
            | some f =>
              rw [hrP] at hmap; injection hmap with hmap; subst hmap
              exact hPage st.pc f l pg lo hrP hrp)
          ins word henc
        refine ⟨by rwa [hread], ?_⟩
        rcases pass1Aux_instr_step h1 with ⟨st1, hpc1, _, _, h1⟩
        rw [← hpc1]
        rw [← hpc1] at h2
        exact pass2Aux_sound choices stEnd rLbl rPool rPage? labels poolAddr hLabelsMem hLbl hPool
          hPage rest st1 _ buf' endPc h1 h2 (by rw [size_pushU32LE, hsz, hpc1])
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h1

private theorem pass1Aux_pc_le (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st stEnd : Pass1State),
      pass1Aux choices dirs st = .ok stEnd → st.pc ≤ stEnd.pc
  | [], _, _, h => by injection h with h; subst h; exact Nat.le_refl _
  | d :: rest, st, stEnd, h => by
    cases d with
    | label l =>
      rcases pass1Aux_label_step h with ⟨_, _, h⟩
      have := pass1Aux_pc_le choices rest _ stEnd h; dsimp only at this; omega
    | instr ins =>
      rcases pass1Aux_instr_step h with ⟨st1, hpc1, _, _, h⟩
      have := pass1Aux_pc_le choices rest st1 stEnd h; omega
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h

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
      rcases pass1Aux_label_step h1 with ⟨_, _, h1⟩
      rcases hsound with ⟨hnops, hlbl, hrest⟩
      have hle := pass1Aux_pc_le choices rest _ stEnd h1; dsimp only at hle
      refine ⟨fun k hk => ?_, hlbl,
        dirsBytesSoundPage_ext choices buf1 buf2 labels poolAddr bound hread rest _ stEnd h1 hbd
          hrest⟩
      rw [hread _ (by omega)]; exact hnops k hk
    | instr ins =>
      rcases hsound with ⟨hins, hrest⟩
      rcases pass1Aux_instr_step h1 with ⟨st1, hpc1, _, _, h1⟩
      have hle := pass1Aux_pc_le choices rest st1 stEnd h1
      rw [← hpc1] at hrest
      refine ⟨by rw [hread _ (by omega)]; exact hins, ?_⟩
      rw [← hpc1]
      exact dirsBytesSoundPage_ext choices buf1 buf2 labels poolAddr bound hread
        rest st1 stEnd h1 hbd hrest
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h1

private theorem dirsBytesSound_of_page_none (choices : RelaxChoices)
    (rLbl : Nat → String → Except String Int) (rPool : Nat → ConstExpr → Except String Int)
    (bytes : ByteArray) (labels : String → Option Nat) (poolAddr : UInt64 → Option Nat) :
    ∀ (dirs : List Directive) (pc : Nat) (buf buf' : ByteArray) (endPc : Nat),
      pass2Aux choices rLbl rPool dirs pc buf none = .ok (endPc, buf') →
      DirsBytesSoundPage choices bytes labels poolAddr dirs pc →
      DirsBytesSound choices bytes labels poolAddr dirs pc
  | [], _, _, _, _, _, _ => trivial
  | .label _ :: rest, _, _, buf', endPc, h2, ⟨hnops, hlbl, hrest⟩ =>
    ⟨hnops, hlbl,
      dirsBytesSound_of_page_none choices rLbl rPool bytes labels poolAddr rest _ _ buf' endPc
        h2 hrest⟩
  | .instr ins :: rest, pc, buf, buf', endPc, h2, ⟨⟨dec, hdec, hm⟩, hrest⟩ => by
    change Except.bind (encodeInstr (rLbl pc) (rPool pc) ins none) _ = .ok (endPc, buf') at h2
    cases henc : encodeInstr (rLbl pc) (rPool pc) ins none with
    | error _ => rw [henc] at h2; cases h2
    | ok word =>
      rw [henc] at h2; dsimp only [Except.bind] at h2
      exact ⟨⟨dec, hdec,
          armMatchesKrakenPage_to_plain (noPageRelInstr_of_encodeInstr_none_local henc) hm⟩,
        dirsBytesSound_of_page_none choices rLbl rPool bytes labels poolAddr rest _ _ buf' endPc
          h2 hrest⟩
  | .byteArray _ :: _, _, _, _, _, _, h => False.elim h
  | .word _ _ :: _, _, _, _, _, _, h => False.elim h
  | .align _ _ :: _, _, _, _, _, _, h | .nop _ :: _, _, _, _, _, _, h
  | .nops _ :: _, _, _, _, _, _, h => False.elim h

private theorem list_idxOf?_getElem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (i : Nat) (hi : i < xs.length), xs.idxOf? xs[i] = some i
  | [], _, _, hi => nomatch hi
  | x :: xs, _, 0, _ => by
    simp only [List.getElem_cons_zero, List.idxOf?, List.findIdx?, List.findIdx?.go,
      beq_self_eq_true, ↓reduceIte]
  | x :: xs, hnd, i + 1, hi => by
    rw [List.nodup_cons] at hnd
    have hlt : i < xs.length := Nat.lt_of_succ_lt_succ hi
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
        simp only [List.findIdx?.go]
        cases p y
        · exact ih (k + 1)
        · rfl
    simp only [List.getElem_cons_succ, List.idxOf?, List.findIdx?, List.findIdx?.go, hne]
    rw [hgo 0 xs (fun a => a == xs[i])]
    have ih := list_idxOf?_getElem xs hnd.2 i hlt
    simp only [List.idxOf?, List.findIdx?] at ih
    rw [ih]; rfl

private theorem idxOf?_getElem_of_nodup_pool (poolVals : Array UInt64)
    (hnd : poolVals.toList.Nodup) {slot : Nat} (hlt : slot < poolVals.size) {u : UInt64}
    (heq : poolVals[slot] = u) :
    poolVals.toList.idxOf? u = some slot := by
  have hlen : slot < poolVals.toList.length := by rw [Array.length_toList]; exact hlt
  have hget : poolVals.toList[slot] = u := by rw [Array.getElem_toList]; exact heq
  rw [← hget]
  exact list_idxOf?_getElem poolVals.toList hnd slot hlen

private def Pass1PoolInv (st : Pass1State) : Prop :=
  st.poolVals.toList.Nodup ∧
  ∀ u, st.poolMap.contains u = true ↔ u ∈ st.poolVals.toList

private theorem pass1Aux_poolInv (choices : RelaxChoices) :
    ∀ (dirs : List Directive) (st st' : Pass1State),
      Pass1PoolInv st → pass1Aux choices dirs st = .ok st' → Pass1PoolInv st'
  | [], _, _, hinv, h => by injection h with h; subst h; exact hinv
  | d :: rest, st, st', hinv, h => by
    cases d with
    | label l =>
      rcases pass1Aux_label_step h with ⟨_, _, h'⟩
      refine pass1Aux_poolInv choices rest _ st' ?_ h'; exact hinv
    | instr ins =>
      cases hp : isPoolLoad ins with
      | none =>
        change (match isPoolLoad ins with | some expr => _ | none => _) = Except.ok st' at h
        rw [hp] at h; dsimp only at h
        refine pass1Aux_poolInv choices rest _ st' ?_ h; exact hinv
      | some expr =>
        change (match isPoolLoad ins with | some expr => _ | none => _) = Except.ok st' at h
        rw [hp] at h; dsimp only at h
        change Except.bind (evalConstInt expr) _ = Except.ok st' at h
        cases hev : evalConstInt expr with
        | error _ => rw [hev] at h; cases h
        | ok v =>
          rw [hev] at h; dsimp only [Except.bind] at h
          cases hcont : st.poolMap.contains (UInt64.ofBitVec (BitVec.ofInt 64 v)) with
          | true =>
            rw [hcont] at h; simp only [↓reduceIte] at h
            refine pass1Aux_poolInv choices rest _ st' ?_ h; exact hinv
          | false =>
            rw [hcont] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hnotMem : UInt64.ofBitVec (BitVec.ofInt 64 v) ∉ st.poolVals.toList := by
              intro hm; exact Bool.noConfusion (hcont.symm.trans ((hinv.2 _).mpr hm))
            refine pass1Aux_poolInv choices rest _ st' ⟨?_, ?_⟩ h
            · rw [Array.toList_push, List.nodup_append]
              exact ⟨hinv.1, List.Pairwise.cons (fun _ h => nomatch h) .nil, fun x hx y hy => by
                simp only [List.mem_singleton] at hy; subst hy; intro rfl; exact hnotMem hx⟩
            · intro u
              dsimp only
              rw [Array.toList_push, List.mem_append, List.mem_singleton,
                Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hinv.2 u]
              constructor
              · intro hc; rcases hc with rfl | hm; exact Or.inr rfl; exact Or.inl hm
              · intro hm; rcases hm with hm | rfl; exact Or.inr hm; exact Or.inl rfl
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h

private theorem resolvePoolAt_sound (st : Pass1State) (hnd : st.poolVals.toList.Nodup)
    (poolStart pc : Nat) (expr : ConstExpr) (d : Int) (err1 err2 err3 : String)
    (hr : (do
      let v ← evalConstInt expr
      let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
      match st.poolMap.get? u with
      | none => throw err1
      | some slot =>
        if h : slot < st.poolVals.size then
          if st.poolVals[slot] == u then
            .ok ((Int.ofNat (poolStart + slot * 8)) - (Int.ofNat pc))
          else throw err2
        else throw err3) = .ok d) :
    ∃ v : Int, evalConstInt expr = .ok v ∧
      ∃ addr : Nat,
        ((st.poolVals.toList.idxOf? (UInt64.ofBitVec (BitVec.ofInt 64 v))).map
          fun slot => poolStart + 8 * slot) = some addr ∧
        d = (addr : Int) - (pc : Int) := by
  change Except.bind (evalConstInt expr) _ = .ok d at hr
  cases hev : evalConstInt expr with
  | error _ => rw [hev] at hr; cases hr
  | ok v =>
    rw [hev] at hr; dsimp only [Except.bind] at hr
    let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
    cases hg : st.poolMap.get? u with
    | none => rw [hg] at hr; cases hr
    | some slot =>
      rw [hg] at hr; dsimp only at hr
      by_cases hslt : slot < st.poolVals.size
      · simp only [hslt, ↓reduceDIte] at hr
        cases hequ : (st.poolVals[slot] == u) with
        | false => rw [hequ] at hr; cases hr
        | true =>
          rw [hequ] at hr; simp only [↓reduceIte] at hr
          injection hr with hr
          have heq' : st.poolVals[slot] = u := beq_iff_eq.mp hequ
          have hidx := idxOf?_getElem_of_nodup_pool st.poolVals hnd hslt heq'
          refine ⟨v, rfl, poolStart + 8 * slot, ?_, ?_⟩
          · rw [hidx]; rfl
          · rw [← hr, Nat.mul_comm]; rfl
      · simp only [hslt, ↓reduceDIte] at hr; cases hr

private theorem pass1Inv_init : Pass1Inv {} :=
  ⟨by decide, List.nodup_nil, fun _ _ hm => False.elim (List.not_mem_nil hm), fun l => by
    change ({} : Std.HashMap String Nat)[l]? = none
    exact Std.HashMap.getElem?_empty⟩

private theorem pass1PoolInv_init : Pass1PoolInv {} :=
  ⟨List.nodup_nil, fun _ =>
    ⟨fun h => by simp only [Std.HashMap.contains_empty, Bool.false_eq_true] at h,
     fun h => False.elim (List.not_mem_nil h)⟩⟩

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
  change Except.bind (pass1Aux choices dirs {}) _ = .ok blob at h
  cases h1 : pass1Aux choices dirs {} with
  | error _ => rw [h1] at h; cases h
  | ok st =>
    rw [h1] at h; dsimp only [Except.bind] at h
    have hinv := pass1Aux_inv choices dirs {} st pass1Inv_init h1
    have hpinv := pass1Aux_poolInv choices dirs {} st pass1PoolInv_init h1
    rcases hinv with ⟨hpc4, hndRev, hoffsRev, hmapEq⟩
    let needPad := !st.poolVals.isEmpty && (st.pc % 8 != 0)
    let poolStart := if needPad = true then st.pc + 4 else st.pc
    let rLbl : Nat → String → Except String Int := fun insPc sym =>
      match st.labelsMap.get? sym with
      | some tgtPc => .ok ((tgtPc : Int) - (insPc : Int))
      | none => .error s!"assembleArm64: undefined branch target '{sym}'"
    let rPool : Nat → ConstExpr → Except String Int := fun insPc expr => do
      let v ← evalConstInt expr
      let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
      match st.poolMap.get? u with
      | none => throw "assembleArm64: internal missing literal pool entry"
      | some slot =>
        if h : slot < st.poolVals.size then
          if st.poolVals[slot] == u then
            .ok ((Int.ofNat (poolStart + slot * 8)) - (Int.ofNat insPc))
          else throw "assembleArm64: internal literal pool value mismatch"
        else throw "assembleArm64: internal literal pool slot out of bounds"
    change Except.bind (pass2Aux choices rLbl rPool dirs 0 ByteArray.empty) _ = .ok blob at h
    cases h2 : pass2Aux choices rLbl rPool dirs 0 ByteArray.empty with
    | error _ => rw [h2] at h; cases h
    | ok res =>
      rcases res with ⟨endPc, codeBuf⟩
      rw [h2] at h; dsimp only [Except.bind] at h
      have ⟨hendPc, hcodeSz⟩ := pass1Aux_pc_eq choices none dirs {} st rLbl rPool ByteArray.empty
        codeBuf endPc h1 h2 rfl
      subst hendPc
      simp only [bne_self_eq_false, hcodeSz, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hpadSz :
          (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf).size = poolStart := by
        dsimp only [poolStart]; cases needPad
        · simp only [Bool.false_eq_true, ↓reduceIte, hcodeSz]
        · simp only [↓reduceIte, size_pushU32LE, hcodeSz]
      have hnd : (st.labelsRev.reverse.map Prod.fst).Nodup := by
        rw [List.map_reverse]
        exact List.pairwise_reverse.mpr (hndRev.imp fun hne => Ne.symm hne)
      have hbytesSz :
          (emitPool st.poolVals.toList
            (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf)).size =
          poolStart + 8 * st.poolVals.toList.length := by
        rw [size_emitPool, hpadSz]
      have hpool8 : st.poolVals.toList ≠ [] → poolStart % 8 = 0 := by
        intro hne
        have hne' : st.poolVals.isEmpty = false := by
          cases hsz : st.poolVals.size with
          | zero =>
            have : st.poolVals.toList = [] := by
              rw [← List.length_eq_zero_iff, Array.length_toList]; exact hsz
            exact absurd this hne
          | succ _ =>
            simp only [Array.isEmpty, hsz, Nat.add_one_ne_zero, decide_false]
        dsimp only [poolStart, needPad]
        by_cases hm8 : st.pc % 8 = 0
        · simp only [hne', hm8, bne_self_eq_false, Bool.not_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
        · have hmt : (st.pc % 8 != 0) = true := bne_iff_ne.mpr hm8
          simp only [hne', hmt, Bool.not_false, Bool.and_self, ↓reduceIte]; omega
      have hreadFinal : ∀ off, off + 4 ≤ st.pc →
          readU32LE (emitPool st.poolVals.toList
            (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf)) off =
            readU32LE codeBuf off := by
        intro off hoff
        rw [readU32LE_emitPool_lt _ _
          (by
            rw [hpadSz]; dsimp only [poolStart]
            cases needPad <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)]
        cases needPad
        · rfl
        · exact readU32LE_pushU32LE_lt codeBuf 0#32 (by rw [hcodeSz]; omega)
      let finalBlob : Arm64CodeBlob :=
        { core := LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 (emitPool st.poolVals.toList
            (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf)),
          codeEnd := st.pc,
          poolStart := poolStart,
          needPadWord := needPad,
          poolEntries := st.poolVals.toList, labels := st.labelsRev.reverse }
      have hcodeSound : DirsBytesSoundPage choices codeBuf (lookupLabel st.labelsRev.reverse)
          (lookupPoolAddr finalBlob) dirs 0 := by
        refine pass2Aux_sound choices st rLbl rPool none _ _
          (fun l off hm => lookupLabel_of_mem_nodup hnd (List.mem_reverse.mpr hm))
          ?hrLbl ?hrPool (fun _ _ _ _ _ h => by cases h) dirs {} ByteArray.empty codeBuf st.pc
          h1 h2 rfl
        · intro pc l d hr
          dsimp only [rLbl] at hr
          cases hg : st.labelsMap.get? l with
          | none => rw [hg] at hr; cases hr
          | some tgt =>
            rw [hg] at hr; injection hr with hr
            exact ⟨tgt, (hmapEq l).symm.trans hg, hr.symm⟩
        · intro pc expr d hr
          exact resolvePoolAt_sound st hpinv.1 poolStart pc expr d _ _ _ hr
      refine ⟨hbytesSz, hpc4, hpool8, hnd,
        fun l off hm => hoffsRev l off (List.mem_reverse.mp hm),
        dirsBytesSound_of_page_none choices rLbl rPool _ _ _ dirs 0 ByteArray.empty codeBuf st.pc h2
          (dirsBytesSoundPage_ext choices codeBuf _ _ _ st.pc hreadFinal dirs {} st h1
            (Nat.le_refl _) hcodeSound),
        fun s hs => by
          have := readU64LE_emitPool_slot st.poolVals.toList
            (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf) s hs
          rwa [hpadSz] at this⟩

/-- Lookup the byte address of a literal-pool constant in an `Arm64RoBlob`. -/
@[expose] public def lookupPoolAddrRo (blob : Arm64RoBlob) (u : UInt64) : Option Nat :=
  (blob.poolEntries.idxOf? u).map fun slot => blob.poolStart + 8 * slot

private theorem byteAt_append_lt (a b : ByteArray) {i : Nat} (hi : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  have hi' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  change (if h : i < (a ++ b).size then (a ++ b)[i].toNat else 0) =
    (if h : i < a.size then a[i].toNat else 0)
  simp only [hi', hi, ↓reduceDIte]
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
  change (if (n == 0) = true then buf else buf ++ ByteArray.mk (Array.replicate n 0)).size =
    buf.size + n
  cases h0 : (n == 0) with
  | true => simp only [↓reduceIte, beq_iff_eq.mp h0, Nat.add_zero]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ByteArray.size_append]
    change buf.size + (Array.replicate n 0).size = buf.size + n
    rw [Array.size_replicate]

private theorem readU32LE_appendZeroBytes_lt (buf : ByteArray) (n : Nat) {off : Nat}
    (h : off + 4 ≤ buf.size) :
    readU32LE (LeanQbe.T.appendZeroBytes buf n) off = readU32LE buf off := by
  change readU32LE (if (n == 0) = true then buf else buf ++ _) off = readU32LE buf off
  cases (n == 0)
  · exact readU32LE_append_lt buf _ h
  · rfl

private theorem readU64LE_appendZeroBytes_lt (buf : ByteArray) (n : Nat) {off : Nat}
    (h : off + 8 ≤ buf.size) :
    readU64LE (LeanQbe.T.appendZeroBytes buf n) off = readU64LE buf off := by
  change readU64LE (if (n == 0) = true then buf else buf ++ _) off = readU64LE buf off
  cases (n == 0)
  · exact readU64LE_append_lt buf _ h
  · rfl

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
    change m.get? k = match m.get? k with | some v => some v | none => none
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
    cases hpk : (p.1 == k) with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      have heq : p.1 = k := beq_iff_eq.mp hpk
      subst heq; simp only [↓reduceIte, hpNotM, Option.map_some]

private theorem lookupLabel_append (xs ys : List (String × Nat)) (k : String) :
    lookupLabel (xs ++ ys) k =
      match lookupLabel xs k with
      | some v => some v
      | none => lookupLabel ys k := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.cons_append, lookupLabel, List.find?]
    cases (p.1 == k)
    · exact ih
    · rfl

private theorem alignUp_ge_local (n a : Nat) : n ≤ LeanQbe.T.alignUp n a := by
  change n ≤ if (a == 0) = true then n else if (n % a == 0) = true then n else n + (a - n % a)
  cases ha0 : (a == 0) with
  | true => simp only [↓reduceIte]; exact Nat.le_refl _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hr0 : (n % a == 0) with
    | true => simp only [↓reduceIte]; exact Nat.le_refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < a := Nat.pos_of_ne_zero (beq_eq_false_iff_ne.mp ha0)
      have hmod : n % a < a := Nat.mod_lt n hpos
      omega

private theorem packRodataImageAux_names :
    ∀ (maxAl : Nat) (buf : ByteArray) (acc : List LeanQbe.T.RodataEntry)
      (ds : List LeanQbe.T.RodataDef) (pr : LeanQbe.T.PackedRodata),
      LeanQbe.T.packRodataImageAux maxAl buf acc ds = .ok pr →
      pr.entries.map (·.name) = (acc.reverse.map (·.name)) ++ ds.map (·.name)
  | _, _, acc, [], pr, h => by
    injection h with h; subst h
    simp only [List.map_nil, List.append_nil]
  | maxAl, buf, acc, d :: ds, pr, h => by
    change (if (!d.alignOk) = true then _ else _) = Except.ok pr at h
    cases ha : d.alignOk with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have ih := packRodataImageAux_names _ _ _ ds pr h
      simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append] using ih

private theorem packRodataImage_names_nodup {ds : List LeanQbe.T.RodataDef}
    {pr : LeanQbe.T.PackedRodata} (h : LeanQbe.T.packRodataImage ds = .ok pr) :
    (pr.entries.map (·.name)).Nodup := by
  change (if (!LeanQbe.T.listNodup (ds.map LeanQbe.T.RodataDef.name)) = true then _
    else if ds.any (fun d => d.name.isEmpty) = true then _
    else LeanQbe.T.packRodataImageAux 1 ByteArray.empty [] ds) = Except.ok pr at h
  cases htrue : LeanQbe.T.listNodup (ds.map LeanQbe.T.RodataDef.name) with
  | false => rw [htrue] at h; cases h
  | true =>
    rw [htrue] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hemp : ds.any (fun d => d.name.isEmpty) with
    | true => rw [hemp] at h; cases h
    | false =>
      rw [hemp] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnames := packRodataImageAux_names 1 ByteArray.empty [] ds pr h
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hnames
      rw [hnames]
      have rec_nodup : ∀ (xs : List String), LeanQbe.T.listNodup xs = true → xs.Nodup := by
        intro xs; induction xs with
        | nil => intro _; exact List.nodup_nil
        | cons x rest ih =>
          intro h0
          change (!rest.contains x && LeanQbe.T.listNodup rest) = true at h0
          rw [Bool.and_eq_true, Bool.not_eq_true'] at h0
          refine List.nodup_cons.mpr ⟨?_, ih h0.2⟩
          intro hmem
          have hc : rest.contains x = true := List.contains_iff_mem.mpr hmem
          rw [h0.1] at hc; cases hc
      exact rec_nodup _ htrue

/-- End-to-end soundness of `assembleArm64RoCore`: every code instruction in `dirs` decodes under
official Arm `ISA_A64_xml` (`ArmXmlSpec`) and satisfies `ArmMatchesKrakenPage` against
`blob.allLabels` (covering both `.text` labels and `.rodata` symbols for 4 KiB page-aligned
`ADRP + ADD :lo12:`), every pool entry is preserved verbatim, and
`blob.bytes.extract blob.roStart blob.bytes.size = blob.roBytes`. -/
public theorem assembleArm64RoCore_sound (allowRelocs : Bool) (dirs : List Directive)
    (rodata : List LeanQbe.T.RodataDef) (choices : RelaxChoices) (blob : Arm64RoBlob)
    (h : assembleArm64RoCore allowRelocs dirs rodata choices = .ok blob) :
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
  have hpackedBind :
      Except.bind (LeanQbe.T.packRodataImage rodata) (fun packed => do
        let st ← pass1Aux choices dirs {}
        let codeEnd := st.pc
        let hasPool := !st.poolVals.isEmpty
        let needPadWord := hasPool && (codeEnd % 8 != 0)
        let poolStart := if needPadWord then codeEnd + 4 else codeEnd
        let poolEnd := poolStart + 8 * st.poolVals.size
        let roAlign := max 8 packed.maxAlign
        let roStart := LeanQbe.T.alignUp poolEnd roAlign
        let roEntries := packed.entries.map fun e => (e.name, roStart + e.offset, e.size, e.align)
        let roLabels := packed.entries.map fun e => (e.name, roStart + e.offset)
        if roLabels.any (fun p => st.labelsMap.contains p.1) then
          throw "assembleArm64Ro: .rodata label collides with .text label"
        let allLabelsMap := roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap
        let allLabels := st.labelsRev.reverse ++ roLabels
        let resolveLabelAt : Nat → String → Except String Int := fun insPc sym =>
          match allLabelsMap.get? sym with
          | some tgtPc => .ok ((tgtPc : Int) - (insPc : Int))
          | none => .error s!"assembleArm64Ro: undefined branch target '{sym}'"
        let resolvePoolAt : Nat → ConstExpr → Except String Int := fun insPc expr => do
          let v ← evalConstInt expr
          let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
          match st.poolMap.get? u with
          | none => throw "assembleArm64Ro: internal missing literal pool entry"
          | some slot =>
            if hslot : slot < st.poolVals.size then
              if st.poolVals[slot] == u then
                .ok ((Int.ofNat (poolStart + slot * 8)) - (Int.ofNat insPc))
              else throw "assembleArm64Ro: internal literal pool value mismatch"
            else throw "assembleArm64Ro: internal literal pool slot out of bounds"
        let resolvePageAt : Nat → String → Except String (Int × Nat) := fun insPc sym =>
          match allLabelsMap.get? sym with
          | some tgtPc => .ok (Int.ofNat (tgtPc / 4096) - Int.ofNat (insPc / 4096), tgtPc % 4096)
          | none => .error s!"assembleArm64Ro: undefined page target '{sym}'"
        let (endPc, codeBuf) ← pass2Aux choices resolveLabelAt resolvePoolAt dirs 0 ByteArray.empty
          (some resolvePageAt)
        if endPc != codeEnd || codeBuf.size != codeEnd then
          throw "assembleArm64Ro: internal Pass 1 / Pass 2 size mismatch"
        let padBuf := if needPadWord then pushU32LE codeBuf 0#32 else codeBuf
        let poolBuf := emitPool st.poolVals.toList padBuf
        let roPad := roStart - poolEnd
        let bytes := LeanQbe.T.appendZeroBytes poolBuf roPad ++ packed.bytes
        .ok {
          core := LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 bytes
          codeEnd
          poolStart
          needPadWord
          poolEntries := st.poolVals.toList
          roStart
          roBytes := packed.bytes
          codeLabels := st.labelsRev.reverse
          roEntries
          allLabels
          roRelocs := packed.relocs
        }) = .ok blob := by
    cases allowRelocs
    · change Except.bind (LeanQbe.T.packRodataImageNoRelocs rodata) _ = .ok blob at h
      unfold LeanQbe.T.packRodataImageNoRelocs at h
      split at h; · cases h
      exact h
    · exact h
  clear h
  have h := hpackedBind
  clear hpackedBind
  cases hpk : LeanQbe.T.packRodataImage rodata with
  | error _ => rw [hpk] at h; cases h
  | ok packed =>
    rw [hpk] at h; dsimp only [Except.bind] at h
    cases h1 : pass1Aux choices dirs {} with
    | error _ => rw [h1] at h; cases h
    | ok st =>
      rw [h1] at h
      let needPad := !st.poolVals.isEmpty && (st.pc % 8 != 0)
      let poolStart := if needPad = true then st.pc + 4 else st.pc
      let poolEnd := poolStart + 8 * st.poolVals.size
      let roStart := LeanQbe.T.alignUp poolEnd (max 8 packed.maxAlign)
      let roLabels := packed.entries.map fun e => (e.name, roStart + e.offset)
      cases hnoCol : roLabels.any (fun p => st.labelsMap.contains p.1) with
      | true =>
        change (if roLabels.any (fun p => st.labelsMap.contains p.1) = true then _ else _) =
          Except.ok blob at h
        rw [hnoCol] at h; cases h
      | false =>
        change (if roLabels.any (fun p => st.labelsMap.contains p.1) = true then _ else _) =
          Except.ok blob at h
        rw [hnoCol] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hinv := pass1Aux_inv choices dirs {} st pass1Inv_init h1
        have hpinv := pass1Aux_poolInv choices dirs {} st pass1PoolInv_init h1
        rcases hinv with ⟨hpc4, hndRev, _, hmapEq⟩
        let allMap := roLabels.foldl (fun m p => m.insert p.1 p.2) st.labelsMap
        let rLbl : Nat → String → Except String Int := fun insPc sym =>
          match allMap.get? sym with
          | some tgtPc => .ok ((tgtPc : Int) - (insPc : Int))
          | none => .error s!"assembleArm64Ro: undefined branch target '{sym}'"
        let rPool : Nat → ConstExpr → Except String Int := fun insPc expr => do
          let v ← evalConstInt expr
          let u := UInt64.ofBitVec (BitVec.ofInt 64 v)
          match st.poolMap.get? u with
          | none => throw "assembleArm64Ro: internal missing literal pool entry"
          | some slot =>
            if h : slot < st.poolVals.size then
              if st.poolVals[slot] == u then
                .ok ((Int.ofNat (poolStart + slot * 8)) - (Int.ofNat insPc))
              else throw "assembleArm64Ro: internal literal pool value mismatch"
            else throw "assembleArm64Ro: internal literal pool slot out of bounds"
        let rPage : Nat → String → Except String (Int × Nat) := fun insPc sym =>
          match allMap.get? sym with
          | some tgtPc => .ok (Int.ofNat (tgtPc / 4096) - Int.ofNat (insPc / 4096), tgtPc % 4096)
          | none => .error s!"assembleArm64Ro: undefined page target '{sym}'"
        change Except.bind (pass2Aux choices rLbl rPool dirs 0 ByteArray.empty (some rPage)) _ =
          .ok blob at h
        cases h2 : pass2Aux choices rLbl rPool dirs 0 ByteArray.empty (some rPage) with
        | error _ => rw [h2] at h; cases h
        | ok res =>
          rcases res with ⟨endPc, codeBuf⟩
          rw [h2] at h; dsimp only [Except.bind] at h
          have ⟨hendPc, hcodeSz⟩ := pass1Aux_pc_eq choices (some rPage) dirs {} st rLbl rPool
            ByteArray.empty codeBuf endPc h1 h2 rfl
          subst hendPc
          simp only [bne_self_eq_false, hcodeSz, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hpadSz :
              (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf).size = poolStart := by
            dsimp only [poolStart]; cases needPad
            · simp only [Bool.false_eq_true, ↓reduceIte, hcodeSz]
            · simp only [↓reduceIte, size_pushU32LE, hcodeSz]
          have hpoolBufSz :
              (emitPool st.poolVals.toList
                (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf)).size = poolEnd := by
            rw [size_emitPool, hpadSz, Array.length_toList]
          have hroLe : poolEnd ≤ roStart := alignUp_ge_local poolEnd (max 8 packed.maxAlign)
          have hpreSz :
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf))
                (roStart - poolEnd)).size = roStart := by
            rw [size_appendZeroBytes, hpoolBufSz]; omega
          have hbytesSz :
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf))
                (roStart - poolEnd) ++ packed.bytes).size = roStart + packed.bytes.size := by
            rw [ByteArray.size_append, hpreSz]
          have hroExt :
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf))
                (roStart - poolEnd) ++ packed.bytes).extract roStart
                (roStart + packed.bytes.size) = packed.bytes := by
            have h1 := byteArray_extract_append_suffix
              (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf))
                (roStart - poolEnd))
              packed.bytes
            rwa [hpreSz] at h1
          have hndCode : (st.labelsRev.reverse.map Prod.fst).Nodup := by
            rw [List.map_reverse]
            exact List.pairwise_reverse.mpr (hndRev.imp fun hne => Ne.symm hne)
          have hndRo : (roLabels.map Prod.fst).Nodup := by
            have := packRodataImage_names_nodup hpk
            simpa only [roLabels, List.map_map, Function.comp_def] using this
          have hdisjMap : ∀ p ∈ roLabels, st.labelsMap.contains p.1 = false := by
            intro p hp
            cases hc : st.labelsMap.contains p.1 with
            | false => rfl
            | true =>
              have hany : roLabels.any (fun q => st.labelsMap.contains q.1) = true :=
                List.any_eq_true.mpr ⟨p, hp, hc⟩
              rw [hany] at hnoCol; cases hnoCol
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
              allMap.get? k = lookupLabel (st.labelsRev.reverse ++ roLabels) k := by
            intro k
            rw [foldl_insert_get? roLabels st.labelsMap hndRo hdisjMap k, hmapEq k,
              lookupLabel_append]
          have hcodeLePool : st.pc ≤ poolStart := by
            dsimp only [poolStart]
            cases needPad <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          have hreadFinal : ∀ off, off + 4 ≤ st.pc →
              readU32LE (LeanQbe.T.appendZeroBytes
                (emitPool st.poolVals.toList
                  (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf))
                (roStart - poolEnd) ++ packed.bytes) off = readU32LE codeBuf off := by
            intro off hoff
            rw [readU32LE_append_lt _ _ (by rw [hpreSz]; omega)]
            rw [readU32LE_appendZeroBytes_lt _ _ (by rw [hpoolBufSz]; dsimp only [poolEnd]; omega)]
            rw [readU32LE_emitPool_lt _ _
              (by
                rw [hpadSz]; dsimp only [poolStart]
                cases needPad <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)]
            cases needPad
            · rfl
            · exact readU32LE_pushU32LE_lt codeBuf 0#32 (by rw [hcodeSz]; omega)
          let finalBlob : Arm64RoBlob :=
            { core := LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64
                (LeanQbe.T.appendZeroBytes
                  (emitPool st.poolVals.toList
                    (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf))
                  (roStart - poolEnd) ++ packed.bytes),
              codeEnd := st.pc,
              poolStart,
              needPadWord := needPad,
              poolEntries := st.poolVals.toList,
              roStart,
              roBytes := packed.bytes,
              codeLabels := st.labelsRev.reverse,
              roEntries :=
                packed.entries.map fun e => (e.name, roStart + e.offset, e.size, e.align),
              allLabels := st.labelsRev.reverse ++ roLabels,
              roRelocs := packed.relocs }
          have hcodeSound : DirsBytesSoundPage choices codeBuf
              (lookupLabel (st.labelsRev.reverse ++ roLabels))
              (lookupPoolAddrRo finalBlob) dirs 0 := by
            refine pass2Aux_sound choices st rLbl rPool (some rPage) _ _
              (fun l off hm => lookupLabel_of_mem_nodup hndAll
                (List.mem_append_left _ (List.mem_reverse.mpr hm)))
              ?hrLbl ?hrPool ?hrPage dirs {} ByteArray.empty codeBuf st.pc h1 h2 rfl
            · intro pc l d hr
              dsimp only [rLbl] at hr
              cases hg : allMap.get? l with
              | none => rw [hg] at hr; cases hr
              | some tgt =>
                rw [hg] at hr; injection hr with hr
                exact ⟨tgt, (hallMapEq l).symm.trans hg, hr.symm⟩
            · intro pc expr d hr
              exact resolvePoolAt_sound st hpinv.1 poolStart pc expr d _ _ _ hr
            · intro pc rp l pg lo hopt hr
              injection hopt with hopt; subst hopt
              dsimp only [rPage] at hr
              cases hg : allMap.get? l with
              | none => rw [hg] at hr; cases hr
              | some tgt =>
                rw [hg] at hr; injection hr with hr; injection hr with hpg hlo
                exact ⟨tgt, (hallMapEq l).symm.trans hg, hpg.symm, hlo.symm⟩
          refine ⟨hcodeLePool, by rw [Array.length_toList]; exact hroLe,
            hbytesSz, ?_, hpc4, hndAll,
            dirsBytesSoundPage_ext choices codeBuf _ _ _ st.pc hreadFinal dirs {} st h1
              (Nat.le_refl _) hcodeSound,
            fun s hs => ?_⟩
          · dsimp only [Arm64RoBlob.bytes, LeanQbe.T.Asm.CodeBlob.mkChecked]
            rw [hbytesSz]; exact hroExt
          · dsimp only [Arm64RoBlob.bytes, LeanQbe.T.Asm.CodeBlob.mkChecked]
            have hs' : s < st.poolVals.size := by rw [← Array.length_toList]; exact hs
            rw [readU64LE_append_lt _ _
              (by rw [hpreSz]; dsimp only [poolEnd, poolStart, needPad] at hroLe ⊢; omega)]
            rw [readU64LE_appendZeroBytes_lt _ _
              (by rw [hpoolBufSz]; dsimp only [poolEnd, poolStart, needPad]; omega)]
            have hslot := readU64LE_emitPool_slot st.poolVals.toList
              (if needPad = true then pushU32LE codeBuf 0#32 else codeBuf) s hs
            rwa [hpadSz] at hslot

/-- End-to-end soundness of `assembleArm64Ro` (`allowRelocs = false`). -/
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
      readU64LE blob.bytes (blob.poolStart + 8 * s) = blob.poolEntries[s]) :=
  assembleArm64RoCore_sound false dirs rodata choices blob h

/-- End-to-end soundness of `assembleArm64RoReloc` (`allowRelocs = true`). -/
public theorem assembleArm64RoReloc_sound (dirs : List Directive)
    (rodata : List LeanQbe.T.RodataDef) (choices : RelaxChoices) (blob : Arm64RoBlob)
    (h : assembleArm64RoReloc dirs rodata choices = .ok blob) :
    blob.codeEnd ≤ blob.poolStart ∧
    blob.poolStart + 8 * blob.poolEntries.length ≤ blob.roStart ∧
    blob.bytes.size = blob.roStart + blob.roBytes.size ∧
    blob.bytes.extract blob.roStart blob.bytes.size = blob.roBytes ∧
    blob.codeEnd % 4 = 0 ∧
    (blob.allLabels.map Prod.fst).Nodup ∧
    DirsBytesSoundPage choices blob.bytes (lookupLabel blob.allLabels) (lookupPoolAddrRo blob)
      dirs 0 ∧
    (∀ (s : Nat) (hs : s < blob.poolEntries.length),
      readU64LE blob.bytes (blob.poolStart + 8 * s) = blob.poolEntries[s]) :=
  assembleArm64RoCore_sound true dirs rodata choices blob h

end LeanQbe.T.Arm64.AsmV2
