module

public import LeanQbe.T.Arm64.Native.ByteSemDecodeAlu

/-!
# AArch64 Canonical Normalization Proofs & Decode Determinism
(`LeanQbe.T.Arm64.Native.ByteSemDecode`)

Re-exports `noLitAddr*`, primitive operand decoders, `decodeToKrakenWith` / `decodeToKraken`, and
`normInstr` / `opClean_of_normInstr` from `LeanQbe.T.Arm64.Native.ByteSemDecodeAlu`, and proves:
1. Per-family and top-level `normInstr_eq_decodeToKrakenWith`: every `ArmMatchesKraken` /
   `noLitAddrInstr` instruction normalizes to `decodeToKrakenWith`.
2. `armMatchesKraken_deterministic` and `armXmlKrakenDecodeRel_deterministic`: decode determinism.
3. `decodeToKraken_of_decodeRel`: constructive decoding matches the official Arm XML decode
   relation on emitted LeanQbe AArch64 code.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Native

open Kraken
open LeanQbe.T
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge













/-! ## 5. Arithmetic, `ConstExpr`, and Matcher Equivalence Lemmas -/

public theorem int64_eq_of_toBitVec_eq {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with | ofUInt64 x => cases b with | ofUInt64 y =>
    congr; exact UInt64.toBitVec_inj.mp h

public theorem int64_ofInt_toInt (x : Int64) : Int64.ofInt x.toInt = x := by
  apply int64_eq_of_toBitVec_eq
  simp

private theorem int64_ofInt_natCast (n : Nat) : Int64.ofInt (Int.ofNat n) = Int64.ofNat n := by
  apply int64_eq_of_toBitVec_eq
  simp [Int64.toBitVec_ofInt, Int64.toBitVec_ofNat']

@[scoped grind =] private theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  bv_omega

@[scoped grind =] private theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  bv_omega

public theorem evalConstInt_interp [Labels] (p : Std.Rco Int64) :
    ∀ {c : ConstExpr} {v : Int}, evalConstInt c = .ok v →
      c.interp! p = Int64.ofInt v
  | .int64 i, _, h => by
    dsimp only [evalConstInt] at h
    simp only [Except.ok.injEq] at h
    subst h
    exact (int64_ofInt_toInt i).symm
  | .add a b, v, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error _ => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error _ => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; dsimp only at h
        simp only [Except.ok.injEq] at h
        subst h
        dsimp only [ConstExpr.interp!]
        rw [evalConstInt_interp p ha, evalConstInt_interp p hb]
        apply int64_eq_of_toBitVec_eq
        simp [Int64.toBitVec_add, Int64.toBitVec_ofInt, bv64_ofInt_add]
  | .sub a b, v, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error _ => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error _ => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; dsimp only at h
        simp only [Except.ok.injEq] at h
        subst h
        dsimp only [ConstExpr.interp!]
        rw [evalConstInt_interp p ha, evalConstInt_interp p hb]
        apply int64_eq_of_toBitVec_eq
        simp [Int64.toBitVec_sub, Int64.toBitVec_ofInt, bv64_ofInt_sub]
  | .lo12 e, v, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases he : evalConstInt e with
    | error _ => rw [he] at h; cases h
    | ok ve =>
      rw [he] at h; dsimp only at h
      simp only [Except.ok.injEq] at h
      subst h
      dsimp only [ConstExpr.interp!]
      rw [evalConstInt_interp p he]
      have hbv : BitVec.ofInt 64 (Int64.ofInt ve).toInt = BitVec.ofInt 64 ve := by
        have h1 : (Int64.ofInt ve).toBitVec = BitVec.ofInt 64 ve := Int64.toBitVec_ofInt ve
        have h2 : BitVec.ofInt 64 (Int64.ofInt ve).toInt = (Int64.ofInt ve).toBitVec := by
          change BitVec.ofInt 64 (Int64.ofInt ve).toBitVec.toInt = _
          exact BitVec.ofInt_toInt
        exact h2.trans h1
      rw [hbv]
      apply int64_eq_of_toBitVec_eq
      simp [Int64.toBitVec_ofInt]
  | .label _, _, h | .before_current_instruction, _, h | .after_current_instruction, _, h
  | .pg_hi21 _, _, h => by dsimp only [evalConstInt] at h; cases h

private theorem bv_ofInt_toInt_int64_ofInt (w : Nat) (v : Int)
    (hw : w = 32 ∨ w = 64) :
    BitVec.ofInt w (Int64.ofInt v).toInt = BitVec.ofInt w v := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (Int64.ofInt v).toBitVec = BitVec.ofInt 64 v := Int64.toBitVec_ofInt v
  have h2 : BitVec.ofInt 64 (Int64.ofInt v).toInt = (Int64.ofInt v).toBitVec := by
    change BitVec.ofInt 64 (Int64.ofInt v).toBitVec.toInt = _
    exact BitVec.ofInt_toInt
  have h3 := congrArg BitVec.toNat (h2.trans h1)
  simp only [BitVec.toNat_ofInt] at h3 ⊢
  rcases hw with rfl | rfl
  · have hm : (2 ^ 64 : Int) = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
    omega
  · exact h3

private theorem normBranchTarget_of_matches {bits raw pcOff off : Nat}
    {labelsNat : String → Option Nat} {tgt : ConstExpr}
    (h : pcRelTargetMatches bits raw pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off) :
    normBranchTarget off labelsNat tgt =
      some (.int64 (Int64.ofInt (signedWordDelta bits raw))) := by
  cases tgt with
  | int64 i =>
    dsimp only [pcRelTargetMatches] at h
    dsimp only [normBranchTarget]
    simp only [Option.some.injEq, ConstExpr.int64.injEq]
    rw [h, int64_ofInt_toInt]
  | label l =>
    rcases h with ⟨tgtPc, hlab, hdelta⟩
    dsimp only [normBranchTarget]
    have hlab' : labelsNat l = some tgtPc := hlab
    rw [hlab']
    simp only [Option.map_some, Option.some.injEq, ConstExpr.int64.injEq]
    apply int64_eq_of_toBitVec_eq
    have hpc : (Int64.ofNat pcOff).toBitVec = (Int64.ofNat off).toBitVec :=
      congrArg Int64.toBitVec hoff
    simp only [Int64.toBitVec_ofNat'] at hpc
    have hbv := congrArg BitVec.toNat hpc
    simp only [BitVec.toNat_ofNat] at hbv
    have heq : BitVec.ofInt 64 ((tgtPc : Int) - (off : Int)) =
        BitVec.ofInt 64 (signedWordDelta bits raw) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofInt]
      omega
    rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt]
    exact heq
  | before_current_instruction | after_current_instruction | add _ _ | sub _ _
  | pg_hi21 _ | lo12 _ => exact False.elim h

private theorem normAddSubE_of_matches {immOp extOp : ArmXmlOp} {w : RegWidth}
    {rdCode rnCode : Nat} {rhs : ExtOrImmReg} {dec : ArmXmlDecoded}
    (h : addSubEMatches immOp extOp w rdCode rnCode rhs dec) :
    dec.width = w ∧ dec.vals.fget .rd = rdCode ∧ dec.vals.fget .rn = rnCode ∧
    ((dec.op = immOp ∧ ∃ sh,
        normExtOrImmReg rhs =
          some (.imm { imm := .int64 (Int64.ofNat (dec.vals.fget .imm12)), shift := sh }) ∧
        decImmShift (dec.vals.fget .sh) = sh) ∨
     (dec.op = extOp ∧
        normExtOrImmReg rhs = some (.ext {
          reg := ⟨expectedExtRegWidth w (decExtendType (dec.vals.fget .option)),
            decRegOrZr (expectedExtRegWidth w (decExtendType (dec.vals.fget .option)))
              (dec.vals.fget .rm)⟩
          ext := ⟨decExtendType (dec.vals.fget .option),
            (decExtendAmt (dec.vals.fget .imm3)).getD .E0⟩
        }) ∧
        ∃ a, decExtendAmt (dec.vals.fget .imm3) = some a)) := by
  rcases h with ⟨hw, hrd, hrn, hm⟩
  refine ⟨hw, hrd, hrn, ?_⟩
  cases rhs with
  | imm im =>
    rcases im with ⟨imm, shift⟩
    rcases hm with ⟨hop, hsh, v, hev, hveq⟩
    refine Or.inl ⟨hop, shift, ?_, by rw [hsh, decImmShift_immShiftCode]⟩
    dsimp only [normExtOrImmReg, normConstExpr]
    rw [hev]; dsimp only
    rw [hveq, int64_ofInt_natCast]
    rfl
  | ext er =>
    rcases er with ⟨reg, ext⟩
    rcases reg with ⟨rw, rreg⟩
    rcases ext with ⟨etype, eamt⟩
    rcases hm with ⟨hop, hrw, hrm, hopt, himm3⟩
    dsimp only at hrw hrm hopt himm3
    subst hrw
    have ha : decExtendAmt (dec.vals.fget .imm3) = some eamt := by
      rw [himm3, decExtendAmt_extendAmtCode]
    have ht : decExtendType (dec.vals.fget .option) = etype := by
      rw [hopt, decExtendType_extendTypeCode]
    refine Or.inr ⟨hop, ?_, eamt, ha⟩
    dsimp only [normExtOrImmReg]
    simp only [Option.some.injEq]
    have hreg : (⟨expectedExtRegWidth w etype, decRegOrZr (expectedExtRegWidth w etype)
        (dec.vals.fget .rm)⟩ : RegOrZrW) = ⟨expectedExtRegWidth w etype, rreg⟩ := by
      congr 1
      rw [hrm, decRegOrZr_regZrCode]
    rw [ht, ha]
    dsimp only [Option.getD]
    rw [hreg]

private theorem decLogImmConst_of_matches {w : RegWidth} {dec : ArmXmlDecoded} {c : ConstExpr}
    (hw : dec.width = w) (h : logImmMatches w dec c) :
    normLogImmExpr w c = decLogImmConst dec := by
  rcases h with ⟨v, hev, hdb⟩
  dsimp only [normLogImmExpr, decLogImmConst]
  rw [hev, hw]; dsimp only
  cases w <;> (dsimp only at hdb ⊢; rw [hdb]; rfl)

private theorem normAddrExpr_memPos_of_matches {scale : Nat} {dec : ArmXmlDecoded} {a : AddrExpr}
    (h : memPosMatches scale dec a) :
    normAddrExpr a = some {
      base := decRegOrSp .W64 (dec.vals.fget .rn)
      off := .imm { imm := .int64 (Int64.ofNat (dec.vals.fget .imm12 * scale)), index := none }
    } := by
  rcases a with ⟨base, off⟩
  rcases h with ⟨hrn, imm, offV, hoff, hev, hveq⟩
  subst hoff
  dsimp only [normAddrExpr, normConstExpr, bind, Option.bind]
  rw [hev]; dsimp only
  rw [hveq, int64_ofInt_natCast]
  simp only [Option.some.injEq]
  congr 1
  rw [hrn, decRegOrSp_regSpCode]

private theorem normAddrExpr_memReg_of_matches {scale : Nat} {dec : ArmXmlDecoded} {a : AddrExpr}
    (h : memRegMatches scale dec a) :
    ∃ extType amt,
      decMemExtendType (dec.vals.fget .option) = some extType ∧
      decMemExtendAmt scale (dec.vals.fget .sBit) = some amt ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .reg {
          reg := ⟨expectedMemRegWidth extType,
            decRegOrZr (expectedMemRegWidth extType) (dec.vals.fget .rm)⟩
          ext := ⟨extType, amt⟩
        }
      } := by
  rcases a with ⟨base, off⟩
  rcases h with ⟨hrn, reg, ext, hoff, hrw, hrm, hopt, hsbit⟩
  rcases reg with ⟨rw, rreg⟩
  rcases ext with ⟨etype, eamt⟩
  subst hoff; dsimp only at hrw hrm hopt hsbit
  subst hrw
  have ht : decMemExtendType (dec.vals.fget .option) = some etype := by
    rw [hopt, decMemExtendType_memExtendTypeCode]
  have ha : decMemExtendAmt scale (dec.vals.fget .sBit) = some eamt :=
    decMemExtendAmt_of_matches hsbit
  refine ⟨etype, eamt, ht, ha, ?_⟩
  dsimp only [normAddrExpr]
  simp only [Option.some.injEq]
  congr 1
  · rw [hrn, decRegOrSp_regSpCode]
  · congr 1; congr 1; congr 1
    rw [hrm, decRegOrZr_regZrCode]

private theorem normPairMem_of_matches {isLoad : Bool} {offOp preOp postOp : ArmXmlOp}
    {w : RegWidth} {rt1 rt2 : RegOrZr w} {a : AddrExpr} {dec : ArmXmlDecoded}
    (h : pairMemMatches isLoad offOp preOp postOp w rt1 rt2 a dec) :
    ∃ idx, dec.op = pairMemOpForIndex offOp preOp postOp idx ∧ dec.width = w ∧
      (isLoad = true → dec.vals.fget .rt ≠ dec.vals.fget .rt2) ∧
      (idx.isSome = true → dec.vals.fget .rn ≠ 31 →
        dec.vals.fget .rt ≠ dec.vals.fget .rn ∧ dec.vals.fget .rt2 ≠ dec.vals.fget .rn) ∧
      decRegOrZr w (dec.vals.fget .rt) = rt1 ∧
      decRegOrZr w (dec.vals.fget .rt2) = rt2 ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .imm {
          imm := .int64 (Int64.ofInt
            (signedPairDelta (if w == .W64 then 8 else 4) (dec.vals.fget .imm7)))
          index := idx
        }
      } := by
  rcases h with ⟨hw, hrt1, hrt2, hrn, hldp, imm, idx, offV, hoff, hwb, hop, hev, hveq⟩
  refine ⟨idx, hop, hw, fun hl => by rw [hrt1, hrt2]; exact hldp hl,
    fun hi hrn31 => by rw [hrt1, hrt2, hrn]; exact hwb hi (hrn ▸ hrn31),
    by rw [hrt1, decRegOrZr_regZrCode], by rw [hrt2, decRegOrZr_regZrCode], ?_⟩
  rcases a with ⟨base, off⟩
  subst hoff
  dsimp only [normAddrExpr, normConstExpr, bind, Option.bind]
  rw [hev, hveq]; dsimp only
  simp only [Option.some.injEq]
  congr 1
  rw [hrn, decRegOrSp_regSpCode]

private theorem shiftReg_of_matches {op : ArmXmlOp} {allowRor : Bool} {w : RegWidth}
    {rd rn : RegOrZr w} {sr : ShiftRegExpr w} {dec : ArmXmlDecoded}
    (h : shiftRegMatches op allowRor rd rn sr dec) :
    dec.op = op ∧ dec.width = w ∧
    (allowRor = false → decShiftType (dec.vals.fget .shift) ≠ .ROR) ∧
    dec.vals.fget .imm6 < w.bits ∧
    decRegOrZr w (dec.vals.fget .rd) = rd ∧
    decRegOrZr w (dec.vals.fget .rn) = rn ∧
    { reg := decRegOrZr w (dec.vals.fget .rm)
      amount := Int64.ofNat (dec.vals.fget .imm6)
      shift := decShiftType (dec.vals.fget .shift) } = sr := by
  rcases h with ⟨hop, hw, hror, hrd, hrn, hrm, hsh, himm6, hamt⟩
  refine ⟨hop, hw, ?_, himm6, by rw [hrd, decRegOrZr_regZrCode],
    by rw [hrn, decRegOrZr_regZrCode], ?_⟩
  · intro ha; rw [hsh, decShiftType_shiftTypeCode]; exact hror ha
  · rcases sr with ⟨sreg, samt, ssh⟩
    dsimp only at hrm hsh hamt
    have hwb : w.bits ≤ 64 := by cases w <;> decide
    have hamtEq : Int64.ofNat (dec.vals.fget .imm6) = samt := by
      apply int64_eq_of_toBitVec_eq
      have h1 : (Int64.ofNat (dec.vals.fget .imm6)).toBitVec =
          BitVec.ofNat 64 (dec.vals.fget .imm6) := Int64.toBitVec_ofNat'
      have h2 : samt.toBitVec = BitVec.ofInt 64 samt.toInt := by
        change samt.toBitVec = BitVec.ofInt 64 samt.toBitVec.toInt
        exact BitVec.ofInt_toInt.symm
      rw [h1, h2, hamt]
      simp [Int.ofNat_eq_natCast]
    have hreg : decRegOrZr w (dec.vals.fget .rm) = sreg := by rw [hrm, decRegOrZr_regZrCode]
    have hshEq : decShiftType (dec.vals.fget .shift) = ssh := by
      rw [hsh, decShiftType_shiftTypeCode]
    simp only [hreg, hamtEq, hshEq]

private theorem decodeMemScalar_pos {posOp regOp : ArmXmlOp} {w : RegWidth}
    {scale rtCode : Nat} {a : AddrExpr} {dec : ArmXmlDecoded}
    (hm : memScalarMatches posOp regOp w scale rtCode a dec) :
    dec.width = w ∧ dec.vals.fget .rt = rtCode ∧
    ((dec.op = posOp ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .imm { imm := .int64 (Int64.ofNat (dec.vals.fget .imm12 * scale)), index := none }
      }) ∨
     (dec.op = regOp ∧ ∃ extType amt,
      decMemExtendType (dec.vals.fget .option) = some extType ∧
      decMemExtendAmt scale (dec.vals.fget .sBit) = some amt ∧
      normAddrExpr a = some {
        base := decRegOrSp .W64 (dec.vals.fget .rn)
        off := .reg {
          reg := ⟨expectedMemRegWidth extType,
            decRegOrZr (expectedMemRegWidth extType) (dec.vals.fget .rm)⟩
          ext := ⟨extType, amt⟩
        }
      })) := by
  rcases hm with ⟨hw, hrt, hpos | hreg⟩
  · exact ⟨hw, hrt, Or.inl ⟨hpos.1, normAddrExpr_memPos_of_matches hpos.2⟩⟩
  · exact ⟨hw, hrt, Or.inr ⟨hreg.1, normAddrExpr_memReg_of_matches hreg.2⟩⟩


private theorem normUnscaledAddrExpr_of_matches {op : ArmXmlOp} {w : RegWidth}
    {rtCode : Nat} {u : UnscaledAddrExpr} {dec : ArmXmlDecoded}
    (hm : memUnscaledMatches op w rtCode u dec) :
    dec.op = op ∧ dec.width = w ∧ dec.vals.fget .rt = rtCode ∧
    normUnscaledAddrExpr u = some {
      base := decRegOrSp .W64 (dec.vals.fget .rn)
      imm := .int64 (Int64.ofInt (signedUnscaledImm (dec.vals.fget .imm9)))
    } := by
  rcases hm with ⟨hop, hw, hrt, hrn, off, hev, hoff⟩
  refine ⟨hop, hw, hrt, ?_⟩
  rcases u with ⟨base, imm⟩
  dsimp only at hrn hev
  dsimp only [normUnscaledAddrExpr, normConstExpr]
  simp only [hev, bind, Option.bind, hoff, hrn, decRegOrSp_regSpCode]

/-! ## 6. Master Normalization & Decode Determinism Theorems -/

private theorem normInstr_eq_of_addSubE {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hcase : (∃ rd rn rhs, op = .ADD_e rd rn rhs) ∨ (∃ rd rn rhs, op = .ADDS_e rd rn rhs) ∨
      (∃ rd rn rhs, op = .SUB_e rd rn rhs) ∨ (∃ rd rn rhs, op = .SUBS_e rd rn rhs)) :
    normInstr pcOff labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hcase with ⟨rd, rn, rhs, rfl⟩ | ⟨rd, rn, rhs, rfl⟩ | ⟨rd, rn, rhs, rfl⟩ |
      ⟨rd, rn, rhs, rfl⟩ <;>
  · obtain ⟨hw, hrd, hrn, ⟨hop, sh, hnorm, hsh⟩ | ⟨hop, hnorm, a, ha⟩⟩ :=
      normAddSubE_of_matches hm
    · dsimp only at hw hrd hrn hop hnorm hsh
      subst hw
      delta normInstr decodeToKrakenWith
      dsimp only
      rw [hop, hnorm]
      dsimp only [bind, Option.bind]
      delta decAddSubImmOp
      rw [hrd, hrn, hsh]
      repeat rw [decRegOrSp_regSpCode]
      repeat rw [decRegOrZr_regZrCode]
      exact ⟨rfl, rfl⟩
    · dsimp only at hw hrd hrn hop hnorm ha
      subst hw
      delta normInstr decodeToKrakenWith
      dsimp only
      rw [hop, hnorm, ha]
      dsimp only [bind, Option.bind]
      delta decAddSubImmOp
      rw [hrd, hrn]
      repeat rw [decRegOrSp_regSpCode]
      repeat rw [decRegOrZr_regZrCode]
      exact ⟨rfl, rfl⟩

private theorem w32_beq : (RegWidth.W32 == RegWidth.W32) = true := rfl
private theorem w64_beq : (RegWidth.W64 == RegWidth.W64) = true := rfl

private theorem normInstr_eq_of_memUnscaled {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hcase : (∃ rt u, op = .LDUR rt u) ∨ (∃ rt u, op = .STUR rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .LDURB rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .STURB rt u) ∨
      (∃ rt u, op = .LDURSB rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .LDURH rt u) ∨
      (∃ (h : w = .W32), ∃ rt u, op = h ▸ .STURH rt u) ∨
      (∃ rt u, op = .LDURSH rt u) ∨
      (∃ (h : w = .W64), ∃ rt u, op = h ▸ .LDURSW rt u)) :
    normInstr pcOff labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hcase with ⟨rt, u, rfl⟩ | ⟨rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ |
      ⟨rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ | ⟨rfl, rt, u, rfl⟩ | ⟨rt, u, rfl⟩ |
      ⟨rfl, rt, u, rfl⟩ <;>
  · obtain ⟨hop, hw, hrt, hnorm⟩ := normUnscaledAddrExpr_of_matches hm
    dsimp only at hop hw hrt hnorm
    subst hw
    delta normInstr decodeToKrakenWith
    dsimp only
    rw [hop]; dsimp only
    rw [hnorm]
    dsimp only [bind, Option.bind]
    delta decMemUnscaled
    rw [hrt]
    repeat rw [decRegOrZr_regZrCode]
    exact ⟨rfl, rfl⟩

private theorem shiftType_bne_ror : ∀ {s : ShiftType}, s ≠ .ROR → (s != .ROR) = true
  | .LSL, _ => rfl
  | .LSR, _ => rfl
  | .ASR, _ => rfl
  | .ROR, h => absurd rfl h

private theorem normInstr_eq_of_memScalar {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hcase : (∃ rt a, op = .LDR rt (.addr a)) ∨ (∃ rt a, op = .STR rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .LDRB rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .STRB rt a) ∨
      (∃ rt a, op = .LDRSB rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .LDRH rt a) ∨
      (∃ (h : w = .W32), ∃ rt a, op = h ▸ .STRH rt a) ∨
      (∃ rt a, op = .LDRSH rt a) ∨
      (∃ (h : w = .W64), ∃ rt a, op = h ▸ .LDRSW rt (.addr a))) :
    normInstr pcOff labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hcase with ⟨rt, a, rfl⟩ | ⟨rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ |
      ⟨rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ | ⟨rfl, rt, a, rfl⟩ | ⟨rt, a, rfl⟩ |
      ⟨rfl, rt, a, rfl⟩ <;>
  · obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ :=
      decodeMemScalar_pos hm
    · dsimp only at hw hrt hop hnorm
      subst hw
      delta normInstr decodeToKrakenWith
      dsimp only
      rw [hop]; dsimp only
      rw [hnorm]
      delta scaleOfScalarMemOp
      simp (decide := true) only [reduceIte]
      dsimp only [bind, Option.bind]
      delta decMemScalar
      rw [hrt]
      repeat rw [decRegOrZr_regZrCode]
      exact ⟨rfl, rfl⟩
    · dsimp only at hw hrt hop ht ha hnorm
      subst hw
      delta normInstr decodeToKrakenWith
      dsimp only
      rw [hop]; dsimp only
      delta scaleOfScalarMemOp
      simp (decide := true) only [reduceIte]
      dsimp only [bind, Option.bind]
      rw [ht, ha]
      dsimp only [bind, Option.bind]
      rw [hnorm]
      delta decMemScalar
      rw [hrt]
      repeat rw [decRegOrZr_regZrCode]
      exact ⟨rfl, rfl⟩

/-- Every instruction satisfying `ArmMatchesKraken` (with `noLitAddrInstr`) normalizes to the
canonical output of `decodeToKrakenWith readPool dec`, provided `readPool` agrees with `poolAddr`
on literal-pool loads. -/
private def isAluImmOp {w : RegWidth} : Operation w → Bool
  | .AND_i .. | .ORR_i .. | .EOR_i .. | .ANDS_i ..
  | .MOVN .. | .MOVZ .. | .MOVK .. | .SBFM .. | .UBFM .. | .EXTR .. => true
  | _ => false

private theorem normInstr_eq_of_aluImm {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff off : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (halu : isAluImmOp op = true) :
    normInstr off labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  cases op with
  | AND_i rd rn c | ORR_i rd rn c | EOR_i rd rn c =>
    rcases hm with ⟨hop, hw, hrd, hrn, hlog⟩
    dsimp only at hw hrd hrn hop hlog
    have hc := decLogImmConst_of_matches hw hlog
    rcases hlog with ⟨v, hev, hdb⟩; subst hw; dsimp only at hdb
    delta normInstr decodeToKrakenWith decLogImmInstr; dsimp only; rw [hop]
    rw [hc]; delta decLogImmConst
    cases dw <;>
      (dsimp only at hdb ⊢; rw [hdb]; simp only [Option.map_some, bind, Option.bind,
        hrd, hrn, decRegOrSp_regSpCode, decRegOrZr_regZrCode, Option.isSome_some, and_self])
  | ANDS_i rd rn c =>
    rcases hm with ⟨hop, hw, hrd, hrn, hlog⟩
    dsimp only at hw hrd hrn hop hlog
    have hc := decLogImmConst_of_matches hw hlog
    rcases hlog with ⟨v, hev, hdb⟩; subst hw; dsimp only at hdb
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    rw [hc]; delta decLogImmConst
    cases dw <;>
      (dsimp only at hdb ⊢; rw [hdb]; simp only [Option.map_some, bind, Option.bind,
        hrd, hrn, decRegOrZr_regZrCode, Option.isSome_some, and_self])
  | MOVN rd c sh | MOVZ rd c sh | MOVK rd c sh =>
    rcases hm with ⟨hop, hw, hrd, hhw, v, hev, hveq⟩
    dsimp only at hop hw hrd hhw; subst hw
    delta normInstr decodeToKrakenWith decMov16Instr; dsimp only; rw [hop]
    dsimp only [bind, Option.bind, normConstExpr]
    rw [hev, hveq]; dsimp only
    simp only [int64_ofInt_natCast, hrd, hhw,
      decRegOrZr_regZrCode, decMovShift_movShiftCode, Option.isSome_some, and_self]
  | SBFM rd rn immr imms | UBFM rd rn immr imms =>
    rcases hm with ⟨hop, hw, hrd, hrn, himmr, himms, hlt1, hlt2⟩
    dsimp only at hop hw hrd hrn himmr himms; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, himmr, himms, hlt1, hlt2, and_self, ↓reduceIte,
      decRegOrZr_regZrCode, Option.isSome_some]
  | EXTR rd rn rm lsb =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, himms, hlt⟩
    dsimp only at hop hw hrd hrn hrm himms; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, himms, hlt, ↓reduceIte, decRegOrZr_regZrCode,
      Option.isSome_some, and_self]
  | _ => cases halu

private def isBranchOp {w : RegWidth} : Operation w → Bool
  | .ADR .. | .ADRP .. | .B .. | .BL .. | .B_cond .. | .CBZ .. | .CBNZ ..
  | .TBZ .. | .TBNZ .. | .BR .. | .BLR .. | .RET .. | .NOP => true
  | _ => false

private theorem normInstr_eq_of_branch {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff off : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hno : noLitAddrInstr ⟨w, op⟩ = true)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off)
    (hbr : isBranchOp op = true) :
    normInstr off labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  cases op with
  | ADR dst tgt =>
    rcases hm with ⟨hop, _, hrd, htgt⟩; dsimp only at hop hrd
    have hnb : normBranchTarget off labelsNat tgt =
        some (.int64 (Int64.ofInt (signedAdrDelta (vals.fget .immhi) (vals.fget .immlo)))) := by
      cases tgt with
      | label l =>
        rcases htgt with ⟨tgtPc, hlab, hdelta⟩
        dsimp only at hdelta; dsimp only [normBranchTarget]
        have hlab' : labelsNat l = some tgtPc := hlab; rw [hlab']
        simp only [Option.map_some, Option.some.injEq, ConstExpr.int64.injEq]
        apply int64_eq_of_toBitVec_eq
        have hpc : (Int64.ofNat pcOff).toBitVec = (Int64.ofNat off).toBitVec :=
          congrArg Int64.toBitVec hoff
        simp only [Int64.toBitVec_ofNat'] at hpc
        have hbv := congrArg BitVec.toNat hpc; simp only [BitVec.toNat_ofNat] at hbv
        have heq : BitVec.ofInt 64 ((tgtPc : Int) - (off : Int)) =
            BitVec.ofInt 64 (signedAdrDelta (vals.fget .immhi) (vals.fget .immlo)) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; omega
        rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt]; exact heq
      | int64 i =>
        dsimp only [normBranchTarget]; congr 1; congr 1
        have heq : signedAdrDelta (vals.fget .immhi) (vals.fget .immlo) = i.toInt := htgt
        rw [heq]; exact (int64_ofInt_toInt i).symm
      | _ => exact False.elim htgt
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrd, decRegOrZr_regZrCode, hnb, Option.isSome_some, and_self]
  | ADRP dst tgt =>
    rcases hm with ⟨hop, _, hrd, htgt⟩; dsimp only at hop hrd
    cases tgt with
    | label _ => dsimp only [noLitAddrInstr] at hno; cases hno
    | int64 i =>
      have heq : signedAdrDelta (vals.fget .immhi) (vals.fget .immlo) * 4096 = i.toInt := htgt
      delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
      simp only [hrd, decRegOrZr_regZrCode, heq, int64_ofInt_toInt, Option.isSome_some, and_self]
    | _ => exact False.elim htgt
  | B tgt | BL tgt =>
    rcases hm with ⟨hop, htgt⟩; dsimp only at hop
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, normBranchTarget_of_matches htgt hoff,
      Option.isSome_some, and_self]
  | B_cond cc tgt =>
    rcases hm with ⟨hop, hcc, htgt⟩; dsimp only at hop hcc
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hcc, decCondCode_condCode,
      normBranchTarget_of_matches htgt hoff, Option.isSome_some, and_self]
  | CBZ rt tgt | CBNZ rt tgt =>
    rcases hm with ⟨hop, hw, hrt, htgt⟩; dsimp only at hop hw hrt; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrt, decRegOrZr_regZrCode,
      normBranchTarget_of_matches htgt hoff, Option.isSome_some, and_self]
  | TBZ rt bit tgt | TBNZ rt bit tgt =>
    rcases hm with ⟨hop, hbit, _, hb, hrt, htgt⟩; dsimp only at hop hbit hb hrt
    have hrt64 : decRegOrZr .W64 (vals.fget .rt) = .low rt.base .W64 := by
      rcases rt with ⟨rx, w'⟩; rw [hrt]; exact decRegOrZr_regZrCode (.low rx .W64)
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hb, hbit, hrt64, ↓reduceIte,
      normBranchTarget_of_matches htgt hoff, Option.isSome_some, and_self]
  | BR rn | BLR rn | RET rn =>
    rcases hm with ⟨hop, hrn⟩; dsimp only at hop hrn
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrn, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | NOP =>
    have hop : dop = .nop := hm
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [Option.isSome_some, and_self]
  | _ => cases hbr

private def isPairMemOp {w : RegWidth} : Operation w → Bool
  | .LDP .. | .STP .. => true
  | _ => false

private theorem normInstr_eq_of_pairMem {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff off : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (hpm : isPairMemOp op = true) :
    normInstr off labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  cases op with
  | LDP rt1 rt2 a =>
    rcases normPairMem_of_matches hm with ⟨idx, hop, hw, hldp, hwb, hrt1, hrt2, hnorm⟩
    dsimp only at hop hw hldp hwb hrt1 hrt2; subst hw
    have hne : (vals.fget .rt == vals.fget .rt2) = false := beq_false_of_ne (hldp rfl)
    cases idx with
    | none =>
      delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
      delta pairMemOpForIndex decPairMemInstr; dsimp only [bind, Option.bind]
      simp only [hne, Bool.true_and, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, hrt1, hrt2, hnorm, Option.isSome_some, and_self]
    | some i =>
      have hwbF : (vals.fget .rn != 31 &&
          (vals.fget .rt == vals.fget .rn || vals.fget .rt2 == vals.fget .rn)) = false := by
        by_cases h31 : vals.fget .rn = 31
        · simp [h31]
        · obtain ⟨h1, h2⟩ := hwb rfl h31
          simp [beq_false_of_ne h1, beq_false_of_ne h2]
      cases i <;> (
        delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
        delta pairMemOpForIndex decPairMemInstr; dsimp only [bind, Option.bind]
        simp only [hne, hwbF, Bool.true_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          hrt1, hrt2, hnorm, Option.isSome_some, and_self])
  | STP rt1 rt2 a =>
    rcases normPairMem_of_matches hm with ⟨idx, hop, hw, _, hwb, hrt1, hrt2, hnorm⟩
    dsimp only at hop hw hwb hrt1 hrt2; subst hw
    cases idx with
    | none =>
      delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
      delta pairMemOpForIndex decPairMemInstr; dsimp only [bind, Option.bind]
      simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        hrt1, hrt2, hnorm, Option.isSome_some, and_self]
    | some i =>
      have hwbF : (vals.fget .rn != 31 &&
          (vals.fget .rt == vals.fget .rn || vals.fget .rt2 == vals.fget .rn)) = false := by
        by_cases h31 : vals.fget .rn = 31
        · simp [h31]
        · obtain ⟨h1, h2⟩ := hwb rfl h31
          simp [beq_false_of_ne h1, beq_false_of_ne h2]
      cases i <;> (
        delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
        delta pairMemOpForIndex decPairMemInstr; dsimp only [bind, Option.bind]
        simp only [hwbF, Bool.false_and, Bool.true_and, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, hrt1, hrt2, hnorm, Option.isSome_some, and_self])
  | _ => cases hpm

private def isAluRegOp {w : RegWidth} : Operation w → Bool
  | .ADD_s .. | .ADDS_s .. | .SUB_s .. | .SUBS_s ..
  | .AND_s .. | .ORR_s .. | .ORN_s .. | .EOR_s .. | .ANDS_s ..
  | .ADCS .. | .SBCS .. | .CCMP_reg .. | .CCMP_imm .. | .CCMN_imm ..
  | .CSEL .. | .CSINC .. | .CSINV .. | .CSNEG ..
  | .UDIV .. | .SDIV .. | .LSLV .. | .LSRV .. | .ASRV .. | .RORV ..
  | .RBIT .. | .REV16 .. | .REV .. | .CLZ .. | .CLS ..
  | .MADD .. | .MSUB .. | .SMADDL .. | .UMADDL .. | .SMULH .. | .UMULH .. => true
  | _ => false

private theorem normInstr_eq_of_aluReg {dec : ArmXmlDecoded} {w : RegWidth}
    {op : Operation w} {pcOff off : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨w, op⟩ pcOff labelsNat poolAddr)
    (halu : isAluRegOp op = true) :
    normInstr off labelsNat ⟨w, op⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  cases op with
  | ADD_s rd rn sr | ADDS_s rd rn sr | SUB_s rd rn sr | SUBS_s rd rn sr =>
    rcases shiftReg_of_matches hm with ⟨hop, hw, hror, himm6, hrd, hrn, hsr⟩
    dsimp only at hop hw hror himm6 hrd hrn hsr; subst hw
    have hne : (decShiftType (vals.fget .shift) != .ROR) = true := shiftType_bne_ror (hror rfl)
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp (decide := true) only [hne, himm6]
    delta decShiftOp; rw [hrd, hrn, hsr]
    repeat rw [decRegOrZr_regZrCode]
    exact ⟨rfl, rfl⟩
  | AND_s rd rn sr | ORR_s rd rn sr | ORN_s rd rn sr | EOR_s rd rn sr | ANDS_s rd rn sr =>
    rcases shiftReg_of_matches hm with ⟨hop, hw, _, himm6, hrd, hrn, hsr⟩
    dsimp only at hop hw himm6 hrd hrn hsr; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp (decide := true) only [himm6]
    delta decShiftOp; rw [hrd, hrn, hsr]
    repeat rw [decRegOrZr_regZrCode]
    exact ⟨rfl, rfl⟩
  | ADCS rd rn rm | SBCS rd rn rm
  | UDIV rd rn rm | SDIV rd rn rm | LSLV rd rn rm | LSRV rd rn rm | ASRV rd rn rm
  | RORV rd rn rm =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩; dsimp only at hop hw hrd hrn hrm; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | CCMP_reg rn rm nzcv cc =>
    rcases hm with ⟨hop, hw, hrn, hrm, hcc, hnzcv, hlt⟩
    dsimp only at hop hw hrn hrm hcc hnzcv hlt; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrn, hrm, hcc, hnzcv, hlt, ↓reduceIte, decRegOrZr_regZrCode,
      decCondCode_condCode, Option.isSome_some, and_self]
  | CCMP_imm rn imm5 nzcv cc | CCMN_imm rn imm5 nzcv cc =>
    rcases hm with ⟨hop, hw, hrn, himm5, hcc, hnzcv, hlt1, hlt2⟩
    dsimp only at hop hw hrn himm5 hcc hnzcv; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrn, himm5, hcc, hnzcv, hlt1, hlt2, and_self, ↓reduceIte,
      decRegOrZr_regZrCode, decCondCode_condCode, Option.isSome_some]
  | CSEL rd rn rm cc | CSINC rd rn rm cc | CSINV rd rn rm cc | CSNEG rd rn rm cc =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, hcc⟩
    dsimp only at hop hw hrd hrn hrm hcc; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, hcc, decRegOrZr_regZrCode, decCondCode_condCode,
      Option.isSome_some, and_self]
  | RBIT rd rn | REV16 rd rn | REV rd rn | CLZ rd rn | CLS rd rn =>
    rcases hm with ⟨hop, hw, hrd, hrn⟩; dsimp only at hop hw hrd hrn; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | MADD rd rn rm ra | MSUB rd rn rm ra =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, hra⟩; dsimp only at hop hw hrd hrn hrm hra; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, hra, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | SMADDL rd rn rm ra | UMADDL rd rn rm ra =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm, hra⟩; dsimp only at hop hw hrd hrn hrm hra; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, hra, decRegOrZr_regZrCode, w64_beq, ↓reduceIte,
      Option.isSome_some, and_self]
  | SMULH rd rn rm | UMULH rd rn rm =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩; dsimp only at hop hw hrd hrn hrm; subst hw
    delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
    simp only [hrd, hrn, hrm, decRegOrZr_regZrCode, w64_beq, ↓reduceIte,
      Option.isSome_some, and_self]
  | _ => cases halu

private theorem normInstr_eq_of_neon {dec : ArmXmlDecoded}
    {nop : NeonOp} {pcOff off : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨.W64, .NEON nop⟩ pcOff labelsNat poolAddr) :
    normInstr off labelsNat ⟨.W64, .NEON nop⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  cases nop with
  | VLDR mw vt a | VSTR mw vt a =>
    cases mw <;> (
      obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ :=
        decodeMemScalar_pos hm
      · dsimp only at hw hrt hop hnorm; subst hw
        delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
        rw [hnorm]; delta scaleOfScalarMemOp; simp (decide := true) only [reduceIte]
        dsimp only [bind, Option.bind]; delta decMemScalar; rw [hrt]
        repeat rw [decVReg_vRegCode]
        exact ⟨rfl, rfl⟩
      · dsimp only at hw hrt hop ht ha hnorm; subst hw
        delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
        delta scaleOfScalarMemOp; simp (decide := true) only [reduceIte]
        dsimp only [bind, Option.bind]; rw [ht, ha]; dsimp only [bind, Option.bind]
        rw [hnorm]; delta decMemScalar; rw [hrt]
        repeat rw [decVReg_vRegCode]
        exact ⟨rfl, rfl⟩)
  | VLDUR mw vt u | VSTUR mw vt u =>
    cases mw <;> (
      obtain ⟨hop, hw, hrt, hnorm⟩ := normUnscaledAddrExpr_of_matches hm
      dsimp only at hop hw hrt hnorm; subst hw
      delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
      rw [hnorm]; dsimp only [bind, Option.bind]; delta decMemUnscaled; rw [hrt]
      repeat rw [decVReg_vRegCode]
      exact ⟨rfl, rfl⟩)
  | VADD arr vd vn vm | VSUB arr vd vn vm =>
    cases arr <;> (
      rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩; dsimp only at hop hw hrd hrn hrm; subst hw
      delta normInstr normNeonOp decodeToKrakenWith wrapNeon64; dsimp only; rw [hop]
      simp only [bind, Option.bind, hrd, hrn, hrm, decVReg_vRegCode, w64_beq, ↓reduceIte,
        Option.isSome_some, and_self])
  | VBIT2 bitOp vd vn vm =>
    cases bitOp <;> (
      rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩; dsimp only at hop hw hrd hrn hrm; subst hw
      delta normInstr normNeonOp decodeToKrakenWith wrapNeon64; dsimp only; rw [hop]
      simp only [bind, Option.bind, hrd, hrn, hrm, decVReg_vRegCode, w64_beq, ↓reduceIte,
        Option.isSome_some, and_self])
  | VMVN vd vn =>
    rcases hm with ⟨hop, hw, hrd, hrn⟩; dsimp only at hop hw hrd hrn; subst hw
    delta normInstr normNeonOp decodeToKrakenWith wrapNeon64; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrd, hrn, decVReg_vRegCode, w64_beq, ↓reduceIte,
      Option.isSome_some, and_self]
  | SHL_I arr vd vn sh =>
    cases arr <;> (
      rcases hm with ⟨hop, hw, hlt, himm, hrd, hrn⟩
      dsimp only at hop hw himm hrd hrn; subst hw
      delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, himm, hlt, hrd, hrn, decVReg_vRegCode, w64_beq,
        and_self, ↓reduceIte, Option.isSome_some])
  | USHR_I arr vd vn sh =>
    cases arr with
    | v4s =>
      rcases hm with ⟨hop, hw, hlo, hhi, hsum, hrd, hrn⟩
      dsimp only at hop hw hsum hrd hrn; subst hw
      have hlt : vals.fget .imm5 < 32 := by omega
      have hsub : 32 - vals.fget .imm5 = sh := by omega
      delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, hlt, hsub, hrd, hrn, decVReg_vRegCode, w64_beq,
        and_self, ↓reduceIte, Option.isSome_some]
    | v2d =>
      rcases hm with ⟨hop, hw, hlo, hhi, hsum, hrd, hrn⟩
      dsimp only at hop hw hsum hrd hrn; subst hw
      have hlt : vals.fget .imm6 < 64 := by omega
      have hsub : 64 - vals.fget .imm6 = sh := by omega
      delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
      simp only [bind, Option.bind, hlt, hsub, hrd, hrn, decVReg_vRegCode, w64_beq,
        and_self, ↓reduceIte, Option.isSome_some]
  | FMOV_D_X vd xn | INS_D1_X vd xn =>
    rcases hm with ⟨hop, hw, hrd, hrn⟩; dsimp only at hop hw hrd hrn; subst hw
    delta normInstr normNeonOp decodeToKrakenWith wrapNeon64; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrd, hrn, decVReg_vRegCode, decRegOrZr_regZrCode,
      w64_beq, ↓reduceIte, Option.isSome_some, and_self]
  | FMOV_X_D xd vn | UMOV_X_D1 xd vn =>
    rcases hm with ⟨hop, hw, hrd, hrn⟩; dsimp only at hop hw hrd hrn; subst hw
    delta normInstr normNeonOp decodeToKrakenWith wrapNeon64; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrd, hrn, decVReg_vRegCode, decRegOrZr_regZrCode,
      w64_beq, ↓reduceIte, Option.isSome_some, and_self]
  | UMOV_W_S xd vn idx =>
    rcases hm with ⟨hop, hw, hlt, hidx, hrd, hrn⟩; dsimp only at hop hw hidx hrd hrn; subst hw
    delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, hidx, hlt, hrd, hrn, decVReg_vRegCode, decRegOrZr_regZrCode,
      w64_beq, and_self, ↓reduceIte, Option.isSome_some]
  | ZIP1_2D vd vn vm | BSL_16B vd vn vm =>
    rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩; dsimp only at hop hw hrd hrn hrm; subst hw
    delta normInstr normNeonOp decodeToKrakenWith wrapNeon64; dsimp only; rw [hop]
    simp only [bind, Option.bind, hrd, hrn, hrm, decVReg_vRegCode, w64_beq, ↓reduceIte,
      Option.isSome_some, and_self]
  | EXT_16B vd vn vm imm4 =>
    rcases hm with ⟨hop, hw, hlt, himm, hrd, hrn, hrm⟩
    dsimp only at hop hw himm hrd hrn hrm; subst hw
    delta normInstr normNeonOp decodeToKrakenWith; dsimp only; rw [hop]
    simp only [bind, Option.bind, himm, hlt, hrd, hrn, hrm, decVReg_vRegCode, w64_beq,
      and_self, ↓reduceIte, Option.isSome_some]

/-- Every instruction satisfying `ArmMatchesKraken` (with `noLitAddrInstr`) normalizes to the
canonical output of `decodeToKrakenWith readPool dec`, provided `readPool` agrees with `poolAddr`
on literal-pool loads. -/
public theorem normInstr_eq_decodeToKrakenWith
    {dec : ArmXmlDecoded} {ins : _root_.Instr} {pcOff off : Nat}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ins pcOff labelsNat poolAddr)
    (hno : noLitAddrInstr ins = true)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off)
    (hpool : ∀ u addr, poolAddr u = some addr →
      (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int) →
      readPool (dec.vals.fget .imm19) = some u) :
    normInstr off labelsNat ins = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases ins with ⟨w, op⟩
  cases op with
  | ADD_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm (Or.inl ⟨rd, rn, rhs, rfl⟩)
  | ADDS_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm (Or.inr (Or.inl ⟨rd, rn, rhs, rfl⟩))
  | SUB_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inl ⟨rd, rn, rhs, rfl⟩)))
  | SUBS_e rd rn rhs =>
    exact normInstr_eq_of_addSubE (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr ⟨rd, rn, rhs, rfl⟩)))
  | AND_i _ _ _ | ORR_i _ _ _ | EOR_i _ _ _ | ANDS_i _ _ _
  | MOVN _ _ _ | MOVZ _ _ _ | MOVK _ _ _ | SBFM _ _ _ _ | UBFM _ _ _ _ | EXTR _ _ _ _ =>
    exact normInstr_eq_of_aluImm (poolAddr := poolAddr) hm rfl
  | ADR _ _ | ADRP _ _ | B _ | BL _ | B_cond _ _ | CBZ _ _ | CBNZ _ _
  | TBZ _ _ _ | TBNZ _ _ _ | BR _ | BLR _ | RET _ | NOP =>
    exact normInstr_eq_of_branch hm hno hoff rfl
  | LDP _ _ _ | STP _ _ _ =>
    exact normInstr_eq_of_pairMem hm rfl
  | LDR rt src =>
    cases src with
    | addr a => exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm (Or.inl ⟨rt, a, rfl⟩)
    | lit l =>
      cases l with
      | addr _ => dsimp only [noLitAddrInstr] at hno; cases hno
      | pool lp =>
        rcases dec with ⟨raw, dop, dw, vals⟩
        rcases hm with ⟨hop, hw, hrt, v, hev, addr, hpa, hpc⟩
        dsimp only at hop hw hrt hpc
        have hrp := hpool (UInt64.ofBitVec (BitVec.ofInt 64 v)) addr hpa hpc
        subst hw
        delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
        dsimp only [bind, Option.bind, normLiteral]; rw [hev]; dsimp only
        simp only [hrp, hrt, decRegOrZr_regZrCode, Option.isSome_some, and_self]
  | STR rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm (Or.inr (Or.inl ⟨rt, a, rfl⟩))
  | LDRB rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩)))
  | STRB rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩))))
  | LDRSB rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, a, rfl⟩)))))
  | LDRH rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩))))))
  | STRH rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, a, rfl⟩)))))))
  | LDRSH rt a =>
    exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, a, rfl⟩))))))))
  | LDRSW rt src =>
    cases src with
    | addr a =>
      exact normInstr_eq_of_memScalar (poolAddr := poolAddr) hm
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rt, a, rfl⟩))))))))
    | lit l =>
      cases l with
      | addr _ => dsimp only [noLitAddrInstr] at hno; cases hno
      | pool lp =>
        rcases dec with ⟨raw, dop, dw, vals⟩
        rcases hm with ⟨hop, hw, hrt, v, hev, addr, hpa, hpc⟩
        dsimp only at hop hw hrt hpc
        have hrp := hpool (UInt64.ofBitVec (BitVec.ofInt 64 v)) addr hpa hpc
        subst hw
        delta normInstr decodeToKrakenWith; dsimp only; rw [hop]
        dsimp only [bind, Option.bind, normLiteral]; rw [hev]; dsimp only
        simp only [hrp, hrt, decRegOrZr_regZrCode, w64_beq, ↓reduceIte,
          Option.isSome_some, and_self]
  | PRFM prfop a =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ :=
      decodeMemScalar_pos hm
    · dsimp only at hw hrt hop hnorm; subst hw
      delta normInstr decodeToKrakenWith; dsimp only; rw [hop]; dsimp only; rw [hnorm]
      delta scaleOfScalarMemOp; simp (decide := true) only [reduceIte]
      dsimp only [bind, Option.bind]
      delta decMemScalar decPrefetchOp
      cases prfop <;> (rw [hrt]; exact ⟨rfl, rfl⟩)
    · dsimp only at hw hrt hop ht ha hnorm; subst hw
      delta normInstr decodeToKrakenWith; dsimp only; rw [hop]; dsimp only
      delta scaleOfScalarMemOp; simp (decide := true) only [reduceIte]
      dsimp only [bind, Option.bind]
      rw [ht, ha]; dsimp only [bind, Option.bind]; rw [hnorm]
      delta decMemScalar decPrefetchOp
      cases prfop <;> (rw [hrt]; exact ⟨rfl, rfl⟩)
  | LDUR rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm (Or.inl ⟨rt, u, rfl⟩)
  | STUR rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm (Or.inr (Or.inl ⟨rt, u, rfl⟩))
  | LDURB rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩)))
  | STURB rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩))))
  | LDURSB rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, u, rfl⟩)))))
  | LDURH rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩))))))
  | STURH rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rt, u, rfl⟩)))))))
  | LDURSH rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rt, u, rfl⟩))))))))
  | LDURSW rt u =>
    exact normInstr_eq_of_memUnscaled (poolAddr := poolAddr) hm
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rt, u, rfl⟩))))))))
  | ADD_s _ _ _ | ADDS_s _ _ _ | SUB_s _ _ _ | SUBS_s _ _ _
  | AND_s _ _ _ | ORR_s _ _ _ | ORN_s _ _ _ | EOR_s _ _ _ | ANDS_s _ _ _
  | ADCS _ _ _ | SBCS _ _ _ | CCMP_reg _ _ _ _ | CCMP_imm _ _ _ _ | CCMN_imm _ _ _ _
  | CSEL _ _ _ _ | CSINC _ _ _ _ | CSINV _ _ _ _ | CSNEG _ _ _ _
  | UDIV _ _ _ | SDIV _ _ _ | LSLV _ _ _ | LSRV _ _ _ | ASRV _ _ _ | RORV _ _ _
  | RBIT _ _ | REV16 _ _ | REV _ _ | CLZ _ _ | CLS _ _
  | MADD _ _ _ _ | MSUB _ _ _ _ | SMADDL _ _ _ _ | UMADDL _ _ _ _
  | SMULH _ _ _ | UMULH _ _ _ =>
    exact normInstr_eq_of_aluReg hm rfl
  | NEON nop =>
    exact normInstr_eq_of_neon hm
  | _ => exact False.elim hm

/-- **Decode determinism of `ArmMatchesKraken`**: at any instruction `pcOff`, `labelsNat`, and
sound `poolAddr` (at most one constant per pool slot), no two distinct normalized Kraken
instructions match the same `ArmXmlDecoded` record. -/
public theorem armMatchesKraken_deterministic
    {dec : ArmXmlDecoded} {pcOff : Nat}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (hpool : ∀ u₁ u₂ addr, poolAddr u₁ = some addr → poolAddr u₂ = some addr → u₁ = u₂)
    {ins₁ ins₂ : _root_.Instr}
    (hno₁ : noLitAddrInstr ins₁ = true) (hno₂ : noLitAddrInstr ins₂ = true)
    (hm₁ : ArmMatchesKraken dec ins₁ pcOff labelsNat poolAddr)
    (hm₂ : ArmMatchesKraken dec ins₂ pcOff labelsNat poolAddr) :
    normInstr pcOff labelsNat ins₁ = normInstr pcOff labelsNat ins₂ ∧
    (normInstr pcOff labelsNat ins₁).isSome = true := by
  classical
  let P := ∃ u : UInt64, ∃ addr : Nat, poolAddr u = some addr ∧
    (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int)
  let readPool : Nat → Option UInt64 := fun _ =>
    if h : P then some h.choose else none
  have hread : ∀ u addr, poolAddr u = some addr →
      (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int) →
      readPool (dec.vals.fget .imm19) = some u := by
    intro u addr hpa hpc
    have hex : P := ⟨u, addr, hpa, hpc⟩
    simp only [readPool, hex, ↓reduceDIte, Option.some.injEq]
    obtain ⟨addr', hpa', hpc'⟩ := hex.choose_spec
    have haddrEq : addr = addr' := by omega
    subst haddrEq
    exact hpool hex.choose u addr hpa' hpa
  obtain ⟨hn1, hs1⟩ := normInstr_eq_decodeToKrakenWith hm₁ hno₁ rfl hread
  obtain ⟨hn2, _⟩ := normInstr_eq_decodeToKrakenWith hm₂ hno₂ rfl hread
  exact ⟨hn1.trans hn2.symm, hn1 ▸ hs1⟩

private theorem armDecodeWordList_of_readU32LE_local (bs : ByteArray) (off : Nat)
    (hoff : off + 4 ≤ bs.size) (tail : List UInt8) :
    armDecodeWordList ((bs.extract off (off + 4)).data.toList ++ tail) =
      some (readU32LE bs off) := by
  have hexLen : (bs.extract off (off + 4)).size = 4 := by rw [ByteArray.size_extract]; omega
  have hlen : (bs.extract off (off + 4)).data.toList.length = 4 := by
    rw [Array.length_toList]; exact hexLen
  have hk : ∀ (k : Nat) (_hk4 : k < 4),
      ((bs.extract off (off + 4)).data.toList)[k]? = some (bs[off + k]'(by omega)) := by
    intro k hk4
    have hk' : k < (bs.extract off (off + 4)).data.toList.length := by omega
    rw [List.getElem?_eq_getElem hk']
    have hke : k < (bs.extract off (off + 4)).size := by omega
    change some ((bs.extract off (off + 4))[k]'hke) = _
    rw [ByteArray.getElem_extract hke]
  have h0 := hk 0 (by decide); have h1 := hk 1 (by decide)
  have h2 := hk 2 (by decide); have h3 := hk 3 (by decide)
  cases hL : (bs.extract off (off + 4)).data.toList with
  | nil => rw [hL] at hlen; cases hlen
  | cons b0 l1 =>
    cases l1 with
    | nil => rw [hL] at hlen; cases hlen
    | cons b1 l2 =>
      cases l2 with
      | nil => rw [hL] at hlen; cases hlen
      | cons b2 l3 =>
        cases l3 with
        | nil => rw [hL] at hlen; cases hlen
        | cons b3 l4 =>
          cases l4 with
          | cons _ _ => rw [hL] at hlen; simp at hlen
          | nil =>
            rw [hL] at h0 h1 h2 h3
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
              at h0 h1 h2 h3
            subst h0 h1 h2 h3
            simp only [List.cons_append, List.nil_append, armDecodeWordList, Option.some.injEq,
              readU32LE, byteAt, Nat.add_zero]
            simp only [show off < bs.size by omega, show off + 1 < bs.size by omega,
              show off + 2 < bs.size by omega, show off + 3 < bs.size by omega, ↓reduceDIte]

private theorem signedWordDelta_lo (raw : Nat) :
    -(2 ^ 20 : Int) ≤ signedWordDelta 19 raw := by
  unfold signedWordDelta
  have hse : ((BitVec.ofNat 19 raw).signExtend 64).toInt =
      (BitVec.ofNat 19 raw).toInt.bmod (2 ^ min 64 19) :=
    BitVec.toInt_signExtend (BitVec.ofNat 19 raw)
  have hlo : -(2 ^ (19 - 1) : Int) ≤ (BitVec.ofNat 19 raw).toInt := BitVec.le_toInt _
  have hhi : (BitVec.ofNat 19 raw).toInt < (2 ^ (19 - 1) : Int) := BitVec.toInt_lt
  have hmin : min 64 19 = 19 := by decide
  rw [hmin] at hse
  have hbmod : (BitVec.ofNat 19 raw).toInt.bmod (2 ^ 19) =
      (BitVec.ofNat 19 raw).toInt := by
    unfold Int.bmod
    dsimp only
    split <;> omega
  rw [hse, hbmod]
  omega

private theorem pcOff_eq_of_poolAddr {text : ByteArray} {poolAddr : UInt64 → Option Nat}
    (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off pcOff : Nat} (hoff : off < text.size) (heq : Int64.ofNat pcOff = Int64.ofNat off)
    {u : UInt64} {addr imm19 : Nat} (hpa : poolAddr u = some addr)
    (hpc : (pcOff : Int) + signedWordDelta 19 imm19 = (addr : Int)) :
    pcOff = off := by
  have haddr := (hpool u addr hpa).1
  have h1 : (Int64.ofNat pcOff).toBitVec = (Int64.ofNat off).toBitVec := congrArg Int64.toBitVec heq
  simp only [Int64.toBitVec_ofNat'] at h1
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hsw := signedWordDelta_lo imm19
  have hmod : pcOff % 2 ^ 64 = off := by rw [h2, Nat.mod_eq_of_lt (by omega)]
  cases Nat.lt_or_ge pcOff (2 ^ 64) with
  | inl hlt => rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
  | inr hge => omega

/-- Every `ArmXmlKrakenDecodeRel`-certified instruction (with `Arm64PoolSound` and
`noLitAddrInstr`) decodes constructively via `decodeToKraken text off dec` and equals
`normInstr off labelsNat ins`. -/
public theorem decodeToKraken_of_decodeRel
    {base : Int64} {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {text : ByteArray} (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off : Nat} (hoff : off + 4 ≤ text.size) {tail : List UInt8}
    {sz : Nat} {ins : _root_.Instr} {labels : Kraken.Label → Int64}
    (hno : noLitAddrInstr ins = true)
    (hrel : ArmXmlKrakenDecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) sz ins (base + Int64.ofNat off) labels) :
    sz = 4 ∧ ∃ dec, decodeWord (readU32LE text off) = some dec ∧
      normInstr off labelsNat ins = decodeToKraken text off dec ∧
      ∃ ins', decodeToKraken text off dec = some ins' := by
  rcases hrel with ⟨rfl, w, dec, pcOff, hwl, hdec, hpc, _, hm⟩
  rw [armDecodeWordList_of_readU32LE_local text off hoff tail, Option.some.injEq] at hwl
  subst hwl
  have heqOff : Int64.ofNat pcOff = Int64.ofNat off := (Int64.add_right_inj base).mp hpc.symm
  have hread : ∀ u addr, poolAddr u = some addr →
      (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int) →
      readPoolWordAt text off (dec.vals.fget .imm19) = some u := by
    intro u addr hpa hpceq
    have hpcEqOff : pcOff = off :=
      pcOff_eq_of_poolAddr hpool hsz (by omega) heqOff hpa hpceq
    subst hpcEqOff
    obtain ⟨hb, hr⟩ := hpool u addr hpa
    simp [readPoolWordAt, hpceq, hb, hr]
  obtain ⟨hnorm, hsome⟩ := normInstr_eq_decodeToKrakenWith hm hno heqOff hread
  rcases Option.isSome_iff_exists.mp hsome with ⟨ins', hins'⟩
  exact ⟨rfl, dec, hdec, hnorm, ins', hins'⟩

/-- **Decode determinism of `ArmXmlKrakenDecodeRel`** on emitted LeanQbe AArch64 images:
two instructions matching the same 4-byte window at `pc = base + Int64.ofNat off` must have
size `4` and normalize to the exact same canonical Kraken instruction. -/
public theorem armXmlKrakenDecodeRel_deterministic
    {base : Int64} {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {text : ByteArray} (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off : Nat} (hoff : off + 4 ≤ text.size) {tail : List UInt8}
    {sz₁ sz₂ : Nat} {ins₁ ins₂ : _root_.Instr} {labels₁ labels₂ : Kraken.Label → Int64}
    (hno₁ : noLitAddrInstr ins₁ = true) (hno₂ : noLitAddrInstr ins₂ = true)
    (hrel₁ : ArmXmlKrakenDecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) sz₁ ins₁
      (base + Int64.ofNat off) labels₁)
    (hrel₂ : ArmXmlKrakenDecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) sz₂ ins₂
      (base + Int64.ofNat off) labels₂) :
    sz₁ = 4 ∧ sz₂ = 4 ∧ normInstr off labelsNat ins₁ = normInstr off labelsNat ins₂ := by
  obtain ⟨hsz1, dec₁, hdec₁, hnorm₁, _⟩ :=
    decodeToKraken_of_decodeRel hpool hsz hoff hno₁ hrel₁
  obtain ⟨hsz2, dec₂, hdec₂, hnorm₂, _⟩ :=
    decodeToKraken_of_decodeRel hpool hsz hoff hno₂ hrel₂
  have hdecEq : dec₁ = dec₂ := Option.some.inj (hdec₁.symm.trans hdec₂)
  subst hdecEq
  exact ⟨hsz1, hsz2, hnorm₁.trans hnorm₂.symm⟩
