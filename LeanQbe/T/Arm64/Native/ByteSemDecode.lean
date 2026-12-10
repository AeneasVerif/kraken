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
  rw [Int64.toBitVec_ofInt]
  exact BitVec.ofInt_toInt

private theorem int64_ofInt_natCast (n : Nat) : Int64.ofInt (Int.ofNat n) = Int64.ofNat n := by
  apply int64_eq_of_toBitVec_eq
  rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofNat', Int.ofNat_eq_natCast, BitVec.ofInt_natCast]

private theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem evalConstInt_interp [Labels] (p : Std.Rco Int64) :
    ∀ {c : ConstExpr} {v : Int}, evalConstInt c = .ok v →
      c.interp! p = Int64.ofInt v := by
  intro c
  induction c with
  | int64 i =>
    intro _ h
    injection h with h
    subst h
    exact (int64_ofInt_toInt i).symm
  | add a b iha ihb =>
    intro v h
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error _ => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error _ => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h
        injection h with h
        subst h
        dsimp only [ConstExpr.interp!]
        rw [iha ha, ihb hb]
        apply int64_eq_of_toBitVec_eq
        rw [Int64.toBitVec_add, Int64.toBitVec_ofInt, Int64.toBitVec_ofInt,
          Int64.toBitVec_ofInt, BitVec.ofInt_add]
  | sub a b iha ihb =>
    intro v h
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error _ => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error _ => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h
        injection h with h
        subst h
        dsimp only [ConstExpr.interp!]
        rw [iha ha, ihb hb]
        apply int64_eq_of_toBitVec_eq
        rw [Int64.toBitVec_sub, Int64.toBitVec_ofInt, Int64.toBitVec_ofInt,
          Int64.toBitVec_ofInt, bv64_ofInt_sub]
  | lo12 e ihe =>
    intro v h
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases he : evalConstInt e with
    | error _ => rw [he] at h; cases h
    | ok ve =>
      rw [he] at h
      injection h with h
      subst h
      dsimp only [ConstExpr.interp!]
      rw [ihe he]
      have hbv : BitVec.ofInt 64 (Int64.ofInt ve).toInt = BitVec.ofInt 64 ve :=
        BitVec.ofInt_toInt.trans (Int64.toBitVec_ofInt ve)
      rw [hbv, int64_ofInt_natCast]
  | label _ | before_current_instruction | after_current_instruction | pg_hi21 _ =>
    intro _ h; cases h

private theorem int64_sub_of_pc_delta {pcOff off tgtPc : Nat} {delta : Int}
    (hoff : Int64.ofNat pcOff = Int64.ofNat off)
    (hdelta : (pcOff : Int) + delta = (tgtPc : Int)) :
    Int64.ofInt ((tgtPc : Int) - (off : Int)) = Int64.ofInt delta := by
  apply int64_eq_of_toBitVec_eq
  have hpc : BitVec.ofInt 64 (pcOff : Int) = BitVec.ofInt 64 (off : Int) := by
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast,
      ← Int64.toBitVec_ofNat', ← Int64.toBitVec_ofNat', hoff]
  rw [Int64.toBitVec_ofInt, Int64.toBitVec_ofInt, ← hdelta,
    bv64_ofInt_sub, BitVec.ofInt_add, hpc, BitVec.add_comm, BitVec.add_sub_cancel]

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
    rw [h, int64_ofInt_toInt]
  | label l =>
    rcases h with ⟨tgtPc, hlab, hdelta⟩
    dsimp only [normBranchTarget]
    rw [hlab, Option.map_some, int64_sub_of_pc_delta hoff hdelta]
  | before_current_instruction | after_current_instruction | add _ _ | sub _ _
  | pg_hi21 _ | lo12 _ => exact False.elim h

private theorem normAdrTarget_of_matches {immhi immlo pcOff off : Nat}
    {labelsNat : String → Option Nat} {tgt : ConstExpr}
    (h : adrTargetMatches immhi immlo pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off) :
    normBranchTarget off labelsNat tgt =
      some (.int64 (Int64.ofInt (signedAdrDelta immhi immlo))) := by
  cases tgt with
  | int64 i =>
    dsimp only [adrTargetMatches] at h
    dsimp only [normBranchTarget]
    rw [h, int64_ofInt_toInt]
  | label l =>
    rcases h with ⟨tgtPc, hlab, hdelta⟩
    dsimp only [normBranchTarget]
    rw [hlab, Option.map_some, int64_sub_of_pc_delta hoff hdelta]
  | before_current_instruction | after_current_instruction | add _ _ | sub _ _
  | pg_hi21 _ | lo12 _ => exact False.elim h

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
  rcases h with ⟨hrn, imm, offV, rfl, hev, rfl⟩
  dsimp only [normAddrExpr, normConstExpr, bind, Option.bind]
  rw [hev]; dsimp only
  rw [int64_ofInt_natCast, hrn, decRegOrSp_regSpCode]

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
  rcases h with ⟨hrn, ⟨rw, rreg⟩, ⟨etype, eamt⟩, rfl, hrw, hrm, hopt, hsbit⟩
  dsimp only at hrw hrm hopt hsbit
  subst hrw
  refine ⟨etype, eamt,
    by rw [hopt, decMemExtendType_memExtendTypeCode],
    decMemExtendAmt_of_matches hsbit, ?_⟩
  dsimp only [normAddrExpr]
  rw [hrn, decRegOrSp_regSpCode, hrm, decRegOrZr_regZrCode]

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
  rcases hm with ⟨hop, hw, hrt, hrn, off, hev, rfl⟩
  refine ⟨hop, hw, hrt, ?_⟩
  rcases u with ⟨base, imm⟩
  dsimp only at hrn hev
  dsimp only [normUnscaledAddrExpr, normConstExpr, bind, Option.bind]
  rw [hev, hrn, decRegOrSp_regSpCode]

private theorem shiftType_bne_ror {s : ShiftType} (h : s ≠ .ROR) : (s != .ROR) = true := by
  cases s with
  | ROR => exact absurd rfl h
  | _ => rfl

private theorem shiftReg_of_matches {op : ArmXmlOp} {allowRor : Bool} {w : RegWidth}
    {rd rn : RegOrZr w} {sr : ShiftRegExpr w} {dec : ArmXmlDecoded}
    (h : shiftRegMatches op allowRor rd rn sr dec) :
    dec.op = op ∧ dec.width = w ∧
    (allowRor = false → decShiftType (dec.vals.fget .shift) ≠ .ROR) ∧
    dec.vals.fget .imm6 < w.bits ∧
    decRegOrZr w (dec.vals.fget .rd) = rd ∧
    decRegOrZr w (dec.vals.fget .rn) = rn ∧
    ({ reg := decRegOrZr w (dec.vals.fget .rm)
       amount := Int64.ofNat (dec.vals.fget .imm6)
       shift := decShiftType (dec.vals.fget .shift) } : ShiftRegExpr w) = sr := by
  rcases h with ⟨hop, hw, hror, hrd, hrn, hrm, hsh, himm6, hamt⟩
  refine ⟨hop, hw, ?_, himm6, by rw [hrd, decRegOrZr_regZrCode],
    by rw [hrn, decRegOrZr_regZrCode], ?_⟩
  · intro ha; rw [hsh, decShiftType_shiftTypeCode]; exact hror ha
  · rcases sr with ⟨sreg, samt, ssh⟩
    dsimp only at hrm hsh hamt
    have hamtEq : Int64.ofNat (dec.vals.fget .imm6) = samt := by
      apply int64_eq_of_toBitVec_eq
      rw [Int64.toBitVec_ofNat', ← BitVec.ofInt_natCast, ← Int.ofNat_eq_natCast, ← hamt]
      exact BitVec.ofInt_toInt
    rw [hrm, decRegOrZr_regZrCode, hamtEq, hsh, decShiftType_shiftTypeCode]

/-! ## 6. Master Normalization & Decode Determinism Theorems -/

private theorem addSubESp_norm_decode {immOp extOp : ArmXmlOp} {w : RegWidth}
    {rd rn : RegOrSp w} {rhs : ExtOrImmReg} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrSp w → RegOrSp w → ExtOrImmReg → _root_.Instr)
    (hm : addSubEMatches immOp extOp w (regSpCode rd) (regSpCode rn) rhs dec)
    (hlhs : lhs = (normExtOrImmReg rhs >>= fun r => some (mk rd rn r)))
    (himm : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, immOp, w, vals⟩ =
      some (mk (decRegOrSp w (vals.fget .rd)) (decRegOrSp w (vals.fget .rn)) (.imm {
        imm := .int64 (Int64.ofNat (vals.fget .imm12))
        shift := decImmShift (vals.fget .sh)
      })))
    (hext : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, extOp, w, vals⟩ =
      (decExtendAmt (vals.fget .imm3) >>= fun extAmt =>
        let extType := decExtendType (vals.fget .option)
        let regW := expectedExtRegWidth w extType
        some (mk (decRegOrSp w (vals.fget .rd)) (decRegOrSp w (vals.fget .rn))
          (.ext { reg := ⟨regW, decRegOrZr regW (vals.fget .rm)⟩, ext := ⟨extType, extAmt⟩ })))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hw, hrd, hrn, hm⟩
  dsimp only at hw hrd hrn; subst hw
  cases rhs with
  | imm im =>
    rcases im with ⟨imm, shift⟩
    rcases hm with ⟨hop, hsh, v, hev, rfl⟩
    dsimp only at hop hsh; subst hop
    rw [hlhs, himm]; dsimp only [normExtOrImmReg, normConstExpr, bind, Option.bind]
    rw [hev]; dsimp only
    rw [int64_ofInt_natCast, hrd, hrn, hsh, decImmShift_immShiftCode,
      decRegOrSp_regSpCode, decRegOrSp_regSpCode]
    exact ⟨rfl, rfl⟩
  | ext er =>
    rcases er with ⟨⟨rw, rreg⟩, ⟨etype, eamt⟩⟩
    rcases hm with ⟨hop, hrw, hrm, hopt, himm3⟩
    dsimp only at hop hrw hrm hopt himm3; subst hop; subst hrw
    rw [hlhs, hext, himm3, decExtendAmt_extendAmtCode]
    dsimp only [normExtOrImmReg, bind, Option.bind]
    rw [hopt, decExtendType_extendTypeCode, hrm, decRegOrZr_regZrCode,
      hrd, hrn, decRegOrSp_regSpCode, decRegOrSp_regSpCode]
    exact ⟨rfl, rfl⟩

private theorem addSubEZr_norm_decode {immOp extOp : ArmXmlOp} {w : RegWidth}
    {rd : RegOrZr w} {rn : RegOrSp w} {rhs : ExtOrImmReg} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrSp w → ExtOrImmReg → _root_.Instr)
    (hm : addSubEMatches immOp extOp w (regZrCode rd) (regSpCode rn) rhs dec)
    (hlhs : lhs = (normExtOrImmReg rhs >>= fun r => some (mk rd rn r)))
    (himm : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, immOp, w, vals⟩ =
      some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrSp w (vals.fget .rn)) (.imm {
        imm := .int64 (Int64.ofNat (vals.fget .imm12))
        shift := decImmShift (vals.fget .sh)
      })))
    (hext : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, extOp, w, vals⟩ =
      (decExtendAmt (vals.fget .imm3) >>= fun extAmt =>
        let extType := decExtendType (vals.fget .option)
        let regW := expectedExtRegWidth w extType
        some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrSp w (vals.fget .rn))
          (.ext { reg := ⟨regW, decRegOrZr regW (vals.fget .rm)⟩, ext := ⟨extType, extAmt⟩ })))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hw, hrd, hrn, hm⟩
  dsimp only at hw hrd hrn; subst hw
  cases rhs with
  | imm im =>
    rcases im with ⟨imm, shift⟩
    rcases hm with ⟨hop, hsh, v, hev, rfl⟩
    dsimp only at hop hsh; subst hop
    rw [hlhs, himm]; dsimp only [normExtOrImmReg, normConstExpr, bind, Option.bind]
    rw [hev]; dsimp only
    rw [int64_ofInt_natCast, hrd, hrn, hsh, decImmShift_immShiftCode,
      decRegOrZr_regZrCode, decRegOrSp_regSpCode]
    exact ⟨rfl, rfl⟩
  | ext er =>
    rcases er with ⟨⟨rw, rreg⟩, ⟨etype, eamt⟩⟩
    rcases hm with ⟨hop, hrw, hrm, hopt, himm3⟩
    dsimp only at hop hrw hrm hopt himm3; subst hop; subst hrw
    rw [hlhs, hext, himm3, decExtendAmt_extendAmtCode]
    dsimp only [normExtOrImmReg, bind, Option.bind]
    rw [hopt, decExtendType_extendTypeCode, hrm, decRegOrZr_regZrCode,
      hrd, hrn, decRegOrZr_regZrCode, decRegOrSp_regSpCode]
    exact ⟨rfl, rfl⟩

private theorem logImmSp_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd : RegOrSp w} {rn : RegOrZr w} {c : ConstExpr} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : {w : RegWidth} → RegOrSp w → RegOrZr w → ConstExpr → Operation w)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧
      dec.vals.fget .rd = regSpCode rd ∧ dec.vals.fget .rn = regZrCode rn ∧
      logImmMatches w dec c)
    (hlhs : lhs = (normLogImmExpr w c >>= fun c' => some ⟨w, mk rd rn c'⟩))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      decLogImmInstr mk ⟨raw, xmlOp, w, vals⟩) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, hlog⟩
  have hc := decLogImmConst_of_matches hw hlog
  rcases hlog with ⟨v, hev, _⟩
  dsimp only at hop hw hrd hrn; subst dop; subst dw
  have hsome : ∃ c', normLogImmExpr w c = some c' := by
    dsimp only [normLogImmExpr]; rw [hev]; exact ⟨_, rfl⟩
  rcases hsome with ⟨c', hc'⟩
  rw [hlhs, hrhs]
  dsimp only [decLogImmInstr, bind, Option.bind]
  rw [← hc, hc']
  dsimp only
  rw [hrd, decRegOrSp_regSpCode, hrn, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem andsImm_norm_decode {w : RegWidth}
    {rd rn : RegOrZr w} {c : ConstExpr} {dec : ArmXmlDecoded}
    {off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    (hm : dec.op = .andsImm ∧ dec.width = w ∧
      dec.vals.fget .rd = regZrCode rd ∧ dec.vals.fget .rn = regZrCode rn ∧
      logImmMatches w dec c) :
    normInstr off labelsNat ⟨w, .ANDS_i rd rn c⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, hlog⟩
  have hc := decLogImmConst_of_matches hw hlog
  rcases hlog with ⟨v, hev, _⟩
  dsimp only at hop hw hrd hrn; subst hop; subst hw
  have hsome : ∃ c', normLogImmExpr dw c = some c' := by
    dsimp only [normLogImmExpr]; rw [hev]; exact ⟨_, rfl⟩
  rcases hsome with ⟨c', hc'⟩
  dsimp only [normInstr, decodeToKrakenWith, bind, Option.bind]
  rw [← hc, hc']
  dsimp only
  rw [hrd, hrn, decRegOrZr_regZrCode, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem mov16_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd : RegOrZr w} {c : ConstExpr} {sh : MovShift w} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : {w : RegWidth} → RegOrZr w → ConstExpr → MovShift w → Operation w)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .hw = movShiftCode sh ∧
      ∃ v, evalConstInt c = .ok v ∧ v = Int.ofNat (dec.vals.fget .imm16))
    (hlhs : lhs = (normConstExpr c >>= fun c' => some ⟨w, mk rd c' sh⟩))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      decMov16Instr mk ⟨raw, xmlOp, w, vals⟩) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hhw, v, hev, rfl⟩
  dsimp only at hop hw hrd hhw; subst dop; subst dw
  have hnc : normConstExpr c = some (.int64 (Int64.ofNat (vals.fget .imm16))) := by
    dsimp only [normConstExpr]; rw [hev]; dsimp only; rw [int64_ofInt_natCast]
  rw [hlhs, hrhs]
  dsimp only [decMov16Instr, bind, Option.bind]
  rw [hnc, hhw, decMovShift_movShiftCode]
  dsimp only
  rw [hrd, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem bfm_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd rn : RegOrZr w} {immr imms : Nat} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrZr w → Nat → Nat → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧
      dec.vals.fget .immr = immr ∧ dec.vals.fget .imms = imms ∧
      immr < w.bits ∧ imms < w.bits)
    (hlhs : lhs = some (mk rd rn immr imms))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      if vals.fget .immr < w.bits ∧ vals.fget .imms < w.bits then
        some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrZr w (vals.fget .rn))
          (vals.fget .immr) (vals.fget .imms))
      else none) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, himmr, himms, hlt1, hlt2⟩
  dsimp only at hop hw hrd hrn himmr himms; subst dop; subst dw
  rw [hlhs, hrhs, himmr, himms, ite_eq_left ⟨hlt1, hlt2⟩,
    hrd, hrn, decRegOrZr_regZrCode, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem extr_norm_decode {w : RegWidth}
    {rd rn rm : RegOrZr w} {lsb : Nat} {dec : ArmXmlDecoded}
    {off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    (hm : dec.op = .extr ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
      dec.vals.fget .imms = lsb ∧ lsb < w.bits) :
    normInstr off labelsNat ⟨w, .EXTR rd rn rm lsb⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, hrm, himms, hlt⟩
  dsimp only at hop hw hrd hrn hrm himms; subst hop; subst hw
  dsimp only [normInstr, decodeToKrakenWith]
  rw [himms, ite_eq_left hlt, hrd, hrn, hrm,
    decRegOrZr_regZrCode, decRegOrZr_regZrCode, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem adr_norm_decode
    {dst : RegOrZr .W64} {tgt : ConstExpr} {dec : ArmXmlDecoded}
    {pcOff off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    (hm : dec.op = .adr ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
      adrTargetMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off) :
    normInstr off labelsNat ⟨.W64, .ADR dst tgt⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, _, hrd, htgt⟩
  dsimp only at hop hrd htgt; subst hop
  dsimp only [normInstr, decodeToKrakenWith, bind, Option.bind]
  rw [normAdrTarget_of_matches htgt hoff, hrd, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem adrp_norm_decode
    {dst : RegOrZr .W64} {tgt : ConstExpr} {dec : ArmXmlDecoded}
    {pcOff off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    (hm : dec.op = .adrp ∧ dec.width = .W64 ∧ dec.vals.fget .rd = regZrCode dst ∧
      adrpTargetMatches (dec.vals.fget .immhi) (dec.vals.fget .immlo) pcOff labelsNat tgt)
    (hno : noLitAddrInstr ⟨.W64, .ADRP dst tgt⟩ = true) :
    normInstr off labelsNat ⟨.W64, .ADRP dst tgt⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, _, hrd, htgt⟩
  dsimp only at hop hrd htgt; subst hop
  cases tgt with
  | label _ => cases hno
  | int64 i =>
    dsimp only [adrpTargetMatches] at htgt
    dsimp only [normInstr, decodeToKrakenWith]
    rw [hrd, decRegOrZr_regZrCode, htgt, int64_ofInt_toInt]
    exact ⟨rfl, rfl⟩
  | _ => exact False.elim htgt

private theorem b26_norm_decode {xmlOp : ArmXmlOp}
    {tgt : ConstExpr} {dec : ArmXmlDecoded}
    {pcOff off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : ConstExpr → _root_.Instr)
    (hm : dec.op = xmlOp ∧ pcRelTargetMatches 26 (dec.vals.fget .imm26) pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off)
    (hlhs : lhs = (normBranchTarget off labelsNat tgt >>= fun t' => some (mk t')))
    (hrhs : ∀ raw dw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, dw, vals⟩ =
      some (mk (.int64 (Int64.ofInt (signedWordDelta 26 (vals.fget .imm26)))))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, htgt⟩
  dsimp only at hop htgt; subst hop
  rw [hlhs, normBranchTarget_of_matches htgt hoff, hrhs]
  exact ⟨rfl, rfl⟩

private theorem bCond_norm_decode
    {cc : CondCode} {tgt : ConstExpr} {dec : ArmXmlDecoded}
    {pcOff off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    (hm : dec.op = .bCond ∧ dec.vals.fget .cond = condCode cc ∧
      pcRelTargetMatches 19 (dec.vals.fget .imm19) pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off) :
    normInstr off labelsNat ⟨.W64, .B_cond cc tgt⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hcc, htgt⟩
  dsimp only at hop hcc htgt; subst hop
  dsimp only [normInstr, decodeToKrakenWith, bind, Option.bind]
  rw [normBranchTarget_of_matches htgt hoff, hcc, decCondCode_condCode]
  exact ⟨rfl, rfl⟩

private theorem cbz_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rt : RegOrZr w} {tgt : ConstExpr} {dec : ArmXmlDecoded}
    {pcOff off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : RegOrZr w → ConstExpr → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rt = regZrCode rt ∧
      pcRelTargetMatches 19 (dec.vals.fget .imm19) pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off)
    (hlhs : lhs = (normBranchTarget off labelsNat tgt >>= fun t' => some (mk rt t')))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      some (mk (decRegOrZr w (vals.fget .rt))
        (.int64 (Int64.ofInt (signedWordDelta 19 (vals.fget .imm19)))))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrt, htgt⟩
  dsimp only at hop hw hrt htgt; subst dop; subst dw
  rw [hlhs, normBranchTarget_of_matches htgt hoff, hrhs, hrt, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem tbz_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rt : RegOrZr w} {bit : Nat} {tgt : ConstExpr} {dec : ArmXmlDecoded}
    {pcOff off : Nat} {labelsNat : String → Option Nat} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : RegOrZr .W64 → Nat → ConstExpr → _root_.Instr)
    (hm : dec.op = xmlOp ∧ bit < 64 ∧ (w = .W32 → bit < 32) ∧
      dec.vals.fget .b5 * 32 + dec.vals.fget .b40 = bit ∧
      dec.vals.fget .rt = regZrCode rt ∧
      pcRelTargetMatches 14 (dec.vals.fget .imm14) pcOff labelsNat tgt)
    (hoff : Int64.ofNat pcOff = Int64.ofNat off)
    (hlhs : lhs = (normBranchTarget off labelsNat tgt >>= fun t' =>
      some (mk (.low rt.base .W64) bit t')))
    (hrhs : ∀ raw dw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, dw, vals⟩ =
      let b := vals.fget .b5 * 32 + vals.fget .b40
      if b < 64 then
        some (mk (decRegOrZr .W64 (vals.fget .rt)) b
          (.int64 (Int64.ofInt (signedWordDelta 14 (vals.fget .imm14)))))
      else none) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hbit, _, hb, hrt, htgt⟩
  dsimp only at hop hb hrt htgt; subst hop
  have hrt64 : decRegOrZr .W64 (vals.fget .rt) = .low rt.base .W64 := by
    rcases rt with ⟨rx, _⟩; rw [hrt]; exact decRegOrZr_regZrCode (.low rx .W64)
  rw [hlhs, normBranchTarget_of_matches htgt hoff, hrhs]
  dsimp only [bind, Option.bind]
  rw [hb, ite_eq_left hbit, hrt64]
  exact ⟨rfl, rfl⟩

private theorem brReg_norm_decode {xmlOp : ArmXmlOp}
    {rn : RegOrZr .W64} {dec : ArmXmlDecoded} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : RegOrZr .W64 → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.vals.fget .rn = regZrCode rn)
    (hlhs : lhs = some (mk rn))
    (hrhs : ∀ raw dw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, dw, vals⟩ =
      some (mk (decRegOrZr .W64 (vals.fget .rn)))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hrn⟩
  dsimp only at hop hrn; subst hop
  rw [hlhs, hrhs, hrn, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem pairMem_norm_decode (isLoad : Bool) {w : RegWidth}
    {rt1 rt2 : RegOrZr w} {a : AddrExpr} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrZr w → AddrExpr → _root_.Instr)
    (hm : pairMemMatches isLoad
      (if isLoad then .ldp else .stp)
      (if isLoad then .ldpPre else .stpPre)
      (if isLoad then .ldpPost else .stpPost) w rt1 rt2 a dec)
    (hlhs : lhs = (normAddrExpr a >>= fun a' => some (mk rt1 rt2 a')))
    (hmk : ∀ r1 r2 a',
      (⟨w, if isLoad then .LDP r1 r2 a' else .STP r1 r2 a'⟩ : _root_.Instr) = mk r1 r2 a') :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hw, hrt1, hrt2, hrn, hldp, imm, idx, offV, hoff, hwb, hop, hev, rfl⟩
  dsimp only at hw hrt1 hrt2 hrn hop; subst dw; subst dop
  have hnorm : normAddrExpr a = some {
      base := decRegOrSp .W64 (vals.fget .rn)
      off := .imm {
        imm := .int64 (Int64.ofInt
          (signedPairDelta (if w == .W64 then 8 else 4) (vals.fget .imm7)))
        index := idx
      }
    } := by
    rcases a with ⟨base, _⟩; subst hoff
    dsimp only [normAddrExpr, normConstExpr, bind, Option.bind]
    rw [hev, hrn, decRegOrSp_regSpCode]
  have hldpF : (isLoad && (vals.fget .rt == vals.fget .rt2)) = false := by
    cases isLoad with
    | false => rfl
    | true => rw [Bool.true_and, hrt1, hrt2]; exact beq_false_of_ne (hldp rfl)
  have hwbF : (idx.isSome && (vals.fget .rn != 31) &&
      (vals.fget .rt == vals.fget .rn || vals.fget .rt2 == vals.fget .rn)) = false := by
    cases idx with
    | none => rfl
    | some _ =>
      by_cases h31 : vals.fget .rn = 31
      · rw [h31]; rfl
      · obtain ⟨h1, h2⟩ := hwb rfl (hrn ▸ h31)
        rw [hrt1, hrt2, hrn, beq_false_of_ne h1, beq_false_of_ne h2, Bool.or_self, Bool.and_false]
  have hdec : decodeToKrakenWith readPool
      ⟨raw, pairMemOpForIndex (if isLoad then .ldp else .stp)
        (if isLoad then .ldpPre else .stpPre)
        (if isLoad then .ldpPost else .stpPost) idx, w, vals⟩ =
      decPairMemInstr isLoad idx.isSome idx
        ⟨raw, pairMemOpForIndex (if isLoad then .ldp else .stp)
          (if isLoad then .ldpPre else .stpPre)
          (if isLoad then .ldpPost else .stpPost) idx, w, vals⟩ := by
    cases isLoad <;> (cases idx with | none => rfl | some i => cases i <;> rfl)
  rw [hlhs, hnorm, hdec]
  dsimp only [decPairMemInstr, bind, Option.bind]
  rw [hldpF, hwbF, Bool.or_self, ite_eq_right Bool.false_ne_true,
    hrt1, hrt2, decRegOrZr_regZrCode, decRegOrZr_regZrCode, hmk]
  exact ⟨rfl, rfl⟩

private theorem memScalarGpr_norm_decode {posOp regOp : ArmXmlOp} {w rw : RegWidth}
    {scale : Nat} {rt : RegOrZr rw} {a : AddrExpr} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr rw → AddrExpr → _root_.Instr)
    (hm : memScalarMatches posOp regOp w scale (regZrCode rt) a dec)
    (hlhs : lhs = (normAddrExpr a >>= fun a' => some (mk rt a')))
    (hpos : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, posOp, w, vals⟩ =
      some (mk (decRegOrZr rw (vals.fget .rt)) {
        base := decRegOrSp .W64 (vals.fget .rn)
        off := .imm { imm := .int64 (Int64.ofNat (vals.fget .imm12 * scale)), index := none }
      }))
    (hreg : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, regOp, w, vals⟩ =
      (decMemExtendType (vals.fget .option) >>= fun extType =>
        decMemExtendAmt scale (vals.fget .sBit) >>= fun amt =>
          let regW := expectedMemRegWidth extType
          some (mk (decRegOrZr rw (vals.fget .rt)) {
            base := decRegOrSp .W64 (vals.fget .rn)
            off := .reg { reg := ⟨regW, decRegOrZr regW (vals.fget .rm)⟩, ext := ⟨extType, amt⟩ }
          }))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ := decodeMemScalar_pos hm
  · dsimp only at hw hrt hop hnorm; subst dw; subst dop
    rw [hlhs, hnorm, hpos, hrt, decRegOrZr_regZrCode]
    exact ⟨rfl, rfl⟩
  · dsimp only at hw hrt hop ht ha hnorm; subst dw; subst dop
    rw [hlhs, hnorm, hreg, ht]
    dsimp only [bind, Option.bind]
    rw [ha]
    dsimp only [Option.bind]
    rw [hrt, decRegOrZr_regZrCode]
    exact ⟨rfl, rfl⟩

private theorem memScalarVreg_norm_decode {posOp regOp : ArmXmlOp}
    {scale : Nat} {vt : VReg} {a : AddrExpr} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : VReg → AddrExpr → NeonOp)
    (hm : memScalarMatches posOp regOp .W64 scale (vRegCode vt) a dec)
    (hlhs : lhs = ((normAddrExpr a >>= fun a' => some (mk vt a')) >>=
      fun nop => some ⟨.W64, .NEON nop⟩))
    (hpos : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, posOp, .W64, vals⟩ =
      some ⟨.W64, .NEON (mk (decVReg (vals.fget .rt)) {
        base := decRegOrSp .W64 (vals.fget .rn)
        off := .imm { imm := .int64 (Int64.ofNat (vals.fget .imm12 * scale)), index := none }
      })⟩)
    (hreg : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, regOp, .W64, vals⟩ =
      (decMemExtendType (vals.fget .option) >>= fun extType =>
        decMemExtendAmt scale (vals.fget .sBit) >>= fun amt =>
          let regW := expectedMemRegWidth extType
          some ⟨.W64, .NEON (mk (decVReg (vals.fget .rt)) {
            base := decRegOrSp .W64 (vals.fget .rn)
            off := .reg { reg := ⟨regW, decRegOrZr regW (vals.fget .rm)⟩, ext := ⟨extType, amt⟩ }
          })⟩)) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ := decodeMemScalar_pos hm
  · dsimp only at hw hrt hop hnorm; subst dw; subst dop
    rw [hlhs, hnorm, hpos, hrt, decVReg_vRegCode]
    exact ⟨rfl, rfl⟩
  · dsimp only at hw hrt hop ht ha hnorm; subst dw; subst dop
    rw [hlhs, hnorm, hreg, ht]
    dsimp only [bind, Option.bind]
    rw [ha]
    dsimp only [Option.bind]
    rw [hrt, decVReg_vRegCode]
    exact ⟨rfl, rfl⟩

private theorem memUnscaledGpr_norm_decode {xmlOp : ArmXmlOp} {w rw : RegWidth}
    {rt : RegOrZr rw} {u : UnscaledAddrExpr} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr rw → UnscaledAddrExpr → _root_.Instr)
    (hm : memUnscaledMatches xmlOp w (regZrCode rt) u dec)
    (hlhs : lhs = (normUnscaledAddrExpr u >>= fun u' => some (mk rt u')))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      some (mk (decRegOrZr rw (vals.fget .rt)) {
        base := decRegOrSp .W64 (vals.fget .rn)
        imm := .int64 (Int64.ofInt (signedUnscaledImm (vals.fget .imm9)))
      })) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  obtain ⟨hop, hw, hrt, hnorm⟩ := normUnscaledAddrExpr_of_matches hm
  dsimp only at hop hw hrt hnorm; subst dop; subst dw
  rw [hlhs, hnorm, hrhs, hrt, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem memUnscaledVreg_norm_decode {xmlOp : ArmXmlOp}
    {vt : VReg} {u : UnscaledAddrExpr} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : VReg → UnscaledAddrExpr → NeonOp)
    (hm : memUnscaledMatches xmlOp .W64 (vRegCode vt) u dec)
    (hlhs : lhs = ((normUnscaledAddrExpr u >>= fun u' => some (mk vt u')) >>=
      fun nop => some ⟨.W64, .NEON nop⟩))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, .W64, vals⟩ =
      some ⟨.W64, .NEON (mk (decVReg (vals.fget .rt)) {
        base := decRegOrSp .W64 (vals.fget .rn)
        imm := .int64 (Int64.ofInt (signedUnscaledImm (vals.fget .imm9)))
      })⟩) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  obtain ⟨hop, hw, hrt, hnorm⟩ := normUnscaledAddrExpr_of_matches hm
  dsimp only at hop hw hrt hnorm; subst dop; subst dw
  rw [hlhs, hnorm, hrhs, hrt, decVReg_vRegCode]
  exact ⟨rfl, rfl⟩

private theorem shiftRegNoRor_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd rn : RegOrZr w} {sr : ShiftRegExpr w} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrZr w → ShiftRegExpr w → _root_.Instr)
    (hm : shiftRegMatches xmlOp false rd rn sr dec)
    (hlhs : lhs = some (mk rd rn sr))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      let sh := decShiftType (vals.fget .shift)
      let imm6 := vals.fget .imm6
      if sh != .ROR ∧ imm6 < w.bits then
        some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrZr w (vals.fget .rn))
          { reg := decRegOrZr w (vals.fget .rm), amount := Int64.ofNat imm6, shift := sh })
      else none) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  obtain ⟨hop, hw, hror, himm6, hrd, hrn, hsr⟩ := shiftReg_of_matches hm
  dsimp only at hop hw hror himm6 hrd hrn hsr; subst dop; subst dw
  rw [hlhs, hrhs]
  dsimp only
  rw [ite_eq_left ⟨shiftType_bne_ror (hror rfl), himm6⟩, hrd, hrn, hsr]
  exact ⟨rfl, rfl⟩

private theorem shiftRegAny_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd rn : RegOrZr w} {sr : ShiftRegExpr w} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrZr w → ShiftRegExpr w → _root_.Instr)
    (hm : shiftRegMatches xmlOp true rd rn sr dec)
    (hlhs : lhs = some (mk rd rn sr))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      let sh := decShiftType (vals.fget .shift)
      let imm6 := vals.fget .imm6
      if imm6 < w.bits then
        some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrZr w (vals.fget .rn))
          { reg := decRegOrZr w (vals.fget .rm), amount := Int64.ofNat imm6, shift := sh })
      else none) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  obtain ⟨hop, hw, _, himm6, hrd, hrn, hsr⟩ := shiftReg_of_matches hm
  dsimp only at hop hw himm6 hrd hrn hsr; subst dop; subst dw
  rw [hlhs, hrhs]
  dsimp only
  rw [ite_eq_left himm6, hrd, hrn, hsr]
  exact ⟨rfl, rfl⟩

private theorem gpr3_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd rn rm : RegOrZr w} {dec : ArmXmlDecoded} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrZr w → RegOrZr w → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm)
    (hlhs : lhs = some (mk rd rn rm))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrZr w (vals.fget .rn))
        (decRegOrZr w (vals.fget .rm)))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩
  dsimp only at hop hw hrd hrn hrm; subst dop; subst dw
  rw [hlhs, hrhs, hrd, hrn, hrm,
    decRegOrZr_regZrCode, decRegOrZr_regZrCode, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem gpr2_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd rn : RegOrZr w} {dec : ArmXmlDecoded} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrZr w → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn)
    (hlhs : lhs = some (mk rd rn))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrZr w (vals.fget .rn)))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn⟩
  dsimp only at hop hw hrd hrn; subst dop; subst dw
  rw [hlhs, hrhs, hrd, hrn, decRegOrZr_regZrCode, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem gpr4_norm_decode {xmlOp : ArmXmlOp} {w w1 w2 w3 w4 : RegWidth}
    {rd : RegOrZr w1} {rn : RegOrZr w2} {rm : RegOrZr w3} {ra : RegOrZr w4}
    {dec : ArmXmlDecoded} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : RegOrZr w1 → RegOrZr w2 → RegOrZr w3 → RegOrZr w4 → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
      dec.vals.fget .ra = regZrCode ra)
    (hlhs : lhs = some (mk rd rn rm ra))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      some (mk (decRegOrZr w1 (vals.fget .rd)) (decRegOrZr w2 (vals.fget .rn))
        (decRegOrZr w3 (vals.fget .rm)) (decRegOrZr w4 (vals.fget .ra)))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, hrm, hra⟩
  dsimp only at hop hw hrd hrn hrm hra; subst dop; subst dw
  rw [hlhs, hrhs, hrd, hrn, hrm, hra,
    decRegOrZr_regZrCode, decRegOrZr_regZrCode, decRegOrZr_regZrCode, decRegOrZr_regZrCode]
  exact ⟨rfl, rfl⟩

private theorem csel_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rd rn rm : RegOrZr w} {cc : CondCode} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr w → RegOrZr w → RegOrZr w → CondCode → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rd = regZrCode rd ∧
      dec.vals.fget .rn = regZrCode rn ∧ dec.vals.fget .rm = regZrCode rm ∧
      dec.vals.fget .cond = condCode cc)
    (hlhs : lhs = some (mk rd rn rm cc))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      some (mk (decRegOrZr w (vals.fget .rd)) (decRegOrZr w (vals.fget .rn))
        (decRegOrZr w (vals.fget .rm)) (decCondCode (vals.fget .cond)))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, hrm, hcc⟩
  dsimp only at hop hw hrd hrn hrm hcc; subst dop; subst dw
  rw [hlhs, hrhs, hrd, hrn, hrm, hcc,
    decRegOrZr_regZrCode, decRegOrZr_regZrCode, decRegOrZr_regZrCode, decCondCode_condCode]
  exact ⟨rfl, rfl⟩

private theorem ccmpImm_norm_decode {xmlOp : ArmXmlOp} {w : RegWidth}
    {rn : RegOrZr w} {imm5 nzcv : Nat} {cc : CondCode} {dec : ArmXmlDecoded}
    {readPool : Nat → Option UInt64} {lhs : Option _root_.Instr}
    (mk : RegOrZr w → Nat → Nat → CondCode → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = w ∧ dec.vals.fget .rn = regZrCode rn ∧
      dec.vals.fget .imm5 = imm5 ∧ dec.vals.fget .cond = condCode cc ∧
      dec.vals.fget .nzcv = nzcv ∧ imm5 < 32 ∧ nzcv < 16)
    (hlhs : lhs = some (mk rn imm5 nzcv cc))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, w, vals⟩ =
      if vals.fget .imm5 < 32 ∧ vals.fget .nzcv < 16 then
        some (mk (decRegOrZr w (vals.fget .rn)) (vals.fget .imm5) (vals.fget .nzcv)
          (decCondCode (vals.fget .cond)))
      else none) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrn, himm5, hcc, hnzcv, hlt1, hlt2⟩
  dsimp only at hop hw hrn himm5 hcc hnzcv; subst dop; subst dw
  rw [hlhs, hrhs, himm5, hnzcv, ite_eq_left ⟨hlt1, hlt2⟩,
    hrn, hcc, decRegOrZr_regZrCode, decCondCode_condCode]
  exact ⟨rfl, rfl⟩

private theorem vreg3_norm_decode {xmlOp : ArmXmlOp}
    {vd vn vm : VReg} {dec : ArmXmlDecoded} {readPool : Nat → Option UInt64}
    {lhs : Option _root_.Instr}
    (mk : VReg → VReg → VReg → _root_.Instr)
    (hm : dec.op = xmlOp ∧ dec.width = .W64 ∧ dec.vals.fget .rd = vRegCode vd ∧
      dec.vals.fget .rn = vRegCode vn ∧ dec.vals.fget .rm = vRegCode vm)
    (hlhs : lhs = some (mk vd vn vm))
    (hrhs : ∀ raw vals, decodeToKrakenWith readPool ⟨raw, xmlOp, .W64, vals⟩ =
      some (mk (decVReg (vals.fget .rd)) (decVReg (vals.fget .rn)) (decVReg (vals.fget .rm)))) :
    lhs = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  rcases dec with ⟨raw, dop, dw, vals⟩
  rcases hm with ⟨hop, hw, hrd, hrn, hrm⟩
  dsimp only at hop hw hrd hrn hrm; subst hop; subst hw
  rw [hlhs, hrhs, hrd, hrn, hrm, decVReg_vRegCode, decVReg_vRegCode, decVReg_vRegCode]
  exact ⟨rfl, rfl⟩

private theorem normInstr_eq_of_neon {dec : ArmXmlDecoded}
    {nop : NeonOp} {pcOff off : Nat} {labelsNat : String → Option Nat}
    {poolAddr : UInt64 → Option Nat} {readPool : Nat → Option UInt64}
    (hm : ArmMatchesKraken dec ⟨.W64, .NEON nop⟩ pcOff labelsNat poolAddr) :
    normInstr off labelsNat ⟨.W64, .NEON nop⟩ = decodeToKrakenWith readPool dec ∧
    (decodeToKrakenWith readPool dec).isSome = true := by
  cases nop with
  | VLDR mw _ _ =>
    cases mw <;> exact memScalarVreg_norm_decode (.VLDR _) hm rfl (fun _ _ => rfl) (fun _ _ => rfl)
  | VSTR mw _ _ =>
    cases mw <;> exact memScalarVreg_norm_decode (.VSTR _) hm rfl (fun _ _ => rfl) (fun _ _ => rfl)
  | VLDUR mw _ _ =>
    cases mw <;> exact memUnscaledVreg_norm_decode (.VLDUR _) hm rfl (fun _ _ => rfl)
  | VSTUR mw _ _ =>
    cases mw <;> exact memUnscaledVreg_norm_decode (.VSTUR _) hm rfl (fun _ _ => rfl)
  | VADD arr _ _ _ =>
    cases arr <;>
      exact vreg3_norm_decode (fun a b c => ⟨.W64, .NEON (.VADD _ a b c)⟩) hm rfl (fun _ _ => rfl)
  | VSUB arr _ _ _ =>
    cases arr <;>
      exact vreg3_norm_decode (fun a b c => ⟨.W64, .NEON (.VSUB _ a b c)⟩) hm rfl (fun _ _ => rfl)
  | VBIT2 bitOp _ _ _ =>
    cases bitOp <;>
      exact vreg3_norm_decode (fun a b c => ⟨.W64, .NEON (.VBIT2 _ a b c)⟩) hm rfl (fun _ _ => rfl)
  | ZIP1_2D _ _ _ =>
    exact vreg3_norm_decode (fun a b c => ⟨.W64, .NEON (.ZIP1_2D a b c)⟩) hm rfl (fun _ _ => rfl)
  | BSL_16B _ _ _ =>
    exact vreg3_norm_decode (fun a b c => ⟨.W64, .NEON (.BSL_16B a b c)⟩) hm rfl (fun _ _ => rfl)
  | VMVN _ _ =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    rcases hm with ⟨hop, hw, hrd, hrn⟩
    dsimp only at hop hw hrd hrn; subst hop; subst hw
    dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith, wrapNeon64]
    rw [hrd, hrn, decVReg_vRegCode, decVReg_vRegCode]
    exact ⟨rfl, rfl⟩
  | SHL_I arr _ _ _ =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    cases arr <;> (
      rcases hm with ⟨hop, hw, hlt, himm, hrd, hrn⟩
      dsimp only at hop hw himm hrd hrn; subst hop; subst hw
      dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith]
      rw [himm, ite_eq_left ⟨rfl, hlt⟩, hrd, hrn, decVReg_vRegCode, decVReg_vRegCode]
      exact ⟨rfl, rfl⟩)
  | USHR_I arr _ _ sh =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    cases arr with
    | v4s =>
      rcases hm with ⟨hop, hw, hlo, _, hsum, hrd, hrn⟩
      dsimp only at hop hw hsum hrd hrn; subst hop; subst hw
      have hlt : vals.fget .imm5 < 32 :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlo) (Nat.le_of_eq hsum)
      have hsub : 32 - vals.fget .imm5 = sh :=
        Nat.sub_eq_of_eq_add (hsum.symm.trans (Nat.add_comm _ _))
      dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith]
      rw [ite_eq_left ⟨rfl, hlt⟩, hsub, hrd, hrn, decVReg_vRegCode, decVReg_vRegCode]
      exact ⟨rfl, rfl⟩
    | v2d =>
      rcases hm with ⟨hop, hw, hlo, _, hsum, hrd, hrn⟩
      dsimp only at hop hw hsum hrd hrn; subst hop; subst hw
      have hlt : vals.fget .imm6 < 64 :=
        Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlo) (Nat.le_of_eq hsum)
      have hsub : 64 - vals.fget .imm6 = sh :=
        Nat.sub_eq_of_eq_add (hsum.symm.trans (Nat.add_comm _ _))
      dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith]
      rw [ite_eq_left ⟨rfl, hlt⟩, hsub, hrd, hrn, decVReg_vRegCode, decVReg_vRegCode]
      exact ⟨rfl, rfl⟩
  | FMOV_D_X _ _ | INS_D1_X _ _ =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    rcases hm with ⟨hop, hw, hrd, hrn⟩
    dsimp only at hop hw hrd hrn; subst hop; subst hw
    dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith, wrapNeon64]
    rw [hrd, hrn, decVReg_vRegCode, decRegOrZr_regZrCode]
    exact ⟨rfl, rfl⟩
  | FMOV_X_D _ _ | UMOV_X_D1 _ _ =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    rcases hm with ⟨hop, hw, hrd, hrn⟩
    dsimp only at hop hw hrd hrn; subst hop; subst hw
    dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith, wrapNeon64]
    rw [hrd, hrn, decRegOrZr_regZrCode, decVReg_vRegCode]
    exact ⟨rfl, rfl⟩
  | UMOV_W_S _ _ _ =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    rcases hm with ⟨hop, hw, hlt, hidx, hrd, hrn⟩
    dsimp only at hop hw hidx hrd hrn; subst hop; subst hw
    dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith]
    rw [hidx, ite_eq_left ⟨rfl, hlt⟩, hrd, hrn, decRegOrZr_regZrCode, decVReg_vRegCode]
    exact ⟨rfl, rfl⟩
  | EXT_16B _ _ _ _ =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    rcases hm with ⟨hop, hw, hlt, himm, hrd, hrn, hrm⟩
    dsimp only at hop hw himm hrd hrn hrm; subst hop; subst hw
    dsimp only [normInstr, normNeonOp, bind, Option.bind, decodeToKrakenWith]
    rw [himm, ite_eq_left ⟨rfl, hlt⟩, hrd, hrn, hrm,
      decVReg_vRegCode, decVReg_vRegCode, decVReg_vRegCode]
    exact ⟨rfl, rfl⟩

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
  | ADD_e _ _ _ =>
    exact addSubESp_norm_decode (fun a b r => ⟨w, .ADD_e a b r⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | ADDS_e _ _ _ =>
    exact addSubEZr_norm_decode (fun a b r => ⟨w, .ADDS_e a b r⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | SUB_e _ _ _ =>
    exact addSubESp_norm_decode (fun a b r => ⟨w, .SUB_e a b r⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | SUBS_e _ _ _ =>
    exact addSubEZr_norm_decode (fun a b r => ⟨w, .SUBS_e a b r⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | AND_i _ _ _ => exact logImmSp_norm_decode .AND_i hm rfl (fun _ _ => rfl)
  | ORR_i _ _ _ => exact logImmSp_norm_decode .ORR_i hm rfl (fun _ _ => rfl)
  | EOR_i _ _ _ => exact logImmSp_norm_decode .EOR_i hm rfl (fun _ _ => rfl)
  | ANDS_i _ _ _ => exact andsImm_norm_decode hm
  | MOVN _ _ _ => exact mov16_norm_decode .MOVN hm rfl (fun _ _ => rfl)
  | MOVZ _ _ _ => exact mov16_norm_decode .MOVZ hm rfl (fun _ _ => rfl)
  | MOVK _ _ _ => exact mov16_norm_decode .MOVK hm rfl (fun _ _ => rfl)
  | SBFM _ _ _ _ =>
    exact bfm_norm_decode (fun a b c d => ⟨w, .SBFM a b c d⟩) hm rfl (fun _ _ => rfl)
  | UBFM _ _ _ _ =>
    exact bfm_norm_decode (fun a b c d => ⟨w, .UBFM a b c d⟩) hm rfl (fun _ _ => rfl)
  | EXTR _ _ _ _ => exact extr_norm_decode hm
  | ADR _ _ => exact adr_norm_decode hm hoff
  | ADRP _ _ => exact adrp_norm_decode hm hno
  | B _ => exact b26_norm_decode (fun t => ⟨.W64, .B t⟩) hm hoff rfl (fun _ _ _ => rfl)
  | BL _ => exact b26_norm_decode (fun t => ⟨.W64, .BL t⟩) hm hoff rfl (fun _ _ _ => rfl)
  | B_cond _ _ => exact bCond_norm_decode hm hoff
  | CBZ _ _ => exact cbz_norm_decode (fun r t => ⟨w, .CBZ r t⟩) hm hoff rfl (fun _ _ => rfl)
  | CBNZ _ _ => exact cbz_norm_decode (fun r t => ⟨w, .CBNZ r t⟩) hm hoff rfl (fun _ _ => rfl)
  | TBZ _ _ _ =>
    exact tbz_norm_decode (fun r b t => ⟨.W64, .TBZ r b t⟩) hm hoff rfl (fun _ _ _ => rfl)
  | TBNZ _ _ _ =>
    exact tbz_norm_decode (fun r b t => ⟨.W64, .TBNZ r b t⟩) hm hoff rfl (fun _ _ _ => rfl)
  | BR _ => exact brReg_norm_decode (fun r => ⟨.W64, .BR r⟩) hm rfl (fun _ _ _ => rfl)
  | BLR _ => exact brReg_norm_decode (fun r => ⟨.W64, .BLR r⟩) hm rfl (fun _ _ _ => rfl)
  | RET _ => exact brReg_norm_decode (fun r => ⟨.W64, .RET r⟩) hm rfl (fun _ _ _ => rfl)
  | NOP =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    cases (hm : dop = .nop)
    exact ⟨rfl, rfl⟩
  | LDP _ _ _ =>
    exact pairMem_norm_decode true (fun a b c => ⟨w, .LDP a b c⟩) hm rfl (fun _ _ _ => rfl)
  | STP _ _ _ =>
    exact pairMem_norm_decode false (fun a b c => ⟨w, .STP a b c⟩) hm rfl (fun _ _ _ => rfl)
  | LDR _ src =>
    cases src with
    | addr _ =>
      exact memScalarGpr_norm_decode (fun r a' => ⟨w, .LDR r (.addr a')⟩) hm rfl
        (fun _ _ => rfl) (fun _ _ => rfl)
    | lit l =>
      cases l with
      | addr _ => cases hno
      | pool _ =>
        rcases dec with ⟨raw, dop, dw, vals⟩
        rcases hm with ⟨hop, hw, hrt, v, hev, addr, hpa, hpc⟩
        dsimp only at hop hw hrt hpc; subst dop; subst dw
        have hrp := hpool (UInt64.ofBitVec (BitVec.ofInt 64 v)) addr hpa hpc
        dsimp only [normInstr, normLiteral, decodeToKrakenWith, bind, Option.bind]
        rw [hev, hrp]
        dsimp only
        rw [hrt, decRegOrZr_regZrCode]
        exact ⟨rfl, rfl⟩
  | STR _ _ =>
    exact memScalarGpr_norm_decode (fun r a' => ⟨w, .STR r a'⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | LDRB _ _ =>
    exact memScalarGpr_norm_decode (fun r a' => ⟨.W32, .LDRB r a'⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | STRB _ _ =>
    exact memScalarGpr_norm_decode (fun r a' => ⟨.W32, .STRB r a'⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | LDRSB _ _ =>
    exact memScalarGpr_norm_decode (fun r a' => ⟨w, .LDRSB r a'⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | LDRH _ _ =>
    exact memScalarGpr_norm_decode (fun r a' => ⟨.W32, .LDRH r a'⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | STRH _ _ =>
    exact memScalarGpr_norm_decode (fun r a' => ⟨.W32, .STRH r a'⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | LDRSH _ _ =>
    exact memScalarGpr_norm_decode (fun r a' => ⟨w, .LDRSH r a'⟩) hm rfl
      (fun _ _ => rfl) (fun _ _ => rfl)
  | LDRSW _ src =>
    cases src with
    | addr _ =>
      exact memScalarGpr_norm_decode (fun r a' => ⟨.W64, .LDRSW r (.addr a')⟩) hm rfl
        (fun _ _ => rfl) (fun _ _ => rfl)
    | lit l =>
      cases l with
      | addr _ => cases hno
      | pool _ =>
        rcases dec with ⟨raw, dop, dw, vals⟩
        rcases hm with ⟨hop, hw, hrt, v, hev, addr, hpa, hpc⟩
        dsimp only at hop hw hrt hpc; subst dop; subst dw
        have hrp := hpool (UInt64.ofBitVec (BitVec.ofInt 64 v)) addr hpa hpc
        dsimp only [normInstr, normLiteral, decodeToKrakenWith, bind, Option.bind]
        rw [hev, hrp]
        dsimp only
        rw [hrt, decRegOrZr_regZrCode]
        exact ⟨rfl, rfl⟩
  | PRFM prfop a =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    obtain ⟨hw, hrt, ⟨hop, hnorm⟩ | ⟨hop, extType, amt, ht, ha, hnorm⟩⟩ := decodeMemScalar_pos hm
    · dsimp only at hw hrt hop hnorm; subst dw; subst dop
      have hsc : scaleOfScalarMemOp .W64 .prfmPos = some 8 := rfl
      dsimp only [normInstr, decodeToKrakenWith, bind, Option.bind]
      rw [hsc, hnorm]
      dsimp only
      rw [hrt]
      cases prfop <;> exact ⟨rfl, rfl⟩
    · dsimp only at hw hrt hop ht ha hnorm; subst dw; subst dop
      have hsc : scaleOfScalarMemOp .W64 .prfmReg = some 8 := rfl
      dsimp only [normInstr, decodeToKrakenWith, bind, Option.bind]
      rw [hsc, hnorm, ht]
      dsimp only
      rw [ha]
      dsimp only
      rw [hrt]
      cases prfop <;> exact ⟨rfl, rfl⟩
  | LDUR _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨w, .LDUR r u'⟩) hm rfl (fun _ _ => rfl)
  | STUR _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨w, .STUR r u'⟩) hm rfl (fun _ _ => rfl)
  | LDURB _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨.W32, .LDURB r u'⟩) hm rfl (fun _ _ => rfl)
  | STURB _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨.W32, .STURB r u'⟩) hm rfl (fun _ _ => rfl)
  | LDURSB _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨w, .LDURSB r u'⟩) hm rfl (fun _ _ => rfl)
  | LDURH _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨.W32, .LDURH r u'⟩) hm rfl (fun _ _ => rfl)
  | STURH _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨.W32, .STURH r u'⟩) hm rfl (fun _ _ => rfl)
  | LDURSH _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨w, .LDURSH r u'⟩) hm rfl (fun _ _ => rfl)
  | LDURSW _ _ =>
    exact memUnscaledGpr_norm_decode (fun r u' => ⟨.W64, .LDURSW r u'⟩) hm rfl (fun _ _ => rfl)
  | ADD_s _ _ _ =>
    exact shiftRegNoRor_norm_decode (fun a b s => ⟨w, .ADD_s a b s⟩) hm rfl (fun _ _ => rfl)
  | ADDS_s _ _ _ =>
    exact shiftRegNoRor_norm_decode (fun a b s => ⟨w, .ADDS_s a b s⟩) hm rfl (fun _ _ => rfl)
  | SUB_s _ _ _ =>
    exact shiftRegNoRor_norm_decode (fun a b s => ⟨w, .SUB_s a b s⟩) hm rfl (fun _ _ => rfl)
  | SUBS_s _ _ _ =>
    exact shiftRegNoRor_norm_decode (fun a b s => ⟨w, .SUBS_s a b s⟩) hm rfl (fun _ _ => rfl)
  | AND_s _ _ _ =>
    exact shiftRegAny_norm_decode (fun a b s => ⟨w, .AND_s a b s⟩) hm rfl (fun _ _ => rfl)
  | ORR_s _ _ _ =>
    exact shiftRegAny_norm_decode (fun a b s => ⟨w, .ORR_s a b s⟩) hm rfl (fun _ _ => rfl)
  | ORN_s _ _ _ =>
    exact shiftRegAny_norm_decode (fun a b s => ⟨w, .ORN_s a b s⟩) hm rfl (fun _ _ => rfl)
  | EOR_s _ _ _ =>
    exact shiftRegAny_norm_decode (fun a b s => ⟨w, .EOR_s a b s⟩) hm rfl (fun _ _ => rfl)
  | ANDS_s _ _ _ =>
    exact shiftRegAny_norm_decode (fun a b s => ⟨w, .ANDS_s a b s⟩) hm rfl (fun _ _ => rfl)
  | ADCS _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .ADCS a b c⟩) hm rfl (fun _ _ => rfl)
  | SBCS _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .SBCS a b c⟩) hm rfl (fun _ _ => rfl)
  | CCMP_reg _ _ _ _ =>
    rcases dec with ⟨raw, dop, dw, vals⟩
    rcases hm with ⟨hop, hw, hrn, hrm, hcc, hnzcv, hlt⟩
    dsimp only at hop hw hrn hrm hcc hnzcv; subst dop; subst dw
    dsimp only [normInstr, decodeToKrakenWith]
    rw [hnzcv, ite_eq_left hlt, hrn, hrm, hcc,
      decRegOrZr_regZrCode, decRegOrZr_regZrCode, decCondCode_condCode]
    exact ⟨rfl, rfl⟩
  | CCMP_imm _ _ _ _ =>
    exact ccmpImm_norm_decode (fun a b c d => ⟨w, .CCMP_imm a b c d⟩) hm rfl (fun _ _ => rfl)
  | CCMN_imm _ _ _ _ =>
    exact ccmpImm_norm_decode (fun a b c d => ⟨w, .CCMN_imm a b c d⟩) hm rfl (fun _ _ => rfl)
  | CSEL _ _ _ _ =>
    exact csel_norm_decode (fun a b c d => ⟨w, .CSEL a b c d⟩) hm rfl (fun _ _ => rfl)
  | CSINC _ _ _ _ =>
    exact csel_norm_decode (fun a b c d => ⟨w, .CSINC a b c d⟩) hm rfl (fun _ _ => rfl)
  | CSINV _ _ _ _ =>
    exact csel_norm_decode (fun a b c d => ⟨w, .CSINV a b c d⟩) hm rfl (fun _ _ => rfl)
  | CSNEG _ _ _ _ =>
    exact csel_norm_decode (fun a b c d => ⟨w, .CSNEG a b c d⟩) hm rfl (fun _ _ => rfl)
  | UDIV _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .UDIV a b c⟩) hm rfl (fun _ _ => rfl)
  | SDIV _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .SDIV a b c⟩) hm rfl (fun _ _ => rfl)
  | LSLV _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .LSLV a b c⟩) hm rfl (fun _ _ => rfl)
  | LSRV _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .LSRV a b c⟩) hm rfl (fun _ _ => rfl)
  | ASRV _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .ASRV a b c⟩) hm rfl (fun _ _ => rfl)
  | RORV _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨w, .RORV a b c⟩) hm rfl (fun _ _ => rfl)
  | RBIT _ _ =>
    exact gpr2_norm_decode (fun a b => ⟨w, .RBIT a b⟩) hm rfl (fun _ _ => rfl)
  | REV16 _ _ =>
    exact gpr2_norm_decode (fun a b => ⟨w, .REV16 a b⟩) hm rfl (fun _ _ => rfl)
  | REV _ _ =>
    exact gpr2_norm_decode (fun a b => ⟨w, .REV a b⟩) hm rfl (fun _ _ => rfl)
  | CLZ _ _ =>
    exact gpr2_norm_decode (fun a b => ⟨w, .CLZ a b⟩) hm rfl (fun _ _ => rfl)
  | CLS _ _ =>
    exact gpr2_norm_decode (fun a b => ⟨w, .CLS a b⟩) hm rfl (fun _ _ => rfl)
  | MADD _ _ _ _ =>
    exact gpr4_norm_decode (fun a b c d => ⟨w, .MADD a b c d⟩) hm rfl (fun _ _ => rfl)
  | MSUB _ _ _ _ =>
    exact gpr4_norm_decode (fun a b c d => ⟨w, .MSUB a b c d⟩) hm rfl (fun _ _ => rfl)
  | SMADDL _ _ _ _ =>
    exact gpr4_norm_decode (fun a b c d => ⟨.W64, .SMADDL a b c d⟩) hm rfl (fun _ _ => rfl)
  | UMADDL _ _ _ _ =>
    exact gpr4_norm_decode (fun a b c d => ⟨.W64, .UMADDL a b c d⟩) hm rfl (fun _ _ => rfl)
  | SMULH _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨.W64, .SMULH a b c⟩) hm rfl (fun _ _ => rfl)
  | UMULH _ _ _ =>
    exact gpr3_norm_decode (fun a b c => ⟨.W64, .UMULH a b c⟩) hm rfl (fun _ _ => rfl)
  | NEON _ => exact normInstr_eq_of_neon hm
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
    dsimp only [readPool]
    rw [dite_eq_left hex]
    obtain ⟨addr', hpa', hpc'⟩ := hex.choose_spec
    cases Int.ofNat.inj (hpc.symm.trans hpc')
    exact congrArg some (hpool hex.choose u addr hpa' hpa)
  obtain ⟨hn1, hs1⟩ := normInstr_eq_decodeToKrakenWith hm₁ hno₁ rfl hread
  obtain ⟨hn2, _⟩ := normInstr_eq_decodeToKrakenWith hm₂ hno₂ rfl hread
  exact ⟨hn1.trans hn2.symm, hn1 ▸ hs1⟩

private theorem armDecodeWordList_of_readU32LE_local (bs : ByteArray) (off : Nat)
    (hoff : off + 4 ≤ bs.size) (tail : List UInt8) :
    armDecodeWordList ((bs.extract off (off + 4)).data.toList ++ tail) =
      some (readU32LE bs off) := by
  have hlt (k : Nat) (hk : k < 4) : off + k < bs.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hoff
  have h0 : off < bs.size := by simpa only [Nat.add_zero] using hlt 0 (by decide)
  have h1 : off + 1 < bs.size := hlt 1 (by decide)
  have h2 : off + 2 < bs.size := hlt 2 (by decide)
  have h3 : off + 3 < bs.size := hlt 3 (by decide)
  have hexLen : (bs.extract off (off + 4)).size = 4 := by
    rw [ByteArray.size_extract, Nat.min_eq_left hoff, Nat.add_sub_cancel_left]
  have hslice : (bs.extract off (off + 4)).data.toList =
      [bs[off]'h0, bs[off + 1]'h1, bs[off + 2]'h2, bs[off + 3]'h3] := by
    apply List.ext_getElem
    · rw [Array.length_toList]; exact hexLen
    · intro i hi1 hi2
      have hie : i < (bs.extract off (off + 4)).size := hexLen.symm ▸ hi2
      change (bs.extract off (off + 4))[i]'hie = _
      rw [ByteArray.getElem_extract hie]
      rcases i with _ | _ | _ | _ | i
      · simp only [Nat.add_zero]; rfl
      · rfl
      · rfl
      · rfl
      · cases Nat.not_lt_zero i (Nat.lt_of_add_lt_add_right hi2)
  rw [hslice]
  dsimp only [List.cons_append, List.nil_append, armDecodeWordList, readU32LE, byteAt]
  rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]

private theorem signedWordDelta_lo (raw : Nat) :
    -(2 ^ 20 : Int) ≤ signedWordDelta 19 raw := by
  dsimp only [signedWordDelta]
  rw [BitVec.toInt_signExtend_of_le (by decide : 19 ≤ 64)]
  exact Int.mul_le_mul_of_nonneg_right (BitVec.le_toInt _) (by decide)

private theorem pcOff_eq_of_poolAddr {text : ByteArray} {poolAddr : UInt64 → Option Nat}
    (hpool : Arm64PoolSound text poolAddr) (hsz : text.size < 2 ^ 63)
    {off pcOff : Nat} (hoff : off < text.size) (heq : Int64.ofNat pcOff = Int64.ofNat off)
    {u : UInt64} {addr imm19 : Nat} (hpa : poolAddr u = some addr)
    (hpc : (pcOff : Int) + signedWordDelta 19 imm19 = (addr : Int)) :
    pcOff = off := by
  have haddr := (hpool u addr hpa).1
  have h1 := congrArg (fun x => x.toBitVec.toNat) heq
  simp only [Int64.toBitVec_ofNat', BitVec.toNat_ofNat] at h1
  have h263 : (2 : Nat) ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide)
  have hoff64 : off < 2 ^ 64 := Nat.lt_trans hoff (Nat.lt_trans hsz h263)
  rw [Nat.mod_eq_of_lt hoff64] at h1
  have hpcLt : pcOff < 2 ^ 64 := by
    have hsw := signedWordDelta_lo imm19
    omega
  rw [Nat.mod_eq_of_lt hpcLt] at h1
  exact h1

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
  rw [armDecodeWordList_of_readU32LE_local text off hoff tail] at hwl
  injection hwl with hwl
  subst hwl
  have heqOff : Int64.ofNat pcOff = Int64.ofNat off := (Int64.add_right_inj base).mp hpc.symm
  have hread : ∀ u addr, poolAddr u = some addr →
      (pcOff : Int) + signedWordDelta 19 (dec.vals.fget .imm19) = (addr : Int) →
      readPoolWordAt text off (dec.vals.fget .imm19) = some u := by
    intro u addr hpa hpceq
    have hpcEqOff : pcOff = off :=
      pcOff_eq_of_poolAddr hpool hsz
        (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff) heqOff hpa hpceq
    subst hpcEqOff
    obtain ⟨hb, hr⟩ := hpool u addr hpa
    dsimp only [readPoolWordAt]
    rw [hpceq, ite_eq_left ⟨Int.natCast_nonneg addr, hb⟩]
    exact congrArg some hr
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
  cases Option.some.inj (hdec₁.symm.trans hdec₂)
  exact ⟨hsz1, hsz2, hnorm₁.trans hnorm₂.symm⟩

end LeanQbe.T.Arm64.Native
