/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Spec

/-!
# Bit-Exact Encoding Equivalence (`JitWpA64.EmitC0Enc`)

Zero ISA *semantics* imports (`0` `Arm64.Native`, `0` `Arm64.Isa`, `0` `Amd64`/`Kraken.X64`):
proves that `JitWpA64.Lower.encodeJitInstrs (lowerWpMod m)` succeeds and emits the exact
little-endian bytes `wpWordsLE (wpRefStubWords m.outLen ++ wpRefFnsWords m)` for every
`ValidModBytes`-compatible `FlatMod0` with `wpTotalArmInstrs m < wpMaxInstrs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open Kraken.AArch64

public section

/-! ## 1. Low-Level `Arm64.AsmV2.Encode` Word Exactness -/

private theorem int64_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem int64_ofInt_toInt_range {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z)
    (hhi : z < 2 ^ 63) : (Int64.ofInt z).toInt = z := by
  change (Int64.ofInt z).toBitVec.toInt = z
  rw [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem lor_add (k : Nat) {a b : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  have hmul : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)]
  rw [hmul, ← Nat.shiftLeft_add_eq_or_of_lt hb]

syntax "wp_lor_bound" : tactic
macro_rules
  | `(tactic| wp_lor_bound) =>
    `(tactic| first | omega | (apply Nat.or_lt_two_pow <;> wp_lor_bound))

macro "wp_lor_step" : tactic => `(tactic| first
  | (rw [lor_add 31]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 30]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 29]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 28]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 27]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 26]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 25]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 24]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 23]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 22]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 21]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 20]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 19]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 18]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 17]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 16]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 15]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 14]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 13]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 12]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 11]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 10]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 9]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 8]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 7]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 6]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 5]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 4]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 3]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 2]; rotate_left; omega; wp_lor_bound)
  | (rw [lor_add 1]; rotate_left; omega; wp_lor_bound)
  )

private theorem xRegCode_lt (r : XReg) : xRegCode r < 32 := by cases r <;> decide
private theorem xRegCode_X22 : xRegCode .X22 = 22 := rfl

macro "wp_enc_fin" : tactic => `(tactic| (
  simp [packWord, packFields, FieldEnv.fget, bcat, regSpCode, regZrCode, xRegOrSpCode,
    xRegOrZrCode, mkLdStPos, mkMovWide64, mkAddSubImm, xRegCode_X22, immShiftCode,
    ImmShift.ctorIdx]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  try simp (disch := omega) only [Nat.mod_eq_of_lt]
  try simp only [Nat.or_assoc]
  repeat wp_lor_step
  all_goals omega))

private theorem enc_ldr64 (rt : XReg) {r : Nat} (hr : r < 256) :
    encodeJitInstr (iLdr64 rt (.reg .X22) (slotOff r)) =
      .ok (BitVec.ofNat 32 (0xF94002C0 + r * 1024 + xRegCode rt)) := by
  have hrt := xRegCode_lt rt
  have hsl : slotOff r = 8 * r := by unfold slotOff; rw [Nat.mod_eq_of_lt hr]
  rw [hsl]
  unfold encodeJitInstr encodeInstr iLdr64 addrOff selectEncoding selectMemScalar evalConstInt
    emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((((8 * r : Nat) : Int) < 0) || (((8 * r : Nat) : Int) > Int.ofNat (4095 * 8)) ||
      ((8 * r : Nat) : Int) % Int.ofNat 8 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq,
      Int.ofNat_eq_natCast]
    omega
  simp only [RegWidth.bytes, MemWidth.bytes, bind, Except.bind, hcond, Bool.false_eq_true,
    ↓reduceIte]
  rw [show findRow ArmXmlOp.ldrPos RegWidth.W64 = some _ from rfl]
  rw [show ((8 * r : Nat) : Int).toNat / 8 = r by omega]
  wp_enc_fin

private theorem enc_str64 (rt : XReg) {r : Nat} (hr : r < 256) :
    encodeJitInstr (iStr64 (.reg rt) (.reg .X22) (slotOff r)) =
      .ok (BitVec.ofNat 32 (0xF90002C0 + r * 1024 + xRegCode rt)) := by
  have hrt := xRegCode_lt rt
  have hsl : slotOff r = 8 * r := by unfold slotOff; rw [Nat.mod_eq_of_lt hr]
  rw [hsl]
  unfold encodeJitInstr encodeInstr iStr64 addrOff selectEncoding selectMemScalar evalConstInt
    emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((((8 * r : Nat) : Int) < 0) || (((8 * r : Nat) : Int) > Int.ofNat (4095 * 8)) ||
      ((8 * r : Nat) : Int) % Int.ofNat 8 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq,
      Int.ofNat_eq_natCast]
    omega
  simp only [RegWidth.bytes, MemWidth.bytes, bind, Except.bind, hcond, Bool.false_eq_true,
    ↓reduceIte]
  rw [show findRow ArmXmlOp.strPos RegWidth.W64 = some _ from rfl]
  rw [show ((8 * r : Nat) : Int).toNat / 8 = r by omega]
  wp_enc_fin

private theorem enc_movz (rd : XReg) {n : Nat} (hn : n < 65536) :
    encodeJitInstr (iMovz rd n .LSL0) =
      .ok (BitVec.ofNat 32 (0xD2800000 + n * 32 + xRegCode rd)) := by
  have hrd := xRegCode_lt rd
  unfold encodeJitInstr encodeInstr iMovz selectEncoding resolveUImm evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((n : Int) < 0 || (n : Int) >= Int.ofNat 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rw [show findRow ArmXmlOp.movz RegWidth.W64 = some _ from rfl]
  simp only [movShiftCode, show ((n : Int)).toNat = n by omega]
  wp_enc_fin

private theorem enc_movk (rd : XReg) {n : Nat} (hn : n < 65536) (sh : MovShift .W64) :
    encodeJitInstr (iMovk rd n sh) =
      .ok (BitVec.ofNat 32 (0xF2800000 + movShiftCode sh * 2097152 + n * 32 + xRegCode rd)) := by
  have hrd := xRegCode_lt rd
  have hsh : movShiftCode sh < 4 := by cases sh <;> decide
  unfold encodeJitInstr encodeInstr iMovk selectEncoding resolveUImm evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((n : Int) < 0 || (n : Int) >= Int.ofNat 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rw [show findRow ArmXmlOp.movk RegWidth.W64 = some _ from rfl]
  simp only [show ((n : Int)).toNat = n by omega]
  wp_enc_fin

private theorem enc_addImm_slot (rd rn : XReg) {r : Nat} (hr : r < 256) :
    encodeJitInstr (iAddImm (.reg rd) (.reg rn) (slotOff r)) =
      .ok (BitVec.ofNat 32 (0x91000000 + r * 8192 + xRegCode rn * 32 + xRegCode rd)) := by
  have hrd := xRegCode_lt rd
  have hrn := xRegCode_lt rn
  have hsl : slotOff r = 8 * r := by unfold slotOff; rw [Nat.mod_eq_of_lt hr]
  rw [hsl]
  unfold encodeJitInstr encodeInstr iAddImm imm12 selectEncoding selectAddSubE resolveAddSubImm12
    resolveUImm evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((((8 * r : Nat) : Int) < 0) || (((8 * r : Nat) : Int) >= Int.ofNat 4096)) =
      false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rw [show findRow ArmXmlOp.addImm RegWidth.W64 = some _ from rfl]
  simp only [show ((8 * r : Nat) : Int).toNat = 8 * r by omega]
  wp_enc_fin

private theorem enc_b {f t : Nat} (hf : f < wpMaxInstrs) (ht : t < wpMaxInstrs) :
    encodeJitInstr (iB (relDelta f t)) = .ok (BitVec.ofNat 32 (0x14000000 + wpBDisp f t)) := by
  unfold encodeJitInstr encodeInstr iB relDelta selectEncoding resolveTarget checkWordOffset
    checkSignedBits emitRow
  dsimp only
  dsimp only [wpMaxInstrs, jitMaxInstrs] at hf ht
  have hz : (Int64.ofInt (4 * ((t : Int) - (f : Int)))).toInt = 4 * ((t : Int) - (f : Int)) :=
    int64_ofInt_toInt_range (by omega) (by omega)
  rw [hz]
  have hmod : (4 * ((t : Int) - (f : Int)) % 4 != 0) = false := by
    rw [bne_eq_false_iff_eq]; omega
  have hdiv : 4 * ((t : Int) - (f : Int)) / 4 = (t : Int) - (f : Int) := by omega
  have hrng : ((t : Int) - (f : Int) < -(Int.ofNat (1 <<< (26 - 1))) ||
      (t : Int) - (f : Int) > Int.ofNat ((1 <<< (26 - 1)) - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    have hpow : (1 <<< (26 - 1) : Nat) = 2 ^ 25 := by decide
    rw [hpow]; omega
  simp only [bind, Except.bind, hmod, hdiv, hrng, Bool.false_eq_true, ↓reduceIte]
  rw [show findRow ArmXmlOp.b RegWidth.W64 = some _ from rfl]
  have hd : (BitVec.ofInt 26 ((t : Int) - (f : Int))).toNat = wpBDisp f t := by
    rw [BitVec.toNat_ofInt]; rfl
  rw [hd]
  have hlt : wpBDisp f t < 2 ^ 26 := by unfold wpBDisp; omega
  generalize wpBDisp f t = v at hlt ⊢
  wp_enc_fin

private theorem enc_bl {f t : Nat} (hf : f < wpMaxInstrs) (ht : t < wpMaxInstrs) :
    encodeJitInstr (iBl (relDelta f t)) = .ok (BitVec.ofNat 32 (0x94000000 + wpBDisp f t)) := by
  unfold encodeJitInstr encodeInstr iBl relDelta selectEncoding resolveTarget checkWordOffset
    checkSignedBits emitRow
  dsimp only
  dsimp only [wpMaxInstrs, jitMaxInstrs] at hf ht
  have hz : (Int64.ofInt (4 * ((t : Int) - (f : Int)))).toInt = 4 * ((t : Int) - (f : Int)) :=
    int64_ofInt_toInt_range (by omega) (by omega)
  rw [hz]
  have hmod : (4 * ((t : Int) - (f : Int)) % 4 != 0) = false := by
    rw [bne_eq_false_iff_eq]; omega
  have hdiv : 4 * ((t : Int) - (f : Int)) / 4 = (t : Int) - (f : Int) := by omega
  have hrng : ((t : Int) - (f : Int) < -(Int.ofNat (1 <<< (26 - 1))) ||
      (t : Int) - (f : Int) > Int.ofNat ((1 <<< (26 - 1)) - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    have hpow : (1 <<< (26 - 1) : Nat) = 2 ^ 25 := by decide
    rw [hpow]; omega
  simp only [bind, Except.bind, hmod, hdiv, hrng, Bool.false_eq_true, ↓reduceIte]
  rw [show findRow ArmXmlOp.bl RegWidth.W64 = some _ from rfl]
  have hd : (BitVec.ofInt 26 ((t : Int) - (f : Int))).toNat = wpBDisp f t := by
    rw [BitVec.toNat_ofInt]; rfl
  rw [hd]
  have hlt : wpBDisp f t < 2 ^ 26 := by unfold wpBDisp; omega
  generalize wpBDisp f t = v at hlt ⊢
  wp_enc_fin

/-! ## 2. Exact `encodeJitInstrsAux` Byte-Stream Equivalence (`WpEncOk`) -/

private theorem push_data (ba : ByteArray) (b : UInt8) :
    (ba.push b).data.toList = ba.data.toList ++ [b] := by
  cases ba; dsimp only [ByteArray.push]; exact Array.toList_push

private theorem pushU32LE_bytes (bs : ByteArray) (w : BitVec 32) :
    (pushU32LE bs w).data.toList.map UInt8.toNat =
      bs.data.toList.map UInt8.toNat ++ wpWordLE w.toNat := by
  have hand : ∀ x : Nat, (x &&& 0xff) % 256 = x % 256 := fun x => by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
  simp only [pushU32LE, push_data, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, wpWordLE, UInt8.toNat_ofNat', hand, Nat.shiftRight_eq_div_pow]
  simp

private theorem wpWordsLE_append (xs ys : List Nat) :
    wpWordsLE (xs ++ ys) = wpWordsLE xs ++ wpWordsLE ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [wpWordsLE, ih]

private theorem wpWordsLE_length (xs : List Nat) : (wpWordsLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [wpWordsLE, wpWordLE, ih]; omega

private def WpEncEq (L : List Instr) (W : List Nat) : Prop :=
  ∀ buf : ByteArray, ∃ out : ByteArray,
    encodeJitInstrsAux L buf = .ok out ∧
    out.data.toList.map UInt8.toNat = buf.data.toList.map UInt8.toNat ++ wpWordsLE W

private theorem wpEncEq_nil : WpEncEq [] [] := fun buf =>
  ⟨buf, rfl, by simp [wpWordsLE]⟩

private theorem wpEncEq_cons {ins : Instr} {w : Nat} {L : List Instr} {W : List Nat}
    (h1 : encodeJitInstr ins = .ok (BitVec.ofNat 32 w)) (hw : w < 2 ^ 32)
    (h2 : WpEncEq L W) : WpEncEq (ins :: L) (w :: W) := by
  intro buf
  obtain ⟨out, hout, hbytes⟩ := h2 (pushU32LE buf (BitVec.ofNat 32 w))
  refine ⟨out, ?_, ?_⟩
  · unfold encodeJitInstrsAux; rw [h1]; exact hout
  · rw [hbytes, pushU32LE_bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    simp [wpWordsLE, List.append_assoc]

private theorem wpEncEq_append {L1 L2 : List Instr} {W1 W2 : List Nat}
    (h1 : WpEncEq L1 W1) (h2 : WpEncEq L2 W2) : WpEncEq (L1 ++ L2) (W1 ++ W2) := by
  have haux : ∀ (xs ys : List Instr) (b : ByteArray) (mid : ByteArray),
      encodeJitInstrsAux xs b = .ok mid →
      encodeJitInstrsAux (xs ++ ys) b = encodeJitInstrsAux ys mid := by
    intro xs
    induction xs with
    | nil =>
      intro ys b mid hm
      injection hm with hm; subst hm; rfl
    | cons x rest ih =>
      intro ys b mid hm
      change Except.bind (encodeJitInstr x) _ = .ok mid at hm
      cases hx : encodeJitInstr x with
      | error _ => rw [hx] at hm; cases hm
      | ok w =>
        rw [hx] at hm; dsimp only [Except.bind] at hm
        change Except.bind (encodeJitInstr x) _ = _
        rw [hx]; dsimp only [Except.bind]
        exact ih ys (pushU32LE b w) mid hm
  intro buf
  obtain ⟨mid, hmid, hmidB⟩ := h1 buf
  obtain ⟨out, hout, houtB⟩ := h2 mid
  refine ⟨out, (haux L1 L2 buf mid hmid).trans hout, ?_⟩
  rw [houtB, hmidB, wpWordsLE_append, List.append_assoc]

private def encEqB (ins : Instr) (w : Nat) : Bool :=
  match encodeJitInstr ins with
  | .ok v => v.toNat == w && decide (w < 2 ^ 32)
  | .error _ => false

private theorem enc_of_encEqB {ins : Instr} {w : Nat} (h : encEqB ins w = true) :
    encodeJitInstr ins = .ok (BitVec.ofNat 32 w) ∧ w < 2 ^ 32 := by
  unfold encEqB at h
  cases he : encodeJitInstr ins with
  | error _ => rw [he] at h; cases h
  | ok v =>
    rw [he] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨?_, h.2⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [h.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2]

private def encListEqB : List Instr → List Nat → Bool
  | [], [] => true
  | ins :: L, w :: W => encEqB ins w && encListEqB L W
  | _, _ => false

private theorem wpEncEq_of_encListEqB : ∀ {L : List Instr} {W : List Nat},
    encListEqB L W = true → WpEncEq L W
  | [], [], _ => wpEncEq_nil
  | ins :: L, w :: W, h => by
    simp only [encListEqB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := enc_of_encEqB h.1
    exact wpEncEq_cons h1 h2 (wpEncEq_of_encListEqB h.2)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

private theorem wpEncEq_fixed {ins : Instr} {w : Nat} {L : List Instr} {W : List Nat}
    (hf : encEqB ins w = true) (h2 : WpEncEq L W) : WpEncEq (ins :: L) (w :: W) :=
  let ⟨h1, hb⟩ := enc_of_encEqB hf; wpEncEq_cons h1 hb h2

private theorem wpEncEq_stub (m : FlatMod0) :
    WpEncEq (lowerWpEntryStub m) (wpRefStubWords m.outLen) := by
  have hlo : m.outLen % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hhi : (m.outLen / 65536) % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have h25 : encodeJitInstr (iMovz .X9 (m.outLen % 65536) .LSL0) =
      .ok (BitVec.ofNat 32 (0xD2800009 + (m.outLen % 65536) * 32)) := by
    rw [enc_movz .X9 hlo]; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega
  have h26 : encodeJitInstr (iMovk .X9 ((m.outLen / 65536) % 65536) .LSL16) =
      .ok (BitVec.ofNat 32 (0xF2A00009 + ((m.outLen / 65536) % 65536) * 32)) := by
    rw [enc_movk .X9 hhi .LSL16]; congr 2; simp only [xRegCode, XReg.ctorIdx, movShiftCode]; omega
  have hsplitL : lowerWpEntryStub m =
      (lowerWpEntryStub ⟨0, 0, []⟩).take 25 ++
      [ iMovz .X9 (m.outLen % 65536) .LSL0
      , iMovk .X9 ((m.outLen / 65536) % 65536) .LSL16 ] ++
      (lowerWpEntryStub ⟨0, 0, []⟩).drop 27 := rfl
  have hsplitW : wpRefStubWords m.outLen =
      (wpRefStubWords 0).take 25 ++
      [ 0xD2800009 + (m.outLen % 65536) * 32
      , 0xF2A00009 + ((m.outLen / 65536) % 65536) * 32 ] ++
      (wpRefStubWords 0).drop 27 := rfl
  rw [hsplitL, hsplitW]
  refine wpEncEq_append (wpEncEq_append ?_ ?_) ?_
  · exact wpEncEq_of_encListEqB (by decide)
  · exact wpEncEq_cons h25 (by omega) (wpEncEq_cons h26 (by omega) wpEncEq_nil)
  · exact wpEncEq_of_encListEqB (by decide)

private theorem wpEncEq_prologue (fn : FlatFn0) (ha : fn.numArgs < 256) :
    WpEncEq (lowerWpFnPrologue fn) (wpRefPrologueWords fn.numArgs fn.numRegs) := by
  unfold lowerWpFnPrologue wpRefPrologueWords
  have h1 : encodeJitInstr (iAddImm (.reg .X10) (.reg .X22) (slotOff fn.numArgs)) =
      .ok (BitVec.ofNat 32 (0x910002CA + fn.numArgs * 8192)) := by
    rw [enc_addImm_slot .X10 .X22 ha]; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega
  have hd : (fn.numRegs - fn.numArgs) % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have h2 : encodeJitInstr (iMovz .X11 ((fn.numRegs - fn.numArgs) % 65536) .LSL0) =
      .ok (BitVec.ofNat 32 (0xD280000B + ((fn.numRegs - fn.numArgs) % 65536) * 32)) := by
    rw [enc_movz .X11 hd]; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega
  apply wpEncEq_fixed (by decide)
  apply wpEncEq_cons h1 (by omega)
  apply wpEncEq_cons h2 (by omega)
  exact wpEncEq_of_encListEqB (by decide)

private theorem opKind_ge30 {op : Nat} (h : 30 ≤ op) : opKind op = .bad := by
  unfold opKind
  have h1 : ∀ k, k < 30 → Nat.ble op k = false := fun k hk =>
    Bool.eq_false_iff.mpr (fun he => by rw [Nat.ble_eq] at he; omega)
  rw [h1 2 (by omega), h1 16 (by omega), h1 19 (by omega), h1 22 (by omega),
    show op - 23 = (op - 30) + 7 by omega]
  rfl

private theorem wpEncEq_ldrX9 {r : Nat} (hr : r < 256) :
    encodeJitInstr (iLdr64 .X9 (.reg .X22) (slotOff r)) = .ok (BitVec.ofNat 32 (wpLdrX9 r)) := by
  rw [enc_ldr64 .X9 hr]; unfold wpLdrX9; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega

private theorem wpEncEq_ldrX10 {r : Nat} (hr : r < 256) :
    encodeJitInstr (iLdr64 .X10 (.reg .X22) (slotOff r)) = .ok (BitVec.ofNat 32 (wpLdrX10 r)) := by
  rw [enc_ldr64 .X10 hr]; unfold wpLdrX10; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega

private theorem wpEncEq_strX9 {r : Nat} (hr : r < 256) :
    encodeJitInstr (iStr64 (.reg .X9) (.reg .X22) (slotOff r)) =
      .ok (BitVec.ofNat 32 (wpStrX9 r)) := by
  rw [enc_str64 .X9 hr]; unfold wpStrX9; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega

private theorem wpEncEq_binop (ins : Instr0) (hfit : Instr0Fits ins) :
    WpEncEq (lowerWpBinOp ins) (wpRefBinopWords ins) := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  obtain ⟨_, hd, hs1, hs2, _⟩ := hfit
  dsimp only at hd hs1 hs2
  have hl1 := wpEncEq_ldrX9 hs1
  have hl2 := wpEncEq_ldrX10 hs2
  have hst := wpEncEq_strX9 hd
  have hb1 : wpLdrX9 src1 < 2 ^ 32 := by unfold wpLdrX9; omega
  have hb2 : wpLdrX10 src2 < 2 ^ 32 := by unfold wpLdrX10; omega
  have hbs : wpStrX9 dst < 2 ^ 32 := by unfold wpStrX9; omega
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    unfold lowerWpBinOp wpRefBinopWords wpAluWord wpCsetWord
    dsimp only
    simp only [Nat.reduceEqDiff, or_self, or_true, true_or, ↓reduceIte]
    apply wpEncEq_cons hl1 hb1
    apply wpEncEq_cons hl2 hb2
    repeat' (first
      | exact wpEncEq_nil
      | exact wpEncEq_cons hst hbs wpEncEq_nil
      | apply wpEncEq_fixed (by decide))
  | n + 17 =>
    unfold lowerWpBinOp wpRefBinopWords wpAluWord
    dsimp only
    simp only [show n + 17 ≠ 7 by omega, show n + 17 ≠ 14 by omega, show n + 17 ≠ 15 by omega,
      show n + 17 ≠ 16 by omega, show n + 17 ≠ 3 by omega, show n + 17 ≠ 4 by omega,
      show n + 17 ≠ 5 by omega, show n + 17 ≠ 6 by omega, show n + 17 ≠ 8 by omega,
      show n + 17 ≠ 9 by omega, show n + 17 ≠ 10 by omega, show n + 17 ≠ 11 by omega,
      show n + 17 ≠ 12 by omega, show n + 17 ≠ 13 by omega, or_self, ↓reduceIte]
    apply wpEncEq_cons hl1 hb1
    apply wpEncEq_cons hl2 hb2
    apply wpEncEq_fixed (by decide)
    exact wpEncEq_cons hst hbs wpEncEq_nil

private theorem wpEncEq_instr (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0)
    (hfit : Instr0Fits ins) (hcur : cur + wpInstrArmLen ins < wpMaxInstrs)
    (htgt : wpRefTgt m fnIdx cur ins < wpMaxInstrs) :
    WpEncEq (lowerWpInstrAt m fnIdx cur ins)
      (wpRefInstrWords cur (wpRefTgt m fnIdx cur ins) ins) := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  obtain ⟨_, hd, hs1, hs2, himm⟩ := hfit
  dsimp only [u32Mod] at hd hs1 hs2 himm
  have hl1 := wpEncEq_ldrX9 hs1
  have hl2 := wpEncEq_ldrX10 hs2
  have hld := wpEncEq_ldrX9 hd
  have hst := wpEncEq_strX9 hd
  have hb1 : wpLdrX9 src1 < 2 ^ 32 := by unfold wpLdrX9; omega
  have hb2 : wpLdrX10 src2 < 2 ^ 32 := by unfold wpLdrX10; omega
  have hbd : wpLdrX9 dst < 2 ^ 32 := by unfold wpLdrX9; omega
  have hbs : wpStrX9 dst < 2 ^ 32 := by unfold wpStrX9; omega
  match op with
  | 0 =>
    unfold lowerWpInstrAt wpRefInstrWords
    dsimp only [opKind]
    simp only [↓reduceIte]
    have hlo : imm % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have hhi : imm / 65536 < 65536 := by omega
    have hm1 : encodeJitInstr (iMovz .X9 (imm % 65536) .LSL0) =
        .ok (BitVec.ofNat 32 (0xD2800009 + (imm % 65536) * 32)) := by
      rw [enc_movz .X9 hlo]; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega
    have hm2 : encodeJitInstr (iMovk .X9 ((imm / 65536) % 65536) .LSL16) =
        .ok (BitVec.ofNat 32 (0xF2A00009 + (imm / 65536) * 32)) := by
      rw [Nat.mod_eq_of_lt hhi, enc_movk .X9 hhi .LSL16]
      congr 2; simp only [xRegCode, XReg.ctorIdx, movShiftCode]; omega
    exact wpEncEq_cons hm1 (by omega) (wpEncEq_cons hm2 (by omega)
      (wpEncEq_cons hst hbs wpEncEq_nil))
  | 1 =>
    unfold lowerWpInstrAt wpRefInstrWords
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have hlo : imm % 65536 < 65536 := Nat.mod_lt _ (by decide)
    have hhi : imm / 65536 < 65536 := by omega
    have hm1 : encodeJitInstr (iMovk .X9 (imm % 65536) .LSL32) =
        .ok (BitVec.ofNat 32 (0xF2C00009 + (imm % 65536) * 32)) := by
      rw [enc_movk .X9 hlo .LSL32]; congr 2; simp only [xRegCode, XReg.ctorIdx, movShiftCode]; omega
    have hm2 : encodeJitInstr (iMovk .X9 ((imm / 65536) % 65536) .LSL48) =
        .ok (BitVec.ofNat 32 (0xF2E00009 + (imm / 65536) * 32)) := by
      rw [Nat.mod_eq_of_lt hhi, enc_movk .X9 hhi .LSL48]
      congr 2; simp only [xRegCode, XReg.ctorIdx, movShiftCode]; omega
    exact wpEncEq_cons hld hbd (wpEncEq_cons hm1 (by omega) (wpEncEq_cons hm2 (by omega)
      (wpEncEq_cons hst hbs wpEncEq_nil)))
  | 2 =>
    unfold lowerWpInstrAt wpRefInstrWords
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    exact wpEncEq_cons hl1 hb1 (wpEncEq_cons hst hbs wpEncEq_nil)
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    unfold lowerWpInstrAt wpRefInstrWords
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    exact wpEncEq_binop _ ⟨by omega, hd, hs1, hs2, himm⟩
  | 17 | 18 | 19 =>
    unfold lowerWpInstrAt wpRefInstrWords wpRefMemWords
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, Bool.false_eq_true, ↓reduceIte, opLoad8,
      opLoad32, beq_self_eq_true, Nat.reduceBEq]
    have hsd : encodeJitInstr (iStr64 (.reg .X10) (.reg .X22) (slotOff dst)) =
        .ok (BitVec.ofNat 32 (0xF90002CA + dst * 1024)) := by
      rw [enc_str64 .X10 hd]; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega
    apply wpEncEq_cons hl1 hb1
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    exact wpEncEq_cons hsd (by omega) wpEncEq_nil
  | 20 | 21 | 22 =>
    unfold lowerWpInstrAt wpRefInstrWords wpRefMemWords
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, Bool.false_eq_true, ↓reduceIte, opStore8,
      opStore32, beq_self_eq_true, Nat.reduceBEq]
    apply wpEncEq_cons hl1 hb1
    apply wpEncEq_cons hl2 hb2
    exact wpEncEq_of_encListEqB (by decide)
  | 23 =>
    have hc1 : cur + 1 < wpMaxInstrs := hcur
    have ht1 : wpJmpTarget m fnIdx cur imm < wpMaxInstrs := htgt
    unfold lowerWpInstrAt wpRefInstrWords wpRefTgt
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    have hb : encodeJitInstr (iB (relDelta cur (wpJmpTarget m fnIdx cur imm))) =
        .ok (BitVec.ofNat 32 (0x14000000 + wpBDisp cur (wpJmpTarget m fnIdx cur imm))) :=
      enc_b (by omega) ht1
    exact wpEncEq_cons hb (by unfold wpBDisp; omega) wpEncEq_nil
  | 24 =>
    have hc3 : cur + 3 < wpMaxInstrs := hcur
    have ht1 : wpJmpTarget m fnIdx cur imm < wpMaxInstrs := htgt
    unfold lowerWpInstrAt wpRefInstrWords wpRefTgt
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    have hb : encodeJitInstr (iB (relDelta (cur + 2) (wpJmpTarget m fnIdx cur imm))) =
        .ok (BitVec.ofNat 32 (0x14000000 + wpBDisp (cur + 2) (wpJmpTarget m fnIdx cur imm))) :=
      enc_b (by omega) ht1
    exact wpEncEq_cons hl1 hb1 (wpEncEq_fixed (by decide)
      (wpEncEq_cons hb (by unfold wpBDisp; omega) wpEncEq_nil))
  | 25 =>
    have hc14 : cur + 14 < wpMaxInstrs := hcur
    have ht1 : wpCallTarget m cur imm < wpMaxInstrs := htgt
    unfold lowerWpInstrAt wpRefInstrWords wpRefCallWords wpRefTgt
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    have ha0 : encodeJitInstr (iAddImm (.reg .X9) (.reg .X22) (slotOff src1)) =
        .ok (BitVec.ofNat 32 (0x910002C9 + src1 * 8192)) := by
      rw [enc_addImm_slot .X9 .X22 hs1]; congr 2; simp only [xRegCode, XReg.ctorIdx]; omega
    have hm2 : encodeJitInstr (iMovz .X11 (src2 % 256) .LSL0) =
        .ok (BitVec.ofNat 32 (0xD280000B + src2 * 32)) := by
      rw [Nat.mod_eq_of_lt hs2, enc_movz .X11 (by omega)]; congr 2
      simp only [xRegCode, XReg.ctorIdx]; omega
    have hbl : encodeJitInstr (iBl (relDelta (cur + 11) (wpCallTarget m cur imm))) =
        .ok (BitVec.ofNat 32 (0x94000000 + wpBDisp (cur + 11) (wpCallTarget m cur imm))) :=
      enc_bl (by omega) ht1
    have hsx0 : encodeJitInstr (iStr64 (.reg .X0) (.reg .X22) (slotOff dst)) =
        .ok (BitVec.ofNat 32 (0xF90002C0 + dst * 1024)) := by
      rw [enc_str64 .X0 hd]; rfl
    apply wpEncEq_cons ha0 (by omega)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_cons hm2 (by omega)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_fixed (by decide)
    apply wpEncEq_cons hbl (by unfold wpBDisp; omega)
    apply wpEncEq_fixed (by decide)
    exact wpEncEq_cons hsx0 (by omega) wpEncEq_nil
  | 26 =>
    unfold lowerWpInstrAt wpRefInstrWords
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    have hl0 : encodeJitInstr (iLdr64 .X0 (.reg .X22) (slotOff src1)) =
        .ok (BitVec.ofNat 32 (0xF94002C0 + src1 * 1024)) := by
      rw [enc_ldr64 .X0 hs1]; rfl
    exact wpEncEq_cons hl0 (by omega) (wpEncEq_of_encListEqB (by decide))
  | 27 | 28 | 29 =>
    unfold lowerWpInstrAt wpRefInstrWords
    dsimp only [opKind]
    simp only [Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte]
    exact wpEncEq_nil
  | n + 30 =>
    unfold lowerWpInstrAt wpRefInstrWords
    dsimp only
    rw [opKind_ge30 (by omega)]
    simp only [show n + 30 ≠ 0 by omega, show n + 30 ≠ 1 by omega, show n + 30 ≠ 2 by omega,
      show ¬ n + 30 ≤ 16 by omega, show ¬ n + 30 ≤ 22 by omega, show n + 30 ≠ 23 by omega,
      show n + 30 ≠ 24 by omega, show n + 30 ≠ 25 by omega, show n + 30 ≠ 26 by omega, ↓reduceIte]
    exact wpEncEq_nil

/-! ## 3. Folds Over Functions & Whole-Module Byte-Stream Exactness -/

private theorem wpPcOffsetAux_le (acc : Nat) (code : List Instr0) (k : Nat) :
    wpPcOffsetAux acc code k ≤ acc + wpCodeArmLen code := by
  induction code generalizing acc k with
  | nil => cases k <;> simp [wpPcOffsetAux]
  | cons ins rest ih =>
    cases k with
    | zero => simp [wpPcOffsetAux]
    | succ k =>
      have := ih (acc + wpInstrArmLen ins) k
      simp only [wpPcOffsetAux, wpCodeArmLen]; omega

private theorem wpFnStartIdxAux_le (acc : Nat) (fns : List FlatFn0) (k : Nat) :
    wpFnStartIdxAux acc fns k ≤ acc + wpFnsArmLen fns := by
  induction fns generalizing acc k with
  | nil => cases k <;> simp [wpFnStartIdxAux]
  | cons fn rest ih =>
    cases k with
    | zero => simp [wpFnStartIdxAux]
    | succ k =>
      have := ih (acc + wpFnArmLen fn) k
      simp only [wpFnStartIdxAux, wpFnsArmLen]; omega

private theorem wpFnStartIdxAux_bound : ∀ (acc : Nat) (fns : List FlatFn0) (fnIdx : Nat)
    (fn : FlatFn0), getFn? fns fnIdx = some fn →
      wpFnStartIdxAux acc fns fnIdx + wpFnArmLen fn ≤ acc + wpFnsArmLen fns
  | _, [], _, _, h => by cases h
  | acc, f :: rest, 0, fn, h => by
    cases h; simp only [wpFnStartIdxAux, wpFnsArmLen]; omega
  | acc, f :: rest, fnIdx + 1, fn, h => by
    have h2 := wpFnStartIdxAux_bound (acc + wpFnArmLen f) rest fnIdx fn h
    simp only [wpFnStartIdxAux, wpFnsArmLen]; omega

private theorem wpJmpTarget_le (m : FlatMod0) (fnIdx cur tgtPc : Nat)
    (hcur : cur ≤ wpTotalArmInstrs m) :
    wpJmpTarget m fnIdx cur tgtPc ≤ wpTotalArmInstrs m := by
  unfold wpJmpTarget
  cases hfn : getFn? m.fns fnIdx with
  | none => exact hcur
  | some fn =>
    dsimp only
    split
    · unfold wpInstrStartIdx
      rw [hfn]; dsimp only
      have hb := wpFnStartIdxAux_bound wpEntryStubLen m.fns fnIdx fn hfn
      have hp := wpPcOffsetAux_le (wpFnStartIdx m fnIdx + wpFnPrologueLen) fn.code tgtPc
      unfold wpFnStartIdx wpFnPrologueLen at hp ⊢
      unfold wpTotalArmInstrs
      unfold wpFnArmLen wpFnPrologueLen at hb
      omega
    · exact hcur

private theorem wpCallTarget_le (m : FlatMod0) (cur tgtFn : Nat)
    (hcur : cur ≤ wpTotalArmInstrs m) :
    wpCallTarget m cur tgtFn ≤ wpTotalArmInstrs m := by
  unfold wpCallTarget
  split
  · have := wpFnStartIdxAux_le wpEntryStubLen m.fns tgtFn
    unfold wpFnStartIdx wpTotalArmInstrs; omega
  · exact hcur

private theorem wpRefTgt_le (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0)
    (hcur : cur ≤ wpTotalArmInstrs m) :
    wpRefTgt m fnIdx cur ins ≤ wpTotalArmInstrs m := by
  unfold wpRefTgt
  cases opKind ins.op with
  | jmp | jnz => exact wpJmpTarget_le m fnIdx cur ins.imm hcur
  | call => exact wpCallTarget_le m cur ins.imm hcur
  | _ => exact hcur

private theorem getFn?_mem : ∀ {fns : List FlatFn0} {k : Nat} {fn : FlatFn0},
    getFn? fns k = some fn → fn ∈ fns
  | [], _, _, h => by cases h
  | f :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: fs, k + 1, _, h => List.mem_cons_of_mem _ (getFn?_mem (fns := fs) (k := k) h)

private theorem wpEncEq_code (m : FlatMod0) (fnIdx : Nat)
    (htot : wpTotalArmInstrs m < wpMaxInstrs) :
    ∀ (cur : Nat) (code : List Instr0),
      (∀ ins ∈ code, Instr0Fits ins) →
      cur + wpCodeArmLen code ≤ wpTotalArmInstrs m →
      WpEncEq (lowerWpCodeAux m fnIdx cur code) (wpRefCodeWords m fnIdx cur code)
  | _, [], _, _ => wpEncEq_nil
  | cur, ins :: rest, hall, hbd => by
    simp only [wpCodeArmLen] at hbd
    have h0 := hall ins List.mem_cons_self
    have ht := wpRefTgt_le m fnIdx cur ins (by omega)
    exact wpEncEq_append
      (wpEncEq_instr m fnIdx cur ins h0 (by omega) (by omega))
      (wpEncEq_code m fnIdx htot (cur + wpInstrArmLen ins) rest
        (fun y hy => hall y (List.mem_cons_of_mem _ hy)) (by omega))

/-- Structural field-width predicate for `lowerWpMod` byte exactness
(implied by `ValidModBytes`). -/
@[expose] def WpFnsFit (fns : List FlatFn0) : Prop :=
  ∀ fn ∈ fns, fn.numArgs < 256 ∧ fn.numRegs < 256 ∧ ∀ ins ∈ fn.code, Instr0Fits ins

private theorem wpEncEq_fns (m : FlatMod0) (hfit : WpFnsFit m.fns)
    (htot : wpTotalArmInstrs m < wpMaxInstrs) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      (∀ k fn, getFn? fns k = some fn → getFn? m.fns (fnIdx + k) = some fn) →
      cur + wpFnsArmLen fns ≤ wpTotalArmInstrs m →
      WpEncEq (lowerWpFnsAux m fnIdx cur fns) (wpRefFnsWordsAux m fnIdx cur fns)
  | _, _, [], _, _ => wpEncEq_nil
  | fnIdx, cur, fn :: rest, hget, hbd => by
    have hf0 : getFn? m.fns fnIdx = some fn := by simpa using hget 0 fn rfl
    have hfm := hfit fn (getFn?_mem hf0)
    simp only [wpFnsArmLen, wpFnArmLen] at hbd
    have hrest := wpEncEq_fns m hfit htot (fnIdx + 1) (cur + wpFnArmLen fn) rest
      (fun k f hf => by
        rw [show fnIdx + 1 + k = fnIdx + (k + 1) by omega]
        exact hget (k + 1) f hf)
      (by unfold wpFnArmLen; omega)
    have hcode := wpEncEq_code m fnIdx htot (cur + wpFnPrologueLen) fn.code hfm.2.2 (by omega)
    have hpro := wpEncEq_prologue fn hfm.1
    unfold lowerWpFnsAux lowerWpFnAt wpRefFnsWordsAux
    rw [List.append_assoc, List.append_assoc]
    exact wpEncEq_append hpro (wpEncEq_append hcode hrest)

private theorem wpRefInstrWords_length (cur tgt : Nat) (ins : Instr0) :
    (wpRefInstrWords cur tgt ins).length = wpInstrArmLen ins := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
  | n + 30 =>
    unfold wpRefInstrWords wpInstrArmLen
    dsimp only
    rw [opKind_ge30 (by omega)]
    simp only [show n + 30 ≠ 0 by omega, show n + 30 ≠ 1 by omega, show n + 30 ≠ 2 by omega,
      show ¬ n + 30 ≤ 16 by omega, show ¬ n + 30 ≤ 22 by omega, show n + 30 ≠ 23 by omega,
      show n + 30 ≠ 24 by omega, show n + 30 ≠ 25 by omega, show n + 30 ≠ 26 by omega, ↓reduceIte]
    rfl

private theorem wpRefCodeWords_length (m : FlatMod0) (fnIdx cur : Nat) (code : List Instr0) :
    (wpRefCodeWords m fnIdx cur code).length = wpCodeArmLen code := by
  induction code generalizing cur with
  | nil => rfl
  | cons ins rest ih =>
    simp only [wpRefCodeWords, wpCodeArmLen, List.length_append, wpRefInstrWords_length, ih]

private theorem wpRefFnsWordsAux_length (m : FlatMod0) (fnIdx cur : Nat) (fns : List FlatFn0) :
    (wpRefFnsWordsAux m fnIdx cur fns).length = wpFnsArmLen fns := by
  induction fns generalizing fnIdx cur with
  | nil => rfl
  | cons fn rest ih =>
    simp only [wpRefFnsWordsAux, wpFnsArmLen, wpFnArmLen, List.length_append,
      wpRefCodeWords_length, ih, wpRefPrologueWords, List.length_cons, List.length_nil,
      wpFnPrologueLen, jitFnPrologueLen]

theorem wpRefModWords_length (m : FlatMod0) :
    (wpRefStubWords m.outLen ++ wpRefFnsWords m).length = wpTotalArmInstrs m := by
  simp only [List.length_append, wpRefStubWords, List.length_cons, List.length_nil,
    wpRefFnsWords, wpRefFnsWordsAux_length, wpTotalArmInstrs, wpEntryStubLen]

private theorem len_data (bs : ByteArray) : bs.data.toList.length = bs.size := by
  rw [Array.length_toList]; rfl

private theorem toList_loop (bs : ByteArray) :
    ∀ (n i : Nat) (r : List UInt8), bs.size - i = n →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h
    rw [ByteArray.toList.loop]
    have : ¬ i < bs.size := by omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by rw [len_data]; omega), List.append_nil]
  | succ n ih =>
    intro i r h
    rw [ByteArray.toList.loop]
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i + 1) _ (by omega)]
    have hi' : i < bs.data.toList.length := by rw [len_data]; exact hi
    have hg : bs.get! i = bs.data.toList[i] := by
      simp [ByteArray.get!, getElem!_pos bs.data i hi]
    rw [List.drop_eq_getElem_cons hi', hg]
    simp

private theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [toList_loop bs _ 0 [] rfl]
  simp

/-- **Whole-module Mode-V byte-exactness (`0` ISA semantics imports):**
for every `FlatMod0` with `headerOk m = true`, `WpFnsFit m.fns`, and
`wpTotalArmInstrs m < wpMaxInstrs`, `jitWpCompileMod m` succeeds with exact little-endian bytes
`wpWordsLE (wpRefStubWords m.outLen ++ wpRefFnsWords m)`. -/
theorem jitWpCompileMod_eq_wpRefWords {m : FlatMod0} (hh : headerOk m = true)
    (hfit : WpFnsFit m.fns) (hsz : wpTotalArmInstrs m < wpMaxInstrs) :
    ∃ img : CodeImage,
      jitWpCompileMod m = .ok img ∧
      img.text.toList.map UInt8.toNat =
        wpWordsLE (wpRefStubWords m.outLen ++ wpRefFnsWords m) ∧
      img.text.size = 4 * wpTotalArmInstrs m := by
  have heq : WpEncEq (lowerWpMod m) (wpRefStubWords m.outLen ++ wpRefFnsWords m) :=
    wpEncEq_append (wpEncEq_stub m)
      (wpEncEq_fns m hfit hsz 0 wpEntryStubLen m.fns (fun k f hf => by simpa using hf)
        (by unfold wpTotalArmInstrs; omega))
  obtain ⟨bytes, henc, hbytes⟩ := heq ByteArray.empty
  have he0 : ByteArray.empty.data.toList = [] := rfl
  rw [he0, List.map_nil, List.nil_append] at hbytes
  have hlen : bytes.size = 4 * wpTotalArmInstrs m := by
    have hl := congrArg List.length hbytes
    simp only [List.length_map, len_data, wpWordsLE_length, wpRefModWords_length] at hl
    exact hl
  refine ⟨{ arch := .aarch64, text := bytes, entries := [(jitWpEntrySym, 0)] }, ?_, ?_, hlen⟩
  · unfold jitWpCompileMod
    have hcond : (headerOk m && decide (wpTotalArmInstrs m < wpMaxInstrs)) = true := by
      simp [hh, hsz]
    rw [ite_eq_left hcond]
    change Except.bind (encodeJitInstrsAux (lowerWpMod m) ByteArray.empty) _ = _
    rw [henc]; rfl
  · rw [toList_eq]; exact hbytes

/-- When `wpTotalArmInstrs m ≥ wpMaxInstrs`, `jitWpCompileMod m` returns `.error`. -/
theorem jitWpCompileMod_error_of_ge {m : FlatMod0} (hge : wpMaxInstrs ≤ wpTotalArmInstrs m) :
    ∃ e, jitWpCompileMod m = .error e := by
  unfold jitWpCompileMod
  have hf : (headerOk m && decide (wpTotalArmInstrs m < wpMaxInstrs)) = false := by
    have : ¬ wpTotalArmInstrs m < wpMaxInstrs := by omega
    simp [this]
  rw [hf]
  exact ⟨_, rfl⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
