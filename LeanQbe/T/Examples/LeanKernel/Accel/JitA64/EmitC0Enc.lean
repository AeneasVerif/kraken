/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsEnc

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.AArch64

public section

private theorem int64_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem lor_add (k : Nat) {a b : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  have hmul : a = (a / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ha)]
  rw [hmul, ← Nat.shiftLeft_add_eq_or_of_lt hb]

syntax "lor_bound" : tactic
macro_rules
  | `(tactic| lor_bound) => `(tactic| first | omega | (apply Nat.or_lt_two_pow <;> lor_bound))

macro "lor_step" : tactic => `(tactic| first
  | (rw [lor_add 31]; rotate_left; omega; lor_bound)
  | (rw [lor_add 30]; rotate_left; omega; lor_bound)
  | (rw [lor_add 29]; rotate_left; omega; lor_bound)
  | (rw [lor_add 28]; rotate_left; omega; lor_bound)
  | (rw [lor_add 27]; rotate_left; omega; lor_bound)
  | (rw [lor_add 26]; rotate_left; omega; lor_bound)
  | (rw [lor_add 25]; rotate_left; omega; lor_bound)
  | (rw [lor_add 24]; rotate_left; omega; lor_bound)
  | (rw [lor_add 23]; rotate_left; omega; lor_bound)
  | (rw [lor_add 22]; rotate_left; omega; lor_bound)
  | (rw [lor_add 21]; rotate_left; omega; lor_bound)
  | (rw [lor_add 20]; rotate_left; omega; lor_bound)
  | (rw [lor_add 19]; rotate_left; omega; lor_bound)
  | (rw [lor_add 18]; rotate_left; omega; lor_bound)
  | (rw [lor_add 17]; rotate_left; omega; lor_bound)
  | (rw [lor_add 16]; rotate_left; omega; lor_bound)
  | (rw [lor_add 15]; rotate_left; omega; lor_bound)
  | (rw [lor_add 14]; rotate_left; omega; lor_bound)
  | (rw [lor_add 13]; rotate_left; omega; lor_bound)
  | (rw [lor_add 12]; rotate_left; omega; lor_bound)
  | (rw [lor_add 11]; rotate_left; omega; lor_bound)
  | (rw [lor_add 10]; rotate_left; omega; lor_bound)
  | (rw [lor_add 9]; rotate_left; omega; lor_bound)
  | (rw [lor_add 8]; rotate_left; omega; lor_bound)
  | (rw [lor_add 7]; rotate_left; omega; lor_bound)
  | (rw [lor_add 6]; rotate_left; omega; lor_bound)
  | (rw [lor_add 5]; rotate_left; omega; lor_bound)
  | (rw [lor_add 4]; rotate_left; omega; lor_bound)
  | (rw [lor_add 3]; rotate_left; omega; lor_bound)
  | (rw [lor_add 2]; rotate_left; omega; lor_bound)
  | (rw [lor_add 1]; rotate_left; omega; lor_bound)
  )


private theorem int64_ofInt_toInt_range {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    (Int64.ofInt z).toInt = z := by
  change (Int64.ofInt z).toBitVec.toInt = z
  rw [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem xRegCode_lt (r : XReg) : xRegCode r < 32 := by cases r <;> decide

private theorem xRegCode_X22 : xRegCode .X22 = 22 := rfl

/-- Finish `Except.ok (packWord row env) = Except.ok (BitVec.ofNat 32 n)`. -/
macro "enc_fin" : tactic => `(tactic| (
  simp [packWord, packFields, FieldEnv.fget, bcat, regSpCode, regZrCode, xRegOrSpCode,
    xRegOrZrCode, mkLdStPos, mkMovWide64, mkAddSubImm, xRegCode_X22, immShiftCode,
    ImmShift.ctorIdx]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  try simp (disch := omega) only [Nat.mod_eq_of_lt]
  try simp only [Nat.or_assoc]
  repeat lor_step
  all_goals omega))

private theorem enc_ldr64 (rt : XReg) {r : Nat} (hr : r < 256) :
    encodeJitInstr (iLdr64 rt (.reg .X22) (8 * r)) =
      .ok (BitVec.ofNat 32 (0xF94002C0 + r * 1024 + xRegCode rt)) := by
  have hrt := xRegCode_lt rt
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
  enc_fin

private theorem enc_str64 (rt : XReg) {r : Nat} (hr : r < 256) :
    encodeJitInstr (iStr64 (.reg rt) (.reg .X22) (8 * r)) =
      .ok (BitVec.ofNat 32 (0xF90002C0 + r * 1024 + xRegCode rt)) := by
  have hrt := xRegCode_lt rt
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
  enc_fin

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
  enc_fin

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
  enc_fin

private theorem enc_addImm (rd rn : XReg) {n : Nat} (hn : n < 4096) :
    encodeJitInstr (iAddImm (.reg rd) (.reg rn) n) =
      .ok (BitVec.ofNat 32 (0x91000000 + n * 1024 + xRegCode rn * 32 + xRegCode rd)) := by
  have hrd := xRegCode_lt rd
  have hrn := xRegCode_lt rn
  unfold encodeJitInstr encodeInstr iAddImm imm12 selectEncoding selectAddSubE resolveAddSubImm12
    resolveUImm evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((n : Int) < 0 || (n : Int) >= Int.ofNat 4096) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rw [show findRow ArmXmlOp.addImm RegWidth.W64 = some _ from rfl]
  simp only [show ((n : Int)).toNat = n by omega]
  enc_fin

private theorem enc_b {f t : Nat} (hf : f < jitMaxInstrs) (ht : t < jitMaxInstrs) :
    encodeJitInstr (iB (relDelta f t)) = .ok (BitVec.ofNat 32 (0x14000000 + bDisp f t)) := by
  unfold encodeJitInstr encodeInstr iB relDelta selectEncoding resolveTarget checkWordOffset
    checkSignedBits emitRow
  dsimp only
  dsimp only [jitMaxInstrs] at hf ht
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
  have hd : (BitVec.ofInt 26 ((t : Int) - (f : Int))).toNat = bDisp f t := by
    rw [BitVec.toNat_ofInt]; rfl
  rw [hd]
  have hlt : bDisp f t < 2 ^ 26 := by unfold bDisp; omega
  generalize bDisp f t = v at hlt ⊢
  enc_fin

private theorem enc_bl {f t : Nat} (hf : f < jitMaxInstrs) (ht : t < jitMaxInstrs) :
    encodeJitInstr (iBl (relDelta f t)) = .ok (BitVec.ofNat 32 (0x94000000 + bDisp f t)) := by
  unfold encodeJitInstr encodeInstr iBl relDelta selectEncoding resolveTarget checkWordOffset
    checkSignedBits emitRow
  dsimp only
  dsimp only [jitMaxInstrs] at hf ht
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
  have hd : (BitVec.ofInt 26 ((t : Int) - (f : Int))).toNat = bDisp f t := by
    rw [BitVec.toNat_ofInt]; rfl
  rw [hd]
  have hlt : bDisp f t < 2 ^ 26 := by unfold bDisp; omega
  generalize bDisp f t = v at hlt ⊢
  enc_fin

/-! ## Exact `encWord` values -/

private theorem encWord_of {i : Instr} {n : Nat} (h : encodeJitInstr i = .ok (BitVec.ofNat 32 n))
    (hn : n < 2 ^ 32) : encWord i = n := by
  simp [encWord, h, Nat.mod_eq_of_lt hn]

private theorem ew_ldr (rt : XReg) {r : Nat} (hr : r < 256) :
    encWord (iLdr64 rt (.reg .X22) (8 * r)) = 0xF94002C0 + r * 1024 + xRegCode rt :=
  encWord_of (enc_ldr64 rt hr) (by have := xRegCode_lt rt; omega)

private theorem ew_str (rt : XReg) {r : Nat} (hr : r < 256) :
    encWord (iStr64 (.reg rt) (.reg .X22) (8 * r)) = 0xF90002C0 + r * 1024 + xRegCode rt :=
  encWord_of (enc_str64 rt hr) (by have := xRegCode_lt rt; omega)

private theorem ew_movz (rd : XReg) {n : Nat} (hn : n < 65536) :
    encWord (iMovz rd n .LSL0) = 0xD2800000 + n * 32 + xRegCode rd :=
  encWord_of (enc_movz rd hn) (by have := xRegCode_lt rd; omega)

private theorem ew_movk (rd : XReg) {n : Nat} (hn : n < 65536) (sh : MovShift .W64) :
    encWord (iMovk rd n sh) = 0xF2800000 + movShiftCode sh * 2097152 + n * 32 + xRegCode rd :=
  encWord_of (enc_movk rd hn sh)
    (by have := xRegCode_lt rd; have : movShiftCode sh < 4 := (by cases sh <;> decide); omega)

private theorem ew_addImm (rd rn : XReg) {n : Nat} (hn : n < 4096) :
    encWord (iAddImm (.reg rd) (.reg rn) n) =
      0x91000000 + n * 1024 + xRegCode rn * 32 + xRegCode rd :=
  encWord_of (enc_addImm rd rn hn) (by have := xRegCode_lt rd; have := xRegCode_lt rn; omega)

private theorem ew_b {f t : Nat} (hf : f < 33554432) (ht : t < 33554432) :
    encWord (iB (relDelta f t)) = 0x14000000 + bDisp f t :=
  encWord_of (enc_b hf ht) (by have : bDisp f t < 2 ^ 26 := (by unfold bDisp; omega); omega)

private theorem ew_bl {f t : Nat} (hf : f < 33554432) (ht : t < 33554432) :
    encWord (iBl (relDelta f t)) = 0x94000000 + bDisp f t :=
  encWord_of (enc_bl hf ht) (by have : bDisp f t < 2 ^ 26 := (by unfold bDisp; omega); omega)

/-! ## Chunk lemmas -/

private theorem encWords_stub (M : FlatMod0) :
    encWords (lowerEntryStub M) = refStubWords M.outLen M.maxDepth := by
  simp (disch := omega) only [encWords, lowerEntryStub, refStubWords, List.map_cons,
    List.map_nil, ew_movz, ew_movk, List.cons.injEq]
  and_intros <;> first | rfl | decide | (simp only [xRegCode, movShiftCode, XReg.ctorIdx]; omega)

private theorem encWords_prologue (fn : FlatFn0) (ha : fn.numArgs < 256) :
    encWords (lowerFnPrologue fn) = refPrologueWords fn.numArgs fn.numRegs := by
  simp (disch := omega) only [encWords, lowerFnPrologue, refPrologueWords, List.map_cons,
    List.map_nil, ew_movz, ew_addImm, List.cons.injEq]
  and_intros <;> first | rfl | decide | (simp only [xRegCode, XReg.ctorIdx]; omega)


private theorem opKind_ge30 {op : Nat} (h : 30 ≤ op) : opKind op = .bad := by
  unfold opKind
  have h1 : ∀ k, k < 30 → Nat.ble op k = false := fun k hk =>
    Bool.eq_false_iff.mpr (fun he => by rw [Nat.ble_eq] at he; omega)
  rw [h1 2 (by omega), h1 16 (by omega), h1 19 (by omega), h1 22 (by omega),
    show op - 23 = (op - 30) + 7 by omega]
  rfl

set_option linter.unusedSimpArgs false in
private theorem encWords_instr (M : FlatMod0) (fnIdx cur : Nat) (ins : Instr0)
    (hfit : Instr0Fits ins) (hcur : cur + instrArmLen ins < 33554432)
    (htgt : refTgt M fnIdx ins < 33554432) :
    encWords (lowerInstrAt M fnIdx cur ins) = refInstrWords cur (refTgt M fnIdx ins) ins := by
  obtain ⟨op, dst, src1, src2, imm⟩ := ins
  obtain ⟨hop, hd, hs1, hs2, himm⟩ := hfit
  dsimp only at hop hd hs1 hs2 himm
  unfold u32Mod at himm
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
    simp (disch := omega) [lowerInstrAt, lowerFuelPrefix, lowerInstrBodyAt, opKind,
      refInstrWords, refFuelPrefixWords, refInstrBodyWords, refTgt, instrArmLen, instrBodyArmLen,
      jitFuelPrefixLen, encWords, refBinopWords, refMemWords, refCallWords, refCheckWords,
      lowerBinOp, aluWord, csetWord, wLdrX9, wLdrX10, wStrX9, ew_ldr, ew_str, ew_movz, ew_movk,
      ew_addImm, ew_b, ew_bl, xRegCode, XReg.ctorIdx, movShiftCode, jitTrapIdx,
      jitOofIdx] at hcur htgt
    simp (disch := omega) [lowerInstrAt, lowerFuelPrefix, lowerInstrBodyAt, opKind,
      refInstrWords, refFuelPrefixWords, refInstrBodyWords, refTgt, instrArmLen, instrBodyArmLen,
      jitFuelPrefixLen, encWords, refBinopWords, refMemWords, refCallWords, refCheckWords,
      lowerBinOp, aluWord, csetWord, wLdrX9, wLdrX10, wStrX9, ew_ldr, ew_str, ew_movz, ew_movk,
      ew_addImm, ew_b, ew_bl, xRegCode, XReg.ctorIdx, movShiftCode, jitTrapIdx, jitOofIdx,
      u32Mod, himm]
    all_goals (try and_intros) <;> first | rfl | decide | omega
  | n + 30 =>
    simp only [lowerInstrAt, lowerFuelPrefix, lowerInstrBodyAt, instrArmLen, instrBodyArmLen,
      jitFuelPrefixLen, refTgt, opKind_ge30 (by omega : 30 ≤ n + 30)] at hcur htgt ⊢
    simp (disch := omega) [lowerInstrAt, lowerFuelPrefix, lowerInstrBodyAt, refInstrWords,
      refFuelPrefixWords, refInstrBodyWords, refTgt, instrArmLen, instrBodyArmLen,
      jitFuelPrefixLen, encWords, refBinopWords, refMemWords, refCallWords, refCheckWords,
      lowerBinOp, aluWord, csetWord, wLdrX9, wLdrX10, wStrX9, ew_ldr, ew_str, ew_movz, ew_movk,
      ew_addImm, ew_b, ew_bl, xRegCode, XReg.ctorIdx, movShiftCode, jitTrapIdx,
      jitOofIdx] at hcur htgt
    simp (disch := omega) [lowerInstrAt, lowerFuelPrefix, lowerInstrBodyAt, opKind,
      refInstrWords, refFuelPrefixWords, refInstrBodyWords, refTgt, instrArmLen, instrBodyArmLen,
      jitFuelPrefixLen, encWords, refBinopWords, refMemWords, refCallWords, refCheckWords,
      lowerBinOp, aluWord, csetWord, wLdrX9, wLdrX10, wStrX9, ew_ldr, ew_str, ew_movz, ew_movk,
      ew_addImm, ew_b, ew_bl, xRegCode, XReg.ctorIdx, movShiftCode, jitTrapIdx, jitOofIdx,
      u32Mod, himm]
    all_goals (try and_intros) <;> first | rfl | decide | omega


/-! ## Folds -/

private theorem pcOffsetAux_le (acc : Nat) (code : List Instr0) (k : Nat) :
    pcOffsetAux acc code k ≤ acc + codeArmLen code := by
  induction code generalizing acc k with
  | nil => cases k <;> simp [pcOffsetAux]
  | cons ins rest ih =>
    cases k with
    | zero => simp [pcOffsetAux]
    | succ k => have := ih (acc + instrArmLen ins) k; simp only [pcOffsetAux, codeArmLen]; omega

private theorem fnStartIdxAux_le (acc : Nat) (fns : List FlatFn0) (k : Nat) :
    fnStartIdxAux acc fns k ≤ acc + fnsArmLen fns := by
  induction fns generalizing acc k with
  | nil => cases k <;> simp [fnStartIdxAux]
  | cons fn rest ih =>
    cases k with
    | zero => simp [fnStartIdxAux]
    | succ k => have := ih (acc + fnArmLen fn) k; simp only [fnStartIdxAux, fnsArmLen]; omega

private theorem refTgt_le {M : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? M.fns fnIdx = some fn) (ins : Instr0) :
    refTgt M fnIdx ins ≤ totalArmInstrs M := by
  have hb := fnStartIdx_bound hf
  unfold refTgt
  split
  · simp only [instrStartIdx, hf]
    have := pcOffsetAux_le (fnStartIdx M fnIdx + jitFnPrologueLen) fn.code ins.imm
    unfold fnArmLen at hb; omega
  · simp only [instrStartIdx, hf]
    have := pcOffsetAux_le (fnStartIdx M fnIdx + jitFnPrologueLen) fn.code ins.imm
    unfold fnArmLen at hb; omega
  · have := fnStartIdxAux_le jitEntryStubLen M.fns ins.imm
    unfold fnStartIdx totalArmInstrs; omega
  · omega

private theorem getFn?_mem : ∀ {fns : List FlatFn0} {k : Nat} {fn : FlatFn0},
    getFn? fns k = some fn → fn ∈ fns
  | [], _, _, h => by cases h
  | f :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: fs, k + 1, _, h => List.mem_cons_of_mem _ (getFn?_mem (fns := fs) (k := k) h)

private theorem encWords_code (M : FlatMod0) (fnIdx : Nat)
    (htot : totalArmInstrs M < 33554432) :
    ∀ (cur : Nat) (code : List Instr0),
      (∀ ins ∈ code, Instr0Fits ins ∧ refTgt M fnIdx ins ≤ totalArmInstrs M) →
      cur + codeArmLen code ≤ totalArmInstrs M →
      encWords (lowerCodeAux M fnIdx cur code) = refCodeWords M fnIdx cur code
  | _, [], _, _ => rfl
  | cur, ins :: rest, hall, hbd => by
    simp only [codeArmLen] at hbd
    have h0 := hall ins List.mem_cons_self
    simp only [lowerCodeAux, refCodeWords, encWords, List.map_append] at *
    rw [show List.map encWord (lowerInstrAt M fnIdx cur ins) = encWords _ from rfl,
      encWords_instr M fnIdx cur ins h0.1 (by omega) (by omega),
      show List.map encWord (lowerCodeAux M fnIdx (cur + instrArmLen ins) rest) = encWords _
        from rfl,
      encWords_code M fnIdx htot (cur + instrArmLen ins) rest
        (fun y hy => hall y (List.mem_cons_of_mem _ hy)) (by omega)]

private theorem encWords_fns (M : FlatMod0) (hfits : ModFits M)
    (htot : totalArmInstrs M < 33554432) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      (∀ k fn, getFn? fns k = some fn → getFn? M.fns (fnIdx + k) = some fn) →
      cur + fnsArmLen fns ≤ totalArmInstrs M →
      encWords (lowerFnsAux M fnIdx cur fns) = refFnsWordsAux M fnIdx cur fns
  | _, _, [], _, _ => rfl
  | fnIdx, cur, fn :: rest, hget, hbd => by
    have hf0 : getFn? M.fns fnIdx = some fn := by simpa using hget 0 fn rfl
    have hfm := hfits.2.2.2.2 fn (getFn?_mem hf0)
    simp only [fnsArmLen, fnArmLen] at hbd
    have hrest := encWords_fns M hfits htot (fnIdx + 1) (cur + fnArmLen fn) rest
      (fun k f hf => by
        rw [show fnIdx + 1 + k = fnIdx + (k + 1) by omega]
        exact hget (k + 1) f hf)
      (by unfold fnArmLen; omega)
    have hcode := encWords_code M fnIdx htot (cur + jitFnPrologueLen) fn.code
      (fun ins hi => ⟨hfm.2.2 ins hi, refTgt_le hf0 ins⟩) (by omega)
    have hpro := encWords_prologue fn hfm.1
    simp only [lowerFnsAux, lowerFnAt, refFnsWordsAux, encWords, List.map_append] at *
    rw [hpro, hcode, hrest]

theorem encWords_lowerMod {M : FlatMod0} (hM : JitModOk M) (hsz : totalArmInstrs M < jitMaxInstrs) :
    encWords (lowerMod M) = refStubWords M.outLen M.maxDepth ++ refFnsWords M := by
  have hf := encWords_fns M hM.2 hsz 0 jitEntryStubLen M.fns (fun k f hf => by simpa using hf)
    (by unfold totalArmInstrs; omega)
  have hs := encWords_stub M
  simp only [lowerMod, refFnsWords, encWords, List.map_append] at *
  rw [hs, hf]


/-! ## Byte emission -/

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

private theorem push_data (ba : ByteArray) (b : UInt8) :
    (ba.push b).data.toList = ba.data.toList ++ [b] := by
  cases ba; dsimp only [ByteArray.push]; exact Array.toList_push

private theorem pushU32LE_bytes (bs : ByteArray) (w : BitVec 32) :
    (pushU32LE bs w).data.toList.map UInt8.toNat =
      bs.data.toList.map UInt8.toNat ++ wordLE w.toNat := by
  have hand : ∀ x : Nat, (x &&& 0xff) % 256 = x % 256 := fun x => by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp
  simp only [pushU32LE, push_data, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, wordLE, UInt8.toNat_ofNat', hand, Nat.shiftRight_eq_div_pow]
  simp

private theorem encodeJitInstrsAux_bytes :
    ∀ (L : List Instr) (buf out : ByteArray), encodeJitInstrsAux L buf = .ok out →
      out.data.toList.map UInt8.toNat = buf.data.toList.map UInt8.toNat ++ wordsLE (encWords L)
  | [], buf, out, h => by
    injection h with h; subst h; simp [encWords, wordsLE]
  | x :: rest, buf, out, h => by
    change Except.bind (encodeJitInstr x) _ = .ok out at h
    cases hx : encodeJitInstr x with
    | error _ => rw [hx] at h; cases h
    | ok w =>
      rw [hx] at h; dsimp only [Except.bind] at h
      rw [encodeJitInstrsAux_bytes rest _ out h, pushU32LE_bytes]
      simp [encWords, wordsLE, encWord, hx]

private theorem wordsLE_length (L : List Nat) : (wordsLE L).length = 4 * L.length := by
  induction L with
  | nil => rfl
  | cons w ws ih => simp [wordsLE, wordLE, ih]; omega

theorem jitCompileMod_ok_text {p : FlatMod0} {img : CodeImage} (h : jitCompileMod p = .ok img) :
    img.text.toList.map UInt8.toNat = wordsLE (encWords (lowerMod (sfiWrap p))) ∧
    img.text.size = 4 * totalArmInstrs (sfiWrap p) ∧
    totalArmInstrs (sfiWrap p) < jitMaxInstrs := by
  unfold jitCompileMod at h
  dsimp only at h
  split at h
  · rename_i hlt
    change Except.bind (encodeJitInstrs (lowerMod (sfiWrap p))) _ = .ok img at h
    cases he : encodeJitInstrs (lowerMod (sfiWrap p)) with
    | error _ => rw [he] at h; cases h
    | ok bytes =>
      rw [he] at h; dsimp only [Except.bind] at h
      injection h with himg; subst himg
      have hb := encodeJitInstrsAux_bytes _ _ _ he
      have he0 : ByteArray.empty.data.toList = [] := rfl
      rw [he0, List.map_nil, List.nil_append] at hb
      have hb' : bytes.data.toList.map UInt8.toNat = wordsLE (encWords (lowerMod (sfiWrap p))) := by
        exact hb
      refine ⟨by rw [toList_eq]; exact hb', ?_, hlt⟩
      have hl := congrArg List.length hb'
      simp only [List.length_map, wordsLE_length, encWords, lowerMod_length, len_data] at hl
      exact hl
  · cases h

theorem jitCompileMod_isOk_iff (p : FlatMod0) :
    (∃ img, jitCompileMod p = .ok img) ↔ totalArmInstrs (sfiWrap p) < jitMaxInstrs := by
  constructor
  · rintro ⟨img, h⟩; exact (jitCompileMod_ok_text h).2.2
  · intro h; obtain ⟨img, hi, _⟩ := jitCompileMod_ok p h; exact ⟨img, hi⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
