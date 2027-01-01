/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Lower
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0ProofsDriver
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.MemLemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Byte-for-Byte Bridge to `JitWpX64.Lower` & `NativeProc` (`JitWpX64.EmitC0Bridge`)

Zero `Arm64` imports, `<= std3`:
1. Exact layout-length and `List UInt8` byte-for-byte equivalence between
   `wpSpecLowerModBytes m` and `JitX64.encodeJitInstrs (lowerWpMod m)` for EVERY `headerOk m = true`
   fitting `< wpMaxBytes` (NO `ModuleOk` / `SfiWrap` required!).
2. Exact `jitWpCompileMod m = .ok img` bridge (`img.text.toList = wpSpecLowerModBytes m`,
   `img.text.size = wpTotalX64Bytes m`) and direct Stage-T2 lift to `JitWp.JitWpEmitMetaRelOf
   jitWpCompileMod` (`JitWpEmitMetaRel`, `JitWpEmitWorkRel`).
3. Closed `jitWpX64EmitUnit : QbeUnit`, `jitWpX64EmitMod_noStackAlloc`, Stage-T2 6-arg C ABI
   `jitWpX64EmitAbi` / `jitWpX64EmitDom` / `jitWpX64EmitPost`, `jitWpX64Emit_callSpec`, and
   `jitWpX64EmitProc : NativeProc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64.AsmV2 LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitX64
open Kraken.X64

public section

/-! ## 1. Exact Layout-Length Agreement with `JitWpX64.Lower` -/

public theorem wpSlotDispBytesSpec_eq (r : Nat) :
    wpSlotDispBytesSpec r = JitCommon.slotDispBytes r := rfl

public theorem wpSlotDispBytesSpec_eq_x64 (r : Nat) :
    wpSlotDispBytesSpec r = JitX64.slotDispBytes r := rfl

public theorem wpBinOpBytesSpec_eq (ins : Instr0) :
    wpBinOpBytesSpec ins = JitX64.binOpX64Bytes ins := rfl

public theorem wpInstrBytesSpec_eq (ins : Instr0) :
    wpInstrBytesSpec ins = wpInstrX64Bytes ins := by
  cases hk : opKind ins.op <;>
    simp [wpInstrBytesSpec, wpInstrX64Bytes, hk, wpSlotDispBytesSpec_eq, wpBinOpBytesSpec_eq]

public theorem wpFnPrologueBytesSpec_eq (fn : FlatFn0) :
    wpFnPrologueBytesSpec fn = wpFnPrologueBytes fn := rfl

public theorem wpCodeBytesSpec_eq : ∀ (code : List Instr0),
    wpCodeBytesSpec code = wpCodeX64Bytes code
  | [] => rfl
  | ins :: rest => by
    simp [wpCodeBytesSpec, wpCodeX64Bytes, wpInstrBytesSpec_eq, wpCodeBytesSpec_eq rest]

public theorem wpFnBytesSpec_eq (fn : FlatFn0) :
    wpFnBytesSpec fn = wpFnX64Bytes fn := by
  simp [wpFnBytesSpec, wpFnX64Bytes, wpFnPrologueBytesSpec_eq, wpCodeBytesSpec_eq]

public theorem wpFnsBytesSpec_eq : ∀ (fns : List FlatFn0),
    wpFnsBytesSpec fns = wpFnsX64Bytes fns
  | [] => rfl
  | fn :: rest => by
    simp [wpFnsBytesSpec, wpFnsX64Bytes, wpFnBytesSpec_eq, wpFnsBytesSpec_eq rest]

public theorem wpFnStartOffAuxSpec_eq (acc : Nat) (fns : List FlatFn0) (fi : Nat) :
    wpFnStartOffAuxSpec acc fns fi = wpFnStartOffAux acc fns fi := by
  induction fns generalizing acc fi with
  | nil => cases fi <;> rfl
  | cons fn rest ih =>
    cases fi with
    | zero => rfl
    | succ k =>
      simp only [wpFnStartOffAuxSpec, wpFnStartOffAux, wpFnBytesSpec_eq]
      exact ih (acc + wpFnX64Bytes fn) k

public theorem wpFnStartOffSpec_eq (m : FlatMod0) (fi : Nat) :
    wpFnStartOffSpec m fi = wpFnStartOff m fi :=
  wpFnStartOffAuxSpec_eq wpEntryStubBytes m.fns fi

public theorem wpPcOffsetAuxSpec_eq (acc : Nat) (code : List Instr0) (pc : Nat) :
    wpPcOffsetAuxSpec acc code pc = wpPcOffsetAux acc code pc := by
  induction code generalizing acc pc with
  | nil => cases pc <;> rfl
  | cons ins rest ih =>
    cases pc with
    | zero => rfl
    | succ k =>
      simp only [wpPcOffsetAuxSpec, wpPcOffsetAux, wpInstrBytesSpec_eq]
      exact ih (acc + wpInstrX64Bytes ins) k

public theorem wpInstrStartOffSpec_eq (m : FlatMod0) (fi pc : Nat) :
    wpInstrStartOffSpec m fi pc = wpInstrStartOff m fi pc := by
  unfold wpInstrStartOffSpec wpInstrStartOff
  cases hfn : getFn? m.fns fi with
  | none => exact wpFnStartOffSpec_eq m fi
  | some fn =>
    dsimp only
    rw [wpFnStartOffSpec_eq, wpFnPrologueBytesSpec_eq]
    exact wpPcOffsetAuxSpec_eq _ fn.code pc

public theorem wpTotalBytesSpec_eq (m : FlatMod0) :
    wpTotalBytesSpec m = wpTotalX64Bytes m := by
  simp [wpTotalBytesSpec, wpTotalX64Bytes, wpEntryStubBytesSpec, wpEntryStubBytes,
    wpFnsBytesSpec_eq]

public theorem wpJmpTargetSpec_eq (m : FlatMod0) (fnIdx cur tgtPc : Nat) :
    wpJmpTargetSpec m fnIdx cur tgtPc = wpJmpTarget m fnIdx cur tgtPc := by
  unfold wpJmpTargetSpec wpJmpTarget
  cases getFn? m.fns fnIdx with
  | none => rfl
  | some fn => simp [wpInstrStartOffSpec_eq]

public theorem wpCallTargetSpec_eq (m : FlatMod0) (cur tgtFn : Nat) :
    wpCallTargetSpec m cur tgtFn = wpCallTarget m cur tgtFn := by
  unfold wpCallTargetSpec wpCallTarget
  simp [wpFnStartOffSpec_eq]

/-! ## 2. Compositional `wpEncodeJitList` Helpers -/

def wpEncodeJitList (curOff : Nat) : List JitInstr → Except String (List UInt8)
  | [] => .ok []
  | ji :: rest => do
    let bs ← encodeJitInstr curOff ji
    let restBs ← wpEncodeJitList (curOff + bs.length) rest
    pure (bs ++ restBs)

private theorem data_toList_pushBytes_wp (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).data.toList = buf.data.toList ++ bs := by
  induction bs generalizing buf with
  | nil => simp [pushBytes]
  | cons b rest ih =>
    simp only [pushBytes, List.foldl_cons] at ih ⊢
    rw [ih (buf.push b)]
    have hpush : (buf.push b).data.toList = buf.data.toList ++ [b] := by
      simp [ByteArray.push, Array.push]
    rw [hpush, List.append_assoc, List.cons_append, List.nil_append]

private theorem encodeJitInstrsAux_iff_wpEncodeJitList :
    ∀ (xs : List JitInstr) (curOff : Nat) (buf out : ByteArray),
      encodeJitInstrsAux curOff xs buf = .ok out ↔
      ∃ tailBs, wpEncodeJitList curOff xs = .ok tailBs ∧ out = pushBytes buf tailBs
  | [], curOff, buf, out => by
    constructor
    · intro h
      simp only [encodeJitInstrsAux, Except.ok.injEq] at h
      exact ⟨[], rfl, by simp [pushBytes, h]⟩
    · rintro ⟨tailBs, h1, h2⟩
      simp only [wpEncodeJitList, Except.ok.injEq] at h1
      subst h1; simp [encodeJitInstrsAux, pushBytes, h2]
  | ji :: rest, curOff, buf, out => by
    constructor
    · intro h
      unfold encodeJitInstrsAux at h; dsimp only [bind, Except.bind] at h
      cases he : encodeJitInstr curOff ji with
      | error _ => rw [he] at h; cases h
      | ok bs =>
        rw [he] at h; dsimp only at h
        obtain ⟨tailBs, ht, hout⟩ :=
          (encodeJitInstrsAux_iff_wpEncodeJitList rest (curOff + bs.length)
            (pushBytes buf bs) out).mp h
        refine ⟨bs ++ tailBs, ?_, ?_⟩
        · simp only [wpEncodeJitList, bind, Except.bind, pure, Except.pure, he, ht]
        · rw [hout]; simp only [pushBytes, List.foldl_append]
    · rintro ⟨tailBs, h1, h2⟩
      unfold wpEncodeJitList at h1; dsimp only [bind, Except.bind, pure, Except.pure] at h1
      cases he : encodeJitInstr curOff ji with
      | error _ => rw [he] at h1; cases h1
      | ok bs =>
        rw [he] at h1; dsimp only at h1
        cases hr : wpEncodeJitList (curOff + bs.length) rest with
        | error _ => rw [hr] at h1; cases h1
        | ok restBs =>
          rw [hr] at h1; dsimp only at h1; simp only [Except.ok.injEq] at h1; subst h1
          unfold encodeJitInstrsAux; dsimp only [bind, Except.bind]; rw [he]
          exact (encodeJitInstrsAux_iff_wpEncodeJitList rest (curOff + bs.length)
            (pushBytes buf bs) out).mpr
              ⟨restBs, hr, by rw [h2]; simp [pushBytes, List.foldl_append]⟩

public theorem encodeJitInstrs_iff_wpEncodeJitList (xs : List JitInstr) (out : ByteArray) :
    encodeJitInstrs xs = .ok out ↔
    ∃ tailBs, wpEncodeJitList 0 xs = .ok tailBs ∧ out.data.toList = tailBs := by
  constructor
  · intro h
    obtain ⟨tailBs, he, rfl⟩ :=
      (encodeJitInstrsAux_iff_wpEncodeJitList xs 0 ByteArray.empty out).mp h
    exact ⟨tailBs, he, by simp [data_toList_pushBytes_wp]⟩
  · rintro ⟨tailBs, he, hdata⟩
    refine (encodeJitInstrsAux_iff_wpEncodeJitList xs 0 ByteArray.empty out).mpr ⟨tailBs, he, ?_⟩
    apply ByteArray.ext; apply Array.ext'
    simpa [data_toList_pushBytes_wp] using hdata

private theorem wpEncodeJitList_step {curOff : Nat} {ji : JitInstr}
    {rest : List JitInstr} {bs restBs : List UInt8}
    (h1 : encodeJitInstr curOff ji = .ok bs)
    (h2 : wpEncodeJitList (curOff + bs.length) rest = .ok restBs) :
    wpEncodeJitList curOff (ji :: rest) = .ok (bs ++ restBs) := by
  simp only [wpEncodeJitList, bind, Except.bind, pure, Except.pure, h1, h2]

private theorem wpEncodeJitList_append :
    ∀ (xs ys : List JitInstr) (curOff : Nat) (bs1 bs2 : List UInt8),
      wpEncodeJitList curOff xs = .ok bs1 →
      wpEncodeJitList (curOff + bs1.length) ys = .ok bs2 →
      wpEncodeJitList curOff (xs ++ ys) = .ok (bs1 ++ bs2)
  | [], ys, curOff, bs1, bs2, h1, h2 => by
    simp only [wpEncodeJitList, Except.ok.injEq] at h1; subst h1; simpa using h2
  | x :: xs, ys, curOff, bs1, bs2, h1, h2 => by
    unfold wpEncodeJitList at h1; dsimp only [bind, Except.bind, pure, Except.pure] at h1
    cases hx : encodeJitInstr curOff x with
    | error _ => rw [hx] at h1; cases h1
    | ok bx =>
      rw [hx] at h1; dsimp only at h1
      cases hr : wpEncodeJitList (curOff + bx.length) xs with
      | error _ => rw [hr] at h1; cases h1
      | ok rx =>
        rw [hr] at h1; dsimp only at h1; simp only [Except.ok.injEq] at h1; subst h1
        have h2' : wpEncodeJitList (curOff + bx.length + rx.length) ys = .ok bs2 := by
          simpa [List.length_append, Nat.add_assoc] using h2
        have happ := wpEncodeJitList_append xs ys (curOff + bx.length) rx bs2 hr h2'
        rw [List.cons_append, List.append_assoc]
        exact wpEncodeJitList_step hx happ

/-! ## 3. Per-Instruction Encoding Bridge (`Amd64.AsmV2`) -/

private theorem wpU32LE_eq (bv : BitVec 32) :
    Amd64.AsmV2.u32LE bv = wpU64LeBytes bv.toNat 4 := by
  simp only [Amd64.AsmV2.u32LE, wpU64LeBytes]
  have b0 : UInt8.ofNat (bv.toNat &&& 255) = UInt8.ofNat (bv.toNat % 256) := by
    congr 1; exact Nat.and_two_pow_sub_one_eq_mod bv.toNat 8
  have b1 : UInt8.ofNat (bv.toNat >>> 8 &&& 255) = UInt8.ofNat (bv.toNat / 256 % 256) := by
    congr 1; rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow]
  have b2 : UInt8.ofNat (bv.toNat >>> 16 &&& 255) = UInt8.ofNat (bv.toNat / 256 / 256 % 256) := by
    congr 1; rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow]
    congr 1; rw [Nat.div_div_eq_div_mul]
  have b3 : UInt8.ofNat (bv.toNat >>> 24 &&& 255) =
      UInt8.ofNat (bv.toNat / 256 / 256 / 256 % 256) := by
    congr 1; rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow]
    congr 1; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  simp only [b0, b1, b2, b3]

private theorem wpEncodeImm_bitVec32 (bv : BitVec 32) :
    Amd64.AsmV2.encodeImm (Amd64.AsmV2.Imm.u32 bv) = wpU64LeBytes bv.toNat 4 :=
  wpU32LE_eq bv

private theorem wp_int64_ofNat_toInt_small {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem wp_int64_ofInt_toInt_small {v : Int} (hlo : -(2 ^ 63 : Int) ≤ v)
    (hhi : v < 2 ^ 63) : (Int64.ofInt v).toInt = v := by
  change (Int64.ofInt v).toBitVec.toInt = v
  rw [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem wp_checkSignedBits_32_ok {v : Int} (name : String)
    (hlo : -(2 ^ 31 : Int) ≤ v) (hhi : v < 2 ^ 31) :
    checkSignedBits name 32 v = .ok (BitVec.ofInt 32 v) := by
  unfold checkSignedBits
  have h1 : (-(Int.ofNat (1 <<< (32 - 1))) : Int) = -(2 ^ 31 : Int) := by decide
  have h2 : (Int.ofNat ((1 <<< (32 - 1)) - 1) : Int) = 2 ^ 31 - 1 := by decide
  rw [h1, h2]
  have hf1 : decide (v < -(2 ^ 31 : Int)) = false := decide_eq_false (by omega)
  have hf2 : decide (v > 2 ^ 31 - 1) = false := decide_eq_false (by omega)
  simp only [hf1, hf2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem wp_resolveDisp_r15_bytes (r : Nat) :
    ∃ d : Disp,
      resolveDisp .r15 (.int64 (Int64.ofNat (JitCommon.slotOff r))) = .ok d ∧
      dispMod d = BitVec.ofNat 2 (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 2) ∧
      dispBytes d = wpU64LeBytes (8 * (r % 256))
        (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 4) := by
  let k : Nat := r % 256
  have hkLt : k < 256 := Nat.mod_lt _ (by decide)
  have htoInt : (Int64.ofNat (JitCommon.slotOff r)).toInt = (8 * (k : Int)) := by
    change (Int64.ofNat (8 * k)).toInt = _
    rw [wp_int64_ofNat_toInt_small (by omega)]; omega
  unfold resolveDisp; dsimp only [evalConstInt, bind, Except.bind]
  rw [htoInt, wp_checkSignedBits_32_ok "disp32" (by omega) (by omega)]
  by_cases h0 : k = 0
  · have hd0 : (BitVec.ofInt 32 (8 * (k : Int)) == 0#32) = true := by rw [h0]; decide
    have hk0 : (r % 256 == 0) = true := beq_iff_eq.mpr h0
    simp only [hd0, hk0, ↓reduceIte]; exact ⟨.none, rfl, rfl, rfl⟩
  · have hne0 : BitVec.ofInt 32 (8 * (k : Int)) ≠ 0#32 := by
      intro h; have hn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofInt] at hn
      change ((8 * (k : Int) % (2 ^ 32 : Int)).toNat) = 0 at hn
      have : (8 * (k : Int) % (2 ^ 32 : Int)).toNat = 8 * k := by omega
      omega
    have hdF : (BitVec.ofInt 32 (8 * (k : Int)) == 0#32) = false := beq_false_of_ne hne0
    have hkF : (r % 256 == 0) = false := beq_false_of_ne h0
    simp only [hdF, hkF, Bool.false_eq_true, ↓reduceIte]
    by_cases h15 : k ≤ 15
    · have hc1 : decide (-128 ≤ 8 * (k : Int)) = true := decide_eq_true (by omega)
      have hc2 : decide (8 * (k : Int) ≤ 127) = true := decide_eq_true (by omega)
      have hk15 : r % 256 ≤ 15 := h15
      simp only [hc1, hc2, Bool.and_self, hk15, ↓reduceIte]
      have hdisp8 : u8 (BitVec.ofInt 8 (8 * (k : Int))) = UInt8.ofNat (8 * k % 256) := by
        have hbv : BitVec.ofInt 8 (8 * (k : Int)) = BitVec.ofNat 8 (8 * k % 256) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega
        rw [u8, hbv]; simp [UInt8.ofNat]
      refine ⟨.disp8 (BitVec.ofInt 8 (8 * (k : Int))), rfl, rfl, ?_⟩
      simp only [dispBytes, hdisp8, wpU64LeBytes]; rfl
    · have hc2 : decide (8 * (k : Int) ≤ 127) = false := decide_eq_false (by omega)
      have hk15 : ¬ r % 256 ≤ 15 := h15
      simp only [hc2, Bool.and_false, Bool.false_eq_true, hk15, ↓reduceIte]
      refine ⟨.disp32 (BitVec.ofInt 32 (8 * (k : Int))), rfl, rfl, ?_⟩
      simp only [dispBytes, wpU32LE_eq]; congr 1
      rw [BitVec.toNat_ofInt]; change (8 * (k : Int) % (2 ^ 32 : Int)).toNat = 8 * k; omega

private theorem wpSpecRel32_eq_ofInt32 (fromOff len toOff : Nat)
    (hlo : -(2 ^ 31 : Int) ≤ (toOff : Int) - ((fromOff + len : Nat) : Int))
    (hhi : (toOff : Int) - ((fromOff + len : Nat) : Int) < 2 ^ 31) :
    wpU64LeBytes (BitVec.ofInt 32 ((toOff : Int) - ((fromOff + len : Nat) : Int))).toNat 4 =
      wpSpecRel32 fromOff len toOff := by
  have h : (BitVec.ofInt 32 ((toOff : Int) - ((fromOff + len : Nat) : Int))).toNat =
      (BitVec.ofNat 64 toOff - BitVec.ofNat 64 (fromOff + len)).toNat % u32Mod := by
    rw [BitVec.toNat_ofInt, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    dsimp only [u32Mod]
    by_cases hle : fromOff + len ≤ toOff
    · have hm1 : (((toOff : Int) - ((fromOff + len : Nat) : Int)) % (2 ^ 32 : Int)).toNat =
          toOff - (fromOff + len) := by omega
      have hm2 : (2 ^ 64 - (fromOff + len) % 2 ^ 64 + toOff % 2 ^ 64) % 2 ^ 64 % 2 ^ 32 =
          toOff - (fromOff + len) := by omega
      change (((toOff : Int) - ((fromOff + len : Nat) : Int)) % (2 ^ 32 : Int)).toNat = _
      rw [hm1, hm2]
    · have hm1 : (((toOff : Int) - ((fromOff + len : Nat) : Int)) % (2 ^ 32 : Int)).toNat =
          2 ^ 32 - (fromOff + len - toOff) := by omega
      have hm2 : (2 ^ 64 - (fromOff + len) % 2 ^ 64 + toOff % 2 ^ 64) % 2 ^ 64 % 2 ^ 32 =
          2 ^ 32 - (fromOff + len - toOff) := by omega
      change (((toOff : Int) - ((fromOff + len : Nat) : Int)) % (2 ^ 32 : Int)).toNat = _
      rw [hm1, hm2]
  unfold wpSpecRel32; rw [h, wpU64LeBytes_mod_u32]

private theorem wp_encode_iJmpRel_eq {curOff fromOff toOff : Nat}
    (hf : fromOff + 5 ≤ wpMaxBytes) (ht : toOff ≤ wpMaxBytes) :
    encodeJitInstr curOff (iJmpRel fromOff toOff) = .ok (0xE9 :: wpSpecRel32 fromOff 5 toOff) := by
  have hget : (#[].getD 0 false) = false := rfl
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iJmpRel rawInstr
  dsimp only [isRelBranchInstr, extractRelLabel?, evalConstInt, Except.map,
    LeanQbe.T.Asm.RelaxChoices.allRel32, LeanQbe.T.Asm.RelaxChoices.isShortBranch,
    resolveBranchPacket, bind, Except.bind, pure, Except.pure]
  have hto : (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))).toInt =
      (toOff : Int) - ((fromOff + 5 : Nat) : Int) :=
    wp_int64_ofInt_toInt_small (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
      (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
  simp only [hget, Bool.false_eq_true, ↓reduceIte]
  rw [hto, wp_checkSignedBits_32_ok "near branch"
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [wpEncodeImm_bitVec32, wpSpecRel32_eq_ofInt32 fromOff 5 toOff
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  rfl

private theorem wp_encode_iCallRel_eq {curOff fromOff toOff : Nat}
    (hf : fromOff + 5 ≤ wpMaxBytes) (ht : toOff ≤ wpMaxBytes) :
    encodeJitInstr curOff (iCallRel fromOff toOff) = .ok (0xE8 :: wpSpecRel32 fromOff 5 toOff) := by
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iCallRel rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, extractRelLabel?, evalConstInt, Except.map,
    bind, Except.bind]
  have hto : (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))).toInt =
      (toOff : Int) - ((fromOff + 5 : Nat) : Int) :=
    wp_int64_ofInt_toInt_small (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
      (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
  rw [hto, wp_checkSignedBits_32_ok "call rel32"
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [wpEncodeImm_bitVec32, wpSpecRel32_eq_ofInt32 fromOff 5 toOff
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  rfl

private theorem wp_encode_iJccRel_z_eq {curOff toOff : Nat}
    (hc : curOff + 6 ≤ wpMaxBytes) (ht : toOff ≤ wpMaxBytes) :
    encodeJitInstr curOff (iJccRel .z toOff) =
      .ok ([0x0F, 0x84] ++ wpSpecRel32 curOff 6 toOff) := by
  have hem : ("L".isEmpty) = false := rfl
  have hget : (#[].getD 0 false) = false := rfl
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken jitInstrLookup iJccRel
  dsimp only [isRelBranchInstr, LeanQbe.T.Asm.RelaxChoices.allRel32,
    LeanQbe.T.Asm.RelaxChoices.isShortBranch, resolveBranchPacket,
    bind, Except.bind, pure, Except.pure]
  simp only [hem, hget, Bool.false_eq_true, ↓reduceIte]
  rw [wp_checkSignedBits_32_ok "near branch"
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [wpEncodeImm_bitVec32, wpSpecRel32_eq_ofInt32 curOff 6 toOff
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  rfl

private theorem wp_encode_iJccRel_nz_eq {curOff toOff : Nat}
    (hc : curOff + 6 ≤ wpMaxBytes) (ht : toOff ≤ wpMaxBytes) :
    encodeJitInstr curOff (iJccRel .nz toOff) =
      .ok ([0x0F, 0x85] ++ wpSpecRel32 curOff 6 toOff) := by
  have hem : ("L".isEmpty) = false := rfl
  have hget : (#[].getD 0 false) = false := rfl
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken jitInstrLookup iJccRel
  dsimp only [isRelBranchInstr, LeanQbe.T.Asm.RelaxChoices.allRel32,
    LeanQbe.T.Asm.RelaxChoices.isShortBranch, resolveBranchPacket,
    bind, Except.bind, pure, Except.pure]
  simp only [hem, hget, Bool.false_eq_true, ↓reduceIte]
  rw [wp_checkSignedBits_32_ok "near branch"
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [wpEncodeImm_bitVec32, wpSpecRel32_eq_ofInt32 curOff 6 toOff
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)
    (by dsimp only [wpMaxBytes, jitMaxBytes] at *; omega)]
  rfl

private theorem wpSpecR15Op_eq_packet (ic : String) (opc reg3 : Nat) (hopc : opc < 256)
    (hreg : reg3 < 8) (d : Disp) (r : Nat)
    (hm : dispMod d = BitVec.ofNat 2 (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 2))
    (hb : dispBytes d = wpU64LeBytes (8 * (r % 256))
      (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 4)) :
    encodePacket
      { iclass := ic, spine := .legacy false false (some (true, false, false, true)),
        opcodes := [UInt8.ofNat opc],
        modrm? := some (BitVec.ofNat 3 reg3, .mem (.baseDisp .r15 d)) } =
      wpSpecR15Op opc reg3 r := by
  have hr1 : (Reg64.r15 == Reg64.rsp) = false := rfl
  have hr2 : (Reg64.r15 == Reg64.r12) = false := rfl
  simp only [encodePacket, encodeSpine, mkRexByte, encodeRm, encodeMemAddr,
    Amd64.AsmV2.encodeImm, mkModRM, hm, hb, wpSpecR15Op, hr1, hr2, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  have hMod : (opc % 256) = opc := Nat.mod_eq_of_lt hopc
  have hReg : (reg3 % 8) = reg3 := Nat.mod_eq_of_lt hreg
  simp only [hMod, hReg,
    show UInt8.ofNat (0x40 + 8 + 0 + 0 + 1) = UInt8.ofNat 0x49 from rfl,
    List.append_nil, List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
  have hlo15 : (regLo3 Reg64.r15).toNat = 7 := rfl
  by_cases h0 : r % 256 = 0
  · simp only [h0, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp [UInt8.toBitVec_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreg, hlo15]
  · by_cases h15 : r % 256 ≤ 15
    · simp only [h0, h15, ↓reduceIte]
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp [UInt8.toBitVec_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreg, hlo15]
    · simp only [h0, h15, ↓reduceIte]
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      simp [UInt8.toBitVec_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreg, hlo15]

private theorem wp_resolveReg64_low (w : Width) (r : Reg64) :
    resolveReg64 (Reg.low r w) = .ok r := by
  cases r <;> rfl

private theorem wp_resolveMemAddr_r15 (r : Nat) :
    ∃ d : Disp,
      (∀ (rr : Nat → ConstExpr → Except String (BitVec 32)) (len : Nat),
        resolveMemAddr rr len (addrBase .r15 (JitCommon.slotOff r)) = .ok (.baseDisp .r15 d)) ∧
      dispMod d = BitVec.ofNat 2 (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 2) ∧
      dispBytes d = wpU64LeBytes (8 * (r % 256))
        (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 4) := by
  obtain ⟨d, hd, hm, hb⟩ := wp_resolveDisp_r15_bytes r
  refine ⟨d, fun rr len => ?_, hm, hb⟩
  unfold resolveMemAddr addrBase; dsimp only [bind, Except.bind, pure, Except.pure]; rw [hd]

private theorem wp_encode_iLoad64_r15_eq (curOff : Nat) (dst : Reg64) (r : Nat)
    (hlo : regHi1 dst = false) :
    encodeJitInstr curOff (iLoad64 dst .r15 (JitCommon.slotOff r)) =
      .ok (wpSpecR15Op 0x8B (regLo3 dst).toNat r) := by
  obtain ⟨d, hma, hm, hb⟩ := wp_resolveMemAddr_r15 r
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iLoad64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    r64, bind, Except.bind, pure, Except.pure]
  rw [wp_resolveReg64_low .W64 dst]; dsimp only; simp only [hma]
  have hw64 : (Width.W64 == Width.W8) = false := rfl
  dsimp only [mkLegacySpine, addrRexXB]
  simp only [hw64, hlo, Amd64.AsmV2.mkRex?, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  have hbv : BitVec.ofNat 3 (regLo3 dst).toNat = regLo3 dst := by
    apply BitVec.eq_of_toNat_eq; simp
  have hp := wpSpecR15Op_eq_packet "MOV" 0x8B (regLo3 dst).toNat (by decide)
    (regLo3 dst).isLt d r hm hb
  rw [hbv] at hp; exact congrArg Except.ok hp

private theorem wp_encode_iStore64_r15_eq (curOff : Nat) (src : Reg64) (r : Nat)
    (hlo : regHi1 src = false) :
    encodeJitInstr curOff (iStore64 .r15 src (JitCommon.slotOff r)) =
      .ok (wpSpecR15Op 0x89 (regLo3 src).toNat r) := by
  obtain ⟨d, hma, hm, hb⟩ := wp_resolveMemAddr_r15 r
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iStore64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveRm, r64, bind, Except.bind, pure, Except.pure]
  simp only [hma, wp_resolveReg64_low .W64 src]
  have hw64 : (Width.W64 == Width.W8) = false := rfl
  dsimp only [mkLegacySpine, addrRexXB]
  simp only [hw64, hlo, Amd64.AsmV2.mkRex?, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  have hbv : BitVec.ofNat 3 (regLo3 src).toNat = regLo3 src := by
    apply BitVec.eq_of_toNat_eq; simp
  have hp := wpSpecR15Op_eq_packet "MOV" 0x89 (regLo3 src).toNat (by decide)
    (regLo3 src).isLt d r hm hb
  rw [hbv] at hp; exact congrArg Except.ok hp

private theorem wp_encode_iLeaOff64_r15_eq (curOff : Nat) (dst : Reg64) (r : Nat)
    (hlo : regHi1 dst = false) :
    encodeJitInstr curOff (iLeaOff64 dst .r15 (JitCommon.slotOff r)) =
      .ok (wpSpecR15Op 0x8D (regLo3 dst).toNat r) := by
  obtain ⟨d, hma, hm, hb⟩ := wp_resolveMemAddr_r15 r
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iLeaOff64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, withRipEst,
    r64, bind, Except.bind, pure, Except.pure]
  have hw8 : (Width.W64 == Width.W8) = false := rfl
  rw [wp_resolveReg64_low .W64 dst]; dsimp only
  simp only [hw8, Bool.false_eq_true, ↓reduceIte, hma]
  dsimp only [mkLegacySpine, addrRexXB]
  simp only [hlo, Amd64.AsmV2.mkRex?, Bool.or_false]
  have hbv : BitVec.ofNat 3 (regLo3 dst).toNat = regLo3 dst := by
    apply BitVec.eq_of_toNat_eq; simp
  have hp := wpSpecR15Op_eq_packet "LEA" 0x8D (regLo3 dst).toNat (by decide)
    (regLo3 dst).isLt d r hm hb
  rw [hbv] at hp; exact congrArg Except.ok hp

private theorem wp_encode_iMovImm32_lo_eq (curOff : Nat) (dst : Reg64) (n : Nat)
    (hlo : regHi1 dst = false) :
    encodeJitInstr curOff (iMovImm32 dst n) =
      .ok (UInt8.ofNat (0xB8 + (regLo3 dst).toNat) :: wpU64LeBytes (n % u32Mod) 4) := by
  have hnLt : n % u32Mod < 2 ^ 63 := by dsimp only [u32Mod]; omega
  have hto : (Int64.ofNat (n % u32Mod)).toInt = ((n % u32Mod : Nat) : Int) :=
    wp_int64_ofNat_toInt_small hnLt
  unfold encodeJitInstr encodeDirectiveAt jitInstrToKraken iMovImm32 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveImmVal, evalConstInt, r32, bind, Except.bind, pure, Except.pure]
  rw [wp_resolveReg64_low .W32 dst]; dsimp only
  have hw1 : (Width.W32 == Width.W64) = false := rfl
  have hw2 : (Width.W32 == Width.W8) = false := rfl
  have hw3 : (Width.W32 == Width.W16) = false := rfl
  simp only [hw1, hw2, hw3, hlo, Bool.false_and, Bool.false_eq_true, Bool.or_self,
    ↓reduceIte, Amd64.AsmV2.mkRex?, mkImmWidth, encodePacket, encodeSpine,
    wpEncodeImm_bitVec32, hto]
  have hbw : (BitVec.setWidth 32 (BitVec.ofInt 64 ((n % u32Mod : Nat) : Int))).toNat =
      n % u32Mod := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    change ((n % u32Mod : Int) % (2 ^ 64 : Int)).toNat % 2 ^ 32 = n % u32Mod
    dsimp only [u32Mod]; omega
  rw [hbw]; simp

private theorem wpSpecRel32_add (fromOff len k : Nat) (hk : k < 2 ^ 64) :
    wpSpecRel32 fromOff len (fromOff + len + k) = wpU64LeBytes k 4 := by
  unfold wpSpecRel32
  have h : (BitVec.ofNat 64 (fromOff + len + k) - BitVec.ofNat 64 (fromOff + len)).toNat = k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [h]

private def wpAllRaw : List JitInstr → Bool
  | [] => true
  | .raw _ :: rest => wpAllRaw rest
  | .jcc _ _ :: _ => false

private theorem wp_except_bytes_of_beq {a : Except String (List UInt8)} {bs : List UInt8}
    (h : (match a with | .ok x => x == bs | .error _ => false) = true) :
    a = .ok bs := by
  cases a with
  | error _ => cases h
  | ok x => exact congrArg Except.ok (beq_iff_eq.mp h)

private theorem wp_encodeJitInstr_indep_of_raw (ins : Instr) (cur : Nat) :
    encodeJitInstr cur (.raw ins) = encodeJitInstr 0 (.raw ins) := rfl

private theorem wpEncodeJitList_allRaw_indep :
    ∀ (xs : List JitInstr) (cur : Nat),
      wpAllRaw xs = true → wpEncodeJitList cur xs = wpEncodeJitList 0 xs
  | [], _, _ => rfl
  | .jcc _ _ :: _, _, h => by simp [wpAllRaw] at h
  | .raw ins :: rest, cur, h => by
    simp only [wpAllRaw] at h
    unfold wpEncodeJitList
    rw [wp_encodeJitInstr_indep_of_raw ins cur]
    cases he : encodeJitInstr 0 (.raw ins) with
    | error _ => rfl
    | ok bs =>
      simp only [bind, Except.bind]
      rw [wpEncodeJitList_allRaw_indep rest (cur + bs.length) h,
        wpEncodeJitList_allRaw_indep rest (0 + bs.length) h]

private theorem wp_encodeJitInstr_raw_beq {ins : Instr} {bs : List UInt8} (cur : Nat)
    (h : (match encodeJitInstr 0 (.raw ins) with | .ok x => x == bs | .error _ => false) = true) :
    encodeJitInstr cur (.raw ins) = .ok bs :=
  (wp_encodeJitInstr_indep_of_raw ins cur).trans (wp_except_bytes_of_beq h)

private theorem wpEncodeJitList_raw_beq {xs : List JitInstr} {bs : List UInt8}
    (cur : Nat) (hraw : wpAllRaw xs = true)
    (h : (match wpEncodeJitList 0 xs with | .ok x => x == bs | .error _ => false) = true) :
    wpEncodeJitList cur xs = .ok bs :=
  (wpEncodeJitList_allRaw_indep xs cur hraw).trans (wp_except_bytes_of_beq h)

private theorem wpEncodeJitList_last {cur : Nat} {ji : JitInstr} {bs1 : List UInt8}
    (h1 : encodeJitInstr cur ji = .ok bs1) :
    wpEncodeJitList cur [ji] = .ok bs1 := by
  simpa using wpEncodeJitList_step h1 (rfl : wpEncodeJitList (cur + bs1.length) [] = .ok [])

local macro "wp_step_off" : tactic =>
  `(tactic| (try simp only [List.length_cons, List.length_nil, List.length_append,
    wpSpecRel32_length, wpU64LeBytes_length, wpSpecR15Op_length]; try omega))

private theorem wpEncodeJitList_step' {cur cur2 : Nat} {ji : JitInstr}
    {rest : List JitInstr} {bs1 bs2 : List UInt8}
    (h1 : encodeJitInstr cur ji = .ok bs1)
    (h2 : wpEncodeJitList cur2 rest = .ok bs2)
    (hcur : cur + bs1.length = cur2 := by wp_step_off) :
    wpEncodeJitList cur (ji :: rest) = .ok (bs1 ++ bs2) := by
  subst hcur; exact wpEncodeJitList_step h1 h2

private theorem wpEncodeJitList_append' {cur cur2 : Nat} {xs ys : List JitInstr}
    {bs1 bs2 : List UInt8}
    (h1 : wpEncodeJitList cur xs = .ok bs1)
    (h2 : wpEncodeJitList cur2 ys = .ok bs2)
    (hcur : cur + bs1.length = cur2 := by wp_step_off) :
    wpEncodeJitList cur (xs ++ ys) = .ok (bs1 ++ bs2) := by
  subst hcur; exact wpEncodeJitList_append xs ys cur bs1 bs2 h1 h2

private theorem encode_lowerWpEntryStub (m : FlatMod0) :
    wpEncodeJitList 0 (lowerWpEntryStub m) = .ok (wpSpecEntryStubBytes m.outLen) := by
  let p0a : List JitInstr :=
    [ iPush .rbx, iPush .r15, iMovReg64 .rbx .rdx, iMovReg64 .r9 .rcx, iMovReg64 .r15 .r8
    , iMovReg64 .rdx .rbx, iMovReg64 .rcx .rsi ]
  let p0b : List JitInstr :=
    [ iCmpImm0 .rcx, iJccRel .z wpZeroSetupOff, iLoad8Z .rax .rdi 0, iStore8 .rdx .rax 0
    , iAddImm64 .rdi 1, iAddImm64 .rdx 1, iSubImm64 .rcx 1, iJmpRel 46 wpCopyLoopOff ]
  let p0c : List JitInstr :=
    [ iMovReg64 .rcx .r9, iSubReg64 .rcx .rsi, iMovImm32 .rax 0, iCmpImm0 .rcx
    , iJccRel .z wpAbiInitOff, iStore8 .rdx .rax 0, iAddImm64 .rdx 1, iSubImm64 .rcx 1
    , iJmpRel 82 wpZeroLoopOff ]
  let p0d : List JitInstr :=
    [ iStoreImm64 .r15 0 0, iStore64 .r15 .rsi 8, iStore64 .r15 .rsi 16 ]
  let pm : List JitInstr := [iMovImm32 .rax (m.outLen % u32Mod)]
  let p1 : List JitInstr :=
    [ iStore64 .r15 .rax 24, iAddReg64 .rax .rsi, iStore64 .r15 .rax 32, iMovReg64 .rdx .r9
    , iSubReg64 .rdx .rax, iStore64 .r15 .rdx 40, iCallRel 128 wpEntryStubBytes
    , iPop .r15, iPop .rbx, iRet ]
  have h0a : wpEncodeJitList 0 p0a = .ok
      [0x53, 0x41, 0x57, 0x48, 0x89, 0xD3, 0x49, 0x89, 0xC9, 0x4D, 0x89, 0xC7,
       0x48, 0x89, 0xDA, 0x48, 0x89, 0xF1] := wp_except_bytes_of_beq rfl
  have h0b : wpEncodeJitList 18 p0b = .ok
      [0x48, 0x83, 0xF9, 0x00, 0x0F, 0x84, 0x17, 0x00, 0x00, 0x00, 0x48, 0x0F, 0xB6, 0x07,
       0x88, 0x02, 0x48, 0x83, 0xC7, 0x01, 0x48, 0x83, 0xC2, 0x01, 0x48, 0x83, 0xE9, 0x01,
       0xE9, 0xDF, 0xFF, 0xFF, 0xFF] := wp_except_bytes_of_beq rfl
  have h0c : wpEncodeJitList 51 p0c = .ok
      [0x4C, 0x89, 0xC9, 0x48, 0x29, 0xF1, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF9, 0x00,
       0x0F, 0x84, 0x0F, 0x00, 0x00, 0x00, 0x88, 0x02, 0x48, 0x83, 0xC2, 0x01, 0x48, 0x83, 0xE9,
       0x01, 0xE9, 0xE7, 0xFF, 0xFF, 0xFF] := wp_except_bytes_of_beq rfl
  have h0d : wpEncodeJitList 87 p0d = .ok
      [0x49, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0x77, 0x08,
       0x49, 0x89, 0x77, 0x10] := wp_except_bytes_of_beq rfl
  have hmid : wpEncodeJitList 102 pm = .ok (0xB8 :: wpU64LeBytes (m.outLen % u32Mod) 4) := by
    have hm := wp_encode_iMovImm32_lo_eq 102 .rax (m.outLen % u32Mod) rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rax).toNat) = 0xB8 from rfl,
      show (m.outLen % u32Mod) % u32Mod = m.outLen % u32Mod by
        dsimp only [u32Mod]; exact Nat.mod_mod _ _] at hm
    exact wpEncodeJitList_last hm
  have h1 : wpEncodeJitList 107 p1 = .ok
      [0x49, 0x89, 0x47, 0x18, 0x48, 0x01, 0xF0, 0x49, 0x89, 0x47, 0x20, 0x4C, 0x89, 0xCA,
       0x48, 0x29, 0xC2, 0x49, 0x89, 0x57, 0x28, 0xE8, 0x04, 0x00, 0x00, 0x00,
       0x41, 0x5F, 0x5B, 0xC3] := wp_except_bytes_of_beq rfl
  have htail := wpEncodeJitList_append' hmid h1
  have h0cd := wpEncodeJitList_append' h0c (wpEncodeJitList_append' h0d htail)
  have hfull := wpEncodeJitList_append' h0a (wpEncodeJitList_append' h0b h0cd)
  have hlist : lowerWpEntryStub m = p0a ++ (p0b ++ (p0c ++ (p0d ++ (pm ++ p1)))) := rfl
  rw [hlist, hfull]
  unfold wpSpecEntryStubBytes wpU64LeBytes
  simp only [Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
  cases wpU64LeBytes (m.outLen % u32Mod) 4 <;> rfl

private theorem slotOff_eq_common (r : Nat) : JitX64.slotOff r = JitCommon.slotOff r := rfl

private theorem encode_lowerWpFnPrologue (cur : Nat) (fn : FlatFn0)
    (hle : fn.numArgs ≤ fn.numRegs) (hhi : fn.numRegs < 2 ^ 64)
    (hcur : cur + wpFnPrologueBytes fn ≤ wpMaxBytes) :
    wpEncodeJitList cur (lowerFnPrologue cur fn) =
      .ok (wpSpecFnPrologueBytes fn.numArgs fn.numRegs) := by
  let d := wpSlotDispBytesSpec fn.numArgs
  have hcurLt : cur + 38 + d ≤ wpMaxBytes := by
    dsimp only [wpFnPrologueBytes, fnPrologueBytes, d] at hcur ⊢
    rw [← wpSlotDispBytesSpec_eq_x64] at hcur; omega
  unfold lowerFnPrologue wpSpecFnPrologueBytes
  have hs1 := wp_encode_iLeaOff64_r15_eq cur .rdi fn.numArgs rfl
  rw [show (regLo3 Reg64.rdi).toNat = 7 from rfl] at hs1
  have hs2 := wp_encode_iMovImm32_lo_eq (cur + 3 + d) .rcx ((fn.numRegs - fn.numArgs) % u32Mod) rfl
  rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rcx).toNat) = 0xB9 from rfl,
    show ((fn.numRegs - fn.numArgs) % u32Mod) % u32Mod = (fn.numRegs - fn.numArgs) % u32Mod by
      dsimp only [u32Mod]; exact Nat.mod_mod _ _] at hs2
  have hlen1 : (wpSpecR15Op 0x8D 7 fn.numArgs).length = 3 + d := wpSpecR15Op_length _ _ _
  have hs3 : encodeJitInstr (cur + 3 + d + 5) (iCmpImm0 .rcx) =
      .ok [0x48, 0x83, 0xF9, 0x00] := wp_encodeJitInstr_raw_beq _ rfl
  have hs4 := wp_encode_iJccRel_z_eq (curOff := cur + 3 + d + 5 + 4) (toOff := cur + 38 + d)
    (by omega) (by omega)
  have hs57 : wpEncodeJitList (cur + 3 + d + 5 + 4 + 6)
      [iStoreImm64 .rdi 0 0, iAddImm64 .rdi 8, iSubImm64 .rcx 1] =
      .ok [0x48, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00,
           0x48, 0x83, 0xC7, 0x08, 0x48, 0x83, 0xE9, 0x01] := wpEncodeJitList_raw_beq _ rfl rfl
  have hs8 := wp_encode_iJmpRel_eq (curOff := cur + 3 + d + 5 + 4 + 6 + 15)
    (fromOff := cur + 8 + d + 25) (toOff := cur + 8 + d) (by omega) (by omega)
  have ha8 : cur + 3 + d + 5 + 4 + 6 + 15 = cur + 8 + d + 25 := by omega
  have htail := wpEncodeJitList_append' hs57 (wpEncodeJitList_last (by simpa only [ha8] using hs8))
  have hs4' : encodeJitInstr (cur + 3 + d + 5 + 4) (iJccRel .z (cur + 8 + d + 30)) =
      .ok ([0x0F, 0x84] ++ wpSpecRel32 (cur + 3 + d + 5 + 4) 6 (cur + 38 + d)) := by
    rw [show cur + 8 + d + 30 = cur + 38 + d by omega]; exact hs4
  have hfull := wpEncodeJitList_step' hs1 (wpEncodeJitList_step' hs2
    (wpEncodeJitList_step' hs3 (wpEncodeJitList_step' hs4' htail))) (by rw [hlen1]; omega)
  simp only [List.cons_append, List.nil_append] at hfull
  dsimp only
  rw [slotOff_eq_common, show JitX64.slotDispBytes fn.numArgs = d from rfl, hfull]
  have hsub : (BitVec.ofNat 64 fn.numRegs - BitVec.ofNat 64 fn.numArgs).toNat =
      fn.numRegs - fn.numArgs := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hsub]
  have hrel1 : wpSpecRel32 (cur + 3 + d + 5 + 4) 6 (cur + 38 + d) = [0x14, 0x00, 0x00, 0x00] := by
    rw [show cur + 38 + d = (cur + 3 + d + 5 + 4) + 6 + 20 from by omega]
    exact (wpSpecRel32_add _ 6 20 (by omega)).trans rfl
  have hrel2 : wpSpecRel32 (cur + 8 + d + 25) 5 (cur + 8 + d) = [0xE2, 0xFF, 0xFF, 0xFF] := by
    unfold wpSpecRel32
    have hb : (BitVec.ofNat 64 (cur + 8 + d) -
        BitVec.ofNat 64 (cur + 8 + d + 25 + 5)).toNat % u32Mod = 0xFFFFFFE2 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; dsimp only [u32Mod]; omega
    rw [← wpU64LeBytes_mod_u32, hb]; rfl
  rw [hrel1, hrel2]
  simp only [Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
  congr 1

/-! ## 4. Exact BinOp, Instruction, Function, & Module Machine-Byte Equivalence -/

private theorem wp_encode_binOp_alu4 (cur src1 src2 dst : Nat) (mid : JitInstr) (mbs : List UInt8)
    (hm : encodeJitInstr 0 mid = .ok mbs) (hraw : wpAllRaw [mid] = true) :
    wpEncodeJitList cur
      [ iLoad64 .rax .r15 (JitX64.slotOff src1), iLoad64 .rcx .r15 (JitX64.slotOff src2)
      , mid, iStore64 .r15 .rax (JitX64.slotOff dst) ] =
      .ok (wpSpecR15Op 0x8B 0 src1 ++ wpSpecR15Op 0x8B 1 src2 ++ mbs ++
        wpSpecR15Op 0x89 0 dst) := by
  have hm' : wpEncodeJitList (cur + (wpSpecR15Op 0x8B 0 src1).length +
      (wpSpecR15Op 0x8B 1 src2).length) [mid] = .ok mbs :=
    (wpEncodeJitList_allRaw_indep [mid] _ hraw).trans (wpEncodeJitList_last hm)
  have hst := wp_encode_iStore64_r15_eq
    (cur + (wpSpecR15Op 0x8B 0 src1).length + (wpSpecR15Op 0x8B 1 src2).length + mbs.length)
    .rax dst rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hst
  have h1 := wp_encode_iLoad64_r15_eq cur .rax src1 rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
  have h2 := wp_encode_iLoad64_r15_eq (cur + (wpSpecR15Op 0x8B 0 src1).length) .rcx src2 rfl
  rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at h2
  have hfull := wpEncodeJitList_step' h1 (wpEncodeJitList_step' h2
    (wpEncodeJitList_append' hm' (wpEncodeJitList_last hst)))
  simpa [slotOff_eq_common, Except.ok.injEq, List.append_assoc] using hfull

private theorem wp_encode_binOp_cmp6 (cur src1 src2 dst : Nat)
    (mids : List JitInstr) (mbs : List UInt8)
    (hm : wpEncodeJitList 0 mids = .ok mbs) (hraw : wpAllRaw mids = true) :
    wpEncodeJitList cur
      ([iLoad64 .rax .r15 (JitX64.slotOff src1), iLoad64 .rcx .r15 (JitX64.slotOff src2)] ++
        mids ++ [iStore64 .r15 .rax (JitX64.slotOff dst)]) =
      .ok (wpSpecR15Op 0x8B 0 src1 ++ wpSpecR15Op 0x8B 1 src2 ++ mbs ++
        wpSpecR15Op 0x89 0 dst) := by
  have hm' : wpEncodeJitList (cur + (wpSpecR15Op 0x8B 0 src1).length +
      (wpSpecR15Op 0x8B 1 src2).length) mids = .ok mbs :=
    (wpEncodeJitList_allRaw_indep mids _ hraw).trans hm
  have hst := wp_encode_iStore64_r15_eq
    (cur + (wpSpecR15Op 0x8B 0 src1).length + (wpSpecR15Op 0x8B 1 src2).length + mbs.length)
    .rax dst rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hst
  have h1 := wp_encode_iLoad64_r15_eq cur .rax src1 rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
  have h2 := wp_encode_iLoad64_r15_eq (cur + (wpSpecR15Op 0x8B 0 src1).length) .rcx src2 rfl
  rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at h2
  have hfull := wpEncodeJitList_step' h1 (wpEncodeJitList_step' h2
    (wpEncodeJitList_append' hm' (wpEncodeJitList_last hst)))
  simpa [slotOff_eq_common, Except.ok.injEq, List.append_assoc, List.cons_append] using hfull

private theorem encode_lowerWpBinOp (cur : Nat) (ins : Instr0)
    (hbd : cur + binOpX64Bytes ins ≤ wpMaxBytes) :
    wpEncodeJitList cur (lowerBinOp cur ins) = .ok (wpSpecBinOpBytes ins) := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  let d1 := wpSlotDispBytesSpec src1
  let d2 := wpSlotDispBytesSpec src2
  let dd := wpSlotDispBytesSpec dst
  unfold lowerBinOp wpSpecBinOpBytes
  dsimp only [binOpX64Bytes] at hbd
  rw [← wpSlotDispBytesSpec_eq_x64 src1, ← wpSlotDispBytesSpec_eq_x64 src2,
    ← wpSlotDispBytesSpec_eq_x64 dst] at hbd
  match op with
  | 3 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iAddReg64 .rax .rcx)
      [0x48, 0x01, 0xC8] (wp_except_bytes_of_beq rfl) rfl
  | 4 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iSubReg64 .rax .rcx)
      [0x48, 0x29, 0xC8] (wp_except_bytes_of_beq rfl) rfl
  | 5 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iImulReg64 .rax .rcx)
      [0x48, 0x0F, 0xAF, 0xC1] (wp_except_bytes_of_beq rfl) rfl
  | 6 =>
    dsimp only at hbd ⊢
    change cur + (32 + d1 + d2 + dd) ≤ wpMaxBytes at hbd
    have hs1 := wp_encode_iLoad64_r15_eq cur .rcx src2 rfl
    rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at hs1
    have hs23 := wpEncodeJitList_raw_beq (xs := [iMovImm32 .rax 0, iCmpImm0 .rcx])
      (bs := [0xB8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF9, 0x00]) (cur + (3 + d2)) rfl rfl
    have hs4 := wp_encode_iJccRel_z_eq (curOff := cur + (3 + d2) + 9)
      (toOff := cur + 29 + d1 + d2) (by omega) (by omega)
    have hs5 := wp_encode_iLoad64_r15_eq (cur + (3 + d2) + 9 + 6) .rax src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs5
    have hs67 := wpEncodeJitList_raw_beq (xs := [iMovImm32 .rdx 0, iDivReg64 .rcx])
      (bs := [0xBA, 0x00, 0x00, 0x00, 0x00, 0x48, 0xF7, 0xF1])
      (cur + (3 + d2) + 9 + 6 + (3 + d1)) rfl rfl
    have hs8 := wp_encode_iStore64_r15_eq (cur + (3 + d2) + 9 + 6 + (3 + d1) + 8) .rax dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs8
    have hfull := wpEncodeJitList_step' hs1 (wpEncodeJitList_append' hs23
      (wpEncodeJitList_step' hs4 (wpEncodeJitList_step' hs5
        (wpEncodeJitList_append' hs67 (wpEncodeJitList_last hs8)))))
    simp only [List.cons_append, List.nil_append] at hfull
    change wpEncodeJitList cur
      [ iLoad64 .rcx .r15 (JitX64.slotOff src2), iMovImm32 .rax 0
      , iCmpImm0 .rcx
      , iJccRel .z (cur + 29 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2)
      , iLoad64 .rax .r15 (JitX64.slotOff src1), iMovImm32 .rdx 0
      , iDivReg64 .rcx, iStore64 .r15 .rax (JitX64.slotOff dst) ] = _
    rw [slotOff_eq_common, slotOff_eq_common, slotOff_eq_common,
      show JitX64.slotDispBytes src1 = d1 from rfl,
      show JitX64.slotDispBytes src2 = d2 from rfl, hfull]
    have hrel : wpSpecRel32 (cur + (3 + d2) + 9) 6 (cur + 29 + d1 + d2) =
        wpU64LeBytes (11 + d1) 4 := by
      have hd1le := wpSlotDispBytesSpec_le_4 src1
      have ha : cur + (3 + d2) + 9 + 6 + (11 + d1) = cur + 29 + d1 + d2 := by omega
      simpa [ha] using wpSpecRel32_add (cur + (3 + d2) + 9) 6 (11 + d1) (by omega)
    rw [hrel]
    simp only [wpU64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  | 7 =>
    dsimp only at hbd ⊢
    change cur + (30 + d1 + d2 + dd) ≤ wpMaxBytes at hbd
    have hs1 := wp_encode_iLoad64_r15_eq cur .rax src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs1
    have hs2 := wp_encode_iLoad64_r15_eq (cur + (3 + d1)) .rcx src2 rfl
    rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at hs2
    have hs34 := wpEncodeJitList_raw_beq (xs := [iMovReg64 .rdx .rax, iCmpImm0 .rcx])
      (bs := [0x48, 0x89, 0xC2, 0x48, 0x83, 0xF9, 0x00]) (cur + (3 + d1) + (3 + d2)) rfl rfl
    have hs5 := wp_encode_iJccRel_z_eq (curOff := cur + (3 + d1) + (3 + d2) + 7)
      (toOff := cur + 27 + d1 + d2) (by omega) (by omega)
    have hs67 := wpEncodeJitList_raw_beq (xs := [iMovImm32 .rdx 0, iDivReg64 .rcx])
      (bs := [0xBA, 0x00, 0x00, 0x00, 0x00, 0x48, 0xF7, 0xF1])
      (cur + (3 + d1) + (3 + d2) + 7 + 6) rfl rfl
    have hs8 := wp_encode_iStore64_r15_eq (cur + (3 + d1) + (3 + d2) + 7 + 6 + 8) .rdx dst rfl
    rw [show (regLo3 Reg64.rdx).toNat = 2 from rfl] at hs8
    have hfull := wpEncodeJitList_step' hs1 (wpEncodeJitList_step' hs2
      (wpEncodeJitList_append' hs34 (wpEncodeJitList_step' hs5
        (wpEncodeJitList_append' hs67 (wpEncodeJitList_last hs8)))))
    simp only [List.cons_append, List.nil_append] at hfull
    change wpEncodeJitList cur
      [ iLoad64 .rax .r15 (JitX64.slotOff src1), iLoad64 .rcx .r15 (JitX64.slotOff src2)
      , iMovReg64 .rdx .rax, iCmpImm0 .rcx
      , iJccRel .z (cur + 27 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2)
      , iMovImm32 .rdx 0, iDivReg64 .rcx
      , iStore64 .r15 .rdx (JitX64.slotOff dst) ] = _
    rw [slotOff_eq_common, slotOff_eq_common, slotOff_eq_common,
      show JitX64.slotDispBytes src1 = d1 from rfl,
      show JitX64.slotDispBytes src2 = d2 from rfl, hfull]
    have hrel : wpSpecRel32 (cur + (3 + d1) + (3 + d2) + 7) 6 (cur + 27 + d1 + d2) =
        wpU64LeBytes 8 4 := by
      have ha : cur + (3 + d1) + (3 + d2) + 7 + 6 + 8 = cur + 27 + d1 + d2 := by omega
      simpa [ha] using wpSpecRel32_add (cur + (3 + d1) + (3 + d2) + 7) 6 8 (by decide)
    rw [hrel]
    simp only [wpU64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  | 8 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iAndReg64 .rax .rcx)
      [0x48, 0x21, 0xC8] (wp_except_bytes_of_beq rfl) rfl
  | 9 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iOrReg64 .rax .rcx)
      [0x48, 0x09, 0xC8] (wp_except_bytes_of_beq rfl) rfl
  | 10 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iXorReg64 .rax .rcx)
      [0x48, 0x31, 0xC8] (wp_except_bytes_of_beq rfl) rfl
  | 11 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iShlCl64 .rax)
      [0x48, 0xD3, 0xE0] (wp_except_bytes_of_beq rfl) rfl
  | 12 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iShrCl64 .rax)
      [0x48, 0xD3, 0xE8] (wp_except_bytes_of_beq rfl) rfl
  | 13 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iSarCl64 .rax)
      [0x48, 0xD3, 0xF8] (wp_except_bytes_of_beq rfl) rfl
  | 14 =>
    simpa [wpU64LeBytes, List.append_assoc] using wp_encode_binOp_cmp6 cur src1 src2 dst
      [iCmpReg64 .rax .rcx, iSetcc8 .z .rax, iMovzx8To64 .rax .rax]
      [0x48, 0x39, 0xC8, 0x0F, 0x94, 0xC0, 0x48, 0x0F, 0xB6, 0xC0]
      (wp_except_bytes_of_beq rfl) rfl
  | 15 =>
    simpa [wpU64LeBytes, List.append_assoc] using wp_encode_binOp_cmp6 cur src1 src2 dst
      [iCmpReg64 .rax .rcx, iSetcc8 .c .rax, iMovzx8To64 .rax .rax]
      [0x48, 0x39, 0xC8, 0x0F, 0x92, 0xC0, 0x48, 0x0F, 0xB6, 0xC0]
      (wp_except_bytes_of_beq rfl) rfl
  | 16 =>
    simpa [wpU64LeBytes, List.append_assoc] using wp_encode_binOp_cmp6 cur src1 src2 dst
      [iCmpReg64 .rax .rcx, iSetcc8 .l .rax, iMovzx8To64 .rax .rax]
      [0x48, 0x39, 0xC8, 0x0F, 0x9C, 0xC0, 0x48, 0x0F, 0xB6, 0xC0]
      (wp_except_bytes_of_beq rfl) rfl
  | 0 | 1 | 2 | _ + 17 =>
    simpa [wpU64LeBytes] using wp_encode_binOp_alu4 cur src1 src2 dst (iMovImm32 .rax 0)
      [0xB8, 0x00, 0x00, 0x00, 0x00] (wp_except_bytes_of_beq rfl) rfl

private theorem wpFnStartOffSpec_le_total_b (m : FlatMod0) (fi : Nat) :
    wpFnStartOffSpec m fi ≤ wpTotalBytesSpec m := by
  have hgo : ∀ (acc : Nat) (fns : List FlatFn0) (k : Nat),
      wpFnStartOffAuxSpec acc fns k ≤ acc + wpFnsBytesSpec fns := by
    intro acc fns k
    induction fns generalizing acc k with
    | nil => cases k <;> simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
    | cons fn rest ih =>
      cases k with
      | zero => simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
      | succ k' =>
        simp only [wpFnStartOffAuxSpec, wpFnsBytesSpec]
        have := ih (acc + wpFnBytesSpec fn) k'; omega
  exact hgo wpEntryStubBytesSpec m.fns fi

private theorem wpInstrStartOffSpec_le_total_b (m : FlatMod0) (fi pc : Nat) :
    wpInstrStartOffSpec m fi pc ≤ wpTotalBytesSpec m := by
  have hpc : ∀ (acc : Nat) (code : List Instr0) (k : Nat),
      wpPcOffsetAuxSpec acc code k ≤ acc + wpCodeBytesSpec code := by
    intro acc code k
    induction code generalizing acc k with
    | nil => cases k <;> simp [wpPcOffsetAuxSpec, wpCodeBytesSpec]
    | cons ins rest ih =>
      cases k with
      | zero => simp [wpPcOffsetAuxSpec, wpCodeBytesSpec]
      | succ k' =>
        simp only [wpPcOffsetAuxSpec, wpCodeBytesSpec]
        have := ih (acc + wpInstrBytesSpec ins) k'; omega
  have hf : ∀ (acc : Nat) (fns : List FlatFn0) (k : Nat) (fn : FlatFn0),
      getFn? fns k = some fn →
      wpFnStartOffAuxSpec acc fns k + wpFnBytesSpec fn ≤ acc + wpFnsBytesSpec fns := by
    intro acc fns k fn hget
    induction fns generalizing acc k with
    | nil => cases hget
    | cons x rest ih =>
      cases k with
      | zero =>
        simp only [getFn?, Option.some.injEq] at hget; subst hget
        simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
      | succ k' =>
        simp only [getFn?] at hget
        have := ih (acc + wpFnBytesSpec x) k' hget
        simp only [wpFnStartOffAuxSpec, wpFnsBytesSpec]; omega
  unfold wpInstrStartOffSpec
  cases hfn : getFn? m.fns fi with
  | none => exact wpFnStartOffSpec_le_total_b m fi
  | some fn =>
    have h1 := hpc (wpFnStartOffSpec m fi + wpFnPrologueBytesSpec fn) fn.code pc
    have h2 := hf wpEntryStubBytesSpec m.fns fi fn hfn
    dsimp only [wpFnStartOffSpec, wpFnBytesSpec, wpTotalBytesSpec] at *; omega

private theorem wpJmpTargetSpec_le_total (m : FlatMod0) (fnIdx cur tgtPc : Nat)
    (hcur : cur ≤ wpTotalBytesSpec m) :
    wpJmpTargetSpec m fnIdx cur tgtPc ≤ wpTotalBytesSpec m := by
  unfold wpJmpTargetSpec
  cases getFn? m.fns fnIdx with
  | none => exact hcur
  | some fn =>
    dsimp only
    split
    · exact wpInstrStartOffSpec_le_total_b m fnIdx tgtPc
    · exact hcur

private theorem wpCallTargetSpec_le_total (m : FlatMod0) (cur tgtFn : Nat)
    (hcur : cur ≤ wpTotalBytesSpec m) :
    wpCallTargetSpec m cur tgtFn ≤ wpTotalBytesSpec m := by
  unfold wpCallTargetSpec
  split
  · exact wpFnStartOffSpec_le_total_b m tgtFn
  · exact hcur

private theorem encode_lowerWpInstrAt (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0)
    (htot : wpTotalBytesSpec m ≤ wpMaxBytes)
    (hcur : cur + wpInstrBytesSpec ins ≤ wpTotalBytesSpec m) :
    wpEncodeJitList cur (lowerWpInstrAt m fnIdx cur ins) =
      .ok (wpSpecInstrBytes cur ins (wpJmpTargetSpec m fnIdx cur ins.imm)
        (wpCallTargetSpec m cur ins.imm)) := by
  have hcurMax : cur + wpInstrBytesSpec ins ≤ wpMaxBytes := by omega
  unfold lowerWpInstrAt wpSpecInstrBytes
  cases hk : opKind ins.op <;> dsimp only
  · -- constLo
    have h1 := wp_encode_iMovImm32_lo_eq cur .rax (ins.imm % u32Mod) rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rax).toNat) = 0xB8 from rfl,
      show (ins.imm % u32Mod) % u32Mod = ins.imm % u32Mod by
        dsimp only [u32Mod]; exact Nat.mod_mod _ _] at h1
    have h2 := wp_encode_iStore64_r15_eq (cur + 5) .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h2
    rw [wpEncodeJitList_step' h1 (wpEncodeJitList_last h2)]
    simp [wpU64LeBytes]
  · -- constHi
    have hs1 := wp_encode_iLoad64_r15_eq cur .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs1
    let d := wpSlotDispBytesSpec ins.dst
    have hs2 : encodeJitInstr (cur + (3 + d)) (iMovReg32 .rax .rax) = .ok [0x89, 0xC0] :=
      wp_encodeJitInstr_raw_beq _ rfl
    have hs3 := wp_encode_iMovImm32_lo_eq (cur + (3 + d) + 2) .rdx (ins.imm % u32Mod) rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rdx).toNat) = 0xBA from rfl,
      show (ins.imm % u32Mod) % u32Mod = ins.imm % u32Mod by
        dsimp only [u32Mod]; exact Nat.mod_mod _ _] at hs3
    have hs45 := wpEncodeJitList_raw_beq (xs := [iShlImm64 .rdx 32, iOrReg64 .rax .rdx])
      (bs := [0x48, 0xC1, 0xE2, 0x20, 0x48, 0x09, 0xD0]) (cur + (3 + d) + 2 + 5) rfl rfl
    have hs6 := wp_encode_iStore64_r15_eq (cur + (3 + d) + 2 + 5 + 7) .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs6
    have hfull := wpEncodeJitList_step' hs1 (wpEncodeJitList_step' hs2
      (wpEncodeJitList_step' hs3 (wpEncodeJitList_append' hs45 (wpEncodeJitList_last hs6))))
    simp only [List.cons_append, List.nil_append] at hfull; rw [hfull]
    simp [wpU64LeBytes, List.append_assoc]
  · -- mov
    have h1 := wp_encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 := wp_encode_iStore64_r15_eq (cur + (wpSpecR15Op 0x8B 0 ins.src1).length)
      .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h2
    simpa [Except.ok.injEq, List.append_assoc] using
      wpEncodeJitList_step' h1 (wpEncodeJitList_last h2)
  · -- binOp
    have hb : cur + binOpX64Bytes ins ≤ wpMaxBytes := by
      simp only [wpInstrBytesSpec, hk, wpBinOpBytesSpec_eq] at hcurMax; exact hcurMax
    exact encode_lowerWpBinOp cur ins hb
  · -- load
    have h1 := wp_encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have htail := fun (ldOp : JitInstr) (lbs : List UInt8)
        (hld : wpEncodeJitList 0 [iAddReg64 .rax .rbx, ldOp] = .ok lbs)
        (hraw : wpAllRaw [iAddReg64 .rax .rbx, ldOp] = true) => by
      have hm := (wpEncodeJitList_allRaw_indep _
        (cur + (wpSpecR15Op 0x8B 0 ins.src1).length) hraw).trans hld
      have hst := wp_encode_iStore64_r15_eq
        (cur + (wpSpecR15Op 0x8B 0 ins.src1).length + lbs.length) .rax ins.dst rfl
      rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hst
      exact wpEncodeJitList_step' h1 (wpEncodeJitList_append' hm (wpEncodeJitList_last hst))
    by_cases h8 : (ins.op == opLoad8) = true
    · simp only [h8, ↓reduceIte]
      simpa [wpU64LeBytes, List.append_assoc] using
        htail (iLoad8Z .rax .rax 0) [0x48, 0x01, 0xD8, 0x48, 0x0F, 0xB6, 0x00]
          (wp_except_bytes_of_beq rfl) rfl
    · simp only [h8]
      by_cases h32 : (ins.op == opLoad32) = true
      · simp only [h32, ↓reduceIte]
        simpa [wpU64LeBytes, List.append_assoc] using
          htail (iLoad32 .rax .rax 0) [0x48, 0x01, 0xD8, 0x8B, 0x00]
            (wp_except_bytes_of_beq rfl) rfl
      · simp only [h32]
        simpa [wpU64LeBytes, List.append_assoc] using
          htail (iLoad64 .rax .rax 0) [0x48, 0x01, 0xD8, 0x48, 0x8B, 0x00]
            (wp_except_bytes_of_beq rfl) rfl
  · -- store
    have h1 := wp_encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 := wp_encode_iLoad64_r15_eq (cur + (wpSpecR15Op 0x8B 0 ins.src1).length)
      .rcx ins.src2 rfl
    rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at h2
    have htail := fun (stOp : JitInstr) (sbs : List UInt8)
        (hst : wpEncodeJitList 0 [iAddReg64 .rax .rbx, stOp] = .ok sbs)
        (hraw : wpAllRaw [iAddReg64 .rax .rbx, stOp] = true) => by
      have hm := (wpEncodeJitList_allRaw_indep _
        (cur + (wpSpecR15Op 0x8B 0 ins.src1).length + (wpSpecR15Op 0x8B 1 ins.src2).length)
        hraw).trans hst
      exact wpEncodeJitList_step' h1 (wpEncodeJitList_step' h2 hm)
    by_cases h8 : (ins.op == opStore8) = true
    · simp only [h8, ↓reduceIte]
      simpa [wpU64LeBytes, List.append_assoc] using
        htail (iStore8 .rax .rcx 0) [0x48, 0x01, 0xD8, 0x88, 0x08]
          (wp_except_bytes_of_beq rfl) rfl
    · simp only [h8]
      by_cases h32 : (ins.op == opStore32) = true
      · simp only [h32, ↓reduceIte]
        simpa [wpU64LeBytes, List.append_assoc] using
          htail (iStore32 .rax .rcx 0) [0x48, 0x01, 0xD8, 0x89, 0x08]
            (wp_except_bytes_of_beq rfl) rfl
      · simp only [h32]
        simpa [wpU64LeBytes, List.append_assoc] using
          htail (iStore64 .rax .rcx 0) [0x48, 0x01, 0xD8, 0x48, 0x89, 0x08]
            (wp_except_bytes_of_beq rfl) rfl
  · -- jmp
    have h5 : wpInstrBytesSpec ins = 5 := by simp [wpInstrBytesSpec, hk]
    have htgt := wpJmpTargetSpec_le_total m fnIdx cur ins.imm (by omega)
    have h1 := wp_encode_iJmpRel_eq (curOff := cur) (fromOff := cur)
      (toOff := wpJmpTargetSpec m fnIdx cur ins.imm) (by omega) (by omega)
    rw [wpJmpTargetSpec_eq] at h1
    rw [wpEncodeJitList_last h1, ← wpJmpTargetSpec_eq]
    simp [wpU64LeBytes]
  · -- jnz
    let d1 := wpSlotDispBytesSpec ins.src1
    have h13 : wpInstrBytesSpec ins = 13 + d1 := by simp [wpInstrBytesSpec, hk, d1]
    have htgt := wpJmpTargetSpec_le_total m fnIdx cur ins.imm (by omega)
    have h1 := wp_encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 : encodeJitInstr (cur + (3 + d1)) (iCmpImm0 .rax) = .ok [0x48, 0x83, 0xF8, 0x00] :=
      wp_encodeJitInstr_raw_beq _ rfl
    have h3 := wp_encode_iJccRel_nz_eq (curOff := cur + (3 + d1) + 4)
      (toOff := wpJmpTargetSpec m fnIdx cur ins.imm) (by omega) (by omega)
    rw [wpJmpTargetSpec_eq] at h3
    rw [wpEncodeJitList_step' h1 (wpEncodeJitList_step' h2 (wpEncodeJitList_last h3)),
      ← wpJmpTargetSpec_eq]
    simp only [wpU64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append,
      show cur + (3 + d1) + 4 = cur + 7 + d1 by omega]
    rfl
  · -- call (Mode-V 70-byte zero-depth call)
    let d1 := wpSlotDispBytesSpec ins.src1
    have h70 : wpInstrBytesSpec ins = 70 + d1 + wpSlotDispBytesSpec ins.dst := by
      simp [wpInstrBytesSpec, hk, d1]
    have htgt := wpCallTargetSpec_le_total m cur ins.imm (by omega)
    unfold wpSpecCallBytes
    have h1 := wp_encode_iLeaOff64_r15_eq cur .rdi ins.src1 rfl
    rw [show (regLo3 Reg64.rdi).toNat = 7 from rfl] at h1
    have h2 : encodeJitInstr (cur + (3 + d1)) (iLeaOff64 .rsi .r15 jitWpFrameBytes) =
        .ok [0x49, 0x8D, 0xB7, 0x00, 0x08, 0x00, 0x00] := wp_encodeJitInstr_raw_beq _ rfl
    have h3 := wp_encode_iMovImm32_lo_eq (cur + (3 + d1) + 7) .rcx (ins.src2 % 256) rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rcx).toNat) = 0xB9 from rfl,
      show (ins.src2 % 256) % u32Mod = ins.src2 % 256 by
        have : ins.src2 % 256 < 256 := Nat.mod_lt _ (by decide)
        dsimp only [u32Mod]; omega] at h3
    have h4 : encodeJitInstr (cur + (3 + d1) + 7 + 5) (iCmpImm0 .rcx) =
        .ok [0x48, 0x83, 0xF9, 0x00] := wp_encodeJitInstr_raw_beq _ rfl
    have h5 := wp_encode_iJccRel_z_eq (curOff := cur + (3 + d1) + 7 + 5 + 4)
      (toOff := cur + 48 + d1) (by omega) (by omega)
    have hloop := wpEncodeJitList_raw_beq
      (xs := [iLoad64 .rax .rdi 0, iStore64 .rsi .rax 0, iAddImm64 .rdi 8,
              iAddImm64 .rsi 8, iSubImm64 .rcx 1])
      (bs := [0x48, 0x8B, 0x07, 0x48, 0x89, 0x06, 0x48, 0x83, 0xC7, 0x08,
              0x48, 0x83, 0xC6, 0x08, 0x48, 0x83, 0xE9, 0x01])
      (cur + (3 + d1) + 7 + 5 + 4 + 6) rfl rfl
    have h6 := wp_encode_iJmpRel_eq (curOff := cur + (3 + d1) + 7 + 5 + 4 + 6 + 18)
      (fromOff := cur + 43 + d1) (toOff := cur + 15 + d1) (by omega) (by omega)
    have h7 : encodeJitInstr (cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5)
        (iAddImm64 .r15 jitWpFrameBytes) =
        .ok [0x49, 0x81, 0xC7, 0x00, 0x08, 0x00, 0x00] := wp_encodeJitInstr_raw_beq _ rfl
    have h8 := wp_encode_iCallRel_eq (curOff := cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5 + 7)
      (fromOff := cur + 55 + d1) (toOff := wpCallTargetSpec m cur ins.imm) (by omega) (by omega)
    rw [wpCallTargetSpec_eq] at h8
    have h9 : encodeJitInstr (cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5 + 7 + 5)
        (iSubImm64 .r15 jitWpFrameBytes) =
        .ok [0x49, 0x81, 0xEF, 0x00, 0x08, 0x00, 0x00] := wp_encodeJitInstr_raw_beq _ rfl
    have h10 := wp_encode_iStore64_r15_eq
      (cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5 + 7 + 5 + 7) .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h10
    have hfull := wpEncodeJitList_step' h1 (wpEncodeJitList_step' h2
      (wpEncodeJitList_step' h3 (wpEncodeJitList_step' h4 (wpEncodeJitList_step' h5
        (wpEncodeJitList_append' hloop (wpEncodeJitList_step' h6 (wpEncodeJitList_step' h7
          (wpEncodeJitList_step' h8 (wpEncodeJitList_step' h9 (wpEncodeJitList_last h10))))))))))
    simp only [List.cons_append, List.nil_append] at hfull
    rw [show JitCommon.slotDispBytes ins.src1 = d1 from rfl, hfull, ← wpCallTargetSpec_eq]
    have hrel1 : wpSpecRel32 (cur + (3 + d1) + 7 + 5 + 4) 6 (cur + 48 + d1) =
        [0x17, 0x00, 0x00, 0x00] := by
      rw [show cur + 48 + d1 = (cur + (3 + d1) + 7 + 5 + 4) + 6 + 23 by omega]
      exact (wpSpecRel32_add _ 6 23 (by decide)).trans rfl
    have hrel2 : wpSpecRel32 (cur + 43 + d1) 5 (cur + 15 + d1) = [0xDF, 0xFF, 0xFF, 0xFF] := by
      unfold wpSpecRel32
      have hb : (BitVec.ofNat 64 (cur + 15 + d1) -
          BitVec.ofNat 64 (cur + 43 + d1 + 5)).toNat % u32Mod = 0xFFFFFFDF := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; dsimp only [u32Mod]; omega
      rw [← wpU64LeBytes_mod_u32, hb]; rfl
    rw [hrel1, hrel2]
    simp only [wpU64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
    cases wpU64LeBytes (ins.src2 % 256) 4 <;> rfl
  · -- ret
    have h1 := wp_encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 : encodeJitInstr (cur + (wpSpecR15Op 0x8B 0 ins.src1).length) iRet = .ok [0xC3] :=
      wp_encodeJitInstr_raw_beq _ rfl
    simpa [wpU64LeBytes, Except.ok.injEq, List.append_assoc] using
      wpEncodeJitList_step' h1 (wpEncodeJitList_last h2)
  · rfl
  · rfl
  · rfl
  · rfl

private theorem encode_lowerWpCodeAux (m : FlatMod0) (fnIdx : Nat)
    (htot : wpTotalBytesSpec m ≤ wpMaxBytes) :
    ∀ (code : List Instr0) (cur : Nat),
      cur + wpCodeBytesSpec code ≤ wpTotalBytesSpec m →
      wpEncodeJitList cur (lowerWpCodeAux m fnIdx cur code) =
        .ok (wpSpecLowerCodeBytes m fnIdx cur code)
  | [], _, _ => rfl
  | ins :: rest, cur, hbd => by
    unfold lowerWpCodeAux wpSpecLowerCodeBytes
    have hcur1 : cur + wpInstrBytesSpec ins ≤ wpTotalBytesSpec m := by
      simp only [wpCodeBytesSpec] at hbd; omega
    have hhead := encode_lowerWpInstrAt m fnIdx cur ins htot hcur1
    have hrest := encode_lowerWpCodeAux m fnIdx htot rest (cur + wpInstrBytesSpec ins)
      (by simp only [wpCodeBytesSpec] at hbd; omega)
    have hlen := wpSpecInstrBytes_length cur ins (wpJmpTargetSpec m fnIdx cur ins.imm)
      (wpCallTargetSpec m cur ins.imm)
    rw [← wpInstrBytesSpec_eq]
    exact wpEncodeJitList_append' hhead hrest (by rw [hlen])

private theorem encode_lowerWpFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0)
    (htot : wpTotalBytesSpec m ≤ wpMaxBytes)
    (hbd : cur + wpFnBytesSpec fn ≤ wpTotalBytesSpec m)
    (hle : fn.numArgs ≤ fn.numRegs) (hreg : fn.numRegs ≤ maxRegs) :
    wpEncodeJitList cur (lowerWpFnAt m fnIdx cur fn) =
      .ok (wpSpecLowerFnBytes m fnIdx cur fn) := by
  unfold lowerWpFnAt wpSpecLowerFnBytes
  have hproBd : cur + wpFnPrologueBytes fn ≤ wpMaxBytes := by
    rw [← wpFnPrologueBytesSpec_eq]; simp only [wpFnBytesSpec] at hbd; omega
  have hhi : fn.numRegs < 2 ^ 64 := by dsimp only [maxRegs] at hreg; omega
  have hpro := encode_lowerWpFnPrologue cur fn hle hhi hproBd
  have hcode := encode_lowerWpCodeAux m fnIdx htot fn.code (cur + wpFnPrologueBytesSpec fn)
    (by simp only [wpFnBytesSpec] at hbd; omega)
  have hproLen :
      (wpSpecFnPrologueBytes fn.numArgs fn.numRegs).length = wpFnPrologueBytesSpec fn := by
    rw [wpSpecFnPrologueBytes_length]; rfl
  rw [← wpFnPrologueBytesSpec_eq]
  exact wpEncodeJitList_append' hpro hcode (by rw [hproLen])

private theorem encode_lowerWpFnsAux (m : FlatMod0) (htot : wpTotalBytesSpec m ≤ wpMaxBytes) :
    ∀ (fns : List FlatFn0) (fnIdx cur : Nat),
      fnsRegsOk fns = true →
      cur + wpFnsBytesSpec fns ≤ wpTotalBytesSpec m →
      wpEncodeJitList cur (lowerWpFnsAux m fnIdx cur fns) =
        .ok (wpSpecLowerFnsBytes m fnIdx cur fns)
  | [], _, _, _, _ => rfl
  | fn :: rest, fnIdx, cur, hregs, hbd => by
    unfold lowerWpFnsAux wpSpecLowerFnsBytes
    simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq] at hregs
    have hfnBd : cur + wpFnBytesSpec fn ≤ wpTotalBytesSpec m := by
      simp only [wpFnsBytesSpec] at hbd; omega
    have hhead := encode_lowerWpFnAt m fnIdx cur fn htot hfnBd hregs.1.1 hregs.1.2
    have hrest := encode_lowerWpFnsAux m htot rest (fnIdx + 1) (cur + wpFnBytesSpec fn)
      hregs.2 (by simp only [wpFnsBytesSpec] at hbd; omega)
    have hfnLen := wpSpecLowerFnBytes_length m fnIdx cur fn
    rw [← wpFnBytesSpec_eq]
    exact wpEncodeJitList_append' hhead hrest (by rw [hfnLen])

/-- **Byte-for-Byte Mode-V Machine-Code Bridge (`<= std3`, NO `ModuleOk` needed!)**:
for every `headerOk m = true` fitting within `wpMaxBytes`, `encodeJitInstrs (lowerWpMod m)`
succeeds and emits `wpSpecLowerModBytes m` byte-for-byte. -/
public theorem encode_lowerWpMod_eq_wpSpecLowerModBytes (m : FlatMod0)
    (hhdr : headerOk m = true) (htot : wpTotalBytesSpec m ≤ wpMaxBytes) :
    ∃ bs : ByteArray,
      encodeJitInstrs (lowerWpMod m) = .ok bs ∧
      bs.data.toList = wpSpecLowerModBytes m := by
  have hregs : fnsRegsOk m.fns = true := by
    obtain ⟨_, _, _, _, _, _, hr⟩ := headerOk_bounds hhdr; exact hr.2
  have hstub := encode_lowerWpEntryStub m
  have hstubLen := wpSpecEntryStubBytes_length m.outLen
  have hbdFns : wpEntryStubBytesSpec + wpFnsBytesSpec m.fns ≤ wpTotalBytesSpec m := by
    unfold wpTotalBytesSpec; omega
  have hfns := encode_lowerWpFnsAux m htot m.fns 0 wpEntryStubBytesSpec hregs hbdFns
  have hfull := wpEncodeJitList_append' hstub hfns (by rw [hstubLen]; omega)
  change wpEncodeJitList 0 (lowerWpMod m) = .ok (wpSpecLowerModBytes m) at hfull
  exact ⟨ByteArray.mk ⟨wpSpecLowerModBytes m⟩,
    (encodeJitInstrs_iff_wpEncodeJitList (lowerWpMod m) _).mpr ⟨_, hfull, rfl⟩, rfl⟩

/-- Direct compilation equivalence: whenever `headerOk m = true` and
`wpTotalX64Bytes m < wpMaxBytes`, `jitWpCompileMod m` succeeds with exact `wpSpecLowerModBytes m`
bytes. -/
public theorem wpSpecLowerModBytes_eq_jitWpCompileMod {m : FlatMod0}
    (hhdr : headerOk m = true) (htot : wpTotalX64Bytes m < wpMaxBytes) :
    ∃ bs : ByteArray,
      jitWpCompileMod m =
        .ok { arch := .x86_64, text := bs, entries := [(jitWpEntrySym, 0)] } ∧
      bs.data.toList = wpSpecLowerModBytes m := by
  obtain ⟨bs, hbs, hdat⟩ := encode_lowerWpMod_eq_wpSpecLowerModBytes m hhdr
    (by rw [wpTotalBytesSpec_eq]; omega)
  refine ⟨bs, ?_, hdat⟩
  unfold jitWpCompileMod
  simp only [hhdr, decide_eq_true htot, Bool.and_self, ↓reduceIte, bind, Except.bind, hbs]

/-- Converse compilation bridge: whenever `jitWpCompileMod m = .ok img`, its text bytes equal
`wpSpecLowerModBytes m` byte-for-byte. -/
public theorem jitWpCompileMod_ok_text_eq {m : FlatMod0} {img : CodeImage}
    (hcomp : jitWpCompileMod m = .ok img) :
    headerOk m = true ∧
    wpTotalX64Bytes m < wpMaxBytes ∧
    img.text.toList = wpSpecLowerModBytes m ∧
    img.text.size = wpTotalX64Bytes m := by
  unfold jitWpCompileMod at hcomp
  by_cases hcond : (headerOk m && decide (wpTotalX64Bytes m < wpMaxBytes)) = true
  · simp only [hcond, ↓reduceIte, bind, Except.bind] at hcomp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨bs, hbs, hdat⟩ := encode_lowerWpMod_eq_wpSpecLowerModBytes m hcond.1
      (by rw [wpTotalBytesSpec_eq]; omega)
    rw [hbs] at hcomp; simp only [Except.ok.injEq] at hcomp; subst hcomp
    have htoList : bs.toList = wpSpecLowerModBytes m := by
      rw [byteArray_toList_eq_data_toList]; exact hdat
    have hsz : bs.size = wpTotalX64Bytes m := by
      rw [ByteArray.size, ← Array.length_toList, hdat, wpSpecLowerModBytes_length,
        wpTotalBytesSpec_eq]
    exact ⟨hcond.1, hcond.2, htoList, hsz⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcomp; cases hcomp

/-! ## 5. Direct Bridge to `JitWp.JitWpEmitMetaRelOf jitWpCompileMod` -/

/-- Stage-T2 metadata contract specialized to `JitWpX64.jitWpCompileMod`. -/
public abbrev JitWpEmitMetaRel (progBs : List UInt8) (cap rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  JitWpEmitMetaRelOf jitWpCompileMod progBs cap rc meta_ outBs'

/-- Total workspace-aware contract of `jitwpx64_emit` for any `workWords ≥ 4`:
- when `requiredWpWorkWords progBs.length ≤ workWords`, unconditionally satisfies
  `JitWpEmitMetaRel` (`rc ∈ {0, 1, 2, 4}`);
- when `workWords` is smaller, cleanly returns `3` (`WORK_TOO_SMALL`) on valid modules or
  `4` (`INVALID_MOD`, which already satisfies `JitWpEmitMetaRel`) on invalid modules, with zeroed
  metadata. -/
@[expose] public def JitWpEmitWorkRel (progBs : List UInt8) (cap workWords rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  if requiredWpWorkWords progBs.length ≤ workWords then
    JitWpEmitMetaRel progBs cap rc meta_ outBs'
  else
    (rc = emitStatusWorkTooSmall ∧ meta_ = ⟨0, 0, 0, false⟩) ∨
    (rc = emitStatusInvalidMod ∧ meta_ = ⟨0, 0, 0, false⟩ ∧
      JitWpEmitMetaRel progBs cap rc meta_ outBs')

private theorem sizedBytesLenAux_lt (n acc k : Nat) :
    sizedBytesLenAux n acc k < acc + 2 ^ k := by
  induction k generalizing acc with
  | zero => simp [sizedBytesLenAux]
  | succ k ih =>
    unfold sizedBytesLenAux
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hstep : Nat.shiftLeft 1 k = 2 ^ k := by
      change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases n with
    | zero => simp; omega
    | succ m =>
      dsimp only
      split
      · have h := ih (acc + Nat.shiftLeft 1 k); omega
      · have h := ih acc; omega

private theorem wp_littleEndianNat_lt : ∀ (bs : List Nat),
    littleEndianNat bs < 2 ^ (8 * bs.length)
  | [] => by simp [littleEndianNat]
  | b :: rest => by
    simp only [littleEndianNat, List.length_cons]
    have hpow : 2 ^ (8 * (rest.length + 1)) = 256 * 2 ^ (8 * rest.length) := by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
    have hb : b % 256 < 256 := Nat.mod_lt _ (by decide)
    have hrest := wp_littleEndianNat_lt rest
    omega

private theorem decodeMod0_encodeBytesU8_len_lt {progBs : List UInt8} {m : FlatMod0}
    (hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) = some m) :
    progBs.length < maxArenaLen := by
  unfold decodeMod0 at hdec
  cases hs : sizedBytesLen? (JitCommon.encodeBytesU8 progBs) with
  | none => rw [hs] at hdec; cases hdec
  | some len =>
    have hlt28 : len < maxArenaLen := by
      unfold sizedBytesLen? at hs; dsimp only at hs
      split at hs
      · simp only [Option.some.injEq] at hs; subst hs
        simpa [maxArenaLen] using sizedBytesLenAux_lt (JitCommon.encodeBytesU8 progBs) 0 28
      · cases hs
    have hlenEq : progBs.length = len := by
      unfold sizedBytesLen? at hs; dsimp only at hs
      split at hs
      · rename_i hsh
        simp only [Option.some.injEq] at hs; subst hs
        rw [Nat.beq_eq] at hsh
        have hval := wp_littleEndianNat_lt (JitCommon.bytesToNats progBs)
        have hbl : (JitCommon.bytesToNats progBs).length = progBs.length := by
          simp [JitCommon.bytesToNats, LeanQbe.T.Native.NatBytes.bytesToNats]
        rw [hbl] at hval
        have henc : JitCommon.encodeBytesU8 progBs =
            littleEndianNat (JitCommon.bytesToNats progBs) + 2 ^ (8 * progBs.length) := by
          simp [JitCommon.encodeBytesU8, LeanQbe.T.Native.NatBytes.encodeBytesU8,
            encodeBytesNat, hbl, Nat.shiftLeft_eq]
        let lenA := sizedBytesLenAux (JitCommon.encodeBytesU8 progBs) 0 28
        change (JitCommon.encodeBytesU8 progBs).shiftRight (8 * lenA) = 1 at hsh
        rw [henc, show Nat.shiftRight _ _ = _ / 2 ^ (8 * lenA) from
          Nat.shiftRight_eq_div_pow _ _] at hsh
        by_cases heq : progBs.length = lenA
        · exact heq
        · exfalso
          rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · have hpow : 2 ^ (8 * progBs.length + 1) ≤ 2 ^ (8 * lenA) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hltD : littleEndianNat (JitCommon.bytesToNats progBs) + 2 ^ (8 * progBs.length) <
                2 ^ (8 * lenA) := by
              have : 2 ^ (8 * progBs.length + 1) = 2 ^ (8 * progBs.length) * 2 := Nat.pow_succ _ _
              omega
            rw [Nat.div_eq_of_lt hltD] at hsh; omega
          · have hpow : 2 ^ (8 * lenA) * 256 ≤ 2 ^ (8 * progBs.length) := by
              have h1 : 2 ^ (8 * lenA + 8) ≤ 2 ^ (8 * progBs.length) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              rwa [Nat.pow_add] at h1
            have hge : 256 ≤ (littleEndianNat (JitCommon.bytesToNats progBs) +
                2 ^ (8 * progBs.length)) / 2 ^ (8 * lenA) :=
              (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
            omega
      · cases hs
    omega

public theorem wpEmitSpecRel_imp_jitWpEmitWorkRel
    {progBs outBs' : List UInt8} {outCap workWords rc : Nat} {meta_ : JitEmitMeta}
    (h : WpEmitSpecRel progBs outCap workWords rc meta_ outBs') :
    JitWpEmitWorkRel progBs outCap workWords rc meta_ outBs' := by
  rcases h with ⟨-, hbody⟩
  unfold JitWpEmitWorkRel JitWpEmitMetaRel JitWpEmitMetaRelOf
  cases hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) with
  | none =>
    rw [hdec] at hbody
    by_cases hws : requiredWpWorkWords progBs.length ≤ workWords
    · simp only [hws, ↓reduceIte]; exact hbody
    · simp only [hws, ↓reduceIte]; exact Or.inr ⟨hbody.1, hbody.2, hbody⟩
  | some m =>
    rw [hdec] at hbody; dsimp only at hbody
    have hlenLt := decodeMod0_encodeBytesU8_len_lt hdec
    by_cases hhdr : headerOk m = true
    · simp only [hlenLt, hhdr, and_self, ↓reduceIte] at hbody ⊢
      by_cases hws : requiredWpWorkWords progBs.length ≤ workWords
      · simp only [hws, ↓reduceIte]
        have hnotLt : ¬ workWords < requiredWpWorkWords progBs.length := by omega
        simp only [hnotLt, ↓reduceIte] at hbody
        obtain ⟨htot, hout, hdep, hval, hrc⟩ := hbody
        refine ⟨hout, hdep, hval, ?_⟩
        by_cases hltMax : wpTotalX64Bytes m < wpMaxBytes
        · obtain ⟨bs, hcomp, hdat⟩ := wpSpecLowerModBytes_eq_jitWpCompileMod hhdr hltMax
          rw [hcomp]; dsimp only
          have hnotGe : ¬ wpMaxBytesSpec ≤ wpTotalBytesSpec m := by
            rw [wpTotalBytesSpec_eq]
            dsimp only [wpMaxBytesSpec, wpMaxBytes, jitMaxBytes] at *; omega
          simp only [hnotGe, ↓reduceIte] at hrc
          have htoList : bs.toList = wpSpecLowerModBytes m := by
            rw [byteArray_toList_eq_data_toList]; exact hdat
          have hsz : bs.size = wpTotalBytesSpec m := by
            rw [ByteArray.size, ← Array.length_toList, hdat, wpSpecLowerModBytes_length]
          refine ⟨by omega, ?_⟩
          by_cases hcap : bs.size ≤ outCap
          · have hnotCap : ¬ outCap < wpTotalBytesSpec m := by omega
            simp only [hcap, ↓reduceIte]; simp only [hnotCap, ↓reduceIte] at hrc
            refine ⟨hrc.1, ?_⟩
            rw [hsz, htoList, ← wpSpecLowerModBytes_length m]
            exact hrc.2
          · have hcapLt : outCap < wpTotalBytesSpec m := by omega
            simp only [hcap, ↓reduceIte]; simp only [hcapLt, ↓reduceIte] at hrc; exact hrc
        · have hgeMax : wpMaxBytesSpec ≤ wpTotalBytesSpec m := by
            rw [wpTotalBytesSpec_eq]
            dsimp only [wpMaxBytesSpec, wpMaxBytes, jitMaxBytes] at *; omega
          have herr : jitWpCompileMod m =
              .error "JitWpX64: invalid header or lowered code exceeds 32-bit branch range" := by
            unfold jitWpCompileMod; simp [hhdr, hltMax]
          rw [herr]; simp only [hgeMax, ↓reduceIte] at hrc; exact hrc
      · have hltWs : workWords < requiredWpWorkWords progBs.length := by omega
        simp only [hws, ↓reduceIte]; simp only [hltWs, ↓reduceIte] at hbody
        exact Or.inl hbody
    · have hhF : headerOk m = false := Bool.eq_false_iff.mpr hhdr
      simp only [hhF, Bool.false_eq_true, and_false, ↓reduceIte] at hbody ⊢
      by_cases hws : requiredWpWorkWords progBs.length ≤ workWords
      · simp only [hws, ↓reduceIte]; exact hbody
      · simp only [hws, ↓reduceIte]; exact Or.inr ⟨hbody.1, hbody.2, hbody⟩

/-! ## 6. Closed `QbeUnit`, Stage-T2 `NativeAbi`, `QbeCallSpec`, & `NativeProc` -/

/-- Verified 17-function Mode-V zero-SFI C0 `LQBA -> x86-64` emitter `QbeUnit`. -/
@[expose] public def jitWpX64EmitUnit : QbeUnit :=
  ⟨jitWpX64Emit_module, jitWpX64EmitEnv, jitWpX64EmitMod_ok⟩

/-- Exported C ABI entry symbol of `jitWpX64EmitUnit`. -/
@[expose] public def jitWpX64EmitExports : List Sym :=
  ["jitwpx64_emit"]

public theorem jitWpX64EmitMod_externs : jitWpX64EmitUnit.mod.externs = [] := rfl

public instance jitWpX64EmitMod_noStackAlloc : ModuleNoStackAlloc jitWpX64EmitUnit.mod :=
  ⟨by t_kernel_rfl⟩

/-- Pre-reified `FlatModule` for machine-free verified execution of `jitWpX64EmitUnit`. -/
@[expose] public def jitWpX64EmitFlatMod : FlatModule :=
  FlatModule.ofModule jitWpX64EmitUnit.mod

/-- Unified 6-arg Stage-T2 C ABI of
`jitwpx64_emit(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`:
- input `0`: raw `LQBA` wire bytes (`mod_ptr`, `mod_len`)
- scratch `0`: `outCap`-byte output code buffer (read back as `outs[0]`)
- scratch `1`: `8 * workWords`-byte `u64` workspace (`work_cap_bytes = .scratchLen 1`), first
  `32` bytes read back as `outs[1]` holding 4-word `JitEmitMeta` `[totalBytes, effOutLen,
  effMaxDepth, validHeader]`. -/
@[expose] public def jitWpX64EmitAbi (outCap workWords : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[outCap, 8 * workWords]
    #[(0, outCap), (1, 32)]

/-- Purely structural decidable input domain (`4 ≤ workWords` for the 32-byte metadata readback;
undersized workspaces cleanly return `status = 3` and invalid/oversize streams return `4`). -/
@[expose] public def jitWpX64EmitDom (outCap workWords : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (jitWpX64EmitAbi outCap workWords) maxNativeArenaBytes ins &&
      decide (4 ≤ workWords)

/-- Stage-T2 postcondition reading back `outs[0]` (`outCap` bytes) and `outs[1]` (`32`-byte
4-word `JitEmitMeta`), satisfying `JitWpEmitWorkRel`. -/
@[expose] public def jitWpX64EmitPost (outCap workWords : Nat) : NativePost :=
  fun ins obs =>
    obs.outs.size = 2 ∧
    obs.outs[0]!.length = outCap ∧
    obs.outs[1]!.length = 32 ∧
    JitWpEmitWorkRel ins[0]! outCap workWords obs.rc.toNat
      (decodeWpEmitMeta obs.outs[1]!) obs.outs[0]!

private theorem wp_maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by
  unfold maxNativeArenaBytes
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 40 < 64)

private theorem wp_bytes64_replicate_zero (n : Nat) :
    bytes64 (List.replicate n (0#64)) = List.replicate (8 * n) (0 : UInt8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show 8 * (n + 1) = 8 + 8 * n by omega,
      ← List.replicate_append_replicate, ← ih]; rfl

private theorem wp_array64_of_zero_bytes {p : BitVec 64} {n : Nat} (h : 8 * n ≤ 2 ^ 64)
    (m : Mem 64) (hm : Eq ((List.replicate (8 * n) (0 : UInt8)).At p) m) :
    array64 p (List.replicate n (0#64)) m := by
  rw [← hm, ← wp_bytes64_replicate_zero]
  exact array64_bytes p _ (by simpa using h)

private theorem wp_list_head_le {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    (xs[0]'(by omega)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _⟩
  · simp at h
  · simp

private theorem wp_array64_imp_bytes (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    m = (bytes64 xs).At a := by
  induction xs generalizing a m with
  | nil => rw [array64_nil, emp_iff] at hm; exact hm.trans (list_At_nil_eq_empty a).symm
  | cons x xs ih =>
    rw [array64_cons] at hm
    obtain ⟨m1, m2, rfl, _, rfl, hm2⟩ := sep_iff.mp hm
    have hm2' := ih (a + 8) (by simp at h; omega) hm2
    have hl : (Int.toBytes 8 x.toInt).length + (bytes64 xs).length ≤ 2 ^ 64 := by
      simp only [Int.toBytes_length, bytes64_length]; simp at h; omega
    rw [hm2']
    have hEq := List.At_append (Int.toBytes 8 x.toInt) (bytes64 xs) a hl
    rw [Int.toBytes_length] at hEq; exact hEq.symm

private theorem wp_loadBytes32_array64 {p : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h4 : 4 ≤ ws.length) (hm : (array64 p ws ⋆ R) m) :
    ∃ metaBs : List UInt8,
      metaBs.length = 32 ∧
      m.loadBytes p 32 = some metaBs ∧
      decodeWpEmitMeta metaBs = wpMetaOfWords ws := by
  match ws, h4 with
  | w0 :: w1 :: w2 :: w3 :: rest, _ =>
    have hsplit : array64 p (w0 :: w1 :: w2 :: w3 :: rest) =
        (array64 p [w0, w1, w2, w3] ⋆ array64 (p + BitVec.ofNat 64 (8 * 4)) rest) :=
      array64_append (xs := [w0, w1, w2, w3]) (ys := rest) p
    rw [hsplit] at hm
    have hm0 : (array64 p [w0, w1, w2, w3] ⋆
        (array64 (p + BitVec.ofNat 64 (8 * 4)) rest ⋆ R)) m := sep_ac hm
    have hm1 : (Eq ((bytes64 [w0, w1, w2, w3]).At p) ⋆
        (array64 (p + BitVec.ofNat 64 (8 * 4)) rest ⋆ R)) m :=
      sep_mono (fun _ h => (wp_array64_imp_bytes p [w0, w1, w2, w3] (by simp) h).symm) hm0
    have hlen32 : (bytes64 [w0, w1, w2, w3]).length = 32 := by
      simp [bytes64, Int.toBytes_length]
    have hload : m.loadBytes p 32 = some (bytes64 [w0, w1, w2, w3]) := by
      rw [← hlen32]; exact loadBytes_sep_At (by omega) hm1
    refine ⟨bytes64 [w0, w1, w2, w3], hlen32, hload, ?_⟩
    have hl0 : (Int.toBytes 8 w0.toInt).length = 8 := Int.toBytes_length 8 _
    have hl1 : (Int.toBytes 8 w1.toInt).length = 8 := Int.toBytes_length 8 _
    have hl2 : (Int.toBytes 8 w2.toInt).length = 8 := Int.toBytes_length 8 _
    have hl3 : (Int.toBytes 8 w3.toInt).length = 8 := Int.toBytes_length 8 _
    have hb : bytes64 [w0, w1, w2, w3] =
        Int.toBytes 8 w0.toInt ++
          (Int.toBytes 8 w1.toInt ++
            (Int.toBytes 8 w2.toInt ++ Int.toBytes 8 w3.toInt)) := by simp [bytes64]
    have ht0 : (bytes64 [w0, w1, w2, w3]).take 8 = Int.toBytes 8 w0.toInt := by
      rw [hb, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht1 : ((bytes64 [w0, w1, w2, w3]).drop 8).take 8 = Int.toBytes 8 w1.toInt := by
      rw [hb, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht2 : ((bytes64 [w0, w1, w2, w3]).drop 16).take 8 = Int.toBytes 8 w2.toInt := by
      rw [hb, ← List.append_assoc,
        List.drop_append_of_le_length (by simp [hl0, hl1]),
        List.drop_eq_nil_of_le (by simp [hl0, hl1]), List.nil_append,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have ht3 : ((bytes64 [w0, w1, w2, w3]).drop 24).take 8 = Int.toBytes 8 w3.toInt := by
      rw [hb, ← List.append_assoc, ← List.append_assoc,
        List.drop_append_of_le_length (by simp [hl0, hl1, hl2]),
        List.drop_eq_nil_of_le (by simp [hl0, hl1, hl2]), List.nil_append,
        List.take_of_length_le (by omega)]
    unfold decodeWpEmitMeta wpMetaOfWords
    rw [ht0, ht1, ht2, ht3,
      JitCommon.decodeU64LE_toBytes8, JitCommon.decodeU64LE_toBytes8,
      JitCommon.decodeU64LE_toBytes8, JitCommon.decodeU64LE_toBytes8]
    rfl

public theorem jitWpX64Emit_callSpec (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    QbeCallSpec jitWpX64EmitUnit "jitwpx64_emit" (jitWpX64EmitAbi outCap workWords)
      (jitWpX64EmitDom outCap workWords) (jitWpX64EmitPost outCap workWords) := by
  refine ⟨jitwpx64_emit_body,
    by simp [jitWpX64EmitUnit, jitWpX64Emit_module, jitWpX64Emit_fns, jitWpX64Backend_fns,
      jitwpx64_emit, nativeSig, jitWpX64EmitAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      jitWpX64EmitAbi, NativeAbi.ofArgs]; omega,
    fun ins hdom => by
      simp only [jitWpX64EmitDom, Bool.and_eq_true] at hdom; exact hdom.1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hmaxLt := wp_maxArena_lt_pow64
  simp only [jitWpX64EmitDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨harenaDom, _⟩ := hdom
  have hsum : (ins.toList.map List.length).sum + (outCap + 8 * workWords) ≤
      maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom harenaDom)
    simpa [jitWpX64EmitAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom harenaDom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, jitWpX64EmitAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by simpa [jitWpX64EmitAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  rcases scrBufs with _ | ⟨⟨po, out0⟩, _ | ⟨⟨pw, ws0⟩, scrRest⟩⟩
  · simp at hscr2
  · simp at hscr2
  have hrest : scrRest = [] := by simpa using hscr2
  subst hrest
  have hb0 : b0 = ins[0] := hinEq 0 (by omega)
  have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
  have hout0 : out0 = List.replicate outCap 0 :=
    hscrEq 0 (by simp [jitWpX64EmitAbi, NativeAbi.ofArgs])
  have hws0 : ws0 = List.replicate (8 * workWords) 0 :=
    hscrEq 1 (by simp [jitWpX64EmitAbi, NativeAbi.ofArgs])
  have hb0le : b0.length ≤ (ins.toList.map List.length).sum := by
    rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _
    exact wp_list_head_le (xs := ins.toList) (by simp; omega)
  have hlen0 : b0.length = (BitVec.ofNat 64 b0.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap : (BitVec.ofNat 64 out0.length).toNat = outCap := by
    rw [hout0, List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwcap : (BitVec.ofNat 64 ws0.length).toNat = 8 * workWords := by
    rw [hws0, List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm' : (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆
      array64 pw (List.replicate workWords (0#64)) ⋆ arenaMem inRest) m := by
    dsimp only [arenaMem] at hm; rw [sep_emp] at hm
    have hm2 : (Eq (ws0.At pw) ⋆ (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆ arenaMem inRest)) m :=
      sep_ac hm
    rw [hws0] at hm2
    have hm3 := sep_mono (wp_array64_of_zero_bytes (p := pw) (n := workWords) (by omega)) hm2
    exact sep_ac hm3
  simp only [jitWpX64EmitUnit, nativeArgs, evalNativeArg, jitWpX64EmitAbi, NativeAbi.ofArgs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine jitwpx64_emit_wp jitWpX64EmitEnv jitWpX64EmitEnv_has_validate_mod
    jitWpX64EmitEnv_has_load_le jitWpX64EmitEnv_has_pass1 jitWpX64EmitEnv_has_pass2
    _ m _ _
    ⟨b0, out0, List.replicate workWords (0#64), arenaMem inRest, hlen0,
      hcap.symm ▸ (by rw [hout0, List.length_replicate]), by simp [hw4],
      by simp [hwcap], by omega, by rw [hout0, List.length_replicate]; omega, by simp; omega,
      hm', ?_⟩
  intro rc outBs' ws' m' hlenWs hrel hmOut
  have hol : outBs'.length = outCap := by rw [hrel.1, hcap]
  have hwl : ws'.length = workWords := by simpa using hlenWs
  have hmOutFirst : (Eq (outBs'.At po) ⋆
      (Eq (b0.At p0) ⋆ array64 pw ws' ⋆ arenaMem inRest)) m' := sep_ac hmOut
  have hload0 : m'.loadBytes po outCap = some outBs' := by
    rw [← hol]; exact loadBytes_sep_At (by rw [hol]; omega) hmOutFirst
  have hmWsFirst : (array64 pw ws' ⋆
      (Eq (b0.At p0) ⋆ Eq (outBs'.At po) ⋆ arenaMem inRest)) m' := sep_ac hmOut
  obtain ⟨metaBs, hmetaLen, hload1, hmetaDec⟩ :=
    wp_loadBytes32_array64 (by omega : 4 ≤ ws'.length) hmWsFirst
  have hro : ArenaReadsOuts m' [(po, out0), (pw, ws0)]
      #[(0, outCap), (1, 32)] #[outBs', metaBs] := by
    refine ⟨rfl, fun k hk => ?_⟩
    match k with
    | 0 => simpa [List.getD] using hload0
    | 1 => simpa [List.getD] using hload1
    | k + 2 => have : k + 2 < 2 := hk; omega
  refine ⟨#[outBs', metaBs], hro, ?_⟩
  dsimp only [jitWpX64EmitPost]
  rw [hi0]
  change #[outBs', metaBs].size = 2 ∧ outBs'.length = outCap ∧ metaBs.length = 32 ∧
    JitWpEmitWorkRel b0 outCap workWords rc.toNat (decodeWpEmitMeta metaBs) outBs'
  rw [hmetaDec]
  refine ⟨rfl, hol, hmetaLen, ?_⟩
  have hrel' : WpEmitSpecRel b0 outCap workWords rc.toNat (wpMetaOfWords ws') outBs' := by
    simpa [hcap] using hrel
  exact wpEmitSpecRel_imp_jitWpEmitWorkRel hrel'

/-- Verified `NativeProc` for unified 6-arg Stage-T2 `jitwpx64_emit` (`4 ≤ workWords`). -/
@[expose] public def jitWpX64EmitProc (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    NativeProc where
  unit := jitWpX64EmitUnit
  fn := "jitwpx64_emit"
  abi := jitWpX64EmitAbi outCap workWords
  dom := jitWpX64EmitDom outCap workWords
  post := jitWpX64EmitPost outCap workWords
  spec := jitWpX64Emit_callSpec outCap workWords hw4

public instance (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    ModuleNoStackAlloc (jitWpX64EmitProc outCap workWords hw4).unit.mod :=
  jitWpX64EmitMod_noStackAlloc

public theorem jitWpX64EmitDom_of_fit {progBs : List UInt8} {outCap workWords : Nat}
    (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    jitWpX64EmitDom outCap workWords #[progBs] = true := by
  simp only [jitWpX64EmitDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, hw4⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, jitWpX64EmitAbi, NativeAbi.ofArgs]; omega
  · simp only [jitWpX64EmitAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

#assert_std3 encode_lowerWpMod_eq_wpSpecLowerModBytes
#assert_std3 wpSpecLowerModBytes_eq_jitWpCompileMod
#assert_std3 jitWpCompileMod_ok_text_eq
#assert_std3 wpEmitSpecRel_imp_jitWpEmitWorkRel
#assert_std3 jitWpX64Emit_callSpec

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
