/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Lower
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.ProofsEnc
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsDriver
public import LeanQbe.T.Examples.LeanKernel.Accel.JitCommon.MemLemmas
public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Byte-for-Byte Bridge & Arch-Free `NativeProc` for `JitX64.EmitC0` (`JitX64.EmitC0Bridge`)

Bridges the verified zero-ISA C0 emitter (`EmitC0.emitC0_module`, `EmitC0.emitC0Mod_ok`) to
`JitX64.Lower.jitCompileMod` / `jitCompileLqb0` and packages it as an arch-free `NativeProc`:
1. Exact layout-length and `List UInt8` byte-for-byte equivalence between
   `EmitC0.specLowerModBytes` and `JitX64.Lower.encodeJitInstrs (lowerMod m)`.
2. Totality over all modules `m` with `totalX64Bytes m < jitMaxBytes` (specifically `sfiWrap p`
   and `trapMod0`), plus exact `EmitC0.targetModOfBytes` <-> `jitCompileLqb0` alignment across
   valid headers, invalid headers (`trapMod0`), and undecodable streams (`decodeMod0 = none`).
3. Arch-free `emitC0Unit : QbeUnit`, `emitC0Mod_externs`, `emitC0Mod_noStackAlloc`,
   `emitC0ExecAbi`, `emitC0ExecDom`, `emitC0ExecPost`, `emitC0Exec_callSpec`, and `emitC0ExecProc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64.AsmV2 LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
open Kraken.X64

public section

/-! ## 1. Layout Length & List-Stream Encoding Helpers -/

public theorem slotDispBytesSpec_eq (r : Nat) :
    slotDispBytesSpec r = JitX64.slotDispBytes r := rfl

public theorem binOpBytesSpec_eq (ins : Instr0) :
    binOpBytesSpec ins = JitX64.binOpX64Bytes ins := by
  rfl

public theorem instrBodyBytesSpec_eq (ins : Instr0) :
    instrBodyBytesSpec ins = JitX64.instrBodyX64Bytes ins := by
  cases hk : opKind ins.op <;>
    simp [instrBodyBytesSpec, JitX64.instrBodyX64Bytes, hk, slotDispBytesSpec_eq, binOpBytesSpec_eq]

public theorem instrBytesSpec_eq (ins : Instr0) :
    instrBytesSpec ins = JitX64.instrX64Bytes ins := by
  simp [instrBytesSpec, JitX64.instrX64Bytes, jitFuelPrefixBytesSpec, JitX64.jitFuelPrefixBytes,
    instrBodyBytesSpec_eq]

public theorem fnPrologueBytesSpec_eq (fn : FlatFn0) :
    fnPrologueBytesSpec fn = JitX64.fnPrologueBytes fn := rfl

public theorem codeBytesSpec_eq : ∀ (code : List Instr0),
    codeBytesSpec code = JitX64.codeX64Bytes code
  | [] => rfl
  | ins :: rest => by
    simp [codeBytesSpec, JitX64.codeX64Bytes, instrBytesSpec_eq, codeBytesSpec_eq rest]

public theorem fnBytesSpec_eq (fn : FlatFn0) :
    fnBytesSpec fn = JitX64.fnX64Bytes fn := by
  simp [fnBytesSpec, JitX64.fnX64Bytes, fnPrologueBytesSpec_eq, codeBytesSpec_eq]

public theorem fnsBytesSpec_eq : ∀ (fns : List FlatFn0),
    fnsBytesSpec fns = JitX64.fnsX64Bytes fns
  | [] => rfl
  | fn :: rest => by
    simp [fnsBytesSpec, JitX64.fnsX64Bytes, fnBytesSpec_eq, fnsBytesSpec_eq rest]

public theorem fnStartOffAuxSpec_eq (acc : Nat) (fns : List FlatFn0) (fi : Nat) :
    fnStartOffAuxSpec acc fns fi = JitX64.fnStartOffAux acc fns fi := by
  induction fns generalizing acc fi with
  | nil => cases fi <;> rfl
  | cons fn rest ih =>
    cases fi with
    | zero => rfl
    | succ k =>
      simp only [fnStartOffAuxSpec, JitX64.fnStartOffAux, fnBytesSpec_eq]
      exact ih (acc + JitX64.fnX64Bytes fn) k

public theorem fnStartOffSpec_eq (m : FlatMod0) (fi : Nat) :
    fnStartOffSpec m fi = JitX64.fnStartOff m fi :=
  fnStartOffAuxSpec_eq JitX64.jitEntryStubBytes m.fns fi

public theorem pcOffsetAuxSpec_eq (acc : Nat) (code : List Instr0) (pc : Nat) :
    pcOffsetAuxSpec acc code pc = JitX64.pcOffsetAux acc code pc := by
  induction code generalizing acc pc with
  | nil => cases pc <;> rfl
  | cons ins rest ih =>
    cases pc with
    | zero => rfl
    | succ k =>
      simp only [pcOffsetAuxSpec, JitX64.pcOffsetAux, instrBytesSpec_eq]
      exact ih (acc + JitX64.instrX64Bytes ins) k

public theorem instrStartOffSpec_eq (m : FlatMod0) (fi pc : Nat) :
    instrStartOffSpec m fi pc = JitX64.instrStartOff m fi pc := by
  unfold instrStartOffSpec JitX64.instrStartOff
  cases hfn : getFn? m.fns fi with
  | none => exact fnStartOffSpec_eq m fi
  | some fn =>
    dsimp only
    rw [fnStartOffSpec_eq, fnPrologueBytesSpec_eq]
    exact pcOffsetAuxSpec_eq _ fn.code pc

public theorem totalBytesSpec_eq (m : FlatMod0) :
    totalBytesSpec m = JitX64.totalX64Bytes m := by
  simp [totalBytesSpec, JitX64.totalX64Bytes, jitEntryStubBytesSpec, JitX64.jitEntryStubBytes,
    fnsBytesSpec_eq]

/-- Pure list-returning sibling of `JitX64.encodeJitInstrsAux` for compositional proofs. -/
def encodeJitList (curOff : Nat) : List JitX64.JitInstr → Except String (List UInt8)
  | [] => .ok []
  | ji :: rest => do
    let bs ← JitX64.encodeJitInstr curOff ji
    let restBs ← encodeJitList (curOff + bs.length) rest
    pure (bs ++ restBs)

private theorem data_toList_pushBytes (buf : ByteArray) (bs : List UInt8) :
    (pushBytes buf bs).data.toList = buf.data.toList ++ bs := by
  induction bs generalizing buf with
  | nil => simp [pushBytes]
  | cons b rest ih =>
    simp only [pushBytes, List.foldl_cons] at ih ⊢
    rw [ih (buf.push b)]
    have hpush : (buf.push b).data.toList = buf.data.toList ++ [b] := by
      simp [ByteArray.push, Array.push]
    rw [hpush, List.append_assoc, List.cons_append, List.nil_append]

private theorem encodeJitInstrsAux_iff_encodeJitList :
    ∀ (xs : List JitX64.JitInstr) (curOff : Nat) (buf out : ByteArray),
      JitX64.encodeJitInstrsAux curOff xs buf = .ok out ↔
      ∃ tailBs, encodeJitList curOff xs = .ok tailBs ∧ out = pushBytes buf tailBs
  | [], curOff, buf, out => by
    constructor
    · intro h
      simp only [JitX64.encodeJitInstrsAux, Except.ok.injEq] at h
      exact ⟨[], rfl, by simp [pushBytes, h]⟩
    · rintro ⟨tailBs, h1, h2⟩
      simp only [encodeJitList, Except.ok.injEq] at h1
      subst h1; simp [JitX64.encodeJitInstrsAux, pushBytes, h2]
  | ji :: rest, curOff, buf, out => by
    constructor
    · intro h
      unfold JitX64.encodeJitInstrsAux at h
      dsimp only [bind, Except.bind] at h
      cases he : JitX64.encodeJitInstr curOff ji with
      | error _ => rw [he] at h; cases h
      | ok bs =>
        rw [he] at h; dsimp only at h
        obtain ⟨tailBs, ht, hout⟩ :=
          (encodeJitInstrsAux_iff_encodeJitList rest (curOff + bs.length)
            (pushBytes buf bs) out).mp h
        refine ⟨bs ++ tailBs, ?_, ?_⟩
        · simp only [encodeJitList, bind, Except.bind, pure, Except.pure, he, ht]
        · rw [hout]
          simp only [pushBytes, List.foldl_append]
    · rintro ⟨tailBs, h1, h2⟩
      unfold encodeJitList at h1
      dsimp only [bind, Except.bind, pure, Except.pure] at h1
      cases he : JitX64.encodeJitInstr curOff ji with
      | error _ => rw [he] at h1; cases h1
      | ok bs =>
        rw [he] at h1; dsimp only at h1
        cases hr : encodeJitList (curOff + bs.length) rest with
        | error _ => rw [hr] at h1; cases h1
        | ok restBs =>
          rw [hr] at h1; dsimp only at h1
          simp only [Except.ok.injEq] at h1
          subst h1
          unfold JitX64.encodeJitInstrsAux
          dsimp only [bind, Except.bind]
          rw [he]
          exact (encodeJitInstrsAux_iff_encodeJitList rest (curOff + bs.length)
            (pushBytes buf bs) out).mpr
              ⟨restBs, hr, by rw [h2]; simp [pushBytes, List.foldl_append]⟩

public theorem encodeJitInstrs_iff_encodeJitList (xs : List JitX64.JitInstr) (out : ByteArray) :
    JitX64.encodeJitInstrs xs = .ok out ↔
    ∃ tailBs, encodeJitList 0 xs = .ok tailBs ∧ out.data.toList = tailBs := by
  constructor
  · intro h
    obtain ⟨tailBs, he, rfl⟩ :=
      (encodeJitInstrsAux_iff_encodeJitList xs 0 ByteArray.empty out).mp h
    exact ⟨tailBs, he, by simp [data_toList_pushBytes]⟩
  · rintro ⟨tailBs, he, hdata⟩
    refine (encodeJitInstrsAux_iff_encodeJitList xs 0 ByteArray.empty out).mpr ⟨tailBs, he, ?_⟩
    apply ByteArray.ext
    apply Array.ext'
    simpa [data_toList_pushBytes] using hdata

private theorem encodeJitList_step {curOff : Nat} {ji : JitX64.JitInstr}
    {rest : List JitX64.JitInstr} {bs restBs : List UInt8}
    (h1 : JitX64.encodeJitInstr curOff ji = .ok bs)
    (h2 : encodeJitList (curOff + bs.length) rest = .ok restBs) :
    encodeJitList curOff (ji :: rest) = .ok (bs ++ restBs) := by
  simp only [encodeJitList, bind, Except.bind, pure, Except.pure, h1, h2]

private theorem encodeJitList_append :
    ∀ (xs ys : List JitX64.JitInstr) (curOff : Nat) (bs1 bs2 : List UInt8),
      encodeJitList curOff xs = .ok bs1 →
      encodeJitList (curOff + bs1.length) ys = .ok bs2 →
      encodeJitList curOff (xs ++ ys) = .ok (bs1 ++ bs2)
  | [], ys, curOff, bs1, bs2, h1, h2 => by
    simp only [encodeJitList, Except.ok.injEq] at h1
    subst h1; simpa using h2
  | x :: xs, ys, curOff, bs1, bs2, h1, h2 => by
    unfold encodeJitList at h1
    dsimp only [bind, Except.bind, pure, Except.pure] at h1
    cases hx : JitX64.encodeJitInstr curOff x with
    | error _ => rw [hx] at h1; cases h1
    | ok bx =>
      rw [hx] at h1; dsimp only at h1
      cases hr : encodeJitList (curOff + bx.length) xs with
      | error _ => rw [hr] at h1; cases h1
      | ok rx =>
        rw [hr] at h1; dsimp only at h1
        simp only [Except.ok.injEq] at h1
        subst h1
        have h2' : encodeJitList (curOff + bx.length + rx.length) ys = .ok bs2 := by
          simpa [List.length_append, Nat.add_assoc] using h2
        have happ := encodeJitList_append xs ys (curOff + bx.length) rx bs2 hr h2'
        rw [List.cons_append, List.append_assoc]
        exact encodeJitList_step hx happ

/-! ## 2. Per-Instruction Encoding Bridge -/

private theorem u64LeBytes_append_drop8 (val : Nat) :
    ∀ k, u64LeBytes val (k + 1) = UInt8.ofNat (val % 256) :: u64LeBytes (val / 256) k
  | _ => rfl

private theorem u64LeBytes_mod_pow32 (x : Nat) :
    u64LeBytes (x % 2 ^ 32) 4 = u64LeBytes x 4 := by
  apply List.ext_getElem (by simp [u64LeBytes_length])
  intro i hi1 hi2
  simp only [u64LeBytes_length] at hi1
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;>
    · simp only [u64LeBytes, List.getElem_cons_zero, List.getElem_cons_succ, UInt8.ofNat]
      congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.div_div_eq_div_mul]; try omega

private theorem u32LE_eq (bv : BitVec 32) :
    Amd64.AsmV2.u32LE bv = u64LeBytes bv.toNat 4 := by
  simp only [Amd64.AsmV2.u32LE, u64LeBytes]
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

private theorem encodeImm_bitVec32 (bv : BitVec 32) :
    Amd64.AsmV2.encodeImm (Amd64.AsmV2.Imm.u32 bv) = u64LeBytes bv.toNat 4 :=
  u32LE_eq bv

private theorem encodeImm_bitVec8 (bv : BitVec 8) :
    Amd64.AsmV2.encodeImm (Amd64.AsmV2.Imm.u8 bv) = u64LeBytes bv.toNat 1 := by
  simp only [Amd64.AsmV2.encodeImm, Amd64.AsmV2.u8, u64LeBytes, UInt8.ofNat]
  congr 3; exact (Nat.mod_eq_of_lt bv.isLt).symm

private theorem int64_ofNat_toInt_small' {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem int64_ofInt_toInt_small' {v : Int} (hlo : -(2 ^ 63 : Int) ≤ v)
    (hhi : v < 2 ^ 63) : (Int64.ofInt v).toInt = v := by
  change (Int64.ofInt v).toBitVec.toInt = v
  rw [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem checkSignedBits_32_ok' {v : Int} (name : String)
    (hlo : -(2 ^ 31 : Int) ≤ v) (hhi : v < 2 ^ 31) :
    checkSignedBits name 32 v = .ok (BitVec.ofInt 32 v) := by
  unfold checkSignedBits
  have h1 : (-(Int.ofNat (1 <<< (32 - 1))) : Int) = -(2 ^ 31 : Int) := by decide
  have h2 : (Int.ofNat ((1 <<< (32 - 1)) - 1) : Int) = 2 ^ 31 - 1 := by decide
  rw [h1, h2]
  have hf1 : decide (v < -(2 ^ 31 : Int)) = false := decide_eq_false (by omega)
  have hf2 : decide (v > 2 ^ 31 - 1) = false := decide_eq_false (by omega)
  simp only [hf1, hf2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem resolveDisp_r15_bytes (r : Nat) :
    ∃ d : Disp,
      resolveDisp .r15 (.int64 (Int64.ofNat (JitX64.slotOff r))) = .ok d ∧
      dispMod d = BitVec.ofNat 2 (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 2) ∧
      dispBytes d = u64LeBytes (8 * (r % 256))
        (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 4) := by
  let k : Nat := r % 256
  have hkLt : k < 256 := Nat.mod_lt _ (by decide)
  have htoInt : (Int64.ofNat (JitX64.slotOff r)).toInt = (8 * (k : Int)) := by
    change (Int64.ofNat (8 * k)).toInt = _
    rw [int64_ofNat_toInt_small' (by omega)]; omega
  unfold resolveDisp
  dsimp only [evalConstInt, bind, Except.bind]
  rw [htoInt, checkSignedBits_32_ok' "disp32" (by omega) (by omega)]
  by_cases h0 : k = 0
  · have hd0 : (BitVec.ofInt 32 (8 * (k : Int)) == 0#32) = true := by rw [h0]; decide
    have hk0 : (r % 256 == 0) = true := beq_iff_eq.mpr h0
    simp only [hd0, hk0, ↓reduceIte]
    exact ⟨.none, rfl, rfl, rfl⟩
  · have hne0 : BitVec.ofInt 32 (8 * (k : Int)) ≠ 0#32 := by
      intro h
      have hn := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofInt] at hn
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
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
          omega
        rw [u8, hbv]; simp [UInt8.ofNat]
      refine ⟨.disp8 (BitVec.ofInt 8 (8 * (k : Int))), rfl, rfl, ?_⟩
      simp only [dispBytes, hdisp8, u64LeBytes]
      rfl
    · have hc2 : decide (8 * (k : Int) ≤ 127) = false := decide_eq_false (by omega)
      have hk15 : ¬ r % 256 ≤ 15 := h15
      simp only [hc2, Bool.and_false, Bool.false_eq_true, hk15, ↓reduceIte]
      refine ⟨.disp32 (BitVec.ofInt 32 (8 * (k : Int))), rfl, rfl, ?_⟩
      simp only [dispBytes, u32LE_eq]
      congr 1
      rw [BitVec.toNat_ofInt]
      change (8 * (k : Int) % (2 ^ 32 : Int)).toNat = 8 * k
      omega

private theorem specRel32_eq_ofInt32 (fromOff len toOff : Nat)
    (hlo : -(2 ^ 31 : Int) ≤ (toOff : Int) - ((fromOff + len : Nat) : Int))
    (hhi : (toOff : Int) - ((fromOff + len : Nat) : Int) < 2 ^ 31) :
    u64LeBytes (BitVec.ofInt 32 ((toOff : Int) - ((fromOff + len : Nat) : Int))).toNat 4 =
      specRel32 fromOff len toOff := by
  have h : (BitVec.ofInt 32 ((toOff : Int) - ((fromOff + len : Nat) : Int))).toNat =
      (BitVec.ofNat 64 toOff - BitVec.ofNat 64 (fromOff + len)).toNat % 2 ^ 32 := by
    rw [BitVec.toNat_ofInt, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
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
  unfold specRel32
  rw [h, u64LeBytes_mod_pow32]

private theorem encode_iJmpRel_eq {curOff fromOff toOff : Nat}
    (hf : fromOff + 5 ≤ JitX64.jitMaxBytes) (ht : toOff ≤ JitX64.jitMaxBytes) :
    JitX64.encodeJitInstr curOff (JitX64.iJmpRel fromOff toOff) =
      .ok (0xE9 :: specRel32 fromOff 5 toOff) := by
  have hget : (#[].getD 0 false) = false := rfl
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken
    JitX64.iJmpRel rawInstr
  dsimp only [isRelBranchInstr, extractRelLabel?, evalConstInt, Except.map,
    LeanQbe.T.Asm.RelaxChoices.allRel32, LeanQbe.T.Asm.RelaxChoices.isShortBranch,
    resolveBranchPacket, bind, Except.bind, pure, Except.pure]
  have hto : (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))).toInt =
      (toOff : Int) - ((fromOff + 5 : Nat) : Int) :=
    int64_ofInt_toInt_small' (by dsimp only [JitX64.jitMaxBytes] at *; omega)
      (by dsimp only [JitX64.jitMaxBytes] at *; omega)
  simp only [hget, Bool.false_eq_true, ↓reduceIte]
  rw [hto, checkSignedBits_32_ok' "near branch"
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [encodeImm_bitVec32, specRel32_eq_ofInt32 fromOff 5 toOff
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  rfl

private theorem encode_iCallRel_eq {curOff fromOff toOff : Nat}
    (hf : fromOff + 5 ≤ JitX64.jitMaxBytes) (ht : toOff ≤ JitX64.jitMaxBytes) :
    JitX64.encodeJitInstr curOff (JitX64.iCallRel fromOff toOff) =
      .ok (0xE8 :: specRel32 fromOff 5 toOff) := by
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken
    JitX64.iCallRel rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, extractRelLabel?, evalConstInt, Except.map,
    bind, Except.bind]
  have hto : (Int64.ofInt ((toOff : Int) - ((fromOff + 5 : Nat) : Int))).toInt =
      (toOff : Int) - ((fromOff + 5 : Nat) : Int) :=
    int64_ofInt_toInt_small' (by dsimp only [JitX64.jitMaxBytes] at *; omega)
      (by dsimp only [JitX64.jitMaxBytes] at *; omega)
  rw [hto, checkSignedBits_32_ok' "call rel32"
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [encodeImm_bitVec32, specRel32_eq_ofInt32 fromOff 5 toOff
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  rfl

private theorem encode_iJccRel_z_eq {curOff toOff : Nat}
    (hc : curOff + 6 ≤ JitX64.jitMaxBytes) (ht : toOff ≤ JitX64.jitMaxBytes) :
    JitX64.encodeJitInstr curOff (JitX64.iJccRel .z toOff) =
      .ok ([0x0F, 0x84] ++ specRel32 curOff 6 toOff) := by
  have hem : ("L".isEmpty) = false := rfl
  have hget : (#[].getD 0 false) = false := rfl
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken
    JitX64.jitInstrLookup JitX64.iJccRel
  dsimp only [isRelBranchInstr, LeanQbe.T.Asm.RelaxChoices.allRel32,
    LeanQbe.T.Asm.RelaxChoices.isShortBranch, resolveBranchPacket,
    bind, Except.bind, pure, Except.pure]
  simp only [hem, hget, Bool.false_eq_true, ↓reduceIte]
  rw [checkSignedBits_32_ok' "near branch"
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [encodeImm_bitVec32, specRel32_eq_ofInt32 curOff 6 toOff
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  rfl

private theorem encode_iJccRel_nz_eq {curOff toOff : Nat}
    (hc : curOff + 6 ≤ JitX64.jitMaxBytes) (ht : toOff ≤ JitX64.jitMaxBytes) :
    JitX64.encodeJitInstr curOff (JitX64.iJccRel .nz toOff) =
      .ok ([0x0F, 0x85] ++ specRel32 curOff 6 toOff) := by
  have hem : ("L".isEmpty) = false := rfl
  have hget : (#[].getD 0 false) = false := rfl
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken
    JitX64.jitInstrLookup JitX64.iJccRel
  dsimp only [isRelBranchInstr, LeanQbe.T.Asm.RelaxChoices.allRel32,
    LeanQbe.T.Asm.RelaxChoices.isShortBranch, resolveBranchPacket,
    bind, Except.bind, pure, Except.pure]
  simp only [hem, hget, Bool.false_eq_true, ↓reduceIte]
  rw [checkSignedBits_32_ok' "near branch"
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [encodeImm_bitVec32, specRel32_eq_ofInt32 curOff 6 toOff
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  rfl

private theorem encode_iJccRel_c_eq {curOff toOff : Nat}
    (hc : curOff + 6 ≤ JitX64.jitMaxBytes) (ht : toOff ≤ JitX64.jitMaxBytes) :
    JitX64.encodeJitInstr curOff (JitX64.iJccRel .c toOff) =
      .ok ([0x0F, 0x82] ++ specRel32 curOff 6 toOff) := by
  have hem : ("L".isEmpty) = false := rfl
  have hget : (#[].getD 0 false) = false := rfl
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken
    JitX64.jitInstrLookup JitX64.iJccRel
  dsimp only [isRelBranchInstr, LeanQbe.T.Asm.RelaxChoices.allRel32,
    LeanQbe.T.Asm.RelaxChoices.isShortBranch, resolveBranchPacket,
    bind, Except.bind, pure, Except.pure]
  simp only [hem, hget, Bool.false_eq_true, ↓reduceIte]
  rw [checkSignedBits_32_ok' "near branch"
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  dsimp only [encodePacket, encodeSpine, encodeMemAddr, encodeRm]
  rw [encodeImm_bitVec32, specRel32_eq_ofInt32 curOff 6 toOff
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)]
  rfl

private theorem specR15Op_eq_packet (ic : String) (opc reg3 : Nat) (hopc : opc < 256)
    (hreg : reg3 < 8) (d : Disp) (r : Nat)
    (hm : dispMod d = BitVec.ofNat 2 (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 2))
    (hb : dispBytes d = u64LeBytes (8 * (r % 256))
      (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 4)) :
    encodePacket
      { iclass := ic, spine := .legacy false false (some (true, false, false, true)),
        opcodes := [UInt8.ofNat opc],
        modrm? := some (BitVec.ofNat 3 reg3, .mem (.baseDisp .r15 d)) } =
      specR15Op opc reg3 r := by
  have hr1 : (Reg64.r15 == Reg64.rsp) = false := rfl
  have hr2 : (Reg64.r15 == Reg64.r12) = false := rfl
  simp only [encodePacket, encodeSpine, mkRexByte, encodeRm, encodeMemAddr,
    Amd64.AsmV2.encodeImm, mkModRM, hm, hb, specR15Op, hr1, hr2, Bool.or_self,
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

private theorem resolveReg64_low (w : Width) (r : Reg64) :
    resolveReg64 (Reg.low r w) = .ok r := by
  cases r <;> rfl

private theorem resolveMemAddr_r15 (r : Nat) :
    ∃ d : Disp,
      (∀ (rr : Nat → ConstExpr → Except String (BitVec 32)) (len : Nat),
        resolveMemAddr rr len (addrBase .r15 (JitX64.slotOff r)) = .ok (.baseDisp .r15 d)) ∧
      dispMod d = BitVec.ofNat 2 (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 2) ∧
      dispBytes d = u64LeBytes (8 * (r % 256))
        (if r % 256 == 0 then 0 else if r % 256 ≤ 15 then 1 else 4) := by
  obtain ⟨d, hd, hm, hb⟩ := resolveDisp_r15_bytes r
  refine ⟨d, fun rr len => ?_, hm, hb⟩
  unfold resolveMemAddr addrBase
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [hd]

private theorem encode_iLoad64_r15_eq (curOff : Nat) (dst : Reg64) (r : Nat)
    (hlo : regHi1 dst = false) :
    JitX64.encodeJitInstr curOff (JitX64.iLoad64 dst .r15 (JitX64.slotOff r)) =
      .ok (specR15Op 0x8B (regLo3 dst).toNat r) := by
  obtain ⟨d, hma, hm, hb⟩ := resolveMemAddr_r15 r
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken JitX64.iLoad64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    r64, bind, Except.bind, pure, Except.pure]
  rw [resolveReg64_low .W64 dst]; dsimp only
  simp only [hma]
  have hw64 : (Width.W64 == Width.W8) = false := rfl
  dsimp only [mkLegacySpine, addrRexXB]
  simp only [hw64, hlo, Amd64.AsmV2.mkRex?, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  have hbv : BitVec.ofNat 3 (regLo3 dst).toNat = regLo3 dst := by
    apply BitVec.eq_of_toNat_eq; simp
  have hp := specR15Op_eq_packet "MOV" 0x8B (regLo3 dst).toNat (by decide)
    (regLo3 dst).isLt d r hm hb
  rw [hbv] at hp
  exact congrArg Except.ok hp

private theorem encode_iStore64_r15_eq (curOff : Nat) (src : Reg64) (r : Nat)
    (hlo : regHi1 src = false) :
    JitX64.encodeJitInstr curOff (JitX64.iStore64 .r15 src (JitX64.slotOff r)) =
      .ok (specR15Op 0x89 (regLo3 src).toNat r) := by
  obtain ⟨d, hma, hm, hb⟩ := resolveMemAddr_r15 r
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken JitX64.iStore64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveRm, r64, bind, Except.bind, pure, Except.pure]
  simp only [hma, resolveReg64_low .W64 src]
  have hw64 : (Width.W64 == Width.W8) = false := rfl
  dsimp only [mkLegacySpine, addrRexXB]
  simp only [hw64, hlo, Amd64.AsmV2.mkRex?, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte]
  have hbv : BitVec.ofNat 3 (regLo3 src).toNat = regLo3 src := by
    apply BitVec.eq_of_toNat_eq; simp
  have hp := specR15Op_eq_packet "MOV" 0x89 (regLo3 src).toNat (by decide)
    (regLo3 src).isLt d r hm hb
  rw [hbv] at hp
  exact congrArg Except.ok hp

private theorem encode_iLeaOff64_r15_eq (curOff : Nat) (dst : Reg64) (r : Nat)
    (hlo : regHi1 dst = false) :
    JitX64.encodeJitInstr curOff (JitX64.iLeaOff64 dst .r15 (JitX64.slotOff r)) =
      .ok (specR15Op 0x8D (regLo3 dst).toNat r) := by
  obtain ⟨d, hma, hm, hb⟩ := resolveMemAddr_r15 r
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken JitX64.iLeaOff64 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, withRipEst,
    r64, bind, Except.bind, pure, Except.pure]
  have hw8 : (Width.W64 == Width.W8) = false := rfl
  rw [resolveReg64_low .W64 dst]; dsimp only
  simp only [hw8, Bool.false_eq_true, ↓reduceIte, hma]
  dsimp only [mkLegacySpine, addrRexXB]
  simp only [hlo, Amd64.AsmV2.mkRex?, Bool.or_false]
  have hbv : BitVec.ofNat 3 (regLo3 dst).toNat = regLo3 dst := by
    apply BitVec.eq_of_toNat_eq; simp
  have hp := specR15Op_eq_packet "LEA" 0x8D (regLo3 dst).toNat (by decide)
    (regLo3 dst).isLt d r hm hb
  rw [hbv] at hp
  exact congrArg Except.ok hp

private theorem encode_iMovImm32_eq (curOff : Nat) (dst : Reg64) (n : Nat) :
    JitX64.encodeJitInstr curOff (JitX64.iMovImm32 dst n) =
      .ok ((if regHi1 dst then [0x41] else []) ++
        [UInt8.ofNat (0xB8 + (regLo3 dst).toNat)] ++ u64LeBytes (n % u32Mod) 4) := by
  have hnLt : n % u32Mod < 2 ^ 63 := by dsimp only [u32Mod]; omega
  have hto : (Int64.ofNat (n % u32Mod)).toInt = ((n % u32Mod : Nat) : Int) :=
    int64_ofNat_toInt_small' hnLt
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken JitX64.iMovImm32 rawInstr
  dsimp only [isRelBranchInstr, isRelCallInstr, encodeNonBranchPacket, encodeMovOp, withRipEst,
    resolveImmVal, evalConstInt, r32, bind, Except.bind, pure, Except.pure]
  rw [resolveReg64_low .W32 dst]; dsimp only
  have hw1 : (Width.W32 == Width.W64) = false := rfl
  have hw2 : (Width.W32 == Width.W8) = false := rfl
  have hw3 : (Width.W32 == Width.W16) = false := rfl
  simp only [hw1, hw2, hw3, Bool.false_and, Bool.false_eq_true, Bool.or_self,
    ↓reduceIte, Amd64.AsmV2.mkRex?, mkImmWidth, encodePacket, encodeSpine, mkRexByte,
    encodeImm_bitVec32, hto]
  have hbw : (BitVec.setWidth 32 (BitVec.ofInt 64 ((n % u32Mod : Nat) : Int))).toNat =
      n % u32Mod := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    change ((n % u32Mod : Int) % (2 ^ 64 : Int)).toNat % 2 ^ 32 = n % u32Mod
    dsimp only [u32Mod]; omega
  rw [hbw]
  cases hhi : regHi1 dst <;> simp

private theorem encode_iMovImm32_lo_eq (curOff : Nat) (dst : Reg64) (n : Nat)
    (hlo : regHi1 dst = false) :
    JitX64.encodeJitInstr curOff (JitX64.iMovImm32 dst n) =
      .ok (UInt8.ofNat (0xB8 + (regLo3 dst).toNat) :: u64LeBytes (n % u32Mod) 4) := by
  simpa [hlo] using encode_iMovImm32_eq curOff dst n

private theorem specRel32_add (fromOff len k : Nat) (hk : k < 2 ^ 64) :
    specRel32 fromOff len (fromOff + len + k) = u64LeBytes k 4 := by
  unfold specRel32
  have h : (BitVec.ofNat 64 (fromOff + len + k) - BitVec.ofNat 64 (fromOff + len)).toNat = k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [h]

private theorem specR15Op_eq_nil_drop (opc reg3 r : Nat) :
    3 + JitX64.slotDispBytes r = (specR15Op opc reg3 r).length := by
  rw [specR15Op_length, slotDispBytesSpec_eq]

private def allRaw : List JitX64.JitInstr → Bool
  | [] => true
  | .raw _ :: rest => allRaw rest
  | .jcc _ _ :: _ => false

private theorem except_bytes_of_beq {a : Except String (List UInt8)} {bs : List UInt8}
    (h : (match a with | .ok x => x == bs | .error _ => false) = true) :
    a = .ok bs := by
  cases a with
  | error _ => cases h
  | ok x => exact congrArg Except.ok (beq_iff_eq.mp h)

private theorem encodeJitInstr_indep_of_raw' (ins : Instr) (cur : Nat) :
    JitX64.encodeJitInstr cur (.raw ins) = JitX64.encodeJitInstr 0 (.raw ins) := by
  unfold JitX64.encodeJitInstr encodeDirectiveAt JitX64.jitInstrToKraken JitX64.jitInstrLookup
  rfl

private theorem encodeJitList_allRaw_indep :
    ∀ (xs : List JitX64.JitInstr) (cur : Nat),
      allRaw xs = true → encodeJitList cur xs = encodeJitList 0 xs
  | [], _, _ => rfl
  | .jcc _ _ :: _, _, h => by simp [allRaw] at h
  | .raw ins :: rest, cur, h => by
    simp only [allRaw] at h
    unfold encodeJitList
    rw [encodeJitInstr_indep_of_raw' ins cur]
    cases he : JitX64.encodeJitInstr 0 (.raw ins) with
    | error _ => rfl
    | ok bs =>
      simp only [bind, Except.bind]
      rw [encodeJitList_allRaw_indep rest (cur + bs.length) h,
        encodeJitList_allRaw_indep rest (0 + bs.length) h]

private theorem encodeJitInstr_raw_beq {ins : Instr} {bs : List UInt8}
    (cur : Nat)
    (h : (match JitX64.encodeJitInstr 0 (.raw ins) with
          | .ok x => x == bs | .error _ => false) = true) :
    JitX64.encodeJitInstr cur (.raw ins) = .ok bs :=
  (encodeJitInstr_indep_of_raw' ins cur).trans (except_bytes_of_beq h)

private theorem encodeJitList_raw_beq {xs : List JitX64.JitInstr} {bs : List UInt8}
    (cur : Nat) (hraw : allRaw xs = true)
    (h : (match encodeJitList 0 xs with | .ok x => x == bs | .error _ => false) = true) :
    encodeJitList cur xs = .ok bs :=
  (encodeJitList_allRaw_indep xs cur hraw).trans (except_bytes_of_beq h)

private theorem encodeJitList_nil (cur : Nat) : encodeJitList cur [] = .ok [] := rfl

private theorem encodeJitList_last {cur : Nat} {ji : JitX64.JitInstr} {bs1 : List UInt8}
    (h1 : JitX64.encodeJitInstr cur ji = .ok bs1) :
    encodeJitList cur [ji] = .ok bs1 := by
  simpa using encodeJitList_step h1 (encodeJitList_nil (cur + bs1.length))

macro "step_off" : tactic =>
  `(tactic| (try simp only [List.length_cons, List.length_nil, List.length_append,
    specRel32_length, u64LeBytes_length, specR15Op_length]; try omega))

private theorem encodeJitList_step' {cur cur2 : Nat} {ji : JitX64.JitInstr}
    {rest : List JitX64.JitInstr} {bs1 bs2 : List UInt8}
    (h1 : JitX64.encodeJitInstr cur ji = .ok bs1)
    (h2 : encodeJitList cur2 rest = .ok bs2)
    (hcur : cur + bs1.length = cur2 := by step_off) :
    encodeJitList cur (ji :: rest) = .ok (bs1 ++ bs2) := by
  subst hcur; exact encodeJitList_step h1 h2

private theorem encodeJitList_append' {cur cur2 : Nat} {xs ys : List JitX64.JitInstr}
    {bs1 bs2 : List UInt8}
    (h1 : encodeJitList cur xs = .ok bs1)
    (h2 : encodeJitList cur2 ys = .ok bs2)
    (hcur : cur + bs1.length = cur2 := by step_off) :
    encodeJitList cur (xs ++ ys) = .ok (bs1 ++ bs2) := by
  subst hcur; exact encodeJitList_append xs ys cur bs1 bs2 h1 h2

private theorem encode_lowerEntryStub (m : FlatMod0) :
    encodeJitList 0 (JitX64.lowerEntryStub m) = .ok (specEntryStubBytes m.outLen m.maxDepth) := by
  let p0a : List JitX64.JitInstr :=
    [ JitX64.iPush .rbx, JitX64.iPush .rbp, JitX64.iPush .r12
    , JitX64.iPush .r13, JitX64.iPush .r14, JitX64.iPush .r15 ]
  let p0b : List JitX64.JitInstr :=
    [ JitX64.iMovReg64 .rbx .rdx, JitX64.iMovReg64 .rbp .rcx
    , JitX64.iMovReg64 .r14 .r8, JitX64.iStore64 .r14 .r9 8
    , JitX64.iLeaOff64 .r15 .r14 JitX64.jitFrameHdrBytes ]
  let pm : List JitX64.JitInstr := [JitX64.iMovImm32 .r12 (m.maxDepth % u32Mod)]
  let p1 : List JitX64.JitInstr :=
    [ JitX64.iMovReg64 .r13 .rsp, JitX64.iMovReg64 .rdx .rbx
    , JitX64.iMovReg64 .rcx .rsi, JitX64.iCmpImm0 .rcx
    , JitX64.iJccRel .z JitX64.jitZeroSetupOff ]
  let p2 : List JitX64.JitInstr :=
    [ JitX64.iLoad8Z .rax .rdi 0, JitX64.iStore8 .rdx .rax 0
    , JitX64.iAddImm64 .rdi 1, JitX64.iAddImm64 .rdx 1
    , JitX64.iSubImm64 .rcx 1, JitX64.iJmpRel 70 JitX64.jitCopyLoopOff ]
  let p3a : List JitX64.JitInstr :=
    [ JitX64.iMovReg64 .rcx .rbp, JitX64.iSubReg64 .rcx .rsi
    , JitX64.iMovImm32 .rax 0, JitX64.iCmpImm0 .rcx
    , JitX64.iJccRel .z JitX64.jitAbiInitOff ]
  let p3b : List JitX64.JitInstr :=
    [ JitX64.iStore8 .rdx .rax 0, JitX64.iAddImm64 .rdx 1
    , JitX64.iSubImm64 .rcx 1, JitX64.iJmpRel 106 JitX64.jitZeroLoopOff ]
  let p4a : List JitX64.JitInstr :=
    [ JitX64.iStoreImm64 .r15 0 0, JitX64.iStore64 .r15 .rsi 8
    , JitX64.iStore64 .r15 .rsi 16 ]
  let po : List JitX64.JitInstr := [JitX64.iMovImm32 .rax (m.outLen % u32Mod)]
  let p4b : List JitX64.JitInstr :=
    [ JitX64.iStore64 .r15 .rax 24, JitX64.iAddReg64 .rax .rsi
    , JitX64.iStore64 .r15 .rax 32, JitX64.iMovReg64 .rdx .rbp
    , JitX64.iSubReg64 .rdx .rax, JitX64.iStore64 .r15 .rdx 40
    , JitX64.iCallRel 152 JitX64.jitEntryStubBytes ]
  let p5 : List JitX64.JitInstr :=
    [ JitX64.iStoreImm64 .r14 0 0, JitX64.iPop .r15, JitX64.iPop .r14
    , JitX64.iPop .r13, JitX64.iPop .r12, JitX64.iPop .rbp, JitX64.iPop .rbx
    , JitX64.iRet ]
  let p6a : List JitX64.JitInstr :=
    [ JitX64.iStoreImm64 .r14 0 1, JitX64.iMovImm32 .rax 0
    , JitX64.iMovReg64 .rsp .r13 ]
  let p6b : List JitX64.JitInstr :=
    [ JitX64.iPop .r15, JitX64.iPop .r14, JitX64.iPop .r13
    , JitX64.iPop .r12, JitX64.iPop .rbp, JitX64.iPop .rbx, JitX64.iRet ]
  let p7a : List JitX64.JitInstr :=
    [ JitX64.iStoreImm64 .r14 0 2, JitX64.iMovImm32 .rax 0
    , JitX64.iMovReg64 .rsp .r13 ]
  let p7b : List JitX64.JitInstr := p6b
  have h0a : encodeJitList 0 p0a = .ok
      [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57] :=
    except_bytes_of_beq rfl
  have h0b : encodeJitList 10 p0b = .ok
      [0x48, 0x89, 0xD3, 0x48, 0x89, 0xCD, 0x4D, 0x89, 0xC6,
       0x4D, 0x89, 0x4E, 0x08, 0x4D, 0x8D, 0x7E, 0x10] :=
    except_bytes_of_beq rfl
  have hmid : encodeJitList 27 pm =
      .ok ([0x41, 0xBC] ++ u64LeBytes (m.maxDepth % u32Mod) 4) := by
    have hm := encode_iMovImm32_eq 27 .r12 (m.maxDepth % u32Mod)
    have hhi : regHi1 .r12 = true := rfl
    have hbc : UInt8.ofNat (0xB8 + (regLo3 Reg64.r12).toNat) = 0xBC := rfl
    have hmod : (m.maxDepth % u32Mod) % u32Mod = m.maxDepth % u32Mod := by
      dsimp only [u32Mod]; exact Nat.mod_mod _ _
    rw [hhi, hbc, hmod] at hm
    simpa [List.cons_append] using encodeJitList_last hm
  have hs1 : encodeJitList 33 p1 = .ok
      [0x49, 0x89, 0xE5, 0x48, 0x89, 0xDA, 0x48, 0x89, 0xF1, 0x48, 0x83, 0xF9, 0x00,
       0x0F, 0x84, 0x17, 0x00, 0x00, 0x00] :=
    except_bytes_of_beq rfl
  have hs2 : encodeJitList 52 p2 = .ok
      [0x48, 0x0F, 0xB6, 0x07, 0x88, 0x02, 0x48, 0x83, 0xC7, 0x01,
       0x48, 0x83, 0xC2, 0x01, 0x48, 0x83, 0xE9, 0x01, 0xE9, 0xDF, 0xFF, 0xFF, 0xFF] :=
    except_bytes_of_beq rfl
  have hs3a : encodeJitList 75 p3a = .ok
      [0x48, 0x89, 0xE9, 0x48, 0x29, 0xF1, 0xB8, 0x00, 0x00, 0x00, 0x00,
       0x48, 0x83, 0xF9, 0x00, 0x0F, 0x84, 0x0F, 0x00, 0x00, 0x00] :=
    except_bytes_of_beq rfl
  have hs3b : encodeJitList 96 p3b = .ok
      [0x88, 0x02, 0x48, 0x83, 0xC2, 0x01, 0x48, 0x83, 0xE9, 0x01,
       0xE9, 0xE7, 0xFF, 0xFF, 0xFF] :=
    except_bytes_of_beq rfl
  have hs4a : encodeJitList 111 p4a = .ok
      [0x49, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0x77, 0x08,
       0x49, 0x89, 0x77, 0x10] :=
    except_bytes_of_beq rfl
  have hpo : encodeJitList 126 po =
      .ok ([0xB8] ++ u64LeBytes (m.outLen % u32Mod) 4) := by
    have ho := encode_iMovImm32_lo_eq 126 .rax (m.outLen % u32Mod) rfl
    have hb8 : UInt8.ofNat (0xB8 + (regLo3 Reg64.rax).toNat) = 0xB8 := rfl
    have hmod : (m.outLen % u32Mod) % u32Mod = m.outLen % u32Mod := by
      dsimp only [u32Mod]; exact Nat.mod_mod _ _
    rw [hb8, hmod] at ho
    simpa [List.cons_append] using encodeJitList_last ho
  have hs4b : encodeJitList 131 p4b = .ok
      [0x49, 0x89, 0x47, 0x18, 0x48, 0x01, 0xF0, 0x49, 0x89, 0x47, 0x20,
       0x48, 0x89, 0xEA, 0x48, 0x29, 0xC2, 0x49, 0x89, 0x57, 0x28,
       0xE8, 0x46, 0x00, 0x00, 0x00] :=
    except_bytes_of_beq rfl
  have hs5 : encodeJitList 157 p5 = .ok
      [0x49, 0xC7, 0x06, 0x00, 0x00, 0x00, 0x00, 0x41, 0x5F, 0x41, 0x5E,
       0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3] :=
    except_bytes_of_beq rfl
  have hs6a : encodeJitList 175 p6a = .ok
      [0x49, 0xC7, 0x06, 0x01, 0x00, 0x00, 0x00, 0xB8, 0x00, 0x00, 0x00, 0x00,
       0x4C, 0x89, 0xEC] :=
    except_bytes_of_beq rfl
  have hs6b : encodeJitList 190 p6b = .ok
      [0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3] :=
    except_bytes_of_beq rfl
  have hs7a : encodeJitList 201 p7a = .ok
      [0x49, 0xC7, 0x06, 0x02, 0x00, 0x00, 0x00, 0xB8, 0x00, 0x00, 0x00, 0x00,
       0x4C, 0x89, 0xEC] :=
    except_bytes_of_beq rfl
  have hs7b : encodeJitList 216 p7b = .ok
      [0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3] :=
    except_bytes_of_beq rfl
  have htail3 := encodeJitList_append p4b _ 131 _ _ hs4b
    (encodeJitList_append p5 _ 157 _ _ hs5
      (encodeJitList_append p6a _ 175 _ _ hs6a
        (encodeJitList_append p6b _ 190 _ _ hs6b
          (encodeJitList_append p7a p7b 201 _ _ hs7a hs7b))))
  have hpoTail := encodeJitList_append po _ 126 _ _ hpo
    (by simpa [List.length_append, u64LeBytes_length] using htail3)
  have hmid2 := encodeJitList_append p1 _ 33 _ _ hs1
    (encodeJitList_append p2 _ 52 _ _ hs2
      (encodeJitList_append p3a _ 75 _ _ hs3a
        (encodeJitList_append p3b _ 96 _ _ hs3b
          (encodeJitList_append p4a _ 111 _ _ hs4a hpoTail))))
  have hhead := encodeJitList_append p0a p0b 0 _ _ h0a h0b
  have hpmTail := encodeJitList_append pm _ 27 _ _ hmid
    (by simpa [List.length_append, u64LeBytes_length] using hmid2)
  have hfull := encodeJitList_append (p0a ++ p0b) _ 0 _ _ hhead hpmTail
  have hlist : JitX64.lowerEntryStub m =
      (p0a ++ p0b) ++ (pm ++ (p1 ++ (p2 ++ (p3a ++ (p3b ++ (p4a ++
        (po ++ (p4b ++ (p5 ++ (p6a ++ (p6b ++ (p7a ++ p7b)))))))))))) := rfl
  have hpart1 :
      ([0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57] ++
        [0x48, 0x89, 0xD3, 0x48, 0x89, 0xCD, 0x4D, 0x89, 0xC6,
         0x4D, 0x89, 0x4E, 0x08, 0x4D, 0x8D, 0x7E, 0x10] ++ [0x41, 0xBC]) =
      specEntryStubPart1 := rfl
  have hpart2 :
      ([0x49, 0x89, 0xE5, 0x48, 0x89, 0xDA, 0x48, 0x89, 0xF1, 0x48, 0x83, 0xF9, 0x00,
        0x0F, 0x84, 0x17, 0x00, 0x00, 0x00] ++
       [0x48, 0x0F, 0xB6, 0x07, 0x88, 0x02, 0x48, 0x83, 0xC7, 0x01,
        0x48, 0x83, 0xC2, 0x01, 0x48, 0x83, 0xE9, 0x01, 0xE9, 0xDF, 0xFF, 0xFF, 0xFF] ++
       [0x48, 0x89, 0xE9, 0x48, 0x29, 0xF1, 0xB8, 0x00, 0x00, 0x00, 0x00,
        0x48, 0x83, 0xF9, 0x00, 0x0F, 0x84, 0x0F, 0x00, 0x00, 0x00] ++
       [0x88, 0x02, 0x48, 0x83, 0xC2, 0x01, 0x48, 0x83, 0xE9, 0x01,
        0xE9, 0xE7, 0xFF, 0xFF, 0xFF] ++
       [0x49, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0x77, 0x08,
        0x49, 0x89, 0x77, 0x10] ++ [0xB8]) =
      specEntryStubPart2 := rfl
  have hpart3 :
      ([0x49, 0x89, 0x47, 0x18, 0x48, 0x01, 0xF0, 0x49, 0x89, 0x47, 0x20,
        0x48, 0x89, 0xEA, 0x48, 0x29, 0xC2, 0x49, 0x89, 0x57, 0x28,
        0xE8, 0x46, 0x00, 0x00, 0x00] ++
       [0x49, 0xC7, 0x06, 0x00, 0x00, 0x00, 0x00, 0x41, 0x5F, 0x41, 0x5E,
        0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3] ++
       [0x49, 0xC7, 0x06, 0x01, 0x00, 0x00, 0x00, 0xB8, 0x00, 0x00, 0x00, 0x00,
        0x4C, 0x89, 0xEC] ++
       [0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3] ++
       [0x49, 0xC7, 0x06, 0x02, 0x00, 0x00, 0x00, 0xB8, 0x00, 0x00, 0x00, 0x00,
        0x4C, 0x89, 0xEC] ++
       [0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5D, 0x5B, 0xC3]) =
      specEntryStubPart3 := rfl
  rw [hlist, hfull]
  unfold specEntryStubBytes
  rw [← hpart1, ← hpart2, ← hpart3]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem encode_lowerFnPrologue (cur : Nat) (fn : FlatFn0)
    (hle : fn.numArgs ≤ fn.numRegs) (hhi : fn.numRegs < 2 ^ 64)
    (hcur : cur + JitX64.fnPrologueBytes fn ≤ JitX64.jitMaxBytes) :
    encodeJitList cur (JitX64.lowerFnPrologue cur fn) =
      .ok (specFnPrologueBytes fn.numArgs fn.numRegs) := by
  let d := JitX64.slotDispBytes fn.numArgs
  have hcurLt : cur + 38 + d ≤ JitX64.jitMaxBytes := by
    dsimp only [JitX64.fnPrologueBytes, d] at hcur ⊢; omega
  unfold JitX64.lowerFnPrologue specFnPrologueBytes
  have hs1 := encode_iLeaOff64_r15_eq cur .rdi fn.numArgs rfl
  rw [show (regLo3 Reg64.rdi).toNat = 7 from rfl] at hs1
  have hs2 := encode_iMovImm32_lo_eq (cur + 3 + d)
    .rcx ((fn.numRegs - fn.numArgs) % u32Mod) rfl
  rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rcx).toNat) = UInt8.ofNat 0xB9 from rfl] at hs2
  have hmod : ((fn.numRegs - fn.numArgs) % u32Mod) % u32Mod =
      (fn.numRegs - fn.numArgs) % u32Mod := by
    dsimp only [u32Mod]; exact Nat.mod_mod _ _
  rw [hmod] at hs2
  have hlen1 : (specR15Op 0x8D 7 fn.numArgs).length = 3 + d := by
    rw [specR15Op_length, slotDispBytesSpec_eq]
  have hs3 : JitX64.encodeJitInstr (cur + 3 + d + 5) (JitX64.iCmpImm0 .rcx) =
      .ok [0x48, 0x83, 0xF9, 0x00] :=
    encodeJitInstr_raw_beq _ rfl
  have hs4 := encode_iJccRel_z_eq (curOff := cur + 3 + d + 5 + 4) (toOff := cur + 38 + d)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
  have hs57 : encodeJitList (cur + 3 + d + 5 + 4 + 6)
      [JitX64.iStoreImm64 .rdi 0 0, JitX64.iAddImm64 .rdi 8, JitX64.iSubImm64 .rcx 1] =
      .ok [0x48, 0xC7, 0x07, 0x00, 0x00, 0x00, 0x00,
           0x48, 0x83, 0xC7, 0x08, 0x48, 0x83, 0xE9, 0x01] :=
    encodeJitList_raw_beq _ rfl rfl
  have hs8 := encode_iJmpRel_eq (curOff := cur + 3 + d + 5 + 4 + 6 + 15)
    (fromOff := cur + 8 + d + 25) (toOff := cur + 8 + d)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitMaxBytes] at *; omega)
  have ha8 : cur + 3 + d + 5 + 4 + 6 + 15 = cur + 8 + d + 25 := by omega
  have htail := encodeJitList_append' hs57 (encodeJitList_last (by simpa only [ha8] using hs8))
  have hs4' : JitX64.encodeJitInstr (cur + 3 + d + 5 + 4)
      (JitX64.iJccRel .z (cur + 8 + d + 30)) =
      .ok ([0x0F, 0x84] ++ specRel32 (cur + 3 + d + 5 + 4) 6 (cur + 38 + d)) := by
    rw [show cur + 8 + d + 30 = cur + 38 + d by omega]; exact hs4
  have hmid4 := encodeJitList_step' hs3 (encodeJitList_step' hs4' htail)
  have hmid := encodeJitList_step' hs2 hmid4
  have hfull := encodeJitList_step' hs1 hmid (by rw [hlen1]; omega)
  simp only [List.cons_append, List.nil_append] at hfull
  rw [show cur + 8 + JitX64.slotDispBytes fn.numArgs = cur + 8 + d from rfl] at hfull
  rw [hfull]
  have hsub : (BitVec.ofNat 64 fn.numRegs - BitVec.ofNat 64 fn.numArgs).toNat =
      fn.numRegs - fn.numArgs := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hsub]
  have hrel1 : specRel32 (cur + 3 + d + 5 + 4) 6 (cur + 38 + d) =
      [0x14, 0x00, 0x00, 0x00] := by
    rw [show cur + 38 + d = (cur + 3 + d + 5 + 4) + 6 + 20 from by omega]
    exact (specRel32_add (cur + 3 + d + 5 + 4) 6 20 (by omega)).trans rfl
  have hrel2 : specRel32 (cur + 8 + d + 25) 5 (cur + 8 + d) =
      [0xE2, 0xFF, 0xFF, 0xFF] := by
    unfold specRel32
    have hb : (BitVec.ofNat 64 (cur + 8 + d) -
        BitVec.ofNat 64 (cur + 8 + d + 25 + 5)).toNat % 2 ^ 32 =
        0xFFFFFFE2 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [← u64LeBytes_mod_pow32, hb]
    rfl
  rw [hrel1, hrel2]
  simp only [Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
  congr 1

/-! ## 3. Exact Instruction, Code, Function, & Module Machine-Byte Equivalence -/

private theorem encode_binOp_alu4 (cur : Nat) (src1 src2 dst : Nat)
    (mid : JitX64.JitInstr) (mbs : List UInt8)
    (hm : JitX64.encodeJitInstr 0 mid = .ok mbs) (hraw : allRaw [mid] = true) :
    encodeJitList cur
      [ JitX64.iLoad64 .rax .r15 (JitX64.slotOff src1)
      , JitX64.iLoad64 .rcx .r15 (JitX64.slotOff src2)
      , mid
      , JitX64.iStore64 .r15 .rax (JitX64.slotOff dst) ] =
      .ok (specR15Op 0x8B 0 src1 ++ specR15Op 0x8B 1 src2 ++ mbs ++ specR15Op 0x89 0 dst) := by
  have hm' : encodeJitList
      (cur + (specR15Op 0x8B 0 src1).length + (specR15Op 0x8B 1 src2).length) [mid] =
      .ok mbs := by
    have h1 := encodeJitList_allRaw_indep [mid]
      (cur + (specR15Op 0x8B 0 src1).length + (specR15Op 0x8B 1 src2).length) hraw
    have h0 : encodeJitList 0 [mid] = .ok mbs := encodeJitList_last hm
    exact h1.trans h0
  have hst := encode_iStore64_r15_eq
    (cur + (specR15Op 0x8B 0 src1).length + (specR15Op 0x8B 1 src2).length + mbs.length)
    .rax dst rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hst
  have htail := encodeJitList_append' hm' (encodeJitList_last hst)
  have h1 := encode_iLoad64_r15_eq cur .rax src1 rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
  have h2 := encode_iLoad64_r15_eq (cur + (specR15Op 0x8B 0 src1).length) .rcx src2 rfl
  rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at h2
  have hfull := encodeJitList_step' h1 (encodeJitList_step' h2 htail)
  simpa [Except.ok.injEq, List.append_assoc] using hfull

private theorem encode_binOp_cmp6 (cur : Nat) (src1 src2 dst : Nat)
    (mids : List JitX64.JitInstr) (mbs : List UInt8)
    (hm : encodeJitList 0 mids = .ok mbs) (hraw : allRaw mids = true) :
    encodeJitList cur
      ([ JitX64.iLoad64 .rax .r15 (JitX64.slotOff src1)
       , JitX64.iLoad64 .rcx .r15 (JitX64.slotOff src2) ] ++
       mids ++ [JitX64.iStore64 .r15 .rax (JitX64.slotOff dst)]) =
      .ok (specR15Op 0x8B 0 src1 ++ specR15Op 0x8B 1 src2 ++ mbs ++ specR15Op 0x89 0 dst) := by
  have hm' : encodeJitList
      (cur + (specR15Op 0x8B 0 src1).length + (specR15Op 0x8B 1 src2).length) mids = .ok mbs :=
    (encodeJitList_allRaw_indep mids _ hraw).trans hm
  have hst := encode_iStore64_r15_eq
    (cur + (specR15Op 0x8B 0 src1).length + (specR15Op 0x8B 1 src2).length + mbs.length)
    .rax dst rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hst
  have htail := encodeJitList_append' hm' (encodeJitList_last hst)
  have h1 := encode_iLoad64_r15_eq cur .rax src1 rfl
  rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
  have h2 := encode_iLoad64_r15_eq (cur + (specR15Op 0x8B 0 src1).length) .rcx src2 rfl
  rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at h2
  have hfull := encodeJitList_step' h1 (encodeJitList_step' h2 htail)
  simpa [Except.ok.injEq, List.append_assoc, List.cons_append] using hfull

private theorem encode_lowerBinOp (cur : Nat) (ins : Instr0)
    (hbd : cur + JitX64.binOpX64Bytes ins ≤ JitX64.jitMaxBytes) :
    encodeJitList cur (JitX64.lowerBinOp cur ins) = .ok (specBinOpBytes ins) := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  let d1 := slotDispBytesSpec src1
  let d2 := slotDispBytesSpec src2
  let dd := slotDispBytesSpec dst
  have hd1le : d1 ≤ 4 := slotDispBytesSpec_le_4 src1
  have hd2le : d2 ≤ 4 := slotDispBytesSpec_le_4 src2
  have hddle : dd ≤ 4 := slotDispBytesSpec_le_4 dst
  have hl1 : (specR15Op 0x8B 0 src1).length = 3 + d1 := specR15Op_length _ _ _
  have hl2 : (specR15Op 0x8B 1 src2).length = 3 + d2 := specR15Op_length _ _ _
  unfold JitX64.lowerBinOp specBinOpBytes
  dsimp only [JitX64.binOpX64Bytes] at hbd
  rw [← slotDispBytesSpec_eq src1, ← slotDispBytesSpec_eq src2,
    ← slotDispBytesSpec_eq dst] at hbd
  match op with
  | 3 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iAddReg64 .rax .rcx) [0x48, 0x01, 0xC8]
        (except_bytes_of_beq rfl) rfl
  | 4 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iSubReg64 .rax .rcx) [0x48, 0x29, 0xC8]
        (except_bytes_of_beq rfl) rfl
  | 5 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iImulReg64 .rax .rcx)
        [0x48, 0x0F, 0xAF, 0xC1] (except_bytes_of_beq rfl) rfl
  | 6 =>
    dsimp only at hbd ⊢
    change cur + (32 + d1 + d2 + dd) ≤ JitX64.jitMaxBytes at hbd
    have hs1 := encode_iLoad64_r15_eq cur .rcx src2 rfl
    rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at hs1
    have hs23 := encodeJitList_raw_beq (xs := [JitX64.iMovImm32 .rax 0, JitX64.iCmpImm0 .rcx])
      (bs := [0xB8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF9, 0x00])
      (cur + (3 + d2)) rfl rfl
    have hs4 := encode_iJccRel_z_eq (curOff := cur + (3 + d2) + 9)
      (toOff := cur + 29 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2)
      (by dsimp only [JitX64.jitMaxBytes] at *; omega)
      (by rw [← slotDispBytesSpec_eq, ← slotDispBytesSpec_eq];
          dsimp only [JitX64.jitMaxBytes] at *; omega)
    have hs5 := encode_iLoad64_r15_eq (cur + (3 + d2) + 9 + 6) .rax src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs5
    have hs67 := encodeJitList_raw_beq (xs := [JitX64.iMovImm32 .rdx 0, JitX64.iDivReg64 .rcx])
      (bs := [0xBA, 0x00, 0x00, 0x00, 0x00, 0x48, 0xF7, 0xF1])
      (cur + (3 + d2) + 9 + 6 + (3 + d1)) rfl rfl
    have hs8 := encode_iStore64_r15_eq (cur + (3 + d2) + 9 + 6 + (3 + d1) + 8) .rax dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs8
    have htail := encodeJitList_append' hs67 (encodeJitList_last hs8)
    have h5 := encodeJitList_step' hs5 htail
    have h4 := encodeJitList_step' hs4 h5
    have h23 := encodeJitList_append' hs23 h4
    have hfull := encodeJitList_step' hs1 h23
    simp only [List.cons_append, List.nil_append] at hfull
    rw [← slotDispBytesSpec_eq src1, ← slotDispBytesSpec_eq src2]
    change encodeJitList cur
      [ JitX64.iLoad64 .rcx .r15 (JitX64.slotOff src2), JitX64.iMovImm32 .rax 0
      , JitX64.iCmpImm0 .rcx, JitX64.iJccRel .z (cur + 29 + d1 + d2)
      , JitX64.iLoad64 .rax .r15 (JitX64.slotOff src1), JitX64.iMovImm32 .rdx 0
      , JitX64.iDivReg64 .rcx, JitX64.iStore64 .r15 .rax (JitX64.slotOff dst) ] = _
    rw [show cur + 29 + d1 + d2 = cur + 29 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2
      by rw [← slotDispBytesSpec_eq, ← slotDispBytesSpec_eq]] at *
    rw [hfull]
    have hrel : specRel32 (cur + (3 + d2) + 9) 6
        (cur + 29 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2) =
        u64LeBytes (11 + d1) 4 := by
      rw [← slotDispBytesSpec_eq src1, ← slotDispBytesSpec_eq src2]
      have ha : cur + (3 + d2) + 9 + 6 + (11 + d1) = cur + 29 + d1 + d2 := by omega
      have hb : 11 + d1 < 2 ^ 64 := by omega
      simpa [ha] using specRel32_add (cur + (3 + d2) + 9) 6 (11 + d1) hb
    rw [hrel]
    simp only [u64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  | 7 =>
    dsimp only at hbd ⊢
    change cur + (30 + d1 + d2 + dd) ≤ JitX64.jitMaxBytes at hbd
    have hs1 := encode_iLoad64_r15_eq cur .rax src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs1
    have hs2 := encode_iLoad64_r15_eq (cur + (3 + d1)) .rcx src2 rfl
    rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at hs2
    have hs34 := encodeJitList_raw_beq (xs := [JitX64.iMovReg64 .rdx .rax, JitX64.iCmpImm0 .rcx])
      (bs := [0x48, 0x89, 0xC2, 0x48, 0x83, 0xF9, 0x00])
      (cur + (3 + d1) + (3 + d2)) rfl rfl
    have hs5 := encode_iJccRel_z_eq (curOff := cur + (3 + d1) + (3 + d2) + 7)
      (toOff := cur + 27 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2)
      (by dsimp only [JitX64.jitMaxBytes] at *; omega)
      (by rw [← slotDispBytesSpec_eq, ← slotDispBytesSpec_eq];
          dsimp only [JitX64.jitMaxBytes] at *; omega)
    have hs67 := encodeJitList_raw_beq (xs := [JitX64.iMovImm32 .rdx 0, JitX64.iDivReg64 .rcx])
      (bs := [0xBA, 0x00, 0x00, 0x00, 0x00, 0x48, 0xF7, 0xF1])
      (cur + (3 + d1) + (3 + d2) + 7 + 6) rfl rfl
    have hs8 := encode_iStore64_r15_eq (cur + (3 + d1) + (3 + d2) + 7 + 6 + 8) .rdx dst rfl
    rw [show (regLo3 Reg64.rdx).toNat = 2 from rfl] at hs8
    have htail := encodeJitList_append' hs67 (encodeJitList_last hs8)
    have h5 := encodeJitList_step' hs5 htail
    have h34 := encodeJitList_append' hs34 h5
    have h2 := encodeJitList_step' hs2 h34
    have hfull := encodeJitList_step' hs1 h2
    simp only [List.cons_append, List.nil_append] at hfull
    rw [← slotDispBytesSpec_eq src1, ← slotDispBytesSpec_eq src2]
    change encodeJitList cur
      [ JitX64.iLoad64 .rax .r15 (JitX64.slotOff src1)
      , JitX64.iLoad64 .rcx .r15 (JitX64.slotOff src2)
      , JitX64.iMovReg64 .rdx .rax, JitX64.iCmpImm0 .rcx
      , JitX64.iJccRel .z (cur + 27 + d1 + d2)
      , JitX64.iMovImm32 .rdx 0, JitX64.iDivReg64 .rcx
      , JitX64.iStore64 .r15 .rdx (JitX64.slotOff dst) ] = _
    rw [show cur + 27 + d1 + d2 = cur + 27 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2
      by rw [← slotDispBytesSpec_eq, ← slotDispBytesSpec_eq]] at *
    rw [hfull]
    have hrel : specRel32 (cur + (3 + d1) + (3 + d2) + 7) 6
        (cur + 27 + JitX64.slotDispBytes src1 + JitX64.slotDispBytes src2) =
        u64LeBytes 8 4 := by
      rw [← slotDispBytesSpec_eq src1, ← slotDispBytesSpec_eq src2]
      have ha : cur + (3 + d1) + (3 + d2) + 7 + 6 + 8 = cur + 27 + d1 + d2 := by omega
      simpa [ha] using specRel32_add (cur + (3 + d1) + (3 + d2) + 7) 6 8 (by decide)
    rw [hrel]
    simp only [u64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  | 8 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iAndReg64 .rax .rcx) [0x48, 0x21, 0xC8]
        (except_bytes_of_beq rfl) rfl
  | 9 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iOrReg64 .rax .rcx) [0x48, 0x09, 0xC8]
        (except_bytes_of_beq rfl) rfl
  | 10 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iXorReg64 .rax .rcx) [0x48, 0x31, 0xC8]
        (except_bytes_of_beq rfl) rfl
  | 11 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iShlCl64 .rax) [0x48, 0xD3, 0xE0]
        (except_bytes_of_beq rfl) rfl
  | 12 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iShrCl64 .rax) [0x48, 0xD3, 0xE8]
        (except_bytes_of_beq rfl) rfl
  | 13 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iSarCl64 .rax) [0x48, 0xD3, 0xF8]
        (except_bytes_of_beq rfl) rfl
  | 14 =>
    simpa [u64LeBytes, List.append_assoc] using
      encode_binOp_cmp6 cur src1 src2 dst
        [JitX64.iCmpReg64 .rax .rcx, JitX64.iSetcc8 .z .rax, JitX64.iMovzx8To64 .rax .rax]
        [0x48, 0x39, 0xC8, 0x0F, 0x94, 0xC0, 0x48, 0x0F, 0xB6, 0xC0]
        (except_bytes_of_beq rfl) rfl
  | 15 =>
    simpa [u64LeBytes, List.append_assoc] using
      encode_binOp_cmp6 cur src1 src2 dst
        [JitX64.iCmpReg64 .rax .rcx, JitX64.iSetcc8 .c .rax, JitX64.iMovzx8To64 .rax .rax]
        [0x48, 0x39, 0xC8, 0x0F, 0x92, 0xC0, 0x48, 0x0F, 0xB6, 0xC0]
        (except_bytes_of_beq rfl) rfl
  | 16 =>
    simpa [u64LeBytes, List.append_assoc] using
      encode_binOp_cmp6 cur src1 src2 dst
        [JitX64.iCmpReg64 .rax .rcx, JitX64.iSetcc8 .l .rax, JitX64.iMovzx8To64 .rax .rax]
        [0x48, 0x39, 0xC8, 0x0F, 0x9C, 0xC0, 0x48, 0x0F, 0xB6, 0xC0]
        (except_bytes_of_beq rfl) rfl
  | 0 | 1 | 2 | _ + 17 =>
    simpa [u64LeBytes] using
      encode_binOp_alu4 cur src1 src2 dst (JitX64.iMovImm32 .rax 0) [0xB8, 0x00, 0x00, 0x00, 0x00]
        (except_bytes_of_beq rfl) rfl

private theorem instrStartOffSpec_lt_total {m : FlatMod0} {fnIdx pc : Nat}
    {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins)
    (_htot : totalBytesSpec m ≤ JitX64.jitMaxBytes) :
    instrStartOffSpec m fnIdx pc + instrBytesSpec ins ≤ totalBytesSpec m := by
  have hfAux : ∀ (fns : List FlatFn0) (acc idx : Nat) (fn : FlatFn0),
      getFn? fns idx = some fn →
      fnStartOffAuxSpec acc fns idx + fnBytesSpec fn ≤ acc + fnsBytesSpec fns := by
    intro fns acc idx fn hget
    induction fns generalizing acc idx with
    | nil => simp [getFn?] at hget
    | cons f rest ih =>
      cases idx with
      | zero =>
        simp only [getFn?, Option.some.injEq] at hget; subst hget
        simp [fnStartOffAuxSpec, fnsBytesSpec]
      | succ k =>
        simp only [getFn?] at hget
        have h := ih (acc + fnBytesSpec f) k hget
        simp only [fnStartOffAuxSpec, fnsBytesSpec]; omega
  have hpAux : ∀ (code : List Instr0) (acc k : Nat) (ins : Instr0),
      getInstr? code k = some ins →
      pcOffsetAuxSpec acc code k + instrBytesSpec ins ≤ acc + codeBytesSpec code := by
    intro code acc k ins hget
    induction code generalizing acc k with
    | nil => simp [getInstr?] at hget
    | cons c rest ih =>
      cases k with
      | zero =>
        simp only [getInstr?, Option.some.injEq] at hget; subst hget
        simp [pcOffsetAuxSpec, codeBytesSpec]
      | succ k' =>
        simp only [getInstr?] at hget
        have h := ih (acc + instrBytesSpec c) k' hget
        simp only [pcOffsetAuxSpec, codeBytesSpec]; omega
  have hfBd := hfAux m.fns jitEntryStubBytesSpec fnIdx fn hf
  have hpBd := hpAux fn.code (fnStartOffSpec m fnIdx + fnPrologueBytesSpec fn) pc ins hi
  unfold instrStartOffSpec; rw [hf]
  dsimp only [fnStartOffSpec, fnBytesSpec, totalBytesSpec] at *
  omega

private theorem fnStartOffSpec_lt_total {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    fnStartOffSpec m fnIdx + fnBytesSpec fn ≤ totalBytesSpec m := by
  have hfAux : ∀ (fns : List FlatFn0) (acc idx : Nat) (fn : FlatFn0),
      getFn? fns idx = some fn →
      fnStartOffAuxSpec acc fns idx + fnBytesSpec fn ≤ acc + fnsBytesSpec fns := by
    intro fns acc idx fn hget
    induction fns generalizing acc idx with
    | nil => simp [getFn?] at hget
    | cons f rest ih =>
      cases idx with
      | zero =>
        simp only [getFn?, Option.some.injEq] at hget; subst hget
        simp [fnStartOffAuxSpec, fnsBytesSpec]
      | succ k =>
        simp only [getFn?] at hget
        have h := ih (acc + fnBytesSpec f) k hget
        simp only [fnStartOffAuxSpec, fnsBytesSpec]; omega
  exact hfAux m.fns jitEntryStubBytesSpec fnIdx fn hf

private theorem encode_lowerFuelPrefix (cur : Nat)
    (hcur : cur + jitFuelPrefixBytesSpec ≤ JitX64.jitMaxBytes) :
    encodeJitList cur JitX64.lowerFuelPrefix = .ok (specFuelPrefixBytes cur) := by
  have h12 := encodeJitList_raw_beq
    (xs := [JitX64.iLoad64 .rax .r14 8, JitX64.iCmpImm0 .rax])
    (bs := u64LeBytes 0x00F8834808468B49 8) cur rfl rfl
  have h3 := encode_iJccRel_z_eq (curOff := cur + 8) (toOff := JitX64.jitOofOff)
    (by dsimp only [jitFuelPrefixBytesSpec, JitX64.jitMaxBytes] at *; omega)
    (by dsimp only [JitX64.jitOofOff, JitX64.jitMaxBytes]; decide)
  have h45 := encodeJitList_raw_beq
    (xs := [JitX64.iSubImm64 .rax 1, JitX64.iStore64 .r14 .rax 8])
    (bs := u64LeBytes 0x0846894901E88348 8) (cur + 14) rfl rfl
  have hfull := encodeJitList_append' h12 (encodeJitList_step' h3 h45)
  simpa [JitX64.lowerFuelPrefix, specFuelPrefixBytes, u64LeBytes,
    List.append_assoc, List.cons_append] using hfull

private theorem encode_lowerInstrBodyAt (m : FlatMod0) (fnIdx cur : Nat)
    (fn : FlatFn0) (ins : Instr0)
    (hf : getFn? m.fns fnIdx = some fn)
    (htot : totalBytesSpec m ≤ JitX64.jitMaxBytes)
    (hcur : cur + instrBodyBytesSpec ins ≤ totalBytesSpec m)
    (hval : instrValidRaw m.fns fn ins = true)
    (hreg : fn.numRegs ≤ maxRegs)
    (himm : opKind ins.op = .checkMem → ins.imm < u32Mod) :
    encodeJitList cur (JitX64.lowerInstrBodyAt m fnIdx cur ins) =
      .ok (specInstrBodyBytes cur ins (instrStartOffSpec m fnIdx ins.imm)
        (fnStartOffSpec m ins.imm)) := by
  have hcurMax : cur + instrBodyBytesSpec ins ≤ JitX64.jitMaxBytes := by omega
  unfold JitX64.lowerInstrBodyAt specInstrBodyBytes
  cases hk : opKind ins.op <;> dsimp only
  · -- constLo
    have h1 := encode_iMovImm32_lo_eq cur .rax (ins.imm % u32Mod) rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rax).toNat) = 0xB8 from rfl] at h1
    have hmod : (ins.imm % u32Mod) % u32Mod = ins.imm % u32Mod := by
      dsimp only [u32Mod]; exact Nat.mod_mod _ _
    rw [hmod] at h1
    have h2 := encode_iStore64_r15_eq (cur + 5) .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h2
    have hfull := encodeJitList_step' h1 (encodeJitList_last h2)
    rw [hfull]
    change Except.ok (0xB8 :: (u64LeBytes (ins.imm % u32Mod) 4 ++ specR15Op 0x89 0 ins.dst)) =
      Except.ok ((0xB8 :: u64LeBytes (ins.imm % u32Mod) 4) ++ specR15Op 0x89 0 ins.dst)
    simp
  · -- constHi
    have hs1 := encode_iLoad64_r15_eq cur .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs1
    let d := slotDispBytesSpec ins.dst
    have hs2 : JitX64.encodeJitInstr (cur + (3 + d)) (JitX64.iMovReg32 .rax .rax) =
        .ok [0x89, 0xC0] := encodeJitInstr_raw_beq _ rfl
    have hs3 := encode_iMovImm32_lo_eq (cur + (3 + d) + 2) .rdx (ins.imm % u32Mod) rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rdx).toNat) = 0xBA from rfl] at hs3
    have hmod : (ins.imm % u32Mod) % u32Mod = ins.imm % u32Mod := by
      dsimp only [u32Mod]; exact Nat.mod_mod _ _
    rw [hmod] at hs3
    have hs45 := encodeJitList_raw_beq (xs := [JitX64.iShlImm64 .rdx 32, JitX64.iOrReg64 .rax .rdx])
      (bs := [0x48, 0xC1, 0xE2, 0x20, 0x48, 0x09, 0xD0])
      (cur + (3 + d) + 2 + 5) rfl rfl
    have hs6 := encode_iStore64_r15_eq (cur + (3 + d) + 2 + 5 + 7) .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hs6
    have htail := encodeJitList_append' hs45 (encodeJitList_last hs6)
    have h36 := encodeJitList_step' hs3 htail
    have h26 := encodeJitList_step' hs2 h36
    have hfull := encodeJitList_step' hs1 h26
    simp only [List.cons_append, List.nil_append] at hfull
    rw [hfull]
    change Except.ok (specR15Op 0x8B 0 ins.dst ++
        (0x89 :: 0xC0 :: 0xBA :: (u64LeBytes (ins.imm % u32Mod) 4 ++
          (0x48 :: 0xC1 :: 0xE2 :: 0x20 :: 0x48 :: 0x09 :: 0xD0 :: specR15Op 0x89 0 ins.dst)))) =
      _
    simp [u64LeBytes, List.append_assoc]
  · -- mov
    have h1 := encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 := encode_iStore64_r15_eq (cur + (specR15Op 0x8B 0 ins.src1).length) .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h2
    have hfull := encodeJitList_step' h1 (encodeJitList_last h2)
    simpa [Except.ok.injEq, List.append_assoc] using hfull
  · -- binOp
    have hb : cur + JitX64.binOpX64Bytes ins ≤ JitX64.jitMaxBytes := by
      simp only [instrBodyBytesSpec, hk, binOpBytesSpec_eq] at hcurMax; exact hcurMax
    exact encode_lowerBinOp cur ins hb
  · -- load
    have h1 := encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have htail := fun (ldOp : JitX64.JitInstr) (lbs : List UInt8)
        (hld : encodeJitList 0 [JitX64.iAddReg64 .rax .rbx, ldOp] = .ok lbs)
        (hraw : allRaw [JitX64.iAddReg64 .rax .rbx, ldOp] = true) => by
      have hm := (encodeJitList_allRaw_indep _
        (cur + (specR15Op 0x8B 0 ins.src1).length) hraw).trans hld
      have hst := encode_iStore64_r15_eq
        (cur + (specR15Op 0x8B 0 ins.src1).length + lbs.length) .rax ins.dst rfl
      rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at hst
      have ha := encodeJitList_append' hm (encodeJitList_last hst)
      exact encodeJitList_step' h1 ha
    by_cases h8 : (ins.op == opLoad8) = true
    · simp only [h8, ↓reduceIte]
      have hf := htail (JitX64.iLoad8Z .rax .rax 0) [0x48, 0x01, 0xD8, 0x48, 0x0F, 0xB6, 0x00]
        (except_bytes_of_beq rfl) rfl
      simpa [u64LeBytes, List.append_assoc] using hf
    · simp only [h8]
      by_cases h32 : (ins.op == opLoad32) = true
      · simp only [h32, ↓reduceIte]
        have hf := htail (JitX64.iLoad32 .rax .rax 0) [0x48, 0x01, 0xD8, 0x8B, 0x00]
          (except_bytes_of_beq rfl) rfl
        simpa [u64LeBytes, List.append_assoc] using hf
      · simp only [h32]
        have hf := htail (JitX64.iLoad64 .rax .rax 0) [0x48, 0x01, 0xD8, 0x48, 0x8B, 0x00]
          (except_bytes_of_beq rfl) rfl
        simpa [u64LeBytes, List.append_assoc] using hf
  · -- store
    have h1 := encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 := encode_iLoad64_r15_eq (cur + (specR15Op 0x8B 0 ins.src1).length) .rcx ins.src2 rfl
    rw [show (regLo3 Reg64.rcx).toNat = 1 from rfl] at h2
    have htail := fun (stOp : JitX64.JitInstr) (sbs : List UInt8)
        (hst : encodeJitList 0 [JitX64.iAddReg64 .rax .rbx, stOp] = .ok sbs)
        (hraw : allRaw [JitX64.iAddReg64 .rax .rbx, stOp] = true) => by
      have hm := (encodeJitList_allRaw_indep _
        (cur + (specR15Op 0x8B 0 ins.src1).length +
          (specR15Op 0x8B 1 ins.src2).length) hraw).trans hst
      exact encodeJitList_step' h1 (encodeJitList_step' h2 hm)
    by_cases h8 : (ins.op == opStore8) = true
    · simp only [h8, ↓reduceIte]
      have hf := htail (JitX64.iStore8 .rax .rcx 0) [0x48, 0x01, 0xD8, 0x88, 0x08]
        (except_bytes_of_beq rfl) rfl
      simpa [u64LeBytes, List.append_assoc] using hf
    · simp only [h8]
      by_cases h32 : (ins.op == opStore32) = true
      · simp only [h32, ↓reduceIte]
        have hf := htail (JitX64.iStore32 .rax .rcx 0) [0x48, 0x01, 0xD8, 0x89, 0x08]
          (except_bytes_of_beq rfl) rfl
        simpa [u64LeBytes, List.append_assoc] using hf
      · simp only [h32]
        have hf := htail (JitX64.iStore64 .rax .rcx 0) [0x48, 0x01, 0xD8, 0x48, 0x89, 0x08]
          (except_bytes_of_beq rfl) rfl
        simpa [u64LeBytes, List.append_assoc] using hf
  · -- jmp
    simp only [instrValidRaw, hk, Nat.ble_eq] at hval
    have h5 : instrBodyBytesSpec ins = 5 := by simp [instrBodyBytesSpec, hk]
    obtain ⟨tgtIns, htgt⟩ := getInstr?_lt_some (by omega : ins.imm < fn.code.length)
    have htgtBd := instrStartOffSpec_lt_total hf htgt htot
    have h1 := encode_iJmpRel_eq (curOff := cur) (fromOff := cur)
      (toOff := instrStartOffSpec m fnIdx ins.imm)
      (by omega) (by omega)
    rw [instrStartOffSpec_eq] at h1
    have hfull := encodeJitList_last h1
    rw [hfull, ← instrStartOffSpec_eq]
    simp [u64LeBytes]
  · -- jnz
    simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
    let d1 := slotDispBytesSpec ins.src1
    have h13 : instrBodyBytesSpec ins = 13 + d1 := by
      simp [instrBodyBytesSpec, hk, d1]
    obtain ⟨tgtIns, htgt⟩ := getInstr?_lt_some (by omega : ins.imm < fn.code.length)
    have htgtBd := instrStartOffSpec_lt_total hf htgt htot
    have h1 := encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 : JitX64.encodeJitInstr (cur + (3 + d1)) (JitX64.iCmpImm0 .rax) =
        .ok [0x48, 0x83, 0xF8, 0x00] := encodeJitInstr_raw_beq _ rfl
    have h3 := encode_iJccRel_nz_eq (curOff := cur + (3 + d1) + 4)
      (toOff := instrStartOffSpec m fnIdx ins.imm)
      (by omega) (by omega)
    rw [instrStartOffSpec_eq] at h3
    have hfull := encodeJitList_step' h1 (encodeJitList_step' h2 (encodeJitList_last h3))
    rw [hfull, ← instrStartOffSpec_eq]
    simp only [u64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append,
      show cur + (3 + d1) + 4 = cur + 7 + d1 by omega]
    rfl
  · -- call
    unfold instrValidRaw at hval; rw [hk] at hval; dsimp only at hval
    have ⟨callee, hcal, hsrc2Bd⟩ : ∃ c, getFn? m.fns ins.imm = some c ∧ ins.src2 ≤ fn.numRegs := by
      split at hval
      · cases hcg : getFn? m.fns ins.imm with
        | none => rw [hcg] at hval; cases hval
        | some c =>
          rw [hcg] at hval
          simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hval
          exact ⟨c, rfl, by omega⟩
      · cases hval
    have hcalBd := fnStartOffSpec_lt_total hcal
    let d1 := slotDispBytesSpec ins.src1
    have h78 : instrBodyBytesSpec ins = 78 + d1 + slotDispBytesSpec ins.dst := by
      simp [instrBodyBytesSpec, hk, d1]
    have hsrc2_lt : ins.src2 < 256 := by dsimp only [maxRegs] at hreg; omega
    unfold specCallBytes
    have h1 := encode_iLeaOff64_r15_eq cur .rdi ins.src1 rfl
    rw [show (regLo3 Reg64.rdi).toNat = 7 from rfl] at h1
    have h2 : JitX64.encodeJitInstr (cur + (3 + d1))
        (JitX64.iLeaOff64 .rsi .r15 JitX64.jitFrameBytes) =
        .ok [0x49, 0x8D, 0xB7, 0x00, 0x08, 0x00, 0x00] := encodeJitInstr_raw_beq _ rfl
    have h3 := encode_iMovImm32_lo_eq (cur + (3 + d1) + 7) .rcx (ins.src2 % u32Mod) rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rcx).toNat) = 0xB9 from rfl] at h3
    have hmod : ins.src2 % u32Mod = ins.src2 := by dsimp only [u32Mod]; omega
    rw [hmod] at h3
    have h3mod : ins.src2 % 256 = ins.src2 := Nat.mod_eq_of_lt hsrc2_lt
    have h4 : JitX64.encodeJitInstr (cur + (3 + d1) + 7 + 5) (JitX64.iCmpImm0 .rcx) =
        .ok [0x48, 0x83, 0xF9, 0x00] := encodeJitInstr_raw_beq _ rfl
    have h5 := encode_iJccRel_z_eq (curOff := cur + (3 + d1) + 7 + 5 + 4)
      (toOff := cur + 15 + JitX64.slotDispBytes ins.src1 + 33)
      (by omega) (by rw [← slotDispBytesSpec_eq]; omega)
    have hloop := encodeJitList_raw_beq
      (xs := [ JitX64.iLoad64 .rax .rdi 0, JitX64.iStore64 .rsi .rax 0
             , JitX64.iAddImm64 .rdi 8, JitX64.iAddImm64 .rsi 8, JitX64.iSubImm64 .rcx 1 ])
      (bs := [ 0x48, 0x8B, 0x07, 0x48, 0x89, 0x06, 0x48, 0x83, 0xC7, 0x08
             , 0x48, 0x83, 0xC6, 0x08, 0x48, 0x83, 0xE9, 0x01 ])
      (cur + (3 + d1) + 7 + 5 + 4 + 6) rfl rfl
    have h6 := encode_iJmpRel_eq
      (curOff := cur + (3 + d1) + 7 + 5 + 4 + 6 + 18)
      (fromOff := cur + 15 + JitX64.slotDispBytes ins.src1 + 28)
      (toOff := cur + 15 + JitX64.slotDispBytes ins.src1)
      (by rw [← slotDispBytesSpec_eq]; omega) (by rw [← slotDispBytesSpec_eq]; omega)
    have h78raw := encodeJitList_raw_beq
      (xs := [JitX64.iAddImm64 .r15 JitX64.jitFrameBytes, JitX64.iSubImm64 .r12 1])
      (bs := [0x49, 0x81, 0xC7, 0x00, 0x08, 0x00, 0x00, 0x49, 0x83, 0xEC, 0x01])
      (cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5) rfl rfl
    have h9 := encode_iCallRel_eq
      (curOff := cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5 + 11)
      (fromOff := cur + 15 + JitX64.slotDispBytes ins.src1 + 33 + 11)
      (toOff := fnStartOffSpec m ins.imm)
      (by rw [← slotDispBytesSpec_eq]; omega) (by omega)
    rw [fnStartOffSpec_eq] at h9
    have h10_11 := encodeJitList_raw_beq
      (xs := [JitX64.iSubImm64 .r15 JitX64.jitFrameBytes, JitX64.iAddImm64 .r12 1])
      (bs := [0x49, 0x81, 0xEF, 0x00, 0x08, 0x00, 0x00, 0x49, 0x83, 0xC4, 0x01])
      (cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5 + 11 + 5) rfl rfl
    have h12 := encode_iStore64_r15_eq
      (cur + (3 + d1) + 7 + 5 + 4 + 6 + 18 + 5 + 11 + 5 + 11) .rax ins.dst rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h12
    have ha10 := encodeJitList_append' h10_11 (encodeJitList_last h12)
    have ha9 := encodeJitList_step' h9 ha10
    have ha7 := encodeJitList_append' h78raw ha9
    have ha6 := encodeJitList_step' h6 ha7
    have haLoop := encodeJitList_append' hloop ha6
    have ha5 := encodeJitList_step' h5 haLoop
    have ha4 := encodeJitList_step' h4 ha5
    have ha3 := encodeJitList_step' h3 ha4
    have ha2 := encodeJitList_step' h2 ha3
    have hfull := encodeJitList_step' h1 ha2
    simp only [List.cons_append, List.nil_append] at hfull
    rw [hmod]
    rw [hfull, hmod, h3mod, ← fnStartOffSpec_eq]
    have haRel1 : cur + (3 + d1) + 7 + 5 + 4 =
        cur + 15 + JitX64.slotDispBytes ins.src1 + 4 := by
      rw [← slotDispBytesSpec_eq]; omega
    have hrel1 : specRel32 (cur + (3 + d1) + 7 + 5 + 4) 6
        (cur + 15 + JitX64.slotDispBytes ins.src1 + 33) =
        [0x17, 0x00, 0x00, 0x00] := by
      rw [haRel1, show cur + 15 + JitX64.slotDispBytes ins.src1 + 33 =
          (cur + 15 + JitX64.slotDispBytes ins.src1 + 4) + 6 + 23 by omega]
      exact (specRel32_add _ 6 23 (by decide)).trans rfl
    have hrel2 : specRel32 (cur + 15 + JitX64.slotDispBytes ins.src1 + 28) 5
        (cur + 15 + JitX64.slotDispBytes ins.src1) =
        [0xDF, 0xFF, 0xFF, 0xFF] := by
      unfold specRel32
      have hb : (BitVec.ofNat 64 (cur + 15 + JitX64.slotDispBytes ins.src1) -
          BitVec.ofNat 64 (cur + 15 + JitX64.slotDispBytes ins.src1 + 28 + 5)).toNat % 2 ^ 32 =
          0xFFFFFFDF := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [← u64LeBytes_mod_pow32, hb]; rfl
    have haCall : cur + 15 + JitX64.slotDispBytes ins.src1 + 33 + 11 = cur + 59 + d1 := by
      rw [← slotDispBytesSpec_eq]; omega
    rw [hrel1, hrel2, haCall]
    simp only [u64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append]
    cases u64LeBytes ins.src2 4 <;> rfl
  · -- ret
    have h1 := encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 : JitX64.encodeJitInstr (cur + (specR15Op 0x8B 0 ins.src1).length) JitX64.iRet =
        .ok [0xC3] := encodeJitInstr_raw_beq _ rfl
    have hfull := encodeJitList_step' h1 (encodeJitList_last h2)
    simpa [u64LeBytes, Except.ok.injEq, List.append_assoc] using hfull
  · -- checkMem
    have himmLt := himm hk
    have hw : (if ins.imm < u32Mod then ins.imm else maxArenaLen + 1) = ins.imm := by
      simp only [himmLt, ↓reduceIte]
    have hmod : ins.imm % u32Mod = ins.imm := Nat.mod_eq_of_lt himmLt
    rw [hw]
    let d1 := slotDispBytesSpec ins.src1
    have h29 : instrBodyBytesSpec ins = 29 + d1 := by simp [instrBodyBytesSpec, hk, d1]
    have h1 := encode_iLoad64_r15_eq cur .rax ins.src1 rfl
    rw [show (regLo3 Reg64.rax).toNat = 0 from rfl] at h1
    have h2 := encode_iMovImm32_lo_eq (cur + (3 + d1)) .rdx ins.imm rfl
    rw [show UInt8.ofNat (0xB8 + (regLo3 Reg64.rdx).toNat) = 0xBA from rfl, hmod] at h2
    have h34 := encodeJitList_raw_beq
      (xs := [JitX64.iMovReg64 .rcx .rbp, JitX64.iSubReg64 .rcx .rdx])
      (bs := [0x48, 0x89, 0xE9, 0x48, 0x29, 0xD1]) (cur + (3 + d1) + 5) rfl rfl
    have h5 := encode_iJccRel_c_eq (curOff := cur + (3 + d1) + 5 + 6)
      (toOff := JitX64.jitTrapOff)
      (by omega) (by dsimp only [JitX64.jitTrapOff, JitX64.jitMaxBytes]; decide)
    have h6 : JitX64.encodeJitInstr (cur + (3 + d1) + 5 + 6 + 6)
        (JitX64.iCmpReg64 .rcx .rax) = .ok [0x48, 0x39, 0xC1] := encodeJitInstr_raw_beq _ rfl
    have h7 := encode_iJccRel_c_eq (curOff := cur + (3 + d1) + 5 + 6 + 6 + 3)
      (toOff := JitX64.jitTrapOff)
      (by omega) (by dsimp only [JitX64.jitTrapOff, JitX64.jitMaxBytes]; decide)
    have ha7 := encodeJitList_step' h6 (encodeJitList_last h7)
    have ha5 := encodeJitList_step' h5 ha7
    have ha3 := encodeJitList_append' h34 ha5
    have ha2 := encodeJitList_step' h2 ha3
    have hfull := encodeJitList_step' h1 ha2
    simp only [List.cons_append, List.nil_append] at hfull
    rw [hfull, hmod]
    simp only [u64LeBytes, Except.ok.injEq, List.append_assoc, List.cons_append, List.nil_append,
      show cur + (3 + d1) + 5 + 6 = cur + 14 + d1 by omega,
      show cur + 14 + d1 + 6 + 3 = cur + 23 + d1 by omega]
    cases u64LeBytes ins.imm 4 <;> rfl
  · -- checkDepth
    have h10 : instrBodyBytesSpec ins = 10 := by simp [instrBodyBytesSpec, hk]
    have h1 : JitX64.encodeJitInstr cur (JitX64.iCmpImm0 .r12) =
        .ok [0x49, 0x83, 0xFC, 0x00] := encodeJitInstr_raw_beq _ rfl
    have h2 := encode_iJccRel_z_eq (curOff := cur + 4) (toOff := JitX64.jitTrapOff)
      (by omega) (by dsimp only [JitX64.jitTrapOff, JitX64.jitMaxBytes]; decide)
    have hfull := encodeJitList_step' h1 (encodeJitList_last h2)
    simpa [u64LeBytes, Except.ok.injEq, List.append_assoc] using hfull
  · -- trap
    have h5 : instrBodyBytesSpec ins = 5 := by simp [instrBodyBytesSpec, hk]
    have h1 := encode_iJmpRel_eq (curOff := cur) (fromOff := cur) (toOff := JitX64.jitTrapOff)
      (by omega) (by dsimp only [JitX64.jitTrapOff, JitX64.jitMaxBytes]; decide)
    simpa [u64LeBytes] using encodeJitList_last h1
  · -- bad
    have h5 : instrBodyBytesSpec ins = 5 := by simp [instrBodyBytesSpec, hk]
    have h1 := encode_iJmpRel_eq (curOff := cur) (fromOff := cur) (toOff := JitX64.jitTrapOff)
      (by omega) (by dsimp only [JitX64.jitTrapOff, JitX64.jitMaxBytes]; decide)
    simpa [u64LeBytes] using encodeJitList_last h1

private theorem encode_lowerInstrAt (m : FlatMod0) (fnIdx cur : Nat)
    (fn : FlatFn0) (ins : Instr0)
    (hf : getFn? m.fns fnIdx = some fn)
    (htot : totalBytesSpec m ≤ JitX64.jitMaxBytes)
    (hcur : cur + instrBytesSpec ins ≤ totalBytesSpec m)
    (hval : instrValidRaw m.fns fn ins = true)
    (hreg : fn.numRegs ≤ maxRegs)
    (himm : opKind ins.op = .checkMem → ins.imm < u32Mod) :
    encodeJitList cur (JitX64.lowerInstrAt m fnIdx cur ins) =
      .ok (specInstrBytes cur ins (instrStartOffSpec m fnIdx ins.imm)
        (fnStartOffSpec m ins.imm)) := by
  have hbdF : cur + jitFuelPrefixBytesSpec ≤ JitX64.jitMaxBytes := by
    unfold instrBytesSpec at hcur; omega
  have hbdB : cur + jitFuelPrefixBytesSpec + instrBodyBytesSpec ins ≤ totalBytesSpec m := by
    unfold instrBytesSpec at hcur; omega
  have hfp := encode_lowerFuelPrefix cur hbdF
  have hbody := encode_lowerInstrBodyAt m fnIdx (cur + jitFuelPrefixBytesSpec) fn ins
    hf htot hbdB hval hreg himm
  have hfpLen : (specFuelPrefixBytes cur).length = jitFuelPrefixBytesSpec :=
    specFuelPrefixBytes_length cur
  unfold JitX64.lowerInstrAt specInstrBytes
  exact encodeJitList_append' hfp hbody (by rw [hfpLen])

private theorem encode_lowerCodeAux (m : FlatMod0) (fnIdx : Nat) (fn : FlatFn0)
    (hf : getFn? m.fns fnIdx = some fn)
    (htot : totalBytesSpec m ≤ JitX64.jitMaxBytes)
    (hreg : fn.numRegs ≤ maxRegs) :
    ∀ (code : List Instr0) (cur : Nat),
      cur + codeBytesSpec code ≤ totalBytesSpec m →
      (∀ ins ∈ code, instrValidRaw m.fns fn ins = true) →
      (∀ ins ∈ code, opKind ins.op = .checkMem → ins.imm < u32Mod) →
      encodeJitList cur (JitX64.lowerCodeAux m fnIdx cur code) =
        .ok (specLowerCodeBytes m fnIdx cur code)
  | [], _, _, _, _ => rfl
  | ins :: rest, cur, hbd, hval, himm => by
    unfold JitX64.lowerCodeAux specLowerCodeBytes
    have hcur1 : cur + instrBytesSpec ins ≤ totalBytesSpec m := by
      simp only [codeBytesSpec] at hbd; omega
    have hhead := encode_lowerInstrAt m fnIdx cur fn ins hf htot hcur1
      (hval ins List.mem_cons_self) hreg (himm ins List.mem_cons_self)
    have hrest := encode_lowerCodeAux m fnIdx fn hf htot hreg rest (cur + instrBytesSpec ins)
      (by simp only [codeBytesSpec] at hbd; omega)
      (fun x hx => hval x (List.mem_cons_of_mem _ hx))
      (fun x hx => himm x (List.mem_cons_of_mem _ hx))
    have hlen := specInstrBytes_length cur ins (instrStartOffSpec m fnIdx ins.imm)
      (fnStartOffSpec m ins.imm)
    rw [← instrBytesSpec_eq]
    exact encodeJitList_append' hhead hrest (by rw [hlen])

private theorem encode_lowerFnAt (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0)
    (hf : getFn? m.fns fnIdx = some fn)
    (htot : totalBytesSpec m ≤ JitX64.jitMaxBytes)
    (hbd : cur + fnBytesSpec fn ≤ totalBytesSpec m)
    (hle : fn.numArgs ≤ fn.numRegs) (hreg : fn.numRegs ≤ maxRegs)
    (hval : ∀ ins ∈ fn.code, instrValidRaw m.fns fn ins = true)
    (himm : ∀ ins ∈ fn.code, opKind ins.op = .checkMem → ins.imm < u32Mod) :
    encodeJitList cur (JitX64.lowerFnAt m fnIdx cur fn) =
      .ok (specLowerFnBytes m fnIdx cur fn) := by
  unfold JitX64.lowerFnAt specLowerFnBytes
  have hproBd : cur + JitX64.fnPrologueBytes fn ≤ JitX64.jitMaxBytes := by
    rw [← fnPrologueBytesSpec_eq]
    simp only [fnBytesSpec] at hbd; omega
  have hhi : fn.numRegs < 2 ^ 64 := by dsimp only [maxRegs] at hreg; omega
  have hpro := encode_lowerFnPrologue cur fn hle hhi hproBd
  have hcode := encode_lowerCodeAux m fnIdx fn hf htot hreg fn.code
    (cur + fnPrologueBytesSpec fn) (by simp only [fnBytesSpec] at hbd; omega) hval himm
  have hproLen : (specFnPrologueBytes fn.numArgs fn.numRegs).length = fnPrologueBytesSpec fn := by
    rw [specFnPrologueBytes_length]; rfl
  rw [← fnPrologueBytesSpec_eq]
  exact encodeJitList_append' hpro hcode (by rw [hproLen])

private theorem encode_lowerFnsAux (m : FlatMod0)
    (htot : totalBytesSpec m ≤ JitX64.jitMaxBytes) :
    ∀ (fns : List FlatFn0) (fnIdx cur : Nat),
      (∀ k fn, getFn? fns k = some fn → getFn? m.fns (fnIdx + k) = some fn) →
      fnsRegsOk fns = true →
      cur + fnsBytesSpec fns ≤ totalBytesSpec m →
      (∀ fn ∈ fns, ∀ ins ∈ fn.code, instrValidRaw m.fns fn ins = true) →
      (∀ fn ∈ fns, ∀ ins ∈ fn.code, opKind ins.op = .checkMem → ins.imm < u32Mod) →
      encodeJitList cur (JitX64.lowerFnsAux m fnIdx cur fns) =
        .ok (specLowerFnsBytes m fnIdx cur fns)
  | [], _, _, _, _, _, _, _ => rfl
  | fn :: rest, fnIdx, cur, hget, hregs, hbd, hval, himm => by
    unfold JitX64.lowerFnsAux specLowerFnsBytes
    simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq] at hregs
    have hf0 : getFn? m.fns fnIdx = some fn := by simpa using hget 0 fn rfl
    have hfnBd : cur + fnBytesSpec fn ≤ totalBytesSpec m := by
      simp only [fnsBytesSpec] at hbd; omega
    have hhead := encode_lowerFnAt m fnIdx cur fn hf0 htot hfnBd hregs.1.1 hregs.1.2
      (hval fn List.mem_cons_self) (himm fn List.mem_cons_self)
    have hrest := encode_lowerFnsAux m htot rest (fnIdx + 1) (cur + fnBytesSpec fn)
      (fun k f hk => by
        rw [show fnIdx + 1 + k = fnIdx + (k + 1) by omega]
        exact hget (k + 1) f hk)
      hregs.2
      (by simp only [fnsBytesSpec] at hbd; omega)
      (fun f hf => hval f (List.mem_cons_of_mem _ hf))
      (fun f hf => himm f (List.mem_cons_of_mem _ hf))
    have hfnLen := specLowerFnBytes_length m fnIdx cur fn
    rw [← fnBytesSpec_eq]
    exact encodeJitList_append' hhead hrest (by rw [hfnLen])

/-- Pure `FlatMod0` machine-byte bridge: under `ModuleOk m`, checkMem `< u32Mod`, and
`totalBytesSpec m ≤ jitMaxBytes`, `encodeJitInstrs (lowerMod m)` emits `specLowerModBytes m`
byte-for-byte. -/
public theorem encode_lowerMod_eq_specLowerModBytes (m : FlatMod0)
    (hm : ModuleOk m)
    (himm : ∀ fn ∈ m.fns, ∀ ins ∈ fn.code, opKind ins.op = .checkMem → ins.imm < u32Mod)
    (htot : totalBytesSpec m ≤ JitX64.jitMaxBytes) :
    ∃ bs : ByteArray,
      JitX64.encodeJitInstrs (JitX64.lowerMod m) = .ok bs ∧
      bs.data.toList = specLowerModBytes m := by
  have hmodBool : moduleOkBool m = true := hm
  unfold moduleOkBool at hmodBool
  rw [Bool.and_eq_true] at hmodBool
  have hhdr : headerOk m = true := hmodBool.1
  unfold headerOk at hhdr
  cases hfl : m.fns with
  | nil => rw [hfl] at hhdr; cases hhdr
  | cons fn0 restFns =>
    have hregs : fnsRegsOk m.fns = true := by
      rw [hfl] at hhdr
      simp only [Bool.and_eq_true] at hhdr
      rw [hfl]; exact hhdr.2
    have hvalFns : ∀ fn ∈ m.fns, ∀ ins ∈ fn.code, instrValidRaw m.fns fn ins = true := by
      have hfok := hmodBool.2
      have hgo : ∀ (fns : List FlatFn0), fnsOkBool m.fns fns = true →
          ∀ fn ∈ fns, ∀ ins ∈ fn.code, instrValidRaw m.fns fn ins = true := by
        intro fns hc fn hmem ins him
        induction fns with
        | nil => cases hmem
        | cons f rs ih =>
          simp only [fnsOkBool, Bool.and_eq_true] at hc
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · unfold fnOkBool at hc
            have hc1 := (Bool.and_eq_true _ _).mp hc.1
            have hco : ∀ (code : List Instr0) (k : Nat),
                codeOkAux m.fns fn k code = true →
                ∀ ins ∈ code, instrValidRaw m.fns fn ins = true := by
              intro code k hko ins0 hi0
              induction code generalizing k with
              | nil => cases hi0
              | cons c cs ihc =>
                simp only [codeOkAux, Bool.and_eq_true] at hko
                rcases List.mem_cons.mp hi0 with rfl | hi'
                · exact hko.1.1.1
                · exact ihc (k + 1) hko.2 hi'
            exact hco fn.code 0 hc1.2 ins him
          · exact ih hc.2 hmem'
      exact hgo m.fns hfok
    have hstub := encode_lowerEntryStub m
    have hstubLen : (specEntryStubBytes m.outLen m.maxDepth).length = jitEntryStubBytesSpec :=
      specEntryStubBytes_length m.outLen m.maxDepth
    have hbdFns : jitEntryStubBytesSpec + fnsBytesSpec m.fns ≤ totalBytesSpec m := by
      unfold totalBytesSpec; omega
    have hfns := encode_lowerFnsAux m htot m.fns 0 jitEntryStubBytesSpec
      (fun _ _ hk => by simpa using hk) hregs hbdFns hvalFns himm
    have hfull := encodeJitList_append' hstub hfns (by rw [hstubLen]; omega)
    change encodeJitList 0 (JitX64.lowerMod m) = .ok (specLowerModBytes m) at hfull
    exact ⟨ByteArray.mk ⟨specLowerModBytes m⟩,
      (encodeJitInstrs_iff_encodeJitList (JitX64.lowerMod m) _).mpr ⟨_, hfull, rfl⟩, rfl⟩

/-! ## 4. Top-Level `jitCompileMod` & `jitCompileLqb0` Byte-for-Byte Equivalence -/

private theorem decodeInstrs_imm_lt (prog wordIdx : Nat) :
    ∀ (cnt : Nat) (ins : Instr0),
      ins ∈ decodeInstrs prog wordIdx cnt → ins.imm < u32Mod
  | 0, _, h => by simp [decodeInstrs] at h
  | k + 1, ins, h => by
    simp only [decodeInstrs, List.mem_cons] at h
    rcases h with rfl | h'
    · exact Nat.mod_lt _ (by decide)
    · exact decodeInstrs_imm_lt prog (wordIdx + 1) k ins h'

private theorem decodeFns_imm_lt (prog wordIdx totalWords : Nat) :
    ∀ (remFns : Nat) (fns : List FlatFn0) (endIdx : Nat),
      decodeFns prog wordIdx totalWords remFns = some (fns, endIdx) →
      ∀ fn ∈ fns, ∀ ins ∈ fn.code, ins.imm < u32Mod
  | 0, fns, endIdx, h => by
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, -⟩; intro _ hf; cases hf
  | k + 1, fns, endIdx, h => by
    unfold decodeFns at h
    cases hle : Nat.ble (wordIdx + 1) totalWords with
    | false => simp [hle] at h
    | true =>
      simp only [hle, ↓reduceIte] at h
      cases hres : Nat.beq ((Nat.shiftRight (readWord64 prog wordIdx) 16) % 65536) 0 &&
          Nat.ble ((Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod)
            (totalWords - (wordIdx + 1)) with
      | false => rw [hres] at h; simp at h
      | true =>
        rw [hres] at h
        simp only [↓reduceIte] at h
        cases hd : decodeFns prog
            (wordIdx + 1 + ((Nat.shiftRight (readWord64 prog wordIdx) 32) % u32Mod))
            totalWords k with
        | none => rw [hd] at h; cases h
        | some p =>
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, -⟩
          intro fn hmem ins hins
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact decodeInstrs_imm_lt _ _ _ ins hins
          · exact decodeFns_imm_lt prog _ totalWords k p.1 p.2 hd fn hmem' ins hins

public theorem decodeMod0_imm_lt {prog : Nat} {p : FlatMod0}
    (hdec : decodeMod0 prog = some p) :
    ∀ fn ∈ p.fns, ∀ ins ∈ fn.code, ins.imm < u32Mod := by
  unfold decodeMod0 at hdec
  cases hs : sizedBytesLen? prog with
  | none => rw [hs] at hdec; cases hdec
  | some byteLen =>
    rw [hs] at hdec
    cases hm8 : Nat.beq (byteLen % 8) 0 with
    | false => simp [hm8] at hdec
    | true =>
      simp only [hm8, ↓reduceIte] at hdec
      cases htw : Nat.ble 2 (byteLen / 8) with
      | false => simp [htw] at hdec
      | true =>
        simp only [htw, ↓reduceIte] at hdec
        cases hmag : Nat.beq (readWord64 prog 0 % u32Mod) lqb0Magic with
        | false => simp [hmag] at hdec
        | true =>
          simp only [hmag, ↓reduceIte] at hdec
          cases hd : decodeFns prog 2 (byteLen / 8)
              ((Nat.shiftRight (readWord64 prog 0) 32) % u32Mod) with
          | none => rw [hd] at hdec; cases hdec
          | some pr =>
            rw [hd] at hdec
            cases heq4 : Nat.beq pr.2 (byteLen / 8) with
            | false => simp [heq4] at hdec
            | true =>
              simp only [heq4, ↓reduceIte, Option.some.injEq] at hdec
              subst hdec
              exact decodeFns_imm_lt prog 2 (byteLen / 8) _ pr.1 pr.2 hd

private theorem sfiWrap_imm_lt {p : FlatMod0}
    (hp : ∀ fn ∈ p.fns, ∀ ins ∈ fn.code, ins.imm < u32Mod) :
    ∀ fn ∈ (sfiWrap p).fns, ∀ ins ∈ fn.code, opKind ins.op = .checkMem → ins.imm < u32Mod := by
  have htrap : ∀ fn ∈ trapMod0.fns, ∀ ins ∈ fn.code,
      opKind ins.op = .checkMem → ins.imm < u32Mod := by
    intro fn hf ins hi hk
    simp only [trapMod0, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi; rw [show opKind mkTrap.op = .trap from rfl] at hk; cases hk
  unfold sfiWrap
  by_cases hm : moduleOkBool p = true
  · simp [hm]; exact fun fn hf ins hi _ => hp fn hf ins hi
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    by_cases hh : headerOk p = true
    · simp only [hh, ↓reduceIte]
      intro fn hf ins hi hk
      unfold wrapMod0 wrapFn at hf
      simp only [List.mem_map] at hf
      obtain ⟨fn0, hfn0, rfl⟩ := hf
      have hemit : ∀ (ins0 : Instr0) (ins1 : Instr0),
          ins1 ∈ emitInstr p.fns fn0 (pcMap p.fns fn0) ins0 →
          ins0.imm < u32Mod →
          opKind ins1.op = .checkMem → ins1.imm < u32Mod := by
        intro ins0 ins1 hmem hlt hk1
        unfold emitInstr at hmem
        split at hmem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem; rw [show opKind mkTrap.op = .trap from rfl] at hk1; cases hk1
        · cases hk0 : opKind ins0.op <;> simp only [hk0] at hmem
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · dsimp only [mkSfiCheckMem, mkInstr0, memOpWidth, u32Mod]
              repeat split <;> decide
            · rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · dsimp only [mkSfiCheckMem, mkInstr0, memOpWidth, u32Mod]
              repeat split <;> decide
            · rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; dsimp only at hk1; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; dsimp only at hk1; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl
            · rw [show opKind mkSfiCheckDepth.op = .checkDepth from rfl] at hk1; cases hk1
            · rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; exact hlt
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            subst hmem; rw [hk0] at hk1; cases hk1
      have hguard : ∀ (code : List Instr0),
          (∀ ins0 ∈ code, ins0.imm < u32Mod) →
          ∀ ins1 ∈ wrapCodeAux p.fns fn0 (pcMap p.fns fn0) code,
            opKind ins1.op = .checkMem → ins1.imm < u32Mod := by
        intro code hcode ins1 hins1 hk1
        induction code with
        | nil =>
          simp only [wrapCodeAux, List.mem_cons, List.not_mem_nil, or_false] at hins1
          subst hins1; rw [show opKind mkTrap.op = .trap from rfl] at hk1; cases hk1
        | cons c rest ih =>
          simp only [wrapCodeAux, List.mem_append] at hins1
          rcases hins1 with hleft | hright
          · exact hemit c ins1 hleft (hcode c List.mem_cons_self) hk1
          · exact ih (fun x hx => hcode x (List.mem_cons_of_mem _ hx)) hright
      exact hguard fn0.code (hp fn0 hfn0) ins hi hk
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]; exact htrap

private theorem sfiWrap_trapMod0' : sfiWrap trapMod0 = trapMod0 := by
  have h : moduleOkBool trapMod0 = true := trapMod0_ok
  simp [sfiWrap, h]

public theorem specLowerModBytes_eq_jitCompileMod {p : FlatMod0}
    (himm : ∀ fn ∈ p.fns, ∀ ins ∈ fn.code, ins.imm < u32Mod)
    (htot : totalBytesSpec (sfiWrap p) < JitX64.jitMaxBytes) :
    ∃ bs : ByteArray,
      JitX64.jitCompileMod p =
        .ok { arch := .x86_64, text := bs, entries := [("lqb0_jit_entry", 0)] } ∧
      bs.data.toList = specLowerModBytes (sfiWrap p) := by
  have hmOk : ModuleOk (sfiWrap p) := sfiWrap_total_safe p
  have himmW := sfiWrap_imm_lt himm
  obtain ⟨bs, hbs, hdat⟩ := encode_lowerMod_eq_specLowerModBytes (sfiWrap p) hmOk himmW (by omega)
  refine ⟨bs, ?_, hdat⟩
  unfold JitX64.jitCompileMod
  have htot' : JitX64.totalX64Bytes (sfiWrap p) < JitX64.jitMaxBytes := by
    rwa [← totalBytesSpec_eq]
  simp only [htot', ↓reduceIte, bind, Except.bind, hbs]

public theorem specLowerModBytes_eq_jitCompileMod_trapMod0 :
    ∃ bs : ByteArray,
      JitX64.jitCompileMod trapMod0 =
        .ok { arch := .x86_64, text := bs, entries := [("lqb0_jit_entry", 0)] } ∧
      bs.data.toList = specLowerModBytes trapMod0 :=
  specLowerModBytes_eq_jitCompileMod
    (by
      intro fn hf ins hi
      simp only [trapMod0, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi; decide)
    (by
      rw [sfiWrap_trapMod0']
      have h293 : totalBytesSpec trapMod0 = 293 := by decide
      rw [h293]; decide)

/-- Stage T2 metadata relation specialized to `JitX64.jitCompileLqb0`. -/
public abbrev JitEmitMetaRel (progBs : List UInt8) (outCap rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  JitEmitMetaRelOf JitX64.jitCompileLqb0 progBs outCap rc meta_ outBs'

/-- Total Stage T2 workspace-aware contract specialized to `JitX64.jitCompileLqb0`. -/
@[expose] public def JitEmitWorkRel (progBs : List UInt8) (outCap workWords rc : Nat)
    (meta_ : JitEmitMeta) (outBs' : List UInt8) : Prop :=
  if jitX64EmitWsWords progBs.length ≤ workWords then
    JitEmitMetaRel progBs outCap rc meta_ outBs'
  else
    (rc = emitStatusWorkTooSmall ∧ meta_ = ⟨0, 0, 0, false⟩) ∨
    JitEmitMetaRel progBs outCap rc meta_ outBs'

/-- Unconditional bridge from zero-ISA `SpecEmitMetaRel` to `JitEmitMetaRelOf JitX64.jitCompileLqb0`
across all wire inputs (valid modules, invalid headers, and undecodable byte streams). -/
public theorem jitEmitMetaRel_of_specEmitMetaRel {progBs : List UInt8} {outCap rc : Nat}
    {meta_ : JitEmitMeta} {outBs' : List UInt8}
    (h : SpecEmitMetaRel progBs outCap rc meta_ outBs') :
    JitEmitMetaRel progBs outCap rc meta_ outBs' := by
  unfold SpecEmitMetaRel at h
  obtain ⟨hout, hdep, hval, htot, hif⟩ := h
  unfold JitEmitMetaRel JitEmitMetaRelOf
  refine ⟨hout, hdep, hval, ?_⟩
  unfold JitX64.jitCompileLqb0
  cases hdec : decodeMod0 (encodeBytesU8 progBs) with
  | none =>
    dsimp only
    simp only [emitMod, hdec] at htot hif
    obtain ⟨bs, hcomp, hdat⟩ := specLowerModBytes_eq_jitCompileMod_trapMod0
    rw [hcomp]; dsimp only
    have hsz : bs.size = totalBytesSpec trapMod0 := by
      have : bs.size = bs.data.toList.length := by rw [Array.length_toList]; rfl
      rw [this, hdat, specLowerModBytes_length]
    have hlt : totalBytesSpec trapMod0 < jitMaxBytesSpec := by decide
    rw [ite_eq_left hlt] at hif
    refine ⟨htot.trans hsz.symm, ?_⟩
    by_cases hcap : bs.size ≤ outCap
    · rw [ite_eq_left hcap]
      rw [ite_eq_left (hsz ▸ hcap)] at hif
      obtain ⟨hrc, htake⟩ := hif
      refine ⟨hrc, ?_⟩
      rw [byteArray_toList_eq_data_toList, hdat, hsz, ← specLowerModBytes_length]
      exact htake
    · rw [ite_eq_right hcap]
      rw [ite_eq_right (fun hh => hcap (hsz ▸ hh))] at hif
      exact hif
  | some p =>
    dsimp only
    simp only [emitMod, hdec] at htot hif
    by_cases hlt : totalBytesSpec (sfiWrap p) < jitMaxBytesSpec
    · have hlt' : totalBytesSpec (sfiWrap p) < JitX64.jitMaxBytes := by
        dsimp only [jitMaxBytesSpec, JitX64.jitMaxBytes] at hlt ⊢; exact hlt
      obtain ⟨bs, hcomp, hdat⟩ :=
        specLowerModBytes_eq_jitCompileMod (decodeMod0_imm_lt hdec) hlt'
      rw [hcomp]; dsimp only
      have hsz : bs.size = totalBytesSpec (sfiWrap p) := by
        have : bs.size = bs.data.toList.length := by rw [Array.length_toList]; rfl
        rw [this, hdat, specLowerModBytes_length]
      rw [ite_eq_left hlt] at hif
      refine ⟨htot.trans hsz.symm, ?_⟩
      by_cases hcap : bs.size ≤ outCap
      · rw [ite_eq_left hcap]
        rw [ite_eq_left (hsz ▸ hcap)] at hif
        obtain ⟨hrc, htake⟩ := hif
        refine ⟨hrc, ?_⟩
        rw [byteArray_toList_eq_data_toList, hdat, hsz, ← specLowerModBytes_length]
        exact htake
      · rw [ite_eq_right hcap]
        rw [ite_eq_right (fun hh => hcap (hsz ▸ hh))] at hif
        exact hif
    · rw [ite_eq_right hlt] at hif
      have hge : ¬ JitX64.totalX64Bytes (sfiWrap p) < JitX64.jitMaxBytes := by
        rw [← totalBytesSpec_eq]; dsimp only [jitMaxBytesSpec, JitX64.jitMaxBytes] at hlt ⊢; omega
      unfold JitX64.jitCompileMod
      simp only [hge, ↓reduceIte]
      exact hif

public theorem jitEmitWorkRel_of_specEmitWorkRel {progBs : List UInt8}
    {outCap workWords rc : Nat} {meta_ : JitEmitMeta} {outBs' : List UInt8}
    (h : SpecEmitWorkRel progBs outCap workWords rc meta_ outBs') :
    JitEmitWorkRel progBs outCap workWords rc meta_ outBs' := by
  unfold SpecEmitWorkRel at h
  unfold JitEmitWorkRel
  split at h
  · rename_i hws
    rw [ite_eq_left hws]
    exact jitEmitMetaRel_of_specEmitMetaRel h
  · rename_i hws
    rw [ite_eq_right hws]
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (jitEmitMetaRel_of_specEmitMetaRel h2)

/-! ## 5. Unified 6-Arg Stage T2 `QbeUnit`, `QbeCallSpec`, `NativeProc`, & QBE Runners -/

@[expose] public def emitC0Unit : QbeUnit where
  mod := emitC0_module
  env := emitC0Env
  modOk := emitC0Mod_ok

@[expose] public def emitC0Exports : List Sym :=
  ["jit_x64_emit_lqb0"]

public theorem emitC0Mod_externs : emitC0Unit.mod.externs = [] := rfl

public instance emitC0Mod_noStackAlloc : ModuleNoStackAlloc emitC0Unit.mod :=
  ⟨by t_kernel_rfl⟩

@[expose] public def emitC0FlatMod : FlatModule :=
  FlatModule.ofModule emitC0Unit.mod

private theorem maxNativeArenaBytes_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by
  unfold maxNativeArenaBytes
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 40 < 64)

/-- Unified 6-arg Stage T2 C ABI for
`jit_x64_emit_lqb0(mod_ptr, mod_len, out_ptr, out_cap, work_ptr, work_cap_bytes) -> status`:
reads back `outCap` code bytes from scratch `0` and 32-byte 4-word `JitEmitMeta` from
`work_ptr[0..3]` (scratch `1`). -/
@[expose] public def emitC0ExecAbi (outCap workWords : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[outCap, 8 * workWords]
    #[(0, outCap), (1, 32)]

/-- Purely structural decidable input domain (`4 ≤ workWords` for the 32B `JitEmitMeta` readback;
undersized workspaces cleanly return `status = 3`). -/
@[expose] public def emitC0ExecDom (outCap workWords : Nat) : NativeDom :=
  fun ins =>
    nativeArenaDom (emitC0ExecAbi outCap workWords) maxNativeArenaBytes ins &&
      decide (ins[0]!.length < maxArenaLen) &&
      decide (4 ≤ workWords)

/-- Stage T2 postcondition: reads back `outs[0]` (`outCap` bytes) and `outs[1]` (`32`-byte 4-word
`JitEmitMeta`), satisfying `JitEmitWorkRel`. -/
@[expose] public def emitC0ExecPost (outCap workWords : Nat) : NativePost :=
  fun ins obs =>
    obs.outs.size = 2 ∧
    obs.outs[0]!.length = outCap ∧
    obs.outs[1]!.length = 32 ∧
    JitEmitWorkRel ins[0]! outCap workWords obs.rc.toNat
      (decodeJitEmitMeta obs.outs[1]!) obs.outs[0]!

public theorem emitC0ExecDom_of_len {progBs : List UInt8} {outCap workWords : Nat}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes) :
    emitC0ExecDom outCap workWords #[progBs] = true := by
  simp only [emitC0ExecDom, nativeArenaDom, NativeAbi.guardDom,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, hlen⟩, hw4⟩
  · simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, emitC0ExecAbi, NativeAbi.ofArgs]; omega
  · simp only [emitC0ExecAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem list_head_le_sum {xs : List (List UInt8)} (h : 1 ≤ xs.length) :
    (xs[0]'(by omega)).length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _⟩
  · simp at h
  · simp [Nat.le_add_right]

private theorem bytes64_replicate_zero' (n : Nat) :
    bytes64 (List.replicate n (0#64)) = List.replicate (8 * n) (0 : UInt8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show 8 * (n + 1) = 8 + 8 * n by omega,
      ← List.replicate_append_replicate, ← ih]
    rfl

private theorem array64_of_zero_bytes' {p : BitVec 64} {n : Nat} (h : 8 * n ≤ 2 ^ 64)
    (m : Mem 64) (hm : Eq ((List.replicate (8 * n) (0 : UInt8)).At p) m) :
    array64 p (List.replicate n (0#64)) m := by
  rw [← hm, ← bytes64_replicate_zero']
  exact array64_bytes p _ (by simpa using h)

private theorem array64_imp_bytes' (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) {m : Mem 64} (hm : array64 a xs m) :
    m = (bytes64 xs).At a := by
  induction xs generalizing a m with
  | nil =>
    rw [array64_nil, emp_iff] at hm
    exact hm.trans (list_At_nil_eq_empty a).symm
  | cons x xs ih =>
    rw [array64_cons] at hm
    obtain ⟨m1, m2, rfl, _, rfl, hm2⟩ := sep_iff.mp hm
    have hm2' := ih (a + 8) (by simp at h; omega) hm2
    have hl : (Int.toBytes 8 x.toInt).length + (bytes64 xs).length ≤ 2 ^ 64 := by
      simp only [Int.toBytes_length, bytes64_length]; simp at h; omega
    rw [hm2']
    have hEq := List.At_append (Int.toBytes 8 x.toInt) (bytes64 xs) a hl
    rw [Int.toBytes_length] at hEq
    exact hEq.symm

private theorem loadBytes32_array64' {p : BitVec 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (h4 : 4 ≤ ws.length) (hm : (array64 p ws ⋆ R) m) :
    ∃ metaBs : List UInt8,
      metaBs.length = 32 ∧
      m.loadBytes p 32 = some metaBs ∧
      decodeJitEmitMeta metaBs = metaOfWords ws := by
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
      sep_mono (fun _ h => (array64_imp_bytes' p [w0, w1, w2, w3] (by simp) h).symm) hm0
    have hlen32 : (bytes64 [w0, w1, w2, w3]).length = 32 := by
      simp [bytes64, Int.toBytes_length]
    have hload : m.loadBytes p 32 = some (bytes64 [w0, w1, w2, w3]) := by
      rw [← hlen32]
      exact loadBytes_sep_At (by omega) hm1
    refine ⟨bytes64 [w0, w1, w2, w3], hlen32, hload, ?_⟩
    have hl0 : (Int.toBytes 8 w0.toInt).length = 8 := Int.toBytes_length 8 _
    have hl1 : (Int.toBytes 8 w1.toInt).length = 8 := Int.toBytes_length 8 _
    have hl2 : (Int.toBytes 8 w2.toInt).length = 8 := Int.toBytes_length 8 _
    have hl3 : (Int.toBytes 8 w3.toInt).length = 8 := Int.toBytes_length 8 _
    have hb : bytes64 [w0, w1, w2, w3] =
        Int.toBytes 8 w0.toInt ++
          (Int.toBytes 8 w1.toInt ++
            (Int.toBytes 8 w2.toInt ++ Int.toBytes 8 w3.toInt)) := by
      simp [bytes64]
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
    unfold decodeJitEmitMeta metaOfWords
    rw [ht0, ht1, ht2, ht3,
      decodeU64LE_toBytes8, decodeU64LE_toBytes8, decodeU64LE_toBytes8, decodeU64LE_toBytes8]
    rfl

public theorem emitC0Exec_callSpec (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    QbeCallSpec emitC0Unit "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
      (emitC0ExecDom outCap workWords) (emitC0ExecPost outCap workWords) := by
  refine ⟨jit_x64_emit_lqb0_body,
    by simp [emitC0Unit, emitC0_module, emitC0_fns, sfiWrapC0_fns, jitX64Backend_fns,
      jit_x64_emit_lqb0, nativeSig, emitC0ExecAbi, NativeAbi.ofArgs],
    by simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed,
      emitC0ExecAbi, NativeAbi.ofArgs]; omega,
    fun ins hdom => by
      simp only [emitC0ExecDom, Bool.and_eq_true] at hdom
      exact hdom.1.1, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hmaxLt := maxNativeArenaBytes_lt_pow64
  simp only [emitC0ExecDom, Bool.and_eq_true, decide_eq_true_eq] at hdom
  obtain ⟨⟨harenaDom, hlenLt⟩, _⟩ := hdom
  have hsum : (ins.toList.map List.length).sum + (outCap + 8 * workWords) ≤
      maxNativeArenaBytes := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom harenaDom)
    simpa [emitC0ExecAbi, NativeAbi.ofArgs] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom harenaDom
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, emitC0ExecAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by
    simpa [emitC0ExecAbi, NativeAbi.ofArgs] using hscrLen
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
    hscrEq 0 (by simp [emitC0ExecAbi, NativeAbi.ofArgs])
  have hws0 : ws0 = List.replicate (8 * workWords) 0 :=
    hscrEq 1 (by simp [emitC0ExecAbi, NativeAbi.ofArgs])
  have hb0le : b0.length ≤ (ins.toList.map List.length).sum := by
    rw [hb0]
    change (ins.toList[0]'(by simp; omega)).length ≤ _
    exact list_head_le_sum (xs := ins.toList) (by simp; omega)
  have hlen0 : b0.length = (BitVec.ofNat 64 b0.length).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap : (BitVec.ofNat 64 out0.length).toNat = outCap := by
    rw [hout0, List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwcap : (BitVec.ofNat 64 ws0.length).toNat = 8 * workWords := by
    rw [hws0, List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm' : (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆
      array64 pw (List.replicate workWords (0#64)) ⋆ arenaMem inRest) m := by
    dsimp only [arenaMem] at hm
    rw [sep_emp] at hm
    have hm2 : (Eq (ws0.At pw) ⋆ (Eq (b0.At p0) ⋆ Eq (out0.At po) ⋆ arenaMem inRest)) m :=
      sep_ac hm
    rw [hws0] at hm2
    have hm3 := sep_mono (array64_of_zero_bytes' (p := pw) (n := workWords) (by omega)) hm2
    exact sep_ac hm3
  simp only [emitC0Unit, nativeArgs, evalNativeArg, emitC0ExecAbi, NativeAbi.ofArgs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine jit_x64_emit_lqb0_wp emitC0Env emitC0Env_has_materialize_mod
    emitC0Env_has_pass1 emitC0Env_has_pass2 _ m _ _
    ⟨b0, out0, List.replicate workWords (0#64), arenaMem inRest, hlen0, by rwa [← hi0],
      hcap.symm ▸ (by rw [hout0, List.length_replicate]),
      by rw [hout0, List.length_replicate]; omega,
      by simp [hw4], by simp [hwcap], by simp; omega, hm', ?_⟩
  intro rc outBs' ws' m' hlenOut hlenWs hrel hmOut
  have hol : outBs'.length = outCap := by rw [hlenOut, hout0, List.length_replicate]
  have hwl : ws'.length = workWords := by simpa using hlenWs
  have hmOutFirst : (Eq (outBs'.At po) ⋆
      (Eq (b0.At p0) ⋆ array64 pw ws' ⋆ arenaMem inRest)) m' := sep_ac hmOut
  have hload0 : m'.loadBytes po outCap = some outBs' := by
    rw [← hol]
    exact loadBytes_sep_At (by rw [hol]; omega) hmOutFirst
  have hmWsFirst : (array64 pw ws' ⋆
      (Eq (b0.At p0) ⋆ Eq (outBs'.At po) ⋆ arenaMem inRest)) m' := sep_ac hmOut
  obtain ⟨metaBs, hmetaLen, hload1, hmetaDec⟩ :=
    loadBytes32_array64' (by omega : 4 ≤ ws'.length) hmWsFirst
  have hro : ArenaReadsOuts m' [(po, out0), (pw, ws0)]
      #[(0, outCap), (1, 32)] #[outBs', metaBs] := by
    refine ⟨rfl, fun k hk => ?_⟩
    match k with
    | 0 => simpa [List.getD] using hload0
    | 1 => simpa [List.getD] using hload1
    | k + 2 => have : k + 2 < 2 := hk; omega
  refine ⟨#[outBs', metaBs], hro, ?_⟩
  dsimp only [emitC0ExecPost]
  rw [hi0]
  change #[outBs', metaBs].size = 2 ∧ outBs'.length = outCap ∧ metaBs.length = 32 ∧
    JitEmitWorkRel b0 outCap workWords rc.toNat (decodeJitEmitMeta metaBs) outBs'
  rw [hmetaDec]
  refine ⟨rfl, hol, hmetaLen, ?_⟩
  exact jitEmitWorkRel_of_specEmitWorkRel (by simpa [hcap] using hrel)

/-- Arch-free verified `NativeProc` for unified 6-arg Stage T2 `jit_x64_emit_lqb0`
(`4 ≤ workWords`). -/
@[expose] public def emitC0ExecProc (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    NativeProc where
  unit := emitC0Unit
  fn := "jit_x64_emit_lqb0"
  abi := emitC0ExecAbi outCap workWords
  dom := emitC0ExecDom outCap workWords
  post := emitC0ExecPost outCap workWords
  spec := emitC0Exec_callSpec outCap workWords hw4

public instance (outCap workWords : Nat) (hw4 : 4 ≤ workWords) :
    ModuleNoStackAlloc (emitC0ExecProc outCap workWords hw4).unit.mod :=
  emitC0Mod_noStackAlloc

@[expose] public def runJitX64EmitQbe (progBs : List UInt8) (outCap workWords qbeFuel : Nat) :
    InterpCallResult :=
  interpFlatCall emitC0FlatMod "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
    #[progBs] qbeFuel

@[expose] public def runJitX64EmitQbeBA (progBs : List UInt8) (outCap workWords qbeFuel : Nat) :
    InterpCallResult :=
  (interpFlatCallBA emitC0FlatMod "jit_x64_emit_lqb0" (emitC0ExecAbi outCap workWords)
    (inputsToByteArrays #[progBs]) qbeFuel).toCallResult

public theorem runJitX64EmitQbe_sound {progBs : List UInt8} {outCap workWords qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitX64EmitQbe progBs outCap workWords qbeFuel = .ok obs) :
    emitC0ExecPost outCap workWords #[progBs] obs := by
  have hret := interpFlatCall_returns (P := emitC0ExecProc outCap workWords hw4)
    emitC0Mod_externs (emitC0ExecDom_of_len hlen hw4 hfit) hrun
    (FlatModule.ofModule_refines emitC0Unit.mod)
  exact NativeProc.post_of_returns hret

public theorem runJitX64EmitQbeBA_sound {progBs : List UInt8} {outCap workWords qbeFuel : Nat}
    {obs : NativeObs}
    (hlen : progBs.length < maxArenaLen) (hw4 : 4 ≤ workWords)
    (hfit : progBs.length + outCap + 8 * workWords ≤ maxNativeArenaBytes)
    (hrun : runJitX64EmitQbeBA progBs outCap workWords qbeFuel = .ok obs) :
    emitC0ExecPost outCap workWords #[progBs] obs := by
  unfold runJitX64EmitQbeBA at hrun
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  exact runJitX64EmitQbe_sound hlen hw4 hfit hrun

#assert_std3 encode_lowerMod_eq_specLowerModBytes
#assert_std3 jitEmitMetaRel_of_specEmitMetaRel
#assert_std3 emitC0Exec_callSpec

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0
