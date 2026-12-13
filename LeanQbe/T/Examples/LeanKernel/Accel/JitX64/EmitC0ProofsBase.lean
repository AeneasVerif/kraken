/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Base Pure Byte Lemmas & FrameCalc Emitter WP Proofs (`JitX64.EmitC0ProofsBase`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken` imports, `framecalc.check true`, `<= std3`):
1. Pure `u64LeBytes` / `spliceBytes` / `spec*Bytes` length and composition theorems.
2. O(1) `wp_call_*` step combinators avoiding continuation unfolding.
3. FrameCalc WP proofs for all 13 x86-64 emitter primitives and instruction encoders:
   `jit_emit_le`, `jit_slot_disp_bytes`, `jit_emit_r15_op`, `jit_emit_rel32`,
   `jit_emit_entry_stub`, `jit_emit_fn_prologue`, `jit_emit_fuel_prefix`, `jit_binop_bytes`,
   `jit_instr_bytes`, `jit_emit_binop`, `jit_emit_call`, `jit_emit_op_body`, and
   `jit_emit_instr`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure `List`, `u64LeBytes`, `spliceBytes`, & Length Lemmas -/

theorem bytesToNats_length (bs : List UInt8) : (bytesToNats bs).length = bs.length := by
  simp [bytesToNats]

theorem bytesToNats_inj : ∀ {a b : List UInt8}, bytesToNats a = bytesToNats b → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [bytesToNats, List.map_cons, List.cons.injEq] at h
    rw [UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.1), bytesToNats_inj h.2]

theorem nat_shl_or_lt {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

theorem sep_eq_target_l {p : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (bs₁.At p) ⋆ R) m) (heq : bs₁ = bs₂) :
    (Eq (bs₂.At p) ⋆ R) m := heq ▸ hm

theorem u64LeBytes_length (val w : Nat) : (u64LeBytes val w).length = w := by
  induction w generalizing val with
  | zero => rfl
  | succ k ih => simp [u64LeBytes, ih]

theorem u64LeBytes_mod (val w : Nat) :
    u64LeBytes (val % 2 ^ (8 * w)) w = u64LeBytes val w := by
  induction w generalizing val with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
      rw [Nat.mul_add, Nat.pow_add]
    simp only [u64LeBytes]
    rw [hpow, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, ih (val / 256)]

theorem u64LeBytes_mod_u32 (val : Nat) :
    u64LeBytes (val % u32Mod) 4 = u64LeBytes val 4 := by
  simpa [u32Mod] using u64LeBytes_mod val 4

theorem spliceBytes_length {outBs bs : List UInt8} {pos : Nat}
    (h : pos + bs.length ≤ outBs.length) :
    (spliceBytes outBs pos bs).length = outBs.length := by
  unfold spliceBytes
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem spliceBytes_nil (outBs : List UInt8) (pos : Nat) :
    spliceBytes outBs pos [] = outBs := by
  unfold spliceBytes
  simp [List.take_append_drop]

theorem spliceBytes_spliceBytes {outBs bs1 bs2 : List UInt8} {pos : Nat}
    (h : pos + bs1.length + bs2.length ≤ outBs.length) :
    spliceBytes (spliceBytes outBs pos bs1) (pos + bs1.length) bs2 =
      spliceBytes outBs pos (bs1 ++ bs2) := by
  have h1 : (outBs.take pos ++ bs1).length = pos + bs1.length := by
    rw [List.length_append, List.length_take_of_le (by omega)]
  have htk :
      ((outBs.take pos ++ bs1) ++ outBs.drop (pos + bs1.length)).take (pos + bs1.length) =
        outBs.take pos ++ bs1 := List.take_left' h1
  have hdp :
      ((outBs.take pos ++ bs1) ++ outBs.drop (pos + bs1.length)).drop
          (pos + bs1.length + bs2.length) =
        outBs.drop (pos + (bs1 ++ bs2).length) := by
    rw [← List.drop_drop, List.drop_left' h1, List.drop_drop, List.length_append, Nat.add_assoc]
  simp only [spliceBytes, ← List.append_assoc, htk, hdp]

theorem spliceBytes_take_zero {outBs bs : List UInt8} (_h : bs.length ≤ outBs.length) :
    (spliceBytes outBs 0 bs).take bs.length = bs := by
  unfold spliceBytes
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  exact List.take_left

private theorem setNat_bytesToNats (bs : List UInt8) (pos v : Nat) (h : pos < bs.length) :
    setNat (bytesToNats bs) pos (v % 256) =
      bytesToNats (spliceBytes bs pos [UInt8.ofNat (v % 256)]) := by
  induction bs generalizing pos with
  | nil => cases h
  | cons b rest ih =>
    cases pos with
    | zero =>
      simp only [bytesToNats, setNat, spliceBytes, List.map_cons, List.take_zero, List.nil_append,
        List.length_singleton, Nat.zero_add, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.cons.injEq, and_true]
      rw [UInt8.toNat_ofNat', Nat.mod_mod]
    | succ k =>
      have hk : k < rest.length := by simpa using h
      simp only [bytesToNats, setNat, spliceBytes, List.map_cons, List.take_succ_cons,
        List.length_singleton, List.drop_succ_cons, List.cons_append, List.cons.injEq, true_and]
      simpa only [bytesToNats, spliceBytes, List.length_singleton, List.cons_append] using ih k hk

theorem storeLE_bytesToNats_eq_splice (w : Nat) :
    ∀ (bs : List UInt8) (pos val : Nat), pos + w ≤ bs.length →
      storeLE (bytesToNats bs) pos val w = bytesToNats (spliceBytes bs pos (u64LeBytes val w)) := by
  induction w with
  | zero =>
    intro bs pos val _
    simp [storeLE, u64LeBytes, spliceBytes_nil]
  | succ k ih =>
    intro bs pos val hle
    unfold storeLE
    rw [setNat_bytesToNats bs pos val (by omega)]
    let bs1 := spliceBytes bs pos [UInt8.ofNat (val % 256)]
    have hlen1 : bs1.length = bs.length :=
      spliceBytes_length (by simpa using (by omega : pos + 1 ≤ bs.length))
    rw [ih bs1 (pos + 1) (val / 256) (by omega)]
    congr 1
    have hsp := spliceBytes_spliceBytes (outBs := bs) (bs1 := [UInt8.ofNat (val % 256)])
      (bs2 := u64LeBytes (val / 256) k) (pos := pos)
      (by simp only [List.length_singleton, u64LeBytes_length]; omega)
    simpa [bs1, u64LeBytes] using hsp

theorem slotDispBytesSpec_le_4 (r : Nat) : slotDispBytesSpec r ≤ 4 := by
  by_cases h0 : r % 256 = 0 <;> by_cases h1 : r % 256 ≤ 15 <;>
    simp [slotDispBytesSpec, h0, h1]

theorem specR15Op_length (opc reg3 slot : Nat) :
    (specR15Op opc reg3 slot).length = 3 + slotDispBytesSpec slot := by
  unfold specR15Op slotDispBytesSpec
  dsimp only
  split <;> simp [u64LeBytes]
  split <;> simp [u64LeBytes]

theorem specRel32_length (fromOff insLen toOff : Nat) :
    (specRel32 fromOff insLen toOff).length = 4 := by
  unfold specRel32; exact u64LeBytes_length _ 4

theorem specEntryStubBytes_length (outLen maxDepth : Nat) :
    (specEntryStubBytes outLen maxDepth).length = jitEntryStubBytesSpec := by
  unfold specEntryStubBytes specEntryStubPart1 specEntryStubPart2 specEntryStubPart3
    jitEntryStubBytesSpec
  simp [u64LeBytes_length]

theorem specFnPrologueBytes_length (na nr : Nat) :
    (specFnPrologueBytes na nr).length = 38 + slotDispBytesSpec na := by
  unfold specFnPrologueBytes
  simp [List.length_append, specR15Op_length, u64LeBytes_length]
  omega

theorem specFuelPrefixBytes_length (cur : Nat) :
    (specFuelPrefixBytes cur).length = jitFuelPrefixBytesSpec := by
  unfold specFuelPrefixBytes jitFuelPrefixBytesSpec
  simp [List.length_append, u64LeBytes_length, specRel32_length]

theorem specBinOpBytes_length (ins : Instr0) :
    (specBinOpBytes ins).length = binOpBytesSpec ins := by
  unfold specBinOpBytes binOpBytesSpec
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    simp [List.length_append, specR15Op_length, u64LeBytes_length]
    omega
  | _ + 17 =>
    simp [List.length_append, specR15Op_length, u64LeBytes_length]
    omega

theorem specCallBytes_length (cur : Nat) (ins : Instr0) (callTgt : Nat) :
    (specCallBytes cur ins callTgt).length = 78 + slotDispBytesSpec ins.src1 +
      slotDispBytesSpec ins.dst := by
  unfold specCallBytes
  simp [List.length_append, specR15Op_length, specRel32_length, u64LeBytes_length]
  omega

theorem specInstrBodyBytes_length (cur : Nat) (ins : Instr0) (jmpTgt callTgt : Nat) :
    (specInstrBodyBytes cur ins jmpTgt callTgt).length = instrBodyBytesSpec ins := by
  unfold specInstrBodyBytes instrBodyBytesSpec
  cases opKind ins.op with
  | constLo => simp [List.length_append, specR15Op_length, u64LeBytes_length]; omega
  | constHi => simp [List.length_append, specR15Op_length, u64LeBytes_length]; omega
  | mov => simp [List.length_append, specR15Op_length]; omega
  | binOp => exact specBinOpBytes_length ins
  | load =>
    dsimp only
    by_cases h1 : ins.op = opLoad8
    · simp [h1, List.length_append, specR15Op_length, u64LeBytes_length]; omega
    · by_cases h2 : ins.op = opLoad32
      · simp [h2, List.length_append, specR15Op_length, u64LeBytes_length]; omega
      · simp [h1, h2, List.length_append, specR15Op_length, u64LeBytes_length]; omega
  | store =>
    dsimp only
    by_cases h1 : ins.op = opStore8
    · simp [h1, List.length_append, specR15Op_length, u64LeBytes_length]; omega
    · by_cases h2 : ins.op = opStore32
      · simp [h2, List.length_append, specR15Op_length, u64LeBytes_length]; omega
      · simp [h1, h2, List.length_append, specR15Op_length, u64LeBytes_length]; omega
  | jmp => simp [List.length_append, u64LeBytes_length, specRel32_length]
  | jnz => simp [List.length_append, specR15Op_length, u64LeBytes_length, specRel32_length]; omega
  | call => exact specCallBytes_length cur ins callTgt
  | ret => simp [List.length_append, specR15Op_length, u64LeBytes_length]; omega
  | checkMem =>
    simp [List.length_append, specR15Op_length, u64LeBytes_length, specRel32_length]; omega
  | checkDepth => simp [List.length_append, u64LeBytes_length, specRel32_length]
  | trap => simp [List.length_append, u64LeBytes_length, specRel32_length]
  | bad => simp [List.length_append, u64LeBytes_length, specRel32_length]

theorem specInstrBytes_length (cur : Nat) (ins : Instr0) (jmpTgt callTgt : Nat) :
    (specInstrBytes cur ins jmpTgt callTgt).length = instrBytesSpec ins := by
  simp only [specInstrBytes, instrBytesSpec, List.length_append,
    specFuelPrefixBytes_length, specInstrBodyBytes_length]

theorem specLowerCodeBytes_length (m : FlatMod0) (fnIdx cur : Nat) (code : List Instr0) :
    (specLowerCodeBytes m fnIdx cur code).length = codeBytesSpec code := by
  induction code generalizing cur with
  | nil => rfl
  | cons ins rest ih =>
    simp only [specLowerCodeBytes, codeBytesSpec, List.length_append, specInstrBytes_length, ih]

theorem specLowerFnBytes_length (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) :
    (specLowerFnBytes m fnIdx cur fn).length = fnBytesSpec fn := by
  simp only [specLowerFnBytes, fnBytesSpec, fnPrologueBytesSpec, List.length_append,
    specFnPrologueBytes_length, specLowerCodeBytes_length]

theorem specLowerFnsBytes_length (m : FlatMod0) (fnIdx cur : Nat) (fns : List FlatFn0) :
    (specLowerFnsBytes m fnIdx cur fns).length = fnsBytesSpec fns := by
  induction fns generalizing fnIdx cur with
  | nil => rfl
  | cons fn rest ih =>
    simp only [specLowerFnsBytes, fnsBytesSpec, List.length_append, specLowerFnBytes_length, ih]

theorem specLowerModBytes_length (m : FlatMod0) :
    (specLowerModBytes m).length = totalBytesSpec m := by
  simp only [specLowerModBytes, totalBytesSpec, List.length_append,
    specEntryStubBytes_length, specLowerFnsBytes_length]

/-! ## 2. Leaf Arithmetic & Byte I/O WP Proofs (`jit_emit_le` .. `jit_emit_rel32`) -/

theorem jit_emit_le_wp (Γ : Env) (hStore : Γ.Has "lqb0_store_le" CoreVM.lqb0StoreLeSpec) :
    ∀ xs m Q X, jitEmitLeSpec xs m Q X → Func.wp Γ jit_emit_le_body xs m Q X := by
  rintro ⟨outPtr, pos, val, w, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hw8, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_le_body
  sym =>
    fsteps
    ftactic =>
      refine ⟨_, X, hStore _ m _ X ⟨outBs, R, Nat.le_of_lt hfit, hw8, hbounds, hm, ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      intro bs' m' _ hbs' hm'
      dsimp only [Arg.val] at hbs' hm' ⊢
      rw [storeLE_bytesToNats_eq_splice w.toNat outBs pos.toNat val.toNat hbounds] at hbs'
      have heq := bytesToNats_inj hbs'
      rw [heq] at hm'
      sym => fsteps; tactic => exact hm'

theorem jit_slot_disp_bytes_wp (Γ : Env) :
    ∀ xs m Q X, jitSlotDispBytesSpec xs m Q X → Func.wp Γ jit_slot_disp_bytes_body xs m Q X := by
  rintro ⟨r, ⟨⟩⟩ m Q X hQ
  unfold Func.wp jit_slot_disp_bytes_body
  sym =>
    fsteps
    · tactic =>
        have hid : (r &&& 255#64).toNat = r.toNat % 256 := by
          rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have h0 : r.toNat % 256 = 0 := by bv_omega
        simpa [jitSlotDispBytesSpec, slotDispBytesSpec, h0] using hQ
    · tactic =>
        have hid : (r &&& 255#64).toNat = r.toNat % 256 := by
          rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have hne0 : r.toNat % 256 ≠ 0 := by bv_omega
        have hle15 : r.toNat % 256 ≤ 15 := by bv_omega
        simpa [jitSlotDispBytesSpec, slotDispBytesSpec, hne0, hle15] using hQ
    · tactic =>
        have hid : (r &&& 255#64).toNat = r.toNat % 256 := by
          rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have hne0 : r.toNat % 256 ≠ 0 := by bv_omega
        have hgt15 : ¬ r.toNat % 256 ≤ 15 := by bv_omega
        simpa [jitSlotDispBytesSpec, slotDispBytesSpec, hne0, hgt15] using hQ

/-! ## 3. O(1) `wp_call_*` Call-Elimination Combinators -/

theorem wp_call_jit_emit_le {Γ : Env} (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos val : BitVec 64) (wNat : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos) (hval : a3.val = val)
    (hw : a4.val = BitVec.ofNat 64 wNat)
    (hfit : outBs.length < 2 ^ 64) (hw8 : wNat ≤ 8)
    (hbounds : pos.toNat + wNat ≤ outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos.toNat (u64LeBytes val.toNat wNat)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64 wNat, ())) m') :
    wp Γ Q X (.call "jit_emit_le" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hEmit (a1.val, a2.val, a3.val, a4.val, ()) m _ X ⟨outBs, R, hfit, ?_, ?_, ?_, ?_⟩
  · rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hw8
  · rw [hpos, hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hbounds
  · rw [hptr]; exact hm
  · intro m' hm'
    rw [hptr, hpos, hval, hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hm'
    rw [hpos, hw]
    exact hk m' hm'

theorem wp_call_jit_slot_disp {Γ : Env} (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (slotDispBytesSpec a1.val.toNat), ())) m) :
    wp Γ Q X (.call "jit_slot_disp_bytes" (as := [i64]) (bs := [i64]) (a1, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hDisp (a1.val, ()) m _ X hk

theorem wp_call_jit_emit_r15_op {Γ : Env} (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (opc reg3 slot : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hopc : a3.val = BitVec.ofNat 64 opc) (hreg : a4.val = BitVec.ofNat 64 reg3)
    (hslot : a5.val.toNat = slot)
    (hopcLt : opc < 2 ^ 64) (hregLt : reg3 < 2 ^ 64)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos.toNat + (specR15Op opc reg3 slot).length ≤ outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos.toNat (specR15Op opc reg3 slot)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64 (specR15Op opc reg3 slot).length, ())) m') :
    wp Γ Q X (.call "jit_emit_r15_op" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  have heq : specR15Op a3.val.toNat a4.val.toNat a5.val.toNat = specR15Op opc reg3 slot := by
    rw [hopc, hreg, hslot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopcLt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hregLt]
  refine hR15 (a1.val, a2.val, a3.val, a4.val, a5.val, ()) m _ X
    ⟨outBs, R, hfit, ?_, ?_, ?_⟩
  · rw [heq, hpos]; exact hbounds
  · rw [hptr]; exact hm
  · intro m' hm'
    rw [heq, hptr, hpos] at hm'
    rw [heq, hpos]
    exact hk m' hm'

theorem wp_call_jit_emit_rel32 {Γ : Env} (hRel : Γ.Has "jit_emit_rel32" jitEmitRel32Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (fromOff insLen toOff : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hfrom : a3.val.toNat = fromOff) (hins : a4.val.toNat = insLen) (hto : a5.val.toNat = toOff)
    (hfit : outBs.length < 2 ^ 64) (hbounds : pos.toNat + 4 ≤ outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos.toNat (specRel32 fromOff insLen toOff)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + 4#64, ())) m') :
    wp Γ Q X (.call "jit_emit_rel32" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hRel (a1.val, a2.val, a3.val, a4.val, a5.val, ()) m _ X ⟨outBs, R, hfit, ?_, ?_, ?_⟩
  · rw [hpos]; exact hbounds
  · rw [hptr]; exact hm
  · intro m' hm'
    rw [hptr, hpos, hfrom, hins, hto] at hm'
    rw [hpos]
    exact hk m' hm'

theorem wp_call_jit_emit_binop {Γ : Env} (hBin : Γ.Has "jit_emit_binop" jitEmitBinopSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (op dst src1 src2 : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hop : a3.val.toNat = op) (hdst : a4.val.toNat = dst)
    (hs1 : a5.val.toNat = src1) (hs2 : a6.val.toNat = src2)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos.toNat +
      (specBinOpBytes { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }).length ≤
        outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos.toNat
        (specBinOpBytes { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 })).At outPtr)
        ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64
        (specBinOpBytes { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }).length,
        ())) m') :
    wp Γ Q X (.call "jit_emit_binop" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hBin (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
    ⟨outBs, R, hfit, ?_, ?_, ?_⟩
  · rw [hpos, hop, hdst, hs1, hs2]; exact hbounds
  · rw [hptr]; exact hm
  · intro m' hm'
    rw [hptr, hpos, hop, hdst, hs1, hs2] at hm'
    rw [hpos, hop, hdst, hs1, hs2]
    exact hk m' hm'

theorem wp_call_jit_emit_call {Γ : Env} (hCall : Γ.Has "jit_emit_call" jitEmitCallSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (dst src1 src2 callTgt : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hdst : a3.val.toNat = dst) (hs1 : a4.val.toNat = src1)
    (hs2 : a5.val.toNat = src2) (htgt : a6.val.toNat = callTgt)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos.toNat +
      (specCallBytes pos.toNat
        { op := opCall, dst := dst, src1 := src1, src2 := src2, imm := 0 } callTgt).length ≤
        outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos.toNat
        (specCallBytes pos.toNat
          { op := opCall, dst := dst, src1 := src1, src2 := src2, imm := 0 }
          callTgt)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64
        (specCallBytes pos.toNat
          { op := opCall, dst := dst, src1 := src1, src2 := src2, imm := 0 }
          callTgt).length, ())) m') :
    wp Γ Q X (.call "jit_emit_call" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hCall (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
    ⟨outBs, R, hfit, ?_, ?_, ?_⟩
  · rw [hpos, hdst, hs1, hs2, htgt]; exact hbounds
  · rw [hptr]; exact hm
  · intro m' hm'
    rw [hptr, hpos, hdst, hs1, hs2, htgt] at hm'
    rw [hpos, hdst, hs1, hs2, htgt]
    exact hk m' hm'

/-! ## 4. Base Emitter WP Proofs -/

private theorem u64LeBytes_r15_hdr (opc modBits reg3 : Nat) (hm : modBits < 3) :
    u64LeBytes
      (0x49 ||| ((opc % 256) <<< 8) ||| ((modBits * 64 + (reg3 % 8) * 8 + 7) <<< 16)) 3 =
      [UInt8.ofNat 0x49, UInt8.ofNat (opc % 256),
        UInt8.ofNat (modBits * 64 + (reg3 % 8) * 8 + 7)] := by
  have h1 : opc % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : modBits * 64 + (reg3 % 8) * 8 + 7 < 256 := by
    have hr := Nat.mod_lt reg3 (by decide : 0 < 8); omega
  have ha : 0x49 ||| ((opc % 256) <<< 8) = 0x49 + 256 * (opc % 256) := by
    rw [Nat.or_comm, Nat.shiftLeft_eq, nat_shl_or_lt (by decide : 0x49 < 2 ^ 8)]; omega
  have hb : (0x49 + 256 * (opc % 256)) ||| ((modBits * 64 + (reg3 % 8) * 8 + 7) <<< 16) =
      0x49 + 256 * (opc % 256) + 65536 * (modBits * 64 + (reg3 % 8) * 8 + 7) := by
    rw [Nat.or_comm, Nat.shiftLeft_eq, nat_shl_or_lt (by omega : 0x49 + 256 * (opc % 256) < 2 ^ 16)]
    omega
  rw [ha, hb]
  rw [u64LeBytes,
    show (0x49 + 256 * (opc % 256) + 65536 * (modBits * 64 + (reg3 % 8) * 8 + 7)) % 256 =
      0x49 by omega,
    show (0x49 + 256 * (opc % 256) + 65536 * (modBits * 64 + (reg3 % 8) * 8 + 7)) / 256 =
      opc % 256 + 256 * (modBits * 64 + (reg3 % 8) * 8 + 7) by omega]
  rw [u64LeBytes,
    show (opc % 256 + 256 * (modBits * 64 + (reg3 % 8) * 8 + 7)) % 256 = opc % 256 by omega,
    show (opc % 256 + 256 * (modBits * 64 + (reg3 % 8) * 8 + 7)) / 256 =
      modBits * 64 + (reg3 % 8) * 8 + 7 by omega]
  rw [u64LeBytes, Nat.mod_eq_of_lt h2]
  rfl

private theorem r15_hdr_toNat (modBits : Nat) (hm : modBits < 3) (opc reg3 : BitVec 64) :
    ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
      ((BitVec.ofNat 64 modBits) <<< (6 : Nat) |||
        (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat =
      0x49 ||| ((opc.toNat % 256) <<< 8) |||
        ((modBits * 64 + (reg3.toNat % 8) * 8 + 7) <<< 16) := by
  have hopcNat : (opc &&& 255#64).toNat = opc.toNat % 256 := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hregNat : (reg3 &&& 7#64).toNat = reg3.toNat % 8 := by
    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hlt1 : opc.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  have hlt2 : reg3.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb1 : (reg3.toNat % 8) * 2 ^ 3 ||| 7 = (reg3.toNat % 8) * 8 + 7 :=
    nat_shl_or_lt (by decide : 7 < 2 ^ 3)
  have hb2 : (modBits * 2 ^ 6 ||| reg3.toNat % 8 * 2 ^ 3) ||| 7 =
      modBits * 64 + (reg3.toNat % 8) * 8 + 7 := by
    rw [Nat.or_assoc, hb1,
      nat_shl_or_lt (by omega : (reg3.toNat % 8) * 8 + 7 < 2 ^ 6)]; omega
  have hlo8 : 73 ||| (opc.toNat % 256) * 2 ^ 8 < 2 ^ 64 := by
    have hle : 73 ||| (opc.toNat % 256) * 2 ^ 8 ≤ 73 + (opc.toNat % 256) * 2 ^ 8 :=
      Nat.or_le_add
    omega
  have htot : (0x49 ||| ((opc.toNat % 256) <<< 8)) |||
      ((modBits * 64 + (reg3.toNat % 8) * 8 + 7) <<< 16) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have ha : 0x49 ||| (opc.toNat % 256) * 2 ^ 8 ≤ 0x49 + (opc.toNat % 256) * 2 ^ 8 :=
      Nat.or_le_add
    have hb : (0x49 ||| (opc.toNat % 256) * 2 ^ 8) |||
        (modBits * 64 + (reg3.toNat % 8) * 8 + 7) * 2 ^ 16 ≤
        (0x49 ||| (opc.toNat % 256) * 2 ^ 8) +
        (modBits * 64 + (reg3.toNat % 8) * 8 + 7) * 2 ^ 16 := Nat.or_le_add
    omega
  change ((73#64 ||| (opc &&& 255#64) <<< 8 |||
      ((BitVec.ofNat 64 modBits) <<< 6 ||| (reg3 &&& 7#64) <<< 3 ||| 7#64) <<< 16).toNat = _)
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, hopcNat, hregNat,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 73 % 2 ^ 64 = 73 from rfl, show 7 % 2 ^ 64 = 7 from rfl,
    Nat.mod_eq_of_lt (by omega : modBits < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : modBits * 2 ^ 6 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (reg3.toNat % 8) * 2 ^ 3 < 2 ^ 64),
    hb2,
    Nat.mod_eq_of_lt (by omega : (opc.toNat % 256) * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (modBits * 64 + (reg3.toNat % 8) * 8 + 7) * 2 ^ 16 < 2 ^ 64)]

theorem jit_emit_r15_op_wp (Γ : Env) (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec) :
    ∀ xs m Q X, jitEmitR15OpSpec xs m Q X → Func.wp Γ jit_emit_r15_op_body xs m Q X := by
  rintro ⟨outPtr, pos, opc, reg3, slot, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_r15_op_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  have hidxNat : (slot &&& 255#64).toNat = slot.toNat % 256 := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hspecLen := specR15Op_length opc.toNat reg3.toNat slot.toNat
  sym =>
    fsteps
    · -- 1 <= idx <= 15
      ftactic =>
        have hne0 : slot.toNat % 256 ≠ 0 := by bv_omega
        have hle15 : slot.toNat % 256 ≤ 15 := by bv_omega
        have hlen4 : (specR15Op opc.toNat reg3.toNat slot.toNat).length = 4 := by
          rw [hspecLen]; simp [slotDispBytesSpec, hne0, hle15]
        have hhdrEq := r15_hdr_toNat 1 (by decide) opc reg3
        refine wp_call_jit_emit_le hEmit outBs R outPtr pos _ 3
          rfl rfl rfl rfl hfit (by decide) (by omega) hm ?_
        intro m1 hm1
        sym =>
          fsteps
          ftactic =>
            have hlenOut1 : ∀ v,
                (spliceBytes outBs pos.toNat (u64LeBytes v 3)).length = outBs.length :=
              fun v => spliceBytes_length (by rw [u64LeBytes_length]; omega)
            have hdisp : ((slot &&& 255#64) * 8#64).toNat = 8 * (slot.toNat % 256) := by
              bv_omega
            refine wp_call_jit_emit_le hEmit _ R outPtr (pos + 3#64) ((slot &&& 255#64) * 8#64) 1
              rfl rfl rfl rfl (by rw [hlenOut1]; omega) (by decide)
              (by rw [hlenOut1]; bv_omega) hm1 ?_
            intro m2 hm2
            sym =>
              fsteps
              tactic =>
                dsimp only [Arg.val] at hm2
                rw [show ((1 : BitVec 64) <<< 6 ||| (reg3 &&& 7) <<< 3 ||| 7) =
                    ((1 : BitVec 64) <<< (6 : Nat) ||| (reg3 &&& 7) <<< (3 : Nat) ||| 7) from rfl]
                  at hm2
                have hcomp := spliceBytes_spliceBytes (outBs := outBs)
                  (bs1 := u64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((1 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3)
                  (bs2 := u64LeBytes ((slot &&& 255#64) * 8#64).toNat 1)
                  (pos := pos.toNat) (by simp only [u64LeBytes_length]; omega)
                rw [u64LeBytes_length] at hcomp
                have hpos3 : (pos + 3#64).toNat = pos.toNat + 3 := by bv_omega
                rw [← hpos3] at hcomp
                rw [hcomp] at hm2
                have hhdrEq' : ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((1 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat =
                    0x49 ||| ((opc.toNat % 256) <<< 8) |||
                      ((1 * 64 + (reg3.toNat % 8) * 8 + 7) <<< 16) := hhdrEq
                have hsp : specR15Op opc.toNat reg3.toNat slot.toNat =
                    u64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                      ((1 : BitVec 64) <<< (6 : Nat) |||
                        (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3 ++
                    u64LeBytes ((slot &&& 255#64) * 8#64).toNat 1 := by
                  rw [hhdrEq', u64LeBytes_r15_hdr _ _ _ (by decide), hdisp]
                  simp [specR15Op, hne0, hle15, u64LeBytes]
                rw [← hsp] at hm2
                have hres := hQ m2 hm2
                rw [hlen4, show (BitVec.ofNat 64 4 : BitVec 64) = 3#64 + 1#64 from rfl,
                  ← BitVec.add_assoc] at hres
                exact hres
    · -- idx > 15
      ftactic =>
        have hne0 : slot.toNat % 256 ≠ 0 := by bv_omega
        have hgt15 : ¬ slot.toNat % 256 ≤ 15 := by bv_omega
        have hlen7 : (specR15Op opc.toNat reg3.toNat slot.toNat).length = 7 := by
          rw [hspecLen]; simp [slotDispBytesSpec, hne0, hgt15]
        have hhdrEq := r15_hdr_toNat 2 (by decide) opc reg3
        refine wp_call_jit_emit_le hEmit outBs R outPtr pos _ 3
          rfl rfl rfl rfl hfit (by decide) (by omega) hm ?_
        intro m1 hm1
        sym =>
          fsteps
          ftactic =>
            have hlenOut1 : ∀ v,
                (spliceBytes outBs pos.toNat (u64LeBytes v 3)).length = outBs.length :=
              fun v => spliceBytes_length (by rw [u64LeBytes_length]; omega)
            have hdisp : ((slot &&& 255#64) * 8#64).toNat = 8 * (slot.toNat % 256) := by
              bv_omega
            refine wp_call_jit_emit_le hEmit _ R outPtr (pos + 3#64) ((slot &&& 255#64) * 8#64) 4
              rfl rfl rfl rfl (by rw [hlenOut1]; omega) (by decide)
              (by rw [hlenOut1]; bv_omega) hm1 ?_
            intro m2 hm2
            sym =>
              fsteps
              tactic =>
                dsimp only [Arg.val] at hm2
                rw [show ((2 : BitVec 64) <<< 6 ||| (reg3 &&& 7) <<< 3 ||| 7) =
                    ((2 : BitVec 64) <<< (6 : Nat) ||| (reg3 &&& 7) <<< (3 : Nat) ||| 7) from rfl]
                  at hm2
                have hcomp := spliceBytes_spliceBytes (outBs := outBs)
                  (bs1 := u64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((2 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3)
                  (bs2 := u64LeBytes ((slot &&& 255#64) * 8#64).toNat 4)
                  (pos := pos.toNat) (by simp only [u64LeBytes_length]; omega)
                rw [u64LeBytes_length] at hcomp
                have hpos3 : (pos + 3#64).toNat = pos.toNat + 3 := by bv_omega
                rw [← hpos3] at hcomp
                rw [hcomp] at hm2
                have hhdrEq' : ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((2 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat =
                    0x49 ||| ((opc.toNat % 256) <<< 8) |||
                      ((2 * 64 + (reg3.toNat % 8) * 8 + 7) <<< 16) := hhdrEq
                have hsp : specR15Op opc.toNat reg3.toNat slot.toNat =
                    u64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                      ((2 : BitVec 64) <<< (6 : Nat) |||
                        (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3 ++
                    u64LeBytes ((slot &&& 255#64) * 8#64).toNat 4 := by
                  rw [hhdrEq', u64LeBytes_r15_hdr _ _ _ (by decide), hdisp]
                  simp [specR15Op, hne0, hgt15, u64LeBytes]
                rw [← hsp] at hm2
                have hres := hQ m2 hm2
                rw [hlen7, show (BitVec.ofNat 64 7 : BitVec 64) = 3#64 + 4#64 from rfl,
                  ← BitVec.add_assoc] at hres
                exact hres
    · -- idx == 0
      ftactic =>
        have h0 : slot.toNat % 256 = 0 := by bv_omega
        have hlen3 : (specR15Op opc.toNat reg3.toNat slot.toNat).length = 3 := by
          rw [hspecLen]; simp [slotDispBytesSpec, h0]
        have hhdrEq := r15_hdr_toNat 0 (by decide) opc reg3
        refine wp_call_jit_emit_le hEmit outBs R outPtr pos _ 3
          rfl rfl rfl rfl hfit (by decide) (by omega) hm ?_
        intro m1 hm1
        sym =>
          fsteps
          tactic =>
            dsimp only [Arg.val] at hm1
            have hhdrEq' : ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                ((0 : BitVec 64) <<< (6 : Nat) |||
                  (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat =
                0x49 ||| ((opc.toNat % 256) <<< 8) |||
                  ((0 * 64 + (reg3.toNat % 8) * 8 + 7) <<< 16) := hhdrEq
            have hsp : specR15Op opc.toNat reg3.toNat slot.toNat =
                u64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                  ((0 : BitVec 64) <<< (6 : Nat) |||
                    (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3 := by
              rw [hhdrEq', u64LeBytes_r15_hdr _ _ _ (by decide)]
              simp [specR15Op, h0, u64LeBytes]
            rw [show ((0 : BitVec 64) <<< 6 ||| (reg3 &&& 7) <<< 3 ||| 7) =
                ((0 : BitVec 64) <<< (6 : Nat) ||| (reg3 &&& 7) <<< (3 : Nat) ||| 7) from rfl]
              at hm1
            change (Eq ((spliceBytes outBs pos.toNat _).At outPtr) ⋆ R) m1 at hm1
            rw [← hsp] at hm1
            have hres := hQ m1 hm1
            rw [hlen3] at hres
            exact hres

theorem jit_emit_rel32_wp (Γ : Env) (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec) :
    ∀ xs m Q X, jitEmitRel32Spec xs m Q X → Func.wp Γ jit_emit_rel32_body xs m Q X := by
  rintro ⟨outPtr, pos, fromOff, insLen, toOff, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_rel32_body
  sym =>
    fsteps
    ftactic =>
      refine wp_call_jit_emit_le hEmit outBs R outPtr pos _ 4
        rfl rfl rfl rfl hfit (by decide) hbounds hm ?_
      intro m1 hm1
      have hsub : ((toOff - (fromOff + insLen)) &&& 0xFFFFFFFF#64).toNat =
          (BitVec.ofNat 64 toOff.toNat -
            BitVec.ofNat 64 (fromOff.toNat + insLen.toNat)).toNat % u32Mod := by
        rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, BitVec.ofNat_toNat, BitVec.ofNat_add,
          BitVec.ofNat_toNat, BitVec.ofNat_toNat]
        rfl
      dsimp only [Arg.val] at hm1 ⊢
      rw [show (4294967295 : BitVec 64) = 0xFFFFFFFF#64 from rfl] at hm1
      rw [hsub, u64LeBytes_mod_u32] at hm1
      exact hQ m1 hm1

/-! ## 5. Sequential Prefix-Chaining Call Combinators -/

theorem wp_call_jit_emit_le_chain {Γ : Env} (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs bs1 : List UInt8) (R : Mem 64 → Prop) (outPtr pos0 val : BitVec 64)
    (wNat curLen : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos0 + BitVec.ofNat 64 curLen)
    (hval : a3.val = val) (hw : a4.val = BitVec.ofNat 64 wNat)
    (hlen : bs1.length = curLen)
    (hfit : outBs.length < 2 ^ 64) (hw8 : wNat ≤ 8)
    (hbounds : pos0.toNat + curLen + wNat ≤ outBs.length)
    (hm : (Eq ((spliceBytes outBs pos0.toNat bs1).At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos0.toNat (bs1 ++ u64LeBytes val.toNat wNat)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos0 + BitVec.ofNat 64 (curLen + wNat), ())) m') :
    wp Γ Q X (.call "jit_emit_le" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  have hposLt : pos0.toNat + curLen < 2 ^ 64 := by omega
  have hposEq : (pos0 + BitVec.ofNat 64 curLen).toNat = pos0.toNat + bs1.length := by
    rw [hlen]; bv_omega
  have hlenOut : (spliceBytes outBs pos0.toNat bs1).length = outBs.length :=
    spliceBytes_length (by rw [hlen]; omega)
  refine wp_call_jit_emit_le hEmit (spliceBytes outBs pos0.toNat bs1) R outPtr
    (pos0 + BitVec.ofNat 64 curLen) val wNat hptr hpos hval hw
    (by rw [hlenOut]; exact hfit) hw8 (by rw [hlenOut, hposEq]; omega) hm ?_
  intro m' hm'
  rw [hposEq, spliceBytes_spliceBytes (by rw [u64LeBytes_length, hlen]; omega)] at hm'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk m' hm'

theorem wp_call_jit_emit_r15_op_chain {Γ : Env} (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs bs1 : List UInt8) (R : Mem 64 → Prop) (outPtr pos0 : BitVec 64)
    (opc reg3 slot curLen : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos0 + BitVec.ofNat 64 curLen)
    (hopc : a3.val = BitVec.ofNat 64 opc) (hreg : a4.val = BitVec.ofNat 64 reg3)
    (hslot : a5.val.toNat = slot)
    (hlen : bs1.length = curLen)
    (hopcLt : opc < 2 ^ 64) (hregLt : reg3 < 2 ^ 64)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos0.toNat + curLen + (specR15Op opc reg3 slot).length ≤ outBs.length)
    (hm : (Eq ((spliceBytes outBs pos0.toNat bs1).At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos0.toNat (bs1 ++ specR15Op opc reg3 slot)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos0 + BitVec.ofNat 64 (curLen + (specR15Op opc reg3 slot).length), ())) m') :
    wp Γ Q X (.call "jit_emit_r15_op" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  have hposLt : pos0.toNat + curLen < 2 ^ 64 := by omega
  have hposEq : (pos0 + BitVec.ofNat 64 curLen).toNat = pos0.toNat + bs1.length := by
    rw [hlen]; bv_omega
  have hlenOut : (spliceBytes outBs pos0.toNat bs1).length = outBs.length :=
    spliceBytes_length (by rw [hlen]; omega)
  refine wp_call_jit_emit_r15_op hR15 (spliceBytes outBs pos0.toNat bs1) R outPtr
    (pos0 + BitVec.ofNat 64 curLen) opc reg3 slot hptr hpos hopc hreg hslot hopcLt hregLt
    (by rw [hlenOut]; exact hfit) (by rw [hlenOut, hposEq]; omega) hm ?_
  intro m' hm'
  rw [hposEq, spliceBytes_spliceBytes (by rw [hlen]; omega)] at hm'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk m' hm'

theorem wp_call_jit_emit_rel32_chain {Γ : Env} (hRel : Γ.Has "jit_emit_rel32" jitEmitRel32Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs bs1 : List UInt8) (R : Mem 64 → Prop) (outPtr pos0 : BitVec 64)
    (fromOff insLen toOff curLen : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos0 + BitVec.ofNat 64 curLen)
    (hfrom : a3.val.toNat = fromOff) (hins : a4.val.toNat = insLen) (hto : a5.val.toNat = toOff)
    (hlen : bs1.length = curLen)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos0.toNat + curLen + 4 ≤ outBs.length)
    (hm : (Eq ((spliceBytes outBs pos0.toNat bs1).At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs pos0.toNat (bs1 ++ specRel32 fromOff insLen toOff)).At outPtr) ⋆
        R) m' →
      wp Γ Q X (k (pos0 + BitVec.ofNat 64 (curLen + 4), ())) m') :
    wp Γ Q X (.call "jit_emit_rel32" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  have hposLt : pos0.toNat + curLen < 2 ^ 64 := by omega
  have hposEq : (pos0 + BitVec.ofNat 64 curLen).toNat = pos0.toNat + bs1.length := by
    rw [hlen]; bv_omega
  have hlenOut : (spliceBytes outBs pos0.toNat bs1).length = outBs.length :=
    spliceBytes_length (by rw [hlen]; omega)
  refine wp_call_jit_emit_rel32 hRel (spliceBytes outBs pos0.toNat bs1) R outPtr
    (pos0 + BitVec.ofNat 64 curLen) fromOff insLen toOff hptr hpos hfrom hins hto
    (by rw [hlenOut]; exact hfit) (by rw [hlenOut, hposEq]; omega) hm ?_
  intro m' hm'
  rw [hposEq, spliceBytes_spliceBytes (by rw [specRel32_length, hlen]; omega)] at hm'
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk m' hm'

theorem wp_call_jit_binop_bytes {Γ : Env} (hBB : Γ.Has "jit_binop_bytes" jitBinopBytesSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (binOpBytesSpec
      { op := a1.val.toNat, dst := a2.val.toNat, src1 := a3.val.toNat,
        src2 := a4.val.toNat, imm := 0 }), ())) m) :
    wp Γ Q X (.call "jit_binop_bytes" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hBB (a1.val, a2.val, a3.val, a4.val, ()) m _ X hk

theorem wp_call_jit_instr_bytes {Γ : Env} (hIB : Γ.Has "jit_instr_bytes" jitInstrBytesSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (instrBytesSpec
      { op := a1.val.toNat, dst := a2.val.toNat, src1 := a3.val.toNat,
        src2 := a4.val.toNat, imm := 0 }), ())) m) :
    wp Γ Q X (.call "jit_instr_bytes" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hIB (a1.val, a2.val, a3.val, a4.val, ()) m _ X hk

/-! ## 6. Entry Stub, Fn Prologue, and Size Calculators (`wp`) -/

private theorem u64LeBytes_mod_bv (n w : Nat) (hw : w ≤ 8) :
    u64LeBytes (BitVec.ofNat 64 n).toNat w = u64LeBytes n w := by
  have hdvd : 2 ^ (8 * w) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [BitVec.toNat_ofNat, ← u64LeBytes_mod n w, ← u64LeBytes_mod (n % 2 ^ 64) w,
    Nat.mod_mod_of_dvd n hdvd]

private theorem u64LeBytes_bv1 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 1 = u64LeBytes n 1 := u64LeBytes_mod_bv n 1 (by decide)
private theorem u64LeBytes_bv2 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 2 = u64LeBytes n 2 := u64LeBytes_mod_bv n 2 (by decide)
private theorem u64LeBytes_bv3 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 3 = u64LeBytes n 3 := u64LeBytes_mod_bv n 3 (by decide)
private theorem u64LeBytes_bv4 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 4 = u64LeBytes n 4 := u64LeBytes_mod_bv n 4 (by decide)
private theorem u64LeBytes_bv5 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 5 = u64LeBytes n 5 := u64LeBytes_mod_bv n 5 (by decide)
private theorem u64LeBytes_bv6 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 6 = u64LeBytes n 6 := u64LeBytes_mod_bv n 6 (by decide)
private theorem u64LeBytes_bv7 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 7 = u64LeBytes n 7 := u64LeBytes_mod_bv n 7 (by decide)
private theorem u64LeBytes_ofNat3 (n : Nat) :
    u64LeBytes (OfNat.ofNat n : BitVec 64).toNat 3 = u64LeBytes n 3 := u64LeBytes_bv3 n
private theorem u64LeBytes_ofNat4 (n : Nat) :
    u64LeBytes (OfNat.ofNat n : BitVec 64).toNat 4 = u64LeBytes n 4 := u64LeBytes_bv4 n
private theorem u64LeBytes_ofNat5 (n : Nat) :
    u64LeBytes (OfNat.ofNat n : BitVec 64).toNat 5 = u64LeBytes n 5 := u64LeBytes_bv5 n
private theorem u64LeBytes_bv8 (n : Nat) :
    u64LeBytes (BitVec.ofNat 64 n).toNat 8 = u64LeBytes n 8 := u64LeBytes_mod_bv n 8 (by decide)

private theorem wp_call_jit_emit_le_step {Γ : Env} (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs bs1 : List UInt8) (R : Mem 64 → Prop) (outPtr val : BitVec 64)
    (wNat curLen : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = 0#64 + BitVec.ofNat 64 curLen)
    (hval : a3.val = val) (hw : a4.val = BitVec.ofNat 64 wNat)
    (hlen : bs1.length = curLen)
    (hfit : outBs.length < 2 ^ 64) (hw8 : wNat ≤ 8)
    (hbounds : curLen + wNat ≤ outBs.length)
    (hm : (Eq ((spliceBytes outBs 0 bs1).At outPtr) ⋆ R) m)
    (hk : ∀ m', (bs1 ++ u64LeBytes val.toNat wNat).length = curLen + wNat →
      (Eq ((spliceBytes outBs 0 (bs1 ++ u64LeBytes val.toNat wNat)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (0#64 + BitVec.ofNat 64 (curLen + wNat), ())) m') :
    wp Γ Q X (.call "jit_emit_le" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  have hlen' : (bs1 ++ u64LeBytes val.toNat wNat).length = curLen + wNat := by
    rw [List.length_append, hlen, u64LeBytes_length]
  exact wp_call_jit_emit_le_chain hEmit outBs bs1 R outPtr 0#64 val wNat curLen
    hptr hpos hval hw hlen hfit hw8 (by simpa using hbounds) hm
    (fun m' hm' => hk m' hlen' hm')

theorem jit_emit_entry_stub_wp (Γ : Env) (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec) :
    ∀ xs m Q X, jitEmitEntryStubSpec xs m Q X → Func.wp Γ jit_emit_entry_stub_body xs m Q X := by
  rintro ⟨outPtr, outLen, maxDepth, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_entry_stub_body
  have hbounds227 : 227 ≤ outBs.length := hbounds
  rw [← spliceBytes_nil outBs 0] at hm
  have hmd : (maxDepth &&& (4294967295 : BitVec 64)).toNat = maxDepth.toNat % u32Mod := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hol : (outLen &&& (4294967295 : BitVec 64)).toNat = outLen.toNat % u32Mod := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  sym =>
    fsteps
    ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs [] R outPtr 0x5641554154415553#64 8 0
        rfl rfl rfl rfl rfl hfit (by decide) (by omega) hm ?_; intro m1 hl1 hm1
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xCD8948D389485741#64 8 8
        rfl rfl rfl rfl hl1 hfit (by decide) (by omega) hm1 ?_; intro m2 hl2 hm2
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x4D084E894DC6894D#64 8 16
        rfl rfl rfl rfl hl2 hfit (by decide) (by omega) hm2 ?_; intro m3 hl3 hm3
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xBC41107E8D#64 5 24
        rfl rfl rfl rfl hl3 hfit (by decide) (by omega) hm3 ?_; intro m4 hl4 hm4
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr _ 4 29
        rfl rfl rfl rfl hl4 hfit (by decide) (by omega) hm4 ?_; intro m5 hl5 hm5
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x8948DA8948E58949#64 8 33
        rfl rfl rfl rfl hl5 hfit (by decide) (by omega) hm5 ?_; intro m6 hl6 hm6
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x17840F00F98348F1#64 8 41
        rfl rfl rfl rfl hl6 hfit (by decide) (by omega) hm6 ?_; intro m7 hl7 hm7
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x8807B60F48000000#64 8 49
        rfl rfl rfl rfl hl7 hfit (by decide) (by omega) hm7 ?_; intro m8 hl8 hm8
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xC2834801C7834802#64 8 57
        rfl rfl rfl rfl hl8 hfit (by decide) (by omega) hm8 ?_; intro m9 hl9 hm9
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xFFDFE901E9834801#64 8 65
        rfl rfl rfl rfl hl9 hfit (by decide) (by omega) hm9 ?_; intro m10 hl10 hm10
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xF12948E98948FFFF#64 8 73
        rfl rfl rfl rfl hl10 hfit (by decide) (by omega) hm10 ?_; intro m11 hl11 hm11
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xF9834800000000B8#64 8 81
        rfl rfl rfl rfl hl11 hfit (by decide) (by omega) hm11 ?_; intro m12 hl12 hm12
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x880000000F840F00#64 8 89
        rfl rfl rfl rfl hl12 hfit (by decide) (by omega) hm12 ?_; intro m13 hl13 hm13
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xE9834801C2834802#64 8 97
        rfl rfl rfl rfl hl13 hfit (by decide) (by omega) hm13 ?_; intro m14 hl14 hm14
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xC749FFFFFFE7E901#64 8 105
        rfl rfl rfl rfl hl14 hfit (by decide) (by omega) hm14 ?_; intro m15 hl15 hm15
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x7789490000000007#64 8 113
        rfl rfl rfl rfl hl15 hfit (by decide) (by omega) hm15 ?_; intro m16 hl16 hm16
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xB81077894908#64 6 121
        rfl rfl rfl rfl hl16 hfit (by decide) (by omega) hm16 ?_; intro m17 hl17 hm17
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr _ 4 127
        rfl rfl rfl rfl hl17 hfit (by decide) (by omega) hm17 ?_; intro m18 hl18 hm18
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x49F0014818478949#64 8 131
        rfl rfl rfl rfl hl18 hfit (by decide) (by omega) hm18 ?_; intro m19 hl19 hm19
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x2948EA8948204789#64 8 139
        rfl rfl rfl rfl hl19 hfit (by decide) (by omega) hm19 ?_; intro m20 hl20 hm20
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x0046E828578949C2#64 8 147
        rfl rfl rfl rfl hl20 hfit (by decide) (by omega) hm20 ?_; intro m21 hl21 hm21
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x00000006C7490000#64 8 155
        rfl rfl rfl rfl hl21 hfit (by decide) (by omega) hm21 ?_; intro m22 hl22 hm22
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x415D415E415F4100#64 8 163
        rfl rfl rfl rfl hl22 hfit (by decide) (by omega) hm22 ?_; intro m23 hl23 hm23
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x0106C749C35B5D5C#64 8 171
        rfl rfl rfl rfl hl23 hfit (by decide) (by omega) hm23 ?_; intro m24 hl24 hm24
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x00000000B8000000#64 8 179
        rfl rfl rfl rfl hl24 hfit (by decide) (by omega) hm24 ?_; intro m25 hl25 hm25
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x415E415F41EC894C#64 8 187
        rfl rfl rfl rfl hl25 hfit (by decide) (by omega) hm25 ?_; intro m26 hl26 hm26
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xC749C35B5D5C415D#64 8 195
        rfl rfl rfl rfl hl26 hfit (by decide) (by omega) hm26 ?_; intro m27 hl27 hm27
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x0000B80000000206#64 8 203
        rfl rfl rfl rfl hl27 hfit (by decide) (by omega) hm27 ?_; intro m28 hl28 hm28
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0x415F41EC894C0000#64 8 211
        rfl rfl rfl rfl hl28 hfit (by decide) (by omega) hm28 ?_; intro m29 hl29 hm29
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_step hEmit outBs _ R outPtr 0xC35B5D5C415D415E#64 8 219
        rfl rfl rfl rfl hl29 hfit (by decide) (by omega) hm29 ?_; intro m30 _ hm30
      sym =>
        fsteps
        tactic =>
          dsimp only [Arg.val] at hm30
          simp only [List.nil_append, List.append_assoc, u64LeBytes_bv8, u64LeBytes_bv6,
            u64LeBytes_bv5, hmd, hol] at hm30
          unfold specEntryStubBytes specEntryStubPart1 specEntryStubPart2 specEntryStubPart3 u32Mod
          simp only [List.append_assoc]
          exact hm30

theorem jit_emit_fn_prologue_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec) :
    ∀ xs m Q X, jitEmitFnPrologueSpec xs m Q X → Func.wp Γ jit_emit_fn_prologue_body xs m Q X := by
  rintro ⟨outPtr, pos, numArgs, numRegs, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_fn_prologue_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  have hspLen : (specFnPrologueBytes numArgs.toNat numRegs.toNat).length =
      (specR15Op 0x8D 7 numArgs.toNat).length + 35 := by
    simp only [specFnPrologueBytes, List.length_append, u64LeBytes_length]
  rw [hspLen] at hbounds
  rw [← spliceBytes_nil outBs pos.toNat] at hm
  have hdiff : ((numRegs - numArgs) &&& (4294967295 : BitVec 64)).toNat =
      (BitVec.ofNat 64 numRegs.toNat - BitVec.ofNat 64 numArgs.toNat).toNat % u32Mod := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.ofNat_toNat, BitVec.ofNat_toNat]; rfl
  let d0 := (specR15Op 0x8D 7 numArgs.toNat).length
  sym =>
    fsteps
    ftactic =>
      refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8D 7 numArgs.toNat 0
        rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
        (by omega) hm ?_; intro m1 hm1
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xB9#64 1 d0
        rfl (by rw [Nat.zero_add]; rfl) rfl rfl (by simp [d0]) hfit (by decide) (by omega) hm1 ?_
      intro m2 hm2
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos _ 4 (d0 + 1)
        rfl rfl rfl rfl (by simp [d0, u64LeBytes_length]) hfit (by decide) (by omega) hm2 ?_
      intro m3 hm3
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x0014840F00F98348#64 8
        (d0 + 1 + 4) rfl rfl rfl rfl (by simp [d0, u64LeBytes_length]) hfit (by decide)
        (by omega) hm3 ?_
      intro m4 hm4
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x00000007C7480000#64 8
        (d0 + 1 + 4 + 8) rfl rfl rfl rfl (by simp [d0, u64LeBytes_length]) hfit (by decide)
        (by omega) hm4 ?_
      intro m5 hm5
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xE9834808C7834800#64 8
        (d0 + 1 + 4 + 8 + 8) rfl rfl rfl rfl (by simp [d0, u64LeBytes_length]) hfit (by decide)
        (by omega) hm5 ?_
      intro m6 hm6
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xFFFFFFE2E901#64 6
        (d0 + 1 + 4 + 8 + 8 + 8) rfl rfl rfl rfl (by simp [d0, u64LeBytes_length]) hfit
        (by decide) (by omega) hm6 ?_
      intro m7 hm7
      sym =>
        fsteps
        tactic =>
          dsimp only [Arg.val] at hm7
          simp only [List.nil_append, List.append_assoc, u64LeBytes_bv8, u64LeBytes_bv6,
            u64LeBytes_bv1, hdiff] at hm7
          have hlenEq : d0 + 1 + 4 + 8 + 8 + 8 + 6 =
              (specFnPrologueBytes numArgs.toNat numRegs.toNat).length := by omega
          rw [hlenEq]
          unfold specFnPrologueBytes u32Mod at hQ ⊢
          simp only [List.append_assoc] at hQ ⊢
          exact hQ m7 hm7

private theorem binOpBytesSpec_cases (op dst src1 src2 : Nat) :
    binOpBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
    (if op = 3 ∨ op = 4 ∨ (8 ≤ op ∧ op ≤ 13) then
       12 + slotDispBytesSpec src1 + slotDispBytesSpec src2 + slotDispBytesSpec dst
     else if op = 5 then
       13 + slotDispBytesSpec src1 + slotDispBytesSpec src2 + slotDispBytesSpec dst
     else if op = 6 then
       32 + slotDispBytesSpec src1 + slotDispBytesSpec src2 + slotDispBytesSpec dst
     else if op = 7 then
       30 + slotDispBytesSpec src1 + slotDispBytesSpec src2 + slotDispBytesSpec dst
     else if 14 ≤ op ∧ op ≤ 16 then
       19 + slotDispBytesSpec src1 + slotDispBytesSpec src2 + slotDispBytesSpec dst
     else
       14 + slotDispBytesSpec src1 + slotDispBytesSpec src2 + slotDispBytesSpec dst) := by
  unfold binOpBytesSpec; dsimp only
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp <;> try omega

theorem jit_binop_bytes_wp (Γ : Env) (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec) :
    ∀ xs m Q X, jitBinopBytesSpec xs m Q X → Func.wp Γ jit_binop_bytes_body xs m Q X := by
  rintro ⟨op, dst, src1, src2, ⟨⟩⟩ m Q X hQ
  unfold Func.wp jit_binop_bytes_body
  have hs1 := slotDispBytesSpec_le_4 src1.toNat
  have hs2 := slotDispBytesSpec_le_4 src2.toNat
  have hsd := slotDispBytesSpec_le_4 dst.toNat
  dsimp only [jitBinopBytesSpec] at hQ
  rw [binOpBytesSpec_cases] at hQ
  sym =>
    fsteps
    ftactic =>
      refine wp_call_jit_slot_disp hDisp ?_
      sym => fsteps; ftactic =>
      refine wp_call_jit_slot_disp hDisp ?_
      sym => fsteps; ftactic =>
      refine wp_call_jit_slot_disp hDisp ?_
      sym =>
        fsteps
        all_goals
          tactic =>
            repeat (split at hQ <;> try (exfalso; bv_omega))
            refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
            apply BitVec.eq_of_toNat_eq
            bv_omega

theorem jit_emit_fuel_prefix_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hRel : Γ.Has "jit_emit_rel32" jitEmitRel32Spec) :
    ∀ xs m Q X, jitEmitFuelPrefixSpec xs m Q X → Func.wp Γ jit_emit_fuel_prefix_body xs m Q X := by
  rintro ⟨outPtr, pos, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_fuel_prefix_body
  have hbd22 : pos.toNat + 22 ≤ outBs.length := hbounds
  rw [← spliceBytes_nil outBs pos.toNat] at hm
  sym =>
    fsteps
    ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs [] R outPtr pos 0x00F8834808468B49#64 8 0
        rfl (by simp) rfl rfl rfl hfit (by decide) (by omega) hm ?_; intro m1 hm1
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x840F#64 2 8
        rfl rfl rfl rfl (by simp [u64LeBytes_length]) hfit (by decide) (by omega) hm1 ?_
      intro m2 hm2
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 8) 6
        jitOofOffSpec 10 rfl rfl
        (by dsimp only [Arg.val]; rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]
            exact Nat.mod_eq_of_lt (by omega : pos.toNat + 8 < 2 ^ 64))
        rfl rfl (by simp [u64LeBytes_length]) hfit (by omega) hm2 ?_; intro m3 hm3
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x0846894901E88348#64 8 14
        rfl rfl rfl rfl (by simp [u64LeBytes_length, specRel32_length]) hfit (by decide)
        (by omega) hm3 ?_; intro m4 hm4
      dsimp only [wp, vals, Arg.val]
      simp only [List.nil_append, List.append_assoc, u64LeBytes_bv8, u64LeBytes_bv2] at hm4
      unfold specFuelPrefixBytes at hQ
      simp only [List.append_assoc] at hQ
      exact hQ m4 hm4

private theorem binOpBytesSpec_le (op dst src1 src2 : Nat) :
    binOpBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } ≤ 44 := by
  have hs1 := slotDispBytesSpec_le_4 src1
  have hs2 := slotDispBytesSpec_le_4 src2
  have hsd := slotDispBytesSpec_le_4 dst
  unfold binOpBytesSpec; dsimp only
  split <;> omega

private theorem ite_T {α} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_F {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem instrBodyBytesSpec_cases (op dst src1 src2 : Nat) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
    (if op = 0 then 8 + slotDispBytesSpec dst
     else if op = 1 then 20 + 2 * slotDispBytesSpec dst
     else if op = 2 then 6 + slotDispBytesSpec src1 + slotDispBytesSpec dst
     else if op ≤ 16 then
       binOpBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }
     else if op = 17 then 13 + slotDispBytesSpec src1 + slotDispBytesSpec dst
     else if op = 18 then 11 + slotDispBytesSpec src1 + slotDispBytesSpec dst
     else if op = 19 then 12 + slotDispBytesSpec src1 + slotDispBytesSpec dst
     else if op = 20 then 11 + slotDispBytesSpec src1 + slotDispBytesSpec src2
     else if op = 21 then 11 + slotDispBytesSpec src1 + slotDispBytesSpec src2
     else if op = 22 then 12 + slotDispBytesSpec src1 + slotDispBytesSpec src2
     else if op = 23 then 5
     else if op = 24 then 13 + slotDispBytesSpec src1
     else if op = 25 then 78 + slotDispBytesSpec src1 + slotDispBytesSpec dst
     else if op = 26 then 4 + slotDispBytesSpec src1
     else if op = 27 then 29 + slotDispBytesSpec src1
     else if op = 28 then 10
     else 5) := by
  by_cases h30 : op < 30
  · rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals
      first
      | (exfalso; omega)
      | (unfold instrBodyBytesSpec opKind opLoad8 opLoad32 opStore8 opStore32; simp <;> try omega)
  · obtain ⟨k, rfl⟩ : ∃ k, op = k + 30 := ⟨op - 30, by omega⟩
    have hsub : k + 30 - 23 = k + 7 := by omega
    have hkind : opKind (k + 30) = .bad := by
      unfold opKind
      simp [show ¬ k + 30 ≤ 2 by omega, show ¬ k + 30 ≤ 16 by omega,
        show ¬ k + 30 ≤ 19 by omega, show ¬ k + 30 ≤ 22 by omega, hsub]
    unfold instrBodyBytesSpec
    rw [hkind]; dsimp only
    repeat rw [ite_F (by omega)]

private theorem instrBodyBytesSpec_17 {op dst src1 src2 : Nat} (h : op = 17) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      13 + slotDispBytesSpec src1 + slotDispBytesSpec dst := by
  subst h; simp [instrBodyBytesSpec, opKind, opLoad8]
private theorem instrBodyBytesSpec_18 {op dst src1 src2 : Nat} (h : op = 18) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      11 + slotDispBytesSpec src1 + slotDispBytesSpec dst := by
  subst h; simp [instrBodyBytesSpec, opKind, opLoad8, opLoad32]
private theorem instrBodyBytesSpec_19 {op dst src1 src2 : Nat} (h : op = 19) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      12 + slotDispBytesSpec src1 + slotDispBytesSpec dst := by
  subst h; simp [instrBodyBytesSpec, opKind, opLoad8, opLoad32]
private theorem instrBodyBytesSpec_20 {op dst src1 src2 : Nat} (h : op = 20) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      11 + slotDispBytesSpec src1 + slotDispBytesSpec src2 := by
  subst h; simp [instrBodyBytesSpec, opKind, opStore8]
private theorem instrBodyBytesSpec_21 {op dst src1 src2 : Nat} (h : op = 21) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      11 + slotDispBytesSpec src1 + slotDispBytesSpec src2 := by
  subst h; simp [instrBodyBytesSpec, opKind, opStore8, opStore32]
private theorem instrBodyBytesSpec_22 {op dst src1 src2 : Nat} (h : op = 22) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      12 + slotDispBytesSpec src1 + slotDispBytesSpec src2 := by
  subst h; simp [instrBodyBytesSpec, opKind, opStore8, opStore32]
private theorem instrBodyBytesSpec_23 {op dst src1 src2 : Nat} (h : op = 23) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } = 5 := by
  subst h; rfl
private theorem instrBodyBytesSpec_24 {op dst src1 src2 : Nat} (h : op = 24) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      13 + slotDispBytesSpec src1 := by subst h; rfl
private theorem instrBodyBytesSpec_25 {op dst src1 src2 : Nat} (h : op = 25) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      78 + slotDispBytesSpec src1 + slotDispBytesSpec dst := by subst h; rfl
private theorem instrBodyBytesSpec_26 {op dst src1 src2 : Nat} (h : op = 26) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      4 + slotDispBytesSpec src1 := by subst h; rfl
private theorem instrBodyBytesSpec_27 {op dst src1 src2 : Nat} (h : op = 27) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      29 + slotDispBytesSpec src1 := by subst h; rfl
private theorem instrBodyBytesSpec_28 {op dst src1 src2 : Nat} (h : op = 28) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } = 10 := by
  subst h; rfl
private theorem instrBodyBytesSpec_trap {op dst src1 src2 : Nat} (h : 29 ≤ op) :
    instrBodyBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } = 5 := by
  rw [instrBodyBytesSpec_cases]
  repeat rw [ite_F (by omega)]

theorem jit_instr_bytes_wp (Γ : Env)
    (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    (hBB : Γ.Has "jit_binop_bytes" jitBinopBytesSpec) :
    ∀ xs m Q X, jitInstrBytesSpec xs m Q X → Func.wp Γ jit_instr_bytes_body xs m Q X := by
  rintro ⟨op, dst, src1, src2, ⟨⟩⟩ m Q X hQ
  unfold Func.wp jit_instr_bytes_body
  have hs1 := slotDispBytesSpec_le_4 src1.toNat
  have hs2 := slotDispBytesSpec_le_4 src2.toNat
  have hsd := slotDispBytesSpec_le_4 dst.toNat
  have hbb := binOpBytesSpec_le op.toNat dst.toNat src1.toNat src2.toNat
  dsimp only [jitInstrBytesSpec, instrBytesSpec, jitFuelPrefixBytesSpec] at hQ
  have hQ0 := hQ
  rw [instrBodyBytesSpec_cases] at hQ
  sym =>
    fsteps
    · -- op = 0
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [ite_T (by bv_omega)] at hQ
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 1
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [ite_F (by bv_omega), ite_T (by bv_omega)] at hQ
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 2
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [ite_F (by bv_omega), ite_F (by bv_omega), ite_T (by bv_omega)] at hQ
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- 3 <= op <= 16
      ftactic =>
        refine wp_call_jit_binop_bytes hBB ?_
        sym => fsteps; tactic =>
          rw [ite_F (by bv_omega), ite_F (by bv_omega), ite_F (by bv_omega),
            ite_T (by bv_omega)] at hQ
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 17
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_17 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 18
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_18 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 19
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_19 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 20
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_20 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 21
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_21 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 22
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_22 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 23
      tactic =>
        rw [instrBodyBytesSpec_23 (by bv_omega)] at hQ0
        refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
        apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 24
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_24 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 25
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_25 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 26
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_26 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 27
      ftactic =>
        refine wp_call_jit_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [instrBodyBytesSpec_27 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 28
      tactic =>
        rw [instrBodyBytesSpec_28 (by bv_omega)] at hQ0
        refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
        apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op >= 29
      tactic =>
        rw [instrBodyBytesSpec_trap (by bv_omega)] at hQ0
        refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
        apply BitVec.eq_of_toNat_eq; bv_omega

/-! ## 7. Call, BinOp, and Instruction Byte-Emission (`wp`) -/

theorem jit_emit_call_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec)
    (hRel : Γ.Has "jit_emit_rel32" jitEmitRel32Spec) :
    ∀ xs m Q X, jitEmitCallSpec xs m Q X → Func.wp Γ jit_emit_call_body xs m Q X := by
  rintro ⟨outPtr, pos, dst, src1, src2, callTgt, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_call_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  have hs1 := slotDispBytesSpec_le_4 src1.toNat
  have hsd := slotDispBytesSpec_le_4 dst.toNat
  let ins : Instr0 :=
    { op := opCall, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
  have hspLen : (specCallBytes pos.toNat ins callTgt.toNat).length =
      78 + slotDispBytesSpec src1.toNat + slotDispBytesSpec dst.toNat :=
    specCallBytes_length pos.toNat ins callTgt.toNat
  change pos.toNat + (specCallBytes pos.toNat ins callTgt.toNat).length ≤ outBs.length at hbounds
  rw [hspLen] at hbounds
  rw [← spliceBytes_nil outBs pos.toNat] at hm
  have hs2Mod : (src2 &&& (255 : BitVec 64)).toNat = src2.toNat % 256 := by
    rw [BitVec.toNat_and, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  let d1 := slotDispBytesSpec src1.toNat
  let dd := slotDispBytesSpec dst.toNat
  have hr1Len : (specR15Op 0x8D 7 src1.toNat).length = 3 + d1 := specR15Op_length _ _ _
  have hr2Len : (specR15Op 0x89 0 dst.toNat).length = 3 + dd := specR15Op_length _ _ _
  sym =>
    fsteps
    ftactic =>
      refine wp_call_jit_slot_disp hDisp ?_
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8D 7 src1.toNat 0
        rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
        (by rw [hr1Len]; omega) hm ?_; intro m1 hm1
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x00000800B78D49#64 7 (3 + d1)
        rfl (by rw [Nat.zero_add, hr1Len]; rfl) rfl rfl (by simp [hr1Len]) hfit (by decide)
        (by omega) hm1 ?_; intro m2 hm2
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xB9#64 1 (3 + d1 + 7)
        rfl rfl rfl rfl (by simp [hr1Len, u64LeBytes_length]) hfit (by decide)
        (by omega) hm2 ?_; intro m3 hm3
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos (src2 &&& 255#64) 4
        (3 + d1 + 7 + 1) rfl rfl rfl rfl (by simp [hr1Len, u64LeBytes_length]) hfit (by decide)
        (by omega) hm3 ?_; intro m4 hm4
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x17840F00F98348#64 7
        (3 + d1 + 7 + 1 + 4) rfl rfl rfl rfl (by simp [hr1Len, u64LeBytes_length]) hfit
        (by decide) (by omega) hm4 ?_; intro m5 hm5
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x078B48000000#64 6
        (3 + d1 + 7 + 1 + 4 + 7) rfl rfl rfl rfl (by simp [hr1Len, u64LeBytes_length]) hfit
        (by decide) (by omega) hm5 ?_; intro m6 hm6
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x08C78348068948#64 7
        (3 + d1 + 7 + 1 + 4 + 7 + 6) rfl rfl rfl rfl (by simp [hr1Len, u64LeBytes_length]) hfit
        (by decide) (by omega) hm6 ?_; intro m7 hm7
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x01E9834808C68348#64 8
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7) rfl rfl rfl rfl
        (by simp [hr1Len, u64LeBytes_length]) hfit (by decide) (by omega) hm7 ?_; intro m8 hm8
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xFFFFFFDFE9#64 5
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8) rfl rfl rfl rfl
        (by simp [hr1Len, u64LeBytes_length]) hfit (by decide) (by omega) hm8 ?_; intro m9 hm9
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x00000800C78149#64 7
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5) rfl rfl rfl rfl
        (by simp [hr1Len, u64LeBytes_length]) hfit (by decide) (by omega) hm9 ?_; intro m10 hm10
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xE801EC8349#64 5
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 7) rfl rfl rfl rfl
        (by simp [hr1Len, u64LeBytes_length]) hfit (by decide) (by omega) hm10 ?_; intro m11 hm11
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 59 + d1) 5
        callTgt.toNat (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 7 + 5)
        rfl rfl (by
          dsimp only [Arg.val]
          rw [BitVec.toNat_add, BitVec.toNat_add, show (59 : BitVec 64).toNat = 59 from rfl,
            BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pos.toNat + 59 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : slotDispBytesSpec src1.toNat < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by omega : pos.toNat + 59 + d1 < 2 ^ 64))
        (by rfl) (by rfl)
        (by simp [hr1Len, u64LeBytes_length]) hfit (by omega) hm11 ?_; intro m12 hm12
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x00000800EF8149#64 7
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 7 + 5 + 4) rfl rfl rfl rfl
        (by simp [hr1Len, u64LeBytes_length, specRel32_length]) hfit (by decide) (by omega) hm12 ?_
      intro m13 hm13
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x01C48349#64 4
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 7 + 5 + 4 + 7) rfl rfl rfl rfl
        (by simp [hr1Len, u64LeBytes_length, specRel32_length]) hfit (by decide) (by omega) hm13 ?_
      intro m14 hm14
      sym => fsteps; ftactic =>
      refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 7 + 5 + 4 + 7 + 4)
        rfl rfl rfl rfl rfl (by simp [hr1Len, u64LeBytes_length, specRel32_length])
        (by decide) (by decide) hfit (by rw [hr2Len]; omega) hm14 ?_; intro m15 hm15
      dsimp only [wp, Arg.val]
      simp only [List.nil_append, List.append_assoc, u64LeBytes_bv8, u64LeBytes_bv7,
        u64LeBytes_bv6, u64LeBytes_bv5, u64LeBytes_bv4, u64LeBytes_bv1] at hm15
      rw [show (src2 &&& 255#64).toNat = src2.toNat % 256 from hs2Mod] at hm15
      have hlenEq : 3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 7 + 5 + 4 + 7 + 4 +
          (specR15Op 0x89 0 dst.toNat).length =
          (specCallBytes pos.toNat ins callTgt.toNat).length := by rw [hr2Len, hspLen]; omega
      rw [hlenEq]
      unfold specCallBytes at hQ ⊢
      simp only [ins, List.append_assoc] at hQ ⊢
      exact hQ m15 hm15

private theorem specBinOpBytes_else (ins : Instr0) (h : ins.op < 3 ∨ 17 ≤ ins.op) :
    specBinOpBytes ins = specR15Op 0x8B 0 ins.src1 ++ specR15Op 0x8B 1 ins.src2 ++
      u64LeBytes 0xB8 5 ++ specR15Op 0x89 0 ins.dst := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at h ⊢
  unfold specBinOpBytes; dsimp only
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp <;> try omega

theorem jit_emit_binop_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec) :
    ∀ xs m Q X, jitEmitBinopSpec xs m Q X → Func.wp Γ jit_emit_binop_body xs m Q X := by
  rintro ⟨outPtr, pos, op, dst, src1, src2, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_binop_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  have hs1 := slotDispBytesSpec_le_4 src1.toNat
  have hs2 := slotDispBytesSpec_le_4 src2.toNat
  have hsd := slotDispBytesSpec_le_4 dst.toNat
  let ins : Instr0 :=
    { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
  let d1 := slotDispBytesSpec src1.toNat
  let d2 := slotDispBytesSpec src2.toNat
  let dd := slotDispBytesSpec dst.toNat
  have hspLen : (specBinOpBytes ins).length = binOpBytesSpec ins := specBinOpBytes_length ins
  rw [binOpBytesSpec_cases] at hspLen
  change pos.toNat + (specBinOpBytes ins).length ≤ outBs.length at hbounds
  rw [hspLen] at hbounds
  rw [← spliceBytes_nil outBs pos.toNat] at hm
  have hr1Len : (specR15Op 0x8B 0 src1.toNat).length = 3 + d1 := specR15Op_length _ _ _
  have hr2Len : (specR15Op 0x8B 1 src2.toNat).length = 3 + d2 := specR15Op_length _ _ _
  have hr3Len : (specR15Op 0x89 0 dst.toNat).length = 3 + dd := specR15Op_length _ _ _
  have hr4Len : (specR15Op 0x89 2 dst.toNat).length = 3 + dd := specR15Op_length _ _ _
  sym =>
    fsteps
    · -- op == 6
      ftactic =>
        have hop6 : op.toNat = 6 := by bv_omega
        rw [ite_F (by omega), ite_F (by omega), ite_T (by omega)] at hbounds hspLen
        refine wp_call_jit_slot_disp hDisp ?_; sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 1 src2.toNat 0
          rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
          (by rw [hr2Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xB8#64 5 (3 + d2)
          rfl (by rw [Nat.zero_add, hr2Len]; rfl) rfl rfl (by simp [hr2Len]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x840F00F98348#64 6 (3 + d2 + 5)
          rfl rfl rfl rfl (by simp [hr2Len, u64LeBytes_length]) hfit (by decide)
          (by omega) hm2 ?_; intro m3 hm3
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos (11#64 + BitVec.ofNat 64 d1) 4
          (3 + d2 + 5 + 6) rfl rfl rfl rfl (by simp [hr2Len, u64LeBytes_length]) hfit
          (by decide) (by omega) hm3 ?_; intro m4 hm4
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x8B 0 src1.toNat
          (3 + d2 + 5 + 6 + 4) rfl rfl rfl rfl rfl (by simp [hr2Len, u64LeBytes_length])
          (by decide) (by decide) hfit (by rw [hr1Len]; omega) hm4 ?_; intro m5 hm5
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xBA#64 5
          (3 + d2 + 5 + 6 + 4 + (3 + d1)) rfl (by rw [hr1Len]; rfl) rfl rfl
          (by simp [hr2Len, u64LeBytes_length, hr1Len]; omega) hfit (by decide) (by omega) hm5 ?_
        intro m6 hm6
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xF1F748#64 3
          (3 + d2 + 5 + 6 + 4 + (3 + d1) + 5) rfl rfl rfl rfl
          (by simp [hr2Len, u64LeBytes_length, hr1Len]; omega) hfit (by decide) (by omega) hm6 ?_
        intro m7 hm7
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
          (3 + d2 + 5 + 6 + 4 + (3 + d1) + 5 + 3) rfl rfl rfl rfl rfl
          (by simp [hr2Len, u64LeBytes_length, hr1Len]; omega) (by decide) (by decide) hfit
          (by rw [hr3Len]; omega) hm7 ?_; intro m8 hm8
        dsimp only [wp, Arg.val]
        have h11 : (11#64 + BitVec.ofNat 64 d1).toNat = 11 + d1 := by
          rw [BitVec.toNat_add, show (11#64 : BitVec 64).toNat = 11 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by omega : 11 + d1 < 2 ^ 64)
        simp only [List.nil_append, List.append_assoc, u64LeBytes_bv6, u64LeBytes_bv5,
          u64LeBytes_bv3, h11] at hm8
        have hlenEq : 3 + d2 + 5 + 6 + 4 + (3 + d1) + 5 + 3 + (specR15Op 0x89 0 dst.toNat).length =
            (specBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
        rw [hlenEq]
        unfold specBinOpBytes at hQ ⊢
        simp only [ins, hop6, List.append_assoc] at hQ ⊢
        exact hQ m8 hm8
    · -- op ≠ 6
      ftactic =>
        have hne6 : op.toNat ≠ 6 := by bv_omega
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 src1.toNat 0
          rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
          (by rw [hr1Len]; repeat (split at hbounds <;> try omega)) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x8B 1 src2.toNat (3 + d1)
          rfl (by rw [Nat.zero_add, hr1Len]; rfl) rfl rfl rfl (by simp [hr1Len])
          (by decide) (by decide) hfit
          (by rw [hr2Len]; repeat (split at hbounds <;> try omega)) hm1 ?_; intro m2 hm2
        have hlen12 : (specR15Op 0x8B 0 src1.toNat ++ specR15Op 0x8B 1 src2.toNat).length =
            3 + d1 + (3 + d2) := by rw [List.length_append, hr1Len, hr2Len]
        sym =>
          fsteps
          all_goals
            ftactic =>
              first
              | (-- op == 7
                 have hop7 : op.toNat = 7 := by bv_omega
                 rw [ite_F (by omega), ite_F (by omega), ite_F (by omega),
                   ite_T (by omega)] at hbounds hspLen
                 refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x00F98348C28948#64
                   7 (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl
                   (by simp [hlen12]) hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                 sym => fsteps; ftactic =>
                 refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x00000008840F#64 6
                   (3 + d1 + (3 + d2) + 7) rfl rfl rfl rfl
                   (by simp [u64LeBytes_length]; omega) hfit (by decide) (by omega) hm3 ?_
                 intro m4 hm4
                 sym => fsteps; ftactic =>
                 refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xBA#64 5
                   (3 + d1 + (3 + d2) + 7 + 6) rfl rfl rfl rfl
                   (by simp [u64LeBytes_length]; omega) hfit (by decide) (by omega) hm4 ?_
                 intro m5 hm5
                 sym => fsteps; ftactic =>
                 refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xF1F748#64 3
                   (3 + d1 + (3 + d2) + 7 + 6 + 5) rfl rfl rfl rfl
                   (by simp [u64LeBytes_length]; omega) hfit (by decide) (by omega) hm5 ?_
                 intro m6 hm6
                 sym => fsteps; ftactic =>
                 refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 2 dst.toNat
                   (3 + d1 + (3 + d2) + 7 + 6 + 5 + 3) rfl rfl rfl rfl rfl
                   (by simp [u64LeBytes_length]; omega) (by decide) (by decide) hfit
                   (by rw [hr4Len]; omega) hm6 ?_; intro m7 hm7
                 dsimp only [wp, vals, Arg.val]
                 simp only [List.nil_append, List.append_assoc, u64LeBytes_bv7, u64LeBytes_bv6,
                   u64LeBytes_bv5, u64LeBytes_bv3] at hm7
                 have hlenEq : 3 + d1 + (3 + d2) + 7 + 6 + 5 + 3 +
                     (specR15Op 0x89 2 dst.toNat).length = (specBinOpBytes ins).length := by
                   rw [hr4Len, hspLen]; omega
                 rw [hlenEq]
                 unfold specBinOpBytes at hQ ⊢
                 simp only [ins, hop7, List.append_assoc] at hQ ⊢
                 exact hQ m7 hm7)
              | (-- setcc branches (14, 15, 16)
                 have h1416 : 14 ≤ op.toNat ∧ op.toNat ≤ 16 := by bv_omega
                 rw [ite_F (by omega), ite_F (by omega), ite_F (by omega),
                   ite_F (by omega), ite_T (by omega)] at hbounds hspLen
                 refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xC83948#64 3
                   (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                   hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                 sym => fsteps; ftactic =>
                 refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos _ 3
                   (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                   (by simp [List.length_append, hr1Len, hr2Len, u64LeBytes_length] <;> omega)
                   hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
                 sym => fsteps; ftactic =>
                 refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xC0B60F48#64 4
                   (3 + d1 + (3 + d2) + 3 + 3) rfl rfl rfl rfl
                   (by simp [List.length_append, hr1Len, hr2Len, u64LeBytes_length] <;> omega)
                   hfit (by decide) (by omega) hm4 ?_; intro m5 hm5
                 sym => fsteps; ftactic =>
                 refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                   (3 + d1 + (3 + d2) + 3 + 3 + 4) rfl rfl rfl rfl rfl
                   (by simp [List.length_append, hr1Len, hr2Len, u64LeBytes_length] <;> omega)
                   (by decide) (by decide) hfit
                   (by rw [hr3Len]; omega) hm5 ?_; intro m6 hm6
                 dsimp only [wp, vals, Arg.val]
                 simp only [List.nil_append, List.append_assoc, Arg.val, u64LeBytes_bv3,
                   u64LeBytes_bv4] at hm6
                 have hlenEq : 3 + d1 + (3 + d2) + 3 + 3 + 4 +
                     (specR15Op 0x89 0 dst.toNat).length = (specBinOpBytes ins).length := by
                   rw [hr3Len, hspLen]; omega
                 rw [hlenEq]
                 rcases (by bv_omega : op.toNat = 14 ∨ op.toNat = 15 ∨ op.toNat = 16) with
                     h | h | h
                 · first
                   | (exfalso; bv_omega)
                   | (unfold specBinOpBytes at hQ ⊢; simp only [ins, h, List.append_assoc] at hQ ⊢
                      exact hQ m6 hm6)
                 · first
                   | (exfalso; bv_omega)
                   | (unfold specBinOpBytes at hQ ⊢; simp only [ins, h, List.append_assoc] at hQ ⊢
                      exact hQ m6 hm6)
                 · first
                   | (exfalso; bv_omega)
                   | (unfold specBinOpBytes at hQ ⊢; simp only [ins, h, List.append_assoc] at hQ ⊢
                      exact hQ m6 hm6))
              | (-- single-imm + st branches: w = 3, 4, or 5
                 first
                 | (have hop38 : op.toNat = 3 ∨ op.toNat = 4 ∨ (8 ≤ op.toNat ∧ op.toNat ≤ 13) := by
                      bv_omega
                    rw [ite_T hop38] at hbounds hspLen
                    have hlenEq : 3 + d1 + (3 + d2) + 3 + (specR15Op 0x89 0 dst.toNat).length =
                        (specBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
                    refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos _ 3
                      (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                      hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                    sym => fsteps; ftactic =>
                    refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                      (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl rfl
                      (by simp [List.length_append, hr1Len, hr2Len, u64LeBytes_length] <;> omega)
                      (by decide) (by decide) hfit
                      (by rw [hr3Len]; omega) hm3 ?_; intro m4 hm4
                    dsimp only [wp, vals, Arg.val]
                    simp only [List.nil_append, List.append_assoc, Arg.val] at hm4
                    rw [hlenEq]
                    rcases hop38 with h | h | h
                    · first
                      | (exfalso; bv_omega)
                      | (unfold specBinOpBytes at hQ ⊢
                         simp only [ins, h, List.append_assoc] at hQ ⊢
                         exact hQ m4 hm4)
                    · first
                      | (exfalso; bv_omega)
                      | (unfold specBinOpBytes at hQ ⊢
                         simp only [ins, h, List.append_assoc] at hQ ⊢
                         exact hQ m4 hm4)
                    · rcases (by omega : op.toNat = 8 ∨ op.toNat = 9 ∨ op.toNat = 10 ∨
                          op.toNat = 11 ∨ op.toNat = 12 ∨ op.toNat = 13) with
                          h | h | h | h | h | h <;>
                        first
                        | (exfalso; bv_omega)
                        | (unfold specBinOpBytes at hQ ⊢
                           simp only [ins, h, List.append_assoc] at hQ ⊢
                           exact hQ m4 hm4))
                 | (have hop5 : op.toNat = 5 := by bv_omega
                    rw [ite_F (by omega), ite_T hop5] at hbounds hspLen
                    have hlenEq : 3 + d1 + (3 + d2) + 4 + (specR15Op 0x89 0 dst.toNat).length =
                        (specBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
                    refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos _ 4
                      (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                      hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                    sym => fsteps; ftactic =>
                    refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                      (3 + d1 + (3 + d2) + 4) rfl rfl rfl rfl rfl
                      (by simp [List.length_append, hr1Len, hr2Len, u64LeBytes_length] <;> omega)
                      (by decide) (by decide) hfit
                      (by rw [hr3Len]; omega) hm3 ?_; intro m4 hm4
                    dsimp only [wp, vals, Arg.val]
                    simp only [List.nil_append, List.append_assoc, Arg.val] at hm4
                    rw [hlenEq]
                    unfold specBinOpBytes at hQ ⊢
                    simp only [ins, hop5, List.append_assoc] at hQ ⊢
                    exact hQ m4 hm4)
                 | (have hloNat : op.toNat < 3 ∨ 17 ≤ op.toNat := by bv_omega
                    have hlo : ins.op < 3 ∨ 17 ≤ ins.op := hloNat
                    rw [ite_F (by omega), ite_F (by omega), ite_F (by omega),
                      ite_F (by omega), ite_F (by omega)] at hbounds hspLen
                    have hlenEq : 3 + d1 + (3 + d2) + 5 + (specR15Op 0x89 0 dst.toNat).length =
                        (specBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
                    try dsimp only [Blocks.get, Member.here]
                    refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos _ 5
                      (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                      hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                    sym => fsteps; ftactic =>
                    refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                      (3 + d1 + (3 + d2) + 5) rfl rfl rfl rfl rfl
                      (by simp [List.length_append, hr1Len, hr2Len, u64LeBytes_length] <;> omega)
                      (by decide) (by decide) hfit
                      (by rw [hr3Len]; omega) hm3 ?_; intro m4 hm4
                    dsimp only [wp, vals, Arg.val]
                    simp only [List.nil_append, List.append_assoc, Arg.val] at hm4
                    rw [hlenEq]
                    have hse := specBinOpBytes_else ins hlo
                    simp only [ins, List.append_assoc] at hse
                    rw [hse] at hQ ⊢
                    exact hQ m4 hm4))

private theorem bv64_shift_and255 (w : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    ((w >>> BitVec.ofNat 64 k) &&& 255#64).toNat = (Nat.shiftRight w.toNat k) % 256 := by
  rw [BitVec.toNat_and, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk,
    show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show Nat.shiftRight w.toNat k = w.toNat >>> k from rfl,
    Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 from rfl]

private theorem bv64_ushift32 (w : BitVec 64) :
    (w >>> 32#64).toNat = (Nat.shiftRight w.toNat 32) % u32Mod := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (32#64 : BitVec 64).toNat = 32 from rfl,
    show Nat.shiftRight w.toNat 32 = w.toNat >>> 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ 32 < u32Mod := by unfold u32Mod; omega
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem specBinOpBytes_imm (op dst src1 src2 imm : Nat) :
    specBinOpBytes (Instr0.mk op dst src1 src2 imm) =
      specBinOpBytes (Instr0.mk op dst src1 src2 0) := rfl

private theorem specCallBytes_imm (cur op dst src1 src2 imm callTgt : Nat) :
    specCallBytes cur (Instr0.mk op dst src1 src2 imm) callTgt =
      specCallBytes cur (Instr0.mk opCall dst src1 src2 0) callTgt := rfl

private theorem nat_ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))

private theorem opKind_of_gt22 {op : Nat} (h : 22 < op) :
    opKind op =
      match op - 23 with
      | 0 => .jmp
      | 1 => .jnz
      | 2 => .call
      | 3 => .ret
      | 4 => .checkMem
      | 5 => .checkDepth
      | 6 => .trap
      | _ => .bad := by
  unfold opKind
  simp only [nat_ble_false (by omega : 2 < op), nat_ble_false (by omega : 16 < op),
    nat_ble_false (by omega : 19 < op), nat_ble_false (by omega : 22 < op),
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem specInstrBodyBytes_0 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 0) :
    specInstrBodyBytes cur ins j c =
      u64LeBytes 0xB8 1 ++ u64LeBytes (ins.imm % u32Mod) 4 ++ specR15Op 0x89 0 ins.dst := by
  simp [specInstrBodyBytes, opKind, h]
private theorem specInstrBodyBytes_1 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 1) :
    specInstrBodyBytes cur ins j c =
      specR15Op 0x8B 0 ins.dst ++ u64LeBytes 0xBAC089 3 ++ u64LeBytes (ins.imm % u32Mod) 4 ++
      u64LeBytes 0xD0094820E2C148 7 ++ specR15Op 0x89 0 ins.dst := by
  simp [specInstrBodyBytes, opKind, h]
private theorem specInstrBodyBytes_2 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 2) :
    specInstrBodyBytes cur ins j c = specR15Op 0x8B 0 ins.src1 ++ specR15Op 0x89 0 ins.dst := by
  simp [specInstrBodyBytes, opKind, h]
private theorem specInstrBodyBytes_binOp (cur : Nat) (ins : Instr0) (j c : Nat)
    (h1 : 2 < ins.op) (h2 : ins.op ≤ 16) :
    specInstrBodyBytes cur ins j c = specBinOpBytes ins := by
  simp [specInstrBodyBytes, opKind, nat_ble_false h1, Nat.ble_eq.mpr h2]
private theorem specInstrBodyBytes_load (cur : Nat) (ins : Instr0) (j c : Nat)
    (h1 : 16 < ins.op) (h2 : ins.op ≤ 19) :
    specInstrBodyBytes cur ins j c =
      specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0xD80148 3 ++
      (if ins.op == opLoad8 then u64LeBytes 0x00B60F48 4
       else if ins.op == opLoad32 then u64LeBytes 0x008B 2 else u64LeBytes 0x008B48 3) ++
      specR15Op 0x89 0 ins.dst := by
  simp [specInstrBodyBytes, opKind, nat_ble_false (by omega : 2 < ins.op),
    nat_ble_false h1, Nat.ble_eq.mpr h2]
private theorem specInstrBodyBytes_store (cur : Nat) (ins : Instr0) (j c : Nat)
    (h1 : 19 < ins.op) (h2 : ins.op ≤ 22) :
    specInstrBodyBytes cur ins j c =
      specR15Op 0x8B 0 ins.src1 ++ specR15Op 0x8B 1 ins.src2 ++ u64LeBytes 0xD80148 3 ++
      (if ins.op == opStore8 then u64LeBytes 0x0888 2
       else if ins.op == opStore32 then u64LeBytes 0x0889 2 else u64LeBytes 0x088948 3) := by
  simp [specInstrBodyBytes, opKind, nat_ble_false (by omega : 2 < ins.op),
    nat_ble_false (by omega : 16 < ins.op), nat_ble_false h1, Nat.ble_eq.mpr h2]
private theorem specInstrBodyBytes_23 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 23) :
    specInstrBodyBytes cur ins j c = u64LeBytes 0xE9 1 ++ specRel32 cur 5 j := by
  rw [specInstrBodyBytes, opKind_of_gt22 (by omega), h]; rfl
private theorem specInstrBodyBytes_24 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 24) :
    specInstrBodyBytes cur ins j c =
      specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0x850F00F88348 6 ++
      specRel32 (cur + 7 + slotDispBytesSpec ins.src1) 6 j := by
  rw [specInstrBodyBytes, opKind_of_gt22 (by omega), h]; rfl
private theorem specInstrBodyBytes_25 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 25) :
    specInstrBodyBytes cur ins j c = specCallBytes cur ins c := by
  rw [specInstrBodyBytes, opKind_of_gt22 (by omega), h]; rfl
private theorem specInstrBodyBytes_26 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 26) :
    specInstrBodyBytes cur ins j c = specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0xC3 1 := by
  rw [specInstrBodyBytes, opKind_of_gt22 (by omega), h]; rfl
private theorem specInstrBodyBytes_27 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 27) :
    specInstrBodyBytes cur ins j c =
      specR15Op 0x8B 0 ins.src1 ++ u64LeBytes 0xBA 1 ++ u64LeBytes (ins.imm % u32Mod) 4 ++
      u64LeBytes 0x820FD12948E98948 8 ++
      specRel32 (cur + 14 + slotDispBytesSpec ins.src1) 6 jitTrapOffSpec ++
      u64LeBytes 0x820FC13948 5 ++
      specRel32 (cur + 23 + slotDispBytesSpec ins.src1) 6 jitTrapOffSpec := by
  rw [specInstrBodyBytes, opKind_of_gt22 (by omega), h]; rfl
private theorem specInstrBodyBytes_28 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 28) :
    specInstrBodyBytes cur ins j c =
      u64LeBytes 0x840F00FC8349 6 ++ specRel32 (cur + 4) 6 jitTrapOffSpec := by
  rw [specInstrBodyBytes, opKind_of_gt22 (by omega), h]; rfl

private theorem specInstrBodyBytes_trap_or_bad (cur : Nat) (ins : Instr0) (j c : Nat)
    (h : 29 ≤ ins.op) :
    specInstrBodyBytes cur ins j c = u64LeBytes 0xE9 1 ++ specRel32 cur 5 jitTrapOffSpec := by
  rw [specInstrBodyBytes, opKind_of_gt22 (by omega)]
  rcases Nat.eq_or_lt_of_le h with heq | hlt
  · simp [← heq]
  · obtain ⟨k, hk⟩ : ∃ k, ins.op - 23 = k + 7 := ⟨ins.op - 30, by omega⟩
    simp [hk]

private theorem jit_emit_op_body_0_to_16_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec)
    (hBin : Γ.Has "jit_emit_binop" jitEmitBinopSpec) :
    ∀ outPtr pos w jmpTgt callTgt m Q X,
      (w &&& 255#64).toNat ≤ 16 →
      jitEmitInstrBodySpec (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X →
      Func.wp Γ jit_emit_op_body_body (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X := by
  intro outPtr pos w jmpTgt callTgt m Q X hle16
    ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_op_body_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  let ins := decodeInstr0 w.toNat
  have hopNat : (w &&& 255#64).toNat = ins.op := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hdstNat : ((w >>> 8#64) &&& 255#64).toNat = ins.dst := bv64_shift_and255 w (by decide)
  have hs1Nat : ((w >>> 16#64) &&& 255#64).toNat = ins.src1 := bv64_shift_and255 w (by decide)
  have hs2Nat : ((w >>> 24#64) &&& 255#64).toNat = ins.src2 := bv64_shift_and255 w (by decide)
  have himmNat : (w >>> 32#64).toNat = ins.imm % u32Mod := by
    have hlt : ins.imm < u32Mod := by dsimp only [ins, decodeInstr0]; exact Nat.mod_lt _ (by decide)
    rw [bv64_ushift32, Nat.mod_eq_of_lt hlt]; rfl
  let d1 := slotDispBytesSpec ins.src1
  let dd := slotDispBytesSpec ins.dst
  have hs1 := slotDispBytesSpec_le_4 ins.src1
  have hsd := slotDispBytesSpec_le_4 ins.dst
  have hspLen := specInstrBodyBytes_length pos.toNat ins jmpTgt.toNat callTgt.toNat
  change pos.toNat + (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length ≤
    outBs.length at hbounds
  rw [hspLen] at hbounds
  have hinsLen :
      instrBodyBytesSpec ins = instrBodyBytesSpec (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) :=
    rfl
  rw [hinsLen] at hbounds hspLen
  rw [show decodeInstr0 w.toNat = ins from rfl] at hQ
  have hrS1Len : (specR15Op 0x8B 0 ins.src1).length = 3 + d1 := specR15Op_length _ _ _
  have hrDstR : (specR15Op 0x8B 0 ins.dst).length = 3 + dd := specR15Op_length _ _ _
  have hrDstW : (specR15Op 0x89 0 ins.dst).length = 3 + dd := specR15Op_length _ _ _
  rw [← spliceBytes_nil outBs pos.toNat] at hm
  sym =>
    fsteps
    · ftactic =>
        have hop : ins.op = 0 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_cases, ite_T hop] at hbounds
        refine wp_call_jit_emit_le_chain hEmit outBs [] R outPtr pos 0xB8#64 1 0
          rfl (by simp) rfl rfl (by simp) hfit (by decide) (by omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos (w >>> 32#64) 4 1
          rfl rfl rfl rfl (by simp [u64LeBytes_length]) hfit (by decide) (by omega) hm1 ?_
        intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst (1 + 4)
          rfl rfl rfl rfl hdstNat (by simp [u64LeBytes_length]) (by decide) (by decide) hfit
          (by rw [hrDstW]; omega) hm2 ?_; intro m3 hm3
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, List.append_assoc, u64LeBytes_bv1, himmNat] at hm3
        have hlenEq : 1 + 4 + (specR15Op 0x89 0 ins.dst).length =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, hrDstW, instrBodyBytesSpec_cases, ite_T hop]; omega
        rw [hlenEq]
        rw [specInstrBodyBytes_0 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        simp only [List.append_assoc] at hQ ⊢; exact hQ m3 hm3
    · ftactic =>
        have hop : ins.op = 1 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_cases, ite_F (by omega), ite_T hop] at hbounds
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.dst 0
          rfl (by simp) rfl rfl hdstNat (by simp) (by decide) (by decide) hfit
          (by rw [hrDstR]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xBAC089#64 3 (3 + dd)
          rfl (by rw [Nat.zero_add, hrDstR]; rfl) rfl rfl (by simp [hrDstR]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos (w >>> 32#64) 4 (3 + dd + 3)
          rfl rfl rfl rfl (by simp [hrDstR, u64LeBytes_length]) hfit (by decide) (by omega) hm2 ?_
        intro m3 hm3
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xD0094820E2C148#64 7
          (3 + dd + 3 + 4) rfl rfl rfl rfl (by simp [hrDstR, u64LeBytes_length]) hfit (by decide)
          (by omega) hm3 ?_; intro m4 hm4
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
          (3 + dd + 3 + 4 + 7) rfl rfl rfl rfl hdstNat (by simp [hrDstR, u64LeBytes_length])
          (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm4 ?_; intro m5 hm5
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, List.append_assoc, u64LeBytes_bv7, u64LeBytes_bv3, himmNat]
          at hm5
        have hlenEq : 3 + dd + 3 + 4 + 7 + (specR15Op 0x89 0 ins.dst).length =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, hrDstW, instrBodyBytesSpec_cases, ite_F (by omega), ite_T hop]; omega
        rw [hlenEq]
        rw [specInstrBodyBytes_1 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        simp only [List.append_assoc] at hQ ⊢; exact hQ m5 hm5
    · ftactic =>
        have hop : ins.op = 2 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_cases, ite_F (by omega), ite_F (by omega), ite_T hop] at hbounds
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl hdstNat (by simp [hrS1Len])
          (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append] at hm2
        have hlenEq : 3 + d1 + (specR15Op 0x89 0 ins.dst).length =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, hrDstW, instrBodyBytesSpec_cases, ite_F (by omega), ite_F (by omega),
            ite_T hop]; omega
        rw [hlenEq]
        rw [specInstrBodyBytes_2 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        exact hQ m2 hm2
    · ftactic =>
        have hlo : 3 ≤ ins.op := by rw [← hopNat]; bv_omega
        have hhi : ins.op ≤ 16 := by rw [← hopNat]; bv_omega
        rw [spliceBytes_nil] at hm
        have hspBin : specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat =
            specBinOpBytes (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) := by
          rw [specInstrBodyBytes_binOp pos.toNat ins jmpTgt.toNat callTgt.toNat (by omega) hhi]
          rfl
        refine wp_call_jit_emit_binop hBin outBs R outPtr pos ins.op ins.dst ins.src1 ins.src2
          rfl rfl hopNat hdstNat hs1Nat hs2Nat hfit ?_ hm ?_
        · rw [← hspBin, hspLen]; exact hbounds
        · intro m1 hm1
          dsimp only [wp, vals, Arg.val]
          rw [← hspBin] at hm1 ⊢; exact hQ m1 hm1
    all_goals ftactic => exfalso; bv_omega

private theorem instrBodyBytesSpec_load_bounds (op dst src1 src2 : Nat)
    (h1 : 17 ≤ op) (h2 : op ≤ 19) :
    3 + slotDispBytesSpec src1 + 3 ≤
      instrBodyBytesSpec (Instr0.mk op dst src1 src2 0) := by
  rcases (by omega : op = 17 ∨ op = 18 ∨ op = 19) with h | h | h
  · rw [instrBodyBytesSpec_17 h]; omega
  · rw [instrBodyBytesSpec_18 h]; omega
  · rw [instrBodyBytesSpec_19 h]; omega

private theorem instrBodyBytesSpec_store_bounds (op dst src1 src2 : Nat)
    (h1 : 20 ≤ op) (h2 : op ≤ 22) :
    3 + slotDispBytesSpec src1 + (3 + slotDispBytesSpec src2) + 3 ≤
      instrBodyBytesSpec (Instr0.mk op dst src1 src2 0) := by
  rcases (by omega : op = 20 ∨ op = 21 ∨ op = 22) with h | h | h
  · rw [instrBodyBytesSpec_20 h]; omega
  · rw [instrBodyBytesSpec_21 h]; omega
  · rw [instrBodyBytesSpec_22 h]; omega

private theorem bv64_pos_add_disp (pos w : BitVec 64) (k s : Nat) (hk : k < 2 ^ 64)
    (hs1 : ((w >>> 16#64) &&& 255#64).toNat = s)
    (hfit : pos.toNat + k + slotDispBytesSpec s < 2 ^ 64) :
    (pos + BitVec.ofNat 64 k +
      BitVec.ofNat 64 (slotDispBytesSpec (w >>> (16 : BitVec 64) &&& 255).toNat)).toNat =
      pos.toNat + k + slotDispBytesSpec s := by
  have hd : slotDispBytesSpec s < 2 ^ 64 := by have := slotDispBytesSpec_le_4 s; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    show (w >>> (16 : BitVec 64) &&& 255).toNat = s from hs1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : pos.toNat + k < 2 ^ 64), Nat.mod_eq_of_lt hd]
  exact Nat.mod_eq_of_lt hfit

private theorem jit_emit_op_body_17_to_22_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec) :
    ∀ outPtr pos w jmpTgt callTgt m Q X,
      17 ≤ (w &&& 255#64).toNat → (w &&& 255#64).toNat ≤ 22 →
      jitEmitInstrBodySpec (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X →
      Func.wp Γ jit_emit_op_body_body (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X := by
  intro outPtr pos w jmpTgt callTgt m Q X hge17 hle22
    ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_op_body_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  let ins := decodeInstr0 w.toNat
  have hopNat : (w &&& 255#64).toNat = ins.op := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hdstNat : ((w >>> 8#64) &&& 255#64).toNat = ins.dst := bv64_shift_and255 w (by decide)
  have hs1Nat : ((w >>> 16#64) &&& 255#64).toNat = ins.src1 := bv64_shift_and255 w (by decide)
  have hs2Nat : ((w >>> 24#64) &&& 255#64).toNat = ins.src2 := bv64_shift_and255 w (by decide)
  let d1 := slotDispBytesSpec ins.src1
  let d2 := slotDispBytesSpec ins.src2
  let dd := slotDispBytesSpec ins.dst
  have hs1 := slotDispBytesSpec_le_4 ins.src1
  have hs2 := slotDispBytesSpec_le_4 ins.src2
  have hsd := slotDispBytesSpec_le_4 ins.dst
  have hspLen := specInstrBodyBytes_length pos.toNat ins jmpTgt.toNat callTgt.toNat
  change pos.toNat + (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length ≤
    outBs.length at hbounds
  rw [hspLen] at hbounds
  have hinsLen :
      instrBodyBytesSpec ins = instrBodyBytesSpec (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) :=
    rfl
  rw [hinsLen] at hbounds hspLen
  rw [show decodeInstr0 w.toNat = ins from rfl] at hQ
  have hrS1Len : (specR15Op 0x8B 0 ins.src1).length = 3 + d1 := specR15Op_length _ _ _
  have hrS2Len : (specR15Op 0x8B 1 ins.src2).length = 3 + d2 := specR15Op_length _ _ _
  have hrDstW : (specR15Op 0x89 0 ins.dst).length = 3 + dd := specR15Op_length _ _ _
  rw [← spliceBytes_nil outBs pos.toNat] at hm
  sym =>
    fsteps
    · ftactic =>
        have hlo : 17 ≤ ins.op := by rw [← hopNat]; bv_omega
        have hhi : ins.op ≤ 19 := by rw [← hopNat]; bv_omega
        have hbd := instrBodyBytesSpec_load_bounds ins.op ins.dst ins.src1 ins.src2 hlo hhi
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_
        intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xD80148#64 3 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl (by simp [hrS1Len]) hfit (by decide)
          (by omega) hm1 ?_
        intro m2 hm2
        sym =>
          fsteps
          · ftactic =>
              have hop : ins.op = 17 := by rw [← hopNat]; bv_omega
              rw [instrBodyBytesSpec_17 hop] at hbounds
              refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x00B60F48#64 4
                (3 + d1 + 3) rfl rfl rfl rfl (by simp [hrS1Len, u64LeBytes_length]) hfit
                (by decide) (by omega) hm2 ?_; intro m3 hm3
              sym => fsteps; ftactic =>
              refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
                (3 + d1 + 3 + 4) rfl rfl rfl rfl hdstNat (by simp [hrS1Len, u64LeBytes_length])
                (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, u64LeBytes_bv4, u64LeBytes_bv3] at hm4
              have hlenEq : 3 + d1 + 3 + 4 + (specR15Op 0x89 0 ins.dst).length =
                  (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, hrDstW, instrBodyBytesSpec_17 hop]; omega
              rw [hlenEq]
              rw [specInstrBodyBytes_load pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opLoad8, BEq.refl, ↓reduceIte, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 18 := by rw [← hopNat]; bv_omega
              rw [instrBodyBytesSpec_18 hop] at hbounds
              refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x008B#64 2
                (3 + d1 + 3) rfl rfl rfl rfl (by simp [hrS1Len, u64LeBytes_length]) hfit
                (by decide) (by omega) hm2 ?_; intro m3 hm3
              sym => fsteps; ftactic =>
              refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
                (3 + d1 + 3 + 2) rfl rfl rfl rfl hdstNat (by simp [hrS1Len, u64LeBytes_length])
                (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, u64LeBytes_bv3, u64LeBytes_bv2] at hm4
              have hlenEq : 3 + d1 + 3 + 2 + (specR15Op 0x89 0 ins.dst).length =
                  (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, hrDstW, instrBodyBytesSpec_18 hop]; omega
              rw [hlenEq]
              rw [specInstrBodyBytes_load pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opLoad8, opLoad32, beq_self_eq_true, ↓reduceIte, List.append_assoc]
                at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 19 := by rw [← hopNat]; bv_omega
              rw [instrBodyBytesSpec_19 hop] at hbounds
              refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x008B48#64 3
                (3 + d1 + 3) rfl rfl rfl rfl (by simp [hrS1Len, u64LeBytes_length]) hfit
                (by decide) (by omega) hm2 ?_; intro m3 hm3
              sym => fsteps; ftactic =>
              refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
                (3 + d1 + 3 + 3) rfl rfl rfl rfl hdstNat (by simp [hrS1Len, u64LeBytes_length])
                (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, u64LeBytes_bv3] at hm4
              have hlenEq : 3 + d1 + 3 + 3 + (specR15Op 0x89 0 ins.dst).length =
                  (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, hrDstW, instrBodyBytesSpec_19 hop]; omega
              rw [hlenEq]
              rw [specInstrBodyBytes_load pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opLoad8, opLoad32, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
    · ftactic =>
        have hlo : 20 ≤ ins.op := by rw [← hopNat]; bv_omega
        have hhi : ins.op ≤ 22 := by rw [← hopNat]; bv_omega
        have hbd := instrBodyBytesSpec_store_bounds ins.op ins.dst ins.src1 ins.src2 hlo hhi
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_
        intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x8B 1 ins.src2 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl hs2Nat (by simp [hrS1Len])
          (by decide) (by decide) hfit (by rw [hrS2Len]; omega) hm1 ?_
        intro m2 hm2
        have hlen12 : (specR15Op 0x8B 0 ins.src1 ++ specR15Op 0x8B 1 ins.src2).length =
            3 + d1 + (3 + d2) := by rw [List.length_append, hrS1Len, hrS2Len]
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xD80148#64 3
          (3 + d1 + (3 + d2)) rfl (by rw [hrS2Len]; rfl) rfl rfl (by simp [hlen12]) hfit
          (by decide) (by omega) hm2 ?_
        intro m3 hm3
        sym =>
          fsteps
          · ftactic =>
              have hop : ins.op = 20 := by rw [← hopNat]; bv_omega
              rw [instrBodyBytesSpec_20 hop] at hbounds
              refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x0888#64 2
                (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                (by simp [List.length_append, hrS1Len, hrS2Len, u64LeBytes_length] <;> omega)
                hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, u64LeBytes_bv3, u64LeBytes_bv2] at hm4
              have hlenEq : 3 + d1 + (3 + d2) + 3 + 2 =
                  (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, instrBodyBytesSpec_20 hop]; omega
              rw [hlenEq]
              rw [specInstrBodyBytes_store pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opStore8, BEq.refl, ↓reduceIte, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 21 := by rw [← hopNat]; bv_omega
              rw [instrBodyBytesSpec_21 hop] at hbounds
              refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x0889#64 2
                (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                (by simp [List.length_append, hrS1Len, hrS2Len, u64LeBytes_length] <;> omega)
                hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, u64LeBytes_bv3, u64LeBytes_bv2] at hm4
              have hlenEq : 3 + d1 + (3 + d2) + 3 + 2 =
                  (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, instrBodyBytesSpec_21 hop]; omega
              rw [hlenEq]
              rw [specInstrBodyBytes_store pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opStore8, opStore32, beq_self_eq_true, ↓reduceIte, List.append_assoc]
                at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 22 := by rw [← hopNat]; bv_omega
              rw [instrBodyBytesSpec_22 hop] at hbounds
              refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x088948#64 3
                (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                (by simp [List.length_append, hrS1Len, hrS2Len, u64LeBytes_length] <;> omega)
                hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, u64LeBytes_bv3] at hm4
              have hlenEq : 3 + d1 + (3 + d2) + 3 + 3 =
                  (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, instrBodyBytesSpec_22 hop]; omega
              rw [hlenEq]
              rw [specInstrBodyBytes_store pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opStore8, opStore32, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
    all_goals ftactic => exfalso; bv_omega

private theorem jit_emit_op_body_23_to_29_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec)
    (hRel : Γ.Has "jit_emit_rel32" jitEmitRel32Spec)
    (hCall : Γ.Has "jit_emit_call" jitEmitCallSpec) :
    ∀ outPtr pos w jmpTgt callTgt m Q X,
      23 ≤ (w &&& 255#64).toNat →
      jitEmitInstrBodySpec (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X →
      Func.wp Γ jit_emit_op_body_body (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X := by
  intro outPtr pos w jmpTgt callTgt m Q X hge23 ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_op_body_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  let ins := decodeInstr0 w.toNat
  have hopNat : (w &&& 255#64).toNat = ins.op := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hdstNat : ((w >>> 8#64) &&& 255#64).toNat = ins.dst := bv64_shift_and255 w (by decide)
  have hs1Nat : ((w >>> 16#64) &&& 255#64).toNat = ins.src1 := bv64_shift_and255 w (by decide)
  have hs2Nat : ((w >>> 24#64) &&& 255#64).toNat = ins.src2 := bv64_shift_and255 w (by decide)
  have himmNat : (w >>> 32#64).toNat = ins.imm % u32Mod := by
    have hlt : ins.imm < u32Mod := by dsimp only [ins, decodeInstr0]; exact Nat.mod_lt _ (by decide)
    rw [bv64_ushift32, Nat.mod_eq_of_lt hlt]; rfl
  let d1 := slotDispBytesSpec ins.src1
  have hs1 := slotDispBytesSpec_le_4 ins.src1
  have hspLen := specInstrBodyBytes_length pos.toNat ins jmpTgt.toNat callTgt.toNat
  change pos.toNat + (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length ≤
    outBs.length at hbounds
  rw [hspLen] at hbounds
  have hinsLen :
      instrBodyBytesSpec ins = instrBodyBytesSpec (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) :=
    rfl
  rw [hinsLen] at hbounds hspLen
  rw [show decodeInstr0 w.toNat = ins from rfl] at hQ
  have hrS1Len : (specR15Op 0x8B 0 ins.src1).length = 3 + d1 := specR15Op_length _ _ _
  rw [← spliceBytes_nil outBs pos.toNat] at hm
  sym =>
    fsteps
    · ftactic =>
        have hop : ins.op = 23 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_23 hop] at hbounds
        refine wp_call_jit_emit_le_chain hEmit outBs [] R outPtr pos 0xE9#64 1 0
          rfl (by simp) rfl rfl (by simp) hfit (by decide) (by omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos pos.toNat 5 jmpTgt.toNat 1
          rfl rfl rfl rfl rfl (by simp [u64LeBytes_length]) hfit (by omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, u64LeBytes_bv1] at hm2
        have hlenEq : 1 + 4 =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, instrBodyBytesSpec_23 hop]
        rw [hlenEq]
        rw [specInstrBodyBytes_23 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        exact hQ m2 hm2
    · ftactic =>
        have hop : ins.op = 24 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_24 hop] at hbounds
        refine wp_call_jit_slot_disp hDisp ?_; sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x850F00F88348#64 6 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl (by simp [hrS1Len]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 7 + d1) 6
          jmpTgt.toNat (3 + d1 + 6) rfl rfl
          (by dsimp only [Arg.val]
              exact bv64_pos_add_disp pos w 7 ins.src1 (by decide) hs1Nat (by omega))
          rfl rfl (by simp [hrS1Len, u64LeBytes_length]) hfit (by omega) hm2 ?_; intro m3 hm3
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, List.append_assoc, u64LeBytes_bv6] at hm3
        have hlenEq : 3 + d1 + 6 + 4 =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, instrBodyBytesSpec_24 hop]; omega
        rw [hlenEq]
        rw [specInstrBodyBytes_24 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        simp only [List.append_assoc] at hQ ⊢; exact hQ m3 hm3
    · ftactic =>
        have hop : ins.op = 25 := by rw [← hopNat]; bv_omega
        rw [spliceBytes_nil] at hm
        have hspCall : specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat =
            specCallBytes pos.toNat (Instr0.mk opCall ins.dst ins.src1 ins.src2 0)
              callTgt.toNat := by
          rw [specInstrBodyBytes_25 pos.toNat ins jmpTgt.toNat callTgt.toNat hop]
          exact specCallBytes_imm _ _ _ _ _ _ _
        refine wp_call_jit_emit_call hCall outBs R outPtr pos ins.dst ins.src1 ins.src2
          callTgt.toNat rfl rfl hdstNat hs1Nat hs2Nat rfl hfit ?_ hm ?_
        · rw [← hspCall, hspLen]; exact hbounds
        · intro m1 hm1
          dsimp only [wp, vals, Arg.val]
          rw [← hspCall] at hm1 ⊢; exact hQ m1 hm1
    · ftactic =>
        have hop : ins.op = 26 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_26 hop] at hbounds
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xC3#64 1 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl (by simp [hrS1Len]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, u64LeBytes_bv1] at hm2
        have hlenEq : 3 + d1 + 1 =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, instrBodyBytesSpec_26 hop]; omega
        rw [hlenEq]
        rw [specInstrBodyBytes_26 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        exact hQ m2 hm2
    · ftactic =>
        have hop : ins.op = 27 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_27 hop] at hbounds
        refine wp_call_jit_slot_disp hDisp ?_; sym => fsteps; ftactic =>
        refine wp_call_jit_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0xBA#64 1 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl (by simp [hrS1Len]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos (w >>> 32#64) 4 (3 + d1 + 1)
          rfl rfl rfl rfl (by simp [hrS1Len, u64LeBytes_length]) hfit (by decide) (by omega) hm2 ?_
        intro m3 hm3
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x820FD12948E98948#64 8
          (3 + d1 + 1 + 4) rfl rfl rfl rfl (by simp [hrS1Len, u64LeBytes_length]) hfit
          (by decide) (by omega) hm3 ?_; intro m4 hm4
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 14 + d1) 6
          jitTrapOffSpec (3 + d1 + 1 + 4 + 8) rfl rfl
          (by dsimp only [Arg.val]
              exact bv64_pos_add_disp pos w 14 ins.src1 (by decide) hs1Nat (by omega))
          rfl rfl (by simp [hrS1Len, u64LeBytes_length]) hfit (by omega) hm4 ?_; intro m5 hm5
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_le_chain hEmit outBs _ R outPtr pos 0x820FC13948#64 5
          (3 + d1 + 1 + 4 + 8 + 4) rfl rfl rfl rfl
          (by simp [hrS1Len, u64LeBytes_length, specRel32_length] <;> omega) hfit (by decide)
          (by omega) hm5 ?_; intro m6 hm6
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 23 + d1) 6
          jitTrapOffSpec (3 + d1 + 1 + 4 + 8 + 4 + 5) rfl rfl
          (by dsimp only [Arg.val]
              exact bv64_pos_add_disp pos w 23 ins.src1 (by decide) hs1Nat (by omega))
          rfl rfl (by simp [hrS1Len, u64LeBytes_length, specRel32_length] <;> omega) hfit
          (by omega) hm6 ?_; intro m7 hm7
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, List.append_assoc, u64LeBytes_bv8, u64LeBytes_bv5,
          u64LeBytes_bv1, himmNat] at hm7
        have hlenEq : 3 + d1 + 1 + 4 + 8 + 4 + 5 + 4 =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, instrBodyBytesSpec_27 hop]; omega
        rw [hlenEq]
        rw [specInstrBodyBytes_27 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        simp only [List.append_assoc] at hQ ⊢; exact hQ m7 hm7
    · ftactic =>
        have hop : ins.op = 28 := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_28 hop] at hbounds
        refine wp_call_jit_emit_le_chain hEmit outBs [] R outPtr pos 0x840F00FC8349#64 6 0
          rfl (by simp) rfl rfl (by simp) hfit (by decide) (by omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 4) 6
          jitTrapOffSpec 6 rfl rfl (by
            dsimp only [Arg.val]
            rw [BitVec.toNat_add, show (4 : BitVec 64).toNat = 4 from rfl]
            exact Nat.mod_eq_of_lt (by omega : pos.toNat + 4 < 2 ^ 64))
          rfl rfl (by simp [u64LeBytes_length]) hfit (by omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, u64LeBytes_bv6] at hm2
        have hlenEq : 6 + 4 =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, instrBodyBytesSpec_28 hop]
        rw [hlenEq]
        rw [specInstrBodyBytes_28 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        exact hQ m2 hm2
    · ftactic =>
        have h29 : 29 ≤ ins.op := by rw [← hopNat]; bv_omega
        rw [instrBodyBytesSpec_trap h29] at hbounds
        refine wp_call_jit_emit_le_chain hEmit outBs [] R outPtr pos 0xE9#64 1 0
          rfl (by simp) rfl rfl (by simp) hfit (by decide) (by omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_jit_emit_rel32_chain hRel outBs _ R outPtr pos pos.toNat 5 jitTrapOffSpec 1
          rfl rfl rfl rfl rfl (by simp [u64LeBytes_length]) hfit (by omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, u64LeBytes_bv1] at hm2
        have hlenEq : 1 + 4 =
            (specInstrBodyBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, instrBodyBytesSpec_trap h29]
        rw [hlenEq]
        rw [specInstrBodyBytes_trap_or_bad pos.toNat ins jmpTgt.toNat callTgt.toNat h29] at hQ ⊢
        exact hQ m2 hm2

theorem jit_emit_op_body_wp (Γ : Env)
    (hEmit : Γ.Has "jit_emit_le" jitEmitLeSpec)
    (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    (hR15 : Γ.Has "jit_emit_r15_op" jitEmitR15OpSpec)
    (hRel : Γ.Has "jit_emit_rel32" jitEmitRel32Spec)
    (hBin : Γ.Has "jit_emit_binop" jitEmitBinopSpec)
    (hCall : Γ.Has "jit_emit_call" jitEmitCallSpec) :
    ∀ xs m Q X, jitEmitInstrBodySpec xs m Q X → Func.wp Γ jit_emit_op_body_body xs m Q X := by
  rintro ⟨outPtr, pos, w, jmpTgt, callTgt, ⟨⟩⟩ m Q X hspec
  by_cases h16 : (w &&& 255#64).toNat ≤ 16
  · exact jit_emit_op_body_0_to_16_wp Γ hEmit hR15 hBin outPtr pos w jmpTgt callTgt m Q X h16 hspec
  · by_cases h22 : (w &&& 255#64).toNat ≤ 22
    · exact jit_emit_op_body_17_to_22_wp Γ hEmit hR15 outPtr pos w jmpTgt callTgt m Q X
        (by omega) h22 hspec
    · exact jit_emit_op_body_23_to_29_wp Γ hEmit hDisp hR15 hRel hCall
        outPtr pos w jmpTgt callTgt m Q X (by omega) hspec

theorem jit_emit_instr_wp (Γ : Env)
    (hFuel : Γ.Has "jit_emit_fuel_prefix" jitEmitFuelPrefixSpec)
    (hBody : Γ.Has "jit_emit_op_body" jitEmitInstrBodySpec) :
    ∀ xs m Q X, jitEmitInstrSpec xs m Q X → Func.wp Γ jit_emit_instr_body xs m Q X := by
  rintro ⟨outPtr, pos, w, jmpTgt, callTgt, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp jit_emit_instr_body
  let ins := decodeInstr0 w.toNat
  let fp := specFuelPrefixBytes pos.toNat
  let bp := specInstrBodyBytes (pos.toNat + jitFuelPrefixBytesSpec) ins jmpTgt.toNat callTgt.toNat
  have hfpLen : fp.length = jitFuelPrefixBytesSpec := specFuelPrefixBytes_length pos.toNat
  have htotLen : (specInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length =
      jitFuelPrefixBytesSpec + bp.length := by
    unfold specInstrBytes; rw [List.length_append, specFuelPrefixBytes_length]
  have hbd2 : pos.toNat + jitFuelPrefixBytesSpec + bp.length ≤ outBs.length := by
    change pos.toNat + (specInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length ≤ _
      at hbounds
    omega
  sym =>
    fsteps
    ftactic =>
      refine ⟨_, X, hFuel _ m _ X
        ⟨outBs, R, hfit, by dsimp only [Arg.val, jitFuelPrefixBytesSpec]; omega, hm, ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      intro m1 hm1
      have hlen1 : (spliceBytes outBs pos.toNat fp).length = outBs.length :=
        spliceBytes_length (by omega)
      have hpos2 : (pos + BitVec.ofNat 64 jitFuelPrefixBytesSpec).toNat =
          pos.toNat + jitFuelPrefixBytesSpec := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        dsimp only [jitFuelPrefixBytesSpec] at hbd2 ⊢; omega
      dsimp only [Arg.val] at hm1 ⊢
      refine ⟨_, X, hBody _ m1 _ X ⟨spliceBytes outBs pos.toNat fp, R, by omega,
        by dsimp only [Arg.val]; rw [hlen1, hpos2]; exact hbd2, hm1, ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      intro m2 hm2
      dsimp only [wp, vals, Arg.val] at hm2 ⊢
      rw [hpos2] at hm2 ⊢
      have hsp2 := spliceBytes_spliceBytes (outBs := outBs) (pos := pos.toNat) (bs1 := fp)
        (bs2 := bp) (by omega)
      rw [hfpLen] at hsp2
      rw [hsp2] at hm2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← htotLen]
      exact hQ m2 hm2
