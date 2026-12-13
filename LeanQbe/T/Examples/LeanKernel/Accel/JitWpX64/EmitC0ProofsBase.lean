/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Spec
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
# Base Pure Byte Lemmas & FrameCalc Emitter WP Proofs (`JitWpX64.EmitC0ProofsBase`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken` imports, `framecalc.check true`, `<= std3`):
1. Pure `wpU64LeBytes` / `wpSpliceBytes` / `storeLE` / `wpSpec*Bytes` length and composition
   theorems.
2. O(1) `wp_call_*` step combinators avoiding continuation unfolding.
3. FrameCalc WP proofs for all 11 Mode-V x86-64 emitter primitives and instruction encoders:
   `wp_emit_le` (via reused `CoreVM.lqb0_store_le`), `wp_slot_disp_bytes`, `wp_emit_r15_op`,
   `wp_emit_rel32`, `wp_emit_entry_stub`, `wp_emit_fn_prologue`, `wp_binop_bytes`,
   `wp_instr_bytes`, `wp_emit_binop`, `wp_emit_call`, and `wp_emit_instr`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure `List`, `wpU64LeBytes`, `wpSpliceBytes`, `storeLE`, & Length Lemmas -/

theorem nat_shl_or_lt_wp {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]

theorem wpU64LeBytes_length (val w : Nat) : (wpU64LeBytes val w).length = w := by
  induction w generalizing val with
  | zero => rfl
  | succ k ih => simp [wpU64LeBytes, ih]

theorem wpU64LeBytes_mod (val w : Nat) :
    wpU64LeBytes (val % 2 ^ (8 * w)) w = wpU64LeBytes val w := by
  induction w generalizing val with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
      rw [Nat.mul_add, Nat.pow_add]
    simp only [wpU64LeBytes]
    rw [hpow, Nat.mod_mul_left_mod, Nat.mod_mul_left_div_self, ih (val / 256)]

theorem wpU64LeBytes_mod_u32 (val : Nat) :
    wpU64LeBytes (val % u32Mod) 4 = wpU64LeBytes val 4 := by
  simpa [u32Mod] using wpU64LeBytes_mod val 4

theorem wpSpliceBytes_length {outBs bs : List UInt8} {pos : Nat}
    (h : pos + bs.length ≤ outBs.length) :
    (wpSpliceBytes outBs pos bs).length = outBs.length := by
  unfold wpSpliceBytes
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

theorem wpSpliceBytes_nil (outBs : List UInt8) (pos : Nat) :
    wpSpliceBytes outBs pos [] = outBs := by
  unfold wpSpliceBytes
  simp [List.take_append_drop]

theorem wpSpliceBytes_spliceBytes {outBs bs1 bs2 : List UInt8} {pos : Nat}
    (h : pos + bs1.length + bs2.length ≤ outBs.length) :
    wpSpliceBytes (wpSpliceBytes outBs pos bs1) (pos + bs1.length) bs2 =
      wpSpliceBytes outBs pos (bs1 ++ bs2) := by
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
  simp only [wpSpliceBytes, ← List.append_assoc, htk, hdp]

theorem wpSpliceBytes_take_zero {outBs bs : List UInt8} (_h : bs.length ≤ outBs.length) :
    (wpSpliceBytes outBs 0 bs).take bs.length = bs := by
  unfold wpSpliceBytes
  simp only [List.take_zero, List.nil_append, Nat.zero_add]
  exact List.take_left

private theorem bytesToNats_inj {xs ys : List UInt8}
    (h : CoreVM.bytesToNats xs = CoreVM.bytesToNats ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [CoreVM.bytesToNats, LeanQbe.T.Native.NatBytes.bytesToNats] at h
  | cons x xr ih =>
    cases ys with
    | nil => simp [CoreVM.bytesToNats, LeanQbe.T.Native.NatBytes.bytesToNats] at h
    | cons y yr =>
      simp only [CoreVM.bytesToNats, LeanQbe.T.Native.NatBytes.bytesToNats,
        List.map_cons, List.cons.injEq] at h
      have hxy : x = y := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h.1
      rw [hxy, ih h.2]

private theorem setNat_bytesToNats (bs : List UInt8) (pos : Nat) (b : UInt8)
    (hi : pos < bs.length) :
    setNat (CoreVM.bytesToNats bs) pos b.toNat =
      CoreVM.bytesToNats (wpSpliceBytes bs pos [b]) := by
  induction bs generalizing pos with
  | nil => cases hi
  | cons x rest ih =>
    cases pos with
    | zero =>
      simp [CoreVM.bytesToNats, LeanQbe.T.Native.NatBytes.bytesToNats, setNat, wpSpliceBytes]
    | succ k =>
      simp only [CoreVM.bytesToNats, LeanQbe.T.Native.NatBytes.bytesToNats, List.map_cons, setNat]
      have hk : k < rest.length := by simp at hi; omega
      have hrec := ih k hk
      simp only [CoreVM.bytesToNats, LeanQbe.T.Native.NatBytes.bytesToNats] at hrec
      rw [hrec]
      simp [wpSpliceBytes]

theorem storeLE_bytesToNats_eq_wpSpliceBytes :
    ∀ (w : Nat) (outBs : List UInt8) (pos val : Nat),
      pos + w ≤ outBs.length →
      storeLE (CoreVM.bytesToNats outBs) pos val w =
        CoreVM.bytesToNats (wpSpliceBytes outBs pos (wpU64LeBytes val w))
  | 0, outBs, pos, _, _ => by
    simp [storeLE, wpU64LeBytes, wpSpliceBytes_nil]
  | k + 1, outBs, pos, val, hle => by
    simp only [storeLE, wpU64LeBytes]
    let b := UInt8.ofNat (val % 256)
    have hb : b.toNat = val % 256 := by
      dsimp only [b]
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
    have hset : setNat (CoreVM.bytesToNats outBs) pos (val % 256) =
        CoreVM.bytesToNats (wpSpliceBytes outBs pos [b]) := by
      rw [← hb]; exact setNat_bytesToNats outBs pos b (by omega)
    rw [hset]
    have hlen1 : (wpSpliceBytes outBs pos [b]).length = outBs.length :=
      wpSpliceBytes_length (by simp; omega)
    rw [storeLE_bytesToNats_eq_wpSpliceBytes k (wpSpliceBytes outBs pos [b]) (pos + 1)
      (val / 256) (by omega)]
    have hcomp := wpSpliceBytes_spliceBytes (outBs := outBs) (bs1 := [b])
      (bs2 := wpU64LeBytes (val / 256) k) (pos := pos)
      (by simp [wpU64LeBytes_length]; omega)
    simpa [List.length_cons, List.length_nil] using congrArg CoreVM.bytesToNats hcomp

theorem wpSlotDispBytesSpec_le_4 (r : Nat) : wpSlotDispBytesSpec r ≤ 4 := by
  by_cases h0 : r % 256 = 0 <;> by_cases h1 : r % 256 ≤ 15 <;>
    simp [wpSlotDispBytesSpec, h0, h1]

theorem wpSpecR15Op_length (opc reg3 slot : Nat) :
    (wpSpecR15Op opc reg3 slot).length = 3 + wpSlotDispBytesSpec slot := by
  unfold wpSpecR15Op wpSlotDispBytesSpec
  dsimp only
  split <;> simp [wpU64LeBytes]
  split <;> simp [wpU64LeBytes]

theorem wpSpecRel32_length (fromOff insLen toOff : Nat) :
    (wpSpecRel32 fromOff insLen toOff).length = 4 := by
  unfold wpSpecRel32; exact wpU64LeBytes_length _ 4

theorem wpSpecEntryStubBytes_length (outLen : Nat) :
    (wpSpecEntryStubBytes outLen).length = wpEntryStubBytesSpec := by
  unfold wpSpecEntryStubBytes wpEntryStubBytesSpec
  simp [wpU64LeBytes_length]

theorem wpSpecFnPrologueBytes_length (na nr : Nat) :
    (wpSpecFnPrologueBytes na nr).length = 38 + wpSlotDispBytesSpec na := by
  unfold wpSpecFnPrologueBytes
  simp [List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]
  omega

theorem wpSpecBinOpBytes_length (ins : Instr0) :
    (wpSpecBinOpBytes ins).length = wpBinOpBytesSpec ins := by
  unfold wpSpecBinOpBytes wpBinOpBytesSpec
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    simp [List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
  | _ + 17 =>
    simp [List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega

theorem wpSpecCallBytes_length (cur : Nat) (ins : Instr0) (callTgt : Nat) :
    (wpSpecCallBytes cur ins callTgt).length = 70 + wpSlotDispBytesSpec ins.src1 +
      wpSlotDispBytesSpec ins.dst := by
  unfold wpSpecCallBytes
  simp [List.length_append, wpSpecR15Op_length, wpSpecRel32_length, wpU64LeBytes_length]
  omega

theorem wpSpecInstrBytes_length (cur : Nat) (ins : Instr0) (jmpTgt callTgt : Nat) :
    (wpSpecInstrBytes cur ins jmpTgt callTgt).length = wpInstrBytesSpec ins := by
  unfold wpSpecInstrBytes wpInstrBytesSpec
  cases opKind ins.op with
  | constLo => simp [List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
  | constHi => simp [List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
  | mov => simp [List.length_append, wpSpecR15Op_length]; omega
  | binOp => exact wpSpecBinOpBytes_length ins
  | load =>
    dsimp only
    by_cases h1 : ins.op = opLoad8
    · simp [h1, List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
    · by_cases h2 : ins.op = opLoad32
      · simp [h2, List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
      · simp [h1, h2, List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
  | store =>
    dsimp only
    by_cases h1 : ins.op = opStore8
    · simp [h1, List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
    · by_cases h2 : ins.op = opStore32
      · simp [h2, List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
      · simp [h1, h2, List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
  | jmp => simp [List.length_append, wpU64LeBytes_length, wpSpecRel32_length]
  | jnz =>
    simp [List.length_append, wpSpecR15Op_length, wpU64LeBytes_length, wpSpecRel32_length]
    omega
  | call => exact wpSpecCallBytes_length cur ins callTgt
  | ret => simp [List.length_append, wpSpecR15Op_length, wpU64LeBytes_length]; omega
  | checkMem | checkDepth | trap | bad => rfl

theorem wpSpecLowerCodeBytes_length (m : FlatMod0) (fnIdx cur : Nat) (code : List Instr0) :
    (wpSpecLowerCodeBytes m fnIdx cur code).length = wpCodeBytesSpec code := by
  induction code generalizing cur with
  | nil => rfl
  | cons ins rest ih =>
    simp only [wpSpecLowerCodeBytes, wpCodeBytesSpec, List.length_append,
      wpSpecInstrBytes_length, ih]

theorem wpSpecLowerFnBytes_length (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) :
    (wpSpecLowerFnBytes m fnIdx cur fn).length = wpFnBytesSpec fn := by
  simp only [wpSpecLowerFnBytes, wpFnBytesSpec, wpFnPrologueBytesSpec, List.length_append,
    wpSpecFnPrologueBytes_length, wpSpecLowerCodeBytes_length]

theorem wpSpecLowerFnsBytes_length (m : FlatMod0) (fnIdx cur : Nat) (fns : List FlatFn0) :
    (wpSpecLowerFnsBytes m fnIdx cur fns).length = wpFnsBytesSpec fns := by
  induction fns generalizing fnIdx cur with
  | nil => rfl
  | cons fn rest ih =>
    simp only [wpSpecLowerFnsBytes, wpFnsBytesSpec, List.length_append,
      wpSpecLowerFnBytes_length, ih]

theorem wpSpecLowerModBytes_length (m : FlatMod0) :
    (wpSpecLowerModBytes m).length = wpTotalBytesSpec m := by
  simp only [wpSpecLowerModBytes, wpTotalBytesSpec, List.length_append,
    wpSpecEntryStubBytes_length, wpSpecLowerFnsBytes_length]

/-! ## 2. Leaf Primitives (`wp_emit_le` via `CoreVM.lqb0_store_le`, `wp_slot_disp_bytes`) -/

theorem wp_emit_le_wp (Γ : Env) (hStore : Γ.Has "lqb0_store_le" lqb0StoreLeSpec) :
    ∀ xs m Q X, wpEmitLeSpec xs m Q X → Func.wp Γ wp_emit_le_body xs m Q X := by
  rintro ⟨outPtr, pos, val, w, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hw8, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_le_body
  sym =>
    fsteps
    ftactic =>
      refine ⟨fun _ m' => Q (pos + w, ()) m', X, ?_,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      refine hStore (outPtr, pos, val, w, ()) m _ X
        ⟨outBs, R, Nat.le_of_lt hfit, hw8, hbounds, hm, ?_⟩
      intro bs' m' _ hst hm'
      have hbsEq : bs' = wpSpliceBytes outBs pos.toNat (wpU64LeBytes val.toNat w.toNat) := by
        apply bytesToNats_inj
        rw [hst, storeLE_bytesToNats_eq_wpSpliceBytes w.toNat outBs pos.toNat val.toNat hbounds]
      rw [hbsEq] at hm'
      exact hQ m' hm'

theorem wp_slot_disp_bytes_wp (Γ : Env) :
    ∀ xs m Q X, wpSlotDispBytesSpecFn xs m Q X →
      Func.wp Γ wp_slot_disp_bytes_body xs m Q X := by
  rintro ⟨r, ⟨⟩⟩ m Q X hQ
  unfold Func.wp wp_slot_disp_bytes_body
  sym =>
    fsteps
    · tactic =>
        have hid : (r &&& 255#64).toNat = r.toNat % 256 := by
          rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have h0 : r.toNat % 256 = 0 := by bv_omega
        simpa [wpSlotDispBytesSpecFn, wpSlotDispBytesSpec, h0] using hQ
    · tactic =>
        have hid : (r &&& 255#64).toNat = r.toNat % 256 := by
          rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have hne0 : r.toNat % 256 ≠ 0 := by bv_omega
        have hle15 : r.toNat % 256 ≤ 15 := by bv_omega
        simpa [wpSlotDispBytesSpecFn, wpSlotDispBytesSpec, hne0, hle15] using hQ
    · tactic =>
        have hid : (r &&& 255#64).toNat = r.toNat % 256 := by
          rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        have hne0 : r.toNat % 256 ≠ 0 := by bv_omega
        have hgt15 : ¬ r.toNat % 256 ≤ 15 := by bv_omega
        simpa [wpSlotDispBytesSpecFn, wpSlotDispBytesSpec, hne0, hgt15] using hQ

/-! ## 3. O(1) `wp_call_*` Call-Elimination Combinators -/

theorem wp_call_wp_emit_le {Γ : Env} (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos val : BitVec 64) (wNat : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos) (hval : a3.val = val)
    (hw : a4.val = BitVec.ofNat 64 wNat)
    (hfit : outBs.length < 2 ^ 64) (hw8 : wNat ≤ 8)
    (hbounds : pos.toNat + wNat ≤ outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos.toNat (wpU64LeBytes val.toNat wNat)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64 wNat, ())) m') :
    wp Γ Q X (.call "wp_emit_le" (as := [i64, i64, i64, i64]) (bs := [i64])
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

theorem wp_call_wp_slot_disp {Γ : Env}
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (wpSlotDispBytesSpec a1.val.toNat), ())) m) :
    wp Γ Q X (.call "wp_slot_disp_bytes" (as := [i64]) (bs := [i64]) (a1, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hDisp (a1.val, ()) m _ X hk

theorem wp_call_wp_emit_r15_op {Γ : Env} (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (opc reg3 slot : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hopc : a3.val = BitVec.ofNat 64 opc) (hreg : a4.val = BitVec.ofNat 64 reg3)
    (hslot : a5.val.toNat = slot)
    (hopcLt : opc < 2 ^ 64) (hregLt : reg3 < 2 ^ 64)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos.toNat + (wpSpecR15Op opc reg3 slot).length ≤ outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos.toNat (wpSpecR15Op opc reg3 slot)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64 (wpSpecR15Op opc reg3 slot).length, ())) m') :
    wp Γ Q X (.call "wp_emit_r15_op" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  have heq : wpSpecR15Op a3.val.toNat a4.val.toNat a5.val.toNat = wpSpecR15Op opc reg3 slot := by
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

theorem wp_call_wp_emit_rel32 {Γ : Env} (hRel : Γ.Has "wp_emit_rel32" wpEmitRel32Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (fromOff insLen toOff : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hfrom : a3.val.toNat = fromOff) (hins : a4.val.toNat = insLen) (hto : a5.val.toNat = toOff)
    (hfit : outBs.length < 2 ^ 64) (hbounds : pos.toNat + 4 ≤ outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos.toNat (wpSpecRel32 fromOff insLen toOff)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + 4#64, ())) m') :
    wp Γ Q X (.call "wp_emit_rel32" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hRel (a1.val, a2.val, a3.val, a4.val, a5.val, ()) m _ X ⟨outBs, R, hfit, ?_, ?_, ?_⟩
  · rw [hpos]; exact hbounds
  · rw [hptr]; exact hm
  · intro m' hm'
    rw [hptr, hpos, hfrom, hins, hto] at hm'
    rw [hpos]
    exact hk m' hm'

theorem wp_call_wp_emit_binop {Γ : Env} (hBin : Γ.Has "wp_emit_binop" wpEmitBinopSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (op dst src1 src2 : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hop : a3.val.toNat = op) (hdst : a4.val.toNat = dst)
    (hs1 : a5.val.toNat = src1) (hs2 : a6.val.toNat = src2)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos.toNat +
      (wpSpecBinOpBytes { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }).length ≤
        outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos.toNat
        (wpSpecBinOpBytes { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 })).At
          outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64
        (wpSpecBinOpBytes { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }).length,
        ())) m') :
    wp Γ Q X (.call "wp_emit_binop" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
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

theorem wp_call_wp_emit_call {Γ : Env} (hCall : Γ.Has "wp_emit_call" wpEmitCallSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop) (outPtr pos : BitVec 64)
    (dst src1 src2 callTgt : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos)
    (hdst : a3.val.toNat = dst) (hs1 : a4.val.toNat = src1)
    (hs2 : a5.val.toNat = src2) (htgt : a6.val.toNat = callTgt)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos.toNat +
      (wpSpecCallBytes pos.toNat
        { op := opCall, dst := dst, src1 := src1, src2 := src2, imm := 0 } callTgt).length ≤
        outBs.length)
    (hm : (Eq (outBs.At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos.toNat
        (wpSpecCallBytes pos.toNat
          { op := opCall, dst := dst, src1 := src1, src2 := src2, imm := 0 }
          callTgt)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos + BitVec.ofNat 64
        (wpSpecCallBytes pos.toNat
          { op := opCall, dst := dst, src1 := src1, src2 := src2, imm := 0 }
          callTgt).length, ())) m') :
    wp Γ Q X (.call "wp_emit_call" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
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

/-! ## 4. Base Emitter WP Proofs (`wp_emit_r15_op`, `wp_emit_rel32`) -/

private theorem wpU64LeBytes_r15_hdr (opc modBits reg3 : Nat) (hm : modBits < 3) :
    wpU64LeBytes
      (0x49 ||| ((opc % 256) <<< 8) ||| ((modBits * 64 + (reg3 % 8) * 8 + 7) <<< 16)) 3 =
      [UInt8.ofNat 0x49, UInt8.ofNat (opc % 256),
        UInt8.ofNat (modBits * 64 + (reg3 % 8) * 8 + 7)] := by
  have h1 : opc % 256 < 256 := Nat.mod_lt _ (by decide)
  have h2 : modBits * 64 + (reg3 % 8) * 8 + 7 < 256 := by
    have hr := Nat.mod_lt reg3 (by decide : 0 < 8); omega
  have ha : 0x49 ||| ((opc % 256) <<< 8) = 0x49 + 256 * (opc % 256) := by
    rw [Nat.or_comm, Nat.shiftLeft_eq, nat_shl_or_lt_wp (by decide : 0x49 < 2 ^ 8)]; omega
  have hb : (0x49 + 256 * (opc % 256)) ||| ((modBits * 64 + (reg3 % 8) * 8 + 7) <<< 16) =
      0x49 + 256 * (opc % 256) + 65536 * (modBits * 64 + (reg3 % 8) * 8 + 7) := by
    rw [Nat.or_comm, Nat.shiftLeft_eq,
      nat_shl_or_lt_wp (by omega : 0x49 + 256 * (opc % 256) < 2 ^ 16)]
    omega
  rw [ha, hb]
  rw [wpU64LeBytes,
    show (0x49 + 256 * (opc % 256) + 65536 * (modBits * 64 + (reg3 % 8) * 8 + 7)) % 256 =
      0x49 by omega,
    show (0x49 + 256 * (opc % 256) + 65536 * (modBits * 64 + (reg3 % 8) * 8 + 7)) / 256 =
      opc % 256 + 256 * (modBits * 64 + (reg3 % 8) * 8 + 7) by omega]
  rw [wpU64LeBytes,
    show (opc % 256 + 256 * (modBits * 64 + (reg3 % 8) * 8 + 7)) % 256 = opc % 256 by omega,
    show (opc % 256 + 256 * (modBits * 64 + (reg3 % 8) * 8 + 7)) / 256 =
      modBits * 64 + (reg3 % 8) * 8 + 7 by omega]
  rw [wpU64LeBytes, Nat.mod_eq_of_lt h2]
  rfl

private theorem wp_r15_hdr_toNat (modBits : Nat) (hm : modBits < 3) (opc reg3 : BitVec 64) :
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
    nat_shl_or_lt_wp (by decide : 7 < 2 ^ 3)
  have hb2 : (modBits * 2 ^ 6 ||| reg3.toNat % 8 * 2 ^ 3) ||| 7 =
      modBits * 64 + (reg3.toNat % 8) * 8 + 7 := by
    rw [Nat.or_assoc, hb1,
      nat_shl_or_lt_wp (by omega : (reg3.toNat % 8) * 8 + 7 < 2 ^ 6)]; omega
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

theorem wp_emit_r15_op_wp (Γ : Env) (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec) :
    ∀ xs m Q X, wpEmitR15OpSpec xs m Q X → Func.wp Γ wp_emit_r15_op_body xs m Q X := by
  rintro ⟨outPtr, pos, opc, reg3, slot, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_r15_op_body
  have hfitLe : outBs.length ≤ 2 ^ 64 := Nat.le_of_lt hfit
  have hidxNat : (slot &&& 255#64).toNat = slot.toNat % 256 := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hspecLen := wpSpecR15Op_length opc.toNat reg3.toNat slot.toNat
  sym =>
    fsteps
    · -- 1 <= idx <= 15
      ftactic =>
        have hne0 : slot.toNat % 256 ≠ 0 := by bv_omega
        have hle15 : slot.toNat % 256 ≤ 15 := by bv_omega
        have hlen4 : (wpSpecR15Op opc.toNat reg3.toNat slot.toNat).length = 4 := by
          rw [hspecLen]; simp [wpSlotDispBytesSpec, hne0, hle15]
        have hhdrEq := wp_r15_hdr_toNat 1 (by decide) opc reg3
        refine wp_call_wp_emit_le hEmit outBs R outPtr pos _ 3
          rfl rfl rfl rfl hfit (by decide) (by omega) hm ?_
        intro m1 hm1
        sym =>
          fsteps
          ftactic =>
            have hlenOut1 : ∀ v,
                (wpSpliceBytes outBs pos.toNat (wpU64LeBytes v 3)).length = outBs.length :=
              fun v => wpSpliceBytes_length (by rw [wpU64LeBytes_length]; omega)
            have hdisp : ((slot &&& 255#64) * 8#64).toNat = 8 * (slot.toNat % 256) := by
              bv_omega
            refine wp_call_wp_emit_le hEmit _ R outPtr (pos + 3#64) ((slot &&& 255#64) * 8#64) 1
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
                have hcomp := wpSpliceBytes_spliceBytes (outBs := outBs)
                  (bs1 := wpU64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((1 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3)
                  (bs2 := wpU64LeBytes ((slot &&& 255#64) * 8#64).toNat 1)
                  (pos := pos.toNat) (by simp only [wpU64LeBytes_length]; omega)
                rw [wpU64LeBytes_length] at hcomp
                have hpos3 : (pos + 3#64).toNat = pos.toNat + 3 := by bv_omega
                rw [← hpos3] at hcomp
                rw [hcomp] at hm2
                have hhdrEq' : ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((1 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat =
                    0x49 ||| ((opc.toNat % 256) <<< 8) |||
                      ((1 * 64 + (reg3.toNat % 8) * 8 + 7) <<< 16) := hhdrEq
                have hsp : wpSpecR15Op opc.toNat reg3.toNat slot.toNat =
                    wpU64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                      ((1 : BitVec 64) <<< (6 : Nat) |||
                        (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3 ++
                    wpU64LeBytes ((slot &&& 255#64) * 8#64).toNat 1 := by
                  rw [hhdrEq', wpU64LeBytes_r15_hdr _ _ _ (by decide), hdisp]
                  simp [wpSpecR15Op, hne0, hle15, wpU64LeBytes]
                rw [← hsp] at hm2
                have hres := hQ m2 hm2
                rw [hlen4, show (BitVec.ofNat 64 4 : BitVec 64) = 3#64 + 1#64 from rfl,
                  ← BitVec.add_assoc] at hres
                exact hres
    · -- idx > 15
      ftactic =>
        have hne0 : slot.toNat % 256 ≠ 0 := by bv_omega
        have hgt15 : ¬ slot.toNat % 256 ≤ 15 := by bv_omega
        have hlen7 : (wpSpecR15Op opc.toNat reg3.toNat slot.toNat).length = 7 := by
          rw [hspecLen]; simp [wpSlotDispBytesSpec, hne0, hgt15]
        have hhdrEq := wp_r15_hdr_toNat 2 (by decide) opc reg3
        refine wp_call_wp_emit_le hEmit outBs R outPtr pos _ 3
          rfl rfl rfl rfl hfit (by decide) (by omega) hm ?_
        intro m1 hm1
        sym =>
          fsteps
          ftactic =>
            have hlenOut1 : ∀ v,
                (wpSpliceBytes outBs pos.toNat (wpU64LeBytes v 3)).length = outBs.length :=
              fun v => wpSpliceBytes_length (by rw [wpU64LeBytes_length]; omega)
            have hdisp : ((slot &&& 255#64) * 8#64).toNat = 8 * (slot.toNat % 256) := by
              bv_omega
            refine wp_call_wp_emit_le hEmit _ R outPtr (pos + 3#64) ((slot &&& 255#64) * 8#64) 4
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
                have hcomp := wpSpliceBytes_spliceBytes (outBs := outBs)
                  (bs1 := wpU64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((2 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3)
                  (bs2 := wpU64LeBytes ((slot &&& 255#64) * 8#64).toNat 4)
                  (pos := pos.toNat) (by simp only [wpU64LeBytes_length]; omega)
                rw [wpU64LeBytes_length] at hcomp
                have hpos3 : (pos + 3#64).toNat = pos.toNat + 3 := by bv_omega
                rw [← hpos3] at hcomp
                rw [hcomp] at hm2
                have hhdrEq' : ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                    ((2 : BitVec 64) <<< (6 : Nat) |||
                      (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat =
                    0x49 ||| ((opc.toNat % 256) <<< 8) |||
                      ((2 * 64 + (reg3.toNat % 8) * 8 + 7) <<< 16) := hhdrEq
                have hsp : wpSpecR15Op opc.toNat reg3.toNat slot.toNat =
                    wpU64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                      ((2 : BitVec 64) <<< (6 : Nat) |||
                        (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3 ++
                    wpU64LeBytes ((slot &&& 255#64) * 8#64).toNat 4 := by
                  rw [hhdrEq', wpU64LeBytes_r15_hdr _ _ _ (by decide), hdisp]
                  simp [wpSpecR15Op, hne0, hgt15, wpU64LeBytes]
                rw [← hsp] at hm2
                have hres := hQ m2 hm2
                rw [hlen7, show (BitVec.ofNat 64 7 : BitVec 64) = 3#64 + 4#64 from rfl,
                  ← BitVec.add_assoc] at hres
                exact hres
    · -- idx == 0
      ftactic =>
        have h0 : slot.toNat % 256 = 0 := by bv_omega
        have hlen3 : (wpSpecR15Op opc.toNat reg3.toNat slot.toNat).length = 3 := by
          rw [hspecLen]; simp [wpSlotDispBytesSpec, h0]
        have hhdrEq := wp_r15_hdr_toNat 0 (by decide) opc reg3
        refine wp_call_wp_emit_le hEmit outBs R outPtr pos _ 3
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
            have hsp : wpSpecR15Op opc.toNat reg3.toNat slot.toNat =
                wpU64LeBytes ((73 : BitVec 64) ||| (opc &&& 255) <<< (8 : Nat) |||
                  ((0 : BitVec 64) <<< (6 : Nat) |||
                    (reg3 &&& 7) <<< (3 : Nat) ||| 7) <<< (16 : Nat)).toNat 3 := by
              rw [hhdrEq', wpU64LeBytes_r15_hdr _ _ _ (by decide)]
              simp [wpSpecR15Op, h0, wpU64LeBytes]
            rw [show ((0 : BitVec 64) <<< 6 ||| (reg3 &&& 7) <<< 3 ||| 7) =
                ((0 : BitVec 64) <<< (6 : Nat) ||| (reg3 &&& 7) <<< (3 : Nat) ||| 7) from rfl]
              at hm1
            change (Eq ((wpSpliceBytes outBs pos.toNat _).At outPtr) ⋆ R) m1 at hm1
            rw [← hsp] at hm1
            have hres := hQ m1 hm1
            rw [hlen3] at hres
            exact hres

theorem wp_emit_rel32_wp (Γ : Env) (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec) :
    ∀ xs m Q X, wpEmitRel32Spec xs m Q X → Func.wp Γ wp_emit_rel32_body xs m Q X := by
  rintro ⟨outPtr, pos, fromOff, insLen, toOff, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_rel32_body
  sym =>
    fsteps
    ftactic =>
      refine wp_call_wp_emit_le hEmit outBs R outPtr pos _ 4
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
      rw [hsub, wpU64LeBytes_mod_u32] at hm1
      exact hQ m1 hm1

/-! ## 5. Sequential Prefix-Chaining Call Combinators -/

theorem wp_call_wp_emit_le_chain {Γ : Env} (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs bs1 : List UInt8) (R : Mem 64 → Prop) (outPtr pos0 val : BitVec 64)
    (wNat curLen : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos0 + BitVec.ofNat 64 curLen)
    (hval : a3.val = val) (hw : a4.val = BitVec.ofNat 64 wNat)
    (hlen : bs1.length = curLen)
    (hfit : outBs.length < 2 ^ 64) (hw8 : wNat ≤ 8)
    (hbounds : pos0.toNat + curLen + wNat ≤ outBs.length)
    (hm : (Eq ((wpSpliceBytes outBs pos0.toNat bs1).At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos0.toNat (bs1 ++ wpU64LeBytes val.toNat wNat)).At outPtr) ⋆ R)
        m' →
      wp Γ Q X (k (pos0 + BitVec.ofNat 64 (curLen + wNat), ())) m') :
    wp Γ Q X (.call "wp_emit_le" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  have hposLt : pos0.toNat + curLen < 2 ^ 64 := by omega
  have hposEq : (pos0 + BitVec.ofNat 64 curLen).toNat = pos0.toNat + bs1.length := by
    rw [hlen]; bv_omega
  have hlenOut : (wpSpliceBytes outBs pos0.toNat bs1).length = outBs.length :=
    wpSpliceBytes_length (by rw [hlen]; omega)
  refine wp_call_wp_emit_le hEmit (wpSpliceBytes outBs pos0.toNat bs1) R outPtr
    (pos0 + BitVec.ofNat 64 curLen) val wNat hptr hpos hval hw
    (by rw [hlenOut]; exact hfit) hw8 (by rw [hlenOut, hposEq]; omega) hm ?_
  intro m' hm'
  rw [hposEq, wpSpliceBytes_spliceBytes (by rw [wpU64LeBytes_length, hlen]; omega)] at hm'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk m' hm'

theorem wp_call_wp_emit_r15_op_chain {Γ : Env}
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec)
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
    (hbounds : pos0.toNat + curLen + (wpSpecR15Op opc reg3 slot).length ≤ outBs.length)
    (hm : (Eq ((wpSpliceBytes outBs pos0.toNat bs1).At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos0.toNat (bs1 ++ wpSpecR15Op opc reg3 slot)).At outPtr) ⋆ R) m' →
      wp Γ Q X (k (pos0 + BitVec.ofNat 64 (curLen + (wpSpecR15Op opc reg3 slot).length), ())) m') :
    wp Γ Q X (.call "wp_emit_r15_op" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  have hposLt : pos0.toNat + curLen < 2 ^ 64 := by omega
  have hposEq : (pos0 + BitVec.ofNat 64 curLen).toNat = pos0.toNat + bs1.length := by
    rw [hlen]; bv_omega
  have hlenOut : (wpSpliceBytes outBs pos0.toNat bs1).length = outBs.length :=
    wpSpliceBytes_length (by rw [hlen]; omega)
  refine wp_call_wp_emit_r15_op hR15 (wpSpliceBytes outBs pos0.toNat bs1) R outPtr
    (pos0 + BitVec.ofNat 64 curLen) opc reg3 slot hptr hpos hopc hreg hslot hopcLt hregLt
    (by rw [hlenOut]; exact hfit) (by rw [hlenOut, hposEq]; omega) hm ?_
  intro m' hm'
  rw [hposEq, wpSpliceBytes_spliceBytes (by rw [hlen]; omega)] at hm'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk m' hm'

theorem wp_call_wp_emit_rel32_chain {Γ : Env}
    (hRel : Γ.Has "wp_emit_rel32" wpEmitRel32Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs bs1 : List UInt8) (R : Mem 64 → Prop) (outPtr pos0 : BitVec 64)
    (fromOff insLen toOff curLen : Nat)
    (hptr : a1.val = outPtr) (hpos : a2.val = pos0 + BitVec.ofNat 64 curLen)
    (hfrom : a3.val.toNat = fromOff) (hins : a4.val.toNat = insLen) (hto : a5.val.toNat = toOff)
    (hlen : bs1.length = curLen)
    (hfit : outBs.length < 2 ^ 64)
    (hbounds : pos0.toNat + curLen + 4 ≤ outBs.length)
    (hm : (Eq ((wpSpliceBytes outBs pos0.toNat bs1).At outPtr) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs pos0.toNat (bs1 ++ wpSpecRel32 fromOff insLen toOff)).At outPtr) ⋆
        R) m' →
      wp Γ Q X (k (pos0 + BitVec.ofNat 64 (curLen + 4), ())) m') :
    wp Γ Q X (.call "wp_emit_rel32" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m := by
  have hposLt : pos0.toNat + curLen < 2 ^ 64 := by omega
  have hposEq : (pos0 + BitVec.ofNat 64 curLen).toNat = pos0.toNat + bs1.length := by
    rw [hlen]; bv_omega
  have hlenOut : (wpSpliceBytes outBs pos0.toNat bs1).length = outBs.length :=
    wpSpliceBytes_length (by rw [hlen]; omega)
  refine wp_call_wp_emit_rel32 hRel (wpSpliceBytes outBs pos0.toNat bs1) R outPtr
    (pos0 + BitVec.ofNat 64 curLen) fromOff insLen toOff hptr hpos hfrom hins hto
    (by rw [hlenOut]; exact hfit) (by rw [hlenOut, hposEq]; omega) hm ?_
  intro m' hm'
  rw [hposEq, wpSpliceBytes_spliceBytes (by rw [wpSpecRel32_length, hlen]; omega)] at hm'
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk m' hm'

theorem wp_call_wp_binop_bytes {Γ : Env}
    (hBB : Γ.Has "wp_binop_bytes" wpBinopBytesSpecFn)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (wpBinOpBytesSpec
      { op := a1.val.toNat, dst := a2.val.toNat, src1 := a3.val.toNat,
        src2 := a4.val.toNat, imm := 0 }), ())) m) :
    wp Γ Q X (.call "wp_binop_bytes" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hBB (a1.val, a2.val, a3.val, a4.val, ()) m _ X hk

theorem wp_call_wp_instr_bytes {Γ : Env}
    (hIB : Γ.Has "wp_instr_bytes" wpInstrBytesSpecFn)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (wpInstrBytesSpec
      { op := a1.val.toNat, dst := a2.val.toNat, src1 := a3.val.toNat,
        src2 := a4.val.toNat, imm := 0 }), ())) m) :
    wp Γ Q X (.call "wp_instr_bytes" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hIB (a1.val, a2.val, a3.val, a4.val, ()) m _ X hk

/-! ## 6. Entry Stub, Fn Prologue, and Size Calculators (`wp`) -/

private theorem wpU64LeBytes_mod_bv (n w : Nat) (hw : w ≤ 8) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat w = wpU64LeBytes n w := by
  have hdvd : 2 ^ (8 * w) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [BitVec.toNat_ofNat, ← wpU64LeBytes_mod n w, ← wpU64LeBytes_mod (n % 2 ^ 64) w,
    Nat.mod_mod_of_dvd n hdvd]

private theorem wpU64LeBytes_bv1 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 1 = wpU64LeBytes n 1 :=
  wpU64LeBytes_mod_bv n 1 (by decide)
private theorem wpU64LeBytes_bv2 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 2 = wpU64LeBytes n 2 :=
  wpU64LeBytes_mod_bv n 2 (by decide)
private theorem wpU64LeBytes_bv3 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 3 = wpU64LeBytes n 3 :=
  wpU64LeBytes_mod_bv n 3 (by decide)
private theorem wpU64LeBytes_bv4 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 4 = wpU64LeBytes n 4 :=
  wpU64LeBytes_mod_bv n 4 (by decide)
private theorem wpU64LeBytes_bv5 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 5 = wpU64LeBytes n 5 :=
  wpU64LeBytes_mod_bv n 5 (by decide)
private theorem wpU64LeBytes_bv6 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 6 = wpU64LeBytes n 6 :=
  wpU64LeBytes_mod_bv n 6 (by decide)
private theorem wpU64LeBytes_bv7 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 7 = wpU64LeBytes n 7 :=
  wpU64LeBytes_mod_bv n 7 (by decide)
private theorem wpU64LeBytes_bv8 (n : Nat) :
    wpU64LeBytes (BitVec.ofNat 64 n).toNat 8 = wpU64LeBytes n 8 :=
  wpU64LeBytes_mod_bv n 8 (by decide)

theorem wp_emit_entry_stub_wp (Γ : Env) (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec) :
    ∀ xs m Q X, wpEmitEntryStubSpec xs m Q X → Func.wp Γ wp_emit_entry_stub_body xs m Q X := by
  rintro ⟨outPtr, outLen, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_entry_stub_body
  have hbounds137 : 137 ≤ outBs.length := hbounds
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [← wpSpliceBytes_nil outBs 0] at hm
  have hol : (outLen &&& (4294967295 : BitVec 64)).toNat = outLen.toNat % u32Mod := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  sym =>
    fsteps
    ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs [] R outPtr 0#64 0x8949D38948574153#64 8 0
        rfl rfl rfl rfl rfl hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm ?_; intro m1 hm1
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x48DA8948C7894DC9#64 8 8
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm1 ?_; intro m2 hm2
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x840F00F98348F189#64 8 16
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm2 ?_; intro m3 hm3
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x07B60F4800000017#64 8 24
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm3 ?_; intro m4 hm4
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x834801C783480288#64 8 32
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm4 ?_; intro m5 hm5
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0xDFE901E9834801C2#64 8 40
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm5 ?_; intro m6 hm6
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x2948C9894CFFFFFF#64 8 48
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm6 ?_; intro m7 hm7
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x834800000000B8F1#64 8 56
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm7 ?_; intro m8 hm8
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x0000000F840F00F9#64 8 64
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm8 ?_; intro m9 hm9
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x834801C283480288#64 8 72
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm9 ?_; intro m10 hm10
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x49FFFFFFE7E901E9#64 8 80
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm10 ?_; intro m11 hm11
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x89490000000007C7#64 8 88
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm11 ?_; intro m12 hm12
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x00B8107789490877#64 7 96
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm12 ?_; intro m13 hm13
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 _ 4 103
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm13 ?_; intro m14 hm14
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x49F0014818478949#64 8 107
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm14 ?_; intro m15 hm15
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x2948CA894C204789#64 8 115
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm15 ?_; intro m16 hm16
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0x0004E828578949C2#64 8 123
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm16 ?_; intro m17 hm17
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr 0#64 0xC35B5F410000#64 6 131
        rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide)
        (by rw [h0n]; exact Nat.le_trans (by decide) hbounds137) hm17 ?_; intro m18 hm18
      sym =>
        fsteps
        tactic =>
          dsimp only [Arg.val] at hm18
          simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv8, wpU64LeBytes_bv7,
            wpU64LeBytes_bv6, hol, h0n] at hm18
          unfold wpSpecEntryStubBytes u32Mod
          simp only [List.append_assoc]
          exact hm18

theorem wp_emit_fn_prologue_wp (Γ : Env)
    (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec) :
    ∀ xs m Q X, wpEmitFnPrologueSpec xs m Q X → Func.wp Γ wp_emit_fn_prologue_body xs m Q X := by
  rintro ⟨outPtr, pos, numArgs, numRegs, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_fn_prologue_body
  have hspLen : (wpSpecFnPrologueBytes numArgs.toNat numRegs.toNat).length =
      (wpSpecR15Op 0x8D 7 numArgs.toNat).length + 35 := by
    simp only [wpSpecFnPrologueBytes, List.length_append, wpU64LeBytes_length]
  rw [hspLen] at hbounds
  rw [← wpSpliceBytes_nil outBs pos.toNat] at hm
  have hdiff : ((numRegs - numArgs) &&& (4294967295 : BitVec 64)).toNat =
      (BitVec.ofNat 64 numRegs.toNat - BitVec.ofNat 64 numArgs.toNat).toNat % u32Mod := by
    rw [BitVec.toNat_and, show (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.ofNat_toNat, BitVec.ofNat_toNat]; rfl
  let d0 := (wpSpecR15Op 0x8D 7 numArgs.toNat).length
  sym =>
    fsteps
    ftactic =>
      refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8D 7 numArgs.toNat 0
        rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
        (by omega) hm ?_; intro m1 hm1
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xB9#64 1 d0
        rfl (by rw [Nat.zero_add]; rfl) rfl rfl (by simp [d0]) hfit (by decide) (by omega) hm1 ?_
      intro m2 hm2
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos _ 4 (d0 + 1)
        rfl rfl rfl rfl (by simp [d0, wpU64LeBytes_length]) hfit (by decide) (by omega) hm2 ?_
      intro m3 hm3
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x0014840F00F98348#64 8
        (d0 + 1 + 4) rfl rfl rfl rfl (by simp [d0, wpU64LeBytes_length]) hfit (by decide)
        (by omega) hm3 ?_
      intro m4 hm4
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x00000007C7480000#64 8
        (d0 + 1 + 4 + 8) rfl rfl rfl rfl (by simp [d0, wpU64LeBytes_length]) hfit (by decide)
        (by omega) hm4 ?_
      intro m5 hm5
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xE9834808C7834800#64 8
        (d0 + 1 + 4 + 8 + 8) rfl rfl rfl rfl (by simp [d0, wpU64LeBytes_length]) hfit (by decide)
        (by omega) hm5 ?_
      intro m6 hm6
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xFFFFFFE2E901#64 6
        (d0 + 1 + 4 + 8 + 8 + 8) rfl rfl rfl rfl (by simp [d0, wpU64LeBytes_length]) hfit
        (by decide) (by omega) hm6 ?_
      intro m7 hm7
      sym =>
        fsteps
        tactic =>
          dsimp only [Arg.val] at hm7
          simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv8, wpU64LeBytes_bv6,
            wpU64LeBytes_bv1, hdiff] at hm7
          have hlenEq : d0 + 1 + 4 + 8 + 8 + 8 + 6 =
              (wpSpecFnPrologueBytes numArgs.toNat numRegs.toNat).length := by omega
          rw [hlenEq]
          unfold wpSpecFnPrologueBytes u32Mod at hQ ⊢
          simp only [List.append_assoc] at hQ ⊢
          exact hQ m7 hm7

private theorem wpBinOpBytesSpec_cases (op dst src1 src2 : Nat) :
    wpBinOpBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
    (if op = 3 ∨ op = 4 ∨ (8 ≤ op ∧ op ≤ 13) then
       12 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 + wpSlotDispBytesSpec dst
     else if op = 5 then
       13 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 + wpSlotDispBytesSpec dst
     else if op = 6 then
       32 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 + wpSlotDispBytesSpec dst
     else if op = 7 then
       30 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 + wpSlotDispBytesSpec dst
     else if 14 ≤ op ∧ op ≤ 16 then
       19 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 + wpSlotDispBytesSpec dst
     else
       14 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 + wpSlotDispBytesSpec dst) := by
  unfold wpBinOpBytesSpec; dsimp only
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp <;> try omega

theorem wp_binop_bytes_wp (Γ : Env)
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn) :
    ∀ xs m Q X, wpBinopBytesSpecFn xs m Q X → Func.wp Γ wp_binop_bytes_body xs m Q X := by
  rintro ⟨op, dst, src1, src2, ⟨⟩⟩ m Q X hQ
  unfold Func.wp wp_binop_bytes_body
  have hs1 := wpSlotDispBytesSpec_le_4 src1.toNat
  have hs2 := wpSlotDispBytesSpec_le_4 src2.toNat
  have hsd := wpSlotDispBytesSpec_le_4 dst.toNat
  dsimp only [wpBinopBytesSpecFn] at hQ
  rw [wpBinOpBytesSpec_cases] at hQ
  sym =>
    fsteps
    ftactic =>
      refine wp_call_wp_slot_disp hDisp ?_
      sym => fsteps; ftactic =>
      refine wp_call_wp_slot_disp hDisp ?_
      sym => fsteps; ftactic =>
      refine wp_call_wp_slot_disp hDisp ?_
      sym =>
        fsteps
        all_goals
          tactic =>
            repeat (split at hQ <;> try (exfalso; bv_omega))
            refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
            apply BitVec.eq_of_toNat_eq
            bv_omega

private theorem ite_T {α} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

private theorem ite_F {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem wpInstrBytesSpec_cases (op dst src1 src2 : Nat) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
    (if op = 0 then 8 + wpSlotDispBytesSpec dst
     else if op = 1 then 20 + 2 * wpSlotDispBytesSpec dst
     else if op = 2 then 6 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst
     else if op ≤ 16 then
       wpBinOpBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }
     else if op = 17 then 13 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst
     else if op = 18 then 11 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst
     else if op = 19 then 12 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst
     else if op = 20 then 11 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2
     else if op = 21 then 11 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2
     else if op = 22 then 12 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2
     else if op = 23 then 5
     else if op = 24 then 13 + wpSlotDispBytesSpec src1
     else if op = 25 then 70 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst
     else if op = 26 then 4 + wpSlotDispBytesSpec src1
     else 0) := by
  by_cases h30 : op < 30
  · rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals
      first
      | (exfalso; omega)
      | (unfold wpInstrBytesSpec opKind opLoad8 opLoad32 opStore8 opStore32; simp <;> try omega)
  · obtain ⟨k, rfl⟩ : ∃ k, op = k + 30 := ⟨op - 30, by omega⟩
    have hsub : k + 30 - 23 = k + 7 := by omega
    have hkind : opKind (k + 30) = .bad := by
      unfold opKind
      simp [show ¬ k + 30 ≤ 2 by omega, show ¬ k + 30 ≤ 16 by omega,
        show ¬ k + 30 ≤ 19 by omega, show ¬ k + 30 ≤ 22 by omega, hsub]
    unfold wpInstrBytesSpec
    rw [hkind]; dsimp only
    repeat rw [ite_F (by omega)]

private theorem wpInstrBytesSpec_17 {op dst src1 src2 : Nat} (h : op = 17) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      13 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst := by
  subst h; simp [wpInstrBytesSpec, opKind, opLoad8]
private theorem wpInstrBytesSpec_18 {op dst src1 src2 : Nat} (h : op = 18) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      11 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst := by
  subst h; simp [wpInstrBytesSpec, opKind, opLoad8, opLoad32]
private theorem wpInstrBytesSpec_19 {op dst src1 src2 : Nat} (h : op = 19) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      12 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst := by
  subst h; simp [wpInstrBytesSpec, opKind, opLoad8, opLoad32]
private theorem wpInstrBytesSpec_20 {op dst src1 src2 : Nat} (h : op = 20) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      11 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 := by
  subst h; simp [wpInstrBytesSpec, opKind, opStore8]
private theorem wpInstrBytesSpec_21 {op dst src1 src2 : Nat} (h : op = 21) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      11 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 := by
  subst h; simp [wpInstrBytesSpec, opKind, opStore8, opStore32]
private theorem wpInstrBytesSpec_22 {op dst src1 src2 : Nat} (h : op = 22) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      12 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec src2 := by
  subst h; simp [wpInstrBytesSpec, opKind, opStore8, opStore32]
private theorem wpInstrBytesSpec_23 {op dst src1 src2 : Nat} (h : op = 23) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } = 5 := by
  subst h; rfl
private theorem wpInstrBytesSpec_24 {op dst src1 src2 : Nat} (h : op = 24) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      13 + wpSlotDispBytesSpec src1 := by subst h; rfl
private theorem wpInstrBytesSpec_25 {op dst src1 src2 : Nat} (h : op = 25) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      70 + wpSlotDispBytesSpec src1 + wpSlotDispBytesSpec dst := by subst h; rfl
private theorem wpInstrBytesSpec_26 {op dst src1 src2 : Nat} (h : op = 26) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } =
      4 + wpSlotDispBytesSpec src1 := by subst h; rfl
private theorem wpInstrBytesSpec_ge27 {op dst src1 src2 : Nat} (h : 27 ≤ op) :
    wpInstrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } = 0 := by
  rw [wpInstrBytesSpec_cases]
  repeat rw [ite_F (by omega)]

theorem wp_instr_bytes_wp (Γ : Env)
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn)
    (hBB : Γ.Has "wp_binop_bytes" wpBinopBytesSpecFn) :
    ∀ xs m Q X, wpInstrBytesSpecFn xs m Q X → Func.wp Γ wp_instr_bytes_body xs m Q X := by
  rintro ⟨op, dst, src1, src2, ⟨⟩⟩ m Q X hQ
  unfold Func.wp wp_instr_bytes_body
  have hs1 := wpSlotDispBytesSpec_le_4 src1.toNat
  have hs2 := wpSlotDispBytesSpec_le_4 src2.toNat
  have hsd := wpSlotDispBytesSpec_le_4 dst.toNat
  dsimp only [wpInstrBytesSpecFn] at hQ
  have hQ0 := hQ
  rw [wpInstrBytesSpec_cases] at hQ
  sym =>
    fsteps
    · -- op = 0
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [ite_T (by bv_omega)] at hQ
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 1
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [ite_F (by bv_omega), ite_T (by bv_omega)] at hQ
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 2
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [ite_F (by bv_omega), ite_F (by bv_omega), ite_T (by bv_omega)] at hQ
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- 3 <= op <= 16
      ftactic =>
        refine wp_call_wp_binop_bytes hBB ?_
        sym => fsteps; tactic =>
          rw [ite_F (by bv_omega), ite_F (by bv_omega), ite_F (by bv_omega),
            ite_T (by bv_omega)] at hQ
          exact hQ
    · -- op = 17
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_17 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 18
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_18 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 19
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_19 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 20
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_20 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 21
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_21 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 22
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_22 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 23
      tactic =>
        rw [wpInstrBytesSpec_23 (by bv_omega)] at hQ0
        refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
        apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 24
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_24 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 25
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_25 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op = 26
      ftactic =>
        refine wp_call_wp_slot_disp hDisp ?_
        sym => fsteps; tactic =>
          rw [wpInstrBytesSpec_26 (by bv_omega)] at hQ0
          refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
          apply BitVec.eq_of_toNat_eq; bv_omega
    · -- op >= 27
      tactic =>
        rw [wpInstrBytesSpec_ge27 (by bv_omega)] at hQ0
        refine (congrArg (fun x => Q (x, ()) m) ?_).mp hQ0
        apply BitVec.eq_of_toNat_eq; bv_omega

/-! ## 7. Call, BinOp, and Instruction Byte-Emission (`wp`) -/

theorem wp_emit_call_wp (Γ : Env)
    (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn)
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec)
    (hRel : Γ.Has "wp_emit_rel32" wpEmitRel32Spec) :
    ∀ xs m Q X, wpEmitCallSpec xs m Q X → Func.wp Γ wp_emit_call_body xs m Q X := by
  rintro ⟨outPtr, pos, dst, src1, src2, callTgt, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_call_body
  have hs1 := wpSlotDispBytesSpec_le_4 src1.toNat
  have hsd := wpSlotDispBytesSpec_le_4 dst.toNat
  let ins : Instr0 :=
    { op := opCall, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
  have hspLen : (wpSpecCallBytes pos.toNat ins callTgt.toNat).length =
      70 + wpSlotDispBytesSpec src1.toNat + wpSlotDispBytesSpec dst.toNat :=
    wpSpecCallBytes_length pos.toNat ins callTgt.toNat
  change pos.toNat + (wpSpecCallBytes pos.toNat ins callTgt.toNat).length ≤ outBs.length at hbounds
  rw [hspLen] at hbounds
  rw [← wpSpliceBytes_nil outBs pos.toNat] at hm
  have hs2Mod : (src2 &&& (255 : BitVec 64)).toNat = src2.toNat % 256 := by
    rw [BitVec.toNat_and, show (255 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  let d1 := wpSlotDispBytesSpec src1.toNat
  let dd := wpSlotDispBytesSpec dst.toNat
  have hr1Len : (wpSpecR15Op 0x8D 7 src1.toNat).length = 3 + d1 := wpSpecR15Op_length _ _ _
  have hr2Len : (wpSpecR15Op 0x89 0 dst.toNat).length = 3 + dd := wpSpecR15Op_length _ _ _
  sym =>
    fsteps
    ftactic =>
      refine wp_call_wp_slot_disp hDisp ?_
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8D 7 src1.toNat 0
        rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
        (by rw [hr1Len]; omega) hm ?_; intro m1 hm1
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x00000800B78D49#64 7 (3 + d1)
        rfl (by rw [Nat.zero_add, hr1Len]; rfl) rfl rfl (by simp [hr1Len]) hfit (by decide)
        (by omega) hm1 ?_; intro m2 hm2
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xB9#64 1 (3 + d1 + 7)
        rfl rfl rfl rfl (by simp [hr1Len, wpU64LeBytes_length]) hfit (by decide)
        (by omega) hm2 ?_; intro m3 hm3
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos (src2 &&& 255#64) 4
        (3 + d1 + 7 + 1) rfl rfl rfl rfl (by simp [hr1Len, wpU64LeBytes_length]) hfit (by decide)
        (by omega) hm3 ?_; intro m4 hm4
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x17840F00F98348#64 7
        (3 + d1 + 7 + 1 + 4) rfl rfl rfl rfl (by simp [hr1Len, wpU64LeBytes_length]) hfit
        (by decide) (by omega) hm4 ?_; intro m5 hm5
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x078B48000000#64 6
        (3 + d1 + 7 + 1 + 4 + 7) rfl rfl rfl rfl (by simp [hr1Len, wpU64LeBytes_length]) hfit
        (by decide) (by omega) hm5 ?_; intro m6 hm6
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x08C78348068948#64 7
        (3 + d1 + 7 + 1 + 4 + 7 + 6) rfl rfl rfl rfl (by simp [hr1Len, wpU64LeBytes_length]) hfit
        (by decide) (by omega) hm6 ?_; intro m7 hm7
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x01E9834808C68348#64 8
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7) rfl rfl rfl rfl
        (by simp [hr1Len, wpU64LeBytes_length]) hfit (by decide) (by omega) hm7 ?_; intro m8 hm8
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xFFFFFFDFE9#64 5
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8) rfl rfl rfl rfl
        (by simp [hr1Len, wpU64LeBytes_length]) hfit (by decide) (by omega) hm8 ?_; intro m9 hm9
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xE800000800C78149#64 8
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5) rfl rfl rfl rfl
        (by simp [hr1Len, wpU64LeBytes_length]) hfit (by decide) (by omega) hm9 ?_; intro m10 hm10
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 55 + d1) 5
        callTgt.toNat (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 8)
        rfl rfl (by
          dsimp only [Arg.val]
          rw [BitVec.toNat_add, BitVec.toNat_add, show (55 : BitVec 64).toNat = 55 from rfl,
            BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : pos.toNat + 55 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : wpSlotDispBytesSpec src1.toNat < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by omega : pos.toNat + 55 + d1 < 2 ^ 64))
        (by rfl) (by rfl)
        (by simp [hr1Len, wpU64LeBytes_length]) hfit (by omega) hm10 ?_; intro m11 hm11
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x00000800EF8149#64 7
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 8 + 4) rfl rfl rfl rfl
        (by simp [hr1Len, wpU64LeBytes_length, wpSpecRel32_length]) hfit (by decide) (by omega)
        hm11 ?_
      intro m12 hm12
      sym => fsteps; ftactic =>
      refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
        (3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 8 + 4 + 7)
        rfl rfl rfl rfl rfl (by simp [hr1Len, wpU64LeBytes_length, wpSpecRel32_length])
        (by decide) (by decide) hfit (by rw [hr2Len]; omega) hm12 ?_; intro m13 hm13
      dsimp only [wp, Arg.val]
      simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv8, wpU64LeBytes_bv7,
        wpU64LeBytes_bv6, wpU64LeBytes_bv5, wpU64LeBytes_bv1] at hm13
      rw [show (src2 &&& 255#64).toNat = src2.toNat % 256 from hs2Mod] at hm13
      have hlenEq : 3 + d1 + 7 + 1 + 4 + 7 + 6 + 7 + 8 + 5 + 8 + 4 + 7 +
          (wpSpecR15Op 0x89 0 dst.toNat).length =
          (wpSpecCallBytes pos.toNat ins callTgt.toNat).length := by rw [hr2Len, hspLen]; omega
      rw [hlenEq]
      unfold wpSpecCallBytes at hQ ⊢
      simp only [ins, List.append_assoc] at hQ ⊢
      exact hQ m13 hm13

private theorem wpSpecBinOpBytes_else (ins : Instr0) (h : ins.op < 3 ∨ 17 ≤ ins.op) :
    wpSpecBinOpBytes ins = wpSpecR15Op 0x8B 0 ins.src1 ++ wpSpecR15Op 0x8B 1 ins.src2 ++
      wpU64LeBytes 0xB8 5 ++ wpSpecR15Op 0x89 0 ins.dst := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  dsimp only at h ⊢
  unfold wpSpecBinOpBytes; dsimp only
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp <;> try omega

theorem wp_emit_binop_wp (Γ : Env)
    (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn)
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec) :
    ∀ xs m Q X, wpEmitBinopSpec xs m Q X → Func.wp Γ wp_emit_binop_body xs m Q X := by
  rintro ⟨outPtr, pos, op, dst, src1, src2, ⟨⟩⟩ m Q X ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_binop_body
  have hs1 := wpSlotDispBytesSpec_le_4 src1.toNat
  have hs2 := wpSlotDispBytesSpec_le_4 src2.toNat
  have hsd := wpSlotDispBytesSpec_le_4 dst.toNat
  let ins : Instr0 :=
    { op := op.toNat, dst := dst.toNat, src1 := src1.toNat, src2 := src2.toNat, imm := 0 }
  let d1 := wpSlotDispBytesSpec src1.toNat
  let d2 := wpSlotDispBytesSpec src2.toNat
  let dd := wpSlotDispBytesSpec dst.toNat
  have hspLen : (wpSpecBinOpBytes ins).length = wpBinOpBytesSpec ins := wpSpecBinOpBytes_length ins
  rw [wpBinOpBytesSpec_cases] at hspLen
  change pos.toNat + (wpSpecBinOpBytes ins).length ≤ outBs.length at hbounds
  rw [hspLen] at hbounds
  rw [← wpSpliceBytes_nil outBs pos.toNat] at hm
  have hr1Len : (wpSpecR15Op 0x8B 0 src1.toNat).length = 3 + d1 := wpSpecR15Op_length _ _ _
  have hr2Len : (wpSpecR15Op 0x8B 1 src2.toNat).length = 3 + d2 := wpSpecR15Op_length _ _ _
  have hr3Len : (wpSpecR15Op 0x89 0 dst.toNat).length = 3 + dd := wpSpecR15Op_length _ _ _
  have hr4Len : (wpSpecR15Op 0x89 2 dst.toNat).length = 3 + dd := wpSpecR15Op_length _ _ _
  sym =>
    fsteps
    · -- op == 6
      ftactic =>
        have hop6 : op.toNat = 6 := by bv_omega
        rw [ite_F (by omega), ite_F (by omega), ite_T (by omega)] at hbounds hspLen
        refine wp_call_wp_slot_disp hDisp ?_; sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 1 src2.toNat 0
          rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
          (by rw [hr2Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xB8#64 5 (3 + d2)
          rfl (by rw [Nat.zero_add, hr2Len]; rfl) rfl rfl (by simp [hr2Len]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x840F00F98348#64 6 (3 + d2 + 5)
          rfl rfl rfl rfl (by simp [hr2Len, wpU64LeBytes_length]) hfit (by decide)
          (by omega) hm2 ?_; intro m3 hm3
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos (11#64 + BitVec.ofNat 64 d1) 4
          (3 + d2 + 5 + 6) rfl rfl rfl rfl (by simp [hr2Len, wpU64LeBytes_length]) hfit
          (by decide) (by omega) hm3 ?_; intro m4 hm4
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x8B 0 src1.toNat
          (3 + d2 + 5 + 6 + 4) rfl rfl rfl rfl rfl (by simp [hr2Len, wpU64LeBytes_length])
          (by decide) (by decide) hfit (by rw [hr1Len]; omega) hm4 ?_; intro m5 hm5
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xBA#64 5
          (3 + d2 + 5 + 6 + 4 + (3 + d1)) rfl (by rw [hr1Len]; rfl) rfl rfl
          (by simp [hr2Len, wpU64LeBytes_length, hr1Len]; omega) hfit (by decide) (by omega) hm5 ?_
        intro m6 hm6
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xF1F748#64 3
          (3 + d2 + 5 + 6 + 4 + (3 + d1) + 5) rfl rfl rfl rfl
          (by simp [hr2Len, wpU64LeBytes_length, hr1Len]; omega) hfit (by decide) (by omega) hm6 ?_
        intro m7 hm7
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
          (3 + d2 + 5 + 6 + 4 + (3 + d1) + 5 + 3) rfl rfl rfl rfl rfl
          (by simp [hr2Len, wpU64LeBytes_length, hr1Len]; omega) (by decide) (by decide) hfit
          (by rw [hr3Len]; omega) hm7 ?_; intro m8 hm8
        dsimp only [wp, Arg.val]
        have h11 : (11#64 + BitVec.ofNat 64 d1).toNat = 11 + d1 := by
          rw [BitVec.toNat_add, show (11#64 : BitVec 64).toNat = 11 from rfl, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : d1 < 2 ^ 64)]
          exact Nat.mod_eq_of_lt (by omega : 11 + d1 < 2 ^ 64)
        simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv6, wpU64LeBytes_bv5,
          wpU64LeBytes_bv3, h11] at hm8
        have hlenEq : 3 + d2 + 5 + 6 + 4 + (3 + d1) + 5 + 3 +
            (wpSpecR15Op 0x89 0 dst.toNat).length =
            (wpSpecBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
        rw [hlenEq]
        unfold wpSpecBinOpBytes at hQ ⊢
        simp only [ins, hop6, List.append_assoc] at hQ ⊢
        exact hQ m8 hm8
    · -- op ≠ 6
      ftactic =>
        have hne6 : op.toNat ≠ 6 := by bv_omega
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 src1.toNat 0
          rfl (by simp) rfl rfl rfl rfl (by decide) (by decide) hfit
          (by rw [hr1Len]; repeat (split at hbounds <;> try omega)) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x8B 1 src2.toNat (3 + d1)
          rfl (by rw [Nat.zero_add, hr1Len]; rfl) rfl rfl rfl (by simp [hr1Len])
          (by decide) (by decide) hfit
          (by rw [hr2Len]; repeat (split at hbounds <;> try omega)) hm1 ?_; intro m2 hm2
        have hlen12 : (wpSpecR15Op 0x8B 0 src1.toNat ++ wpSpecR15Op 0x8B 1 src2.toNat).length =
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
                 refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x00F98348C28948#64
                   7 (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl
                   (by simp [hlen12]) hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                 sym => fsteps; ftactic =>
                 refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x00000008840F#64 6
                   (3 + d1 + (3 + d2) + 7) rfl rfl rfl rfl
                   (by simp [wpU64LeBytes_length]; omega) hfit (by decide) (by omega) hm3 ?_
                 intro m4 hm4
                 sym => fsteps; ftactic =>
                 refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xBA#64 5
                   (3 + d1 + (3 + d2) + 7 + 6) rfl rfl rfl rfl
                   (by simp [wpU64LeBytes_length]; omega) hfit (by decide) (by omega) hm4 ?_
                 intro m5 hm5
                 sym => fsteps; ftactic =>
                 refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xF1F748#64 3
                   (3 + d1 + (3 + d2) + 7 + 6 + 5) rfl rfl rfl rfl
                   (by simp [wpU64LeBytes_length]; omega) hfit (by decide) (by omega) hm5 ?_
                 intro m6 hm6
                 sym => fsteps; ftactic =>
                 refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 2 dst.toNat
                   (3 + d1 + (3 + d2) + 7 + 6 + 5 + 3) rfl rfl rfl rfl rfl
                   (by simp [wpU64LeBytes_length]; omega) (by decide) (by decide) hfit
                   (by rw [hr4Len]; omega) hm6 ?_; intro m7 hm7
                 dsimp only [wp, vals, Arg.val]
                 simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv7, wpU64LeBytes_bv6,
                   wpU64LeBytes_bv5, wpU64LeBytes_bv3] at hm7
                 have hlenEq : 3 + d1 + (3 + d2) + 7 + 6 + 5 + 3 +
                     (wpSpecR15Op 0x89 2 dst.toNat).length = (wpSpecBinOpBytes ins).length := by
                   rw [hr4Len, hspLen]; omega
                 rw [hlenEq]
                 unfold wpSpecBinOpBytes at hQ ⊢
                 simp only [ins, hop7, List.append_assoc] at hQ ⊢
                 exact hQ m7 hm7)
              | (-- setcc branches (14, 15, 16)
                 have h1416 : 14 ≤ op.toNat ∧ op.toNat ≤ 16 := by bv_omega
                 rw [ite_F (by omega), ite_F (by omega), ite_F (by omega),
                   ite_F (by omega), ite_T (by omega)] at hbounds hspLen
                 refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xC83948#64 3
                   (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                   hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                 sym => fsteps; ftactic =>
                 refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos _ 3
                   (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                   (by simp [List.length_append, hr1Len, hr2Len, wpU64LeBytes_length] <;> omega)
                   hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
                 sym => fsteps; ftactic =>
                 refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xC0B60F48#64 4
                   (3 + d1 + (3 + d2) + 3 + 3) rfl rfl rfl rfl
                   (by simp [List.length_append, hr1Len, hr2Len, wpU64LeBytes_length] <;> omega)
                   hfit (by decide) (by omega) hm4 ?_; intro m5 hm5
                 sym => fsteps; ftactic =>
                 refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                   (3 + d1 + (3 + d2) + 3 + 3 + 4) rfl rfl rfl rfl rfl
                   (by simp [List.length_append, hr1Len, hr2Len, wpU64LeBytes_length] <;> omega)
                   (by decide) (by decide) hfit
                   (by rw [hr3Len]; omega) hm5 ?_; intro m6 hm6
                 dsimp only [wp, vals, Arg.val]
                 simp only [List.nil_append, List.append_assoc, Arg.val, wpU64LeBytes_bv3,
                   wpU64LeBytes_bv4] at hm6
                 have hlenEq : 3 + d1 + (3 + d2) + 3 + 3 + 4 +
                     (wpSpecR15Op 0x89 0 dst.toNat).length = (wpSpecBinOpBytes ins).length := by
                   rw [hr3Len, hspLen]; omega
                 rw [hlenEq]
                 rcases (by bv_omega : op.toNat = 14 ∨ op.toNat = 15 ∨ op.toNat = 16) with
                     h | h | h
                 · first
                   | (exfalso; bv_omega)
                   | (unfold wpSpecBinOpBytes at hQ ⊢; simp only [ins, h, List.append_assoc] at hQ ⊢
                      exact hQ m6 hm6)
                 · first
                   | (exfalso; bv_omega)
                   | (unfold wpSpecBinOpBytes at hQ ⊢; simp only [ins, h, List.append_assoc] at hQ ⊢
                      exact hQ m6 hm6)
                 · first
                   | (exfalso; bv_omega)
                   | (unfold wpSpecBinOpBytes at hQ ⊢; simp only [ins, h, List.append_assoc] at hQ ⊢
                      exact hQ m6 hm6))
              | (-- single-imm + st branches: w = 3, 4, or 5
                 first
                 | (have hop38 : op.toNat = 3 ∨ op.toNat = 4 ∨ (8 ≤ op.toNat ∧ op.toNat ≤ 13) := by
                      bv_omega
                    rw [ite_T hop38] at hbounds hspLen
                    have hlenEq : 3 + d1 + (3 + d2) + 3 +
                        (wpSpecR15Op 0x89 0 dst.toNat).length =
                        (wpSpecBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
                    refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos _ 3
                      (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                      hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                    sym => fsteps; ftactic =>
                    refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                      (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl rfl
                      (by simp [List.length_append, hr1Len, hr2Len, wpU64LeBytes_length] <;> omega)
                      (by decide) (by decide) hfit
                      (by rw [hr3Len]; omega) hm3 ?_; intro m4 hm4
                    dsimp only [wp, vals, Arg.val]
                    simp only [List.nil_append, List.append_assoc, Arg.val] at hm4
                    rw [hlenEq]
                    rcases hop38 with h | h | h
                    · first
                      | (exfalso; bv_omega)
                      | (unfold wpSpecBinOpBytes at hQ ⊢
                         simp only [ins, h, List.append_assoc] at hQ ⊢
                         exact hQ m4 hm4)
                    · first
                      | (exfalso; bv_omega)
                      | (unfold wpSpecBinOpBytes at hQ ⊢
                         simp only [ins, h, List.append_assoc] at hQ ⊢
                         exact hQ m4 hm4)
                    · rcases (by omega : op.toNat = 8 ∨ op.toNat = 9 ∨ op.toNat = 10 ∨
                          op.toNat = 11 ∨ op.toNat = 12 ∨ op.toNat = 13) with
                          h | h | h | h | h | h <;>
                        first
                        | (exfalso; bv_omega)
                        | (unfold wpSpecBinOpBytes at hQ ⊢
                           simp only [ins, h, List.append_assoc] at hQ ⊢
                           exact hQ m4 hm4))
                 | (have hop5 : op.toNat = 5 := by bv_omega
                    rw [ite_F (by omega), ite_T hop5] at hbounds hspLen
                    have hlenEq : 3 + d1 + (3 + d2) + 4 +
                        (wpSpecR15Op 0x89 0 dst.toNat).length =
                        (wpSpecBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
                    refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos _ 4
                      (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                      hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                    sym => fsteps; ftactic =>
                    refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                      (3 + d1 + (3 + d2) + 4) rfl rfl rfl rfl rfl
                      (by simp [List.length_append, hr1Len, hr2Len, wpU64LeBytes_length] <;> omega)
                      (by decide) (by decide) hfit
                      (by rw [hr3Len]; omega) hm3 ?_; intro m4 hm4
                    dsimp only [wp, vals, Arg.val]
                    simp only [List.nil_append, List.append_assoc, Arg.val] at hm4
                    rw [hlenEq]
                    unfold wpSpecBinOpBytes at hQ ⊢
                    simp only [ins, hop5, List.append_assoc] at hQ ⊢
                    exact hQ m4 hm4)
                 | (have hloNat : op.toNat < 3 ∨ 17 ≤ op.toNat := by bv_omega
                    have hlo : ins.op < 3 ∨ 17 ≤ ins.op := hloNat
                    rw [ite_F (by omega), ite_F (by omega), ite_F (by omega),
                      ite_F (by omega), ite_F (by omega)] at hbounds hspLen
                    have hlenEq : 3 + d1 + (3 + d2) + 5 +
                        (wpSpecR15Op 0x89 0 dst.toNat).length =
                        (wpSpecBinOpBytes ins).length := by rw [hr3Len, hspLen]; omega
                    try dsimp only [Blocks.get, Member.here]
                    refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos _ 5
                      (3 + d1 + (3 + d2)) rfl (by rw [hr2Len]; rfl) rfl rfl (by simp [hlen12])
                      hfit (by decide) (by omega) hm2 ?_; intro m3 hm3
                    sym => fsteps; ftactic =>
                    refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 dst.toNat
                      (3 + d1 + (3 + d2) + 5) rfl rfl rfl rfl rfl
                      (by simp [List.length_append, hr1Len, hr2Len, wpU64LeBytes_length] <;> omega)
                      (by decide) (by decide) hfit
                      (by rw [hr3Len]; omega) hm3 ?_; intro m4 hm4
                    dsimp only [wp, vals, Arg.val]
                    simp only [List.nil_append, List.append_assoc, Arg.val] at hm4
                    rw [hlenEq]
                    have hse := wpSpecBinOpBytes_else ins hlo
                    simp only [ins, List.append_assoc] at hse
                    rw [hse] at hQ ⊢
                    exact hQ m4 hm4))

private theorem wp_bv64_shift_and255 (w : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    ((w >>> BitVec.ofNat 64 k) &&& 255#64).toNat = (Nat.shiftRight w.toNat k) % 256 := by
  rw [BitVec.toNat_and, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk,
    show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show Nat.shiftRight w.toNat k = w.toNat >>> k from rfl,
    Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 from rfl]

private theorem wp_bv64_ushift32 (w : BitVec 64) :
    (w >>> 32#64).toNat = (Nat.shiftRight w.toNat 32) % u32Mod := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (32#64 : BitVec 64).toNat = 32 from rfl,
    show Nat.shiftRight w.toNat 32 = w.toNat >>> 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ 32 < u32Mod := by unfold u32Mod; omega
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem wpSpecCallBytes_imm (cur op dst src1 src2 imm callTgt : Nat) :
    wpSpecCallBytes cur (Instr0.mk op dst src1 src2 imm) callTgt =
      wpSpecCallBytes cur (Instr0.mk opCall dst src1 src2 0) callTgt := rfl

private theorem wp_nat_ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))

private theorem wp_opKind_of_gt22 {op : Nat} (h : 22 < op) :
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
  simp only [wp_nat_ble_false (by omega : 2 < op), wp_nat_ble_false (by omega : 16 < op),
    wp_nat_ble_false (by omega : 19 < op), wp_nat_ble_false (by omega : 22 < op),
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem wpSpecInstrBytes_0 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 0) :
    wpSpecInstrBytes cur ins j c =
      wpU64LeBytes 0xB8 1 ++ wpU64LeBytes (ins.imm % u32Mod) 4 ++ wpSpecR15Op 0x89 0 ins.dst := by
  simp [wpSpecInstrBytes, opKind, h]
private theorem wpSpecInstrBytes_1 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 1) :
    wpSpecInstrBytes cur ins j c =
      wpSpecR15Op 0x8B 0 ins.dst ++ wpU64LeBytes 0xBAC089 3 ++
      wpU64LeBytes (ins.imm % u32Mod) 4 ++ wpU64LeBytes 0xD0094820E2C148 7 ++
      wpSpecR15Op 0x89 0 ins.dst := by
  simp [wpSpecInstrBytes, opKind, h]
private theorem wpSpecInstrBytes_2 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 2) :
    wpSpecInstrBytes cur ins j c = wpSpecR15Op 0x8B 0 ins.src1 ++ wpSpecR15Op 0x89 0 ins.dst := by
  simp [wpSpecInstrBytes, opKind, h]
private theorem wpSpecInstrBytes_binOp (cur : Nat) (ins : Instr0) (j c : Nat)
    (h1 : 2 < ins.op) (h2 : ins.op ≤ 16) :
    wpSpecInstrBytes cur ins j c = wpSpecBinOpBytes ins := by
  simp [wpSpecInstrBytes, opKind, wp_nat_ble_false h1, Nat.ble_eq.mpr h2]
private theorem wpSpecInstrBytes_load (cur : Nat) (ins : Instr0) (j c : Nat)
    (h1 : 16 < ins.op) (h2 : ins.op ≤ 19) :
    wpSpecInstrBytes cur ins j c =
      wpSpecR15Op 0x8B 0 ins.src1 ++ wpU64LeBytes 0xD80148 3 ++
      (if ins.op == opLoad8 then wpU64LeBytes 0x00B60F48 4
       else if ins.op == opLoad32 then wpU64LeBytes 0x008B 2 else wpU64LeBytes 0x008B48 3) ++
      wpSpecR15Op 0x89 0 ins.dst := by
  simp [wpSpecInstrBytes, opKind, wp_nat_ble_false (by omega : 2 < ins.op),
    wp_nat_ble_false h1, Nat.ble_eq.mpr h2]
private theorem wpSpecInstrBytes_store (cur : Nat) (ins : Instr0) (j c : Nat)
    (h1 : 19 < ins.op) (h2 : ins.op ≤ 22) :
    wpSpecInstrBytes cur ins j c =
      wpSpecR15Op 0x8B 0 ins.src1 ++ wpSpecR15Op 0x8B 1 ins.src2 ++ wpU64LeBytes 0xD80148 3 ++
      (if ins.op == opStore8 then wpU64LeBytes 0x0888 2
       else if ins.op == opStore32 then wpU64LeBytes 0x0889 2 else wpU64LeBytes 0x088948 3) := by
  simp [wpSpecInstrBytes, opKind, wp_nat_ble_false (by omega : 2 < ins.op),
    wp_nat_ble_false (by omega : 16 < ins.op), wp_nat_ble_false h1, Nat.ble_eq.mpr h2]
private theorem wpSpecInstrBytes_23 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 23) :
    wpSpecInstrBytes cur ins j c = wpU64LeBytes 0xE9 1 ++ wpSpecRel32 cur 5 j := by
  rw [wpSpecInstrBytes, wp_opKind_of_gt22 (by omega), h]; rfl
private theorem wpSpecInstrBytes_24 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 24) :
    wpSpecInstrBytes cur ins j c =
      wpSpecR15Op 0x8B 0 ins.src1 ++ wpU64LeBytes 0x850F00F88348 6 ++
      wpSpecRel32 (cur + 7 + wpSlotDispBytesSpec ins.src1) 6 j := by
  rw [wpSpecInstrBytes, wp_opKind_of_gt22 (by omega), h]; rfl
private theorem wpSpecInstrBytes_25 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 25) :
    wpSpecInstrBytes cur ins j c = wpSpecCallBytes cur ins c := by
  rw [wpSpecInstrBytes, wp_opKind_of_gt22 (by omega), h]; rfl
private theorem wpSpecInstrBytes_26 (cur : Nat) (ins : Instr0) (j c : Nat) (h : ins.op = 26) :
    wpSpecInstrBytes cur ins j c = wpSpecR15Op 0x8B 0 ins.src1 ++ wpU64LeBytes 0xC3 1 := by
  rw [wpSpecInstrBytes, wp_opKind_of_gt22 (by omega), h]; rfl
private theorem wpSpecInstrBytes_ge27 (cur : Nat) (ins : Instr0) (j c : Nat) (h : 27 ≤ ins.op) :
    wpSpecInstrBytes cur ins j c = [] := by
  rw [wpSpecInstrBytes, wp_opKind_of_gt22 (by omega)]
  rcases (by omega : ins.op = 27 ∨ ins.op = 28 ∨ ins.op = 29 ∨ 30 ≤ ins.op) with
    h27 | h28 | h29 | h30
  · simp [h27]
  · simp [h28]
  · simp [h29]
  · obtain ⟨k, hk⟩ : ∃ k, ins.op - 23 = k + 7 := ⟨ins.op - 30, by omega⟩
    simp [hk]

private theorem wp_emit_instr_0_to_16_wp (Γ : Env)
    (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec)
    (hBin : Γ.Has "wp_emit_binop" wpEmitBinopSpec) :
    ∀ outPtr pos w jmpTgt callTgt m Q X,
      (w &&& 255#64).toNat ≤ 16 →
      wpEmitInstrSpec (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X →
      Func.wp Γ wp_emit_instr_body (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X := by
  intro outPtr pos w jmpTgt callTgt m Q X hle16 ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_instr_body
  let ins := decodeInstr0 w.toNat
  have hopNat : (w &&& 255#64).toNat = ins.op := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hdstNat : ((w >>> 8#64) &&& 255#64).toNat = ins.dst := wp_bv64_shift_and255 w (by decide)
  have hs1Nat : ((w >>> 16#64) &&& 255#64).toNat = ins.src1 := wp_bv64_shift_and255 w (by decide)
  have hs2Nat : ((w >>> 24#64) &&& 255#64).toNat = ins.src2 := wp_bv64_shift_and255 w (by decide)
  have himmNat : (w >>> 32#64).toNat = ins.imm % u32Mod := by
    have hlt : ins.imm < u32Mod := by dsimp only [ins, decodeInstr0]; exact Nat.mod_lt _ (by decide)
    rw [wp_bv64_ushift32, Nat.mod_eq_of_lt hlt]; rfl
  let d1 := wpSlotDispBytesSpec ins.src1
  let dd := wpSlotDispBytesSpec ins.dst
  have hs1 := wpSlotDispBytesSpec_le_4 ins.src1
  have hsd := wpSlotDispBytesSpec_le_4 ins.dst
  have hspLen := wpSpecInstrBytes_length pos.toNat ins jmpTgt.toNat callTgt.toNat
  change pos.toNat + (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length ≤
    outBs.length at hbounds
  rw [hspLen] at hbounds
  have hinsLen :
      wpInstrBytesSpec ins = wpInstrBytesSpec (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) :=
    rfl
  rw [hinsLen] at hbounds hspLen
  rw [show decodeInstr0 w.toNat = ins from rfl] at hQ
  have hrS1Len : (wpSpecR15Op 0x8B 0 ins.src1).length = 3 + d1 := wpSpecR15Op_length _ _ _
  have hrDstR : (wpSpecR15Op 0x8B 0 ins.dst).length = 3 + dd := wpSpecR15Op_length _ _ _
  have hrDstW : (wpSpecR15Op 0x89 0 ins.dst).length = 3 + dd := wpSpecR15Op_length _ _ _
  rw [← wpSpliceBytes_nil outBs pos.toNat] at hm
  sym =>
    fsteps
    · ftactic =>
        have hop : ins.op = 0 := by rw [← hopNat]; bv_omega
        rw [wpInstrBytesSpec_cases, ite_T hop] at hbounds
        refine wp_call_wp_emit_le_chain hEmit outBs [] R outPtr pos 0xB8#64 1 0
          rfl (by simp) rfl rfl (by simp) hfit (by decide) (by omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos (w >>> 32#64) 4 1
          rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by decide) (by omega) hm1 ?_
        intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst (1 + 4)
          rfl rfl rfl rfl hdstNat (by simp [wpU64LeBytes_length]) (by decide) (by decide) hfit
          (by rw [hrDstW]; omega) hm2 ?_; intro m3 hm3
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv1, himmNat] at hm3
        have hlenEq : 1 + 4 + (wpSpecR15Op 0x89 0 ins.dst).length =
            (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, hrDstW, wpInstrBytesSpec_cases, ite_T hop]; omega
        rw [hlenEq]
        rw [wpSpecInstrBytes_0 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        simp only [List.append_assoc] at hQ ⊢; exact hQ m3 hm3
    · ftactic =>
        have hop : ins.op = 1 := by rw [← hopNat]; bv_omega
        rw [wpInstrBytesSpec_cases, ite_F (by omega), ite_T hop] at hbounds
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.dst 0
          rfl (by simp) rfl rfl hdstNat (by simp) (by decide) (by decide) hfit
          (by rw [hrDstR]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xBAC089#64 3 (3 + dd)
          rfl (by rw [Nat.zero_add, hrDstR]; rfl) rfl rfl (by simp [hrDstR]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos (w >>> 32#64) 4 (3 + dd + 3)
          rfl rfl rfl rfl (by simp [hrDstR, wpU64LeBytes_length]) hfit (by decide) (by omega) hm2 ?_
        intro m3 hm3
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xD0094820E2C148#64 7
          (3 + dd + 3 + 4) rfl rfl rfl rfl (by simp [hrDstR, wpU64LeBytes_length]) hfit (by decide)
          (by omega) hm3 ?_; intro m4 hm4
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
          (3 + dd + 3 + 4 + 7) rfl rfl rfl rfl hdstNat (by simp [hrDstR, wpU64LeBytes_length])
          (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm4 ?_; intro m5 hm5
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv7, wpU64LeBytes_bv3,
          himmNat] at hm5
        have hlenEq : 3 + dd + 3 + 4 + 7 + (wpSpecR15Op 0x89 0 ins.dst).length =
            (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, hrDstW, wpInstrBytesSpec_cases, ite_F (by omega), ite_T hop]; omega
        rw [hlenEq]
        rw [wpSpecInstrBytes_1 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        simp only [List.append_assoc] at hQ ⊢; exact hQ m5 hm5
    · ftactic =>
        have hop : ins.op = 2 := by rw [← hopNat]; bv_omega
        rw [wpInstrBytesSpec_cases, ite_F (by omega), ite_F (by omega), ite_T hop] at hbounds
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl hdstNat (by simp [hrS1Len])
          (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append] at hm2
        have hlenEq : 3 + d1 + (wpSpecR15Op 0x89 0 ins.dst).length =
            (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, hrDstW, wpInstrBytesSpec_cases, ite_F (by omega), ite_F (by omega),
            ite_T hop]; omega
        rw [hlenEq]
        rw [wpSpecInstrBytes_2 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        exact hQ m2 hm2
    · ftactic =>
        have hlo : 3 ≤ ins.op := by rw [← hopNat]; bv_omega
        have hhi : ins.op ≤ 16 := by rw [← hopNat]; bv_omega
        rw [wpSpliceBytes_nil] at hm
        have hspBin : wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat =
            wpSpecBinOpBytes (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) := by
          rw [wpSpecInstrBytes_binOp pos.toNat ins jmpTgt.toNat callTgt.toNat (by omega) hhi]
          rfl
        refine wp_call_wp_emit_binop hBin outBs R outPtr pos ins.op ins.dst ins.src1 ins.src2
          rfl rfl hopNat hdstNat hs1Nat hs2Nat hfit ?_ hm ?_
        · rw [← hspBin, hspLen]; exact hbounds
        · intro m1 hm1
          dsimp only [wp, vals, Arg.val]
          rw [← hspBin] at hm1 ⊢; exact hQ m1 hm1
    all_goals ftactic => exfalso; bv_omega

private theorem wpInstrBytesSpec_load_bounds (op dst src1 src2 : Nat)
    (h1 : 17 ≤ op) (h2 : op ≤ 19) :
    3 + wpSlotDispBytesSpec src1 + 3 ≤
      wpInstrBytesSpec (Instr0.mk op dst src1 src2 0) := by
  rcases (by omega : op = 17 ∨ op = 18 ∨ op = 19) with h | h | h
  · rw [wpInstrBytesSpec_17 h]; omega
  · rw [wpInstrBytesSpec_18 h]; omega
  · rw [wpInstrBytesSpec_19 h]; omega

private theorem wpInstrBytesSpec_store_bounds (op dst src1 src2 : Nat)
    (h1 : 20 ≤ op) (h2 : op ≤ 22) :
    3 + wpSlotDispBytesSpec src1 + (3 + wpSlotDispBytesSpec src2) + 3 ≤
      wpInstrBytesSpec (Instr0.mk op dst src1 src2 0) := by
  rcases (by omega : op = 20 ∨ op = 21 ∨ op = 22) with h | h | h
  · rw [wpInstrBytesSpec_20 h]; omega
  · rw [wpInstrBytesSpec_21 h]; omega
  · rw [wpInstrBytesSpec_22 h]; omega

private theorem wp_bv64_pos_add_disp (pos w : BitVec 64) (k s : Nat) (hk : k < 2 ^ 64)
    (hs1 : ((w >>> 16#64) &&& 255#64).toNat = s)
    (hfit : pos.toNat + k + wpSlotDispBytesSpec s < 2 ^ 64) :
    (pos + BitVec.ofNat 64 k +
      BitVec.ofNat 64 (wpSlotDispBytesSpec (w >>> (16 : BitVec 64) &&& 255).toNat)).toNat =
      pos.toNat + k + wpSlotDispBytesSpec s := by
  have hd : wpSlotDispBytesSpec s < 2 ^ 64 := by have := wpSlotDispBytesSpec_le_4 s; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    show (w >>> (16 : BitVec 64) &&& 255).toNat = s from hs1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : pos.toNat + k < 2 ^ 64), Nat.mod_eq_of_lt hd]
  exact Nat.mod_eq_of_lt hfit

private theorem wp_emit_instr_17_to_22_wp (Γ : Env)
    (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec) :
    ∀ outPtr pos w jmpTgt callTgt m Q X,
      17 ≤ (w &&& 255#64).toNat → (w &&& 255#64).toNat ≤ 22 →
      wpEmitInstrSpec (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X →
      Func.wp Γ wp_emit_instr_body (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X := by
  intro outPtr pos w jmpTgt callTgt m Q X hge17 hle22 ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_instr_body
  let ins := decodeInstr0 w.toNat
  have hopNat : (w &&& 255#64).toNat = ins.op := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hdstNat : ((w >>> 8#64) &&& 255#64).toNat = ins.dst := wp_bv64_shift_and255 w (by decide)
  have hs1Nat : ((w >>> 16#64) &&& 255#64).toNat = ins.src1 := wp_bv64_shift_and255 w (by decide)
  have hs2Nat : ((w >>> 24#64) &&& 255#64).toNat = ins.src2 := wp_bv64_shift_and255 w (by decide)
  let d1 := wpSlotDispBytesSpec ins.src1
  let d2 := wpSlotDispBytesSpec ins.src2
  let dd := wpSlotDispBytesSpec ins.dst
  have hs1 := wpSlotDispBytesSpec_le_4 ins.src1
  have hs2 := wpSlotDispBytesSpec_le_4 ins.src2
  have hsd := wpSlotDispBytesSpec_le_4 ins.dst
  have hspLen := wpSpecInstrBytes_length pos.toNat ins jmpTgt.toNat callTgt.toNat
  change pos.toNat + (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length ≤
    outBs.length at hbounds
  rw [hspLen] at hbounds
  have hinsLen :
      wpInstrBytesSpec ins = wpInstrBytesSpec (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) :=
    rfl
  rw [hinsLen] at hbounds hspLen
  rw [show decodeInstr0 w.toNat = ins from rfl] at hQ
  have hrS1Len : (wpSpecR15Op 0x8B 0 ins.src1).length = 3 + d1 := wpSpecR15Op_length _ _ _
  have hrS2Len : (wpSpecR15Op 0x8B 1 ins.src2).length = 3 + d2 := wpSpecR15Op_length _ _ _
  have hrDstW : (wpSpecR15Op 0x89 0 ins.dst).length = 3 + dd := wpSpecR15Op_length _ _ _
  rw [← wpSpliceBytes_nil outBs pos.toNat] at hm
  sym =>
    fsteps
    · ftactic =>
        have hlo : 17 ≤ ins.op := by rw [← hopNat]; bv_omega
        have hhi : ins.op ≤ 19 := by rw [← hopNat]; bv_omega
        have hbd := wpInstrBytesSpec_load_bounds ins.op ins.dst ins.src1 ins.src2 hlo hhi
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_
        intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xD80148#64 3 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl (by simp [hrS1Len]) hfit (by decide)
          (by omega) hm1 ?_
        intro m2 hm2
        sym =>
          fsteps
          · ftactic =>
              have hop : ins.op = 17 := by rw [← hopNat]; bv_omega
              rw [wpInstrBytesSpec_17 hop] at hbounds
              refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x00B60F48#64 4
                (3 + d1 + 3) rfl rfl rfl rfl (by simp [hrS1Len, wpU64LeBytes_length]) hfit
                (by decide) (by omega) hm2 ?_; intro m3 hm3
              sym => fsteps; ftactic =>
              refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
                (3 + d1 + 3 + 4) rfl rfl rfl rfl hdstNat (by simp [hrS1Len, wpU64LeBytes_length])
                (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv4, wpU64LeBytes_bv3]
                at hm4
              have hlenEq : 3 + d1 + 3 + 4 + (wpSpecR15Op 0x89 0 ins.dst).length =
                  (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, hrDstW, wpInstrBytesSpec_17 hop]; omega
              rw [hlenEq]
              rw [wpSpecInstrBytes_load pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opLoad8, BEq.refl, ↓reduceIte, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 18 := by rw [← hopNat]; bv_omega
              rw [wpInstrBytesSpec_18 hop] at hbounds
              refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x008B#64 2
                (3 + d1 + 3) rfl rfl rfl rfl (by simp [hrS1Len, wpU64LeBytes_length]) hfit
                (by decide) (by omega) hm2 ?_; intro m3 hm3
              sym => fsteps; ftactic =>
              refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
                (3 + d1 + 3 + 2) rfl rfl rfl rfl hdstNat (by simp [hrS1Len, wpU64LeBytes_length])
                (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv3, wpU64LeBytes_bv2]
                at hm4
              have hlenEq : 3 + d1 + 3 + 2 + (wpSpecR15Op 0x89 0 ins.dst).length =
                  (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, hrDstW, wpInstrBytesSpec_18 hop]; omega
              rw [hlenEq]
              rw [wpSpecInstrBytes_load pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opLoad8, opLoad32, beq_self_eq_true, ↓reduceIte, List.append_assoc]
                at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 19 := by rw [← hopNat]; bv_omega
              rw [wpInstrBytesSpec_19 hop] at hbounds
              refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x008B48#64 3
                (3 + d1 + 3) rfl rfl rfl rfl (by simp [hrS1Len, wpU64LeBytes_length]) hfit
                (by decide) (by omega) hm2 ?_; intro m3 hm3
              sym => fsteps; ftactic =>
              refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x89 0 ins.dst
                (3 + d1 + 3 + 3) rfl rfl rfl rfl hdstNat (by simp [hrS1Len, wpU64LeBytes_length])
                (by decide) (by decide) hfit (by rw [hrDstW]; omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv3] at hm4
              have hlenEq : 3 + d1 + 3 + 3 + (wpSpecR15Op 0x89 0 ins.dst).length =
                  (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, hrDstW, wpInstrBytesSpec_19 hop]; omega
              rw [hlenEq]
              rw [wpSpecInstrBytes_load pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opLoad8, opLoad32, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
    · ftactic =>
        have hlo : 20 ≤ ins.op := by rw [← hopNat]; bv_omega
        have hhi : ins.op ≤ 22 := by rw [← hopNat]; bv_omega
        have hbd := wpInstrBytesSpec_store_bounds ins.op ins.dst ins.src1 ins.src2 hlo hhi
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_
        intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs _ R outPtr pos 0x8B 1 ins.src2 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl hs2Nat (by simp [hrS1Len])
          (by decide) (by decide) hfit (by rw [hrS2Len]; omega) hm1 ?_
        intro m2 hm2
        have hlen12 : (wpSpecR15Op 0x8B 0 ins.src1 ++ wpSpecR15Op 0x8B 1 ins.src2).length =
            3 + d1 + (3 + d2) := by rw [List.length_append, hrS1Len, hrS2Len]
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xD80148#64 3
          (3 + d1 + (3 + d2)) rfl (by rw [hrS2Len]; rfl) rfl rfl (by simp [hlen12]) hfit
          (by decide) (by omega) hm2 ?_
        intro m3 hm3
        sym =>
          fsteps
          · ftactic =>
              have hop : ins.op = 20 := by rw [← hopNat]; bv_omega
              rw [wpInstrBytesSpec_20 hop] at hbounds
              refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x0888#64 2
                (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                (by simp [List.length_append, hrS1Len, hrS2Len, wpU64LeBytes_length] <;> omega)
                hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv3, wpU64LeBytes_bv2]
                at hm4
              have hlenEq : 3 + d1 + (3 + d2) + 3 + 2 =
                  (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, wpInstrBytesSpec_20 hop]; omega
              rw [hlenEq]
              rw [wpSpecInstrBytes_store pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opStore8, BEq.refl, ↓reduceIte, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 21 := by rw [← hopNat]; bv_omega
              rw [wpInstrBytesSpec_21 hop] at hbounds
              refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x0889#64 2
                (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                (by simp [List.length_append, hrS1Len, hrS2Len, wpU64LeBytes_length] <;> omega)
                hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv3, wpU64LeBytes_bv2]
                at hm4
              have hlenEq : 3 + d1 + (3 + d2) + 3 + 2 =
                  (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, wpInstrBytesSpec_21 hop]; omega
              rw [hlenEq]
              rw [wpSpecInstrBytes_store pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opStore8, opStore32, beq_self_eq_true, ↓reduceIte, List.append_assoc]
                at hQ ⊢
              exact hQ m4 hm4
          · ftactic =>
              have hop : ins.op = 22 := by rw [← hopNat]; bv_omega
              rw [wpInstrBytesSpec_22 hop] at hbounds
              refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x088948#64 3
                (3 + d1 + (3 + d2) + 3) rfl rfl rfl rfl
                (by simp [List.length_append, hrS1Len, hrS2Len, wpU64LeBytes_length] <;> omega)
                hfit (by decide) (by omega) hm3 ?_; intro m4 hm4
              dsimp only [wp, vals, Arg.val]
              simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv3] at hm4
              have hlenEq : 3 + d1 + (3 + d2) + 3 + 3 =
                  (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
                rw [hspLen, wpInstrBytesSpec_22 hop]; omega
              rw [hlenEq]
              rw [wpSpecInstrBytes_store pos.toNat ins jmpTgt.toNat callTgt.toNat
                (by omega) hhi] at hQ ⊢
              simp only [hop, opStore8, opStore32, List.append_assoc] at hQ ⊢
              exact hQ m4 hm4
    all_goals ftactic => exfalso; bv_omega

private theorem wp_emit_instr_23_to_29_wp (Γ : Env)
    (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn)
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec)
    (hRel : Γ.Has "wp_emit_rel32" wpEmitRel32Spec)
    (hCall : Γ.Has "wp_emit_call" wpEmitCallSpec) :
    ∀ outPtr pos w jmpTgt callTgt m Q X,
      23 ≤ (w &&& 255#64).toNat →
      wpEmitInstrSpec (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X →
      Func.wp Γ wp_emit_instr_body (outPtr, pos, w, jmpTgt, callTgt, ()) m Q X := by
  intro outPtr pos w jmpTgt callTgt m Q X hge23 ⟨outBs, R, hfit, hbounds, hm, hQ⟩
  unfold Func.wp wp_emit_instr_body
  let ins := decodeInstr0 w.toNat
  have hopNat : (w &&& 255#64).toNat = ins.op := by
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; rfl
  have hdstNat : ((w >>> 8#64) &&& 255#64).toNat = ins.dst := wp_bv64_shift_and255 w (by decide)
  have hs1Nat : ((w >>> 16#64) &&& 255#64).toNat = ins.src1 := wp_bv64_shift_and255 w (by decide)
  have hs2Nat : ((w >>> 24#64) &&& 255#64).toNat = ins.src2 := wp_bv64_shift_and255 w (by decide)
  let d1 := wpSlotDispBytesSpec ins.src1
  have hs1 := wpSlotDispBytesSpec_le_4 ins.src1
  have hspLen := wpSpecInstrBytes_length pos.toNat ins jmpTgt.toNat callTgt.toNat
  change pos.toNat + (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length ≤
    outBs.length at hbounds
  rw [hspLen] at hbounds
  have hinsLen :
      wpInstrBytesSpec ins = wpInstrBytesSpec (Instr0.mk ins.op ins.dst ins.src1 ins.src2 0) :=
    rfl
  rw [hinsLen] at hbounds hspLen
  rw [show decodeInstr0 w.toNat = ins from rfl] at hQ
  have hrS1Len : (wpSpecR15Op 0x8B 0 ins.src1).length = 3 + d1 := wpSpecR15Op_length _ _ _
  rw [← wpSpliceBytes_nil outBs pos.toNat] at hm
  sym =>
    fsteps
    · ftactic =>
        have hop : ins.op = 23 := by rw [← hopNat]; bv_omega
        rw [wpInstrBytesSpec_23 hop] at hbounds
        refine wp_call_wp_emit_le_chain hEmit outBs [] R outPtr pos 0xE9#64 1 0
          rfl (by simp) rfl rfl (by simp) hfit (by decide) (by omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_rel32_chain hRel outBs _ R outPtr pos pos.toNat 5 jmpTgt.toNat 1
          rfl rfl rfl rfl rfl (by simp [wpU64LeBytes_length]) hfit (by omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, wpU64LeBytes_bv1] at hm2
        have hlenEq : 1 + 4 = (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length :=
          by rw [hspLen, wpInstrBytesSpec_23 hop]
        rw [hlenEq]
        rw [wpSpecInstrBytes_23 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        exact hQ m2 hm2
    · ftactic =>
        have hop : ins.op = 24 := by rw [← hopNat]; bv_omega
        rw [wpInstrBytesSpec_24 hop] at hbounds
        refine wp_call_wp_slot_disp hDisp ?_; sym => fsteps; ftactic =>
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0x850F00F88348#64 6 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl (by simp [hrS1Len]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_rel32_chain hRel outBs _ R outPtr pos (pos.toNat + 7 + d1) 6
          jmpTgt.toNat (3 + d1 + 6) rfl rfl
          (by dsimp only [Arg.val]
              exact wp_bv64_pos_add_disp pos w 7 ins.src1 (by decide) hs1Nat (by omega))
          rfl rfl (by simp [hrS1Len, wpU64LeBytes_length]) hfit (by omega) hm2 ?_; intro m3 hm3
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, List.append_assoc, wpU64LeBytes_bv6] at hm3
        have hlenEq : 3 + d1 + 6 + 4 =
            (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, wpInstrBytesSpec_24 hop]; omega
        rw [hlenEq]
        rw [wpSpecInstrBytes_24 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        simp only [List.append_assoc] at hQ ⊢; exact hQ m3 hm3
    · ftactic =>
        have hop : ins.op = 25 := by rw [← hopNat]; bv_omega
        rw [wpSpliceBytes_nil] at hm
        have hspCall : wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat =
            wpSpecCallBytes pos.toNat (Instr0.mk opCall ins.dst ins.src1 ins.src2 0)
              callTgt.toNat := by
          rw [wpSpecInstrBytes_25 pos.toNat ins jmpTgt.toNat callTgt.toNat hop]
          exact wpSpecCallBytes_imm _ _ _ _ _ _ _
        refine wp_call_wp_emit_call hCall outBs R outPtr pos ins.dst ins.src1 ins.src2
          callTgt.toNat rfl rfl hdstNat hs1Nat hs2Nat rfl hfit ?_ hm ?_
        · rw [← hspCall, hspLen]; exact hbounds
        · intro m1 hm1
          dsimp only [wp, vals, Arg.val]
          rw [← hspCall] at hm1 ⊢; exact hQ m1 hm1
    · ftactic =>
        have hop : ins.op = 26 := by rw [← hopNat]; bv_omega
        rw [wpInstrBytesSpec_26 hop] at hbounds
        refine wp_call_wp_emit_r15_op_chain hR15 outBs [] R outPtr pos 0x8B 0 ins.src1 0
          rfl (by simp) rfl rfl hs1Nat (by simp) (by decide) (by decide) hfit
          (by rw [hrS1Len]; omega) hm ?_; intro m1 hm1
        sym => fsteps; ftactic =>
        refine wp_call_wp_emit_le_chain hEmit outBs _ R outPtr pos 0xC3#64 1 (3 + d1)
          rfl (by rw [Nat.zero_add, hrS1Len]; rfl) rfl rfl (by simp [hrS1Len]) hfit (by decide)
          (by omega) hm1 ?_; intro m2 hm2
        dsimp only [wp, vals, Arg.val]
        simp only [List.nil_append, wpU64LeBytes_bv1] at hm2
        have hlenEq : 3 + d1 + 1 =
            (wpSpecInstrBytes pos.toNat ins jmpTgt.toNat callTgt.toNat).length := by
          rw [hspLen, wpInstrBytesSpec_26 hop]; omega
        rw [hlenEq]
        rw [wpSpecInstrBytes_26 pos.toNat ins jmpTgt.toNat callTgt.toNat hop] at hQ ⊢
        exact hQ m2 hm2
    · ftactic =>
        have h27 : 27 ≤ ins.op := by rw [← hopNat]; bv_omega
        have hspNil := wpSpecInstrBytes_ge27 pos.toNat ins jmpTgt.toNat callTgt.toNat h27
        rw [hspNil] at hQ
        simpa [List.length_nil] using hQ m hm
    all_goals ftactic => exfalso; bv_omega

theorem wp_emit_instr_wp (Γ : Env)
    (hEmit : Γ.Has "wp_emit_le" wpEmitLeSpec)
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn)
    (hR15 : Γ.Has "wp_emit_r15_op" wpEmitR15OpSpec)
    (hRel : Γ.Has "wp_emit_rel32" wpEmitRel32Spec)
    (hBin : Γ.Has "wp_emit_binop" wpEmitBinopSpec)
    (hCall : Γ.Has "wp_emit_call" wpEmitCallSpec) :
    ∀ xs m Q X, wpEmitInstrSpec xs m Q X → Func.wp Γ wp_emit_instr_body xs m Q X := by
  rintro ⟨outPtr, pos, w, jmpTgt, callTgt, ⟨⟩⟩ m Q X hspec
  by_cases h16 : (w &&& 255#64).toNat ≤ 16
  · exact wp_emit_instr_0_to_16_wp Γ hEmit hR15 hBin outPtr pos w jmpTgt callTgt m Q X h16 hspec
  · by_cases h22 : (w &&& 255#64).toNat ≤ 22
    · exact wp_emit_instr_17_to_22_wp Γ hEmit hR15 outPtr pos w jmpTgt callTgt m Q X
        (by omega) h22 hspec
    · exact wp_emit_instr_23_to_29_wp Γ hEmit hDisp hR15 hRel hCall
        outPtr pos w jmpTgt callTgt m Q X (by omega) hspec

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
