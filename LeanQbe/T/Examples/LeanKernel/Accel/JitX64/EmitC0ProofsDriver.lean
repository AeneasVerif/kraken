/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0ProofsRun
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Pass-1, Pass-2, Entrypoint WP Proofs & `ModuleOk` (`JitX64.EmitC0ProofsDriver`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. `wp_call_*` combinators & array framing helpers for `jit_x64_pass1`, `jit_x64_pass2`,
   `jit_x64_emit_lqb0`.
2. Pure `sfiWrap` / `Pass1WorkOk` / `specLowerModBytes` correspondence and size-bound lemmas.
3. FrameCalc WP proofs for `jit_x64_pass1`, `jit_x64_pass2`, `jit_x64_emit_lqb0`,
   and `emitC0Mod_ok : ModuleOk emitC0Env emitC0_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitX64.EmitC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

public section

/-! ## 1. `wp_call_*` Combinators & Separation Helpers -/

private theorem validHeaderMod_eq_coreVM' (progBs : List UInt8) (m : FlatMod0) :
    ValidHeaderMod progBs m ↔ CoreVM.ValidModBytes progBs m := Iff.rfl

private theorem fnWordOffAux_eq_coreVM' (fns : List FlatFn0) (acc i : Nat) :
    fnWordOffAux fns acc i = CoreVM.fnWordOffAux fns acc i := by
  induction fns generalizing acc i with
  | nil => cases i <;> rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (acc + 1 + fn.code.length) k

private theorem fnWordOff_eq_coreVM' (fns : List FlatFn0) (i : Nat) :
    fnWordOff fns i = CoreVM.fnWordOff fns i :=
  fnWordOffAux_eq_coreVM' fns 2 i

private theorem bytesToNats_eq_coreVM' (bs : List UInt8) :
    CoreVM.bytesToNats bs = bytesToNats bs := rfl

theorem bv64_and_u32_toNat' (w : BitVec 64) :
    (w &&& 0xFFFFFFFF).toNat = w.toNat % u32Mod := by
  have h : (w &&& 0xFFFFFFFF).toNat = w.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  simpa [u32Mod] using h

theorem bv64_lshr32_toNat' (w : BitVec 64) :
    (w >>> 32).toNat = (Nat.shiftRight w.toNat 32) % u32Mod := by
  rw [BitVec.toNat_ushiftRight,
    show Nat.shiftRight w.toNat 32 = w.toNat >>> 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ 32 < u32Mod := by unfold u32Mod; omega
  exact (Nat.mod_eq_of_lt hlt).symm

theorem bv64_and_u8_toNat' (w : BitVec 64) : (w &&& 0xFF).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem bv64_shr8_u8_toNat' (w : BitVec 64) :
    (w >>> 8 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 8) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem bv64_shr16_u8_toNat' (w : BitVec 64) :
    (w >>> 16 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 16) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem bv64_shr24_u8_toNat' (w : BitVec 64) :
    (w >>> 24 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 24) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem bv64_lshr3_toNat' (w : BitVec 64) : (w >>> 3).toNat = w.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem wp_call_jit_emit_entry_stub {Γ : Env}
    (hES : Γ.Has "jit_emit_entry_stub" jitEmitEntryStubSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aMax : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : outBs.length < 2 ^ 64) (hfit : jitEntryStubBytesSpec ≤ outBs.length)
    (hm : (Eq (outBs.At aOut.val) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((spliceBytes outBs 0 (specEntryStubBytes aMax.val.toNat)).At aOut.val) ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 jitEntryStubBytesSpec, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "jit_emit_entry_stub" (aOut, aMax, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hES _ m _ X ⟨outBs, R, hlen, hfit, hm, hk⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_call_jit_emit_fn_prologue {Γ : Env}
    (hFP : Γ.Has "jit_emit_fn_prologue" jitEmitFnPrologueSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aPos aNa aNr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : outBs.length < 2 ^ 64)
    (hfit : aPos.val.toNat +
      (specFnPrologueBytes aNa.val.toNat aNr.val.toNat).length ≤ outBs.length)
    (hm : (Eq (outBs.At aOut.val) ⋆ R) m)
    (hk : ∀ m', (Eq ((spliceBytes outBs aPos.val.toNat
        (specFnPrologueBytes aNa.val.toNat aNr.val.toNat)).At aOut.val) ⋆ R) m' →
      wp Γ Q X (k (aPos.val + BitVec.ofNat 64
        (specFnPrologueBytes aNa.val.toNat aNr.val.toNat).length, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64])
      "jit_emit_fn_prologue" (aOut, aPos, aNa, aNr, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFP _ m _ X ⟨outBs, R, hlen, hfit, hm, hk⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_call_jit_emit_instr {Γ : Env}
    (hEI : Γ.Has "jit_emit_instr" jitEmitInstrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aPos aW aJ aC : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : outBs.length < 2 ^ 64)
    (hfit : aPos.val.toNat + (specInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat)
      aJ.val.toNat aC.val.toNat).length ≤ outBs.length)
    (hm : (Eq (outBs.At aOut.val) ⋆ R) m)
    (hk : ∀ m', (Eq ((spliceBytes outBs aPos.val.toNat
        (specInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat)).At aOut.val) ⋆ R) m' →
      wp Γ Q X (k (aPos.val + BitVec.ofNat 64
        (specInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat).length, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "jit_emit_instr" (aOut, aPos, aW, aJ, aC, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hEI _ m _ X ⟨outBs, R, hlen, hfit, hm, hk⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_call_jit_validate_header_mod {Γ : Env}
    (hVH : Γ.Has "jit_validate_header_mod" jitValidateHeaderModSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aMod aLen : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : progBs.length = aLen.val.toNat)
    (hm : (Eq (progBs.At aMod.val) ⋆ R) m)
    (hOk : ∀ p, ValidHeaderMod progBs p → wp Γ Q X (k (1#64, ())) m)
    (hBad : (∀ p, ¬ ValidHeaderMod progBs p) → wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "jit_validate_header_mod" (aMod, aLen, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hVH _ m _ X ⟨progBs, R, hlen, hm, hOk, hBad⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_call_jit_is_module_ok {Γ : Env}
    (hMO : Γ.Has "jit_is_module_ok" jitIsModuleOkSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aMod aNf : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (p : FlatMod0) (R : Mem 64 → Prop)
    (hv : ValidHeaderMod progBs p) (hnf : aNf.val = BitVec.ofNat 64 p.fns.length)
    (hm : (Eq (progBs.At aMod.val) ⋆ R) m)
    (hk : wp Γ Q X (k (if moduleOkBool p = true then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "jit_is_module_ok" (aMod, aNf, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hMO _ m _ X ⟨progBs, p, R, hv, hnf, hm, hk⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_call_jit_x64_pass1 {Γ : Env}
    (hP1 : Γ.Has "jit_x64_pass1" jitX64Pass1Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aMod aTw aNf aWm aWk : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (p : FlatMod0) (workWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (hv : ValidHeaderMod progBs p) (htw : aTw.val = BitVec.ofNat 64 (progBs.length / 8))
    (hnf : aNf.val = BitVec.ofNat 64 p.fns.length)
    (hwm : aWm.val = if moduleOkBool p = true then 0#64 else 1#64)
    (hwLen : 1 + 2 * (progBs.length / 8) ≤ workWs.length)
    (hwBound : 8 * workWs.length < 2 ^ 64)
    (hm : (Eq (progBs.At aMod.val) ⋆ array64 aWk.val workWs ⋆ R) m)
    (hk : ∀ workWs' m', workWs'.length = workWs.length →
      Pass1WorkOk p (progBs.length / 8) workWs' →
      (Eq (progBs.At aMod.val) ⋆ array64 aWk.val workWs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (totalBytesSpec (sfiWrap p)), ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "jit_x64_pass1" (aMod, aTw, aNf, aWm, aWk, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hP1 _ m _ X ⟨progBs, p, workWs, R, hv, htw, hnf, hwm, hwLen, hwBound, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_call_jit_x64_pass2 {Γ : Env}
    (hP2 : Γ.Has "jit_x64_pass2" jitX64Pass2Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aMod aTw aWm aOut aWk : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (p : FlatMod0) (outBs : List UInt8)
    (workWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (hv : ValidHeaderMod progBs p) (htw : aTw.val = BitVec.ofNat 64 (progBs.length / 8))
    (hwm : aWm.val = if moduleOkBool p = true then 0#64 else 1#64)
    (hp1 : Pass1WorkOk p (progBs.length / 8) workWs)
    (htot : totalBytesSpec (sfiWrap p) < jitMaxBytesSpec)
    (houtLen : outBs.length < 2 ^ 64)
    (hfit : (specLowerModBytes (sfiWrap p)).length ≤ outBs.length)
    (hwBound : 8 * workWs.length < 2 ^ 64)
    (hm : (Eq (progBs.At aMod.val) ⋆ Eq (outBs.At aOut.val) ⋆ array64 aWk.val workWs ⋆ R) m)
    (hk : ∀ m', (Eq (progBs.At aMod.val) ⋆
        Eq ((spliceBytes outBs 0 (specLowerModBytes (sfiWrap p))).At aOut.val) ⋆
        array64 aWk.val workWs ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (specLowerModBytes (sfiWrap p)).length, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "jit_x64_pass2" (aMod, aTw, aWm, aOut, aWk, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hP2 _ m _ X ⟨progBs, p, outBs, workWs, R,
      hv, htw, hwm, hp1, htot, houtLen, hfit, hwBound, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem sep_focus_1_of_2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (P ⋆ (Q ⋆ R)) m := by
  rw [sep_assoc] at h; exact h

theorem sep_unfocus_1_of_2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (Q ⋆ R)) m) : (P ⋆ Q ⋆ R) m := by
  rw [← sep_assoc] at h; exact h

theorem sep_swap2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (Q ⋆ (P ⋆ R)) m := by
  rw [sep_comm P Q, sep_assoc] at h; exact h

theorem sep_unswap2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (Q ⋆ (P ⋆ R)) m) : (P ⋆ Q ⋆ R) m := by
  rw [← sep_assoc, sep_comm Q P] at h; exact h

theorem sep_focus_1_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ ((B ⋆ C) ⋆ D)) m := by
  rw [sep_assoc A B C, sep_assoc] at h; exact h

theorem sep_unfocus_1_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ ((B ⋆ C) ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  rw [← sep_assoc, ← sep_assoc A B C] at h; exact h

theorem sep_focus_2_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ ((A ⋆ C) ⋆ D)) m := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc] at h; exact h

theorem sep_unfocus_2_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ ((A ⋆ C) ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  rw [← sep_assoc, ← sep_assoc B A C, sep_comm B A] at h; exact h

theorem sep_focus_3_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ ((A ⋆ B) ⋆ D)) m :=
  sep_swap2 h

theorem sep_unfocus_3_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ ((A ⋆ B) ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  sep_unswap2 h

theorem wp_store_array64_mid2 {Γ : Env} {P R : Mem 64 → Prop} {base : BitVec 64}
    {xs : List (BitVec 64)} {i : Nat} {v a : Arg Val i64} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (P ⋆ array64 base xs ⋆ R) m)
    (hk : ∀ m', (P ⋆ array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array64 heq hi (sep_swap2 hm) fun m' hm' => hk m' (sep_unswap2 hm')

theorem wp_load_array64_mid3 {Γ : Env} {A B D : Mem 64 → Prop} {base : BitVec 64}
    {xs : List (BitVec 64)} {i : Nat} {a : Arg Val i64} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ B ⋆ array64 base xs ⋆ D) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_load_array64 heq hi (sep_focus_3_of_3 hm) hk

theorem wp_store_array64_mid3 {Γ : Env} {A B D : Mem 64 → Prop} {base : BitVec 64}
    {xs : List (BitVec 64)} {i : Nat} {v a : Arg Val i64} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ B ⋆ array64 base xs ⋆ D) m)
    (hk : ∀ m', (A ⋆ B ⋆ array64 base (xs.set i v.val) ⋆ D) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array64 heq hi (sep_focus_3_of_3 hm) fun m' hm' => hk m' (sep_unfocus_3_of_3 hm')

private theorem readWord64_progBs' (bs : List UInt8) (idx : Nat) (h : 8 * idx + 8 ≤ bs.length) :
    readWord64 (encodeBytesU8 bs) idx = loadLE (bytesToNats bs) (8 * idx) 8 :=
  CoreVM.readWord64_encodeBytesU8 bs idx h

/-! ## 2. Pure `sfiWrap` / `Pass1` / `Pass2` Correspondence & Size Bounds -/

private theorem fnWordOffAux_ge_add (fns : List FlatFn0) (acc i : Nat) (hi : i ≤ fns.length) :
    acc + i ≤ fnWordOffAux fns acc i := by
  induction fns generalizing acc i with
  | nil =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [fnWordOffAux]
  | cons fn rest ih =>
    cases i with
    | zero => simp [fnWordOffAux]
    | succ k =>
      have hk : k ≤ rest.length := by simp at hi; omega
      have h := ih (acc + 1 + fn.code.length) k hk
      simpa [fnWordOffAux] using
        (by omega : acc + (k + 1) ≤ fnWordOffAux rest (acc + 1 + fn.code.length) k)

private theorem fnWordOff_lt_totalW {progBs : List UInt8} {p : FlatMod0}
    (hv : ValidHeaderMod progBs p) {fi : Nat} (hfi : fi < p.fns.length) :
    fi + 2 < progBs.length / 8 := by
  have hv' := (validHeaderMod_eq_coreVM' progBs p).mp hv
  obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt hfi
  have hfp := CoreVM.validModBytes_fn_props hv' hfn
  rw [← fnWordOff_eq_coreVM'] at hfp
  have hoff : fi + 2 ≤ fnWordOff p.fns fi := by
    have h := fnWordOffAux_ge_add p.fns 2 fi (Nat.le_of_lt hfi)
    dsimp only [fnWordOff]; omega
  omega

theorem fnsLen_le_totalW {progBs : List UInt8} {p : FlatMod0}
    (hv : ValidHeaderMod progBs p) : p.fns.length ≤ progBs.length / 8 := by
  have hv' := (validHeaderMod_eq_coreVM' progBs p).mp hv
  have hvp := CoreVM.validModBytes_props hv'
  have hpos : 0 < p.fns.length := hvp.2.2.2.2.2.2.2.1
  have hlt := fnWordOff_lt_totalW hv (by omega : p.fns.length - 1 < p.fns.length)
  omega

private theorem fnStartOffAuxSpec_add (acc d : Nat) (fns : List FlatFn0) (i : Nat) :
    fnStartOffAuxSpec (acc + d) fns i = fnStartOffAuxSpec acc fns i + d := by
  induction fns generalizing acc i with
  | nil => cases i <;> rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [fnStartOffAuxSpec]
      rw [show acc + d + fnBytesSpec fn = (acc + fnBytesSpec fn) + d by omega]
      exact ih (acc + fnBytesSpec fn) k

private theorem fnStartOffAuxSpec_succ (acc : Nat) (fns : List FlatFn0) (fi : Nat) (fn : FlatFn0)
    (hfn : getFn? fns fi = some fn) :
    fnStartOffAuxSpec acc fns (fi + 1) = fnStartOffAuxSpec acc fns fi + fnBytesSpec fn := by
  induction fns generalizing acc fi with
  | nil => simp [getFn?] at hfn
  | cons f rest ih =>
    cases fi with
    | zero =>
      simp [getFn?] at hfn; subst hfn
      simp only [fnStartOffAuxSpec, fnStartOffAuxSpec_add]; cases rest <;> simp [fnStartOffAuxSpec]
    | succ k =>
      simp only [getFn?] at hfn
      exact ih (acc + fnBytesSpec f) k hfn

private theorem fnStartOffAuxSpec_len (acc : Nat) (fns : List FlatFn0) :
    fnStartOffAuxSpec acc fns fns.length = acc + fnsBytesSpec fns := by
  induction fns generalizing acc with
  | nil => rfl
  | cons fn rest ih =>
    simp only [List.length_cons, fnStartOffAuxSpec, fnsBytesSpec]
    rw [ih (acc + fnBytesSpec fn)]; omega

theorem fnStartOffSpec_len (m : FlatMod0) :
    fnStartOffSpec m m.fns.length = totalBytesSpec m :=
  fnStartOffAuxSpec_len jitEntryStubBytesSpec m.fns

theorem fnStartOffAuxSpec_le_total (acc : Nat) (fns : List FlatFn0) (i : Nat) :
    fnStartOffAuxSpec acc fns i ≤ acc + fnsBytesSpec fns := by
  induction fns generalizing acc i with
  | nil => simp [fnStartOffAuxSpec, fnsBytesSpec]
  | cons fn rest ih =>
    cases i with
    | zero => simp [fnStartOffAuxSpec, fnsBytesSpec]
    | succ k =>
      simp only [fnStartOffAuxSpec, fnsBytesSpec]
      have h := ih (acc + fnBytesSpec fn) k; omega

private theorem pcOffsetAuxSpec_add (acc d : Nat) (code : List Instr0) (pc : Nat) :
    pcOffsetAuxSpec (acc + d) code pc = pcOffsetAuxSpec acc code pc + d := by
  induction code generalizing acc pc with
  | nil => cases pc <;> rfl
  | cons ins rest ih =>
    cases pc with
    | zero => rfl
    | succ k =>
      simp only [pcOffsetAuxSpec]
      rw [show acc + d + instrBytesSpec ins = (acc + instrBytesSpec ins) + d by omega]
      exact ih (acc + instrBytesSpec ins) k

private theorem pcOffsetAuxSpec_succ (acc : Nat) (code : List Instr0) (pc : Nat) (ins : Instr0)
    (h : getInstr? code pc = some ins) :
    pcOffsetAuxSpec acc code (pc + 1) = pcOffsetAuxSpec acc code pc + instrBytesSpec ins := by
  induction code generalizing acc pc with
  | nil => simp [getInstr?] at h
  | cons i0 rest ih =>
    cases pc with
    | zero =>
      simp [getInstr?] at h; subst h
      simp only [pcOffsetAuxSpec, pcOffsetAuxSpec_add]; cases rest <;> simp [pcOffsetAuxSpec]
    | succ k =>
      simp only [getInstr?] at h
      exact ih (acc + instrBytesSpec i0) k h

private theorem pcOffsetAuxSpec_len (acc : Nat) (code : List Instr0) :
    pcOffsetAuxSpec acc code code.length = acc + codeBytesSpec code := by
  induction code generalizing acc with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.length_cons, pcOffsetAuxSpec, codeBytesSpec]
    rw [ih (acc + instrBytesSpec ins)]; omega

private theorem pcOffsetAuxSpec_le_total (acc : Nat) (code : List Instr0) (pc : Nat) :
    pcOffsetAuxSpec acc code pc ≤ acc + codeBytesSpec code := by
  induction code generalizing acc pc with
  | nil => simp [pcOffsetAuxSpec, codeBytesSpec]
  | cons ins rest ih =>
    cases pc with
    | zero => simp [pcOffsetAuxSpec, codeBytesSpec]
    | succ k =>
      simp only [pcOffsetAuxSpec, codeBytesSpec]
      have h := ih (acc + instrBytesSpec ins) k; omega

private theorem instrBytesSpec_mk (op dst src1 src2 imm1 imm2 : Nat) :
    instrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := imm1 } =
      instrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := imm2 } := rfl

private theorem instrBytesSpec_decode_trunc (w : BitVec 64) :
    instrBytesSpec
      { op := (w &&& 0xFF).toNat, dst := (w >>> 8 &&& 0xFF).toNat,
        src1 := (w >>> 16 &&& 0xFF).toNat, src2 := (w >>> 24 &&& 0xFF).toNat, imm := 0 } =
    instrBytesSpec (decodeInstr0 w.toNat) := by
  have hOp : (w &&& 0xFF).toNat = w.toNat % 256 := bv64_and_u8_toNat' w
  have hDst : (w >>> 8 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 8) % 256 := bv64_shr8_u8_toNat' w
  have hS1 : (w >>> 16 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 16) % 256 := bv64_shr16_u8_toNat' w
  have hS2 : (w >>> 24 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 24) % 256 := bv64_shr24_u8_toNat' w
  dsimp only [decodeInstr0]
  rw [hOp, hDst, hS1, hS2]
  exact instrBytesSpec_mk _ _ _ _ 0 _

theorem instrBytesSpec_le_90 (ins : Instr0) : instrBytesSpec ins ≤ 90 := by
  have hsd := slotDispBytesSpec_le_4 ins.dst
  have hss1 := slotDispBytesSpec_le_4 ins.src1
  have hss2 := slotDispBytesSpec_le_4 ins.src2
  dsimp only [instrBytesSpec]
  cases opKind ins.op
  all_goals dsimp only [instrBytesSpec, binOpBytesSpec]
  all_goals repeat (split <;> try omega)
  all_goals omega

private theorem codeBytesSpec_append (xs ys : List Instr0) :
    codeBytesSpec (xs ++ ys) = codeBytesSpec xs + codeBytesSpec ys := by
  induction xs with
  | nil => simp [codeBytesSpec]
  | cons x rest ih => simp [codeBytesSpec, ih, Nat.add_assoc]

private theorem codeBytesSpec_le_mul (code : List Instr0) :
    codeBytesSpec code ≤ 90 * code.length := by
  induction code with
  | nil => simp [codeBytesSpec]
  | cons x rest ih =>
    have hx := instrBytesSpec_le_90 x
    simp [codeBytesSpec]; omega

def emitChunkSeq (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) :
    List Instr0 → List Instr0
  | [] => []
  | ins :: rest => emitInstr fns fn pm ins ++ emitChunkSeq fns fn pm rest

theorem wrapCodeAux_eq_emitChunkSeq (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (code : List Instr0) :
    wrapCodeAux fns fn pm code = emitChunkSeq fns fn pm code ++ [mkTrap] := by
  induction code with
  | nil => rfl
  | cons ins rest ih => simp [wrapCodeAux, emitChunkSeq, ih, List.append_assoc]

theorem emitChunkSeq_append (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (xs ys : List Instr0) :
    emitChunkSeq fns fn pm (xs ++ ys) =
      emitChunkSeq fns fn pm xs ++ emitChunkSeq fns fn pm ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [emitChunkSeq, ih, List.append_assoc]

theorem nat_ble_false'' {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun h1 => absurd (Nat.ble_eq.mp h1) (by omega)

private theorem isGuardedOp_iff_cases (op : Nat) :
    isGuardedOp op = true ↔ (17 ≤ op ∧ op ≤ 22) ∨ op = 25 := by
  unfold isGuardedOp opKind
  by_cases h2 : op ≤ 2
  · simp only [Nat.ble_eq.mpr h2, ↓reduceIte]
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;> simp
  · have h2f : Nat.ble op 2 = false := nat_ble_false'' (by omega)
    by_cases h16 : op ≤ 16
    · simp [h2f, Nat.ble_eq.mpr h16]; omega
    · have h16f : Nat.ble op 16 = false := nat_ble_false'' (by omega)
      by_cases h19 : op ≤ 19
      · simp [h2f, h16f, Nat.ble_eq.mpr h19]; omega
      · have h19f : Nat.ble op 19 = false := nat_ble_false'' (by omega)
        by_cases h22 : op ≤ 22
        · simp [h2f, h16f, h19f, Nat.ble_eq.mpr h22]; omega
        · have h22f : Nat.ble op 22 = false := nat_ble_false'' (by omega)
          simp only [h2f, h16f, h19f, h22f, Bool.false_eq_true, ↓reduceIte]
          by_cases h25 : op = 25
          · subst h25; simp
          · rcases (by omega : op = 23 ∨ op = 24 ∨ 26 ≤ op) with h | h | h
            · simp [h]
            · simp [h]
            · obtain ⟨k, hk⟩ : ∃ k, op - 23 = k + 3 := ⟨op - 26, by omega⟩
              simp only [hk]; rcases k with _ | _ | _ | _ | _ <;> simp <;> omega

theorem opKind_cases_mem_call (op : Nat) :
    (opKind op = .load ↔ (op = 17 ∨ op = 18 ∨ op = 19)) ∧
    (opKind op = .store ↔ (op = 20 ∨ op = 21 ∨ op = 22)) ∧
    (opKind op = .call ↔ op = 25) := by
  unfold opKind
  by_cases h2 : op ≤ 2
  · simp only [Nat.ble_eq.mpr h2, ↓reduceIte]
    rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2) with rfl | rfl | rfl <;> simp
  · have h2f : Nat.ble op 2 = false := nat_ble_false'' (by omega)
    by_cases h16 : op ≤ 16
    · simp [h2f, Nat.ble_eq.mpr h16]; omega
    · have h16f : Nat.ble op 16 = false := nat_ble_false'' (by omega)
      by_cases h19 : op ≤ 19
      · simp [h2f, h16f, Nat.ble_eq.mpr h19]; omega
      · have h19f : Nat.ble op 19 = false := nat_ble_false'' (by omega)
        by_cases h22 : op ≤ 22
        · simp [h2f, h16f, h19f, Nat.ble_eq.mpr h22]; omega
        · have h22f : Nat.ble op 22 = false := nat_ble_false'' (by omega)
          simp only [h2f, h16f, h19f, h22f, Bool.false_eq_true, ↓reduceIte]
          by_cases h25 : op = 25
          · subst h25; simp
          · rcases (by omega : op = 23 ∨ op = 24 ∨ 26 ≤ op) with h | h | h
            · simp [h]
            · simp [h]
            · obtain ⟨k, hk⟩ : ∃ k, op - 23 = k + 3 := ⟨op - 26, by omega⟩
              simp only [hk]; rcases k with _ | _ | _ | _ | _ <;> simp <;> omega

private theorem emitInstr_length (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) : (emitInstr fns fn pm ins).length = emitLen fns fn ins := by
  dsimp only [emitInstr, emitLen]
  by_cases hv : instrValidRaw fns fn ins = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    obtain ⟨hl, hs, hc⟩ := opKind_cases_mem_call ins.op
    by_cases hg : isGuardedOp ins.op = true
    · simp only [hg, ↓reduceIte]
      rcases (isGuardedOp_iff_cases ins.op).mp hg with ⟨h1, h2⟩ | h25
      · rcases (by omega : ins.op = 17 ∨ ins.op = 18 ∨ ins.op = 19 ∨
            ins.op = 20 ∨ ins.op = 21 ∨ ins.op = 22) with h | h | h | h | h | h
        · rw [hl.mpr (Or.inl h)]; rfl
        · rw [hl.mpr (Or.inr (Or.inl h))]; rfl
        · rw [hl.mpr (Or.inr (Or.inr h))]; rfl
        · rw [hs.mpr (Or.inl h)]; rfl
        · rw [hs.mpr (Or.inr (Or.inl h))]; rfl
        · rw [hs.mpr (Or.inr (Or.inr h))]; rfl
      · rw [hc.mpr h25]; rfl
    · have hgf : isGuardedOp ins.op = false := Bool.eq_false_iff.mpr hg
      simp only [hgf, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ ((17 ≤ ins.op ∧ ins.op ≤ 22) ∨ ins.op = 25) := fun h =>
        hg ((isGuardedOp_iff_cases ins.op).mpr h)
      cases hok : opKind ins.op
      all_goals try rfl
      · exfalso; have := hl.mp hok; omega
      · exfalso; have := hs.mp hok; omega
      · exfalso; have := hc.mp hok; omega
  · have hvf : instrValidRaw fns fn ins = false := Bool.eq_false_iff.mpr hv
    simp [hvf]

private theorem emitChunkSeq_take_len (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (acc : Nat) (code : List Instr0) (pc : Nat) (hpc : pc ≤ code.length) :
    nthNat (buildPcMapAux fns fn acc code) pc =
      acc + (emitChunkSeq fns fn pm (code.take pc)).length := by
  induction code generalizing acc pc with
  | nil =>
    have hp0 : pc = 0 := by simp at hpc; omega
    subst hp0; rfl
  | cons ins rest ih =>
    cases pc with
    | zero => rfl
    | succ k =>
      have hk : k ≤ rest.length := by simp at hpc; omega
      simp only [buildPcMapAux, nthNat, List.take_succ_cons, emitChunkSeq, List.length_append]
      rw [ih (acc + emitLen fns fn ins) k hk, emitInstr_length]
      omega

theorem pcOffsetAuxSpec_append_left (acc : Nat) (xs ys : List Instr0) :
    pcOffsetAuxSpec acc (xs ++ ys) xs.length = acc + codeBytesSpec xs := by
  induction xs generalizing acc with
  | nil => cases ys <;> simp [pcOffsetAuxSpec, codeBytesSpec]
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, pcOffsetAuxSpec, codeBytesSpec]
    rw [ih (acc + instrBytesSpec x)]; omega

theorem pcOffsetAuxSpec_take (acc : Nat) (code : List Instr0) (pc : Nat) (hpc : pc ≤ code.length) :
    pcOffsetAuxSpec acc code pc = acc + codeBytesSpec (code.take pc) := by
  have h := pcOffsetAuxSpec_append_left acc (code.take pc) (code.drop pc)
  rwa [List.take_append_drop, List.length_take_of_le hpc] at h

theorem pcOffsetAuxSpec_emitChunkSeq_take (fns : List FlatFn0) (fn : FlatFn0)
    (pm : List Nat) (start : Nat) (code : List Instr0) (pc : Nat) (hpc : pc ≤ code.length) :
    pcOffsetAuxSpec start (wrapCodeAux fns fn pm code)
        (nthNat (buildPcMapAux fns fn 0 code) pc) =
      start + codeBytesSpec (emitChunkSeq fns fn pm (code.take pc)) := by
  rw [emitChunkSeq_take_len fns fn pm 0 code pc hpc, Nat.zero_add]
  have hsplit : wrapCodeAux fns fn pm code =
      emitChunkSeq fns fn pm (code.take pc) ++
        (emitChunkSeq fns fn pm (code.drop pc) ++ [mkTrap]) := by
    rw [wrapCodeAux_eq_emitChunkSeq, ← List.append_assoc, ← emitChunkSeq_append,
      List.take_append_drop]
  rw [hsplit, pcOffsetAuxSpec_append_left]

private theorem codeBytesSpec_emitInstr_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) : codeBytesSpec (emitInstr fns fn pm ins) ≤ 125 := by
  have hokTrap : opKind mkTrap.op = .trap := rfl
  have hokCM (r w : Nat) : opKind (mkSfiCheckMem r w).op = .checkMem := rfl
  have hokCD : opKind mkSfiCheckDepth.op = .checkDepth := rfl
  dsimp only [emitInstr]
  by_cases hv : instrValidRaw fns fn ins = true
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 := instrBytesSpec_le_90 ins
    have h2 : instrBytesSpec (mkSfiCheckMem ins.src1 (memOpWidth ins.op)) ≤ 33 := by
      have hsrc : (mkSfiCheckMem ins.src1 (memOpWidth ins.op)).src1 = ins.src1 := rfl
      have hsd := slotDispBytesSpec_le_4 ins.src1
      dsimp only [instrBytesSpec]; rw [hokCM, hsrc]; dsimp only; omega
    have h3 : instrBytesSpec mkSfiCheckDepth = 10 := by
      dsimp only [instrBytesSpec]; rw [hokCD]
    have h4 : instrBytesSpec { ins with imm := nthNat pm ins.imm } ≤ 90 :=
      instrBytesSpec_le_90 _
    cases hok : opKind ins.op <;> simp only [codeBytesSpec, Nat.add_zero] <;> omega
  · have hvf : instrValidRaw fns fn ins = false := Bool.eq_false_iff.mpr hv
    simp only [hvf, Bool.not_false, ↓reduceIte, codeBytesSpec, Nat.add_zero]
    have htrap : instrBytesSpec mkTrap = 5 := rfl
    rw [htrap]; omega

private theorem codeBytesSpec_emitChunkSeq_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (code : List Instr0) : codeBytesSpec (emitChunkSeq fns fn pm code) ≤ 125 * code.length := by
  induction code with
  | nil => simp [emitChunkSeq, codeBytesSpec]
  | cons x rest ih =>
    simp only [emitChunkSeq, codeBytesSpec_append, List.length_cons]
    have h1 := codeBytesSpec_emitInstr_le fns fn pm x
    omega

private theorem fnBytesSpec_wrapFn_le (fns : List FlatFn0) (fn : FlatFn0) :
    fnBytesSpec (wrapFn fns fn) ≤ 125 * (1 + fn.code.length) := by
  have hokTrap : opKind mkTrap.op = .trap := rfl
  have hp : fnPrologueBytesSpec (wrapFn fns fn) ≤ 42 := by
    dsimp only [wrapFn, fnPrologueBytesSpec]
    have := slotDispBytesSpec_le_4 fn.numArgs; omega
  have hc : codeBytesSpec (wrapFn fns fn).code ≤ 125 * fn.code.length + 5 := by
    dsimp only [wrapFn]
    rw [wrapCodeAux_eq_emitChunkSeq, codeBytesSpec_append]
    have h1 := codeBytesSpec_emitChunkSeq_le fns fn (pcMap fns fn) fn.code
    have h2 : codeBytesSpec [mkTrap] = 5 := by
      simp only [codeBytesSpec, Nat.add_zero, instrBytesSpec, hokTrap]
    omega
  dsimp only [fnBytesSpec]; omega

private theorem fnBytesSpec_raw_le (fn : FlatFn0) :
    fnBytesSpec fn ≤ 125 * (1 + fn.code.length) := by
  have hp : fnPrologueBytesSpec fn ≤ 42 := by
    dsimp only [fnPrologueBytesSpec]
    have := slotDispBytesSpec_le_4 fn.numArgs; omega
  have hc := codeBytesSpec_le_mul fn.code
  dsimp only [fnBytesSpec]; omega

private theorem fnsBytesSpec_wrap_le_totalW {progBs : List UInt8} {p : FlatMod0}
    (hv : ValidHeaderMod progBs p) :
    totalBytesSpec (sfiWrap p) ≤ 159 + 125 * (progBs.length / 8) := by
  have hhdr : headerOk p = true := hv.2.2
  obtain ⟨hulen, hdec, _⟩ := hv
  obtain ⟨_, _, _, _, _, _, hfnsDec⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hulen hdec
  have hsum : ∀ (prog wi tw rf : Nat) (fns : List FlatFn0) (endIdx : Nat),
      decodeFns prog wi tw rf = some (fns, endIdx) →
      fnsBytesSpec fns ≤ 125 * (endIdx - wi) ∧
      fnsBytesSpec (fns.map (wrapFn p.fns)) ≤ 125 * (endIdx - wi) ∧
      wi ≤ endIdx := by
    intro prog wi tw rf fns endIdx h
    induction rf generalizing wi fns endIdx with
    | zero =>
      simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp [fnsBytesSpec]
    | succ k ih =>
      unfold decodeFns at h
      split at h
      · dsimp only at h
        split at h
        · split at h
          · rename_i rest endIdx' hrec
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨ih1, ih2, ihLe⟩ := ih _ _ _ hrec
            have hle := CoreVM.decodeFns_wordIdx_le_endIdx hrec
            let hdr := readWord64 prog wi
            let cl := Nat.shiftRight hdr 32 % u32Mod
            have hclLen : (decodeInstrs prog (wi + 1) cl).length = cl :=
              CoreVM.decodeInstrs_length _ _ _
            have hf1 := fnBytesSpec_raw_le
              { numArgs := hdr % 256, numRegs := Nat.shiftRight hdr 8 % 256
                code := decodeInstrs prog (wi + 1) cl }
            have hf2 := fnBytesSpec_wrapFn_le p.fns
              { numArgs := hdr % 256, numRegs := Nat.shiftRight hdr 8 % 256
                code := decodeInstrs prog (wi + 1) cl }
            simp only [List.map_cons, fnsBytesSpec] at ih1 ih2 ⊢
            rw [hclLen] at hf1 hf2
            have hstep : 125 * (1 + cl) + 125 * (endIdx' - (wi + 1 + cl)) ≤
                125 * (endIdx' - wi) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 125 (by dsimp only [cl, hdr]; omega)
            dsimp only [cl, hdr] at hstep ih1 ih2 hf1 hf2
            refine ⟨by omega, by omega, by omega⟩
          · cases h
        · cases h
      · cases h
  obtain ⟨hRaw, hWrap, _⟩ := hsum _ 2 (progBs.length / 8) _ p.fns (progBs.length / 8) hfnsDec
  have hsub : 125 * (progBs.length / 8 - 2) ≤ 125 * (progBs.length / 8) :=
    Nat.mul_le_mul_left 125 (Nat.sub_le _ 2)
  dsimp only [sfiWrap, totalBytesSpec, jitEntryStubBytesSpec]
  by_cases hm : moduleOkBool p = true
  · simp only [hm, ↓reduceIte]; omega
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, hhdr, wrapMod0]; omega

theorem totalBytesSpec_sfiWrap_lt_2_40 {progBs : List UInt8} {p : FlatMod0}
    (hv : ValidHeaderMod progBs p) :
    totalBytesSpec (sfiWrap p) < 2 ^ 40 := by
  have h1 := fnsBytesSpec_wrap_le_totalW hv
  have h2 : progBs.length < maxArenaLen := hv.1
  dsimp only [maxArenaLen] at h2
  omega

private theorem getFn?_map_wrapFn (allFns xs : List FlatFn0) (fi : Nat) :
    getFn? (xs.map (wrapFn allFns)) fi = (getFn? xs fi).map (wrapFn allFns) := by
  induction xs generalizing fi with
  | nil => cases fi <;> rfl
  | cons fn rest ih =>
    cases fi with
    | zero => rfl
    | succ k => exact ih k

theorem getFn?_sfiWrap {p : FlatMod0} (hhdr : headerOk p = true) (fi : Nat) :
    getFn? (sfiWrap p).fns fi =
      (getFn? p.fns fi).map (fun fn => if moduleOkBool p = true then fn else wrapFn p.fns fn) := by
  dsimp only [sfiWrap]
  by_cases hm : moduleOkBool p = true
  · simp [hm]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, hhdr, wrapMod0, getFn?_map_wrapFn]

theorem sfiWrap_fns_length {p : FlatMod0} (hhdr : headerOk p = true) :
    (sfiWrap p).fns.length = p.fns.length := by
  dsimp only [sfiWrap]
  by_cases hm : moduleOkBool p = true
  · simp [hm]
  · simp [hm, hhdr, wrapMod0]

private theorem drop_eq_getElem_cons' {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs.drop i = x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y rest ih =>
    cases i with
    | zero => simp at h; subst h; simp
    | succ k => simp only [List.getElem?_cons_succ] at h; simpa [List.drop_succ_cons] using ih h

theorem getFn?_eq_getElem? (fns : List FlatFn0) (i : Nat) :
    getFn? fns i = fns[i]? := by
  induction fns generalizing i with
  | nil => cases i <;> rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

theorem getInstr?_eq_getElem? (code : List Instr0) (i : Nat) :
    getInstr? code i = code[i]? := by
  induction code generalizing i with
  | nil => cases i <;> rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k

private theorem wrapChunk_bytes_eq {fns : List FlatFn0} {fn : FlatFn0} {pm : List Nat}
    {w : BitVec 64} (hValid : instrValidRaw fns fn (decodeInstr0 w.toNat) = true) :
    let op := (w &&& 0xFF).toNat
    let dst := (w >>> 8 &&& 0xFF).toNat
    let src1 := (w >>> 16 &&& 0xFF).toNat
    let src2 := (w >>> 24 &&& 0xFF).toNat
    codeBytesSpec (emitInstr fns fn pm (decodeInstr0 w.toNat)) =
      if 17 ≤ op ∧ op ≤ 22 then
        instrBytesSpec { op := 27, dst := 0, src1 := src1, src2 := 0, imm := 0 } +
          instrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }
      else if op = 25 then
        10 + instrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 }
      else
        instrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } := by
  let ins := decodeInstr0 w.toNat
  have hOp : (w &&& 0xFF).toNat = ins.op := bv64_and_u8_toNat' w
  have hS1 : (w >>> 16 &&& 0xFF).toNat = ins.src1 := bv64_shr16_u8_toNat' w
  have hDec : instrBytesSpec
      ({ op := (w &&& 0xFF).toNat, dst := (w >>> 8 &&& 0xFF).toNat,
         src1 := (w >>> 16 &&& 0xFF).toNat, src2 := (w >>> 24 &&& 0xFF).toNat,
         imm := 0 } : Instr0) =
      instrBytesSpec ins := instrBytesSpec_decode_trunc w
  have hm1 : instrBytesSpec (mkSfiCheckMem ins.src1 (memOpWidth ins.op)) =
      instrBytesSpec { op := 27, dst := 0, src1 := ins.src1, src2 := 0, imm := 0 } := rfl
  have hd : instrBytesSpec mkSfiCheckDepth = 10 := rfl
  dsimp only
  rw [hDec, hOp, hS1]
  dsimp only [emitInstr]
  simp only [hValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hMem : 17 ≤ ins.op ∧ ins.op ≤ 22
  · simp only [hMem]
    have hok : opKind ins.op = .load ∨ opKind ins.op = .store := by
      obtain ⟨hl, hs, _⟩ := opKind_cases_mem_call ins.op
      rcases (by omega : ins.op = 17 ∨ ins.op = 18 ∨ ins.op = 19 ∨
          ins.op = 20 ∨ ins.op = 21 ∨ ins.op = 22) with h | h | h | h | h | h
      · left; exact hl.mpr (Or.inl h)
      · left; exact hl.mpr (Or.inr (Or.inl h))
      · left; exact hl.mpr (Or.inr (Or.inr h))
      · right; exact hs.mpr (Or.inl h)
      · right; exact hs.mpr (Or.inr (Or.inl h))
      · right; exact hs.mpr (Or.inr (Or.inr h))
    rcases hok with hl | hs
    · rw [hl]; simp only [codeBytesSpec, Nat.add_zero]; rfl
    · rw [hs]; simp only [codeBytesSpec, Nat.add_zero]; rfl
  · simp only [hMem, ↓reduceIte]
    by_cases h25 : ins.op = 25
    · simp only [h25, ↓reduceIte]
      have hok : opKind ins.op = .call := (opKind_cases_mem_call ins.op).2.2.mpr h25
      rw [hok]; dsimp only [codeBytesSpec]; rw [hd, Nat.add_zero]
    · simp only [h25, ↓reduceIte]
      obtain ⟨hl, hs, hc⟩ := opKind_cases_mem_call ins.op
      have hnotLoad : opKind ins.op ≠ .load := fun h => hMem (by have := hl.mp h; omega)
      have hnotStore : opKind ins.op ≠ .store := fun h => hMem (by have := hs.mp h; omega)
      have hnotCall : opKind ins.op ≠ .call := fun h => h25 (hc.mp h)
      cases hok : opKind ins.op with
      | load => exact absurd hok hnotLoad
      | store => exact absurd hok hnotStore
      | call => exact absurd hok hnotCall
      | jmp => dsimp only [codeBytesSpec]; rw [instrBytesSpec_mk, Nat.add_zero]
      | jnz => dsimp only [codeBytesSpec]; rw [instrBytesSpec_mk, Nat.add_zero]
      | _ => dsimp only [codeBytesSpec]; rw [Nat.add_zero]

private theorem wrapChunk_bytes_invalid {fns : List FlatFn0} {fn : FlatFn0} {pm : List Nat}
    {ins : Instr0} (hBad : instrValidRaw fns fn ins = false) :
    codeBytesSpec (emitInstr fns fn pm ins) = 5 := by
  have htrap : codeBytesSpec [mkTrap] = 5 := rfl
  simp only [emitInstr, hBad, Bool.not_false, ↓reduceIte, htrap]

private theorem fnWordOffAux_ge_acc (fns : List FlatFn0) (acc i : Nat) :
    acc ≤ fnWordOffAux fns acc i := by
  induction fns generalizing acc i with
  | nil => cases i <;> simp [fnWordOffAux]
  | cons fn rest ih =>
    cases i with
    | zero => simp [fnWordOffAux]
    | succ k =>
      simp only [fnWordOffAux]
      exact Nat.le_trans (by omega) (ih (acc + 1 + fn.code.length) k)

private theorem fnWordOffAux_add_lt {fns : List FlatFn0} {acc i j : Nat} {fni : FlatFn0}
    (hij : i < j) (hfn : getFn? fns i = some fni) :
    fnWordOffAux fns acc i + 1 + fni.code.length ≤ fnWordOffAux fns acc j := by
  induction fns generalizing acc i j with
  | nil => simp [getFn?] at hfn
  | cons fn rest ih =>
    cases i with
    | zero =>
      simp only [getFn?, Option.some.injEq] at hfn; subst hfn
      cases j with
      | zero => omega
      | succ j' =>
        simp only [fnWordOffAux]
        exact fnWordOffAux_ge_acc rest (acc + 1 + fn.code.length) j'
    | succ k =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [getFn?] at hfn
        simp only [fnWordOffAux]
        exact ih (by omega) hfn

private theorem fnWordOff_add_lt {fns : List FlatFn0} {i j : Nat} {fni : FlatFn0}
    (hij : i < j) (hfn : getFn? fns i = some fni) :
    fnWordOff fns i + 1 + fni.code.length ≤ fnWordOff fns j :=
  fnWordOffAux_add_lt hij hfn

private theorem pcOffsetAuxSpec_zero (start : Nat) (code : List Instr0) :
    pcOffsetAuxSpec start code 0 = start := by
  cases code <;> rfl

theorem instrStartOffSpec_step_raw {p : FlatMod0}
    (hm : moduleOkBool p = true) {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? p.fns fi = some fn) (hins : getInstr? fn.code pc = some ins) :
    instrStartOffSpec (sfiWrap p) fi (pc + 1) =
      instrStartOffSpec (sfiWrap p) fi pc + instrBytesSpec ins := by
  have hwrap : sfiWrap p = p := by simp [sfiWrap, hm]
  rw [hwrap]
  dsimp only [instrStartOffSpec]
  rw [hfn]; dsimp only
  exact pcOffsetAuxSpec_succ _ fn.code pc ins hins

theorem instrStartOffSpec_end_raw {p : FlatMod0}
    (hm : moduleOkBool p = true) {fi : Nat} {fn : FlatFn0} (hfn : getFn? p.fns fi = some fn) :
    instrStartOffSpec (sfiWrap p) fi fn.code.length = fnStartOffSpec (sfiWrap p) (fi + 1) := by
  have hwrap : sfiWrap p = p := by simp [sfiWrap, hm]
  rw [hwrap]
  dsimp only [instrStartOffSpec, fnStartOffSpec]
  rw [hfn]; dsimp only
  rw [pcOffsetAuxSpec_len, fnStartOffAuxSpec_succ _ _ _ _ hfn]
  simp only [fnBytesSpec]; omega

theorem instrStartOffSpec_step_wrap {p : FlatMod0} (hhdr : headerOk p = true)
    (hm : moduleOkBool p = false) {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? p.fns fi = some fn) (hins : getInstr? fn.code pc = some ins)
    (hpc : pc < fn.code.length) :
    instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) (pc + 1)) =
      instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) pc) +
        codeBytesSpec (emitInstr p.fns fn (pcMap p.fns fn) ins) := by
  have hfnW : getFn? (sfiWrap p).fns fi = some (wrapFn p.fns fn) := by
    rw [getFn?_sfiWrap hhdr, hfn]; simp [hm]
  have hTake : fn.code.take (pc + 1) = fn.code.take pc ++ [ins] := by
    have hel : fn.code[pc]? = some ins := (getInstr?_eq_getElem? fn.code pc).symm.trans hins
    rw [List.take_succ_eq_append_getElem hpc, (List.getElem?_eq_some_iff.mp hel).2]
  have hA := pcOffsetAuxSpec_emitChunkSeq_take p.fns fn (buildPcMapAux p.fns fn 0 fn.code)
    (fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec (wrapFn p.fns fn)) fn.code (pc + 1) hpc
  have hB := pcOffsetAuxSpec_emitChunkSeq_take p.fns fn (buildPcMapAux p.fns fn 0 fn.code)
    (fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec (wrapFn p.fns fn)) fn.code pc
    (Nat.le_of_lt hpc)
  dsimp only [instrStartOffSpec, pcMap]
  rw [hfnW]; dsimp only
  change pcOffsetAuxSpec (fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec (wrapFn p.fns fn))
      (wrapCodeAux p.fns fn (buildPcMapAux p.fns fn 0 fn.code) fn.code)
      (nthNat (buildPcMapAux p.fns fn 0 fn.code) (pc + 1)) =
    pcOffsetAuxSpec (fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec (wrapFn p.fns fn))
      (wrapCodeAux p.fns fn (buildPcMapAux p.fns fn 0 fn.code) fn.code)
      (nthNat (buildPcMapAux p.fns fn 0 fn.code) pc) +
    codeBytesSpec (emitInstr p.fns fn (buildPcMapAux p.fns fn 0 fn.code) ins)
  rw [hA, hB, hTake, emitChunkSeq_append, codeBytesSpec_append]
  have hsingle : codeBytesSpec (emitChunkSeq p.fns fn (buildPcMapAux p.fns fn 0 fn.code) [ins]) =
      codeBytesSpec (emitInstr p.fns fn (buildPcMapAux p.fns fn 0 fn.code) ins) := by
    simp [emitChunkSeq]
  rw [hsingle]; omega

theorem instrStartOffSpec_end_wrap {p : FlatMod0} (hhdr : headerOk p = true)
    (hm : moduleOkBool p = false) {fi : Nat} {fn : FlatFn0} (hfn : getFn? p.fns fi = some fn) :
    instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) fn.code.length) + 5 =
      fnStartOffSpec (sfiWrap p) (fi + 1) := by
  have hfnW : getFn? (sfiWrap p).fns fi = some (wrapFn p.fns fn) := by
    rw [getFn?_sfiWrap hhdr, hfn]; simp [hm]
  dsimp only [instrStartOffSpec, pcMap, fnStartOffSpec]
  rw [hfnW]; dsimp only
  rw [fnStartOffAuxSpec_succ _ _ _ _ hfnW]
  dsimp only [wrapFn, fnPrologueBytesSpec, fnBytesSpec]
  rw [pcOffsetAuxSpec_emitChunkSeq_take _ _ _ _ _ fn.code.length (Nat.le_refl _),
    List.take_length, wrapCodeAux_eq_emitChunkSeq, codeBytesSpec_append]
  have htrap : codeBytesSpec [mkTrap] = 5 := rfl
  rw [htrap]; omega

theorem instrStartOffSpec_wrap_zero {p : FlatMod0} (hhdr : headerOk p = true)
    (hm : moduleOkBool p = false) {fi : Nat} {fn : FlatFn0} (hfn : getFn? p.fns fi = some fn) :
    instrStartOffSpec (sfiWrap p) fi (nthNat (pcMap p.fns fn) 0) =
      fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn := by
  have hfnW : getFn? (sfiWrap p).fns fi = some (wrapFn p.fns fn) := by
    rw [getFn?_sfiWrap hhdr, hfn]; simp [hm]
  dsimp only [instrStartOffSpec, pcMap]
  rw [hfnW]; dsimp only
  have h0 : nthNat (buildPcMapAux p.fns fn 0 fn.code) 0 = 0 := by
    cases fn.code <;> rfl
  rw [h0, pcOffsetAuxSpec_zero]; rfl

theorem instrStartOffSpec_raw_zero {p : FlatMod0}
    (hm : moduleOkBool p = true) {fi : Nat} {fn : FlatFn0} (hfn : getFn? p.fns fi = some fn) :
    instrStartOffSpec (sfiWrap p) fi 0 =
      fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn := by
  have hwrap : sfiWrap p = p := by simp [sfiWrap, hm]
  rw [hwrap]
  dsimp only [instrStartOffSpec]
  rw [hfn]; dsimp only
  rw [pcOffsetAuxSpec_zero]

theorem instrStartOffSpec_le_total (m : FlatMod0) (fi pc : Nat) :
    instrStartOffSpec m fi pc ≤ totalBytesSpec m := by
  dsimp only [instrStartOffSpec, fnStartOffSpec, totalBytesSpec]
  cases hfn : getFn? m.fns fi with
  | none => exact fnStartOffAuxSpec_le_total jitEntryStubBytesSpec m.fns fi
  | some fn =>
    have h1 := pcOffsetAuxSpec_le_total
      (fnStartOffAuxSpec jitEntryStubBytesSpec m.fns fi + fnPrologueBytesSpec fn) fn.code pc
    have h2 : fnStartOffAuxSpec jitEntryStubBytesSpec m.fns fi + fnBytesSpec fn ≤
        jitEntryStubBytesSpec + fnsBytesSpec m.fns := by
      rw [← fnStartOffAuxSpec_succ _ _ _ _ hfn]
      exact fnStartOffAuxSpec_le_total jitEntryStubBytesSpec m.fns (fi + 1)
    dsimp only [fnStartOffSpec, fnBytesSpec] at h2 ⊢
    omega

/-! ## 3. WP Proof: `jit_x64_pass1` -/

theorem bv64_mul8_addr {base idx : BitVec 64} {n : Nat}
    (hn : idx.toNat = n) (hbd : 8 * n < 2 ^ 64) :
    base + idx * 8#64 = base + BitVec.ofNat 64 (8 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_eq_of_lt hbd]

theorem bv64_mul8_toNat {idx : BitVec 64} {n : Nat}
    (hn : idx.toNat = n) (hbd : 8 * n < 2 ^ 64) :
    (idx * 8#64).toNat = 8 * n := by
  rw [BitVec.toNat_mul, hn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt hbd]

theorem fnStartOffSpec_add_prologue_le_total {p : FlatMod0} (hhdr : headerOk p = true)
    {fi : Nat} {fn : FlatFn0} (hfn : getFn? p.fns fi = some fn) :
    fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn ≤ totalBytesSpec (sfiWrap p) := by
  have hfnW : ∃ fnW, getFn? (sfiWrap p).fns fi = some fnW ∧
      fnPrologueBytesSpec fnW = fnPrologueBytesSpec fn := by
    have h := getFn?_sfiWrap hhdr fi
    rw [hfn] at h
    by_cases hmod : moduleOkBool p = true
    · exact ⟨fn, by simpa [hmod] using h, rfl⟩
    · exact ⟨wrapFn p.fns fn, by simpa [hmod] using h, rfl⟩
  rcases hfnW with ⟨fnW, hfnW, hproEq⟩
  have h1 : fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn ≤
      fnStartOffSpec (sfiWrap p) (fi + 1) := by
    rw [fnStartOffSpec, fnStartOffSpec, fnStartOffAuxSpec_succ _ _ _ _ hfnW, ← hproEq]
    dsimp only [fnBytesSpec]; omega
  exact Nat.le_trans h1
    (fnStartOffAuxSpec_le_total jitEntryStubBytesSpec (sfiWrap p).fns (fi + 1))

private theorem instrBytesSpec_mk_lt_64 (op dst src1 src2 : Nat) :
    instrBytesSpec { op := op, dst := dst, src1 := src1, src2 := src2, imm := 0 } < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (instrBytesSpec_le_90 _) (by decide)

private theorem pass1_wrap_add2_toNat {cur : BitVec 64} {a b target bound : Nat}
    (ha64 : a < 2 ^ 64) (hb64 : b < 2 ^ 64)
    (hstep : cur.toNat + (a + b) = target) (hle : target ≤ bound) (hbd : bound < 2 ^ 40) :
    (cur + BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = target := by
  have h1 : (cur + BitVec.ofNat 64 a).toNat = cur.toNat + a := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64, Nat.add_assoc, hstep]
  exact Nat.mod_eq_of_lt (by omega)

private theorem pass1_curStart_toNat {p : FlatMod0} (hhdr : headerOk p = true)
    (htotLt : totalBytesSpec (sfiWrap p) < 2 ^ 40) {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? p.fns fi = some fn) {cur : BitVec 64}
    (hcurEq : cur.toNat = fnStartOffSpec (sfiWrap p) fi) :
    (cur + 38 + BitVec.ofNat 64 (slotDispBytesSpec fn.numArgs)).toNat =
      fnStartOffSpec (sfiWrap p) fi + fnPrologueBytesSpec fn := by
  have hfnS := fnStartOffSpec_add_prologue_le_total hhdr hfn
  have hdisp4 := slotDispBytesSpec_le_4 fn.numArgs
  dsimp only [fnPrologueBytesSpec] at hfnS ⊢
  have hc1 : (cur + (38 : BitVec 64)).toNat = cur.toNat + 38 := by
    rw [BitVec.toNat_add, show (38 : BitVec 64).toNat = 38 from rfl, hcurEq]
    exact Nat.mod_eq_of_lt (by omega)
  have hsdBv : (BitVec.ofNat 64 (slotDispBytesSpec fn.numArgs)).toNat =
      slotDispBytesSpec fn.numArgs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hc1, hsdBv, hcurEq]
  rw [show fnStartOffSpec (sfiWrap p) fi + 38 + slotDispBytesSpec fn.numArgs =
      fnStartOffSpec (sfiWrap p) fi + (38 + slotDispBytesSpec fn.numArgs) by omega]
  exact Nat.mod_eq_of_lt (by omega)

private theorem pass1_outer_fns_pres {p : FlatMod0} (htotLt : totalBytesSpec (sfiWrap p) < 2 ^ 40)
    {workWs1 workWs2 workWs3 workWsIn : List (BitVec 64)}
    {totalW wordIdx cur : BitVec 64} {fi : Nat}
    (hws2 : workWs2 = workWs1.set (1 + totalW.toNat + fi) cur)
    (hws3 : workWs3 = workWs2.set (1 + wordIdx.toNat) cur)
    (hPresHi : ∀ idx, 1 + totalW.toNat ≤ idx → workWsIn[idx]? = workWs3[idx]?)
    (hwiLtTotal : wordIdx.toNat < totalW.toNat)
    (hidx1Lt : 1 + totalW.toNat + fi < workWs1.length)
    (hcurEq : cur.toNat = fnStartOffSpec (sfiWrap p) fi)
    (hFns1 : ∀ fi', fi' < fi →
      workWs1[1 + totalW.toNat + fi']?.getD 0#64 =
        BitVec.ofNat 64 (fnStartOffSpec (sfiWrap p) fi')) :
    ∀ fi', fi' < fi + 1 →
      workWsIn[1 + totalW.toNat + fi']?.getD 0#64 =
        BitVec.ofNat 64 (fnStartOffSpec (sfiWrap p) fi') := by
  intro fi' hfi'
  rw [hPresHi _ (by omega), hws3, hws2]
  by_cases heq : fi' = fi
  · subst heq
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hidx1Lt, Option.getD_some]
    apply BitVec.eq_of_toNat_eq; rw [hcurEq, BitVec.toNat_ofNat]
    have hlt : fnStartOffSpec (sfiWrap p) fi' < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (fnStartOffAuxSpec_le_total jitEntryStubBytesSpec (sfiWrap p).fns _)
        (by dsimp only [totalBytesSpec] at htotLt; omega)
    exact (Nat.mod_eq_of_lt hlt).symm
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hFns1 fi' (by omega)

private theorem pass1_outer_code_pres {progBs : List UInt8} {p : FlatMod0}
    (hv' : CoreVM.ValidModBytes progBs p)
    {workWs1 workWs2 workWs3 workWsIn : List (BitVec 64)}
    {totalW wordIdx cur : BitVec 64} {fi : Nat} {fn : FlatFn0}
    (hws2 : workWs2 = workWs1.set (1 + totalW.toNat + fi) cur)
    (hws3 : workWs3 = workWs2.set (1 + wordIdx.toNat) cur)
    (hPresLo : ∀ idx, idx < 1 + fnWordOff p.fns fi + 1 → workWsIn[idx]? = workWs3[idx]?)
    (hwiEq : wordIdx.toNat = fnWordOff p.fns fi)
    (hfn : getFn? p.fns fi = some fn)
    (hoffLe : fnWordOff p.fns fi + 1 + fn.code.length ≤ progBs.length / 8)
    (htwNat : totalW.toNat = progBs.length / 8)
    (hCodeIn : ∀ pc', pc' < fn.code.length → ∀ ins', getInstr? fn.code pc' = some ins' →
      workWsIn[1 + fnWordOff p.fns fi + 1 + pc']?.getD 0#64 =
        BitVec.ofNat 64 (instrStartOffSpec (sfiWrap p) fi
          (if moduleOkBool p = true then pc' else nthNat (pcMap p.fns fn) pc')))
    (hCode1 : ∀ fi' fn' pc' ins', fi' < fi → getFn? p.fns fi' = some fn' →
      getInstr? fn'.code pc' = some ins' →
      workWs1[1 + fnWordOff p.fns fi' + 1 + pc']?.getD 0#64 =
        BitVec.ofNat 64 (instrStartOffSpec (sfiWrap p) fi'
          (if moduleOkBool p = true then pc' else nthNat (pcMap p.fns fn') pc'))) :
    ∀ fi' fn' pc' ins', fi' < fi + 1 → getFn? p.fns fi' = some fn' →
      getInstr? fn'.code pc' = some ins' →
      workWsIn[1 + fnWordOff p.fns fi' + 1 + pc']?.getD 0#64 =
        BitVec.ofNat 64 (instrStartOffSpec (sfiWrap p) fi'
          (if moduleOkBool p = true then pc' else nthNat (pcMap p.fns fn') pc')) := by
  intro fi' fn' pc' ins' hfi' hfn' hins'
  by_cases heq : fi' = fi
  · subst heq
    rw [hfn] at hfn'; simp only [Option.some.injEq] at hfn'; subst hfn'
    have hpc'Lt : pc' < fn.code.length :=
      (CoreVM.validModBytes_fn_props hv' hfn).2.2.2.2.2.2 pc' ins' hins' |>.1
    exact hCodeIn pc' hpc'Lt ins' hins'
  · have hltW := fnWordOff_add_lt (by omega : fi' < fi) hfn'
    have hpc'Lt : pc' < fn'.code.length :=
      (CoreVM.validModBytes_fn_props hv' hfn').2.2.2.2.2.2 pc' ins' hins' |>.1
    rw [hPresLo _ (by omega), hws3, hws2]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hCode1 fi' fn' pc' ins' (by omega) hfn' hins'

theorem jit_x64_pass1_wp (Γ : Env)
    (hLoad : Γ.Has "jit_load_le64" jitLoadLe64Spec)
    (hDisp : Γ.Has "jit_slot_disp_bytes" jitSlotDispBytesSpec)
    (hIB : Γ.Has "jit_instr_bytes" jitInstrBytesSpec)
    (hIV : Γ.Has "jit_instr_valid_raw" jitInstrValidRawSpec) :
    ∀ xs m Q X, jitX64Pass1Spec xs m Q X →
      Func.wp Γ jit_x64_pass1_body xs m Q X := by
  rintro ⟨modPtr, totalW, numFns, wrapMode, workPtr, ⟨⟩⟩ m Q X
    ⟨progBs, p, workWs, R, hv, htw, hnf, hwm, hwLen, hwBound, hm, hQ⟩
  unfold Func.wp jit_x64_pass1_body
  have hhdr : headerOk p = true := hv.2.2
  have hv' := (validHeaderMod_eq_coreVM' progBs p).mp hv
  have hvp := CoreVM.validModBytes_props hv'
  have hlenLt : progBs.length < maxArenaLen := hvp.1
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have htotLt : totalBytesSpec (sfiWrap p) < 2 ^ 40 := totalBytesSpec_sfiWrap_lt_2_40 hv
  have hnf32 : p.fns.length < u32Mod := hvp.2.2.2.2.2.2.2.2.1
  have hnfNat : numFns.toNat = p.fns.length := by
    rw [hnf, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnf32; omega)
  have htwLt : progBs.length / 8 < 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have htwNat : totalW.toNat = progBs.length / 8 := by
    rw [htw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt htwLt
  let wrapPcOf (fn : FlatFn0) (pc : Nat) : Nat :=
    if moduleOkBool p = true then pc else nthNat (pcMap p.fns fn) pc
  let InvOut : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (cur, wordIdx, fi, ()) m' =>
    ∃ workWs',
      workWs'.length = workWs.length ∧
      fi.toNat ≤ p.fns.length ∧
      wordIdx.toNat = fnWordOff p.fns fi.toNat ∧
      cur.toNat = fnStartOffSpec (sfiWrap p) fi.toNat ∧
      (∀ fi', fi' < fi.toNat →
        workWs'[1 + totalW.toNat + fi']?.getD 0#64 =
          BitVec.ofNat 64 (fnStartOffSpec (sfiWrap p) fi')) ∧
      (∀ fi' fn' pc' ins', fi' < fi.toNat →
        getFn? p.fns fi' = some fn' →
        getInstr? fn'.code pc' = some ins' →
        workWs'[1 + fnWordOff p.fns fi' + 1 + pc']?.getD 0#64 =
          BitVec.ofNat 64 (instrStartOffSpec (sfiWrap p) fi' (wrapPcOf fn' pc'))) ∧
      (Eq (progBs.At modPtr) ⋆ array64 workPtr workWs' ⋆ R) m'
  refine wp_loop_inv InvOut (fun (_, _, fi, ()) _ => p.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (cur, wordIdx, fi, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨workWs, rfl, Nat.zero_le _, ?_, ?_, fun fi' h => absurd h (Nat.not_lt_zero _),
      fun fi' _ _ _ h => absurd h (Nat.not_lt_zero _), hm⟩
    · rw [show (2 : BitVec 64).toNat = 2 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
        fnWordOff_eq_coreVM', CoreVM.fnWordOff_zero]
    · rw [show (159 : BitVec 64).toNat = 159 from rfl,
        show (0 : BitVec 64).toNat = 0 from rfl]
      dsimp only [fnStartOffSpec]
      cases (sfiWrap p).fns <;> rfl
  · rcases hInv with ⟨workWs1, hLen1, hfiLe, hwiEq, hcurEq, hFns1, hCode1, hm1⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < p.fns.length := by
        have hc : fi.toNat < numFns.toNat := by
          clear InvOut ih hFns1 hCode1 hcurEq hwiEq; assumption
        omega
      obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt hfiLt
      have hfnProps := CoreVM.validModBytes_fn_props hv' hfn
      obtain ⟨hnaNr, hnrMax, hoffLe, hna, hnr, hcl, hcode⟩ := hfnProps
      rw [← fnWordOff_eq_coreVM'] at hoffLe hna hnr hcl hcode
      rw [bytesToNats_eq_coreVM'] at hna hnr hcl hcode
      have hnr256 : fn.numRegs < 256 := by dsimp only [maxRegs] at hnrMax; omega
      have hna256 : fn.numArgs < 256 := by omega
      have hna64 : fn.numArgs < 2 ^ 64 := by omega
      have hnr64 : fn.numRegs < 2 ^ 64 := by omega
      have hcl64 : fn.code.length < 2 ^ 64 := by omega
      have htwFnLt := fnWordOff_lt_totalW hv hfiLt
      have hidx1Lt : 1 + totalW.toNat + fi.toNat < workWs1.length := by omega
      have hidx1To : (1#64 + totalW + fi).toNat = 1 + totalW.toNat + fi.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine wp_store_array64_mid2 (bv64_mul8_addr hidx1To (by omega)) hidx1Lt hm1 fun m2 hm2 => ?_
      let workWs2 := workWs1.set (1 + totalW.toNat + fi.toNat) cur
      have hLen2 : workWs2.length = workWs.length := by simp [workWs2, hLen1]
      have hidx2Lt : 1 + wordIdx.toNat < workWs2.length := by omega
      have hidx2To : (1#64 + wordIdx).toNat = 1 + wordIdx.toNat := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine wp_store_array64_mid2 (bv64_mul8_addr hidx2To (by omega)) hidx2Lt hm2 fun m3 hm3 => ?_
      let workWs3 := workWs2.set (1 + wordIdx.toNat) cur
      have hLen3 : workWs3.length = workWs.length := by simp [workWs3, hLen2]
      have hbd8 : 8 * fnWordOff p.fns fi.toNat + 8 ≤ progBs.length := by omega
      refine wp_call_jit_load_le64 hLoad progBs (array64 workPtr workWs3 ⋆ R) modPtr
        (8 * fnWordOff p.fns fi.toNat) rfl (bv64_mul8_toNat hwiEq (by omega)) hfit hbd8
        (sep_focus_1_of_2 hm3) fun hdrBv hhdrDef => by
        c0_hfast_nogrp_nobound
        have hnaBv : (hdrBv &&& 0xFF) = BitVec.ofNat 64 fn.numArgs := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_and_u8_toNat', hhdrDef, hna, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hna64]
        have hnrBv : (hdrBv >>> 8 &&& 0xFF) = BitVec.ofNat 64 fn.numRegs := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_shr8_u8_toNat', hhdrDef, hnr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnr64]
        have hclVal : (hdrBv >>> 32).toNat = fn.code.length := by
          rw [bv64_lshr32_toNat', hhdrDef]; exact hcl
        refine wp_call_jit_slot_disp hDisp ?_
        simp only [Arg.val, show (hdrBv &&& 0xFF).toNat = fn.numArgs by
          rw [bv64_and_u8_toNat', hhdrDef]; exact hna]
        let curStart := cur + 38 + BitVec.ofNat 64 (slotDispBytesSpec fn.numArgs)
        have hCurStart : curStart.toNat =
            fnStartOffSpec (sfiWrap p) fi.toNat + fnPrologueBytesSpec fn :=
          pass1_curStart_toNat hhdr htotLt hfn hcurEq
        let codeStart := wordIdx + 1#64
        have hcsEq : codeStart.toNat = fnWordOff p.fns fi.toNat + 1 := by
          dsimp only [codeStart]
          rw [BitVec.toNat_add, hwiEq, show (1#64 : BitVec 64).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (by omega)
        let InvIn : Tup Val [i64, i64] → Mem 64 → Prop := fun (curIn, pc, ()) mIn =>
          ∃ workWsIn,
            workWsIn.length = workWs.length ∧
            pc.toNat ≤ fn.code.length ∧
            curIn.toNat = instrStartOffSpec (sfiWrap p) fi.toNat (wrapPcOf fn pc.toNat) ∧
            (∀ idx, idx < 1 + fnWordOff p.fns fi.toNat + 1 →
              workWsIn[idx]? = workWs3[idx]?) ∧
            (∀ idx, 1 + totalW.toNat ≤ idx →
              workWsIn[idx]? = workWs3[idx]?) ∧
            (∀ pc', pc' < pc.toNat → ∀ ins', getInstr? fn.code pc' = some ins' →
              workWsIn[1 + fnWordOff p.fns fi.toNat + 1 + pc']?.getD 0#64 =
                BitVec.ofNat 64 (instrStartOffSpec (sfiWrap p) fi.toNat (wrapPcOf fn pc'))) ∧
            (Eq (progBs.At modPtr) ⋆ array64 workPtr workWsIn ⋆ R) mIn
        sym => fsteps; ftactic =>
        refine wp_loop_inv InvIn (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
          (fun J2 hJ2 => ?_) (fun J2 (curIn, pc, ()) mIn hInvIn ihIn => ?_)
        · apply hJ2
          dsimp only [InvIn]
          refine ⟨workWs3, hLen3, Nat.zero_le _, ?_, fun _ _ => rfl, fun _ _ => rfl,
            fun _ h => absurd h (Nat.not_lt_zero _), hm3⟩
          change curStart.toNat =
            instrStartOffSpec (sfiWrap p) fi.toNat (wrapPcOf fn (0 : BitVec 64).toNat)
          rw [show (0 : BitVec 64).toNat = 0 from rfl, hCurStart]
          dsimp only [wrapPcOf]
          by_cases hmod : moduleOkBool p = true
          · simp only [hmod, ↓reduceIte, instrStartOffSpec_raw_zero hmod hfn]
          · have hmodF : moduleOkBool p = false := Bool.eq_false_iff.mpr hmod
            simp only [hmodF, Bool.false_eq_true, ↓reduceIte,
              instrStartOffSpec_wrap_zero hhdr hmodF hfn]
        · rcases hInvIn with
            ⟨workWsIn, hLenIn, hpcLe, hcurInEq, hPresLo, hPresHi, hCodeIn, hmIn⟩
          rw [Blocks.get_here]
          c0_hfast_nogrp_nobound
          · have hpcLt : pc.toNat < fn.code.length := by
              have hc : pc.toNat < (hdrBv >>> 32).toNat := by
                clear InvOut InvIn ih ihIn hFns1 hCode1 hPresLo hPresHi hCodeIn hcurInEq; assumption
              omega
            obtain ⟨ins, hins⟩ := CoreVM.getInstr?_exists_of_lt hpcLt
            have hwiLt : 1 + fnWordOff p.fns fi.toNat + 1 + pc.toNat < workWsIn.length := by omega
            have hwiTo1 : (codeStart + pc).toNat = fnWordOff p.fns fi.toNat + 1 + pc.toNat := by
              rw [BitVec.toNat_add, hcsEq, Nat.mod_eq_of_lt (by omega)]
            have hwiTo2 : (1#64 + (codeStart + pc)).toNat =
                1 + fnWordOff p.fns fi.toNat + 1 + pc.toNat := by
              rw [BitVec.toNat_add, hwiTo1, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]; omega
            refine wp_store_array64_mid2 (bv64_mul8_addr hwiTo2 (by omega)) hwiLt hmIn
              fun mIn2 hmIn2 => ?_
            dsimp only [Arg.val] at hmIn2
            let workWsNext := workWsIn.set (1 + fnWordOff p.fns fi.toNat + 1 + pc.toNat) curIn
            have hbdW : 8 * (fnWordOff p.fns fi.toNat + 1 + pc.toNat) + 8 ≤ progBs.length := by
              omega
            refine wp_call_jit_load_le64 hLoad progBs (array64 workPtr workWsNext ⋆ R) modPtr
              (8 * (fnWordOff p.fns fi.toNat + 1 + pc.toNat)) rfl
              (bv64_mul8_toNat hwiTo1 (by omega))
              hfit hbdW (sep_focus_1_of_2 hmIn2) fun wBv hwDef => ?_
            c0_hfast_nogrp_nobound
            have hwDec : decodeInstr0 wBv.toNat = ins := by
              rw [hwDef]; exact (hcode pc.toNat ins hins).2
            have hpcNext : (pc + 1).toNat = pc.toNat + 1 := by
              rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
              exact Nat.mod_eq_of_lt (by omega)
            have hstepInv : ∀ curNext mNext,
                curNext.toNat = instrStartOffSpec (sfiWrap p) fi.toNat
                  (wrapPcOf fn (pc.toNat + 1)) →
                (Eq (progBs.At modPtr) ⋆ array64 workPtr workWsNext ⋆ R) mNext →
                InvIn (curNext, pc + 1, ()) mNext := by
              intro curNext mNext hcn hmNext
              refine ⟨workWsNext, by simp [workWsNext, hLenIn], by rw [hpcNext]; omega,
                by rw [hpcNext]; exact hcn, ?_, ?_, ?_, hmNext⟩
              · intro idx hidx
                rw [List.getElem?_set_ne (by omega), hPresLo idx hidx]
              · intro idx hidx
                rw [List.getElem?_set_ne (by omega), hPresHi idx hidx]
              · intro pc' hpc' ins' hins'
                rw [hpcNext] at hpc'
                by_cases heq : pc' = pc.toNat
                · subst heq
                  rw [List.getElem?_set_self hwiLt]
                  simp only [Option.getD_some]
                  apply BitVec.eq_of_toNat_eq
                  rw [hcurInEq, BitVec.toNat_ofNat]
                  have hlt : instrStartOffSpec (sfiWrap p) fi.toNat
                      (wrapPcOf fn pc.toNat) < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt (instrStartOffSpec_le_total _ _ _) (by omega)
                  exact (Nat.mod_eq_of_lt hlt).symm
                · rw [List.getElem?_set_ne (by omega)]
                  exact hCodeIn pc' (by omega) ins' hins'
            let PNextCur : Tup Val [i64] → Mem 64 → Prop := fun (curNext, ()) mNext =>
              curNext.toNat = instrStartOffSpec (sfiWrap p) fi.toNat
                (wrapPcOf fn (pc.toNat + 1)) ∧
              (Eq (progBs.At modPtr) ⋆ array64 workPtr workWsNext ⋆ R) mNext
            refine wp_join_group PNextCur (fun Jg (curNext, ()) mNext hJg => ?_) (fun Jg hJg => ?_)
            · rcases hJg with ⟨hcn, hmNext⟩; rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              exact ihIn _ _ (by dsimp only; rw [hpcNext]; omega)
                (hstepInv curNext mNext hcn hmNext)
            · by_cases hmod : moduleOkBool p = true
              · have hwm0 : wrapMode = 0#64 := by simp [hwm, hmod]
                c0_hfast_nogrp_nobound
                · refine wp_call_jit_instr_bytes hIB ?_
                  c0_hfast_nogrp_nobound
                  apply hJg
                  refine ⟨?_, hmIn2⟩
                  · have hstepR := instrStartOffSpec_step_raw hmod hfn hins
                    have hleTot : instrStartOffSpec (sfiWrap p) fi.toNat (pc.toNat + 1) ≤
                        totalBytesSpec (sfiWrap p) := instrStartOffSpec_le_total _ _ _
                    have hdecT := instrBytesSpec_decode_trunc wBv
                    rw [hwDec] at hdecT
                    dsimp only [wrapPcOf]
                    simp only [hmod, ↓reduceIte, Arg.val]
                    have hcurRaw : instrStartOffSpec (sfiWrap p) fi.toNat
                        (wrapPcOf fn pc.toNat) = curIn.toNat := hcurInEq.symm
                    dsimp only [wrapPcOf] at hcurRaw
                    simp only [hmod, ↓reduceIte] at hcurRaw
                    have hib90 := instrBytesSpec_le_90 ins
                    have hib64 : instrBytesSpec ins < 2 ^ 64 := by omega
                    rw [BitVec.toNat_add, hdecT, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hib64, ← hcurRaw, ← hstepR]
                    exact Nat.mod_eq_of_lt (by omega)
                · exact absurd (by assumption : wrapMode ≠ 0#64) (by simp [hwm0])
              · have hmodF : moduleOkBool p = false := Bool.eq_false_iff.mpr hmod
                have hwm1 : wrapMode = 1#64 := by simp [hwm, hmodF]
                c0_hfast_nogrp_nobound
                · exact absurd (by assumption : wrapMode = 0#64) (by simp [hwm1])
                · refine wp_join_group PNextCur
                    (fun Js1 (cn, ()) m1 h1 => by
                      rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJg _ _ h1)
                    fun Js1 hJs1 => ?_
                  refine wp_call_jit_instr_valid_raw hIV progBs p fn
                    (array64 workPtr workWsNext ⋆ R) hv hnr64 hcl64 ?_ ?_ ?_ ?_ ?_
                  · exact hnf
                  · simpa only [Arg.val] using hnrBv
                  · apply BitVec.eq_of_toNat_eq
                    unfold Arg.val; dsimp only
                    rw [hclVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl64]
                  · exact sep_focus_1_of_2 hmIn2
                  have hstepW := instrStartOffSpec_step_wrap hhdr hmodF hfn hins hpcLt
                  have hcurW : instrStartOffSpec (sfiWrap p) fi.toNat
                      (nthNat (pcMap p.fns fn) pc.toNat) = curIn.toNat := by
                    have h := hcurInEq.symm
                    simp only [wrapPcOf, hmodF, Bool.false_eq_true, ↓reduceIte] at h
                    exact h
                  have hleTot : instrStartOffSpec (sfiWrap p) fi.toNat
                      (nthNat (pcMap p.fns fn) (pc.toNat + 1)) ≤ totalBytesSpec (sfiWrap p) :=
                    instrStartOffSpec_le_total _ _ _
                  by_cases hvalid : instrValidRaw p.fns fn ins = true
                  · have hvalidW : instrValidRaw p.fns fn (decodeInstr0 wBv.toNat) = true := by
                      rw [hwDec]; exact hvalid
                    unfold Arg.val; dsimp only
                    simp only [hvalidW, ↓reduceIte]
                    have hchunk := wrapChunk_bytes_eq (fns := p.fns) (fn := fn)
                      (pm := pcMap p.fns fn) hvalidW
                    rw [hwDec] at hchunk
                    c0_hfast_nogrp_nobound
                    · exact absurd (by assumption : (1 : BitVec 64) = 0) (by decide)
                    · refine wp_join_group PNextCur
                        (fun Js2 (cn, ()) m2 h2 => by
                          rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJs1 _ _ h2)
                        fun Js2 hJs2 => ?_
                      let PNotMem : Tup Val [] → Mem 64 → Prop := fun _ m3 =>
                        ¬ (17 ≤ (wBv &&& 0xFF).toNat ∧ (wBv &&& 0xFF).toNat ≤ 22) ∧ m3 = mIn2
                      refine wp_join_group PNotMem (fun Js3 _ m3 h3 => ?_) (fun Js3 hJs3 => ?_)
                      · rcases h3 with ⟨hNotMem, hmEq3⟩; subst hmEq3; rw [Blocks.get_here]
                        have hNotMemF : (17 ≤ (wBv &&& 0xFF).toNat ∧
                            (wBv &&& 0xFF).toNat ≤ 22) = False := eq_false hNotMem
                        refine wp_join_group PNextCur
                          (fun Js4 (cn, ()) m4 h4 => by
                            rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJs2 _ _ h4)
                          fun Js4 hJs4 => ?_
                        by_cases h25 : (wBv &&& 0xFF).toNat = 25
                        · have h25Bv : (wBv &&& 0xFF) = (25 : BitVec 64) := by bv_omega
                          simp only [h25, show (17 ≤ 25 ∧ 25 ≤ 22) = False by decide,
                            ↓reduceIte] at hchunk
                          c0_hfast_nogrp_nobound
                          · refine wp_call_jit_instr_bytes hIB ?_
                            c0_hfast_nogrp_nobound
                            apply hJs4; refine ⟨?_, hmIn2⟩
                            simp only [wrapPcOf, hmodF, Bool.false_eq_true,
                              ↓reduceIte, Arg.val, h25]
                            exact pass1_wrap_add2_toNat (a := 10) (by decide)
                              (instrBytesSpec_mk_lt_64 _ _ _ _)
                              (by rw [← hchunk, ← hcurW, ← hstepW]) hleTot htotLt
                          · exact absurd h25Bv (by assumption)
                        · have hne25Bv : (wBv &&& 0xFF) ≠ (25 : BitVec 64) := fun h =>
                            h25 (by bv_omega)
                          simp only [hNotMemF, ↓reduceIte, h25] at hchunk
                          c0_hfast_nogrp_nobound
                          · exact absurd (by assumption : (wBv &&& 0xFF) = (25 : BitVec 64))
                              hne25Bv
                          · refine wp_call_jit_instr_bytes hIB ?_
                            c0_hfast_nogrp_nobound
                            apply hJs4; refine ⟨?_, hmIn2⟩
                            simp only [wrapPcOf, hmodF, Bool.false_eq_true, ↓reduceIte, Arg.val]
                            have hib2_64 := instrBytesSpec_mk_lt_64
                              (wBv &&& 0xFF).toNat (wBv >>> 8 &&& 0xFF).toNat
                              (wBv >>> 16 &&& 0xFF).toNat (wBv >>> 24 &&& 0xFF).toNat
                            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hib2_64]
                            rw [← hchunk, ← hcurW, ← hstepW]
                            exact Nat.mod_eq_of_lt (by omega)
                      · c0_hfast_nogrp_nobound
                        · have hMem : 17 ≤ (wBv &&& 0xFF).toNat ∧
                              (wBv &&& 0xFF).toNat ≤ 22 := by
                            clear ih ihIn hchunk hstepW hcurW hFns1 hCode1
                              hPresLo hPresHi hCodeIn
                            have hle17 : (17 : BitVec 64) ≤ wBv &&& 0xFF := by assumption
                            have hle22 : wBv &&& 0xFF ≤ (22 : BitVec 64) := by assumption
                            bv_omega
                          have hMemT : (17 ≤ (wBv &&& 0xFF).toNat ∧
                              (wBv &&& 0xFF).toNat ≤ 22) = True := eq_true hMem
                          simp only [hMemT, ↓reduceIte] at hchunk
                          refine wp_call_jit_instr_bytes hIB ?_
                          c0_hfast_nogrp_nobound
                          refine wp_call_jit_instr_bytes hIB ?_
                          c0_hfast_nogrp_nobound
                          apply hJs2; refine ⟨?_, hmIn2⟩
                          simp only [wrapPcOf, hmodF, Bool.false_eq_true, ↓reduceIte, Arg.val]
                          exact pass1_wrap_add2_toNat (instrBytesSpec_mk_lt_64 _ _ _ _)
                            (instrBytesSpec_mk_lt_64 _ _ _ _)
                            (by
                              have h0a : (0 : BitVec 64).toNat = 0 := rfl
                              have h27 : (27 : BitVec 64).toNat = 27 := rfl
                              rw [h0a, h27, ← hchunk, ← hcurW, ← hstepW]) hleTot htotLt
                        · have hneg : ¬ wBv &&& 0xFF ≤ (22 : BitVec 64) := by assumption
                          exact hJs3 () _ ⟨fun ⟨_, h2⟩ =>
                            absurd (by bv_omega : wBv &&& 0xFF ≤ (22 : BitVec 64)) hneg, rfl⟩
                        · have hneg : ¬ (17 : BitVec 64) ≤ wBv &&& 0xFF := by assumption
                          exact hJs3 () _ ⟨fun ⟨h1, _⟩ =>
                            absurd (by bv_omega : (17 : BitVec 64) ≤ wBv &&& 0xFF) hneg, rfl⟩
                  · have hvalidF : instrValidRaw p.fns fn ins = false :=
                      Bool.eq_false_iff.mpr hvalid
                    have hvalidW : instrValidRaw p.fns fn (decodeInstr0 wBv.toNat) = false := by
                      rw [hwDec]; exact hvalidF
                    unfold Arg.val; dsimp only
                    simp only [hvalidW, Bool.false_eq_true, ↓reduceIte]
                    have hchunk := wrapChunk_bytes_invalid (fns := p.fns) (fn := fn)
                      (pm := pcMap p.fns fn) hvalidF
                    c0_hfast_nogrp_nobound
                    · apply hJs1; refine ⟨?_, hmIn2⟩
                      simp only [wrapPcOf, hmodF, Bool.false_eq_true, ↓reduceIte]
                      rw [BitVec.toNat_add, show (5 : BitVec 64).toNat = 5 from rfl,
                        ← hchunk, ← hcurW, ← hstepW]
                      exact Nat.mod_eq_of_lt (by omega)
                    · exact absurd (by assumption : (0 : BitVec 64) ≠ 0) (by decide)
          · have hpcEnd : pc.toNat = fn.code.length := by
              have hc : ¬ pc.toNat < (hdrBv >>> 32).toNat := by
                clear InvOut InvIn ih ihIn hFns1 hCode1 hPresLo hPresHi hCodeIn hcurInEq; assumption
              omega
            let PAfterTrap : Tup Val [i64] → Mem 64 → Prop := fun (curFnEnd, ()) mAfter =>
              curFnEnd.toNat = fnStartOffSpec (sfiWrap p) (fi.toNat + 1) ∧
              (Eq (progBs.At modPtr) ⋆ array64 workPtr workWsIn ⋆ R) mAfter
            refine wp_join_group PAfterTrap (fun Jt (curFnEnd, ()) mAfter hJt => ?_)
              (fun Jt hJt => ?_)
            · rcases hJt with ⟨hce, hmAfter⟩; rw [Blocks.get_here]
              c0_hfast_nogrp_nobound
              have hwiNext : (codeStart + (hdrBv >>> 32)).toNat =
                  fnWordOff p.fns (fi.toNat + 1) := by
                rw [BitVec.toNat_add, hcsEq, hclVal, Nat.mod_eq_of_lt (by omega)]
                simp only [fnWordOff_eq_coreVM']
                exact (CoreVM.fnWordOff_succ p.fns fi.toNat fn hfn).symm
              have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              refine ih (curFnEnd, codeStart + (hdrBv >>> 32), fi + 1, ()) mAfter
                (by dsimp only; rw [hfiNext]; omega)
                ⟨workWsIn, hLenIn, by rw [hfiNext]; omega,
                 by dsimp only [codeStart] at hwiNext ⊢; rw [hwiNext, hfiNext],
                 by rw [hfiNext]; exact hce,
                 by simpa only [hfiNext] using
                   pass1_outer_fns_pres htotLt rfl rfl hPresHi (by omega) hidx1Lt hcurEq hFns1,
                 by simpa only [hfiNext] using
                   pass1_outer_code_pres hv' rfl rfl hPresLo hwiEq hfn hoffLe htwNat
                     (fun pc' hpc' ins' hins' => hCodeIn pc' (hpcEnd ▸ hpc') ins' hins')
                     hCode1,
                 hmAfter⟩
            · by_cases hmod : moduleOkBool p = true
              · have hwm0 : wrapMode = 0#64 := by simp [hwm, hmod]
                c0_hfast_nogrp_nobound
                · exact absurd (by assumption : wrapMode ≠ 0#64) (by simp [hwm0])
                · apply hJt; refine ⟨?_, hmIn⟩
                  rw [hcurInEq, hpcEnd]
                  dsimp only [wrapPcOf]; simp only [hmod, ↓reduceIte]
                  exact instrStartOffSpec_end_raw hmod hfn
              · have hmodF : moduleOkBool p = false := Bool.eq_false_iff.mpr hmod
                have hwm1 : wrapMode = 1#64 := by simp [hwm, hmodF]
                c0_hfast_nogrp_nobound
                · apply hJt; refine ⟨?_, hmIn⟩
                  have hStep := instrStartOffSpec_end_wrap hhdr hmodF hfn
                  have hleTot : fnStartOffSpec (sfiWrap p) (fi.toNat + 1) ≤
                      totalBytesSpec (sfiWrap p) :=
                    fnStartOffAuxSpec_le_total jitEntryStubBytesSpec (sfiWrap p).fns _
                  rw [BitVec.toNat_add, show (5 : BitVec 64).toNat = 5 from rfl, hcurInEq, hpcEnd]
                  simp only [wrapPcOf, hmodF, Bool.false_eq_true, ↓reduceIte]
                  rw [hStep]
                  exact Nat.mod_eq_of_lt (by omega)
                · exact absurd (by assumption : wrapMode = 0#64) (by simp [hwm1])
    · have hfiEnd : fi.toNat = p.fns.length := by
        have hc : ¬ fi.toNat < numFns.toNat := by
          clear InvOut ih hFns1 hCode1 hcurEq hwiEq; assumption
        omega
      c0_hfast_nogrp_nobound
      have hcurTarget : cur = BitVec.ofNat 64 (totalBytesSpec (sfiWrap p)) := by
        apply BitVec.eq_of_toNat_eq
        rw [hcurEq, hfiEnd, ← sfiWrap_fns_length hhdr, fnStartOffSpec_len, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hcurTarget]
      apply hQ workWs1 m' hLen1
      · refine ⟨by omega, ?_, ?_⟩
        · intro fi' hfi'
          have := hFns1 fi' (by omega)
          rw [htwNat] at this; exact this
        · intro fi' fn' pc' ins' hfn' hins'
          have hfi'Lt : fi' < p.fns.length := CoreVM.getFn?_lt_length hfn'
          exact hCode1 fi' fn' pc' ins' (hfiEnd ▸ hfi'Lt) hfn' hins'
      · exact hm1
