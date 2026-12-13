/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Program
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.EmitC0ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.FlatLemmas

/-!
# Pass-1, Pass-2, Top-Level Emitter WP Proofs & `ModuleOk` (`JitWpX64.EmitC0ProofsDriver`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Strictly linear `O(total_words)` layout & offset identities (`fnWordOff_eq_add_fnInstrOff`,
   `validModBytes_totalWords_eq`, `wpTotalBytesSpec_lt_2_40`).
2. FrameCalc WP proofs for `wp_x64_pass1`, `wp_x64_pass2`, and `jitwpx64_emit` (covering all 5
   status codes `0/1/2/3/4` and 4-word `JitEmitMeta` in `work[0..3]`).
3. Closed `jitWpX64EmitMod_ok : ModuleOk jitWpX64EmitEnv jitWpX64Emit_module` composing the 3
   reused `CoreVM` wire helpers (`lqb0_load_le`, `lqb0_store_le`, `lqb0_validate_mod`) with all 14
   Mode-V x86-64 backend functions, audited with `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open scoped LeanQbe.T.FC

public section

/-! ## 1. `wp_call_*` Combinators & Separation Helpers -/

private theorem bv64_and_u32_toNat (w : BitVec 64) :
    (w &&& 0xFFFFFFFF).toNat = w.toNat % u32Mod := by
  have h : (w &&& 0xFFFFFFFF).toNat = w.toNat % 2 ^ 32 := by
    rw [BitVec.toNat_and, show (0xFFFFFFFF : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  simpa [u32Mod] using h

private theorem bv64_lshr32_toNat (w : BitVec 64) :
    (w >>> 32).toNat = (Nat.shiftRight w.toNat 32) % u32Mod := by
  rw [BitVec.toNat_ushiftRight,
    show Nat.shiftRight w.toNat 32 = w.toNat >>> 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hlt : w.toNat / 2 ^ 32 < u32Mod := by unfold u32Mod; omega
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem bv64_and_u8_toNat (w : BitVec 64) : (w &&& 0xFF).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shr8_u8_toNat (w : BitVec 64) :
    (w >>> 8 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 8) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_shr16_u8_toNat (w : BitVec 64) :
    (w >>> 16 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 16) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_shr24_u8_toNat (w : BitVec 64) :
    (w >>> 24 &&& 0xFF).toNat = (Nat.shiftRight w.toNat 24) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem bv64_lshr3_toNat (w : BitVec 64) : (w >>> 3).toNat = w.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_mul8_addr {base idx : BitVec 64} {n : Nat}
    (hn : idx.toNat = n) (hbd : 8 * n < 2 ^ 64) :
    base + idx * 8#64 = base + BitVec.ofNat 64 (8 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm, Nat.mod_eq_of_lt hbd]

private theorem bv64_mul8_toNat {idx : BitVec 64} {n : Nat}
    (hn : idx.toNat = n) (hbd : 8 * n < 2 ^ 64) :
    (idx * 8#64).toNat = 8 * n := by
  rw [BitVec.toNat_mul, hn, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mul_comm, Nat.mod_eq_of_lt hbd]

private theorem sep_focus_1_of_2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (P ⋆ (Q ⋆ R)) m := by
  rw [sep_assoc] at h; exact h

private theorem sep_swap2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q ⋆ R) m) : (Q ⋆ (P ⋆ R)) m := by
  rw [sep_comm P Q, sep_assoc] at h; exact h

private theorem sep_unswap2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (Q ⋆ (P ⋆ R)) m) : (P ⋆ Q ⋆ R) m := by
  rw [← sep_assoc, sep_comm Q P] at h; exact h

private theorem sep_focus_1_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ ((B ⋆ C) ⋆ D)) m := by
  rw [sep_assoc A B C, sep_assoc] at h; exact h

private theorem sep_focus_2_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (B ⋆ ((A ⋆ C) ⋆ D)) m := by
  rw [sep_comm A B, sep_assoc B A C, sep_assoc] at h; exact h

private theorem sep_unfocus_2_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ ((A ⋆ C) ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  rw [← sep_assoc, ← sep_assoc B A C, sep_comm B A] at h; exact h

private theorem sep_focus_3_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (C ⋆ ((A ⋆ B) ⋆ D)) m :=
  sep_swap2 h

private theorem sep_unfocus_3_of_3 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ ((A ⋆ B) ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m :=
  sep_unswap2 h

private theorem sep_focus_13_of_4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D) m) : (A ⋆ C ⋆ (B ⋆ D)) m := by
  rw [sep_assoc A B C, sep_comm B C, ← sep_assoc A C B, sep_assoc (A ⋆ C) B D] at h
  exact h

private theorem sep_unfocus_13_of_4 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ (B ⋆ D)) m) : (A ⋆ B ⋆ C ⋆ D) m := by
  rw [← sep_assoc (A ⋆ C) B D, sep_assoc A C B, sep_comm C B, ← sep_assoc A B C] at h
  exact h

private theorem wp_store_array64_mid2 {Γ : Env} {P R : Mem 64 → Prop} {base : BitVec 64}
    {xs : List (BitVec 64)} {i : Nat} {v a : Arg Val i64} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (P ⋆ array64 base xs ⋆ R) m)
    (hk : ∀ m', (P ⋆ array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array64 heq hi (sep_swap2 hm) fun m' hm' => hk m' (sep_unswap2 hm')

private theorem wp_load_array64_mid3 {Γ : Env} {A B D : Mem 64 → Prop} {base : BitVec 64}
    {xs : List (BitVec 64)} {i : Nat} {a : Arg Val i64} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ B ⋆ array64 base xs ⋆ D) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_load_array64 heq hi (sep_focus_3_of_3 hm) hk

private theorem wp_store_array64_mid3 {Γ : Env} {A B D : Mem 64 → Prop} {base : BitVec 64}
    {xs : List (BitVec 64)} {i : Nat} {v a : Arg Val i64} {m : Mem 64}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ B ⋆ array64 base xs ⋆ D) m)
    (hk : ∀ m', (A ⋆ B ⋆ array64 base (xs.set i v.val) ⋆ D) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array64 heq hi (sep_focus_3_of_3 hm) fun m' hm' => hk m' (sep_unfocus_3_of_3 hm')

private theorem wp_call_lqb0_load_le8 {Γ : Env} (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aBuf aOff aW : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (bs : List UInt8) (R : Mem 64 → Prop) (bufPtr : BitVec 64) (off : Nat)
    (hptr : aBuf.val = bufPtr) (hoff : aOff.val.toNat = off) (hw8 : aW.val.toNat = 8)
    (hfit : bs.length ≤ 2 ^ 64) (hbd : off + 8 ≤ bs.length)
    (hm : (Eq (bs.At bufPtr) ⋆ R) m)
    (hk : ∀ (v : BitVec 64), v.toNat = loadLE (CoreVM.bytesToNats bs) off 8 →
      wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lqb0_load_le" (aBuf, aOff, aW, ()) k)
      m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hLoad (aBuf.val, aOff.val, aW.val, ()) m _ X
    ⟨bs, R, hfit, by omega, by omega, hptr ▸ hm, ?_⟩
  have hlt : loadLE (CoreVM.bytesToNats bs) off 8 < 2 ^ 64 := CoreVM.loadLE_lt _ _ 8
  rw [hoff, hw8]
  exact hk (BitVec.ofNat 64 (loadLE (CoreVM.bytesToNats bs) off 8))
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])

private theorem wp_call_lqb0_validate_mod {Γ : Env}
    (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aMod aLen : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : progBs.length = aLen.val.toNat)
    (hm : (Eq (progBs.At aMod.val) ⋆ R) m)
    (hOk : ∀ m0, ValidModBytes progBs m0 → wp Γ Q X (k (1#64, ())) m)
    (hBad : (∀ m0, ¬ ValidModBytes progBs m0) → wp Γ Q X (k (0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "lqb0_validate_mod" (aMod, aLen, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hVal _ m _ X ⟨progBs, R, hlen, hm, hOk, hBad⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_wp_emit_entry_stub {Γ : Env}
    (hES : Γ.Has "wp_emit_entry_stub" wpEmitEntryStubSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aOutLen : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : outBs.length < 2 ^ 64) (hfit : wpEntryStubBytesSpec ≤ outBs.length)
    (hm : (Eq (outBs.At aOut.val) ⋆ R) m)
    (hk : ∀ m',
      (Eq ((wpSpliceBytes outBs 0 (wpSpecEntryStubBytes aOutLen.val.toNat)).At aOut.val) ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 wpEntryStubBytesSpec, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "wp_emit_entry_stub" (aOut, aOutLen, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hES _ m _ X ⟨outBs, R, hlen, hfit, hm, hk⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_wp_emit_fn_prologue {Γ : Env}
    (hFP : Γ.Has "wp_emit_fn_prologue" wpEmitFnPrologueSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aPos aNa aNr : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : outBs.length < 2 ^ 64)
    (hfit : aPos.val.toNat +
      (wpSpecFnPrologueBytes aNa.val.toNat aNr.val.toNat).length ≤ outBs.length)
    (hm : (Eq (outBs.At aOut.val) ⋆ R) m)
    (hk : ∀ m', (Eq ((wpSpliceBytes outBs aPos.val.toNat
        (wpSpecFnPrologueBytes aNa.val.toNat aNr.val.toNat)).At aOut.val) ⋆ R) m' →
      wp Γ Q X (k (aPos.val + BitVec.ofNat 64
        (wpSpecFnPrologueBytes aNa.val.toNat aNr.val.toNat).length, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64])
      "wp_emit_fn_prologue" (aOut, aPos, aNa, aNr, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hFP _ m _ X ⟨outBs, R, hlen, hfit, hm, hk⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_wp_emit_instr {Γ : Env}
    (hEI : Γ.Has "wp_emit_instr" wpEmitInstrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aPos aW aJ aC : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (outBs : List UInt8) (R : Mem 64 → Prop)
    (hlen : outBs.length < 2 ^ 64)
    (hfit : aPos.val.toNat + (wpSpecInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat)
      aJ.val.toNat aC.val.toNat).length ≤ outBs.length)
    (hm : (Eq (outBs.At aOut.val) ⋆ R) m)
    (hk : ∀ m', (Eq ((wpSpliceBytes outBs aPos.val.toNat
        (wpSpecInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat)).At aOut.val) ⋆ R) m' →
      wp Γ Q X (k (aPos.val + BitVec.ofNat 64
        (wpSpecInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat).length, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "wp_emit_instr" (aOut, aPos, aW, aJ, aC, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hEI _ m _ X ⟨outBs, R, hlen, hfit, hm, hk⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_wp_x64_pass1 {Γ : Env}
    (hP1 : Γ.Has "wp_x64_pass1" wpX64Pass1Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {mem : Mem 64}
    {aMod aNf aWk : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m : FlatMod0) (workWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m) (hnf : aNf.val = BitVec.ofNat 64 m.fns.length)
    (hwLen : m.fns.length + totalInstrs m.fns ≤ workWs.length)
    (hwBound : 8 * workWs.length < 2 ^ 64)
    (hm : (Eq (progBs.At aMod.val) ⋆ array64 aWk.val workWs ⋆ R) mem)
    (hk : ∀ workWs' mem', workWs'.length = workWs.length →
      WpPass1WorkOk m workWs' →
      (Eq (progBs.At aMod.val) ⋆ array64 aWk.val workWs' ⋆ R) mem' →
      wp Γ Q X (k (BitVec.ofNat 64 (wpTotalBytesSpec m), ())) mem') :
    wp Γ Q X (.call (as := [i64, i64, i64]) "wp_x64_pass1" (aMod, aNf, aWk, ()) k) mem :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hP1 _ mem _ X ⟨progBs, m, workWs, R, hv, hnf, hwLen, hwBound, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_wp_x64_pass2 {Γ : Env}
    (hP2 : Γ.Has "wp_x64_pass2" wpX64Pass2Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {mem : Mem 64}
    {aMod aNf aOut aWk : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m : FlatMod0) (outBs : List UInt8)
    (workWs : List (BitVec 64)) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m) (hnf : aNf.val = BitVec.ofNat 64 m.fns.length)
    (hp1 : WpPass1WorkOk m workWs) (htot : wpTotalBytesSpec m < wpMaxBytesSpec)
    (houtLen : outBs.length < 2 ^ 64) (hfit : (wpSpecLowerModBytes m).length ≤ outBs.length)
    (hwBound : 8 * workWs.length < 2 ^ 64)
    (hm : (Eq (progBs.At aMod.val) ⋆ Eq (outBs.At aOut.val) ⋆ array64 aWk.val workWs ⋆ R) mem)
    (hk : ∀ mem', (Eq (progBs.At aMod.val) ⋆
        Eq ((wpSpliceBytes outBs 0 (wpSpecLowerModBytes m)).At aOut.val) ⋆
        array64 aWk.val workWs ⋆ R) mem' →
      wp Γ Q X (k (BitVec.ofNat 64 (wpSpecLowerModBytes m).length, ())) mem') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64])
      "wp_x64_pass2" (aMod, aNf, aOut, aWk, ()) k) mem :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hP2 _ mem _ X ⟨progBs, m, outBs, workWs, R, hv, hnf, hp1, htot, houtLen, hfit, hwBound,
      hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. Pure Layout, `fnInstrOff`, & Size-Bound Lemmas -/

private theorem fnInstrOffAux_add (fns : List FlatFn0) (acc d i : Nat) :
    fnInstrOffAux fns (acc + d) i = fnInstrOffAux fns acc i + d := by
  induction fns generalizing acc i with
  | nil => cases i <;> simp [fnInstrOffAux]
  | cons fn rest ih =>
    cases i with
    | zero => simp [fnInstrOffAux]
    | succ k =>
      simp only [fnInstrOffAux]
      rw [show acc + d + fn.code.length = acc + fn.code.length + d by omega, ih]

private theorem fnInstrOff_zero (fns : List FlatFn0) : fnInstrOff fns 0 = 0 := by
  cases fns <;> rfl

private theorem fnInstrOff_succ (fns : List FlatFn0) (i : Nat) (fn : FlatFn0)
    (h : getFn? fns i = some fn) :
    fnInstrOff fns (i + 1) = fnInstrOff fns i + fn.code.length := by
  have hgo : ∀ (xs : List FlatFn0) (acc k : Nat), getFn? xs k = some fn →
      fnInstrOffAux xs acc (k + 1) = fnInstrOffAux xs acc k + fn.code.length := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons x rest ih =>
      intro acc k hk
      cases k with
      | zero =>
        simp only [getFn?, Option.some.injEq] at hk; subst hk
        simp only [fnInstrOffAux]; cases rest <;> rfl
      | succ k' =>
        simp only [getFn?] at hk
        simp only [fnInstrOffAux]
        exact ih (acc + x.code.length) k' hk
  exact hgo fns 0 i h

private theorem fnInstrOffAux_len (fns : List FlatFn0) (acc : Nat) :
    fnInstrOffAux fns acc fns.length = acc + totalInstrs fns := by
  induction fns generalizing acc with
  | nil => simp [fnInstrOffAux, totalInstrs]
  | cons fn rest ih =>
    simp only [List.length_cons, fnInstrOffAux, totalInstrs]
    rw [ih (acc + fn.code.length)]; omega

private theorem fnInstrOff_len (fns : List FlatFn0) :
    fnInstrOff fns fns.length = totalInstrs fns := by
  simpa [fnInstrOff] using fnInstrOffAux_len fns 0

private theorem fnInstrOffAux_ge_acc (fns : List FlatFn0) (acc i : Nat) :
    acc ≤ fnInstrOffAux fns acc i := by
  induction fns generalizing acc i with
  | nil => cases i <;> simp [fnInstrOffAux]
  | cons fn rest ih =>
    cases i with
    | zero => simp [fnInstrOffAux]
    | succ k =>
      simp only [fnInstrOffAux]
      exact Nat.le_trans (by omega) (ih (acc + fn.code.length) k)

private theorem fnInstrOff_add_lt {fns : List FlatFn0} {i j : Nat} {fni : FlatFn0}
    (hij : i < j) (hfn : getFn? fns i = some fni) :
    fnInstrOff fns i + fni.code.length ≤ fnInstrOff fns j := by
  have hgo : ∀ (xs : List FlatFn0) (acc i j : Nat), i < j → getFn? xs i = some fni →
      fnInstrOffAux xs acc i + fni.code.length ≤ fnInstrOffAux xs acc j := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ h; cases h
    | cons fn rest ih =>
      intro acc i j hij hfn
      cases i with
      | zero =>
        simp only [getFn?, Option.some.injEq] at hfn; subst hfn
        cases j with
        | zero => omega
        | succ j' =>
          simp only [fnInstrOffAux]
          exact fnInstrOffAux_ge_acc rest (acc + fn.code.length) j'
      | succ k =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [getFn?] at hfn
          simp only [fnInstrOffAux]
          exact ih (acc + fn.code.length) k j' (by omega) hfn
  exact hgo fns 0 i j hij hfn

private theorem fnInstrOff_le_total (fns : List FlatFn0) (i : Nat) :
    fnInstrOff fns i ≤ totalInstrs fns := by
  have hgo : ∀ (xs : List FlatFn0) (acc k : Nat),
      fnInstrOffAux xs acc k ≤ acc + totalInstrs xs := by
    intro xs; induction xs with
    | nil => intro acc k; cases k <;> simp [fnInstrOffAux, totalInstrs]
    | cons fn rest ih =>
      intro acc k
      cases k with
      | zero => simp [fnInstrOffAux, totalInstrs]
      | succ k' =>
        simp only [fnInstrOffAux, totalInstrs]
        have h := ih (acc + fn.code.length) k'; omega
  simpa [fnInstrOff] using hgo fns 0 i

private theorem fnWordOffAux_eq_add_fnInstrOffAux (fns : List FlatFn0) (acc i : Nat)
    (hi : i ≤ fns.length) :
    CoreVM.fnWordOffAux fns acc i = acc + i + fnInstrOffAux fns 0 i := by
  induction fns generalizing acc i with
  | nil =>
    have h0 : i = 0 := by simp at hi; omega
    subst h0; simp [CoreVM.fnWordOffAux, fnInstrOffAux]
  | cons fn rest ih =>
    cases i with
    | zero => simp [CoreVM.fnWordOffAux, fnInstrOffAux]
    | succ k =>
      simp only [List.length_cons] at hi
      simp only [CoreVM.fnWordOffAux, fnInstrOffAux]
      rw [ih (acc + 1 + fn.code.length) k (by omega),
        show fn.code.length = 0 + fn.code.length by omega, fnInstrOffAux_add]
      omega

private theorem fnWordOff_eq_add_fnInstrOff (fns : List FlatFn0) (i : Nat) (hi : i ≤ fns.length) :
    CoreVM.fnWordOff fns i = 2 + i + fnInstrOff fns i :=
  fnWordOffAux_eq_add_fnInstrOffAux fns 2 i hi

private theorem decodeFns_fnWordOffAux_len (prog wi tw rf : Nat) (fns : List FlatFn0)
    (endIdx : Nat) (h : decodeFns prog wi tw rf = some (fns, endIdx)) :
    CoreVM.fnWordOffAux fns wi fns.length = endIdx := by
  induction rf generalizing wi fns endIdx with
  | zero =>
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | succ k ih =>
    unfold decodeFns at h
    split at h
    · dsimp only at h
      split at h
      · split at h
        · rename_i rest endIdx' hrec
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [List.length_cons, CoreVM.fnWordOffAux, CoreVM.decodeInstrs_length]
          exact ih _ rest endIdx' hrec
        · cases h
      · cases h
    · cases h

theorem validModBytes_totalWords_eq {progBs : List UInt8} {m : FlatMod0}
    (hv : ValidModBytes progBs m) :
    2 + m.fns.length + totalInstrs m.fns = progBs.length / 8 := by
  obtain ⟨_, _, _, _, _, _, hfns⟩ := CoreVM.decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
  have h1 := decodeFns_fnWordOffAux_len _ 2 (progBs.length / 8) m.fns.length m.fns
    (progBs.length / 8) hfns
  have h2 := fnWordOff_eq_add_fnInstrOff m.fns m.fns.length (Nat.le_refl _)
  rw [fnInstrOff_len] at h2
  dsimp only [CoreVM.fnWordOff] at h2
  omega

private theorem wpInstrBytesSpec_le_80 (ins : Instr0) : wpInstrBytesSpec ins ≤ 80 := by
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  have hd := wpSlotDispBytesSpec_le_4 dst
  have h1 := wpSlotDispBytesSpec_le_4 src1
  have h2 := wpSlotDispBytesSpec_le_4 src2
  unfold wpInstrBytesSpec
  cases opKind op with
  | binOp =>
    unfold wpBinOpBytesSpec; dsimp only
    split <;> omega
  | load =>
    dsimp only
    by_cases h8 : (op == opLoad8) = true <;> by_cases h32 : (op == opLoad32) = true <;>
      simp [h8, h32] <;> omega
  | store =>
    dsimp only
    by_cases h8 : (op == opStore8) = true <;> by_cases h32 : (op == opStore32) = true <;>
      simp [h8, h32] <;> omega
  | _ => dsimp only; omega

private theorem wpCodeBytesSpec_le_mul (code : List Instr0) :
    wpCodeBytesSpec code ≤ 80 * code.length := by
  induction code with
  | nil => simp [wpCodeBytesSpec]
  | cons x rest ih =>
    simp only [wpCodeBytesSpec, List.length_cons]
    have hx := wpInstrBytesSpec_le_80 x
    omega

private theorem wpFnsBytesSpec_le (fns : List FlatFn0) :
    wpFnsBytesSpec fns ≤ 80 * (fns.length + totalInstrs fns) := by
  induction fns with
  | nil => simp [wpFnsBytesSpec, totalInstrs]
  | cons fn rest ih =>
    simp only [wpFnsBytesSpec, wpFnBytesSpec, wpFnPrologueBytesSpec, List.length_cons, totalInstrs]
    have hna := wpSlotDispBytesSpec_le_4 fn.numArgs
    have hc := wpCodeBytesSpec_le_mul fn.code
    omega

theorem wpTotalBytesSpec_lt_2_40 {progBs : List UInt8} {m : FlatMod0}
    (hv : ValidModBytes progBs m) :
    wpTotalBytesSpec m < 2 ^ 40 := by
  have htw := validModBytes_totalWords_eq hv
  have hfb := wpFnsBytesSpec_le m.fns
  have hlen : progBs.length < maxArenaLen := hv.1
  dsimp only [wpTotalBytesSpec, wpEntryStubBytesSpec, maxArenaLen] at *
  omega

private theorem wpFnStartOffAuxSpec_succ (acc : Nat) (fns : List FlatFn0) (fi : Nat)
    (fn : FlatFn0) (h : getFn? fns fi = some fn) :
    wpFnStartOffAuxSpec acc fns (fi + 1) = wpFnStartOffAuxSpec acc fns fi + wpFnBytesSpec fn := by
  induction fns generalizing acc fi with
  | nil => cases h
  | cons x rest ih =>
    cases fi with
    | zero =>
      simp only [getFn?, Option.some.injEq] at h; subst h
      simp only [wpFnStartOffAuxSpec]; cases rest <;> rfl
    | succ k =>
      simp only [getFn?] at h
      simp only [wpFnStartOffAuxSpec]
      exact ih (acc + wpFnBytesSpec x) k h

private theorem wpFnStartOffAuxSpec_len (acc : Nat) (fns : List FlatFn0) :
    wpFnStartOffAuxSpec acc fns fns.length = acc + wpFnsBytesSpec fns := by
  induction fns generalizing acc with
  | nil => simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
  | cons fn rest ih =>
    simp only [List.length_cons, wpFnStartOffAuxSpec, wpFnsBytesSpec]
    rw [ih (acc + wpFnBytesSpec fn)]; omega

private theorem wpFnStartOffSpec_len (m : FlatMod0) :
    wpFnStartOffSpec m m.fns.length = wpTotalBytesSpec m :=
  wpFnStartOffAuxSpec_len wpEntryStubBytesSpec m.fns

private theorem wpFnStartOffAuxSpec_le_total (acc : Nat) (fns : List FlatFn0) (fi : Nat) :
    wpFnStartOffAuxSpec acc fns fi ≤ acc + wpFnsBytesSpec fns := by
  induction fns generalizing acc fi with
  | nil => cases fi <;> simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
  | cons fn rest ih =>
    cases fi with
    | zero => simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
    | succ k =>
      simp only [wpFnStartOffAuxSpec, wpFnsBytesSpec]
      have h := ih (acc + wpFnBytesSpec fn) k; omega

private theorem wpFnStartOffSpec_le_total (m : FlatMod0) (fi : Nat) :
    wpFnStartOffSpec m fi ≤ wpTotalBytesSpec m :=
  wpFnStartOffAuxSpec_le_total wpEntryStubBytesSpec m.fns fi

private theorem wpPcOffsetAuxSpec_zero (acc : Nat) (code : List Instr0) :
    wpPcOffsetAuxSpec acc code 0 = acc := by
  cases code <;> rfl

private theorem wpPcOffsetAuxSpec_succ (acc : Nat) (code : List Instr0) (pc : Nat) (ins : Instr0)
    (h : getInstr? code pc = some ins) :
    wpPcOffsetAuxSpec acc code (pc + 1) = wpPcOffsetAuxSpec acc code pc + wpInstrBytesSpec ins := by
  induction code generalizing acc pc with
  | nil => cases h
  | cons x rest ih =>
    cases pc with
    | zero =>
      simp only [getInstr?, Option.some.injEq] at h; subst h
      simp only [wpPcOffsetAuxSpec]; cases rest <;> rfl
    | succ k =>
      simp only [getInstr?] at h
      simp only [wpPcOffsetAuxSpec]
      exact ih (acc + wpInstrBytesSpec x) k h

private theorem wpPcOffsetAuxSpec_len (acc : Nat) (code : List Instr0) :
    wpPcOffsetAuxSpec acc code code.length = acc + wpCodeBytesSpec code := by
  induction code generalizing acc with
  | nil => simp [wpPcOffsetAuxSpec, wpCodeBytesSpec]
  | cons ins rest ih =>
    simp only [List.length_cons, wpPcOffsetAuxSpec, wpCodeBytesSpec]
    rw [ih (acc + wpInstrBytesSpec ins)]; omega

private theorem wpPcOffsetAuxSpec_le_total (acc : Nat) (code : List Instr0) (pc : Nat) :
    wpPcOffsetAuxSpec acc code pc ≤ acc + wpCodeBytesSpec code := by
  induction code generalizing acc pc with
  | nil => cases pc <;> simp [wpPcOffsetAuxSpec, wpCodeBytesSpec]
  | cons ins rest ih =>
    cases pc with
    | zero => simp [wpPcOffsetAuxSpec, wpCodeBytesSpec]
    | succ k =>
      simp only [wpPcOffsetAuxSpec, wpCodeBytesSpec]
      have h := ih (acc + wpInstrBytesSpec ins) k; omega

private theorem wpInstrStartOffSpec_zero {m : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns fi = some fn) :
    wpInstrStartOffSpec m fi 0 = wpFnStartOffSpec m fi + wpFnPrologueBytesSpec fn := by
  simp [wpInstrStartOffSpec, hfn, wpPcOffsetAuxSpec_zero]

private theorem wpInstrStartOffSpec_succ {m : FlatMod0} {fi pc : Nat} {fn : FlatFn0}
    {ins : Instr0} (hfn : getFn? m.fns fi = some fn) (hins : getInstr? fn.code pc = some ins) :
    wpInstrStartOffSpec m fi (pc + 1) = wpInstrStartOffSpec m fi pc + wpInstrBytesSpec ins := by
  simp only [wpInstrStartOffSpec, hfn]
  exact wpPcOffsetAuxSpec_succ _ fn.code pc ins hins

private theorem wpInstrStartOffSpec_end {m : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns fi = some fn) :
    wpInstrStartOffSpec m fi fn.code.length = wpFnStartOffSpec m (fi + 1) := by
  simp only [wpInstrStartOffSpec, hfn, wpPcOffsetAuxSpec_len, wpFnStartOffSpec]
  rw [wpFnStartOffAuxSpec_succ _ _ _ _ hfn]
  simp only [wpFnBytesSpec]; omega

private theorem wpInstrStartOffSpec_le_total (m : FlatMod0) (fi pc : Nat) :
    wpInstrStartOffSpec m fi pc ≤ wpTotalBytesSpec m := by
  dsimp only [wpInstrStartOffSpec, wpFnStartOffSpec, wpTotalBytesSpec]
  cases hfn : getFn? m.fns fi with
  | none => exact wpFnStartOffAuxSpec_le_total wpEntryStubBytesSpec m.fns fi
  | some fn =>
    have h1 := wpPcOffsetAuxSpec_le_total
      (wpFnStartOffAuxSpec wpEntryStubBytesSpec m.fns fi + wpFnPrologueBytesSpec fn) fn.code pc
    have h2 : wpFnStartOffAuxSpec wpEntryStubBytesSpec m.fns fi + wpFnBytesSpec fn ≤
        wpEntryStubBytesSpec + wpFnsBytesSpec m.fns := by
      rw [← wpFnStartOffAuxSpec_succ _ _ _ _ hfn]
      exact wpFnStartOffAuxSpec_le_total wpEntryStubBytesSpec m.fns (fi + 1)
    dsimp only [wpFnBytesSpec] at h2 ⊢
    omega

private theorem wpFnStartOffSpec_add_prologue_le_total {m : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns fi = some fn) :
    wpFnStartOffSpec m fi + wpFnPrologueBytesSpec fn ≤ wpTotalBytesSpec m := by
  have h1 : wpFnStartOffSpec m fi + wpFnPrologueBytesSpec fn ≤ wpFnStartOffSpec m (fi + 1) := by
    rw [wpFnStartOffSpec, wpFnStartOffSpec, wpFnStartOffAuxSpec_succ _ _ _ _ hfn]
    dsimp only [wpFnBytesSpec]; omega
  exact Nat.le_trans h1 (wpFnStartOffSpec_le_total m (fi + 1))

private theorem wpInstrBytesSpec_decode_trunc (w : BitVec 64) :
    wpInstrBytesSpec
      { op := (w &&& 0xFF).toNat, dst := (w >>> 8 &&& 0xFF).toNat,
        src1 := (w >>> 16 &&& 0xFF).toNat, src2 := (w >>> 24 &&& 0xFF).toNat, imm := 0 } =
      wpInstrBytesSpec (decodeInstr0 w.toNat) := by
  have h0 : (w &&& 0xFF).toNat = (decodeInstr0 w.toNat).op := bv64_and_u8_toNat w
  have h1 : (w >>> 8 &&& 0xFF).toNat = (decodeInstr0 w.toNat).dst := bv64_shr8_u8_toNat w
  have h2 : (w >>> 16 &&& 0xFF).toNat = (decodeInstr0 w.toNat).src1 := bv64_shr16_u8_toNat w
  have h3 : (w >>> 24 &&& 0xFF).toNat = (decodeInstr0 w.toNat).src2 := bv64_shr24_u8_toNat w
  rw [h0, h1, h2, h3]
  cases decodeInstr0 w.toNat
  rfl

/-! ## 3. WP Proof: `wp_x64_pass1` -/

private theorem wp_pass1_curStart_toNat {m : FlatMod0} (htotLt : wpTotalBytesSpec m < 2 ^ 40)
    {fi : Nat} {fn : FlatFn0} (hfn : getFn? m.fns fi = some fn) {cur : BitVec 64}
    (hcurEq : cur.toNat = wpFnStartOffSpec m fi) :
    (cur + 38 + BitVec.ofNat 64 (wpSlotDispBytesSpec fn.numArgs)).toNat =
      wpFnStartOffSpec m fi + wpFnPrologueBytesSpec fn := by
  have hfnS := wpFnStartOffSpec_add_prologue_le_total hfn
  have hdisp4 := wpSlotDispBytesSpec_le_4 fn.numArgs
  dsimp only [wpFnPrologueBytesSpec] at hfnS ⊢
  have hc1 : (cur + (38 : BitVec 64)).toNat = cur.toNat + 38 := by
    rw [BitVec.toNat_add, show (38 : BitVec 64).toNat = 38 from rfl, hcurEq]
    exact Nat.mod_eq_of_lt (by omega)
  have hsdBv : (BitVec.ofNat 64 (wpSlotDispBytesSpec fn.numArgs)).toNat =
      wpSlotDispBytesSpec fn.numArgs := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hc1, hsdBv, hcurEq]
  rw [show wpFnStartOffSpec m fi + 38 + wpSlotDispBytesSpec fn.numArgs =
      wpFnStartOffSpec m fi + (38 + wpSlotDispBytesSpec fn.numArgs) by omega]
  exact Nat.mod_eq_of_lt (by omega)

theorem wp_x64_pass1_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hDisp : Γ.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn)
    (hIB : Γ.Has "wp_instr_bytes" wpInstrBytesSpecFn) :
    ∀ xs m Q X, wpX64Pass1Spec xs m Q X → Func.wp Γ wp_x64_pass1_body xs m Q X := by
  rintro ⟨modPtr, numFns, workPtr, ⟨⟩⟩ mem Q X
    ⟨progBs, m, workWs, R, hv, hnf, hwLen, hwBound, hm, hQ⟩
  unfold Func.wp wp_x64_pass1_body
  have hvp := CoreVM.validModBytes_props hv
  have hlenLt : progBs.length < maxArenaLen := hvp.1
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have htotLt : wpTotalBytesSpec m < 2 ^ 40 := wpTotalBytesSpec_lt_2_40 hv
  have htwEq := validModBytes_totalWords_eq hv
  have hnf32 : m.fns.length < u32Mod := hvp.2.2.2.2.2.2.2.2.1
  have hnfNat : numFns.toNat = m.fns.length := by
    rw [hnf, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnf32; omega)
  let InvOut : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
    fun (cur, wordIdx, instrIdx, fi, ()) m' =>
      ∃ workWs',
        workWs'.length = workWs.length ∧
        fi.toNat ≤ m.fns.length ∧
        wordIdx.toNat = CoreVM.fnWordOff m.fns fi.toNat ∧
        instrIdx.toNat = fnInstrOff m.fns fi.toNat ∧
        cur.toNat = wpFnStartOffSpec m fi.toNat ∧
        (∀ fi', fi' < fi.toNat →
          workWs'[fi']?.getD 0#64 = BitVec.ofNat 64 (wpFnStartOffSpec m fi')) ∧
        (∀ fi' fn' pc' ins', fi' < fi.toNat →
          getFn? m.fns fi' = some fn' →
          getInstr? fn'.code pc' = some ins' →
          workWs'[m.fns.length + fnInstrOff m.fns fi' + pc']?.getD 0#64 =
            BitVec.ofNat 64 (wpInstrStartOffSpec m fi' pc')) ∧
        (Eq (progBs.At modPtr) ⋆ array64 workPtr workWs' ⋆ R) m'
  refine wp_loop_inv InvOut (fun (_, _, _, fi, ()) _ => m.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (cur, wordIdx, instrIdx, fi, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨workWs, rfl, Nat.zero_le _, ?_, ?_, ?_,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), hm⟩
    · rw [show (2 : BitVec 64).toNat = 2 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
        CoreVM.fnWordOff_zero]
    · rw [show (0 : BitVec 64).toNat = 0 from rfl, fnInstrOff_zero]
    · rw [show (137 : BitVec 64).toNat = 137 from rfl, show (0 : BitVec 64).toNat = 0 from rfl]
      dsimp only [wpFnStartOffSpec]; cases m.fns <;> rfl
  · rcases hInv with ⟨workWs1, hLen1, hfiLe, hwiEq, hiiEq, hcurEq, hFns1, hCode1, hm1⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < m.fns.length := by
        have hc : fi.toNat < numFns.toNat := by
          clear InvOut ih hFns1 hCode1 hcurEq hwiEq hiiEq; assumption
        omega
      obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt hfiLt
      obtain ⟨hnaNr, hnrMax, hoffLe, hna, hnr, hcl, hcode⟩ := CoreVM.validModBytes_fn_props hv hfn
      have hidxFnLt : fi.toNat < workWs1.length := by omega
      refine wp_store_array64_mid2 (bv64_mul8_addr rfl (by omega)) hidxFnLt hm1 fun m2 hm2 => ?_
      let workWs2 := workWs1.set fi.toNat cur
      have hLen2 : workWs2.length = workWs.length := by simp [workWs2, hLen1]
      have hbd8 : 8 * CoreVM.fnWordOff m.fns fi.toNat + 8 ≤ progBs.length := by omega
      refine wp_call_lqb0_load_le8 hLoad progBs (array64 workPtr workWs2 ⋆ R) modPtr
        (8 * CoreVM.fnWordOff m.fns fi.toNat) rfl (bv64_mul8_toNat hwiEq (by omega)) rfl
        hfit hbd8 (sep_focus_1_of_2 hm2) fun hdrBv hhdrDef => ?_
      c0_hfast_nogrp_nobound
      have hclVal : (hdrBv >>> 32).toNat = fn.code.length := by
        rw [bv64_lshr32_toNat, hhdrDef]; exact hcl
      refine wp_call_wp_slot_disp hDisp ?_
      simp only [Arg.val, show (hdrBv &&& 0xFF).toNat = fn.numArgs by
        rw [bv64_and_u8_toNat, hhdrDef]; exact hna]
      let curStart := cur + 38 + BitVec.ofNat 64 (wpSlotDispBytesSpec fn.numArgs)
      have hCurStart : curStart.toNat = wpFnStartOffSpec m fi.toNat + wpFnPrologueBytesSpec fn :=
        wp_pass1_curStart_toNat htotLt hfn hcurEq
      let codeStart := wordIdx + 1#64
      have hcsEq : codeStart.toNat = CoreVM.fnWordOff m.fns fi.toNat + 1 := by
        dsimp only [codeStart]
        rw [BitVec.toNat_add, hwiEq, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have hfiInstrLe : fnInstrOff m.fns fi.toNat + fn.code.length ≤ totalInstrs m.fns := by
        rw [← fnInstrOff_succ m.fns fi.toNat fn hfn]
        exact fnInstrOff_le_total m.fns (fi.toNat + 1)
      let InvIn : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (curIn, iiIn, pc, ()) mIn =>
        ∃ workWsIn,
          workWsIn.length = workWs.length ∧
          pc.toNat ≤ fn.code.length ∧
          iiIn.toNat = fnInstrOff m.fns fi.toNat + pc.toNat ∧
          curIn.toNat = wpInstrStartOffSpec m fi.toNat pc.toNat ∧
          (∀ idx, idx < m.fns.length + fnInstrOff m.fns fi.toNat →
            workWsIn[idx]? = workWs2[idx]?) ∧
          (∀ pc', pc' < pc.toNat → ∀ ins', getInstr? fn.code pc' = some ins' →
            workWsIn[m.fns.length + fnInstrOff m.fns fi.toNat + pc']?.getD 0#64 =
              BitVec.ofNat 64 (wpInstrStartOffSpec m fi.toNat pc')) ∧
          (Eq (progBs.At modPtr) ⋆ array64 workPtr workWsIn ⋆ R) mIn
      sym => fsteps; ftactic =>
      refine wp_loop_inv InvIn (fun (_, _, pc, ()) _ => fn.code.length - pc.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (curIn, iiIn, pc, ()) mIn hInvIn ihIn => ?_)
      · apply hJ2
        refine ⟨workWs2, hLen2, Nat.zero_le _, by simp [hiiEq], ?_,
          fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm2⟩
        change curStart.toNat = wpInstrStartOffSpec m fi.toNat (0 : BitVec 64).toNat
        rw [show (0 : BitVec 64).toNat = 0 from rfl, hCurStart, wpInstrStartOffSpec_zero hfn]
      · rcases hInvIn with ⟨workWsIn, hLenIn, hpcLe, hiiInEq, hcurInEq, hPresLo, hCodeIn, hmIn⟩
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        · have hpcLt : pc.toNat < fn.code.length := by
            have hc : pc.toNat < (hdrBv >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hFns1 hCode1 hPresLo hCodeIn hcurInEq hiiInEq; assumption
            omega
          obtain ⟨ins, hins⟩ := CoreVM.getInstr?_exists_of_lt hpcLt
          have hslotLt : m.fns.length + fnInstrOff m.fns fi.toNat + pc.toNat < workWsIn.length := by
            omega
          have hslotTo : (numFns + iiIn).toNat =
              m.fns.length + fnInstrOff m.fns fi.toNat + pc.toNat := by
            rw [BitVec.toNat_add, hnfNat, hiiInEq, Nat.mod_eq_of_lt (by omega)]; omega
          refine wp_store_array64_mid2 (bv64_mul8_addr hslotTo (by omega)) hslotLt hmIn
            fun mIn2 hmIn2 => ?_
          dsimp only [Arg.val] at hmIn2
          let workWsNext := workWsIn.set (m.fns.length + fnInstrOff m.fns fi.toNat + pc.toNat) curIn
          have hwiTo1 :
              (codeStart + pc).toNat = CoreVM.fnWordOff m.fns fi.toNat + 1 + pc.toNat := by
            rw [BitVec.toNat_add, hcsEq, Nat.mod_eq_of_lt (by omega)]
          have hbdW : 8 * (CoreVM.fnWordOff m.fns fi.toNat + 1 + pc.toNat) + 8 ≤ progBs.length := by
            omega
          refine wp_call_lqb0_load_le8 hLoad progBs (array64 workPtr workWsNext ⋆ R) modPtr
            (8 * (CoreVM.fnWordOff m.fns fi.toNat + 1 + pc.toNat)) rfl
            (bv64_mul8_toNat hwiTo1 (by omega)) rfl hfit hbdW (sep_focus_1_of_2 hmIn2)
            fun wBv hwDef => ?_
          c0_hfast_nogrp_nobound
          have hwDec : decodeInstr0 wBv.toNat = ins := by
            rw [hwDef]; exact (hcode pc.toNat ins hins).2
          refine wp_call_wp_instr_bytes hIB ?_
          c0_hfast_nogrp_nobound
          have hpcNext : (pc + 1).toNat = pc.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          have hiiNext : (iiIn + 1).toNat = fnInstrOff m.fns fi.toNat + (pc.toNat + 1) := by
            rw [BitVec.toNat_add, hiiInEq, show (1 : BitVec 64).toNat = 1 from rfl]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hdecT := wpInstrBytesSpec_decode_trunc wBv
          rw [hwDec] at hdecT
          have hstep := wpInstrStartOffSpec_succ hfn hins
          have hleTot := wpInstrStartOffSpec_le_total m fi.toNat (pc.toNat + 1)
          have hib80 := wpInstrBytesSpec_le_80 ins
          have hcurNext : (curIn + BitVec.ofNat 64 (wpInstrBytesSpec
              { op := (wBv &&& 0xFF).toNat, dst := (wBv >>> 8 &&& 0xFF).toNat,
                src1 := (wBv >>> 16 &&& 0xFF).toNat, src2 := (wBv >>> 24 &&& 0xFF).toNat,
                imm := 0 })).toNat = wpInstrStartOffSpec m fi.toNat (pc.toNat + 1) := by
            rw [hdecT, BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : wpInstrBytesSpec ins < 2 ^ 64),
              hcurInEq, ← hstep]
            exact Nat.mod_eq_of_lt (by omega)
          refine ihIn _ mIn2 (by dsimp only; rw [hpcNext]; omega)
            ⟨workWsNext, by simp [workWsNext, hLenIn], by rw [hpcNext]; omega,
             by rw [hpcNext]; exact hiiNext, by rw [hpcNext]; exact hcurNext, ?_, ?_, hmIn2⟩
          · intro idx hidx
            rw [List.getElem?_set_ne (by omega), hPresLo idx hidx]
          · intro pc' hpc' ins' hins'
            rw [hpcNext] at hpc'
            by_cases heq : pc' = pc.toNat
            · subst heq
              rw [List.getElem?_set_self hslotLt, Option.getD_some]
              apply BitVec.eq_of_toNat_eq
              rw [hcurInEq, BitVec.toNat_ofNat]
              have hlt : wpInstrStartOffSpec m fi.toNat pc.toNat < 2 ^ 64 :=
                Nat.lt_of_le_of_lt (wpInstrStartOffSpec_le_total _ _ _) (by omega)
              exact (Nat.mod_eq_of_lt hlt).symm
            · rw [List.getElem?_set_ne (by omega)]
              exact hCodeIn pc' (by omega) ins' hins'
        · have hpcEnd : pc.toNat = fn.code.length := by
            have hc : ¬ pc.toNat < (hdrBv >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hFns1 hCode1 hPresLo hCodeIn hcurInEq hiiInEq; assumption
            omega
          c0_hfast_nogrp_nobound
          have hwiNext : (codeStart + (hdrBv >>> 32)).toNat =
              CoreVM.fnWordOff m.fns (fi.toNat + 1) := by
            rw [BitVec.toNat_add, hcsEq, hclVal, Nat.mod_eq_of_lt (by omega)]
            exact (CoreVM.fnWordOff_succ m.fns fi.toNat fn hfn).symm
          have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          have hiiEnd : iiIn.toNat = fnInstrOff m.fns (fi.toNat + 1) := by
            rw [hiiInEq, hpcEnd, fnInstrOff_succ m.fns fi.toNat fn hfn]
          have hcurEnd : curIn.toNat = wpFnStartOffSpec m (fi.toNat + 1) := by
            rw [hcurInEq, hpcEnd, wpInstrStartOffSpec_end hfn]
          refine ih (curIn, codeStart + (hdrBv >>> 32), iiIn, fi + 1, ()) mIn
            (by dsimp only; rw [hfiNext]; omega)
            ⟨workWsIn, hLenIn, by rw [hfiNext]; omega,
             by dsimp only [codeStart] at hwiNext ⊢; rw [hwiNext, hfiNext],
             by rw [hfiNext]; exact hiiEnd,
             by rw [hfiNext]; exact hcurEnd, ?_, ?_, hmIn⟩
          · intro fi' hfi'
            rw [hfiNext] at hfi'
            rw [hPresLo fi' (by omega)]
            dsimp only [workWs2]
            by_cases heq : fi' = fi.toNat
            · subst heq
              rw [List.getElem?_set_self hidxFnLt, Option.getD_some]
              apply BitVec.eq_of_toNat_eq
              rw [hcurEq, BitVec.toNat_ofNat]
              have hlt : wpFnStartOffSpec m fi.toNat < 2 ^ 64 :=
                Nat.lt_of_le_of_lt (wpFnStartOffSpec_le_total m _) (by omega)
              exact (Nat.mod_eq_of_lt hlt).symm
            · rw [List.getElem?_set_ne (by omega)]
              exact hFns1 fi' (by omega)
          · intro fi' fn' pc' ins' hfi' hfn' hins'
            rw [hfiNext] at hfi'
            by_cases heq : fi' = fi.toNat
            · subst heq
              rw [hfn] at hfn'; simp only [Option.some.injEq] at hfn'; subst hfn'
              have hpc'Lt := (CoreVM.validModBytes_fn_props hv hfn).2.2.2.2.2.2 pc' ins' hins' |>.1
              exact hCodeIn pc' (hpcEnd ▸ hpc'Lt) ins' hins'
            · have hltI := fnInstrOff_add_lt (by omega : fi' < fi.toNat) hfn'
              have hpc'Lt :=
                (CoreVM.validModBytes_fn_props hv hfn').2.2.2.2.2.2 pc' ins' hins' |>.1
              rw [hPresLo _ (by omega)]
              dsimp only [workWs2]
              rw [List.getElem?_set_ne (by omega)]
              exact hCode1 fi' fn' pc' ins' (by omega) hfn' hins'
    · have hfiEnd : fi.toNat = m.fns.length := by
        have hc : ¬ fi.toNat < numFns.toNat := by
          clear InvOut ih hFns1 hCode1 hcurEq hwiEq hiiEq; assumption
        omega
      c0_hfast_nogrp_nobound
      have hcurTarget : cur = BitVec.ofNat 64 (wpTotalBytesSpec m) := by
        apply BitVec.eq_of_toNat_eq
        rw [hcurEq, hfiEnd, wpFnStartOffSpec_len, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hcurTarget]
      refine hQ workWs1 m' hLen1 ?_ hm1
      refine ⟨by omega, fun fi' hfi' => hFns1 fi' (hfiEnd ▸ hfi'),
        fun fi' fn' pc' ins' hfn' hins' => ?_⟩
      exact hCode1 fi' fn' pc' ins' (hfiEnd ▸ CoreVM.getFn?_lt_length hfn') hfn' hins'

/-! ## 4. Pure Pass-2 Helpers & `wp_x64_pass2_wp` -/

private def wpPass2OuterPfx (m : FlatMod0) (fi : Nat) : List UInt8 :=
  wpSpecEntryStubBytes m.outLen ++ wpSpecLowerFnsBytes m 0 wpEntryStubBytesSpec (m.fns.take fi)

private def wpPass2InnerPfx (m : FlatMod0) (fi : Nat) (fn : FlatFn0) (pc : Nat) : List UInt8 :=
  wpPass2OuterPfx m fi ++ wpSpecFnPrologueBytes fn.numArgs fn.numRegs ++
    wpSpecLowerCodeBytes m fi (wpFnStartOffSpec m fi + wpFnPrologueBytesSpec fn) (fn.code.take pc)

private theorem wpSpecLowerFnsBytes_append (m : FlatMod0) (fnIdx cur : Nat)
    (xs ys : List FlatFn0) :
    wpSpecLowerFnsBytes m fnIdx cur (xs ++ ys) =
      wpSpecLowerFnsBytes m fnIdx cur xs ++
      wpSpecLowerFnsBytes m (fnIdx + xs.length) (cur + wpFnsBytesSpec xs) ys := by
  induction xs generalizing fnIdx cur with
  | nil => simp [wpSpecLowerFnsBytes, wpFnsBytesSpec]
  | cons fn rest ih =>
    simp only [List.cons_append, wpSpecLowerFnsBytes, wpFnsBytesSpec, List.length_cons,
      List.append_assoc]
    rw [ih (fnIdx + 1) (cur + wpFnBytesSpec fn)]
    simp only [Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem wpSpecLowerCodeBytes_append (m : FlatMod0) (fnIdx cur : Nat)
    (xs ys : List Instr0) :
    wpSpecLowerCodeBytes m fnIdx cur (xs ++ ys) =
      wpSpecLowerCodeBytes m fnIdx cur xs ++
      wpSpecLowerCodeBytes m fnIdx (cur + wpCodeBytesSpec xs) ys := by
  induction xs generalizing cur with
  | nil => simp [wpSpecLowerCodeBytes, wpCodeBytesSpec]
  | cons ins rest ih =>
    simp only [List.cons_append, wpSpecLowerCodeBytes, wpCodeBytesSpec, List.append_assoc]
    rw [ih (cur + wpInstrBytesSpec ins)]
    simp only [Nat.add_assoc]

private theorem wpFnStartOffAuxSpec_take (acc : Nat) (fns : List FlatFn0) (fi : Nat)
    (hfi : fi ≤ fns.length) :
    wpFnStartOffAuxSpec acc fns fi = acc + wpFnsBytesSpec (fns.take fi) := by
  induction fns generalizing acc fi with
  | nil =>
    have h0 : fi = 0 := by simp at hfi; omega
    subst h0; simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
  | cons fn rest ih =>
    cases fi with
    | zero => simp [wpFnStartOffAuxSpec, wpFnsBytesSpec]
    | succ k =>
      simp only [List.length_cons] at hfi
      simp only [wpFnStartOffAuxSpec, List.take_succ_cons, wpFnsBytesSpec]
      rw [ih (acc + wpFnBytesSpec fn) k (by omega)]; omega

private theorem wpPcOffsetAuxSpec_take (acc : Nat) (code : List Instr0) (pc : Nat)
    (hpc : pc ≤ code.length) :
    wpPcOffsetAuxSpec acc code pc = acc + wpCodeBytesSpec (code.take pc) := by
  induction code generalizing acc pc with
  | nil =>
    have h0 : pc = 0 := by simp at hpc; omega
    subst h0; simp [wpPcOffsetAuxSpec, wpCodeBytesSpec]
  | cons ins rest ih =>
    cases pc with
    | zero => simp [wpPcOffsetAuxSpec, wpCodeBytesSpec]
    | succ k =>
      simp only [List.length_cons] at hpc
      simp only [wpPcOffsetAuxSpec, List.take_succ_cons, wpCodeBytesSpec]
      rw [ih (acc + wpInstrBytesSpec ins) k (by omega)]; omega

private theorem wpPass2OuterPfx_zero (m : FlatMod0) :
    wpPass2OuterPfx m 0 = wpSpecEntryStubBytes m.outLen := by
  simp [wpPass2OuterPfx, wpSpecLowerFnsBytes]

private theorem wpPass2OuterPfx_all (m : FlatMod0) :
    wpPass2OuterPfx m m.fns.length = wpSpecLowerModBytes m := by
  simp [wpPass2OuterPfx, wpSpecLowerModBytes]

private theorem wpPass2OuterPfx_len (m : FlatMod0) {fi : Nat} (hfi : fi ≤ m.fns.length) :
    (wpPass2OuterPfx m fi).length = wpFnStartOffSpec m fi := by
  simp only [wpPass2OuterPfx, List.length_append, wpSpecEntryStubBytes_length,
    wpSpecLowerFnsBytes_length, wpFnStartOffSpec, wpFnStartOffAuxSpec_take _ m.fns fi hfi]

private theorem wpPass2InnerPfx_zero (m : FlatMod0) (fi : Nat) (fn : FlatFn0) :
    wpPass2InnerPfx m fi fn 0 =
      wpPass2OuterPfx m fi ++ wpSpecFnPrologueBytes fn.numArgs fn.numRegs := by
  simp [wpPass2InnerPfx, wpSpecLowerCodeBytes]

private theorem wpPass2InnerPfx_len (m : FlatMod0) {fi : Nat} (hfi : fi ≤ m.fns.length)
    {fn : FlatFn0} (hfn : getFn? m.fns fi = some fn) {pc : Nat} (hpc : pc ≤ fn.code.length) :
    (wpPass2InnerPfx m fi fn pc).length = wpInstrStartOffSpec m fi pc := by
  simp only [wpPass2InnerPfx, List.length_append, wpPass2OuterPfx_len m hfi,
    wpSpecFnPrologueBytes_length, wpSpecLowerCodeBytes_length, wpInstrStartOffSpec, hfn]
  exact (wpPcOffsetAuxSpec_take _ fn.code pc hpc).symm

private theorem getFn?_eq_getElem? (fns : List FlatFn0) (i : Nat) :
    getFn? fns i = fns[i]? := by
  induction fns generalizing i with
  | nil => cases i <;> rfl
  | cons _ rest ih => cases i with | zero => rfl | succ k => exact ih k

private theorem getInstr?_eq_getElem? (code : List Instr0) (i : Nat) :
    getInstr? code i = code[i]? := by
  induction code generalizing i with
  | nil => cases i <;> rfl
  | cons _ rest ih => cases i with | zero => rfl | succ k => exact ih k

private theorem wpPass2InnerPfx_step (m : FlatMod0) {fi pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? m.fns fi = some fn) (hpc : pc < fn.code.length)
    (hins : getInstr? fn.code pc = some ins) :
    wpPass2InnerPfx m fi fn (pc + 1) =
      wpPass2InnerPfx m fi fn pc ++
      wpSpecInstrBytes (wpInstrStartOffSpec m fi pc) ins
        (wpJmpTargetSpec m fi (wpInstrStartOffSpec m fi pc) ins.imm)
        (wpCallTargetSpec m (wpInstrStartOffSpec m fi pc) ins.imm) := by
  have hTake : fn.code.take (pc + 1) = fn.code.take pc ++ [ins] := by
    have hel : fn.code[pc]? = some ins := (getInstr?_eq_getElem? fn.code pc).symm.trans hins
    rw [List.take_succ_eq_append_getElem hpc, (List.getElem?_eq_some_iff.mp hel).2]
  have hoff : wpFnStartOffSpec m fi + wpFnPrologueBytesSpec fn +
      wpCodeBytesSpec (fn.code.take pc) = wpInstrStartOffSpec m fi pc := by
    simp only [wpInstrStartOffSpec, hfn]
    exact (wpPcOffsetAuxSpec_take _ fn.code pc (Nat.le_of_lt hpc)).symm
  simp [wpPass2InnerPfx, hTake, wpSpecLowerCodeBytes_append, hoff, wpSpecLowerCodeBytes,
    List.append_assoc]

private theorem wpPass2OuterPfx_succ (m : FlatMod0) {fi : Nat} {fn : FlatFn0}
    (hfi : fi < m.fns.length) (hfn : getFn? m.fns fi = some fn) :
    wpPass2OuterPfx m (fi + 1) = wpPass2InnerPfx m fi fn fn.code.length := by
  have hTake : m.fns.take (fi + 1) = m.fns.take fi ++ [fn] := by
    have hel : m.fns[fi]? = some fn := (getFn?_eq_getElem? m.fns fi).symm.trans hfn
    rw [List.take_succ_eq_append_getElem hfi, (List.getElem?_eq_some_iff.mp hel).2]
  have hLenTake : (m.fns.take fi).length = fi := List.length_take_of_le (Nat.le_of_lt hfi)
  have hoff : wpEntryStubBytesSpec + wpFnsBytesSpec (m.fns.take fi) = wpFnStartOffSpec m fi := by
    dsimp only [wpFnStartOffSpec]
    exact (wpFnStartOffAuxSpec_take _ m.fns fi (Nat.le_of_lt hfi)).symm
  dsimp only [wpPass2OuterPfx, wpPass2InnerPfx]
  rw [hTake, wpSpecLowerFnsBytes_append, Nat.zero_add, hLenTake, hoff, wpSpecLowerFnsBytes,
    wpSpecLowerFnsBytes, List.append_nil, wpSpecLowerFnBytes, List.take_length,
    List.append_assoc, List.append_assoc]

private theorem opKind_eq_23_24_25 (op : Nat) :
    (opKind op = .jmp → op = 23) ∧
    (opKind op = .jnz → op = 24) ∧
    (opKind op = .call → op = 25) := by
  by_cases h30 : op < 30
  · rcases op with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | (simp [opKind])
  · have hbad : opKind op = .bad := by
      unfold opKind
      have h2 : Nat.ble op 2 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))
      have h16 : Nat.ble op 16 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))
      have h19 : Nat.ble op 19 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))
      have h22 : Nat.ble op 22 = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (by omega))
      obtain ⟨k, hk⟩ : ∃ k, op - 23 = k + 7 := ⟨op - 30, by omega⟩
      simp [h2, h16, h19, h22, hk]
    rw [hbad]
    exact ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩

private theorem wpSpecInstrBytes_tgt_congr (cur : Nat) (ins : Instr0) (j1 j2 c1 c2 : Nat)
    (hj : ins.op = 23 ∨ ins.op = 24 → j1 = j2) (hc : ins.op = 25 → c1 = c2) :
    wpSpecInstrBytes cur ins j1 c1 = wpSpecInstrBytes cur ins j2 c2 := by
  obtain ⟨h23, h24, h25⟩ := opKind_eq_23_24_25 ins.op
  unfold wpSpecInstrBytes
  cases hk : opKind ins.op with
  | jmp => rw [hj (Or.inl (h23 hk))]
  | jnz => rw [hj (Or.inr (h24 hk))]
  | call => rw [hc (h25 hk)]
  | _ => rfl

private theorem wp_emit_instr_splice {Γ : Env}
    (hEI : Γ.Has "wp_emit_instr" wpEmitInstrSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aOut aPos aW aJ aC : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (A C R : Mem 64 → Prop) (outBs pfx : List UInt8)
    (houtLen : outBs.length < 2 ^ 64)
    (hpos : aPos.val.toNat = pfx.length)
    (hfit : pfx.length +
      (wpSpecInstrBytes pfx.length (decodeInstr0 aW.val.toNat) aJ.val.toNat aC.val.toNat).length ≤
      outBs.length)
    (hm : (A ⋆ Eq ((wpSpliceBytes outBs 0 pfx).At aOut.val) ⋆ C ⋆ R) m)
    (hk : ∀ m',
      (A ⋆ Eq ((wpSpliceBytes outBs 0
        (pfx ++ wpSpecInstrBytes pfx.length (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat)).At aOut.val) ⋆ C ⋆ R) m' →
      wp Γ Q X (k (aPos.val + BitVec.ofNat 64
        (wpSpecInstrBytes pfx.length (decodeInstr0 aW.val.toNat)
          aJ.val.toNat aC.val.toNat).length, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64])
      "wp_emit_instr" (aOut, aPos, aW, aJ, aC, ()) k) m := by
  have hlenOut : (wpSpliceBytes outBs 0 pfx).length = outBs.length :=
    wpSpliceBytes_length (by omega)
  have hfit' : aPos.val.toNat +
      (wpSpecInstrBytes aPos.val.toNat (decodeInstr0 aW.val.toNat)
        aJ.val.toNat aC.val.toNat).length ≤ (wpSpliceBytes outBs 0 pfx).length := by
    rw [hlenOut, hpos]; exact hfit
  refine wp_call_wp_emit_instr hEI (wpSpliceBytes outBs 0 pfx) _
    (by omega) hfit' (sep_focus_2_of_3 hm) fun m' hm' => ?_
  rw [hpos, ← Nat.zero_add pfx.length,
    wpSpliceBytes_spliceBytes (by rw [Nat.zero_add]; exact hfit), Nat.zero_add] at hm'
  exact by rw [hpos]; exact hk m' (sep_unfocus_2_of_3 hm')

theorem wp_x64_pass2_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hES : Γ.Has "wp_emit_entry_stub" wpEmitEntryStubSpec)
    (hFP : Γ.Has "wp_emit_fn_prologue" wpEmitFnPrologueSpec)
    (hEI : Γ.Has "wp_emit_instr" wpEmitInstrSpec) :
    ∀ xs m Q X, wpX64Pass2Spec xs m Q X → Func.wp Γ wp_x64_pass2_body xs m Q X := by
  rintro ⟨modPtr, numFns, outPtr, workPtr, ⟨⟩⟩ mem Q X
    ⟨progBs, m, outBs, workWs, R, hv, hnf, hp1, htot, houtLen, hfit, hwBound, hm, hQ⟩
  unfold Func.wp wp_x64_pass2_body
  have hvp := CoreVM.validModBytes_props hv
  have hlenLt : progBs.length < maxArenaLen := hvp.1
  have hfitProg : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have hge2 : 2 ≤ progBs.length / 8 := hvp.2.2.1
  have htwEq := validModBytes_totalWords_eq hv
  have htotLt : wpTotalBytesSpec m < 2 ^ 40 := wpTotalBytesSpec_lt_2_40 hv
  have hnf32 : m.fns.length < u32Mod := hvp.2.2.2.2.2.2.2.2.1
  have hnfNat : numFns.toNat = m.fns.length := by
    rw [hnf, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnf32; omega)
  have hmodLen : (wpSpecLowerModBytes m).length = wpTotalBytesSpec m :=
    wpSpecLowerModBytes_length m
  have hstubFit : wpEntryStubBytesSpec ≤ outBs.length := by
    have : wpEntryStubBytesSpec ≤ wpTotalBytesSpec m := by dsimp only [wpTotalBytesSpec]; omega
    omega
  refine wp_call_lqb0_load_le8 hLoad progBs (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
    modPtr 8 rfl (by decide) rfl hfitProg (by omega) (sep_focus_1_of_3 hm) fun w1 hw1 => ?_
  c0_hfast_nogrp_nobound
  have houtEq : (w1 &&& 0xFFFFFFFF).toNat = m.outLen := by
    rw [bv64_and_u32_toNat, hw1]; exact hvp.2.2.2.2.2.1
  refine wp_call_wp_emit_entry_stub hES outBs
    ((Eq (progBs.At modPtr) ⋆ array64 workPtr workWs) ⋆ R) houtLen hstubFit
    (sep_focus_2_of_3 hm) fun mStub hmStub => ?_
  c0_hfast_nogrp_nobound
  have hmStubUn := sep_unfocus_2_of_3 hmStub
  dsimp only [Arg.val] at hmStubUn
  rw [houtEq] at hmStubUn
  let InvOut : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
    fun (pos, wordIdx, instrBase, fi, ()) m' =>
      fi.toNat ≤ m.fns.length ∧
      wordIdx.toNat = CoreVM.fnWordOff m.fns fi.toNat ∧
      instrBase.toNat = fnInstrOff m.fns fi.toNat ∧
      pos.toNat = wpFnStartOffSpec m fi.toNat ∧
      (Eq (progBs.At modPtr) ⋆ Eq ((wpSpliceBytes outBs 0 (wpPass2OuterPfx m fi.toNat)).At outPtr) ⋆
        array64 workPtr workWs ⋆ R) m'
  refine wp_loop_inv InvOut (fun (_, _, _, fi, ()) _ => m.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (pos, wordIdx, instrBase, fi, ()) m' hInv ih => ?_)
  · apply hJ; refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_⟩
    · dsimp only [Arg.val]
      rw [show (2 : BitVec 64).toNat = 2 from rfl, show (0 : BitVec 64).toNat = 0 from rfl,
        CoreVM.fnWordOff_zero]
    · dsimp only [Arg.val]
      rw [show (0 : BitVec 64).toNat = 0 from rfl, fnInstrOff_zero]
    · dsimp only [Arg.val]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), show (0 : BitVec 64).toNat = 0 from rfl]
      dsimp only [wpFnStartOffSpec]; cases m.fns <;> rfl
    · simpa [wpPass2OuterPfx_zero] using hmStubUn
  · rcases hInv with ⟨hfiLe, hwiEq, hibEq, hposEq, hm1⟩
    rw [Blocks.get_here]; c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < m.fns.length := by
        have hc : fi.toNat < numFns.toNat := by
          clear InvOut ih hposEq hwiEq hibEq; assumption
        omega
      obtain ⟨fn, hfn⟩ := CoreVM.getFn?_exists_of_lt hfiLt
      obtain ⟨hnaNr, hnrMax, hoffLe, hna, hnr, hcl, hcode⟩ := CoreVM.validModBytes_fn_props hv hfn
      have hOuterLen := wpPass2OuterPfx_len m hfiLe
      have hbd8 : 8 * CoreVM.fnWordOff m.fns fi.toNat + 8 ≤ progBs.length := by omega
      refine wp_call_lqb0_load_le8 hLoad progBs
        (Eq ((wpSpliceBytes outBs 0 (wpPass2OuterPfx m fi.toNat)).At outPtr) ⋆
          array64 workPtr workWs ⋆ R)
        modPtr (8 * CoreVM.fnWordOff m.fns fi.toNat) rfl (bv64_mul8_toNat hwiEq (by omega)) rfl
        hfitProg hbd8 (sep_focus_1_of_3 hm1) fun hdrBv hhdrDef => ?_
      c0_hfast_nogrp_nobound
      have hnaVal : (hdrBv &&& 0xFF).toNat = fn.numArgs := by
        rw [bv64_and_u8_toNat, hhdrDef]; exact hna
      have hnrVal : (hdrBv >>> 8 &&& 0xFF).toNat = fn.numRegs := by
        rw [bv64_shr8_u8_toNat, hhdrDef]; exact hnr
      have hclVal : (hdrBv >>> 32).toNat = fn.code.length := by
        rw [bv64_lshr32_toNat, hhdrDef]; exact hcl
      have hproLe := wpFnStartOffSpec_add_prologue_le_total hfn
      have hspFit : 0 + (wpPass2OuterPfx m fi.toNat).length +
          (wpSpecFnPrologueBytes fn.numArgs fn.numRegs).length ≤ outBs.length := by
        rw [Nat.zero_add, hOuterLen, wpSpecFnPrologueBytes_length]
        dsimp only [wpFnPrologueBytesSpec] at hproLe; omega
      have hproFit : pos.toNat + (wpSpecFnPrologueBytes (hdrBv &&& 0xFF).toNat
          (hdrBv >>> 8 &&& 0xFF).toNat).length ≤
          (wpSpliceBytes outBs 0 (wpPass2OuterPfx m fi.toNat)).length := by
        have hleOut : (wpPass2OuterPfx m fi.toNat).length ≤ outBs.length := by
          rw [hOuterLen]; have := wpFnStartOffSpec_le_total m fi.toNat; omega
        rw [wpSpliceBytes_length (by omega), hposEq, wpSpecFnPrologueBytes_length, hnaVal]
        dsimp only [wpFnPrologueBytesSpec] at hproLe; omega
      have hOuterFit : (wpPass2OuterPfx m fi.toNat).length ≤ outBs.length := by
        rw [hOuterLen]; have := wpFnStartOffSpec_le_total m fi.toNat; omega
      refine wp_call_wp_emit_fn_prologue hFP (wpSpliceBytes outBs 0 (wpPass2OuterPfx m fi.toNat))
        ((Eq (progBs.At modPtr) ⋆ array64 workPtr workWs) ⋆ R)
        (by rw [wpSpliceBytes_length (by omega)]; exact houtLen)
        hproFit (sep_focus_2_of_3 hm1) fun mPro hmPro => ?_
      c0_hfast_nogrp_nobound
      have hmProUn := sep_unfocus_2_of_3 hmPro
      dsimp only [Arg.val] at hmProUn
      rw [hnaVal, hnrVal, hposEq, ← hOuterLen,
        ← Nat.zero_add (wpPass2OuterPfx m fi.toNat).length,
        wpSpliceBytes_spliceBytes hspFit] at hmProUn
      let codeStart := wordIdx + 1#64
      have hcsEq : codeStart.toNat = CoreVM.fnWordOff m.fns fi.toNat + 1 := by
        dsimp only [codeStart]
        rw [BitVec.toNat_add, hwiEq, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have hfiInstrLe : fnInstrOff m.fns fi.toNat + fn.code.length ≤ totalInstrs m.fns := by
        rw [← fnInstrOff_succ m.fns fi.toNat fn hfn]
        exact fnInstrOff_le_total m.fns (fi.toNat + 1)
      let InvIn : Tup Val [i64, i64] → Mem 64 → Prop := fun (posIn, pc, ()) mIn =>
        pc.toNat ≤ fn.code.length ∧
        posIn.toNat = wpInstrStartOffSpec m fi.toNat pc.toNat ∧
        (Eq (progBs.At modPtr) ⋆
          Eq ((wpSpliceBytes outBs 0 (wpPass2InnerPfx m fi.toNat fn pc.toNat)).At outPtr) ⋆
          array64 workPtr workWs ⋆ R) mIn
      sym => fsteps; ftactic =>
      refine wp_loop_inv InvIn (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (posIn, pc, ()) mIn hInvIn ihIn => ?_)
      · apply hJ2
        have hpc0 : (0 : BitVec 64).toNat = 0 := rfl
        refine ⟨Nat.zero_le _, ?_, ?_⟩
        · dsimp only [Arg.val]
          have hna4 := wpSlotDispBytesSpec_le_4 fn.numArgs
          rw [BitVec.toNat_add, hposEq, BitVec.toNat_ofNat, hnaVal, hnrVal,
            wpSpecFnPrologueBytes_length, hpc0, wpInstrStartOffSpec_zero hfn,
            Nat.mod_eq_of_lt (by omega : 38 + wpSlotDispBytesSpec fn.numArgs < 2 ^ 64)]
          dsimp only [wpFnPrologueBytesSpec] at hproLe ⊢
          exact Nat.mod_eq_of_lt (by omega)
        · simpa [hpc0, wpPass2InnerPfx_zero, Arg.val, hnaVal, hnrVal] using hmProUn
      · rcases hInvIn with ⟨hpcLe, hposInEq, hmIn⟩
        rw [Blocks.get_here]; c0_hfast_nogrp_nobound
        · have hpcLt : pc.toNat < fn.code.length := by
            have hc : pc.toNat < (hdrBv >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hposInEq; assumption
            omega
          obtain ⟨ins, hins⟩ := CoreVM.getInstr?_exists_of_lt hpcLt
          have hwiTo1 :
              (codeStart + pc).toNat = CoreVM.fnWordOff m.fns fi.toNat + 1 + pc.toNat := by
            rw [BitVec.toNat_add, hcsEq]; exact Nat.mod_eq_of_lt (by omega)
          have hbdW : 8 * (CoreVM.fnWordOff m.fns fi.toNat + 1 + pc.toNat) + 8 ≤ progBs.length := by
            omega
          refine wp_call_lqb0_load_le8 hLoad progBs
            (Eq ((wpSpliceBytes outBs 0 (wpPass2InnerPfx m fi.toNat fn pc.toNat)).At outPtr) ⋆
              array64 workPtr workWs ⋆ R)
            modPtr (8 * (CoreVM.fnWordOff m.fns fi.toNat + 1 + pc.toNat)) rfl
            (bv64_mul8_toNat hwiTo1 (by omega)) rfl hfitProg hbdW (sep_focus_1_of_3 hmIn)
            fun wBv hwDef => ?_
          c0_hfast_nogrp_nobound
          have hwDec : decodeInstr0 wBv.toNat = ins := by
            rw [hwDef]; exact (hcode pc.toNat ins hins).2
          have hOpEq : (wBv &&& 0xFF).toNat = ins.op := by rw [← hwDec]; exact bv64_and_u8_toNat wBv
          have hImmEq : (wBv >>> 32).toNat = ins.imm := by
            rw [← hwDec]; exact bv64_lshr32_toNat wBv
          have hPfxLenEq : (wpPass2InnerPfx m fi.toNat fn pc.toNat).length = posIn.toNat := by
            rw [wpPass2InnerPfx_len m hfiLe hfn hpcLe, hposInEq]
          let PJ : Tup Val [i64] → Mem 64 → Prop := fun (jtgt, ()) mJ =>
            mJ = mIn ∧ ((ins.op = 23 ∨ ins.op = 24) →
              jtgt.toNat = wpJmpTargetSpec m fi.toNat posIn.toNat ins.imm)
          refine wp_join_group PJ (fun Jj (jtgt, ()) mJ hJj => ?_) (fun Jj hJj => ?_)
          · rcases hJj with ⟨hmJ, hjEq⟩; subst mJ; rw [Blocks.get_here]
            let PC : Tup Val [i64] → Mem 64 → Prop := fun (ctgt, ()) mC =>
              mC = mIn ∧ (ins.op = 25 →
                ctgt.toNat = wpCallTargetSpec m posIn.toNat ins.imm)
            refine wp_join_group PC (fun Jc (ctgt, ()) mC hJc => ?_) (fun Jc hJc => ?_)
            · rcases hJc with ⟨hmC, hcEq⟩; subst mC; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
              have hStepPfx : wpPass2InnerPfx m fi.toNat fn (pc.toNat + 1) =
                  wpPass2InnerPfx m fi.toNat fn pc.toNat ++
                  wpSpecInstrBytes (wpPass2InnerPfx m fi.toNat fn pc.toNat).length
                    (decodeInstr0 wBv.toNat) jtgt.toNat ctgt.toNat := by
                rw [hPfxLenEq, hposInEq, hwDec, wpSpecInstrBytes_tgt_congr _ ins jtgt.toNat
                  (wpJmpTargetSpec m fi.toNat (wpInstrStartOffSpec m fi.toNat pc.toNat) ins.imm)
                  ctgt.toNat (wpCallTargetSpec m (wpInstrStartOffSpec m fi.toNat pc.toNat) ins.imm)
                  (fun h => by rw [hjEq h, hposInEq]) (fun h => by rw [hcEq h, hposInEq])]
                exact wpPass2InnerPfx_step m hfn hpcLt hins
              have hfitStep : (wpPass2InnerPfx m fi.toNat fn pc.toNat).length +
                  (wpSpecInstrBytes (wpPass2InnerPfx m fi.toNat fn pc.toNat).length
                    (decodeInstr0 wBv.toNat) jtgt.toNat ctgt.toNat).length ≤ outBs.length := by
                have hl := congrArg List.length hStepPfx
                rw [List.length_append] at hl
                rw [← hl, wpPass2InnerPfx_len m hfiLe hfn (by omega)]
                have := wpInstrStartOffSpec_le_total m fi.toNat (pc.toNat + 1)
                omega
              refine wp_emit_instr_splice hEI (Eq (progBs.At modPtr)) (array64 workPtr workWs) R
                outBs (wpPass2InnerPfx m fi.toNat fn pc.toNat) houtLen hPfxLenEq.symm hfitStep hmIn
                fun m2 hm2 => ?_
              c0_hfast_nogrp_nobound
              dsimp only [Arg.val] at hm2
              have hpcNext : (pc + 1).toNat = pc.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
                exact Nat.mod_eq_of_lt (by omega)
              have hposNext : (posIn + BitVec.ofNat 64
                  (wpSpecInstrBytes (wpPass2InnerPfx m fi.toNat fn pc.toNat).length
                    (decodeInstr0 wBv.toNat) jtgt.toNat ctgt.toNat).length).toNat =
                  wpInstrStartOffSpec m fi.toNat (pc.toNat + 1) := by
                have hl := congrArg List.length hStepPfx
                rw [List.length_append, hPfxLenEq] at hl
                have hlenNext : (wpPass2InnerPfx m fi.toNat fn (pc.toNat + 1)).length =
                    wpInstrStartOffSpec m fi.toNat (pc.toNat + 1) :=
                  wpPass2InnerPfx_len m hfiLe hfn (by omega)
                have hleTot := wpInstrStartOffSpec_le_total m fi.toNat (pc.toNat + 1)
                have hlenIns : (wpSpecInstrBytes (wpPass2InnerPfx m fi.toNat fn pc.toNat).length
                    (decodeInstr0 wBv.toNat) jtgt.toNat ctgt.toNat).length < 2 ^ 64 := by
                  rw [wpSpecInstrBytes_length]
                  have := wpInstrBytesSpec_le_80 (decodeInstr0 wBv.toNat); omega
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenIns,
                  hPfxLenEq, ← hl, hlenNext]
                exact Nat.mod_eq_of_lt (by omega)
              rw [← hStepPfx] at hm2
              refine ihIn _ m2 (by dsimp only; rw [hpcNext]; omega)
                ⟨by rw [hpcNext]; omega, by rw [hpcNext]; exact hposNext,
                 by rw [hpcNext]; exact hm2⟩
            · -- Resolve `ctgt` for op 25
              by_cases h25 : ins.op = 25
              · have h25Bv : wBv &&& 0xFF = (25 : BitVec 64) := by bv_omega
                c0_hfast_nogrp_nobound
                · refine wp_join_group PC (fun Jc2 (ct2, ()) mC2 hJc2 => ?_) (fun Jc2 hJc2 => ?_)
                  · rcases hJc2 with ⟨hmC2, h2⟩; subst mC2; rw [Blocks.get_here]
                    c0_hfast_nogrp_nobound; exact hJc _ _ ⟨rfl, h2⟩
                  · c0_hfast_nogrp_nobound
                    · have hltF : ins.imm < m.fns.length := by
                        have hc : (wBv >>> 32).toNat < numFns.toNat := by assumption
                        omega
                      have hltW : ins.imm < workWs.length := by have := hp1.1; omega
                      refine wp_load_array64_mid3 (bv64_mul8_addr hImmEq (by omega)) hltW hmIn ?_
                      c0_hfast_nogrp_nobound
                      apply hJc2; refine ⟨rfl, fun _ => ?_⟩
                      have hval := hp1.2.1 ins.imm hltF
                      rw [List.getElem?_eq_getElem hltW, Option.getD_some] at hval
                      rw [hval, BitVec.toNat_ofNat, wpCallTargetSpec, ite_eq_left hltF]
                      have := wpFnStartOffSpec_le_total m ins.imm
                      exact Nat.mod_eq_of_lt (by omega)
                    · have hgeF : ¬ ins.imm < m.fns.length := by
                        have hc : ¬ (wBv >>> 32).toNat < numFns.toNat := by assumption
                        omega
                      apply hJc2; refine ⟨rfl, fun _ => ?_⟩
                      simp [wpCallTargetSpec, hgeF]
                · exact absurd h25Bv (by assumption)
              · have hne25Bv : wBv &&& 0xFF ≠ (25 : BitVec 64) := fun h =>
                  h25 (by rw [← hOpEq, h]; decide)
                c0_hfast_nogrp_nobound
                · exact absurd (by assumption : wBv &&& 0xFF = (25 : BitVec 64)) hne25Bv
                · apply hJc; exact ⟨rfl, fun h => absurd h h25⟩
          · -- Resolve `jtgt` for op 23 or op 24
            let POr : Tup Val [] → Mem 64 → Prop := fun _ mO =>
              mO = mIn ∧ (ins.op = 23 ∨ ins.op = 24)
            refine wp_join_group POr (fun Jo _ mO hJo => ?_) (fun Jo hJo => ?_)
            · rcases hJo with ⟨hmO, h234⟩; subst mO; rw [Blocks.get_here]
              refine wp_join_group PJ (fun Jj2 (jt2, ()) mJ2 hJj2 => ?_) (fun Jj2 hJj2 => ?_)
              · rcases hJj2 with ⟨hmJ2, h2⟩; subst mJ2; rw [Blocks.get_here]
                c0_hfast_nogrp_nobound; exact hJj _ _ ⟨rfl, h2⟩
              · c0_hfast_nogrp_nobound
                · have hltC : ins.imm < fn.code.length := by
                    have hc : (wBv >>> 32).toNat < (hdrBv >>> 32).toNat := by assumption
                    omega
                  obtain ⟨tIns, htIns⟩ := CoreVM.getInstr?_exists_of_lt hltC
                  have hslotLt : m.fns.length + fnInstrOff m.fns fi.toNat + ins.imm <
                      workWs.length := by have := hp1.1; omega
                  have hslotTo : (numFns + instrBase + (wBv >>> 32)).toNat =
                      m.fns.length + fnInstrOff m.fns fi.toNat + ins.imm := by
                    rw [BitVec.toNat_add, BitVec.toNat_add, hnfNat, hibEq, hImmEq,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                  refine wp_load_array64_mid3 (bv64_mul8_addr hslotTo (by omega)) hslotLt hmIn ?_
                  c0_hfast_nogrp_nobound
                  apply hJj2; refine ⟨rfl, fun _ => ?_⟩
                  have hval := hp1.2.2 fi.toNat fn ins.imm tIns hfn htIns
                  rw [List.getElem?_eq_getElem hslotLt, Option.getD_some] at hval
                  rw [hval, BitVec.toNat_ofNat, wpJmpTargetSpec, hfn]
                  dsimp only
                  rw [ite_eq_left hltC]
                  have := wpInstrStartOffSpec_le_total m fi.toNat ins.imm
                  exact Nat.mod_eq_of_lt (by omega)
                · have hgeC : ¬ ins.imm < fn.code.length := by
                    have hc : ¬ (wBv >>> 32).toNat < (hdrBv >>> 32).toNat := by assumption
                    omega
                  apply hJj2; refine ⟨rfl, fun _ => ?_⟩
                  simp [wpJmpTargetSpec, hfn, hgeC]
            · c0_hfast_nogrp_nobound
              · exact hJo () mIn ⟨rfl, Or.inl (by rw [← hOpEq]; bv_omega)⟩
              · exact hJo () mIn ⟨rfl, Or.inr (by rw [← hOpEq]; bv_omega)⟩
              · apply hJj; refine ⟨rfl, fun h => ?_⟩
                rcases h with h23 | h24
                · exact absurd (by bv_omega : wBv &&& 0xFF = (23 : BitVec 64)) (by assumption)
                · exact absurd (by bv_omega : wBv &&& 0xFF = (24 : BitVec 64)) (by assumption)
        · have hpcEnd : pc.toNat = fn.code.length := by
            have hc : ¬ pc.toNat < (hdrBv >>> 32).toNat := by
              clear InvOut InvIn ih ihIn hposInEq; assumption
            omega
          c0_hfast_nogrp_nobound
          have hwiNext : (codeStart + (hdrBv >>> 32)).toNat =
              CoreVM.fnWordOff m.fns (fi.toNat + 1) := by
            rw [BitVec.toNat_add, hcsEq, hclVal, Nat.mod_eq_of_lt (by omega)]
            exact (CoreVM.fnWordOff_succ m.fns fi.toNat fn hfn).symm
          have hibNext : (instrBase + (hdrBv >>> 32)).toNat = fnInstrOff m.fns (fi.toNat + 1) := by
            rw [BitVec.toNat_add, hibEq, hclVal, Nat.mod_eq_of_lt (by omega)]
            exact (fnInstrOff_succ m.fns fi.toNat fn hfn).symm
          have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by
            rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl]
            exact Nat.mod_eq_of_lt (by omega)
          have hposEnd : posIn.toNat = wpFnStartOffSpec m (fi.toNat + 1) := by
            rw [hposInEq, hpcEnd, wpInstrStartOffSpec_end hfn]
          rw [hpcEnd, ← wpPass2OuterPfx_succ m hfiLt hfn] at hmIn
          refine ih (posIn, codeStart + (hdrBv >>> 32), instrBase + (hdrBv >>> 32), fi + 1, ()) mIn
            (by dsimp only; rw [hfiNext]; omega)
            ⟨by rw [hfiNext]; omega,
             by dsimp only [codeStart] at hwiNext ⊢; rw [hwiNext, hfiNext],
             by rw [hfiNext]; exact hibNext,
             by rw [hfiNext]; exact hposEnd,
             by rw [hfiNext]; exact hmIn⟩
    · have hfiEnd : fi.toNat = m.fns.length := by
        have hc : ¬ fi.toNat < numFns.toNat := by
          clear InvOut ih hposEq hwiEq hibEq; assumption
        omega
      c0_hfast_nogrp_nobound
      have hposFinal : pos = BitVec.ofNat 64 (wpSpecLowerModBytes m).length := by
        apply BitVec.eq_of_toNat_eq
        rw [hposEq, hfiEnd, wpFnStartOffSpec_len, ← hmodLen, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hfiEnd, wpPass2OuterPfx_all] at hm1
      rw [hposFinal]
      exact hQ m' hm1

/-! ## 5. Top-Level Entrypoint WP Proof (`jitwpx64_emit_wp`) & `ModuleOk` -/

private theorem wpMetaOfWords_set4 (ws : List (BitVec 64)) (v0 v1 v2 v3 : BitVec 64)
    (h4 : 4 ≤ ws.length) :
    wpMetaOfWords ((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3) =
      ⟨v0.toNat, v1.toNat, v2.toNat, v3.toNat != 0⟩ := by
  rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
  · simp at h4
  · simp at h4
  · simp at h4
  · simp at h4
  · rfl

private theorem wpEmitSpecRel_invalid {progBs outBs : List UInt8} {outCap workWords : Nat}
    (hBad : ∀ m0, ¬ ValidModBytes progBs m0) (hoc : outBs.length = outCap) :
    WpEmitSpecRel progBs outCap workWords emitStatusInvalidMod ⟨0, 0, 0, false⟩ outBs := by
  refine ⟨hoc, ?_⟩
  cases hdec : decodeMod0 (JitCommon.encodeBytesU8 progBs) with
  | none => exact ⟨rfl, rfl⟩
  | some m =>
    have hnot : ¬ (progBs.length < maxArenaLen ∧ headerOk m = true) := by
      rintro ⟨hl, hh⟩
      exact hBad m ⟨hl, hdec, hh⟩
    simp [hnot]

private theorem wpEmitSpecRel_work_small {progBs outBs : List UInt8} {m : FlatMod0}
    {outCap workWords : Nat} (hv : ValidModBytes progBs m) (hoc : outBs.length = outCap)
    (hws : workWords < requiredWpWorkWords progBs.length) :
    WpEmitSpecRel progBs outCap workWords emitStatusWorkTooSmall ⟨0, 0, 0, false⟩ outBs := by
  refine ⟨hoc, ?_⟩
  rw [hv.2.1]; dsimp only
  simp [hv.1, hv.2.2, hws]

private theorem wpEmitSpecRel_valid_meta {progBs outBs' : List UInt8} {m : FlatMod0}
    {outCap workWords rc : Nat} (hv : ValidModBytes progBs m) (hoc : outBs'.length = outCap)
    (hws : ¬ workWords < requiredWpWorkWords progBs.length)
    (hrc : if wpMaxBytesSpec ≤ wpTotalBytesSpec m then rc = emitStatusCodeTooLarge
      else if outCap < wpTotalBytesSpec m then rc = emitStatusOutTooSmall
      else rc = emitStatusOk ∧
        outBs'.take (wpSpecLowerModBytes m).length = wpSpecLowerModBytes m) :
    WpEmitSpecRel progBs outCap workWords rc
      ⟨wpTotalBytesSpec m, m.outLen, m.maxDepth, true⟩ outBs' := by
  refine ⟨hoc, ?_⟩
  rw [hv.2.1]; dsimp only
  simp only [hv.1, hv.2.2, and_self, ↓reduceIte, hws, true_and]
  exact hrc

theorem jitwpx64_emit_wp (Γ : Env)
    (hVal : Γ.Has "lqb0_validate_mod" lqb0ValidateModSpec)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hP1 : Γ.Has "wp_x64_pass1" wpX64Pass1Spec)
    (hP2 : Γ.Has "wp_x64_pass2" wpX64Pass2Spec) :
    ∀ xs m Q X, jitwpx64EmitSpec xs m Q X → Func.wp Γ jitwpx64_emit_body xs m Q X := by
  rintro ⟨modPtr, modLen, outPtr, outCap, workPtr, workCapBytes, ⟨⟩⟩ mem Q X
    ⟨progBs, outBs, workWs, R, hml, hoc, hw4, hwcb, hmlLt, hocLt, hwwBound, hm, hQ⟩
  unfold Func.wp jitwpx64_emit_body
  have hwwNat : (workCapBytes >>> (3 : BitVec 64)).toNat = workWs.length := by
    rw [BitVec.ushiftRight_eq', show (3 : BitVec 64).toNat = 3 from rfl, bv64_lshr3_toNat, hwcb]
    omega
  have hge4 : (4 : BitVec 64) ≤ workCapBytes >>> (3 : BitVec 64) := by bv_omega
  c0_hfast_nogrp_nobound
  refine wp_call_lqb0_validate_mod hVal progBs
    (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
    (by simpa only [Arg.val] using hml) (sep_focus_1_of_3 hm)
    (fun m hv => ?_) (fun hBad => ?_)
  · -- Valid module (`lqb0_validate_mod == 1`)
    have hvp := CoreVM.validModBytes_props hv
    have hlenLt : progBs.length < maxArenaLen := hvp.1
    have hfitProg : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
    have htwNat : (modLen >>> (3 : BitVec 64)).toNat = progBs.length / 8 := by
      rw [BitVec.ushiftRight_eq', show (3 : BitVec 64).toNat = 3 from rfl, bv64_lshr3_toNat, ← hml]
    have htwEq := validModBytes_totalWords_eq hv
    c0_hfast_nogrp_nobound <;>
      try exact absurd (by assumption : (1#64 : BitVec 64) = 0) (by decide)
    let PReq : Tup Val [i64] → Mem 64 → Prop := fun (reqW, ()) mR =>
      mR = mem ∧ reqW.toNat = requiredWpWorkWords progBs.length
    refine wp_join_group PReq (fun Jr (reqW, ()) mR hJr => ?_) (fun Jr hJr => ?_)
    · rcases hJr with ⟨hmR, hreqNat⟩; subst mR; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      · -- `work_words < req_words`: zero `work[0..3]` and return 3
        have hwsSmall : workWs.length < requiredWpWorkWords progBs.length := by
          have hc : (workCapBytes >>> (3 : BitVec 64)).toNat < reqW.toNat := by assumption
          omega
        let PZero3 : Tup Val [] → Mem 64 → Prop := fun _ mZ =>
          ∃ wsZ, wsZ.length = workWs.length ∧ wpMetaOfWords wsZ = ⟨0, 0, 0, false⟩ ∧
            (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr wsZ ⋆ R) mZ
        refine wp_join_group PZero3 (fun Jz _ mZ hJz => ?_) (fun Jz hJz => ?_)
        · rcases hJz with ⟨wsZ, hLenZ, hMetaZ, hmZ⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
          refine hQ 3#64 outBs wsZ mZ hLenZ ?_ hmZ
          rw [hMetaZ]; exact wpEmitSpecRel_work_small hv hoc hwsSmall
        · c0_hfast_nogrp_nobound
          · refine wp_store_array64_mid3 (base := workPtr) (xs := workWs) (i := 0)
              (by simp [Arg.val]) (by omega) hm fun m1 hm1 => ?_
            c0_hfast_nogrp_nobound
            refine wp_store_array64_mid3 (base := workPtr) (xs := workWs.set 0 0#64) (i := 1)
              (by simp [Arg.val]) (by simp; omega) hm1 fun m2 hm2 => ?_
            c0_hfast_nogrp_nobound
            refine wp_store_array64_mid3 (base := workPtr) (xs := (workWs.set 0 0#64).set 1 0#64)
              (i := 2) (by simp [Arg.val]; decide) (by simp; omega) hm2 fun m3 hm3 => ?_
            c0_hfast_nogrp_nobound
            refine wp_store_array64_mid3 (base := workPtr)
              (xs := ((workWs.set 0 0#64).set 1 0#64).set 2 0#64) (i := 3)
              (by simp [Arg.val]; decide) (by simp; omega) hm3 fun m4 hm4 => ?_
            c0_hfast_nogrp_nobound
            exact hJz () m4 ⟨_, by simp, by rw [wpMetaOfWords_set4 _ _ _ _ _ hw4]; rfl, hm4⟩
          · exfalso
            have hc : ¬ (4 : BitVec 64) ≤ workCapBytes >>> (3 : BitVec 64) := by assumption
            exact hc hge4
      · -- `work_words >= req_words`: run Pass 1 + conditional Pass 2 + write metadata
        have hwsGe : requiredWpWorkWords progBs.length ≤ workWs.length := by
          have hc : ¬ (workCapBytes >>> (3 : BitVec 64)).toNat < reqW.toNat := by assumption
          omega
        have hbd0 : 8 * 0 + 8 ≤ progBs.length := by have := hvp.2.2.1; omega
        have hbd8 : 8 * 1 + 8 ≤ progBs.length := by have := hvp.2.2.1; omega
        refine wp_call_lqb0_load_le8 hLoad progBs
          (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
          modPtr 0 rfl (by simp) rfl hfitProg hbd0 (sep_focus_1_of_3 hm) fun w0 hw0 => ?_
        c0_hfast_nogrp_nobound
        refine wp_call_lqb0_load_le8 hLoad progBs
          (Eq (outBs.At outPtr) ⋆ array64 workPtr workWs ⋆ R)
          modPtr 8 rfl (by decide) rfl hfitProg hbd8 (sep_focus_1_of_3 hm) fun w1 hw1 => ?_
        c0_hfast_nogrp_nobound
        have hnfEq : (w0 >>> 32).toNat = m.fns.length := by
          rw [bv64_lshr32_toNat, hw0]; exact hvp.2.2.2.2.1
        have hnf32 : m.fns.length < u32Mod := hvp.2.2.2.2.2.2.2.2.1
        have hnfBv : (w0 >>> 32) = BitVec.ofNat 64 m.fns.length :=
          BitVec.eq_of_toNat_eq (by
            rw [hnfEq, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by dsimp only [u32Mod] at hnf32; omega)])
        have houtVal : (w1 &&& 0xFFFFFFFF).toNat = m.outLen := by
          rw [bv64_and_u32_toNat, hw1]; exact hvp.2.2.2.2.2.1
        have hmdVal : (w1 >>> 32).toNat = m.maxDepth := by
          rw [bv64_lshr32_toNat, hw1]; exact hvp.2.2.2.2.2.2.1
        have hwEnough : m.fns.length + totalInstrs m.fns ≤ workWs.length := by
          dsimp only [requiredWpWorkWords] at hwsGe; omega
        refine wp_call_wp_x64_pass1 hP1 progBs m workWs (Eq (outBs.At outPtr) ⋆ R) hv
          (by simpa only [Arg.val] using hnfBv) hwEnough hwwBound (sep_focus_13_of_4 hm)
          fun workWs1 m1 hLen1 hp1 hm1 => ?_
        have hm1' := sep_unfocus_13_of_4 hm1
        have htot40 : wpTotalBytesSpec m < 2 ^ 40 := wpTotalBytesSpec_lt_2_40 hv
        have htotNat : (BitVec.ofNat 64 (wpTotalBytesSpec m)).toNat = wpTotalBytesSpec m := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have h1G : (1073741824#64 : BitVec 64).toNat = wpMaxBytesSpec := rfl
        let PFinish : Tup Val [i64] → Mem 64 → Prop := fun (rc, ()) mF =>
          ∃ (outBs' : List UInt8),
            outBs'.length = outCap.toNat ∧
            (if wpMaxBytesSpec ≤ wpTotalBytesSpec m then rc.toNat = emitStatusCodeTooLarge
             else if outCap.toNat < wpTotalBytesSpec m then rc.toNat = emitStatusOutTooSmall
             else rc.toNat = emitStatusOk ∧
               outBs'.take (wpSpecLowerModBytes m).length = wpSpecLowerModBytes m) ∧
            (Eq (progBs.At modPtr) ⋆ Eq (outBs'.At outPtr) ⋆ array64 workPtr workWs1 ⋆ R) mF
        refine wp_join_group PFinish (fun Jf (rc, ()) mF hJf => ?_) (fun Jf hJf => ?_)
        · rcases hJf with ⟨outBs', houtLen', hrcSpec, hmF⟩; rw [Blocks.get_here]
          c0_hfast_nogrp_nobound
          refine wp_store_array64_mid3 (base := workPtr) (xs := workWs1) (i := 0)
            (by simp [Arg.val]) (by omega) hmF fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound
          refine wp_store_array64_mid3 (base := workPtr) (xs := _) (i := 1)
            (by simp [Arg.val]) (by simp; omega) hm2 fun m3 hm3 => ?_
          c0_hfast_nogrp_nobound
          refine wp_store_array64_mid3 (base := workPtr) (xs := _) (i := 2)
            (by simp [Arg.val]; decide) (by simp; omega) hm3 fun m4 hm4 => ?_
          c0_hfast_nogrp_nobound
          refine wp_store_array64_mid3 (base := workPtr) (xs := _) (i := 3)
            (by simp [Arg.val]; decide) (by simp; omega) hm4 fun m5 hm5 => ?_
          c0_hfast_nogrp_nobound
          refine hQ rc outBs' _ m5 (by simp [hLen1]) ?_ hm5
          rw [wpMetaOfWords_set4 _ _ _ _ _ (by omega)]
          dsimp only [Arg.val]
          rw [htotNat, houtVal, hmdVal, show ((1 : BitVec 64).toNat != 0) = true from rfl]
          exact wpEmitSpecRel_valid_meta hv houtLen' (by omega) hrcSpec
        · c0_hfast_nogrp_nobound
          · -- `total_bytes >= 2^30`: rc = 1
            have hge1G : wpMaxBytesSpec ≤ wpTotalBytesSpec m := by
              rw [← h1G, ← htotNat]; bv_omega
            exact hJf (1#64, ()) m1 ⟨outBs, hoc, by simp [hge1G, emitStatusCodeTooLarge], hm1'⟩
          · -- `total_bytes < 2^30`: inner `if (out_cap < total_bytes)`
            have hlt1G : wpTotalBytesSpec m < wpMaxBytesSpec := by
              rw [← h1G, ← htotNat]; bv_omega
            refine wp_join_group PFinish
              (fun Jf2 (rc2, ()) mF2 hJf2 => by
                rw [Blocks.get_here]; c0_hfast_nogrp_nobound; exact hJf _ _ hJf2)
              (fun Jf2 hJf2 => ?_)
            c0_hfast_nogrp_nobound
            · -- `out_cap < total_bytes`: rc = 2
              have hocSmall : outCap.toNat < wpTotalBytesSpec m := by rw [← htotNat]; bv_omega
              exact hJf2 (2#64, ()) m1
                ⟨outBs, hoc,
                 by simp [Nat.not_le_of_lt hlt1G, hocSmall, emitStatusOutTooSmall], hm1'⟩
            · -- Emit via Pass 2: rc = 0
              have hocGe : ¬ outCap.toNat < wpTotalBytesSpec m := by rw [← htotNat]; bv_omega
              have hmodLen := wpSpecLowerModBytes_length m
              have hfit2 : (wpSpecLowerModBytes m).length ≤ outBs.length := by
                rw [hmodLen, hoc]; omega
              refine wp_call_wp_x64_pass2 hP2 progBs m outBs workWs1 R hv
                (by simpa only [Arg.val] using hnfBv) hp1 hlt1G hocLt hfit2 (by omega) hm1'
                fun m2 hm2 => ?_
              c0_hfast_nogrp_nobound
              exact hJf2 (0#64, ()) m2
                ⟨wpSpliceBytes outBs 0 (wpSpecLowerModBytes m),
                 by rw [wpSpliceBytes_length (by simpa using hfit2), hoc],
                 by simp [Nat.not_le_of_lt hlt1G, hocGe, emitStatusOk,
                      wpSpliceBytes_take_zero hfit2],
                 hm2⟩
    · c0_hfast_nogrp_nobound
      · exact hJr (modLen >>> (3 : BitVec 64), ()) mem ⟨rfl, by
          dsimp only [requiredWpWorkWords]
          have hc : (4 : BitVec 64).toNat < (modLen >>> (3 : BitVec 64)).toNat := by assumption
          have h4 : (4 : BitVec 64).toNat = 4 := rfl
          rw [htwNat] at hc ⊢; omega⟩
      · exact hJr (4#64, ()) mem ⟨rfl, by
          dsimp only [requiredWpWorkWords]
          have hc : ¬ (4 : BitVec 64).toNat < (modLen >>> (3 : BitVec 64)).toNat := by assumption
          have h4 : (4 : BitVec 64).toNat = 4 := rfl
          have h4' : (4#64 : BitVec 64).toNat = 4 := rfl
          rw [htwNat] at hc; rw [h4']; omega⟩
  · -- Invalid module (`lqb0_validate_mod == 0`): zero `work[0..3]` and return 4
    c0_hfast_nogrp_nobound <;>
      try exact absurd (by assumption : (0#64 : BitVec 64) ≠ 0) (by decide)
    let PZero4 : Tup Val [] → Mem 64 → Prop := fun _ mZ =>
      ∃ wsZ, wsZ.length = workWs.length ∧ wpMetaOfWords wsZ = ⟨0, 0, 0, false⟩ ∧
        (Eq (progBs.At modPtr) ⋆ Eq (outBs.At outPtr) ⋆ array64 workPtr wsZ ⋆ R) mZ
    refine wp_join_group PZero4 (fun Jz _ mZ hJz => ?_) (fun Jz hJz => ?_)
    · rcases hJz with ⟨wsZ, hLenZ, hMetaZ, hmZ⟩; rw [Blocks.get_here]; c0_hfast_nogrp_nobound
      refine hQ 4#64 outBs wsZ mZ hLenZ ?_ hmZ
      rw [hMetaZ]; exact wpEmitSpecRel_invalid hBad hoc
    · c0_hfast_nogrp_nobound
      · refine wp_store_array64_mid3 (base := workPtr) (xs := workWs) (i := 0)
          (by simp [Arg.val]) (by omega) hm fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_array64_mid3 (base := workPtr) (xs := workWs.set 0 0#64) (i := 1)
          (by simp [Arg.val]) (by simp; omega) hm1 fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_array64_mid3 (base := workPtr) (xs := (workWs.set 0 0#64).set 1 0#64)
          (i := 2) (by simp [Arg.val]; decide) (by simp; omega) hm2 fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_array64_mid3 (base := workPtr)
          (xs := ((workWs.set 0 0#64).set 1 0#64).set 2 0#64) (i := 3)
          (by simp [Arg.val]; decide) (by simp; omega) hm3 fun m4 hm4 => ?_
        c0_hfast_nogrp_nobound
        exact hJz () m4 ⟨_, by simp, by rw [wpMetaOfWords_set4 _ _ _ _ _ hw4]; rfl, hm4⟩
      · exfalso
        have hc : ¬ (4 : BitVec 64) ≤ workCapBytes >>> (3 : BitVec 64) := by assumption
        exact hc hge4

/-! ## 6. Closed Composed `ModuleOk` (`17` Functions) & `#assert_std3` -/

theorem jitWpX64EmitSpecs_nodup : (jitWpX64EmitSpecs.map SpecEntry.name).Nodup := by
  decide

private theorem jitWpX64EmitEnv_has_of_mem {e : SpecEntry} (he : e ∈ jitWpX64EmitSpecs) :
    jitWpX64EmitEnv.Has e.name e.eff :=
  fun _ _ _ _ h => Env.ofTable_of_mem he jitWpX64EmitSpecs_nodup h

theorem jitWpX64EmitEnv_has_load_le : jitWpX64EmitEnv.Has "lqb0_load_le" lqb0LoadLeSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"lqb0_load_le", _, _, lqb0LoadLeSpec, true⟩)
    (by simp [jitWpX64EmitSpecs])
theorem jitWpX64EmitEnv_has_store_le : jitWpX64EmitEnv.Has "lqb0_store_le" lqb0StoreLeSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"lqb0_store_le", _, _, lqb0StoreLeSpec, true⟩)
    (by simp [jitWpX64EmitSpecs])
theorem jitWpX64EmitEnv_has_validate_mod :
    jitWpX64EmitEnv.Has "lqb0_validate_mod" lqb0ValidateModSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"lqb0_validate_mod", _, _, lqb0ValidateModSpec, true⟩)
    (by simp [jitWpX64EmitSpecs])
theorem jitWpX64EmitEnv_has_emit_le : jitWpX64EmitEnv.Has "wp_emit_le" wpEmitLeSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_le", _, _, wpEmitLeSpec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_slot_disp :
    jitWpX64EmitEnv.Has "wp_slot_disp_bytes" wpSlotDispBytesSpecFn :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_slot_disp_bytes", _, _, wpSlotDispBytesSpecFn, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_r15_op : jitWpX64EmitEnv.Has "wp_emit_r15_op" wpEmitR15OpSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_r15_op", _, _, wpEmitR15OpSpec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_rel32 : jitWpX64EmitEnv.Has "wp_emit_rel32" wpEmitRel32Spec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_rel32", _, _, wpEmitRel32Spec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_entry_stub :
    jitWpX64EmitEnv.Has "wp_emit_entry_stub" wpEmitEntryStubSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_entry_stub", _, _, wpEmitEntryStubSpec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_fn_prologue :
    jitWpX64EmitEnv.Has "wp_emit_fn_prologue" wpEmitFnPrologueSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_fn_prologue", _, _, wpEmitFnPrologueSpec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_binop_bytes :
    jitWpX64EmitEnv.Has "wp_binop_bytes" wpBinopBytesSpecFn :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_binop_bytes", _, _, wpBinopBytesSpecFn, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_instr_bytes :
    jitWpX64EmitEnv.Has "wp_instr_bytes" wpInstrBytesSpecFn :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_instr_bytes", _, _, wpInstrBytesSpecFn, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_emit_binop : jitWpX64EmitEnv.Has "wp_emit_binop" wpEmitBinopSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_binop", _, _, wpEmitBinopSpec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_emit_call : jitWpX64EmitEnv.Has "wp_emit_call" wpEmitCallSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_call", _, _, wpEmitCallSpec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_emit_instr : jitWpX64EmitEnv.Has "wp_emit_instr" wpEmitInstrSpec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_emit_instr", _, _, wpEmitInstrSpec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_pass1 : jitWpX64EmitEnv.Has "wp_x64_pass1" wpX64Pass1Spec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_x64_pass1", _, _, wpX64Pass1Spec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])
theorem jitWpX64EmitEnv_has_pass2 : jitWpX64EmitEnv.Has "wp_x64_pass2" wpX64Pass2Spec :=
  jitWpX64EmitEnv_has_of_mem (e := ⟨"wp_x64_pass2", _, _, wpX64Pass2Spec, true⟩)
    (by simp [jitWpX64EmitSpecs, jitWpX64BackendSpecs])

theorem jitWpX64EmitMod_acyclic : jitWpX64Emit_module.checkAcyclic = true := by t_kernel_rfl

public theorem jitWpX64EmitMod_ok : LeanQbe.T.ModuleOk jitWpX64EmitEnv jitWpX64Emit_module :=
  Env.ofTable_moduleOk jitWpX64EmitMod_acyclic
    ⟨ CoreVM.lqb0_load_le_wf, CoreVM.lqb0_store_le_wf, CoreVM.lqb0_validate_mod_wf,
      wp_emit_le_wf, wp_slot_disp_bytes_wf, wp_emit_r15_op_wf, wp_emit_rel32_wf,
      wp_emit_entry_stub_wf, wp_emit_fn_prologue_wf, wp_binop_bytes_wf, wp_instr_bytes_wf,
      wp_emit_binop_wf, wp_emit_call_wf, wp_emit_instr_wf, wp_x64_pass1_wf, wp_x64_pass2_wf,
      jitwpx64_emit_wf, trivial ⟩
    ⟨ .of (CoreVM.lqb0_load_le_wp _),
      .of (CoreVM.lqb0_store_le_wp _),
      .of (CoreVM.lqb0_validate_mod_wp _ jitWpX64EmitEnv_has_load_le),
      .of (wp_emit_le_wp _ jitWpX64EmitEnv_has_store_le),
      .of (wp_slot_disp_bytes_wp _),
      .of (wp_emit_r15_op_wp _ jitWpX64EmitEnv_has_emit_le),
      .of (wp_emit_rel32_wp _ jitWpX64EmitEnv_has_emit_le),
      .of (wp_emit_entry_stub_wp _ jitWpX64EmitEnv_has_emit_le),
      .of (wp_emit_fn_prologue_wp _ jitWpX64EmitEnv_has_emit_le jitWpX64EmitEnv_has_r15_op),
      .of (wp_binop_bytes_wp _ jitWpX64EmitEnv_has_slot_disp),
      .of (wp_instr_bytes_wp _ jitWpX64EmitEnv_has_slot_disp jitWpX64EmitEnv_has_binop_bytes),
      .of (wp_emit_binop_wp _ jitWpX64EmitEnv_has_emit_le jitWpX64EmitEnv_has_slot_disp
        jitWpX64EmitEnv_has_r15_op),
      .of (wp_emit_call_wp _ jitWpX64EmitEnv_has_emit_le jitWpX64EmitEnv_has_slot_disp
        jitWpX64EmitEnv_has_r15_op jitWpX64EmitEnv_has_rel32),
      .of (wp_emit_instr_wp _ jitWpX64EmitEnv_has_emit_le jitWpX64EmitEnv_has_slot_disp
        jitWpX64EmitEnv_has_r15_op jitWpX64EmitEnv_has_rel32 jitWpX64EmitEnv_has_emit_binop
        jitWpX64EmitEnv_has_emit_call),
      .of (wp_x64_pass1_wp _ jitWpX64EmitEnv_has_load_le jitWpX64EmitEnv_has_slot_disp
        jitWpX64EmitEnv_has_instr_bytes),
      .of (wp_x64_pass2_wp _ jitWpX64EmitEnv_has_load_le jitWpX64EmitEnv_has_entry_stub
        jitWpX64EmitEnv_has_fn_prologue jitWpX64EmitEnv_has_emit_instr),
      .of (jitwpx64_emit_wp _ jitWpX64EmitEnv_has_validate_mod jitWpX64EmitEnv_has_load_le
        jitWpX64EmitEnv_has_pass1 jitWpX64EmitEnv_has_pass2),
      trivial ⟩

#assert_std3 jitWpX64EmitMod_ok

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64
