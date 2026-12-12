/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# VM-State Array Lemmas & Call/Ret WP Proofs (`CoreVM.ProofsStepCall`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Direct `wp` stepping rules for `array64` loads/stores (`wp_load_vm`, `wp_store_vm`) and
   sub-slice `lqb0_copy_u64s` / `lqb0_zero_u64s` / `lqb0_find_fn` calls.
2. Preservation lemmas for `regBankOk`, `savedFrameOk`, `savedFramesOk`, and `VmStateOk` under
   single-word writes and slice updates.
3. FrameCalc / `c0_hfast` WP proofs for `lqb0_step_call` and `lqb0_step_ret`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.CoreVM

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open scoped LeanQbe.T.FC

public section

/-! ## 1. Direct `wp` Array64 & Helper-Call Rules -/

theorem vm_getElem?_getD {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    xs[i]?.getD 0#64 = xs[i]'hi := by
  simp [hi]

theorem vm_set_getElem?_self {xs : List (BitVec 64)} {i : Nat} {v : BitVec 64}
    (hi : i < xs.length) : (xs.set i v)[i]?.getD 0#64 = v := by
  simp [hi]

theorem vm_set_getElem?_ne {xs : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (hne : i ≠ j) :
    (xs.set i v)[j]?.getD 0#64 = xs[j]?.getD 0#64 := by
  by_cases hj : j < xs.length
  · have hj' : j < (xs.set i v).length := by simp [hj]
    rw [vm_getElem?_getD hj', vm_getElem?_getD hj, List.getElem_set_ne hne]
  · have hj' : ¬ j < (xs.set i v).length := by simp [hj]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hj), List.getElem?_eq_none (Nat.le_of_not_lt hj')]

theorem wp_load_vm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {a : Arg Val i64} {R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (i : Nat)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = xs[i]?.getD 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m :=
  wp_load_array64 heq hi hm (hk (xs[i]'hi) (vm_getElem?_getD hi).symm)

theorem wp_load_vm_sep2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 64)} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont rs} (i : Nat)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ array64 base xs ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = xs[i]?.getD 0#64 → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := by
  have hm' : (array64 base xs ⋆ (A ⋆ R)) m := by framecalc using hm
  exact wp_load_vm i heq hi hm' hk

theorem wp_store_vm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 64)} {v a : Arg Val i64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (i : Nat)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m', (array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array64 heq hi hm hk

theorem wp_store_vm_sep2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 64)} {v a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs} (i : Nat)
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (A ⋆ array64 base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ array64 base (xs.set i v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  have hm' : (array64 base xs ⋆ (A ⋆ R)) m := by framecalc using hm
  refine wp_store_array64 heq hi hm' fun m' hm'' => hk m' ?_
  framecalc using hm''

theorem wp_call_find_fn {Γ : Env} (hFind : Γ.Has "lqb0_find_fn" lqb0FindFnSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (R : Mem 64 → Prop)
    (modPtr : BitVec 64) (idx : Nat)
    (hmod : a1.val = modPtr) (hidx : a2.val.toNat = idx)
    (hv : ValidModBytes progBs m0) (hlt : idx < m0.fns.length)
    (hm : (Eq (progBs.At modPtr) ⋆ R) m)
    (hk : ∀ v : BitVec 64, v = BitVec.ofNat 64 (fnWordOff m0.fns idx) →
      wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (.call "lqb0_find_fn" (as := [i64, i64]) (bs := [i64]) (a1, a2, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hFind (a1.val, a2.val, ()) m _ X ⟨progBs, m0, R, hv, ?_, ?_, ?_⟩
  · change a2.val.toNat < m0.fns.length; rw [hidx]; exact hlt
  · change (Eq (progBs.At a1.val) ⋆ R) m; rw [hmod]; exact hm
  · change wp Γ Q X (k (BitVec.ofNat 64 (fnWordOff m0.fns a2.val.toNat), ())) m
    rw [hidx]; exact hk _ rfl

/-- Helper splitting `array64 base xs` around two disjoint slices (`srcOff + count ≤ dstOff`)
for `lqb0_copy_u64s`. -/
theorem wp_call_copy_u64s_slice {Γ : Env} (hCopy : Γ.Has "lqb0_copy_u64s" lqb0CopyU64sSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aDst aSrc aCnt : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (base : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop)
    (srcOff dstOff count : Nat)
    (hdst : aDst.val = base + BitVec.ofNat 64 (8 * dstOff))
    (hsrc : aSrc.val = base + BitVec.ofNat 64 (8 * srcOff))
    (hcnt : aCnt.val.toNat = count)
    (hdisj : srcOff + count ≤ dstOff) (hdstLe : dstOff + count ≤ xs.length)
    (hfit : 8 * count < 2 ^ 64)
    (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m',
      (array64 base (xs.take dstOff ++ (xs.drop srcOff).take count ++ xs.drop (dstOff + count)) ⋆
        R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "lqb0_copy_u64s" (as := [i64, i64, i64]) (bs := [])
      (aDst, aSrc, aCnt, ()) k) m := by
  let p1 := xs.take srcOff
  let srcS := (xs.drop srcOff).take count
  let mid := (xs.drop (srcOff + count)).take (dstOff - (srcOff + count))
  let dstS := (xs.drop dstOff).take count
  let suf := xs.drop (dstOff + count)
  have hlen1 : p1.length = srcOff := List.length_take_of_le (by omega)
  have hlenSrc : srcS.length = count := by
    simp [srcS, List.length_take, List.length_drop]; omega
  have hlenMid : mid.length = dstOff - (srcOff + count) := by
    simp [mid, List.length_take, List.length_drop]; omega
  have hlenDst : dstS.length = count := by
    simp [dstS, List.length_take, List.length_drop]; omega
  have htakeDst : xs.take dstOff = p1 ++ srcS ++ mid := by
    have hA : xs.take dstOff = (xs.take dstOff).take srcOff ++ (xs.take dstOff).drop srcOff :=
      (List.take_append_drop srcOff _).symm
    have hB : (xs.take dstOff).take srcOff = p1 := by
      simp [p1, List.take_take, Nat.min_eq_left (by omega : srcOff ≤ dstOff)]
    have hC : (xs.take dstOff).drop srcOff = (xs.drop srcOff).take (dstOff - srcOff) := by
      rw [List.drop_take]
    have hD : (xs.drop srcOff).take (dstOff - srcOff) = srcS ++ mid := by
      have := (List.take_append_drop count ((xs.drop srcOff).take (dstOff - srcOff))).symm
      rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
        show dstOff - srcOff - count = dstOff - (srcOff + count) by omega] at this
      exact this
    rw [hA, hB, hC, hD, ← List.append_assoc]
  have hcat : xs = p1 ++ srcS ++ mid ++ dstS ++ suf := by
    have h1 : xs = xs.take dstOff ++ xs.drop dstOff := (List.take_append_drop dstOff xs).symm
    have h2 : xs.drop dstOff = dstS ++ suf := by
      have := (List.take_append_drop count (xs.drop dstOff)).symm
      rwa [List.drop_drop] at this
    rw [h1, htakeDst, h2, ← List.append_assoc]
  have hsplit : array64 base xs =
      (array64 (base + BitVec.ofNat 64 (8 * dstOff)) dstS ⋆
        array64 (base + BitVec.ofNat 64 (8 * srcOff)) srcS ⋆
        (array64 base p1 ⋆
          array64 (base + BitVec.ofNat 64 (8 * (srcOff + count))) mid ⋆
          array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf)) := by
    conv => lhs; rw [hcat]
    rw [array64_append, array64_append, array64_append, array64_append]
    simp only [List.length_append, hlen1, hlenSrc, hlenMid, hlenDst,
      show srcOff + count + (dstOff - (srcOff + count)) = dstOff by omega]
    funext m0; apply propext; constructor <;> intro hh <;> framecalc using hh
  have hmSplit : (array64 (base + BitVec.ofNat 64 (8 * dstOff)) dstS ⋆
      array64 (base + BitVec.ofNat 64 (8 * srcOff)) srcS ⋆
      ((array64 base p1 ⋆
        array64 (base + BitVec.ofNat 64 (8 * (srcOff + count))) mid ⋆
        array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf) ⋆ R)) m := by
    rw [hsplit] at hm; framecalc using hm
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hCopy (aDst.val, aSrc.val, aCnt.val, ()) m _ X
    ⟨dstS, srcS, (array64 base p1 ⋆
      array64 (base + BitVec.ofNat 64 (8 * (srcOff + count))) mid ⋆
      array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf) ⋆ R,
      ?_, ?_, ?_, ?_, ?_⟩
  · change dstS.length = aCnt.val.toNat; rw [hcnt, hlenDst]
  · change srcS.length = aCnt.val.toNat; rw [hcnt, hlenSrc]
  · change 8 * aCnt.val.toNat < 2 ^ 64; rw [hcnt]; exact hfit
  · change (array64 aDst.val dstS ⋆ array64 aSrc.val srcS ⋆ _) m
    rw [hdst, hsrc]; exact hmSplit
  · intro m' hm'
    refine hk m' ?_
    have hrejoin : array64 base (xs.take dstOff ++ srcS ++ suf) =
        (array64 (base + BitVec.ofNat 64 (8 * dstOff)) srcS ⋆
          array64 (base + BitVec.ofNat 64 (8 * srcOff)) srcS ⋆
          (array64 base p1 ⋆
            array64 (base + BitVec.ofNat 64 (8 * (srcOff + count))) mid ⋆
            array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf)) := by
      rw [htakeDst]
      rw [array64_append, array64_append, array64_append, array64_append]
      simp only [List.length_append, hlen1, hlenSrc, hlenMid,
        show srcOff + count + (dstOff - (srcOff + count)) = dstOff by omega]
      funext m0; apply propext; constructor <;> intro hh <;> framecalc using hh
    rw [hrejoin]
    change (array64 aDst.val srcS ⋆ array64 aSrc.val srcS ⋆ _) m' at hm'
    rw [hdst, hsrc] at hm'
    framecalc using hm'

/-- Helper splitting `array64 base xs` around one slice `[dstOff .. dstOff + count)`
for `lqb0_zero_u64s`. -/
theorem wp_call_zero_u64s_slice {Γ : Env} (hZero : Γ.Has "lqb0_zero_u64s" lqb0ZeroU64sSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {aDst aCnt : Arg Val i64} {k : Tup Val [] → Expr Val Cont rs}
    (base : BitVec 64) (xs : List (BitVec 64)) (R : Mem 64 → Prop)
    (dstOff count : Nat)
    (hdst : aDst.val = base + BitVec.ofNat 64 (8 * dstOff))
    (hcnt : aCnt.val.toNat = count)
    (hdstLe : dstOff + count ≤ xs.length)
    (hfit : 8 * count < 2 ^ 64)
    (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m',
      (array64 base (xs.take dstOff ++ List.replicate count 0#64 ++ xs.drop (dstOff + count)) ⋆
        R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call "lqb0_zero_u64s" (as := [i64, i64]) (bs := []) (aDst, aCnt, ()) k) m := by
  let pre := xs.take dstOff
  let mid := (xs.drop dstOff).take count
  let suf := xs.drop (dstOff + count)
  have hlenPre : pre.length = dstOff := List.length_take_of_le (by omega)
  have hlenMid : mid.length = count := by simp [mid, List.length_take, List.length_drop]; omega
  have hcat : xs = pre ++ mid ++ suf := by
    have h1 : xs = pre ++ xs.drop dstOff := (List.take_append_drop dstOff xs).symm
    have h2 : xs.drop dstOff = mid ++ suf := by
      have := (List.take_append_drop count (xs.drop dstOff)).symm
      rwa [List.drop_drop] at this
    rw [h1, h2, List.append_assoc]
  have hsplit : array64 base xs =
      (array64 (base + BitVec.ofNat 64 (8 * dstOff)) mid ⋆
        (array64 base pre ⋆ array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf)) := by
    conv => lhs; rw [hcat]
    rw [array64_append, array64_append]
    simp only [List.length_append, hlenPre, hlenMid]
    funext m0; apply propext; constructor <;> intro hh <;> framecalc using hh
  have hmSplit : (array64 (base + BitVec.ofNat 64 (8 * dstOff)) mid ⋆
      ((array64 base pre ⋆
        array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf) ⋆ R)) m := by
    rw [hsplit] at hm; framecalc using hm
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine hZero (aDst.val, aCnt.val, ()) m _ X
    ⟨mid, (array64 base pre ⋆ array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf) ⋆ R,
      ?_, ?_, ?_, ?_⟩
  · change mid.length = aCnt.val.toNat; rw [hcnt, hlenMid]
  · change 8 * aCnt.val.toNat < 2 ^ 64; rw [hcnt]; exact hfit
  · change (array64 aDst.val mid ⋆ _) m; rw [hdst]; exact hmSplit
  · intro m' hm'
    refine hk m' ?_
    have hrejoin : array64 base (pre ++ List.replicate count 0#64 ++ suf) =
        (array64 (base + BitVec.ofNat 64 (8 * dstOff)) (List.replicate count 0#64) ⋆
          (array64 base pre ⋆ array64 (base + BitVec.ofNat 64 (8 * (dstOff + count))) suf)) := by
      rw [array64_append, array64_append]
      simp only [List.length_append, hlenPre, List.length_replicate]
      funext m0; apply propext; constructor <;> intro hh <;> framecalc using hh
    rw [hrejoin]
    change (array64 aDst.val (List.replicate aCnt.val.toNat 0#64) ⋆ _) m' at hm'
    rw [hdst, hcnt] at hm'
    framecalc using hm'

/-! ## 2. `regBankOk` / `savedFrameOk` / `savedFramesOk` / `VmStateOk` Preservation Lemmas -/

theorem slice_replace_length {α : Type} (xs repl : List α) (off count : Nat)
    (hrepl : repl.length = count) (hle : off + count ≤ xs.length) :
    (xs.take off ++ repl ++ xs.drop (off + count)).length = xs.length := by
  simp only [List.length_append, List.length_take_of_le (by omega : off ≤ xs.length),
    hrepl, List.length_drop]
  omega

theorem slice_replace_getElem?_lt {xs repl : List (BitVec 64)} {off count idx : Nat}
    (hrepl : repl.length = count) (hle : off + count ≤ xs.length) (hlt : idx < off) :
    (xs.take off ++ repl ++ xs.drop (off + count))[idx]?.getD 0#64 = xs[idx]?.getD 0#64 := by
  have h1 : idx < (xs.take off).length := by rw [List.length_take_of_le (by omega)]; exact hlt
  have h2 : idx < (xs.take off ++ repl).length := by rw [List.length_append]; omega
  have h3 : idx < (xs.take off ++ repl ++ xs.drop (off + count)).length := by
    rw [slice_replace_length xs repl off count hrepl hle]; omega
  rw [vm_getElem?_getD h3, vm_getElem?_getD (by omega),
    List.getElem_append_left h2, List.getElem_append_left h1, List.getElem_take]

theorem slice_replace_getElem?_mid {xs repl : List (BitVec 64)} {off count j : Nat}
    (hrepl : repl.length = count) (hle : off + count ≤ xs.length) (hj : j < count) :
    (xs.take off ++ repl ++ xs.drop (off + count))[off + j]?.getD 0#64 = repl[j]'(hrepl ▸ hj) := by
  have hpre : (xs.take off).length = off := List.length_take_of_le (by omega)
  have h1 : off + j < (xs.take off ++ repl).length := by rw [List.length_append, hpre, hrepl]; omega
  have h2 : off + j < (xs.take off ++ repl ++ xs.drop (off + count)).length := by
    rw [slice_replace_length xs repl off count hrepl hle]; omega
  rw [vm_getElem?_getD h2, List.getElem_append_left h1,
    List.getElem_append_right (by rw [hpre]; omega)]
  simp [hpre]

theorem regBankOk_of_eq {xs ys : List (BitVec 64)} {slot nr : Nat} {regs : List Nat}
    (h : regBankOk xs slot nr regs)
    (heq : ∀ r, r < nr → ys[vmHeaderWords + slot * vmFrameWords + r]?.getD 0#64 =
      xs[vmHeaderWords + slot * vmFrameWords + r]?.getD 0#64) :
    regBankOk ys slot nr regs := by
  rcases h with ⟨hl, hmax, hall⟩
  exact ⟨hl, hmax, fun r hr => ⟨(hall r hr).1, by rw [heq r hr, (hall r hr).2]⟩⟩

theorem savedFrameOk_of_eq {m0 : FlatMod0} {xs ys : List (BitVec 64)} {slot : Nat} {fr : Frame}
    (h : savedFrameOk m0 xs slot fr)
    (heq : ∀ idx, vmHeaderWords + slot * vmFrameWords ≤ idx →
      idx < vmHeaderWords + (slot + 1) * vmFrameWords →
      ys[idx]?.getD 0#64 = xs[idx]?.getD 0#64) :
    savedFrameOk m0 ys slot fr := by
  rcases h with ⟨fn, hfn, hdst, hpc, hrb, h0, h1, h2, h3⟩
  have hmax := hrb.2.1
  have hlt : ∀ k, k < vmFrameWords →
      vmHeaderWords + slot * vmFrameWords + k < vmHeaderWords + (slot + 1) * vmFrameWords := by
    intro k hk; rw [Nat.succ_mul]; omega
  refine ⟨fn, hfn, hdst, hpc,
    regBankOk_of_eq hrb fun r hr =>
      heq _ (by omega) (hlt r (by dsimp only [maxRegs, vmFrameWords] at hmax ⊢; omega)),
    ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (hlt 256 (by dsimp only [vmFrameWords]; omega))]; exact h0
  · rw [heq _ (by omega) (hlt 257 (by dsimp only [vmFrameWords]; omega))]; exact h1
  · rw [heq _ (by omega) (hlt 258 (by dsimp only [vmFrameWords]; omega))]; exact h2
  · rw [heq _ (by omega) (hlt 259 (by dsimp only [vmFrameWords]; omega))]; exact h3

theorem savedFramesOk_of_eq {m0 : FlatMod0} {xs ys : List (BitVec 64)}
    {d : Nat} {frs : List Frame} (h : savedFramesOk m0 xs d frs)
    (heq : ∀ idx, vmHeaderWords ≤ idx → idx < vmHeaderWords + d * vmFrameWords →
      ys[idx]?.getD 0#64 = xs[idx]?.getD 0#64) :
    savedFramesOk m0 ys d frs := by
  induction frs generalizing d with
  | nil =>
    cases d with
    | zero => trivial
    | succ _ => exact False.elim h
  | cons fr rest ih =>
    cases d with
    | zero => exact False.elim h
    | succ d' =>
      rcases h with ⟨hfr, hrest⟩
      refine ⟨savedFrameOk_of_eq hfr fun idx hlo hhi =>
          heq idx (Nat.le_trans (Nat.le_add_right _ _) hlo) hhi,
        ih hrest fun idx hlo hhi =>
          heq idx hlo (Nat.lt_of_lt_of_le hhi
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _))⟩

theorem regBankOk_set_reg {xs : List (BitVec 64)} {slot nr r : Nat} {regs : List Nat}
    {val : Nat} (hrb : regBankOk xs slot nr regs) (hr : r < nr) (hval : val < u64Mod)
    (hidx : vmHeaderWords + slot * vmFrameWords + r < xs.length) :
    regBankOk (xs.set (vmHeaderWords + slot * vmFrameWords + r) (BitVec.ofNat 64 val))
      slot nr (setNat regs r val) := by
  rcases hrb with ⟨hl, hmax, hall⟩
  refine ⟨by rw [setNat_length', hl], hmax, fun r' hr' => ?_⟩
  by_cases heq : r = r'
  · subst heq
    rw [nthNat_setNat_self (by omega), vm_set_getElem?_self hidx]
    exact ⟨hval, rfl⟩
  · rw [nthNat_setNat_ne heq, vm_set_getElem?_ne (by omega)]
    exact hall r' hr'

theorem sliceRegs_length (regs : List Nat) (start count : Nat) :
    (sliceRegs regs start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ k ih => simp [sliceRegs, ih]

theorem nthNat_sliceRegs (regs : List Nat) (start count j : Nat) (hj : j < count) :
    nthNat (sliceRegs regs start count) j = nthNat regs (start + j) := by
  induction count generalizing start j with
  | zero => cases hj
  | succ k ih =>
    cases j with
    | zero => simp [sliceRegs, nthNat]
    | succ j' =>
      simp only [sliceRegs, nthNat]
      rw [ih (start + 1) j' (by omega), show start + 1 + j' = start + (j' + 1) by omega]

theorem nthNat_append_left {xs ys : List Nat} {i : Nat} (hi : i < xs.length) :
    nthNat (xs ++ ys) i = nthNat xs i := by
  rw [nthNat_eq_getElem (by simp; omega), nthNat_eq_getElem hi, List.getElem_append_left hi]

theorem nthNat_append_right {xs ys : List Nat} {i : Nat} (hge : xs.length ≤ i)
    (hlt : i < (xs ++ ys).length) :
    nthNat (xs ++ ys) i = nthNat ys (i - xs.length) := by
  rw [nthNat_eq_getElem hlt, List.getElem_append_right hge,
    nthNat_eq_getElem (by simp at hlt; omega)]

theorem nthNat_replicate_zero (n i : Nat) : nthNat (List.replicate n 0) i = 0 := by
  by_cases hi : i < n
  · rw [nthNat_eq_getElem (by simp; exact hi), List.getElem_replicate]
  · induction n generalizing i with
    | zero => rfl
    | succ k ih =>
      cases i with
      | zero => omega
      | succ j => exact ih j (by omega)

theorem vmStateOk_header_lt {m0 : FlatMod0} {vmWords : List (BitVec 64)} {arenaBs : List UInt8}
    {st : ExecState} (hst : VmStateOk m0 vmWords arenaBs st) :
    8 ≤ vmWords.length ∧
    vmHeaderWords + (st.frames.length + 1) * vmFrameWords ≤ vmWords.length := by
  rcases hst with ⟨hlen, hdep, _, _⟩
  have hmul : (st.frames.length + 1) * vmFrameWords ≤ (m0.maxDepth + 1) * vmFrameWords :=
    Nat.mul_le_mul_right vmFrameWords (by omega)
  exact ⟨by dsimp only [vmHeaderWords] at hlen; omega, by omega⟩

theorem vm_ptr_add_idx (base : BitVec 64) (idx : Nat) :
    base + BitVec.ofNat 64 idx * 8 = base + BitVec.ofNat 64 (8 * idx) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

theorem bv64_frame_base (d : Nat) (hd : d ≤ 256) :
    (8 : BitVec 64) + BitVec.ofNat 64 d * 260 =
      BitVec.ofNat 64 (vmHeaderWords + d * vmFrameWords) := by
  apply BitVec.eq_of_toNat_eq
  simp only [vmHeaderWords, vmFrameWords, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl, show (260 : BitVec 64).toNat = 260 from rfl]
  have h1 : d % 2 ^ 64 = d := Nat.mod_eq_of_lt (by omega)
  have h2 : d * 260 % 2 ^ 64 = d * 260 := Nat.mod_eq_of_lt (by omega)
  have h3 : (8 + d * 260) % 2 ^ 64 = 8 + d * 260 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]

theorem bv64_frame_slot_ptr (vmPtr : BitVec 64) (d off : Nat) (hd : d ≤ 256) (hoff : off < 260) :
    vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + BitVec.ofNat 64 off) * 8 =
      vmPtr + BitVec.ofNat 64 (8 * (vmHeaderWords + d * vmFrameWords + off)) := by
  rw [bv64_frame_base d hd]
  have hsum : BitVec.ofNat 64 (vmHeaderWords + d * vmFrameWords) + BitVec.ofNat 64 off =
      BitVec.ofNat 64 (vmHeaderWords + d * vmFrameWords + off) := by
    apply BitVec.eq_of_toNat_eq
    simp only [vmHeaderWords, vmFrameWords, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : (8 + d * 260) % 2 ^ 64 = 8 + d * 260 := Nat.mod_eq_of_lt (by omega)
    have h2 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h3 : (8 + d * 260 + off) % 2 ^ 64 = 8 + d * 260 + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, h3]
  rw [hsum, vm_ptr_add_idx]

theorem bv64_frame_next_ptr (vmPtr : BitVec 64) (d : Nat) (hd : d ≤ 256) :
    vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 d * 260 + 260) * 8 =
      vmPtr + BitVec.ofNat 64 (8 * (8 + d * 260 + 260)) := by
  rw [bv64_frame_base d hd]
  have hsum : BitVec.ofNat 64 (vmHeaderWords + d * vmFrameWords) + (260 : BitVec 64) =
      BitVec.ofNat 64 (8 + d * 260 + 260) := by
    apply BitVec.eq_of_toNat_eq
    simp only [vmHeaderWords, vmFrameWords, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (260 : BitVec 64).toNat = 260 from rfl]
    have h1 : (8 + d * 260) % 2 ^ 64 = 8 + d * 260 := Nat.mod_eq_of_lt (by omega)
    have h2 : (8 + d * 260 + 260) % 2 ^ 64 = 8 + d * 260 + 260 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
  rw [hsum, vm_ptr_add_idx]

theorem bv64_ptr_add_off_mul8 (vmPtr : BitVec 64) (baseIdx off : Nat)
    (h1 : baseIdx < 2 ^ 30) (h2 : off < 256) :
    vmPtr + BitVec.ofNat 64 (8 * baseIdx) + BitVec.ofNat 64 off * 8 =
      vmPtr + BitVec.ofNat 64 (8 * (baseIdx + off)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl]
  have ha : (8 * baseIdx) % 2 ^ 64 = 8 * baseIdx := Nat.mod_eq_of_lt (by omega)
  have hb : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  have hc : (off * 8) % 2 ^ 64 = off * 8 := Nat.mod_eq_of_lt (by omega)
  have hd : (8 * baseIdx + off * 8) % 2 ^ 64 = 8 * baseIdx + off * 8 := Nat.mod_eq_of_lt (by omega)
  have he : (8 * (baseIdx + off)) % 2 ^ 64 = 8 * (baseIdx + off) := Nat.mod_eq_of_lt (by omega)
  rw [ha, hb, hc, hd, he]; omega

theorem bv64_shr8_u8_ofNat (w : BitVec 64) :
    ((w >>> 8) &&& 0xFF).toNat = (Nat.shiftRight w.toNat 8) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem bv64_shr16_u8_ofNat (w : BitVec 64) :
    ((w >>> 16) &&& 0xFF).toNat = (Nat.shiftRight w.toNat 16) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem bv64_shr24_u8_ofNat (w : BitVec 64) :
    ((w >>> 24) &&& 0xFF).toNat = (Nat.shiftRight w.toNat 24) % 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem bv64_shr32_u32_ofNat (w : BitVec 64) :
    (w >>> 32).toNat = (Nat.shiftRight w.toNat 32) % u32Mod := by
  have hw := w.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show Nat.shiftRight w.toNat 32 = w.toNat / 2 ^ 32 from Nat.shiftRight_eq_div_pow _ _]
  have hlt : w.toNat / 2 ^ 32 < u32Mod := by dsimp only [u32Mod]; omega
  exact (Nat.mod_eq_of_lt hlt).symm

theorem bv64_and_u8_ofNat (w : BitVec 64) :
    (w &&& 0xFF).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (0xFF : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem bv64_pack_dst_nr_lo {dst nr : Nat} (hdst : dst < 256) (hnr : nr < 256) :
    ((BitVec.ofNat 64 dst ||| (BitVec.ofNat 64 nr <<< 8)) &&& 0xFF).toNat = dst := by
  rw [bv64_and_u8_ofNat, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : dst < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : nr < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : nr * 2 ^ 8 < 2 ^ 64),
    Nat.or_comm, nat_shl_or_lt (by omega : dst < 2 ^ 8)]
  omega

theorem bv64_pack_dst_nr_hi {dst nr : Nat} (hdst : dst < 256) (hnr : nr < 256) :
    (((BitVec.ofNat 64 dst ||| (BitVec.ofNat 64 nr <<< 8)) >>> 8) &&& 0xFF).toNat = nr := by
  rw [bv64_shr8_u8_ofNat, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : dst < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : nr < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : nr * 2 ^ 8 < 2 ^ 64),
    Nat.or_comm, nat_shl_or_lt (by omega : dst < 2 ^ 8),
    show Nat.shiftRight (nr * 2 ^ 8 + dst) 8 = (nr * 2 ^ 8 + dst) / 2 ^ 8 from
      Nat.shiftRight_eq_div_pow _ _]
  omega

/-- Pure post-state preservation lemma for `lqb0_step_call`. -/
theorem vmStateOk_after_call {m0 : FlatMod0} {vmWords : List (BitVec 64)}
    {arenaBs : List UInt8} {st : ExecState} {fn callee : FlatFn0} {ins : Instr0}
    (hst : VmStateOk m0 vmWords arenaBs st)
    (hfn : getFn? m0.fns st.fnIdx = some fn)
    (hcallee : getFn? m0.fns ins.imm = some callee)
    (hdstOk : ins.dst < fn.numRegs) (hargLe : ins.src1 + ins.src2 ≤ fn.numRegs)
    (hnaEq : ins.src2 = callee.numArgs) (hcalNaNr : callee.numArgs ≤ callee.numRegs)
    (hcalNrMax : callee.numRegs ≤ maxRegs) (hdepLt : st.frames.length < m0.maxDepth)
    (hpc1Lt : st.pc + 1 < u64Mod) :
    let curBase := 8 + st.frames.length * 260
    let nxtBase := curBase + 260
    let ws1 := vmWords.set (curBase + 256) (BitVec.ofNat 64 (fnWordOff m0.fns st.fnIdx + 1))
    let ws2 := ws1.set (curBase + 257) (BitVec.ofNat 64 fn.code.length)
    let ws3 := ws2.set (curBase + 258) (BitVec.ofNat 64 (st.pc + 1))
    let ws4 := ws3.set (curBase + 259)
      (BitVec.ofNat 64 ins.dst ||| BitVec.ofNat 64 fn.numRegs <<< 8)
    let ws5 := ws4.take nxtBase ++ (ws4.drop (curBase + ins.src1)).take ins.src2 ++
      ws4.drop (nxtBase + ins.src2)
    let ws6 := ws5.take (nxtBase + callee.numArgs) ++
      List.replicate (callee.numRegs - callee.numArgs) 0#64 ++
      ws5.drop (nxtBase + callee.numArgs + (callee.numRegs - callee.numArgs))
    let wsFin := ((((ws6.set 0 (BitVec.ofNat 64 (fnWordOff m0.fns ins.imm + 1))).set
      1 (BitVec.ofNat 64 callee.code.length)).set
      2 (BitVec.ofNat 64 callee.numRegs)).set
      3 0).set
      4 (BitVec.ofNat 64 (st.frames.length + 1))
    let cRegs := sliceRegs st.regs ins.src1 ins.src2 ++
      List.replicate (callee.numRegs - callee.numArgs) 0
    let fr : Frame := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := ins.dst, regs := st.regs }
    VmStateOk m0 wsFin arenaBs
      { fnIdx := ins.imm, pc := 0, regs := cRegs, mem := st.mem,
        frames := fr :: st.frames, remDepth := st.remDepth - 1 } := by
  intro curBase nxtBase ws1 ws2 ws3 ws4 ws5 ws6 wsFin cRegs fr
  obtain ⟨hvmLen, hdepSum, hmemEq, fn', hfn', _, _, _, _, _, _, hrb, hfrs⟩ := hst
  have hfnEq : fn' = fn := by rw [hfn] at hfn'; exact (Option.some.inj hfn').symm
  subst fn'
  have hnrMax : fn.numRegs ≤ 255 := hrb.2.1
  have hvmNxtLe : 8 + (st.frames.length + 2) * 260 ≤ vmWords.length := by
    have h1 : (st.frames.length + 2) * 260 ≤ (m0.maxDepth + 1) * 260 :=
      Nat.mul_le_mul_right 260 (by omega)
    have h2 : vmWords.length = 8 + (m0.maxDepth + 1) * 260 := hvmLen
    exact Nat.le_trans (Nat.add_le_add_left h1 8) (Nat.le_of_eq h2.symm)
  have hvmCurLe : 8 + (st.frames.length + 1) * 260 ≤ vmWords.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 260 (Nat.le_succ _)) 8) hvmNxtLe
  have hws4Len : ws4.length = vmWords.length := by simp [ws4, ws3, ws2, ws1]
  have hws5Len : ws5.length = vmWords.length := by
    rw [slice_replace_length ws4 _ nxtBase ins.src2
      (by simp [List.length_take, List.length_drop, hws4Len]
          dsimp only [curBase, maxRegs] at *; omega)
      (by rw [hws4Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega), hws4Len]
  have hws6Len : ws6.length = vmWords.length := by
    rw [slice_replace_length ws5 _ (nxtBase + callee.numArgs)
      (callee.numRegs - callee.numArgs) List.length_replicate
      (by rw [hws5Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega), hws5Len]
  have hwsFinLen : wsFin.length = vmWords.length := by simp [wsFin, hws6Len]
  have hwsFin_ge8 : ∀ idx, 8 ≤ idx → wsFin[idx]?.getD 0#64 = ws6[idx]?.getD 0#64 := by
    intro idx h8; simp only [wsFin]
    rw [vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
      vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
      vm_set_getElem?_ne (by omega)]
  have hws6_ltNxt : ∀ idx, idx < nxtBase → ws6[idx]?.getD 0#64 = ws4[idx]?.getD 0#64 := by
    intro idx hlt
    have h1 := slice_replace_getElem?_lt (xs := ws5)
      (repl := List.replicate (callee.numRegs - callee.numArgs) 0#64)
      (off := nxtBase + callee.numArgs) (count := callee.numRegs - callee.numArgs)
      (idx := idx) List.length_replicate
      (by rw [hws5Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega) (by omega)
    have h2 := slice_replace_getElem?_lt (xs := ws4)
      (repl := (ws4.drop (curBase + ins.src1)).take ins.src2)
      (off := nxtBase) (count := ins.src2) (idx := idx)
      (by simp [List.length_take, List.length_drop, hws4Len]
          dsimp only [curBase, maxRegs] at *; omega)
      (by rw [hws4Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega) hlt
    exact h1.trans h2
  have hws4_ltMeta : ∀ idx, idx < curBase + 256 →
      ws4[idx]?.getD 0#64 = vmWords[idx]?.getD 0#64 := by
    intro idx hlt; simp only [ws4, ws3, ws2, ws1]
    rw [vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
      vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega)]
  refine ⟨by rw [hwsFinLen, hvmLen], by simp; omega, hmemEq, callee, hcallee, ?_, ?_, ?_, ?_,
    ?_, by dsimp only [u64Mod]; omega, ?_, ?_⟩
  · simp only [wsFin]
    rw [vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
      vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
      vm_set_getElem?_self (by rw [hws6Len]; omega)]
  · simp only [wsFin]
    rw [vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
      vm_set_getElem?_ne (by omega), vm_set_getElem?_self (by simp [hws6Len]; omega)]
  · simp only [wsFin]
    rw [vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
      vm_set_getElem?_self (by simp [hws6Len]; omega)]
  · simp only [wsFin]
    rw [vm_set_getElem?_ne (by omega), vm_set_getElem?_self (by simp [hws6Len]; omega)]; rfl
  · simp only [wsFin]
    rw [vm_set_getElem?_self (by simp [hws6Len]; omega)]; rfl
  · refine ⟨by simp [cRegs, sliceRegs_length, hnaEq]; omega, hcalNrMax, fun r hr => ?_⟩
    have hslotEq : vmHeaderWords + (st.frames.length + 1) * vmFrameWords + r =
        nxtBase + r := by dsimp only [nxtBase, curBase, vmHeaderWords, vmFrameWords]; omega
    dsimp only [List.length_cons]
    rw [hslotEq, hwsFin_ge8 _ (by dsimp only [nxtBase, curBase]; omega)]
    by_cases hltA : r < callee.numArgs
    · have h1 := slice_replace_getElem?_lt (xs := ws5)
        (repl := List.replicate (callee.numRegs - callee.numArgs) 0#64)
        (off := nxtBase + callee.numArgs) (count := callee.numRegs - callee.numArgs)
        (idx := nxtBase + r) List.length_replicate
        (by rw [hws5Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega) (by omega)
      have h2 := slice_replace_getElem?_mid (xs := ws4)
        (repl := (ws4.drop (curBase + ins.src1)).take ins.src2)
        (off := nxtBase) (count := ins.src2) (j := r)
        (by simp [List.length_take, List.length_drop, hws4Len]
            dsimp only [curBase, maxRegs] at *; omega)
        (by rw [hws4Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega) (by omega)
      rw [h1, h2]
      have hget : ((ws4.drop (curBase + ins.src1)).take ins.src2)[r]'(by
          simp [List.length_take, List.length_drop, hws4Len]
          dsimp only [curBase, maxRegs] at *; omega) =
          ws4[curBase + ins.src1 + r]'(by
            rw [hws4Len]; dsimp only [curBase, maxRegs] at *; omega) := by
        simp [List.getElem_take, List.getElem_drop]
      rw [hget, ← vm_getElem?_getD (by rw [hws4Len]; dsimp only [curBase, maxRegs] at *; omega),
        hws4_ltMeta (curBase + ins.src1 + r) (by dsimp only [maxRegs] at *; omega),
        nthNat_append_left (by rw [sliceRegs_length]; omega),
        nthNat_sliceRegs st.regs ins.src1 ins.src2 r (by omega)]
      have hrb' := hrb.2.2 (ins.src1 + r) (by omega)
      simpa only [curBase, Nat.add_assoc] using hrb'
    · have h1 := slice_replace_getElem?_mid (xs := ws5)
        (repl := List.replicate (callee.numRegs - callee.numArgs) 0#64)
        (off := nxtBase + callee.numArgs) (count := callee.numRegs - callee.numArgs)
        (j := r - callee.numArgs) List.length_replicate
        (by rw [hws5Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega) (by omega)
      rw [show nxtBase + r = nxtBase + callee.numArgs + (r - callee.numArgs) by omega, h1,
        List.getElem_replicate,
        nthNat_append_right (by rw [sliceRegs_length]; omega)
          (by simp [sliceRegs_length, hnaEq]; omega),
        nthNat_replicate_zero]
      exact ⟨by dsimp only [u64Mod]; omega, rfl⟩
  · refine ⟨⟨fn, hfn, hdstOk, hpc1Lt, ?_, ?_, ?_, ?_, ?_⟩,
      savedFramesOk_of_eq hfrs fun idx hlo hhi => by
        rw [hwsFin_ge8 idx (by dsimp only [vmHeaderWords] at hlo; omega),
          hws6_ltNxt idx (by
            dsimp only [nxtBase, curBase, vmHeaderWords, vmFrameWords] at hhi ⊢; omega),
          hws4_ltMeta idx (by
            dsimp only [curBase, vmHeaderWords, vmFrameWords] at hhi ⊢; omega)]⟩
    · exact regBankOk_of_eq hrb fun r hr => by
        rw [hwsFin_ge8 _ (by dsimp only [vmHeaderWords]; omega),
          hws6_ltNxt _ (by
            dsimp only [nxtBase, curBase, vmHeaderWords, vmFrameWords, maxRegs] at *; omega),
          hws4_ltMeta _ (by
            dsimp only [curBase, vmHeaderWords, vmFrameWords, maxRegs] at *; omega)]
    · rw [hwsFin_ge8 _ (by dsimp only [vmHeaderWords]; omega),
        hws6_ltNxt _ (by dsimp only [nxtBase, curBase, vmHeaderWords, vmFrameWords]; omega)]
      simp only [ws4, ws3, ws2, ws1]
      rw [vm_set_getElem?_ne (by dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega),
        vm_set_getElem?_ne (by dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega),
        vm_set_getElem?_ne (by dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega),
        vm_set_getElem?_self (by dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega)]
    · rw [hwsFin_ge8 _ (by dsimp only [vmHeaderWords]; omega),
        hws6_ltNxt _ (by dsimp only [nxtBase, curBase, vmHeaderWords, vmFrameWords]; omega)]
      simp only [ws4, ws3, ws2, ws1]
      rw [vm_set_getElem?_ne (by dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega),
        vm_set_getElem?_ne (by dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega),
        vm_set_getElem?_self (by simp; dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega)]
    · rw [hwsFin_ge8 _ (by dsimp only [vmHeaderWords]; omega),
        hws6_ltNxt _ (by dsimp only [nxtBase, curBase, vmHeaderWords, vmFrameWords]; omega)]
      simp only [ws4, ws3, ws2, ws1]
      rw [vm_set_getElem?_ne (by dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega),
        vm_set_getElem?_self (by simp; dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega)]
    · rw [hwsFin_ge8 _ (by dsimp only [vmHeaderWords]; omega),
        hws6_ltNxt _ (by dsimp only [nxtBase, curBase, vmHeaderWords, vmFrameWords]; omega)]
      simp only [ws4, ws3, ws2, ws1]
      rw [vm_set_getElem?_self (by simp; dsimp only [curBase, vmHeaderWords, vmFrameWords]; omega)]

/-! ## 3. WP Proof: `lqb0_step_call_wp` -/

theorem lqb0_step_call_wp (Γ : Env)
    (hFind : Γ.Has "lqb0_find_fn" lqb0FindFnSpec)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hCopyU64 : Γ.Has "lqb0_copy_u64s" lqb0CopyU64sSpec)
    (hZeroU64 : Γ.Has "lqb0_zero_u64s" lqb0ZeroU64sSpec) :
    ∀ xs m Q X, lqb0StepCallSpec xs m Q X → Func.wp Γ lqb0_step_call_body xs m Q X := by
  rintro ⟨modPtr, numFns, maxDepth, vmPtr, w, ⟨⟩⟩ m Q X
    ⟨progBs, m0, vmWords, arenaBs, st, fn, ins, R, hv, hnfBv, hmdBv, hst, hfn, hins,
      hkind, hdec, hm, hPost⟩
  unfold Func.wp lqb0_step_call_body
  obtain ⟨hlenLt, hmod8, hge2, _, _, _, _, hnfPos, hnfLt, _, hmdLe⟩ := validModBytes_props hv
  have hstOrig := hst
  have ⟨hvmGe8, hvmCurLe⟩ := vmStateOk_header_lt hst
  obtain ⟨hvmLen, hdepSum, hmemEq, fn', hfn', hvm0, hvm1, hvm2, hvm3, hvm4, hpcLt, hrb, hfrs⟩ := hst
  have hfnEq : fn' = fn := by rw [hfn] at hfn'; exact (Option.some.inj hfn').symm
  subst fn'
  obtain ⟨_, hnrMax, hcurOffLe, _, _, _, hcurIns⟩ := validModBytes_fn_props hv hfn
  obtain ⟨hpcCode, _⟩ := hcurIns st.pc ins hins
  have hfitProg : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have hdstEq : ((w >>> 8) &&& 0xFF).toNat = ins.dst := by
    rw [bv64_shr8_u8_ofNat, ← hdec]; rfl
  have hsrc1Eq : ((w >>> 16) &&& 0xFF).toNat = ins.src1 := by
    rw [bv64_shr16_u8_ofNat, ← hdec]; rfl
  have hsrc2Eq : ((w >>> 24) &&& 0xFF).toNat = ins.src2 := by
    rw [bv64_shr24_u8_ofNat, ← hdec]; rfl
  have himmEq : (w >>> 32).toNat = ins.imm := by
    rw [bv64_shr32_u32_ofNat, ← hdec]; rfl
  have hdstLt256 : ins.dst < 256 := by
    rw [← hdstEq, bv64_shr8_u8_ofNat]; exact Nat.mod_lt _ (by omega)
  have hsrc1Lt256 : ins.src1 < 256 := by
    rw [← hsrc1Eq, bv64_shr16_u8_ofNat]; exact Nat.mod_lt _ (by omega)
  have hsrc2Lt256 : ins.src2 < 256 := by
    rw [← hsrc2Eq, bv64_shr24_u8_ofNat]; exact Nat.mod_lt _ (by omega)
  have hnrLt64 : fn.numRegs < 2 ^ 64 := by omega
  have hmdLt64 : m0.maxDepth < 2 ^ 64 := by dsimp only [maxAllowedDepth] at hmdLe; omega
  have hnfLt64 : m0.fns.length < 2 ^ 64 := by dsimp only [u32Mod] at hnfLt; omega
  have hcurNrNat : (BitVec.ofNat 64 fn.numRegs).toNat = fn.numRegs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnrLt64]
  have hnfNat : numFns.toNat = m0.fns.length := by
    rw [hnfBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnfLt64]
  have hmdNat : maxDepth.toNat = m0.maxDepth := by
    rw [hmdBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmdLt64]
  have hstepCall : stepInstr m0 fn st ins =
      if Nat.ble (ins.dst + 1) fn.numRegs then
        match getFn? m0.fns ins.imm with
        | none => .stuck
        | some callee =>
          if Nat.beq ins.src2 callee.numArgs && Nat.ble (ins.src1 + ins.src2) fn.numRegs then
            if Nat.ble 1 st.remDepth then
              let args := sliceRegs st.regs ins.src1 ins.src2
              let cRegs := args ++ List.replicate (callee.numRegs - callee.numArgs) 0
              let fr : Frame := { fnIdx := st.fnIdx, pc := st.pc + 1,
                                  dstReg := ins.dst, regs := st.regs }
              .cont { fnIdx := ins.imm, pc := 0, regs := cRegs,
                      mem := st.mem, frames := fr :: st.frames,
                      remDepth := st.remDepth - 1 }
            else .stuck
          else .stuck
      else .stuck := by
    unfold stepInstr; dsimp only; rw [hkind]; rfl
  rw [hstepCall] at hPost
  c0_hfast_nogrp_nobound
  refine wp_load_vm_sep2 2 rfl (by omega) hm fun curNr hcurNr => ?_
  rw [hvm2] at hcurNr; subst hcurNr
  c0_hfast_nogrp_nobound
  · have hge : fn.numRegs ≤ ins.dst := by
      have hc : (BitVec.ofNat 64 fn.numRegs).toNat ≤ ((w >>> 8) &&& 0xFF).toNat := ‹_›
      rwa [hcurNrNat, hdstEq] at hc
    have hble : Nat.ble (ins.dst + 1) fn.numRegs = false := by
      cases hc : Nat.ble (ins.dst + 1) fn.numRegs with
      | false => rfl
      | true => have := Nat.ble_eq.mp hc; omega
    rw [hble] at hPost; exact hPost vmWords m rfl hm
  · have hdstOk : ins.dst < fn.numRegs := by
      have hc : ¬ (BitVec.ofNat 64 fn.numRegs).toNat ≤ ((w >>> 8) &&& 0xFF).toNat := ‹_›
      rw [hcurNrNat, hdstEq] at hc; omega
    have hge : m0.fns.length ≤ ins.imm := by
      have hc : numFns.toNat ≤ (w >>> 32).toNat := ‹_›
      rwa [hnfNat, himmEq] at hc
    have hble : Nat.ble (ins.dst + 1) fn.numRegs = true := Nat.ble_eq.mpr (by omega)
    simp only [hble, ↓reduceIte, getFn?_none_of_ge hge] at hPost
    exact hPost vmWords m rfl hm
  · have hdstOk : ins.dst < fn.numRegs := by
      have hc : ¬ (BitVec.ofNat 64 fn.numRegs).toNat ≤ ((w >>> 8) &&& 0xFF).toNat := ‹_›
      rw [hcurNrNat, hdstEq] at hc; omega
    have himmLt : ins.imm < m0.fns.length := by
      have hc : ¬ numFns.toNat ≤ (w >>> 32).toNat := ‹_›
      rw [hnfNat, himmEq] at hc; omega
    have hbleDst : Nat.ble (ins.dst + 1) fn.numRegs = true := Nat.ble_eq.mpr (by omega)
    obtain ⟨callee, hcallee⟩ := getFn?_exists_of_lt himmLt
    simp only [hbleDst, ↓reduceIte, hcallee] at hPost
    obtain ⟨hcalNaNr, hcalNrMax, hcalOffLe, hcalNa, hcalNr, hcalCl, _⟩ :=
      validModBytes_fn_props hv hcallee
    refine wp_call_find_fn hFind progBs m0 (array64 vmPtr vmWords ⋆ R) modPtr ins.imm rfl himmEq
      hv himmLt (by framecalc using hm) fun calHdrOff hcalHdrOff => ?_
    c0_hfast_nogrp_nobound
    have hcalOffLt64 : fnWordOff m0.fns ins.imm < 2 ^ 64 := by
      dsimp only [maxArenaLen] at hlenLt; omega
    have hcalMul8 : (calHdrOff * 8).toNat = 8 * fnWordOff m0.fns ins.imm := by
      rw [hcalHdrOff, BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt hcalOffLt64, Nat.mul_comm,
        Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
    have hcalBd : 8 * fnWordOff m0.fns ins.imm + 8 ≤ progBs.length := by omega
    refine wp_call_load_le8 hLoad progBs (array64 vmPtr vmWords ⋆ R) modPtr
      (8 * fnWordOff m0.fns ins.imm) rfl hcalMul8 hfitProg hcalBd (by framecalc using hm)
      fun calHdr hcalHdr => ?_
    have hcalNaBv : (calHdr &&& 0xFF).toNat = callee.numArgs := by
      rw [bv64_and_u8_ofNat, hcalHdr, hcalNa]
    have hcalNrBv : ((calHdr >>> 8) &&& 0xFF).toNat = callee.numRegs := by
      rw [bv64_shr8_u8_ofNat, hcalHdr, hcalNr]
    have hcalClBv : (calHdr >>> 32).toNat = callee.code.length := by
      rw [bv64_shr32_u32_ofNat, hcalHdr, hcalCl]
    c0_hfast_nogrp_nobound
    · have hne : ins.src2 ≠ callee.numArgs := by
        intro heq; apply (‹¬ ((w >>> 24) &&& 0xFF) = (calHdr &&& 0xFF)›)
        apply BitVec.eq_of_toNat_eq; rw [hsrc2Eq, hcalNaBv, heq]
      have hbeq : Nat.beq ins.src2 callee.numArgs = false := by
        cases hc : Nat.beq ins.src2 callee.numArgs with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp hc) hne
      simp only [hbeq, Bool.false_and] at hPost
      exact hPost vmWords m rfl hm
    · have hgt : fn.numRegs < ins.src1 + ins.src2 := by
        have hc : (BitVec.ofNat 64 fn.numRegs).toNat <
            (((w >>> 16) &&& 0xFF) + ((w >>> 24) &&& 0xFF)).toNat := ‹_›
        rw [hcurNrNat, BitVec.toNat_add] at hc
        change fn.numRegs <
            (((w >>> 16) &&& 0xFF).toNat + ((w >>> 24) &&& 0xFF).toNat) % 2 ^ 64 at hc
        rw [hsrc1Eq, hsrc2Eq, Nat.mod_eq_of_lt (by omega : ins.src1 + ins.src2 < 2 ^ 64)] at hc
        exact hc
      have hble : Nat.ble (ins.src1 + ins.src2) fn.numRegs = false := by
        cases hc : Nat.ble (ins.src1 + ins.src2) fn.numRegs with
        | false => rfl
        | true => have := Nat.ble_eq.mp hc; omega
      simp only [hble, Bool.and_false] at hPost
      exact hPost vmWords m rfl hm
    · have hnaEq : ins.src2 = callee.numArgs := by
        have heq : ((w >>> 24) &&& 0xFF) = (calHdr &&& 0xFF) := ‹_›
        have := congrArg BitVec.toNat heq; rwa [hsrc2Eq, hcalNaBv] at this
      have hargLe : ins.src1 + ins.src2 ≤ fn.numRegs := by
        have hc : ¬ (BitVec.ofNat 64 fn.numRegs).toNat <
            (((w >>> 16) &&& 0xFF) + ((w >>> 24) &&& 0xFF)).toNat := ‹_›
        rw [hcurNrNat, BitVec.toNat_add] at hc
        change ¬ fn.numRegs <
            (((w >>> 16) &&& 0xFF).toNat + ((w >>> 24) &&& 0xFF).toNat) % 2 ^ 64 at hc
        rw [hsrc1Eq, hsrc2Eq, Nat.mod_eq_of_lt (by omega : ins.src1 + ins.src2 < 2 ^ 64)] at hc
        omega
      have hcond1 : (Nat.beq ins.src2 callee.numArgs &&
          Nat.ble (ins.src1 + ins.src2) fn.numRegs) = true := by
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]; exact ⟨hnaEq, hargLe⟩
      simp only [hcond1, ↓reduceIte] at hPost
      refine wp_load_vm_sep2 4 rfl (by omega) hm fun depthBv hdepthBv => ?_
      rw [hvm4] at hdepthBv; subst hdepthBv
      have hdepLt64 : st.frames.length < 2 ^ 64 := by omega
      have hdepNat : (BitVec.ofNat 64 st.frames.length).toNat = st.frames.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt64]
      c0_hfast_nogrp_nobound
      · have hge : m0.maxDepth ≤ st.frames.length := by
          have hc : maxDepth.toNat ≤ (BitVec.ofNat 64 st.frames.length).toNat := ‹_›
          rwa [hmdNat, hdepNat] at hc
        have hrem0 : st.remDepth = 0 := by omega
        rw [hrem0] at hPost; exact hPost vmWords m rfl hm
      · have hdepLt : st.frames.length < m0.maxDepth := by
          have hc : ¬ maxDepth.toNat ≤ (BitVec.ofNat 64 st.frames.length).toNat := ‹_›
          rw [hmdNat, hdepNat] at hc; omega
        have hbleRem : Nat.ble 1 st.remDepth = true := Nat.ble_eq.mpr (by omega)
        simp only [hbleRem, ↓reduceIte] at hPost
        have hmdLe256 : m0.maxDepth ≤ 256 := hmdLe
        have hdepLe256 : st.frames.length ≤ 256 := by omega
        have hvmNxtLe : 8 + (st.frames.length + 2) * 260 ≤ vmWords.length := by
          have h1 : (st.frames.length + 2) * 260 ≤ (m0.maxDepth + 1) * 260 :=
            Nat.mul_le_mul_right 260 (by omega)
          have h2 : vmWords.length = 8 + (m0.maxDepth + 1) * 260 := hvmLen
          exact Nat.le_trans (Nat.add_le_add_left h1 8) (Nat.le_of_eq h2.symm)
        have hvmCurLe' : 8 + (st.frames.length + 1) * 260 ≤ vmWords.length :=
          Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 260 (Nat.le_succ _)) 8) hvmNxtLe
        let curBase := 8 + st.frames.length * 260
        let nxtBase := curBase + 260
        have hcurBaseBv : (8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260 =
            BitVec.ofNat 64 curBase := bv64_frame_base st.frames.length hdepLe256
        have hptrAdd : ∀ (off : Nat), off < 260 →
            vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260 +
              BitVec.ofNat 64 off) * 8 =
            vmPtr + BitVec.ofNat 64 (8 * (curBase + off)) :=
          fun off hoff => bv64_frame_slot_ptr vmPtr st.frames.length off hdepLe256 hoff
        refine wp_load_vm_sep2 0 rfl (by omega) hm fun v0 hv0 => ?_
        rw [hvm0] at hv0; subst hv0
        refine wp_store_vm_sep2 (curBase + 256) (hptrAdd 256 (by decide))
          (by dsimp only [curBase]; omega) hm fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        refine wp_load_vm_sep2 1 rfl (by simp; omega) hm1 fun v1 hv1 => ?_
        rw [vm_set_getElem?_ne (by dsimp only [curBase]; omega), hvm1] at hv1
        subst hv1
        refine wp_store_vm_sep2 (curBase + 257) (hptrAdd 257 (by decide))
          (by simp; dsimp only [curBase]; omega) hm1 fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        refine wp_load_vm_sep2 3 rfl (by simp; omega) hm2 fun v3 hv3 => ?_
        rw [vm_set_getElem?_ne (by dsimp only [curBase]; omega),
          vm_set_getElem?_ne (by dsimp only [curBase]; omega), hvm3] at hv3
        subst hv3
        c0_hfast_nogrp_nobound
        refine wp_store_vm_sep2 (curBase + 258) (hptrAdd 258 (by decide))
          (by simp; dsimp only [curBase]; omega) hm2 fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm_sep2 (curBase + 259) (hptrAdd 259 (by decide))
          (by simp; dsimp only [curBase]; omega) hm3 fun m4 hm4 => ?_
        c0_hfast_nogrp_nobound
        let ws1 := vmWords.set (curBase + 256) (BitVec.ofNat 64 (fnWordOff m0.fns st.fnIdx + 1))
        let ws2 := ws1.set (curBase + 257) (BitVec.ofNat 64 fn.code.length)
        let ws3 := ws2.set (curBase + 258) (BitVec.ofNat 64 (st.pc + 1))
        let ws4 := ws3.set (curBase + 259)
          (BitVec.ofNat 64 ins.dst ||| BitVec.ofNat 64 fn.numRegs <<< 8)
        have hpc1Eq : BitVec.ofNat 64 st.pc + (1 : BitVec 64) = BitVec.ofNat 64 (st.pc + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hpcLt]
        have hdstBvEq : (w >>> 8) &&& 0xFF = BitVec.ofNat 64 ins.dst := by
          apply BitVec.eq_of_toNat_eq
          rw [hdstEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hws4Len : ws4.length = vmWords.length := by simp [ws4, ws3, ws2, ws1]
        have hm4' : (array64 vmPtr ws4 ⋆ (Eq (progBs.At modPtr) ⋆ R)) m4 := by
          have hmetaEq : ((w >>> 8) &&& 0xFF) ||| BitVec.ofNat 64 fn.numRegs <<< 8 =
              BitVec.ofNat 64 ins.dst ||| BitVec.ofNat 64 fn.numRegs <<< 8 :=
            congrArg (· ||| BitVec.ofNat 64 fn.numRegs <<< 8) hdstBvEq
          have hm4Eq : (Eq (progBs.At modPtr) ⋆ array64 vmPtr ws4 ⋆ R) m4 := by
            have hraw : (Eq (progBs.At modPtr) ⋆ array64 vmPtr
              ((((vmWords.set (curBase + 256) (BitVec.ofNat 64 (fnWordOff m0.fns st.fnIdx + 1))).set
                (curBase + 257) (BitVec.ofNat 64 fn.code.length)).set
                (curBase + 258) (BitVec.ofNat 64 st.pc + 1)).set
                (curBase + 259) (((w >>> 8) &&& 0xFF) ||| BitVec.ofNat 64 fn.numRegs <<< 8)) ⋆
              R) m4 := hm4
            rwa [hpc1Eq, hmetaEq] at hraw
          framecalc using hm4Eq
        have hdstPtr1 : vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260 + 260) *
            8 = vmPtr + BitVec.ofNat 64 (8 * nxtBase) :=
          bv64_frame_next_ptr vmPtr st.frames.length hdepLe256
        have hsrc1Bv : (w >>> 16) &&& 0xFF = BitVec.ofNat 64 ins.src1 := by
          apply BitVec.eq_of_toNat_eq
          rw [hsrc1Eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hsrcPtr1 : vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260) * 8 +
            ((w >>> 16) &&& 0xFF) * 8 = vmPtr + BitVec.ofNat 64 (8 * (curBase + ins.src1)) := by
          have hleft : vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260) * 8 =
              vmPtr + BitVec.ofNat 64 (8 * curBase) := by
            rw [bv64_frame_base st.frames.length hdepLe256, vm_ptr_add_idx]
          have hstep1 : vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260) * 8 +
              ((w >>> 16) &&& 0xFF) * 8 =
              vmPtr + BitVec.ofNat 64 (8 * curBase) + BitVec.ofNat 64 ins.src1 * 8 :=
            (congrArg (· + ((w >>> 16) &&& 0xFF) * 8) hleft).trans
              (congrArg (vmPtr + BitVec.ofNat 64 (8 * curBase) + ·) (congrArg (· * 8) hsrc1Bv))
          exact hstep1.trans
            (bv64_ptr_add_off_mul8 vmPtr curBase ins.src1 (by dsimp only [curBase]; omega)
              hsrc1Lt256)
        refine wp_call_copy_u64s_slice hCopyU64 vmPtr ws4 (Eq (progBs.At modPtr) ⋆ R)
          (curBase + ins.src1) nxtBase ins.src2 hdstPtr1 hsrcPtr1 hsrc2Eq
          (by dsimp only [nxtBase, maxRegs] at *; omega)
          (by rw [hws4Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega)
          (by omega) hm4' fun m5 hm5 => ?_
        c0_hfast_nogrp_nobound
        let ws5 := ws4.take nxtBase ++ (ws4.drop (curBase + ins.src1)).take ins.src2 ++
          ws4.drop (nxtBase + ins.src2)
        have hws5Len : ws5.length = vmWords.length := by
          rw [slice_replace_length ws4 _ nxtBase ins.src2
            (by simp [List.length_take, List.length_drop, hws4Len]
                dsimp only [curBase, maxRegs] at *; omega)
            (by rw [hws4Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega), hws4Len]
        have hcalNaEq : calHdr &&& 0xFF = BitVec.ofNat 64 callee.numArgs := by
          apply BitVec.eq_of_toNat_eq
          rw [hcalNaBv, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [maxRegs] at hcalNrMax; omega)]
        have hdstPtr2 : vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260 + 260) *
            8 + (calHdr &&& 0xFF) * 8 =
            vmPtr + BitVec.ofNat 64 (8 * (nxtBase + callee.numArgs)) :=
          ((congrArg (· + (calHdr &&& 0xFF) * 8) hdstPtr1).trans
            (congrArg (vmPtr + BitVec.ofNat 64 (8 * nxtBase) + ·)
              (congrArg (· * 8) hcalNaEq))).trans
            (bv64_ptr_add_off_mul8 vmPtr nxtBase callee.numArgs
              (by dsimp only [nxtBase, curBase]; omega)
              (by dsimp only [maxRegs] at hcalNrMax; omega))
        have hzeroCnt : (((calHdr >>> 8) &&& 0xFF) - (calHdr &&& 0xFF)).toNat =
            callee.numRegs - callee.numArgs := by
          rw [BitVec.toNat_sub, hcalNrBv, hcalNaBv]; omega
        refine wp_call_zero_u64s_slice hZeroU64 vmPtr ws5 (Eq (progBs.At modPtr) ⋆ R)
          (nxtBase + callee.numArgs) (callee.numRegs - callee.numArgs) hdstPtr2 hzeroCnt
          (by rw [hws5Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega)
          (by dsimp only [maxRegs] at *; omega) hm5 fun m6 hm6 => ?_
        c0_hfast_nogrp_nobound
        let ws6 := ws5.take (nxtBase + callee.numArgs) ++
          List.replicate (callee.numRegs - callee.numArgs) 0#64 ++
          ws5.drop (nxtBase + callee.numArgs + (callee.numRegs - callee.numArgs))
        have hws6Len : ws6.length = vmWords.length := by
          rw [slice_replace_length ws5 _ (nxtBase + callee.numArgs)
            (callee.numRegs - callee.numArgs) List.length_replicate
            (by rw [hws5Len]; dsimp only [nxtBase, curBase, maxRegs] at *; omega), hws5Len]
        refine wp_store_vm 0 rfl (by rw [hws6Len]; omega) hm6 fun m7 hm7 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 1 rfl (by simp; omega) hm7 fun m8 hm8 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 2 rfl (by simp; omega) hm8 fun m9 hm9 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 3 rfl (by simp; omega) hm9 fun m10 hm10 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 4 rfl (by simp; omega) hm10 fun m11 hm11 => ?_
        c0_hfast_nogrp_nobound
        have hcalHdrOff1 : calHdrOff + (1 : BitVec 64) =
            BitVec.ofNat 64 (fnWordOff m0.fns ins.imm + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [hcalHdrOff, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hcalOffLt64]
        have hcalClEq : calHdr >>> 32 = BitVec.ofNat 64 callee.code.length := by
          apply BitVec.eq_of_toNat_eq
          rw [hcalClBv, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [maxArenaLen] at hlenLt; omega)]
        have hcalNrEq : (calHdr >>> 8) &&& 0xFF = BitVec.ofNat 64 callee.numRegs := by
          apply BitVec.eq_of_toNat_eq
          rw [hcalNrBv, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [maxRegs] at hcalNrMax; omega)]
        have hdep1Eq : BitVec.ofNat 64 st.frames.length + (1 : BitVec 64) =
            BitVec.ofNat 64 (st.frames.length + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hdepLt64]
        let wsFin := ((((ws6.set 0 (BitVec.ofNat 64 (fnWordOff m0.fns ins.imm + 1))).set
          1 (BitVec.ofNat 64 callee.code.length)).set
          2 (BitVec.ofNat 64 callee.numRegs)).set
          3 0).set
          4 (BitVec.ofNat 64 (st.frames.length + 1))
        have hm11Eq : (array64 vmPtr wsFin ⋆ (Eq (progBs.At modPtr) ⋆ R)) m11 := by
          have hraw : (array64 vmPtr
            (((((ws6.set 0 (calHdrOff + 1)).set 1 (calHdr >>> 32)).set
              2 ((calHdr >>> 8) &&& 0xFF)).set 3 0).set
              4 (BitVec.ofNat 64 st.frames.length + 1)) ⋆
            (Eq (progBs.At modPtr) ⋆ R)) m11 := hm11
          rwa [hcalHdrOff1, hcalClEq, hcalNrEq, hdep1Eq] at hraw
        refine hPost wsFin m11 ?_ (by framecalc using hm11Eq)
        exact vmStateOk_after_call hstOrig hfn hcallee hdstOk hargLe hnaEq hcalNaNr hcalNrMax
          hdepLt (by dsimp only [maxArenaLen, u64Mod] at *; omega)

/-! ## 4. WP Proof: `lqb0_step_ret_wp` -/

theorem lqb0_step_ret_wp (Γ : Env) :
    ∀ xs m Q X, lqb0StepRetSpec xs m Q X → Func.wp Γ lqb0_step_ret_body xs m Q X := by
  rintro ⟨vmPtr, src1, ⟨⟩⟩ m Q X
    ⟨m0, vmWords, arenaBs, st, fn, ins, R, hhok, hst, hfn, hins, hkind, hsrc1Bv, hsrc1Lt256,
      hm, hPost⟩
  unfold Func.wp lqb0_step_ret_body
  have hstOrig := hst
  have ⟨hvmGe8, hvmCurLe⟩ := vmStateOk_header_lt hst
  obtain ⟨hvmLen, hdepSum, hmemEq, fn', hfn', hvm0, hvm1, hvm2, hvm3, hvm4, hpcLt, hrb, hfrs⟩ := hst
  have hfnEq : fn' = fn := by rw [hfn] at hfn'; exact (Option.some.inj hfn').symm
  subst fn'
  have hmdLe : m0.maxDepth ≤ maxAllowedDepth := by
    cases hfl : m0.fns with
    | nil => simp [headerOk, hfl] at hhok
    | cons _ _ =>
      simp only [headerOk, hfl, Bool.and_eq_true, Nat.ble_eq] at hhok
      exact hhok.1.1.1.2
  have hnrMax : fn.numRegs ≤ 255 := hrb.2.1
  have hmdLe256 : m0.maxDepth ≤ 256 := hmdLe
  have hdepLe256 : st.frames.length ≤ 256 := by omega
  have hvmCurLe' : 8 + (st.frames.length + 1) * 260 ≤ vmWords.length := hvmCurLe
  have hnrLt64 : fn.numRegs < 2 ^ 64 := by omega
  have hdepLt64 : st.frames.length < 2 ^ 64 := by omega
  have hcurNrNat : (BitVec.ofNat 64 fn.numRegs).toNat = fn.numRegs := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnrLt64]
  have hsrc1Nat : src1.toNat = ins.src1 := by
    rw [hsrc1Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hstepRet : stepInstr m0 fn st ins =
      if Nat.ble (ins.src1 + 1) fn.numRegs then
        let rv := nthNat st.regs ins.src1 % u64Mod
        match st.frames with
        | [] => .halt rv st.mem
        | fr :: rest =>
          .cont { fnIdx := fr.fnIdx, pc := fr.pc,
                  regs := setNat fr.regs fr.dstReg rv,
                  mem := st.mem, frames := rest,
                  remDepth := st.remDepth + 1 }
      else .stuck := by
    unfold stepInstr; dsimp only; rw [hkind]; rfl
  rw [hstepRet] at hPost
  c0_hfast_nogrp_nobound
  refine wp_load_vm 2 rfl (by omega) hm fun curNr hcurNr => ?_
  rw [hvm2] at hcurNr; subst hcurNr
  c0_hfast_nogrp_nobound
  refine wp_load_vm 4 rfl (by omega) hm fun depthBv hdepthBv => ?_
  rw [hvm4] at hdepthBv; subst hdepthBv
  c0_hfast_nogrp_nobound
  · have hge : fn.numRegs ≤ ins.src1 := by
      have hc : (BitVec.ofNat 64 fn.numRegs).toNat ≤ src1.toNat := ‹_›
      rwa [hcurNrNat, hsrc1Nat] at hc
    have hble : Nat.ble (ins.src1 + 1) fn.numRegs = false := by
      cases hc : Nat.ble (ins.src1 + 1) fn.numRegs with
      | false => rfl
      | true => have := Nat.ble_eq.mp hc; omega
    rw [hble] at hPost; exact hPost vmWords m rfl hm
  · have hsrc1Ok : ins.src1 < fn.numRegs := by
      have hc : ¬ (BitVec.ofNat 64 fn.numRegs).toNat ≤ src1.toNat := ‹_›
      rw [hcurNrNat, hsrc1Nat] at hc; omega
    have hble : Nat.ble (ins.src1 + 1) fn.numRegs = true := Nat.ble_eq.mpr (by omega)
    simp only [hble, ↓reduceIte] at hPost
    let rbase := vmHeaderWords + st.frames.length * vmFrameWords
    have hrPtr : vmPtr + ((8 : BitVec 64) + BitVec.ofNat 64 st.frames.length * 260 + src1) * 8 =
        vmPtr + BitVec.ofNat 64 (8 * (rbase + ins.src1)) := by
      rw [hsrc1Bv]; exact bv64_frame_slot_ptr vmPtr st.frames.length ins.src1 hdepLe256 (by omega)
    obtain ⟨hrvLt, hrvMem⟩ := hrb.2.2 ins.src1 hsrc1Ok
    refine wp_load_vm (rbase + ins.src1) hrPtr
      (by dsimp only [rbase, vmHeaderWords, vmFrameWords]; omega) hm fun rv hrv => ?_
    rw [hrvMem] at hrv; subst hrv
    c0_hfast_nogrp_nobound
    · have hdep0 : st.frames.length = 0 := by
        have h0 : BitVec.ofNat 64 st.frames.length = 0 := ‹_›
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt64] at this; exact this
      cases hfl : st.frames with
      | cons _ _ => simp [hfl] at hdep0
      | nil =>
        rw [hfl] at hPost
        refine wp_store_vm 5 rfl (by omega) hm fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        refine hPost _ m1 (by simp) ?_ hmemEq hm1
        rw [vm_set_getElem?_self (by omega), Nat.mod_eq_of_lt hrvLt]; rfl
    · have hdepNe0 : st.frames.length ≠ 0 := by
        intro h0; apply (‹¬ BitVec.ofNat 64 st.frames.length = 0›)
        rw [h0]; rfl
      cases hfl : st.frames with
      | nil => simp [hfl] at hdepNe0
      | cons fr rest =>
        rw [hfl] at hPost hfrs hdepSum hdepLt64 hdepLe256 hvmCurLe'
        simp only [List.length_cons] at hdepSum hdepLt64 hdepLe256 hvmCurLe'
        rcases hfrs with ⟨⟨pfn, hpfn, hpdst, hppc, hprb, hp0, hp1, hp2, hp3⟩, hrestFrs⟩
        have hpmax := hprb.2.1
        have hpdepEq : BitVec.ofNat 64 (rest.length + 1) - (1 : BitVec 64) =
            BitVec.ofNat 64 rest.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]
          have : (2 ^ 64 - 1 + (rest.length + 1)) % 2 ^ 64 = rest.length := by omega
          exact this
        let pbase := vmHeaderWords + rest.length * vmFrameWords
        have hpbaseBv : (8 : BitVec 64) +
            (BitVec.ofNat 64 (rest.length + 1) - (1 : BitVec 64)) * 260 =
            BitVec.ofNat 64 pbase := by
          rw [hpdepEq]; exact bv64_frame_base rest.length (by omega)
        have hpPtr : ∀ (off : Nat), off < 260 →
            vmPtr + ((8 : BitVec 64) +
              (BitVec.ofNat 64 (rest.length + 1) - (1 : BitVec 64)) * 260 +
              BitVec.ofNat 64 off) * 8 =
            vmPtr + BitVec.ofNat 64 (8 * (pbase + off)) := by
          intro off hoff
          rw [hpdepEq]; exact bv64_frame_slot_ptr vmPtr rest.length off (by omega) hoff
        have hpdstLt256 : fr.dstReg < 256 := by dsimp only [maxRegs] at hpmax; omega
        have hpnrLt256 : pfn.numRegs < 256 := by dsimp only [maxRegs] at hpmax; omega
        refine wp_load_vm (pbase + 259) (hpPtr 259 (by decide))
          (by dsimp only [pbase, vmHeaderWords, vmFrameWords]; omega) hm fun pmeta hpmeta => ?_
        rw [hp3] at hpmeta; subst hpmeta
        c0_hfast_nogrp_nobound
        refine wp_load_vm (pbase + 256) (hpPtr 256 (by decide))
          (by dsimp only [pbase, vmHeaderWords, vmFrameWords]; omega) hm fun v0 hv0 => ?_
        rw [hp0] at hv0; subst hv0
        refine wp_store_vm 0 rfl (by omega) hm fun m1 hm1 => ?_
        c0_hfast_nogrp_nobound
        refine wp_load_vm (pbase + 257) (hpPtr 257 (by decide))
          (by simp; dsimp only [pbase, vmHeaderWords, vmFrameWords]; omega) hm1 fun v1 hv1 => ?_
        rw [vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega), hp1] at hv1
        subst hv1
        refine wp_store_vm 1 rfl (by simp; omega) hm1 fun m2 hm2 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 2 rfl (by simp; omega) hm2 fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        refine wp_load_vm (pbase + 258) (hpPtr 258 (by decide))
          (by simp; dsimp only [pbase, vmHeaderWords, vmFrameWords]; omega) hm3 fun v3 hv3 => ?_
        rw [vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega),
          vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega),
          vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega), hp2] at hv3
        subst hv3
        refine wp_store_vm 3 rfl (by simp; omega) hm3 fun m4 hm4 => ?_
        c0_hfast_nogrp_nobound
        refine wp_store_vm 4 rfl (by simp; omega) hm4 fun m5 hm5 => ?_
        c0_hfast_nogrp_nobound
        have hpdstBv : ((BitVec.ofNat 64 fr.dstReg ||| BitVec.ofNat 64 pfn.numRegs <<< 8) &&&
            0xFF) = BitVec.ofNat 64 fr.dstReg := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_pack_dst_nr_lo hpdstLt256 hpnrLt256, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
        have hpnrBv : (((BitVec.ofNat 64 fr.dstReg ||| BitVec.ofNat 64 pfn.numRegs <<< 8) >>> 8) &&&
            0xFF) = BitVec.ofNat 64 pfn.numRegs := by
          apply BitVec.eq_of_toNat_eq
          rw [bv64_pack_dst_nr_hi hpdstLt256 hpnrLt256, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
        have hpdstPtr : vmPtr + ((8 : BitVec 64) +
            (BitVec.ofNat 64 (rest.length + 1) - (1 : BitVec 64)) * 260 +
            ((BitVec.ofNat 64 fr.dstReg ||| BitVec.ofNat 64 pfn.numRegs <<< 8) &&& 0xFF)) * 8 =
            vmPtr + BitVec.ofNat 64 (8 * (pbase + fr.dstReg)) := by
          rw [hpdstBv]; exact hpPtr fr.dstReg (by omega)
        refine wp_store_vm (pbase + fr.dstReg) hpdstPtr
          (by simp; dsimp only [pbase, vmHeaderWords, vmFrameWords]; omega) hm5 fun m6 hm6 => ?_
        c0_hfast_nogrp_nobound
        let ws1 := vmWords.set 0 (BitVec.ofNat 64 (fnWordOff m0.fns fr.fnIdx + 1))
        let ws2 := ws1.set 1 (BitVec.ofNat 64 pfn.code.length)
        let ws3 := ws2.set 2
          (((BitVec.ofNat 64 fr.dstReg ||| BitVec.ofNat 64 pfn.numRegs <<< 8) >>> 8) &&& 0xFF)
        let ws4 := ws3.set 3 (BitVec.ofNat 64 fr.pc)
        let ws5 := ws4.set 4 (BitVec.ofNat 64 (rest.length + 1) - (1 : BitVec 64))
        let ws6 := ws5.set (pbase + fr.dstReg) (BitVec.ofNat 64 (nthNat st.regs ins.src1))
        have hws5Len : ws5.length = vmWords.length := by simp [ws5, ws4, ws3, ws2, ws1]
        have hws5_ge8 : ∀ idx, 8 ≤ idx → ws5[idx]?.getD 0#64 = vmWords[idx]?.getD 0#64 := by
          intro idx h8
          simp only [ws5, ws4, ws3, ws2, ws1]
          rw [vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
            vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
            vm_set_getElem?_ne (by omega)]
        have hws5_rb : regBankOk ws5 rest.length pfn.numRegs fr.regs :=
          regBankOk_of_eq hprb fun r _ => hws5_ge8 _ (by dsimp only [vmHeaderWords]; omega)
        refine hPost ws6 m6 ?_ hm6
        refine ⟨by simp [ws6, hws5Len, hvmLen], by dsimp only; omega, hmemEq, pfn, hpfn,
          ?_, ?_, ?_, ?_, ?_, hppc, ?_, ?_⟩
        · simp only [ws6, ws5, ws4, ws3, ws2, ws1]
          rw [vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega),
            vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
            vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
            vm_set_getElem?_self (by omega)]
        · simp only [ws6, ws5, ws4, ws3, ws2, ws1]
          rw [vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega),
            vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
            vm_set_getElem?_ne (by omega), vm_set_getElem?_self (by simp; omega)]
        · simp only [ws6, ws5, ws4, ws3, ws2, ws1]
          rw [vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega),
            vm_set_getElem?_ne (by omega), vm_set_getElem?_ne (by omega),
            vm_set_getElem?_self (by simp; omega), hpnrBv]
        · simp only [ws6, ws5, ws4, ws3, ws2, ws1]
          rw [vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega),
            vm_set_getElem?_ne (by omega), vm_set_getElem?_self (by simp; omega)]
        · simp only [ws6, ws5, ws4, ws3, ws2, ws1]
          rw [vm_set_getElem?_ne (by dsimp only [pbase, vmHeaderWords]; omega),
            vm_set_getElem?_self (by simp; omega), hpdepEq]
        · rw [Nat.mod_eq_of_lt hrvLt]
          exact regBankOk_set_reg hws5_rb hpdst hrvLt
            (by rw [hws5Len]; dsimp only [pbase, vmHeaderWords, vmFrameWords]; omega)
        · exact savedFramesOk_of_eq hrestFrs fun idx hlo hhi => by
            simp only [ws6]
            rw [vm_set_getElem?_ne (by
                dsimp only [pbase, vmHeaderWords, vmFrameWords] at hhi ⊢; omega),
              hws5_ge8 idx (by dsimp only [vmHeaderWords] at hlo; omega)]

end

end LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
