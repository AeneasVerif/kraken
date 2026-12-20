/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 0 Top-Level WP Proof: `lia_check_fast` (`GrindCheckers.Cutsat.ProofsFastCheck`)

Complete FrameCalc WP soundness proof (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for `lia_check_fast(prob, pwords, cert, cwords, work, wwords)`, composing all Mode 0 step specs
into `liaCheckWordsSpec` via `RuleSemantics` (`GrindScalarCoeff.i64`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC

/-! ## 1. Pure Arithmetic, Separation-Permutation, & Head-Stepper Helpers -/

private theorem fast_stride_toNat {nv : BitVec 64} (hnv : nv.toNat ≤ 65536) :
    (nv + 3#64).toNat = nv.toNat + 3 :=
  bv64_add_k_toNat nv 3 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hnv 3) (by decide))

private theorem fast_dim_bounds (nv mf md : BitVec 64)
    (hnv : nv.toNat ≤ 65536) (hmf : mf.toNat ≤ 65536) (hmd : md.toNat ≤ 4096) :
    let fW := mf.toNat * (nv.toNat + 3)
    let bW := md.toNat * (nv.toNat + 3 + 1)
    let aW := 4 * (nv.toNat + 1) + 4
    (nv + 3#64).toNat = nv.toNat + 3 ∧
    (mf * (nv + 3#64)).toNat = fW ∧
    (md * (nv + 3#64 + 1#64)).toNat = bW ∧
    (8#64 + mf * (nv + 3#64) + md * (nv + 3#64 + 1#64) +
      (4#64 * (nv + 1#64) + 4#64)).toNat = 8 + fW + bW + aW ∧
    8 + fW < 2 ^ 58 ∧ fW < 2 ^ 58 ∧ bW < 2 ^ 58 := by
  have hnv1 : nv.toNat + 1 ≤ 65537 := Nat.add_le_add_right hnv 1
  have hnv3 : nv.toNat + 3 ≤ 65539 := Nat.add_le_add_right hnv 3
  have hnv4 : nv.toNat + 3 + 1 ≤ 65540 := Nat.add_le_add_right hnv3 1
  have hstr : (nv + 3#64).toNat = nv.toNat + 3 := fast_stride_toNat hnv
  have hstr1 : (nv + 3#64 + 1#64).toNat = nv.toNat + 3 + 1 :=
    (bv64_add1_toNat _ (hstr ▸ Nat.lt_of_le_of_lt hnv4 (by decide))).trans
      (congrArg (· + 1) hstr)
  have hfWLe : mf.toNat * (nv.toNat + 3) ≤ 65536 * 65539 := Nat.mul_le_mul hmf hnv3
  have hbWLe : md.toNat * (nv.toNat + 3 + 1) ≤ 4096 * 65540 := Nat.mul_le_mul hmd hnv4
  have h4nv1Le : 4 * (nv.toNat + 1) ≤ 4 * 65537 := Nat.mul_le_mul_left 4 hnv1
  have haWLe : 4 * (nv.toNat + 1) + 4 ≤ 4 * 65537 + 4 := Nat.add_le_add_right h4nv1Le 4
  have hfwBv : (mf * (nv + 3#64)).toNat = mf.toNat * (nv.toNat + 3) := by
    rw [bv64_mul_toNat _ _ (hstr ▸ Nat.lt_of_le_of_lt hfWLe (by decide)), hstr]
  have hbwBv : (md * (nv + 3#64 + 1#64)).toNat = md.toNat * (nv.toNat + 3 + 1) := by
    rw [bv64_mul_toNat _ _ (hstr1 ▸ Nat.lt_of_le_of_lt hbWLe (by decide)), hstr1]
  have hnv1Bv : (nv + 1#64).toNat = nv.toNat + 1 :=
    bv64_add1_toNat _ (Nat.lt_of_le_of_lt hnv1 (by decide))
  have h4nv1Bv : (4#64 * (nv + 1#64)).toNat = 4 * (nv.toNat + 1) := by
    rw [bv64_mul_toNat _ _ (hnv1Bv ▸ Nat.lt_of_le_of_lt h4nv1Le (by decide)), hnv1Bv]; rfl
  have hawBv : (4#64 * (nv + 1#64) + 4#64).toNat = 4 * (nv.toNat + 1) + 4 := by
    rw [bv64_add_k_toNat _ 4 (h4nv1Bv ▸ Nat.lt_of_le_of_lt haWLe (by decide)), h4nv1Bv]
  have h8fwLe : 8 + mf.toNat * (nv.toNat + 3) ≤ 8 + 65536 * 65539 :=
    Nat.add_le_add_left hfWLe 8
  have h8fwbwLe : 8 + mf.toNat * (nv.toNat + 3) + md.toNat * (nv.toNat + 3 + 1) ≤
      8 + 65536 * 65539 + 4096 * 65540 := Nat.add_le_add h8fwLe hbWLe
  have htotLe : 8 + mf.toNat * (nv.toNat + 3) + md.toNat * (nv.toNat + 3 + 1) +
      (4 * (nv.toNat + 1) + 4) ≤
      8 + 65536 * 65539 + 4096 * 65540 + (4 * 65537 + 4) := Nat.add_le_add h8fwbwLe haWLe
  have h8fwBv : (8#64 + mf * (nv + 3#64)).toNat = 8 + mf.toNat * (nv.toNat + 3) := by
    rw [bv64_add_toNat _ _ (hfwBv ▸ Nat.lt_of_le_of_lt h8fwLe (by decide)), hfwBv]; rfl
  have h8fwbwBv : (8#64 + mf * (nv + 3#64) + md * (nv + 3#64 + 1#64)).toNat =
      8 + mf.toNat * (nv.toNat + 3) + md.toNat * (nv.toNat + 3 + 1) := by
    rw [bv64_add_toNat _ _ (h8fwBv ▸ hbwBv ▸ Nat.lt_of_le_of_lt h8fwbwLe (by decide)),
      h8fwBv, hbwBv]
  have htotBv : (8#64 + mf * (nv + 3#64) + md * (nv + 3#64 + 1#64) +
      (4#64 * (nv + 1#64) + 4#64)).toNat =
      8 + mf.toNat * (nv.toNat + 3) + md.toNat * (nv.toNat + 3 + 1) +
      (4 * (nv.toNat + 1) + 4) := by
    rw [bv64_add_toNat _ _ (h8fwbwBv ▸ hawBv ▸ Nat.lt_of_le_of_lt htotLe (by decide)),
      h8fwbwBv, hawBv]
  exact ⟨hstr, hfwBv, hbwBv, htotBv,
    Nat.lt_of_le_of_lt h8fwLe (by decide),
    Nat.lt_of_le_of_lt hfWLe (by decide),
    Nat.lt_of_le_of_lt hbWLe (by decide)⟩

private theorem wp_load_imm_getD {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m)
    {k : Val i64 → Expr Val Cont rs} (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X
      (Expr.let_ (opMul (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
       Expr.let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
       Expr.load i64 (.var p2.fst) k) m :=
  wp_load_imm i hi hm ((getD0_eq_getElem xs i hi) ▸ hk)

private theorem wp_store_imm_add1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base v : Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < xs.length) (hm : (array64 base xs ⋆ R) m) {k : Expr Val Cont rs}
    (hk : ∀ m', (array64 base (xs.set i (v + 1#64)) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (opMul (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
       Expr.let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
       Expr.let_ (opAdd (.var v) (.imm 1#64)) fun p3 =>
       Expr.store (.var p3.fst) (.var p2.fst) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 (wp_step_add_i64
    (wp_store_array64 (i := i) (addr_mul8_imm base i) hi hm hk)))

private theorem wp_store_imm8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {v : Arg Val i64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (i : Nat) (hi : i < 8) (hl : xs.length = 8) (hm : (array64 base xs ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (xs.set i v.val).length = 8 → (array64 base (xs.set i v.val) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (opMul (.imm (BitVec.ofNat 64 i)) (.imm 8#64)) fun p1 =>
       Expr.let_ (opAdd (.var base) (.var p1.fst)) fun p2 =>
       Expr.store v (.var p2.fst) k) m :=
  wp_step_mul_i64 (wp_step_add_i64 (wp_store_array64 (i := i) (addr_mul8_imm base i)
    (hl ▸ hi) hm fun m' hm' => hk m' (len_set hl) hm'))

private theorem wp_store_meta8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : Val i64} {v0 v1 v2 v3 v4 v5 v6 v7 : Arg Val i64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hl : xs.length = 8) (hm : (array64 base xs ⋆ R) m)
    (hk : ∀ m', (array64 base [v0.val, v1.val, v2.val, v3.val, v4.val, v5.val, v6.val, v7.val]
      ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ (opMul (.imm 0) (.imm 8)) fun p0 => Expr.let_ (opAdd (.var base) (.var p0.fst))
        fun q0 => Expr.store v0 (.var q0.fst)
      (Expr.let_ (opMul (.imm 1) (.imm 8)) fun p1 => Expr.let_ (opAdd (.var base) (.var p1.fst))
        fun q1 => Expr.store v1 (.var q1.fst)
      (Expr.let_ (opMul (.imm 2) (.imm 8)) fun p2 => Expr.let_ (opAdd (.var base) (.var p2.fst))
        fun q2 => Expr.store v2 (.var q2.fst)
      (Expr.let_ (opMul (.imm 3) (.imm 8)) fun p3 => Expr.let_ (opAdd (.var base) (.var p3.fst))
        fun q3 => Expr.store v3 (.var q3.fst)
      (Expr.let_ (opMul (.imm 4) (.imm 8)) fun p4 => Expr.let_ (opAdd (.var base) (.var p4.fst))
        fun q4 => Expr.store v4 (.var q4.fst)
      (Expr.let_ (opMul (.imm 5) (.imm 8)) fun p5 => Expr.let_ (opAdd (.var base) (.var p5.fst))
        fun q5 => Expr.store v5 (.var q5.fst)
      (Expr.let_ (opMul (.imm 6) (.imm 8)) fun p6 => Expr.let_ (opAdd (.var base) (.var p6.fst))
        fun q6 => Expr.store v6 (.var q6.fst)
      (Expr.let_ (opMul (.imm 7) (.imm 8)) fun p7 => Expr.let_ (opAdd (.var base) (.var p7.fst))
        fun q7 => Expr.store v7 (.var q7.fst) k)))))))) m := by
  refine wp_store_imm8 0 (by decide) hl hm fun _ h1 hm1 =>
    wp_store_imm8 1 (by decide) h1 hm1 fun _ h2 hm2 =>
    wp_store_imm8 2 (by decide) h2 hm2 fun _ h3 hm3 =>
    wp_store_imm8 3 (by decide) h3 hm3 fun _ h4 hm4 =>
    wp_store_imm8 4 (by decide) h4 hm4 fun _ h5 hm5 =>
    wp_store_imm8 5 (by decide) h5 hm5 fun _ h6 hm6 =>
    wp_store_imm8 6 (by decide) h6 hm6 fun _ h7 hm7 =>
    wp_store_imm8 7 (by decide) h7 hm7 fun m8 _ hm8 => ?_
  rw [list_set8_eq xs _ _ _ _ _ _ _ _ hl] at hm8
  exact hk m8 hm8

private theorem wp_check_hdr_bounds {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {nv nh mf md : BitVec 64} {k : Expr Val Cont [i64]}
    (hFail : Q (0#64, ()) m)
    (hk : nv.toNat ≤ 65536 → nh.toNat ≤ 65536 → mf.toNat ≤ 65536 → md.toNat ≤ 4096 →
      nh.toNat ≤ mf.toNat → mf ≠ 0#64 → md ≠ 0#64 → wp Γ Q X k m) :
    wp Γ Q X
      (Expr.let_ (opCmp .ugt (.var nv) (.imm 65536)) fun p1 => Expr.jnz (.var p1.fst) eDivRet0
      (Expr.let_ (opCmp .ugt (.var nh) (.imm 65536)) fun p2 => Expr.jnz (.var p2.fst) eDivRet0
      (Expr.let_ (opCmp .ugt (.var mf) (.imm 65536)) fun p3 => Expr.jnz (.var p3.fst) eDivRet0
      (Expr.let_ (opCmp .ugt (.var md) (.imm 4096)) fun p4 => Expr.jnz (.var p4.fst) eDivRet0
      (Expr.let_ (opCmp .ult (.var mf) (.var nh)) fun p5 => Expr.jnz (.var p5.fst) eDivRet0
      (Expr.let_ (opCmp .eq (.var mf) (.imm 0)) fun p6 => Expr.jnz (.var p6.fst) eDivRet0
      (Expr.let_ (opCmp .eq (.var md) (.imm 0)) fun p7 => Expr.jnz (.var p7.fst) eDivRet0
        k))))))) m :=
  wp_ugt_imm_jnz (fun _ => hFail) fun h1 =>
  wp_ugt_imm_jnz (fun _ => hFail) fun h2 =>
  wp_ugt_imm_jnz (fun _ => hFail) fun h3 =>
  wp_ugt_imm_jnz (fun _ => hFail) fun h4 =>
  wp_ult_jnz (fun _ => hFail) fun h5 =>
  wp_eq_imm_jnz (fun _ => hFail) fun h6 =>
  wp_eq_imm_jnz (fun _ => hFail) fun h7 => hk h1 h2 h3 h4 h5 h6 h7

private theorem sep_rcomm (A B C : Mem 64 → Prop) : A ⋆ B ⋆ C = A ⋆ C ⋆ B := by
  rw [sep_assoc, sep_comm B C, ← sep_assoc]

private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h

private theorem sep5_2_back {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  simp only [← sep_assoc] at h; rw [sep_comm B A] at h; exact h

private theorem sep5_acc {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ B ⋆ C ⋆ E ⋆ (D ⋆ R)) m :=
  sep_assoc_l (congrArg (· ⋆ R) (sep_rcomm (A ⋆ B ⋆ C) D E) ▸ h)

private theorem sep5_acc_back {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ E ⋆ (D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m :=
  congrArg (· ⋆ R) (sep_rcomm (A ⋆ B ⋆ C) E D) ▸ sep_assoc_r h

private theorem sep5_ceil {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ R)) m := by
  simp only [← sep_assoc]; exact h

private theorem sep5_ceil_back {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ R) m := by
  simp only [← sep_assoc] at h; exact h

private theorem sep7_split {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ F ⋆ G) ⋆ R) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m := by
  simp only [← sep_assoc] at h; exact h

private theorem sep7_join {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m) : (A ⋆ B ⋆ (C ⋆ D ⋆ E ⋆ F ⋆ G) ⋆ R) m := by
  simp only [← sep_assoc]; exact h

private theorem sep7_work {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R)) m := by
  simp only [← sep_assoc]; rw [sep_comm (A ⋆ B) C, ← sep_assoc C A B] at h; exact h

private theorem sep7_load {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R)) m) : (A ⋆ C ⋆ D ⋆ (B ⋆ E ⋆ F ⋆ G ⋆ R)) m := by
  simp only [← sep_assoc] at h ⊢; rw [sep_comm C A, sep_rcomm (A ⋆ C) B D] at h; exact h

private theorem sep7_load_back {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ C ⋆ D ⋆ (B ⋆ E ⋆ F ⋆ G ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m := by
  simp only [← sep_assoc] at h ⊢; rw [sep_rcomm (A ⋆ C) D B, sep_rcomm A C B] at h; exact h

private theorem sep7_to_loop {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m) : (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ (A ⋆ G ⋆ R)) m := by
  simp only [← sep_assoc] at h ⊢
  rw [sep_comm A B, sep_rcomm B A C, sep_rcomm _ A D, sep_rcomm _ A E, sep_rcomm _ A F] at h
  exact h

private theorem sep7_from_loop {A B C D E F G R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ (A ⋆ G ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ R) m := by
  simp only [← sep_assoc] at h ⊢
  rw [sep_rcomm _ F A, sep_rcomm _ E A, sep_rcomm _ D A, sep_rcomm _ C A, sep_comm B A] at h
  exact h

private theorem fast_sem_inv_append (ctx : Context) (ms ms' fs fs' bs : List (BitVec 64))
    (hcfg : FastMetaSameCfg ms ms')
    (hsp : ms'.getD 3 0#64 = ms.getD 3 0#64)
    (hnf' : (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1)
    (hmax : (ms.getD 1 0#64).toNat + 1 ≤ (ms.getD 2 0#64).toNat)
    (hpre : ∀ i, i < (ms.getD 1 0#64).toNat →
      decodeFastFact fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat i =
        decodeFastFact fs (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat i)
    (hsound : (∀ i, i < (ms.getD 1 0#64).toNat →
        (decodeFastFact fs (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat i).holds ctx) →
      (decodeFastFact fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat
        (ms.getD 1 0#64).toNat).holds ctx)
    (hinv : FastSemInv ctx ms fs bs) :
    FastSemInv ctx ms' fs' bs := by
  rw [GrindScalarCoeff.fastSemInv_iff] at hinv ⊢
  rw [hcfg.2.1, hcfg.2.2.1, hcfg.2.2.2.1, hcfg.2.2.2.2, hsp, hnf']
  exact (GrindScalarCoeff.i64 _ _ _ _).semInv_append_fact ctx fs fs' bs _ _ hmax hpre
    (fun _ _ => trivial) hsound hinv

/-! ## 2. Step-Call Helpers for `lia_check_fast` -/

/-- State bundle passed across one iteration of `lia_check_fast`'s replay loop. -/
private def FastStepPost (cert work factsP bstackP accP : BitVec 64)
    (cs : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVarsBv maxFactsBv maxDepthBv : BitVec 64) (offPrev : Nat)
    (hyps : List LiaHyp) : BitVec 64 × PUnit → Mem 64 → Prop :=
  fun p m' =>
    let stride := nVarsBv.toNat + 3
    let fWords := maxFactsBv.toNat * stride
    let bWords := maxDepthBv.toNat * (stride + 1)
    let aWords := 4 * (nVarsBv.toNat + 1) + 4
    ∃ ms' fs' bs' as',
      (p.fst = 0#64 ∨ p.fst = 1#64) ∧
      ms'.length = 8 ∧ fs'.length = fWords ∧ bs'.length = bWords ∧ as'.length = aWords ∧
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ R) m' ∧
      (p.fst = 1#64 →
        ms'.getD 0 0#64 = nVarsBv ∧ ms'.getD 2 0#64 = maxFactsBv ∧
        ms'.getD 4 0#64 = maxDepthBv ∧ ms'.getD 5 0#64 = nVarsBv + 3#64 ∧
        (ms'.getD 1 0#64).toNat ≤ maxFactsBv.toNat ∧
        (ms'.getD 3 0#64).toNat ≤ maxDepthBv.toNat ∧
        offPrev + 1 ≤ (ms'.getD 6 0#64).toNat ∧
        (ms'.getD 6 0#64).toNat ≤ cs.length ∧
        (∀ j, j < (ms'.getD 3 0#64).toNat →
          (bs'.getD (j * (stride + 1)) 0#64).toNat < maxFactsBv.toNat) ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx ms' fs' bs')

private theorem fast_step_post_append
    {cert work factsP bstackP accP nVarsBv maxFactsBv maxDepthBv ret : BitVec 64}
    {cs mp1 ms' fsW fs' bsW as' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    {offPrev : Nat} {hyps : List LiaHyp}
    (hm0 : mp1.getD 0 0#64 = nVarsBv) (hm2 : mp1.getD 2 0#64 = maxFactsBv)
    (hm4 : mp1.getD 4 0#64 = maxDepthBv) (hm5 : mp1.getD 5 0#64 = nVarsBv + 3#64)
    (hsp : (mp1.getD 3 0#64).toNat ≤ maxDepthBv.toNat)
    (hoff : (mp1.getD 6 0#64).toNat = offPrev + 1)
    (hBs : ∀ j, j < (mp1.getD 3 0#64).toNat →
      (bsW.getD (j * (nVarsBv.toNat + 3 + 1)) 0#64).toNat < maxFactsBv.toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx mp1 fsW bsW)
    (hret : ret = 0#64 ∨ ret = 1#64) (hml' : ms'.length = 8)
    (hfl' : fs'.length = maxFactsBv.toNat * (nVarsBv.toNat + 3))
    (hbl : bsW.length = maxDepthBv.toNat * (nVarsBv.toNat + 3 + 1))
    (hal' : as'.length = 4 * (nVarsBv.toNat + 1) + 4)
    (hm' : (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
      array64 bstackP bsW ⋆ array64 accP as' ⋆ R) m')
    (hok : ret = 1#64 →
      FastMetaSameCfg mp1 ms' ∧
      ms'.getD 3 0#64 = mp1.getD 3 0#64 ∧
      (ms'.getD 1 0#64).toNat = (mp1.getD 1 0#64).toNat + 1 ∧
      (mp1.getD 1 0#64).toNat + 1 ≤ (mp1.getD 2 0#64).toNat ∧
      (mp1.getD 6 0#64).toNat ≤ (ms'.getD 6 0#64).toNat ∧
      (ms'.getD 6 0#64).toNat ≤ cs.length ∧
      (∀ i, i < (mp1.getD 1 0#64).toNat →
        decodeFastFact fs' (mp1.getD 0 0#64).toNat (mp1.getD 5 0#64).toNat i =
          decodeFastFact fsW (mp1.getD 0 0#64).toNat (mp1.getD 5 0#64).toNat i) ∧
      ∀ ctx, (∀ i, i < (mp1.getD 1 0#64).toNat →
          (decodeFastFact fsW (mp1.getD 0 0#64).toNat (mp1.getD 5 0#64).toNat i).holds ctx) →
        (decodeFastFact fs' (mp1.getD 0 0#64).toNat (mp1.getD 5 0#64).toNat
          (mp1.getD 1 0#64).toNat).holds ctx) :
    FastStepPost cert work factsP bstackP accP cs R
      nVarsBv maxFactsBv maxDepthBv offPrev hyps (ret, ()) m' := by
  refine ⟨ms', fs', bsW, as', hret, hml', hfl', hbl, hal', hm', fun hr1 => ?_⟩
  have ⟨hcfg', hsp', hnf', hmax', hoff1, hoff2, hpre', hsnd'⟩ := hok hr1
  refine ⟨hcfg'.2.1.trans hm0, hcfg'.2.2.1.trans hm2,
    hcfg'.2.2.2.1.trans hm4, hcfg'.2.2.2.2.trans hm5,
    by rw [hnf', ← hm2]; exact hmax', hsp' ▸ hsp,
    hoff ▸ hoff1, hoff2, hsp' ▸ hBs,
    fun ctx hh => fast_sem_inv_append ctx mp1 ms' fsW fs' bsW hcfg' hsp' hnf' hmax'
      hpre' (hsnd' ctx) (hInv ctx hh)⟩

private theorem lia_check_fast_acc_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fn : String} (hFn : Γ.Has fn liaStepFastAccSpec)
    {cert cwords work factsP bstackP accP nVarsBv maxFactsBv maxDepthBv : BitVec 64}
    {cs mp1 fsW bsW asW : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {offPrev : Nat} {hyps : List LiaHyp} {J : Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hnvLe : nVarsBv.toNat ≤ 65536) (hmfLe : maxFactsBv.toNat ≤ 65536)
    (hmfPos : 1 ≤ maxFactsBv.toNat) (hml : mp1.length = 8)
    (hfl : fsW.length = maxFactsBv.toNat * (nVarsBv.toNat + 3))
    (hbl : bsW.length = maxDepthBv.toNat * (nVarsBv.toNat + 3 + 1))
    (hal : asW.length = 4 * (nVarsBv.toNat + 1) + 4)
    (hm0 : mp1.getD 0 0#64 = nVarsBv) (hm2 : mp1.getD 2 0#64 = maxFactsBv)
    (hm4 : mp1.getD 4 0#64 = maxDepthBv) (hm5 : mp1.getD 5 0#64 = nVarsBv + 3#64)
    (hnf : (mp1.getD 1 0#64).toNat ≤ maxFactsBv.toNat)
    (hsp : (mp1.getD 3 0#64).toNat ≤ maxDepthBv.toNat)
    (hoff : (mp1.getD 6 0#64).toNat = offPrev + 1) (hoffLe : offPrev + 1 ≤ cs.length)
    (hBs : ∀ j, j < (mp1.getD 3 0#64).toNat →
      (bsW.getD (j * (nVarsBv.toNat + 3 + 1)) 0#64).toNat < maxFactsBv.toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx mp1 fsW bsW)
    (hm1 : (array64 cert cs ⋆ array64 work mp1 ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ R) m1)
    (hJ : ∀ p m', FastStepPost cert work factsP bstackP accP cs R
      nVarsBv maxFactsBv maxDepthBv offPrev hyps p m' → J p m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) fn
        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP, ())
        fun r => Expr.jump J (Arg.var r.fst, ())) m1 := by
  have hstrBv : (nVarsBv + 3#64).toNat = nVarsBv.toNat + 3 := fast_stride_toNat hnvLe
  refine call_step hFn ⟨cs, mp1, fsW, asW, array64 bstackP bsW ⋆ R,
    hcw, hcsLt, hml, hm0 ▸ hnvLe, hm2 ▸ hmfLe, hm2 ▸ hmfPos, hm2 ▸ hnf,
    by rw [hm5, hm0]; exact hstrBv, by rw [hfl, hm2, hm5, hstrBv],
    hm0 ▸ hal, hoff ▸ hoffLe, sep5_acc hm1, fun ret ms' fs' as' m' hret hml' hfl' hal' hm' hok =>
      hJ (ret, ()) m' (fast_step_post_append hm0 hm2 hm4 hm5 hsp hoff hBs hInv hret hml'
        (hfl'.trans hfl) hbl (hal'.trans hal) (sep5_acc_back hm') hok)⟩

/-! ## 3. Top-Level WP Soundness: `lia_check_fast_wp` -/

/-- WP soundness of `lia_check_fast`. -/
public theorem lia_check_fast_wp (Γ : Env)
    (hLoad : Γ.Has "lia_load_prob_fast" liaLoadProbFastSpec)
    (hFarkas : Γ.Has "lia_farkas_fast" liaStepFastAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_fast" liaCeilDivFastSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_fast" liaStepFastAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_fast" liaStepFastAccSpec)
    (hBranch : Γ.Has "lia_branch_fast" liaBranchFastSpec)
    (hUnsat : Γ.Has "lia_unsat_fast" liaUnsatFastSpec) :
    ∀ xs m Q X, liaCheckWordsSpec xs m Q X → Func.wp Γ lia_check_fast_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ m Q X
    ⟨ps, cs, ws, R, hpw, hcw, hww, hpsLt, hcsLt, hwsLt, hm, hQ⟩
  have hFailTop : ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun ws' m' hwl hm' =>
      hQ 0#64 ws' m' (Or.inl rfl) hwl hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, lia_check_fast_body]
  refine wp_jnz_ult (fun _ => hFailTop ws m rfl hm) fun hps2 => ?_
  have hps2 : 2 ≤ ps.length := hpw ▸ (hps2 : 2 ≤ pwords.toNat)
  refine wp_jnz_ult (fun _ => hFailTop ws m rfl hm) fun hcs4 => ?_
  have hcs4 : 4 ≤ cs.length := hcw ▸ (hcs4 : 4 ≤ cwords.toNat)
  refine wp_load_imm_getD 0 (Nat.lt_of_lt_of_le (by decide) hps2) (sep3_1 hm) ?_
  refine wp_step_and_i64 (wp_step_lshr_i64 ?_)
  refine wp_load_imm_getD 1 (Nat.lt_of_lt_of_le (by decide) hps2) (sep3_1 hm) ?_
  refine wp_ne_imm_jnz (fun _ => hFailTop ws m rfl hm) fun hmagicEq => ?_
  refine wp_load_imm_getD 2 (Nat.lt_of_lt_of_le (by decide) hcs4) (sep3_2 hm) ?_
  refine wp_load_imm_getD 3 (Nat.lt_of_lt_of_le (by decide) hcs4) (sep3_2 hm) ?_
  dsimp only [Arg.val] at hmagicEq ⊢
  refine wp_check_hdr_bounds (hFailTop ws m rfl hm)
    fun hnvLe _ hmfLe hmdLe hnhMf hmfNe0 hmdNe0 => ?_
  refine wp_step_add_i64 (wp_step_mul_i64 (wp_step_add_i64 (wp_step_mul_i64
    (wp_step_add_i64 (wp_step_mul_i64 (wp_step_add_i64
      (wp_step_add_i64 (wp_step_add_i64 (wp_step_add_i64 ?_)))))))))
  refine wp_jnz_ugt (fun _ => hFailTop ws m rfl hm) fun htotLeBv => ?_
  refine wp_mul_add (wp_mul_add (wp_mul_add ?_))
  dsimp only [Arg.val] at htotLeBv ⊢
  let pw0 := ps.getD 0 0#64
  let nVarsBv := pw0 >>> ((32 : BitVec 64).toNat % 64)
  let nHypsBv := ps.getD 1 0#64
  let maxFactsBv := cs.getD 2 0#64
  let maxDepthBv := cs.getD 3 0#64
  obtain ⟨hmagic, hnvDiv0⟩ := prob_magic_div pw0 hmagicEq
  have hnvDiv : pw0.toNat / 2 ^ 32 = nVarsBv.toNat := hnvDiv0.symm
  have hmfPos : 1 ≤ maxFactsBv.toNat := bv64_pos_of_ne0 hmfNe0
  have hmdPos : 1 ≤ maxDepthBv.toNat := bv64_pos_of_ne0 hmdNe0
  let stride := nVarsBv.toNat + 3
  let fWords := maxFactsBv.toNat * stride
  let bWords := maxDepthBv.toNat * (stride + 1)
  let aWords := 4 * (nVarsBv.toNat + 1) + 4
  have ⟨hstrBv, hfwBv, hbwBv, htotBv, h8fw58, hfw58, hbw58⟩ :=
    fast_dim_bounds nVarsBv maxFactsBv maxDepthBv hnvLe hmfLe hmdLe
  have htotLe : 8 + fWords + bWords + aWords ≤ ws.length := by
    rw [← hww, ← htotBv]; exact htotLeBv
  have h8fwbwLe : 8 + fWords + bWords ≤ ws.length := le_of_add_le_left htotLe
  have h8fwLe : 8 + fWords ≤ ws.length := le_of_add_le_left h8fwbwLe
  have hm0Len : (ws.take 8).length = 8 := List.length_take_of_le (le_of_add_le_left h8fwLe)
  have hf0Len : ((ws.drop 8).take fWords).length = fWords := take_drop_len h8fwLe
  have hb0Len : ((ws.drop (8 + fWords)).take bWords).length = bWords := take_drop_len h8fwbwLe
  have ha0Len : ((ws.drop (8 + fWords + bWords)).take aWords).length = aWords :=
    take_drop_len htotLe
  let factsP := work + (8 : BitVec 64) * (8 : BitVec 64)
  let bstackP := factsP + maxFactsBv * (nVarsBv + (3 : BitVec 64)) * (8 : BitVec 64)
  let accP := bstackP + maxDepthBv * (nVarsBv + (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64)
  let tailP := work + BitVec.ofNat 64 (8 * (8 + fWords + bWords + aWords))
  let tailL := ws.drop (8 + fWords + bWords + aWords)
  have hbpEq : bstackP = work + BitVec.ofNat 64 (8 * (8 + fWords)) :=
    addr_mul8_add work 8 _ fWords (by decide) hfwBv hfw58
  have hapEq : accP = work + BitVec.ofNat 64 (8 * (8 + fWords + bWords)) := by
    dsimp only [accP]; rw [hbpEq]
    exact addr_mul8_add work (8 + fWords) _ bWords h8fw58 hbwBv hbw58
  have hRejoin : ∀ (ms' fs' bs' as' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fWords → bs'.length = bWords → as'.length = aWords →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tailP tailL ⋆ R) m' →
      ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
        (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' := by
    intro ms' fs' bs' as' m' hml hfl hbl hal hm'
    refine ⟨ms' ++ fs' ++ bs' ++ as' ++ tailL, ?_, ?_⟩
    · simp only [List.length_append, List.length_drop, tailL, hml, hfl, hbl, hal]
      exact Nat.add_sub_of_le htotLe
    · rw [← array64_join5 work ms' fs' bs' as' tailL hml hfl hbl hal]
      rw [hbpEq, hapEq] at hm'
      exact sep7_join hm'
  have hFail5 : ∀ (ms' fs' bs' as' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fWords → bs'.length = bWords → as'.length = aWords →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tailP tailL ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro ms' fs' bs' as' m' hml hfl hbl hal hm'
    have ⟨ws', hwl, hmw'⟩ := hRejoin ms' fs' bs' as' m' hml hfl hbl hal hm'
    exact hFailTop ws' m' hwl hmw'
  have hm5 : (array64 prob ps ⋆ array64 cert cs ⋆
      array64 work (ws.take 8) ⋆ array64 factsP ((ws.drop 8).take fWords) ⋆
      array64 bstackP ((ws.drop (8 + fWords)).take bWords) ⋆
      array64 accP ((ws.drop (8 + fWords + bWords)).take aWords) ⋆
      array64 tailP tailL ⋆ R) m := by
    have h1 := hm
    rw [array64_split5 work ws 8 fWords bWords aWords htotLe] at h1
    rw [hbpEq, hapEq]
    exact sep7_split h1
  refine wp_store_meta8 hm0Len (sep7_work hm5) fun m8 hm8 => ?_
  let mp8 : List (BitVec 64) :=
    [nVarsBv, nHypsBv, maxFactsBv, 0#64, maxDepthBv, nVarsBv + 3#64, 4#64, 0#64]
  refine call_step hLoad ⟨ps, mp8, (ws.drop 8).take fWords,
    array64 cert cs ⋆ array64 bstackP ((ws.drop (8 + fWords)).take bWords) ⋆
      array64 accP ((ws.drop (8 + fWords + bWords)).take aWords) ⋆
      array64 tailP tailL ⋆ R,
    hpw, hps2, hpsLt, hmagic, hnvDiv, rfl, rfl, hnvLe, hnhMf, hmfLe, hstrBv,
    hf0Len.trans (congrArg (maxFactsBv.toNat * ·) hstrBv.symm),
    sep7_load hm8, fun okLoad fsL mL hokLoad hfsLLen hmL hLoaded => ?_⟩
  have hmL' := sep7_load_back hmL
  refine wp_eq_imm_jnz
    (fun _ => hFail5 mp8 fsL _ _ mL rfl (hfsLLen.trans hf0Len) hb0Len ha0Len hmL')
    fun hokNe0 => ?_
  have ⟨hyps, hParse, _, hInitHolds⟩ := hLoaded (bv64_eq1 hokLoad hokNe0)
  let R_loop := array64 prob ps ⋆ array64 tailP tailL ⋆ R
  let I_loop : Nat → Mem 64 → Prop :=
    fun offN mW =>
      ∃ (msW fsW bsW asW : List (BitVec 64)),
        msW.length = 8 ∧ fsW.length = fWords ∧ bsW.length = bWords ∧ asW.length = aWords ∧
        (array64 cert cs ⋆ array64 work msW ⋆ array64 factsP fsW ⋆
          array64 bstackP bsW ⋆ array64 accP asW ⋆ R_loop) mW ∧
        msW.getD 0 0#64 = nVarsBv ∧ msW.getD 2 0#64 = maxFactsBv ∧
        msW.getD 4 0#64 = maxDepthBv ∧ msW.getD 5 0#64 = nVarsBv + 3#64 ∧
        (msW.getD 1 0#64).toNat ≤ maxFactsBv.toNat ∧
        (msW.getD 3 0#64).toNat ≤ maxDepthBv.toNat ∧
        (msW.getD 6 0#64).toNat = offN ∧ offN ≤ cs.length ∧
        (∀ j, j < (msW.getD 3 0#64).toNat →
          (bsW.getD (j * (stride + 1)) 0#64).toNat < maxFactsBv.toNat) ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx msW fsW bsW
  refine wp_while_record_mem (fun _ => ()) (fun offN => cs.length - offN) I_loop
    (fun Jw hJw => hJw 4 mL
      ⟨mp8, fsL, (ws.drop (8 + fWords)).take bWords,
        (ws.drop (8 + fWords + bWords)).take aWords,
        rfl, hfsLLen.trans hf0Len, hb0Len, ha0Len, sep7_to_loop hmL',
        rfl, rfl, rfl, rfl, hnhMf, Nat.zero_le _, rfl, hcs4,
        fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun ctx hHyps => by
          rw [GrindScalarCoeff.fastSemInv_iff]
          exact (GrindScalarCoeff.i64 _ _ _ _).check_init_semInv ctx fsL _ _ hnhMf
            (fun _ _ => trivial) (hInitHolds ctx hHyps)⟩) ?_
  rintro Jw offN mW ⟨msW, fsW, bsW, asW, hmlW, hflW, hblW, halW, hmW,
    hm0W, hm2W, hm4W, hm5W, hnfW, hspW, hoffEq, hoffW, hBsW, hInvW⟩ hWRec
  dsimp only [Blocks.get]
  refine wp_load_imm_getD 6 (hmlW ▸ by decide) (sep5_2 hmW) ?_
  refine wp_ult_jnz ?_ fun _ =>
    hFail5 msW fsW bsW asW mW hmlW hflW hblW halW (sep7_from_loop hmW)
  intro hoffLt
  have hoffLt : (msW.getD 6 0#64).toNat < cs.length := hcw ▸ hoffLt
  have hoffLt58 : (msW.getD 6 0#64).toNat < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
  refine wp_load_imm_getD 6 (hmlW ▸ by decide) (sep5_2 hmW) ?_
  refine wp_load_off (msW.getD 6 0#64).toNat (addr_mul8_var cert _) hoffLt (sep5_1 hmW) ?_
  refine wp_store_imm_add1 6 (hmlW ▸ by decide) (sep5_2 hmW) fun m1' hm1' => ?_
  let mp1' := msW.set 6 (msW.getD 6 0#64 + 1#64)
  have hm1 := sep5_2_back hm1'
  have hmp1Len : mp1'.length = 8 := len_set hmlW
  have hmp1_0 : mp1'.getD 0 0#64 = nVarsBv := (getD0_set_ne _ _ _ _ (by decide)).trans hm0W
  have hmp1_1 : mp1'.getD 1 0#64 = msW.getD 1 0#64 := getD0_set_ne _ _ _ _ (by decide)
  have hmp1_2 : mp1'.getD 2 0#64 = maxFactsBv := (getD0_set_ne _ _ _ _ (by decide)).trans hm2W
  have hmp1_3 : mp1'.getD 3 0#64 = msW.getD 3 0#64 := getD0_set_ne _ _ _ _ (by decide)
  have hmp1_4 : mp1'.getD 4 0#64 = maxDepthBv := (getD0_set_ne _ _ _ _ (by decide)).trans hm4W
  have hmp1_5 : mp1'.getD 5 0#64 = nVarsBv + 3#64 := (getD0_set_ne _ _ _ _ (by decide)).trans hm5W
  have hmp1_6 : (mp1'.getD 6 0#64).toNat = offN + 1 := by
    rw [getD0_set_self _ _ _ (hmlW ▸ by decide)]
    exact (bv64_add1_toNat _
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hoffLt58 1) (by decide))).trans
      (congrArg (· + 1) hoffEq)
  have hmp1Inv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx mp1' fsW bsW := by
    intro ctx hh
    have h0 := hInvW ctx hh
    dsimp only [FastSemInv] at h0 ⊢
    rw [hmp1_0, hmp1_1, hmp1_2, hmp1_3, hmp1_4, hmp1_5, ← hm5W, ← hm0W, ← hm2W, ← hm4W]
    exact h0
  have hnf1 : (mp1'.getD 1 0#64).toNat ≤ maxFactsBv.toNat := hmp1_1 ▸ hnfW
  have hsp1 : (mp1'.getD 3 0#64).toNat ≤ maxDepthBv.toNat := hmp1_3 ▸ hspW
  have hBs1 : ∀ j, j < (mp1'.getD 3 0#64).toNat →
      (bsW.getD (j * (stride + 1)) 0#64).toNat < maxFactsBv.toNat := hmp1_3 ▸ hBsW
  have hoff1Le : offN + 1 ≤ cs.length := hoffEq ▸ hoffLt
  let Post := FastStepPost cert work factsP bstackP accP cs R_loop
    nVarsBv maxFactsBv maxDepthBv offN hyps
  refine gc_wp_join_tup _ _ Post ?_ ?_
  · rintro ⟨st, ⟨⟩⟩ m' ⟨ms', fs', bs', as', hst, hml', hfl', hbl', hal', hm', hok⟩
    refine wp_eq_imm_jnz (fun _ => hFail5 ms' fs' bs' as' m' hml' hfl' hbl' hal'
      (sep7_from_loop hm')) fun hne => ?_
    have ⟨h0, h2, h4, h5, h1, h3, h6l, h6u, hBs', hInv'⟩ := hok (bv64_eq1 hst hne)
    exact hWRec (ms'.getD 6 0#64).toNat m' (Nat.sub_lt_sub_left (hoffEq ▸ hoffLt) h6l)
      ⟨ms', fs', bs', as', hml', hfl', hbl', hal', hm', h0, h2, h4, h5, h1, h3, rfl, h6u,
        hBs', hInv'⟩
  · intro Jst hJst
    refine wp_eq_imm_jnz
      (fun _ => lia_check_fast_acc_call hFarkas hcw hcsLt hnvLe hmfLe hmfPos hmp1Len hflW hblW
        halW hmp1_0 hmp1_2 hmp1_4 hmp1_5 hnf1 hsp1 hmp1_6 hoff1Le hBs1 hmp1Inv hm1 hJst)
      fun _ => gc_wp_join_tup _ _ Post hJst fun J2 hJ2 => wp_eq_imm_jnz
        (fun _ => call_step hCeil ⟨cs, mp1', fsW,
          array64 bstackP bsW ⋆ array64 accP asW ⋆ R_loop,
          hcw, hcsLt, hmp1Len, hmp1_0 ▸ hnvLe, hmp1_2 ▸ hmfLe, hmp1_2 ▸ hmfPos, hmp1_2 ▸ hnf1,
          by rw [hmp1_5, hmp1_0]; exact hstrBv, by rw [hflW, hmp1_2, hmp1_5, hstrBv],
          hmp1_6 ▸ hoff1Le, sep5_ceil hm1,
          fun ret ms' fs' m' hret hml' hfl' hm' hok =>
            hJ2 (ret, ()) m' (fast_step_post_append hmp1_0 hmp1_2 hmp1_4 hmp1_5 hsp1 hmp1_6
              hBs1 hmp1Inv hret hml' (hfl'.trans hflW) hblW halW (sep5_ceil_back hm') hok)⟩)
        fun _ => gc_wp_join_tup _ _ Post hJ2 fun J3 hJ3 => wp_eq_imm_jnz
          (fun _ => lia_check_fast_acc_call hDvdComb hcw hcsLt hnvLe hmfLe hmfPos hmp1Len hflW
            hblW halW hmp1_0 hmp1_2 hmp1_4 hmp1_5 hnf1 hsp1 hmp1_6 hoff1Le hBs1 hmp1Inv hm1 hJ3)
          fun _ => gc_wp_join_tup _ _ Post hJ3 fun J4 hJ4 => wp_eq_imm_jnz
            (fun _ => lia_check_fast_acc_call hDvdTight hcw hcsLt hnvLe hmfLe hmfPos hmp1Len hflW
              hblW halW hmp1_0 hmp1_2 hmp1_4 hmp1_5 hnf1 hsp1 hmp1_6 hoff1Le hBs1 hmp1Inv hm1 hJ4)
            fun _ => gc_wp_join_tup _ _ Post hJ4 fun J5 hJ5 => wp_eq_imm_jnz
              (fun _ => call_step hBranch ⟨cs, mp1', fsW, bsW, array64 accP asW ⋆ R_loop,
                hcw, hcsLt, hmp1Len, hmp1_0 ▸ hnvLe, hmp1_2 ▸ hmfLe, hmp1_4 ▸ hmdLe,
                hmp1_2 ▸ hmfPos, hmp1_4 ▸ hmdPos, hmp1_2 ▸ hnf1, hmp1_4 ▸ hsp1,
                by rw [hmp1_5, hmp1_0]; exact hstrBv,
                by rw [hflW, hmp1_2, hmp1_5, hstrBv],
                by rw [hblW, hmp1_4, hmp1_5, hstrBv],
                hmp1_6 ▸ hoff1Le, sep_assoc_l hm1,
                fun ret ms' fs' bs' m' hret hml' hfl' hbl' hm' hok =>
                  hJ5 (ret, ()) m' ⟨ms', fs', bs', asW, hret, hml', hfl'.trans hflW,
                    hbl'.trans hblW, halW, sep_assoc_r hm', fun hr1 => by
                      have ⟨hcfg', hnf', hmax', hsp', hmd', hoff1, hoff2, hBs', hInv'⟩ := hok hr1
                      refine ⟨hcfg'.2.1.trans hmp1_0, hcfg'.2.2.1.trans hmp1_2,
                        hcfg'.2.2.2.1.trans hmp1_4, hcfg'.2.2.2.2.trans hmp1_5,
                        by rw [hnf', ← hmp1_2]; exact hmax',
                        by rw [hsp', ← hmp1_4]; exact hmd',
                        hmp1_6 ▸ hoff1, hoff2, ?_, fun ctx hh => hInv' ctx (hmp1Inv ctx hh)⟩
                      rw [hsp']
                      intro j hj
                      have h1 := hBs' (fun k hk => by rw [hmp1_2, hmp1_5, hstrBv]; exact hBs1 k hk)
                        j hj
                      rwa [hmp1_2, hmp1_5, hstrBv] at h1⟩⟩)
              fun _ => wp_eq_imm_jnz
                (fun _ => call_step hUnsat ⟨cs, mp1', fsW, bsW, array64 accP asW ⋆ R_loop,
                  hcw, hcsLt, hmp1Len, hmp1_0 ▸ hnvLe, hmp1_2 ▸ hmfLe, hmp1_4 ▸ hmdLe,
                  hmp1_2 ▸ hmfPos, hmp1_4 ▸ hmdPos, hmp1_2 ▸ hnf1, hmp1_4 ▸ hsp1,
                  by rw [hmp1_5, hmp1_0]; exact hstrBv,
                  by rw [hflW, hmp1_2, hmp1_5, hstrBv],
                  by rw [hblW, hmp1_4, hmp1_5, hstrBv],
                  hmp1_6 ▸ hoff1Le,
                  fun j hj => by rw [hmp1_2, hmp1_5, hstrBv]; exact hBs1 j hj,
                  sep_assoc_l hm1, fun ret ms' fs' m' hret hml' hfl' hm' hpop hroot =>
                    wp_eq_imm_jnz
                      (fun hr2 => by
                        have ⟨ws', hwl', hmw'⟩ := hRejoin ms' fs' bsW asW m' hml'
                          (hfl'.trans hflW) hblW halW (sep7_from_loop (sep_assoc_r hm'))
                        exact hQ 1#64 ws' m' (Or.inr rfl) hwl' hmw'
                          (fun _ => ⟨nVarsBv.toNat, hyps, hParse,
                            fun ctx hh => hroot hr2 ctx (hmp1Inv ctx hh)⟩))
                      (fun hne2 => by
                        have hret01 : ret = 0#64 ∨ ret = 1#64 :=
                          hret.imp_right fun h => h.resolve_right hne2
                        refine hJ5 (ret, ()) m' ⟨ms', fs', bsW, asW, hret01, hml',
                          hfl'.trans hflW, hblW, halW, sep_assoc_r hm', fun hr1 => ?_⟩
                        have ⟨hcfg', hnf', hsp', hoff1, hoff2, hInv'⟩ := hpop hr1
                        refine ⟨hcfg'.2.1.trans hmp1_0, hcfg'.2.2.1.trans hmp1_2,
                          hcfg'.2.2.2.1.trans hmp1_4, hcfg'.2.2.2.2.trans hmp1_5,
                          hmp1_2 ▸ hnf', Nat.le_trans (Nat.le_add_right _ 1) (hsp'.symm ▸ hsp1),
                          hmp1_6 ▸ hoff1, hoff2,
                          fun j hj => hBs1 j (hsp' ▸ Nat.lt_succ_of_lt hj),
                          fun ctx hh => hInv' ctx (hmp1Inv ctx hh)⟩)⟩)
                fun _ => hFail5 mp1' fsW bsW asW m1' hmp1Len hflW hblW halW (sep7_from_loop hm1)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
