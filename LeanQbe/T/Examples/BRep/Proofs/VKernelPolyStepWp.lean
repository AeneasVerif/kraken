/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelPoly
public import LeanQbe.T.Examples.BRep.Spec.VKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyWfWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelPolyFrameKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 `StepExport v2` Packing WP Proofs (`41`–`44`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `41`: `brep_vk_step_pack_ve_wp`
* `42`: `brep_vk_step_pack_hl_wp`
* `43`: `brep_vk_step_pack_faces_wp`
* `44`: `brep_vk_pack_step_export_v2_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Stepping, Arithmetic, & `i32`/Struct Array Helpers -/

private theorem st_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem st_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem st_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem st_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem st_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem st_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem st_udiv_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var a, Arg.var b, ())) k) m :=
  ⟨hb, h⟩

private theorem st_udiv_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.imm a, Arg.var b, ())) k) m :=
  ⟨hb, h⟩

private theorem st_shr_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a >>> (b.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem st_trunc64_32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.setWidth 32, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var a, ())) k) m := h

private theorem st_zext32_64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.setWidth 64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var a, ())) k) m := h

private theorem st_wp_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem st_wp_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem st_wp_store32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {va : Arg Val i32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a va.val)) :
    wp Γ Q X (Expr.store (t := i32) va (Arg.var a) k) m := ⟨hok, hk⟩

private theorem st_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (hl : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, hl, hk⟩

private theorem st_mul_stride (base idx : BitVec 64) (s : BitVec 64) :
    base + idx * s = base + BitVec.ofNat 64 (s.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem st_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem st_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem st_shr1_toNat (x : BitVec 64) :
    (x >>> ((1 : BitVec 64).toNat % 64)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight]; change x.toNat >>> 1 = x.toNat / 2
  rw [Nat.shiftRight_eq_div_pow]

private theorem st_and1_eq0_even {x : BitVec 64} (h : (x &&& 1#64) = 0#64) :
    x.toNat % 2 = 0 := by
  have h0 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at h0; change x.toNat &&& 1 = 0 at h0
  rw [Nat.and_one_is_mod] at h0; exact h0

private theorem st_bv32_getD_set_self (ws : List (BitVec 32)) {i : Nat} (hi : i < ws.length)
    (v : BitVec 32) : (ws.set i v).getD i 0#32 = v := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_set_self]

private theorem st_bv32_getD_set_ne (ws : List (BitVec 32)) {i j : Nat} (hne : i ≠ j)
    (v : BitVec 32) : (ws.set i v).getD j 0#32 = ws.getD j 0#32 := by
  by_cases hj : j < ws.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem hj,
      Option.getD_some, Option.getD_some, List.getElem_set_ne hne]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem st_trunc_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem st_trunc_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem st_zext_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem st_toInt_eq_toNat {x : BitVec 64} (h : 0 ≤ x.toInt) :
    x.toInt = (x.toNat : Int) := by
  have h1 := BitVec.toInt_eq_toNat_cond (x := x)
  by_cases hlt : 2 * x.toNat < 2 ^ 64
  · simp only [hlt, ↓reduceIte] at h1; exact h1
  · simp only [hlt, ↓reduceIte] at h1; omega

private theorem st_st32_0 {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 32)}
    {m : Mem 64} (i : BitVec 64) (v : BitVec 32) (hi : 4 * i.toNat < ws.length)
    (hm : (array (t := i32) base ws ⋆ R) m) :
    storeOk m i32 (base + i * 16#64) ∧
      (array (t := i32) base (ws.set (4 * i.toNat) v) ⋆ R)
        (storeMem m i32 (base + i * 16#64) v) := by
  rw [st_mul_stride base i 16#64]
  have h := store_array (t := i32) v (i := 4 * i.toNat) (by decide) hi hm
  have hEq : (16#64 : BitVec 64).toNat * i.toNat = i32.bytes * (4 * i.toNat) := by
    change 16 * i.toNat = 4 * (4 * i.toNat); omega
  rwa [hEq]

private theorem st_st32_off {R : Mem 64 → Prop} {base : BitVec 64} {ws : List (BitVec 32)}
    {m : Mem 64} (i : BitVec 64) (off : Nat) (v : BitVec 32)
    (hi : 4 * i.toNat + off < ws.length) (hm : (array (t := i32) base ws ⋆ R) m) :
    storeOk m i32 (base + i * 16#64 + BitVec.ofNat 64 (4 * off)) ∧
      (array (t := i32) base (ws.set (4 * i.toNat + off) v) ⋆ R)
        (storeMem m i32 (base + i * 16#64 + BitVec.ofNat 64 (4 * off)) v) := by
  rw [st_mul_stride base i 16#64]
  have h := store_array (t := i32) v (i := 4 * i.toNat + off) (by decide) hi hm
  have hEq : base + BitVec.ofNat 64 ((16#64 : BitVec 64).toNat * i.toNat) +
      BitVec.ofNat 64 (4 * off) = base + BitVec.ofNat 64 (i32.bytes * (4 * i.toNat + off)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    change 16 * i.toNat + 4 * off = 4 * (4 * i.toNat + off); omega
  rwa [hEq]

private theorem st_edge_arr_snoc (base : BitVec 64) (es : List VkPolyStepEdgeModel)
    (e : VkPolyStepEdgeModel) :
    (VkPolyStepEdgeArrayAt base es ⋆
      VkPolyStepEdgeAt (base + BitVec.ofNat 64 (64 * es.length)) e) =
      VkPolyStepEdgeArrayAt base (es ++ [e]) := by
  induction es generalizing base with
  | nil =>
    simp only [VkPolyStepEdgeArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append, emp_sep, sep_emp]
  | cons x rest ih =>
    simp only [VkPolyStepEdgeArrayAt, List.cons_append, List.length_cons]
    have hA : base + BitVec.ofNat 64 (64 * (rest.length + 1)) =
        base + 64#64 + BitVec.ofNat 64 (64 * rest.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hA, sep_assoc, ih (base + 64#64)]

private theorem st_edge_arr_weaken (base : BitVec 64) (es : List VkPolyStepEdgeModel)
    {m : Mem 64} (h : VkPolyStepEdgeArrayAt base es m) :
    VkPolyStepEdgeSlots base es.length m := by
  induction es generalizing base m with
  | nil => exact h
  | cons x rest ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨x, h1⟩, ih (base + 64#64) h2⟩

private theorem st_edge_slots_append (base : BitVec 64) (a b : Nat) :
    (VkPolyStepEdgeSlots base a ⋆ VkPolyStepEdgeSlots (base + BitVec.ofNat 64 (64 * a)) b) =
      VkPolyStepEdgeSlots base (a + b) := by
  induction a generalizing base with
  | zero =>
    simp only [VkPolyStepEdgeSlots, Nat.mul_zero, BitVec.add_zero, Nat.zero_add, emp_sep]
  | succ n ih =>
    rw [Nat.succ_add]; simp only [VkPolyStepEdgeSlots]
    have hA : base + BitVec.ofNat 64 (64 * (n + 1)) =
        base + 64#64 + BitVec.ofNat 64 (64 * n) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hA, sep_assoc, ih (base + 64#64)]

private theorem st_face_arr_snoc (base : BitVec 64) (fs : List VkPolyStepFaceModel)
    (f : VkPolyStepFaceModel) :
    (VkPolyStepFaceArrayAt base fs ⋆
      VkPolyStepFaceAt (base + BitVec.ofNat 64 (128 * fs.length)) f) =
      VkPolyStepFaceArrayAt base (fs ++ [f]) := by
  induction fs generalizing base with
  | nil =>
    simp only [VkPolyStepFaceArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      List.nil_append, emp_sep, sep_emp]
  | cons x rest ih =>
    simp only [VkPolyStepFaceArrayAt, List.cons_append, List.length_cons]
    have hA : base + BitVec.ofNat 64 (128 * (rest.length + 1)) =
        base + 128#64 + BitVec.ofNat 64 (128 * rest.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hA, sep_assoc, ih (base + 128#64)]

private theorem st_face_arr_weaken (base : BitVec 64) (fs : List VkPolyStepFaceModel)
    {m : Mem 64} (h : VkPolyStepFaceArrayAt base fs m) :
    VkPolyStepFaceSlots base fs.length m := by
  induction fs generalizing base m with
  | nil => exact h
  | cons x rest ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨x, h1⟩, ih (base + 128#64) h2⟩

private theorem st_face_slots_append (base : BitVec 64) (a b : Nat) :
    (VkPolyStepFaceSlots base a ⋆ VkPolyStepFaceSlots (base + BitVec.ofNat 64 (128 * a)) b) =
      VkPolyStepFaceSlots base (a + b) := by
  induction a generalizing base with
  | zero =>
    simp only [VkPolyStepFaceSlots, Nat.mul_zero, BitVec.add_zero, Nat.zero_add, emp_sep]
  | succ n ih =>
    rw [Nat.succ_add]; simp only [VkPolyStepFaceSlots]
    have hA : base + BitVec.ofNat 64 (128 * (n + 1)) =
        base + 128#64 + BitVec.ofNat 64 (128 * n) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hA, sep_assoc, ih (base + 128#64)]

private theorem st_face_arr_load_sheet {base : BitVec 64} {fs : List VkPolyStepFaceModel}
    {R : Mem 64 → Prop} {m : Mem 64} {idx : Nat} (hi : idx < fs.length)
    (hm : (VkPolyStepFaceArrayAt base fs ⋆ R) m) :
    loadVal m i32 (base + BitVec.ofNat 64 (128 * idx) + 4#64) =
      some (BitVec.ofNat 32 (fs[idx]'hi).sheetId) := by
  induction fs generalizing base idx R m with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons f rest ih =>
    cases idx with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      have h0 : (VkPolyStepFaceAt base f ⋆ (VkPolyStepFaceArrayAt (base + 128#64) rest ⋆ R)) m := by
        simp only [VkPolyStepFaceArrayAt] at hm; fperm hm
      obtain ⟨m1, m2, hu, hdj, hF, hR⟩ := sep_iff.mp h0
      have hCell : (cell (t := i32) (base + 4#64) (BitVec.ofNat 32 f.sheetId) ⋆
          (cell (t := i32) base (BitVec.ofNat 32 f.faceId) ⋆
           cell (t := i32) (base + 8#64) (BitVec.ofNat 32 f.surfKind) ⋆
           cell (t := i32) (base + 12#64) (BitVec.ofNat 32 f.orient) ⋆
           cell (t := i32) (base + 16#64) (BitVec.ofNat 32 f.loopStart) ⋆
           cell (t := i32) (base + 20#64) (BitVec.ofNat 32 f.loopCnt) ⋆
           cell (t := i64) (base + 24#64) (BitVec.ofInt 64 f.origXUm) ⋆
           cell (t := i64) (base + 32#64) (BitVec.ofInt 64 f.origYUm) ⋆
           cell (t := i64) (base + 40#64) (BitVec.ofInt 64 f.origZUm) ⋆
           cell (t := i64) (base + 48#64) (BitVec.ofInt 64 f.axXUm) ⋆
           cell (t := i64) (base + 56#64) (BitVec.ofInt 64 f.axYUm) ⋆
           cell (t := i64) (base + 64#64) (BitVec.ofInt 64 f.axZUm) ⋆
           cell (t := i64) (base + 72#64) (BitVec.ofInt 64 f.refXUm) ⋆
           cell (t := i64) (base + 80#64) (BitVec.ofInt 64 f.refYUm) ⋆
           cell (t := i64) (base + 88#64) (BitVec.ofInt 64 f.refZUm) ⋆
           cell (t := i64) (base + 96#64) (BitVec.ofNat 64 f.rMajorUm) ⋆
           cell (t := i64) (base + 104#64) (BitVec.ofNat 64 f.rMinorUm) ⋆
           cell (t := i64) (base + 112#64) (BitVec.ofNat 64 f.pad0) ⋆
           cell (t := i64) (base + 120#64) (BitVec.ofNat 64 f.pad1))) m1 := by
        have := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; fperm this
      exact loadVal_frame (sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, hR⟩)
        (loadVal_cell (t := i32) (by decide) hCell)
    | succ k =>
      simp only [VkPolyStepFaceArrayAt] at hm
      have hA : base + BitVec.ofNat 64 (128 * (k + 1)) =
          base + 128#64 + BitVec.ofNat 64 (128 * k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      rw [hA]
      exact ih (Nat.lt_of_succ_lt_succ hi) (by fperm hm :
        (VkPolyStepFaceArrayAt (base + 128#64) rest ⋆ (VkPolyStepFaceAt base f ⋆ R)) m)

/-! ## 2. Pure Combinatorics & Normal-Frame Arithmetic Helpers -/

private def stSumLoopHes (loops : List VkPolyLoopModel) (n : Nat) : Nat :=
  ((loops.take n).map (·.nHes)).sum

private theorem st_sum_loop_hes_succ (loops : List VkPolyLoopModel) {l : Nat}
    (hl : l < loops.length) :
    stSumLoopHes loops (l + 1) = stSumLoopHes loops l + (loops[l]'hl).nHes := by
  unfold stSumLoopHes
  rw [List.take_succ_eq_append_getElem hl, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

private theorem st_filter_take_drop_le {α : Type} (xs : List α) (p : α → Bool) (a b : Nat) :
    (((xs.drop a).take b).filter p).length ≤ (xs.filter p).length := by
  have h1 : ∀ (ys : List α) (n : Nat), ((ys.take n).filter p).length ≤ (ys.filter p).length := by
    intro ys n
    have hSp := congrArg (fun l => (l.filter p).length) (List.take_append_drop n ys)
    rw [List.filter_append, List.length_append] at hSp; omega
  have h2 : ∀ (ys : List α) (n : Nat), ((ys.drop n).filter p).length ≤ (ys.filter p).length := by
    intro ys n
    have hSp := congrArg (fun l => (l.filter p).length) (List.take_append_drop n ys)
    rw [List.filter_append, List.length_append] at hSp; omega
  exact Nat.le_trans (h1 (xs.drop a) b) (h2 xs a)

private theorem st_filter_eq_all {α : Type} (xs : List α) (p : α → Bool)
    (h : ∀ (i : Nat) (hi : i < xs.length), p (xs[i]'hi) = true) :
    (xs.filter p).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : p x = true := h 0 (Nat.zero_lt_succ _)
    simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ (ih fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

private theorem st_filter_lt_succ (hes : List VkPolyHeModel) (l : Nat) :
    (hes.filter (fun h => decide (h.loopId < l))).length +
      (hes.filter (fun h => decide (h.loopId = l))).length =
    (hes.filter (fun h => decide (h.loopId < l + 1))).length := by
  induction hes with
  | nil => rfl
  | cons h rest ih =>
    by_cases hlt : h.loopId < l
    · have hne : ¬ h.loopId = l := by omega
      have hlt1 : h.loopId < l + 1 := by omega
      simp [hlt, hne, hlt1]; omega
    · by_cases heq : h.loopId = l
      · simp [heq]; omega
      · have hge : ¬ h.loopId < l + 1 := by omega
        simp [hlt, heq, hge]; exact ih

private theorem st_sum_loop_hes_le {sh : VkPolyShellModel} (hWf : VkPolyShellWf sh) (n : Nat)
    (hn : n ≤ sh.hdr.nLoops) :
    stSumLoopHes sh.loops n ≤
      (sh.hes.filter (fun h => decide (h.loopId < n))).length := by
  rcases hWf with ⟨_, _, _, hLLen, hHLen, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hLAll, _, _, _⟩
  induction n with
  | zero => simp [stSumLoopHes]
  | succ l ih =>
    have hl : l < sh.loops.length := by omega
    rw [st_sum_loop_hes_succ sh.loops hl, ← st_filter_lt_succ sh.hes l]
    have hIH := ih (by omega)
    have ⟨_, _, hFst, hCnt, _, hOwn, _⟩ := hLAll l hl
    let sub := (sh.hes.drop (sh.loops[l]'hl).firstHe).take (sh.loops[l]'hl).nHes
    have hSubLen : sub.length = (sh.loops[l]'hl).nHes := by
      simp only [sub, List.length_take, List.length_drop]; omega
    have hSubAll : ∀ (i : Nat) (hi : i < sub.length), (sub[i]'hi).loopId = l := by
      intro i hi
      have hi' : i < (sh.loops[l]'hl).nHes := by omega
      have h1 := hOwn i hi'
      have hIdx : (sh.loops[l]'hl).firstHe + i < sh.hes.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some] at h1
      have hEl : sub[i]'hi = sh.hes[(sh.loops[l]'hl).firstHe + i]'hIdx := by
        simp only [sub, List.getElem_take, List.getElem_drop]
      rw [hEl]; exact h1
    have hSubFilt : (sub.filter (fun h => decide (h.loopId = l))).length =
        (sh.loops[l]'hl).nHes := by
      rw [st_filter_eq_all sub _ (fun i hi => by simp [hSubAll i hi]), hSubLen]
    have hLe := st_filter_take_drop_le sh.hes (fun h => decide (h.loopId = l))
      (sh.loops[l]'hl).firstHe (sh.loops[l]'hl).nHes
    rw [← hSubFilt]; exact Nat.add_le_add hIH hLe

private theorem st_sum_loop_hes_le_nh {sh : VkPolyShellModel} (hWf : VkPolyShellWf sh) (n : Nat)
    (hn : n ≤ sh.hdr.nLoops) : stSumLoopHes sh.loops n ≤ sh.hdr.nHes := by
  have h1 := st_sum_loop_hes_le hWf n hn
  have h2 := List.length_filter_le (fun h : VkPolyHeModel => decide (h.loopId < n)) sh.hes
  have hHLen := hWf.2.2.2.2.1
  omega

private theorem st_or3_ne0 {a b c : BitVec 64} (h : ((a ||| b) ||| c) ≠ 0#64) :
    a ≠ 0#64 ∨ b ≠ 0#64 ∨ c ≠ 0#64 := by
  by_cases ha : a = 0#64
  · by_cases hb : b = 0#64
    · by_cases hc : c = 0#64
      · subst ha; subst hb; subst hc; exact absurd rfl h
      · exact Or.inr (Or.inr hc)
    · exact Or.inr (Or.inl hb)
  · exact Or.inl ha

private theorem st_abs_i64_eq {x : BitVec 64} {B : Nat} (hB : B < 2 ^ 62)
    (hLo : -(B : Int) ≤ x.toInt) (hHi : x.toInt ≤ B) :
    let ax : BitVec 64 := if x.slt 0#64 then 0#64 - x else x
    ax.toNat = x.toInt.natAbs ∧ ax.toNat ≤ B ∧
    (x.toInt ≠ 0 → 0 < ax.toNat) := by
  by_cases hneg : x.slt 0#64 = true
  · have hlt : x.toInt < 0 := by simpa [BitVec.slt_iff_toInt_lt] using hneg
    simp only [hneg, ↓reduceIte]
    have hNegToInt : (0#64 - x).toInt = -x.toInt := by
      have h := BitVec.toInt_sub (x := 0#64) (y := x)
      rw [show (0#64 : BitVec 64).toInt = 0 from rfl, Int.zero_sub, Int.bmod_eq_of_le (by omega)
        (by omega)] at h
      exact h
    have hPos : 0 < (0#64 - x).toInt := by omega
    have hNat : (0#64 - x).toNat = x.toInt.natAbs := by
      have h1 := st_toInt_eq_toNat (x := 0#64 - x) (by omega)
      omega
    exact ⟨hNat, by omega, fun _ => by omega⟩
  · have hge : 0 ≤ x.toInt := by
      have hf : x.slt 0#64 = false := by cases h : x.slt 0#64 <;> simp_all
      have hnot : ¬ x.toInt < 0 := fun hlt => by
        have := (BitVec.slt_iff_toInt_lt (x := x) (y := 0#64)).mpr hlt; rw [this] at hf; cases hf
      omega
    have hf : x.slt 0#64 = false := by cases h : x.slt 0#64 <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hNat : x.toNat = x.toInt.natAbs := by
      have h1 := st_toInt_eq_toNat (x := x) hge; omega
    exact ⟨hNat, by omega, fun hne => by omega⟩

private theorem st_restore_sign_toInt {ax : BitVec 64} (neg : Bool) (hB : ax.toNat ≤ 1000000) :
    let r : BitVec 64 := if neg then 0#64 - ax else ax
    r.toInt = (if neg then -(ax.toNat : Int) else (ax.toNat : Int)) ∧
    -1000000 ≤ r.toInt ∧ r.toInt ≤ 1000000 ∧
    (0 < ax.toNat → r.toInt ≠ 0) := by
  have hAxInt : ax.toInt = (ax.toNat : Int) := by
    have h := BitVec.toInt_eq_toNat_cond (x := ax)
    have hlt : 2 * ax.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h; exact h
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hAxInt, by omega, by omega, fun hp => by omega⟩
  · simp only [↓reduceIte]
    have hNeg : (0#64 - ax).toInt = -(ax.toNat : Int) := by
      have h := BitVec.toInt_sub (x := 0#64) (y := ax)
      rw [show (0#64 : BitVec 64).toInt = 0 from rfl, hAxInt, Int.zero_sub,
        Int.bmod_eq_of_le (by omega) (by omega)] at h
      exact h
    exact ⟨hNeg, by omega, by omega, fun hp => by omega⟩

private theorem st_scale_normal_bounds {a b c : Nat} (ha : a ≤ 262144) (hb : b ≤ 262144)
    (hc : c ≤ 262144) (hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    let g := vkPolyGcdNat a (vkPolyGcdNat b c)
    let a1 := if g > 1 then a / g else a
    let b1 := if g > 1 then b / g else b
    let c1 := if g > 1 then c / g else c
    let mx := max (max a1 b1) c1
    0 < g ∧ 1 ≤ mx ∧ mx ≤ 1000000 ∧
    (let mult := 1000000 / mx
     a1 * mult ≤ 1000000 ∧ b1 * mult ≤ 1000000 ∧ c1 * mult ≤ 1000000 ∧
     (0 < a1 * mult ∨ 0 < b1 * mult ∨ 0 < c1 * mult)) := by
  have hGcdDef : ∀ x y, vkPolyGcdNat x y = Nat.gcd x y := fun _ _ => rfl
  let g := vkPolyGcdNat a (vkPolyGcdNat b c)
  have hGcdEq : g = Nat.gcd a (Nat.gcd b c) := by dsimp only [g]; rw [hGcdDef, hGcdDef]
  have hgPos : 0 < g := by
    rw [hGcdEq]
    rcases hnz with h | h | h
    · exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h)
    · exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h))
    · exact Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero h))
  have hdA : g ∣ a := by rw [hGcdEq]; exact Nat.gcd_dvd_left a _
  have hdB : g ∣ b := by
    rw [hGcdEq]; exact Nat.dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_left b c)
  have hdC : g ∣ c := by
    rw [hGcdEq]; exact Nat.dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_right b c)
  let a1 := if g > 1 then a / g else a
  let b1 := if g > 1 then b / g else b
  let c1 := if g > 1 then c / g else c
  have ha1Le : a1 ≤ 262144 := by
    dsimp only [a1]; by_cases h : g > 1
    · simp only [h, ↓reduceIte]; exact Nat.le_trans (Nat.div_le_self a g) ha
    · simp only [h, ↓reduceIte]; exact ha
  have hb1Le : b1 ≤ 262144 := by
    dsimp only [b1]; by_cases h : g > 1
    · simp only [h, ↓reduceIte]; exact Nat.le_trans (Nat.div_le_self b g) hb
    · simp only [h, ↓reduceIte]; exact hb
  have hc1Le : c1 ≤ 262144 := by
    dsimp only [c1]; by_cases h : g > 1
    · simp only [h, ↓reduceIte]; exact Nat.le_trans (Nat.div_le_self c g) hc
    · simp only [h, ↓reduceIte]; exact hc
  have hNz1 : 0 < a1 ∨ 0 < b1 ∨ 0 < c1 := by
    have hDivPos : ∀ x, x ≠ 0 → g ∣ x → 0 < (if g > 1 then x / g else x) := by
      intro x hx ⟨q, hq⟩
      by_cases h : g > 1
      · simp only [h, ↓reduceIte]; rw [hq, Nat.mul_div_cancel_left q hgPos]
        rcases q with _ | q
        · simp at hq; exact absurd hq hx
        · exact Nat.succ_pos q
      · simp only [h, ↓reduceIte]; omega
    rcases hnz with h | h | h
    · exact Or.inl (hDivPos a h hdA)
    · exact Or.inr (Or.inl (hDivPos b h hdB))
    · exact Or.inr (Or.inr (hDivPos c h hdC))
  have hMxGe1 : 1 ≤ max (max a1 b1) c1 := by
    rcases hNz1 with h | h | h
    · exact Nat.le_trans h (Nat.le_trans (Nat.le_max_left a1 b1) (Nat.le_max_left _ c1))
    · exact Nat.le_trans h (Nat.le_trans (Nat.le_max_right a1 b1) (Nat.le_max_left _ c1))
    · exact Nat.le_trans h (Nat.le_max_right _ c1)
  have hMxLe : max (max a1 b1) c1 ≤ 1000000 :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans ha1Le (by decide), Nat.le_trans hb1Le (by decide)⟩,
      Nat.le_trans hc1Le (by decide)⟩
  let mx := max (max a1 b1) c1
  let mult := 1000000 / mx
  have hMultGe1 : 1 ≤ mult := Nat.div_pos hMxLe hMxGe1
  have hMxMul : mx * mult ≤ 1000000 := Nat.mul_div_le 1000000 mx
  have haM : a1 * mult ≤ 1000000 :=
    Nat.le_trans (Nat.mul_le_mul_right mult
      (Nat.le_trans (Nat.le_max_left a1 b1) (Nat.le_max_left _ c1))) hMxMul
  have hbM : b1 * mult ≤ 1000000 :=
    Nat.le_trans (Nat.mul_le_mul_right mult
      (Nat.le_trans (Nat.le_max_right a1 b1) (Nat.le_max_left _ c1))) hMxMul
  have hcM : c1 * mult ≤ 1000000 :=
    Nat.le_trans (Nat.mul_le_mul_right mult (Nat.le_max_right _ c1)) hMxMul
  refine ⟨hgPos, hMxGe1, hMxLe, haM, hbM, hcM, ?_⟩
  rcases hNz1 with h | h | h
  · exact Or.inl (Nat.mul_pos h hMultGe1)
  · exact Or.inr (Or.inl (Nat.mul_pos h hMultGe1))
  · exact Or.inr (Or.inr (Nat.mul_pos h hMultGe1))

private theorem st_sc_first {t : Ty} {a : BitVec 64} {v0 : Val t} (v : Val t)
    {B : Mem 64 → Prop} {m mStat : Mem 64} (hb : t.bytes ≤ 2 ^ 64)
    (h : ((cell a v0 ⋆ B) ⋆ Eq mStat) m) :
    storeOk m t a ∧ ((cell a v ⋆ B) ⋆ Eq mStat) (storeMem m t a v) := by
  have ⟨h1, h2⟩ := store_cell v hb (by fperm h : (cell a v0 ⋆ (B ⋆ Eq mStat)) m)
  exact ⟨h1, by fperm h2⟩

private theorem st_sc_next {t : Ty} {a : BitVec 64} {v0 : Val t} (v : Val t)
    {A B : Mem 64 → Prop} {m mStat : Mem 64} (hb : t.bytes ≤ 2 ^ 64)
    (h : ((A ⋆ (cell a v0 ⋆ B)) ⋆ Eq mStat) m) :
    storeOk m t a ∧ (((A ⋆ cell a v) ⋆ B) ⋆ Eq mStat) (storeMem m t a v) := by
  have ⟨h1, h2⟩ := store_cell v hb (by fperm h : (cell a v0 ⋆ (A ⋆ B ⋆ Eq mStat)) m)
  exact ⟨h1, by fperm h2⟩

private theorem st_edge_store10 {ePtr : BitVec 64} {e : VkPolyStepEdgeModel}
    {R1 : Mem 64 → Prop} {m mStat : Mem 64}
    (he0 : e.geomEdgeId < 2 ^ 64) (he1 : e.vStart < 2 ^ 32) (he2 : e.vEnd < 2 ^ 32)
    (he3 : vkPolyInI64 e.dirXUm) (he4 : vkPolyInI64 e.dirYUm) (he5 : vkPolyInI64 e.dirZUm)
    (he6 : e.lenUm < 2 ^ 64) (he7 : e.curveKind < 2 ^ 32) (he8 : e.flags < 2 ^ 32)
    (he9 : e.pad < 2 ^ 64)
    (hm : (VkPolyStepEdgeSlot ePtr ⋆ (R1 ⋆ Eq mStat)) m) :
    let m1 := storeMem m i64 ePtr (BitVec.ofNat 64 e.geomEdgeId)
    let m2 := storeMem m1 i32 (ePtr + 8#64) (BitVec.ofNat 32 e.vStart)
    let m3 := storeMem m2 i32 (ePtr + 12#64) (BitVec.ofNat 32 e.vEnd)
    let m4 := storeMem m3 i64 (ePtr + 16#64) (BitVec.ofInt 64 e.dirXUm)
    let m5 := storeMem m4 i64 (ePtr + 24#64) (BitVec.ofInt 64 e.dirYUm)
    let m6 := storeMem m5 i64 (ePtr + 32#64) (BitVec.ofInt 64 e.dirZUm)
    let m7 := storeMem m6 i64 (ePtr + 40#64) (BitVec.ofNat 64 e.lenUm)
    let m8 := storeMem m7 i32 (ePtr + 48#64) (BitVec.ofNat 32 e.curveKind)
    let m9 := storeMem m8 i32 (ePtr + 52#64) (BitVec.ofNat 32 e.flags)
    let m10 := storeMem m9 i64 (ePtr + 56#64) (BitVec.ofNat 64 e.pad)
    storeOk m i64 ePtr ∧ storeOk m1 i32 (ePtr + 8#64) ∧ storeOk m2 i32 (ePtr + 12#64) ∧
    storeOk m3 i64 (ePtr + 16#64) ∧ storeOk m4 i64 (ePtr + 24#64) ∧
    storeOk m5 i64 (ePtr + 32#64) ∧ storeOk m6 i64 (ePtr + 40#64) ∧
    storeOk m7 i32 (ePtr + 48#64) ∧ storeOk m8 i32 (ePtr + 52#64) ∧
    storeOk m9 i64 (ePtr + 56#64) ∧ (VkPolyStepEdgeAt ePtr e ⋆ (R1 ⋆ Eq mStat)) m10 ∧
    (∀ a v, loadVal mStat i64 a = some v →
      loadVal m1 i64 a = some v ∧ loadVal m2 i64 a = some v ∧ loadVal m3 i64 a = some v ∧
      loadVal m4 i64 a = some v ∧ loadVal m5 i64 a = some v ∧ loadVal m6 i64 a = some v ∧
      loadVal m7 i64 a = some v ∧ loadVal m8 i64 a = some v ∧ loadVal m9 i64 a = some v) := by
  obtain ⟨mS, mR, hu, hdj, ⟨e0, hE0⟩, hR⟩ := sep_iff.mp hm
  have hM0 : ((cell (t := i64) ePtr (BitVec.ofNat 64 e0.geomEdgeId) ⋆
      (cell (t := i32) (ePtr + 8#64) (BitVec.ofNat 32 e0.vStart) ⋆
       (cell (t := i32) (ePtr + 12#64) (BitVec.ofNat 32 e0.vEnd) ⋆
        (cell (t := i64) (ePtr + 16#64) (BitVec.ofInt 64 e0.dirXUm) ⋆
         (cell (t := i64) (ePtr + 24#64) (BitVec.ofInt 64 e0.dirYUm) ⋆
          (cell (t := i64) (ePtr + 32#64) (BitVec.ofInt 64 e0.dirZUm) ⋆
           (cell (t := i64) (ePtr + 40#64) (BitVec.ofNat 64 e0.lenUm) ⋆
            (cell (t := i32) (ePtr + 48#64) (BitVec.ofNat 32 e0.curveKind) ⋆
             (cell (t := i32) (ePtr + 52#64) (BitVec.ofNat 32 e0.flags) ⋆
              (cell (t := i64) (ePtr + 56#64) (BitVec.ofNat 64 e0.pad) ⋆ R1)))))))))) ⋆
      Eq mStat) m := by
    have h := sep_iff.mpr ⟨mS, mR, hu, hdj, hE0.2.2.2.2.2.2.2.2.2.2, hR⟩; fperm h
  have ⟨s1, hm1⟩ := st_sc_first (t := i64) (BitVec.ofNat 64 e.geomEdgeId) (by decide) hM0
  have ⟨s2, hm2⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 e.vStart) (by decide) hm1
  have ⟨s3, hm3⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 e.vEnd) (by decide) hm2
  have ⟨s4, hm4⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 e.dirXUm) (by decide) hm3
  have ⟨s5, hm5⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 e.dirYUm) (by decide) hm4
  have ⟨s6, hm6⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 e.dirZUm) (by decide) hm5
  have ⟨s7, hm7⟩ := st_sc_next (t := i64) (BitVec.ofNat 64 e.lenUm) (by decide) hm6
  have ⟨s8, hm8⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 e.curveKind) (by decide) hm7
  have ⟨s9, hm9⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 e.flags) (by decide) hm8
  have ⟨s10, hm10⟩ := st_sc_next (t := i64) (BitVec.ofNat 64 e.pad) (by decide) hm9
  let m1 := storeMem m i64 ePtr (BitVec.ofNat 64 e.geomEdgeId)
  let m2 := storeMem m1 i32 (ePtr + 8#64) (BitVec.ofNat 32 e.vStart)
  let m3 := storeMem m2 i32 (ePtr + 12#64) (BitVec.ofNat 32 e.vEnd)
  let m4 := storeMem m3 i64 (ePtr + 16#64) (BitVec.ofInt 64 e.dirXUm)
  let m5 := storeMem m4 i64 (ePtr + 24#64) (BitVec.ofInt 64 e.dirYUm)
  let m6 := storeMem m5 i64 (ePtr + 32#64) (BitVec.ofInt 64 e.dirZUm)
  let m7 := storeMem m6 i64 (ePtr + 40#64) (BitVec.ofNat 64 e.lenUm)
  let m8 := storeMem m7 i32 (ePtr + 48#64) (BitVec.ofNat 32 e.curveKind)
  let m9 := storeMem m8 i32 (ePtr + 52#64) (BitVec.ofNat 32 e.flags)
  let m10 := storeMem m9 i64 (ePtr + 56#64) (BitVec.ofNat 64 e.pad)
  have hm10' : ((cell (t := i64) ePtr (BitVec.ofNat 64 e.geomEdgeId) ⋆
      cell (t := i32) (ePtr + 8#64) (BitVec.ofNat 32 e.vStart) ⋆
      cell (t := i32) (ePtr + 12#64) (BitVec.ofNat 32 e.vEnd) ⋆
      cell (t := i64) (ePtr + 16#64) (BitVec.ofInt 64 e.dirXUm) ⋆
      cell (t := i64) (ePtr + 24#64) (BitVec.ofInt 64 e.dirYUm) ⋆
      cell (t := i64) (ePtr + 32#64) (BitVec.ofInt 64 e.dirZUm) ⋆
      cell (t := i64) (ePtr + 40#64) (BitVec.ofNat 64 e.lenUm) ⋆
      cell (t := i32) (ePtr + 48#64) (BitVec.ofNat 32 e.curveKind) ⋆
      cell (t := i32) (ePtr + 52#64) (BitVec.ofNat 32 e.flags) ⋆
      cell (t := i64) (ePtr + 56#64) (BitVec.ofNat 64 e.pad)) ⋆ (R1 ⋆ Eq mStat)) m10 := by
    fperm hm10
  obtain ⟨ma, mb, hua, hdja, ha, hb⟩ := sep_iff.mp hm10'
  refine ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
    sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, ha⟩, hb⟩,
    fun a v hl => ⟨vkPoly_load_eq hm1 hl, vkPoly_load_eq hm2 hl, vkPoly_load_eq hm3 hl,
      vkPoly_load_eq hm4 hl, vkPoly_load_eq hm5 hl, vkPoly_load_eq hm6 hl,
      vkPoly_load_eq hm7 hl, vkPoly_load_eq hm8 hl, vkPoly_load_eq hm9 hl⟩⟩

private theorem st_face_store19 {fPtr : BitVec 64} {f : VkPolyStepFaceModel}
    {R1 : Mem 64 → Prop} {m mStat : Mem 64}
    (hf0 : f.faceId < 2 ^ 32) (hf1 : f.sheetId < 2 ^ 32) (hf2 : f.surfKind < 2 ^ 32)
    (hf3 : f.orient < 2 ^ 32) (hf4 : f.loopStart < 2 ^ 32) (hf5 : f.loopCnt < 2 ^ 32)
    (hf6 : vkPolyInI64 f.origXUm) (hf7 : vkPolyInI64 f.origYUm) (hf8 : vkPolyInI64 f.origZUm)
    (hf9 : vkPolyInI64 f.axXUm) (hf10 : vkPolyInI64 f.axYUm) (hf11 : vkPolyInI64 f.axZUm)
    (hf12 : vkPolyInI64 f.refXUm) (hf13 : vkPolyInI64 f.refYUm) (hf14 : vkPolyInI64 f.refZUm)
    (hf15 : f.rMajorUm < 2 ^ 64) (hf16 : f.rMinorUm < 2 ^ 64)
    (hf17 : f.pad0 < 2 ^ 64) (hf18 : f.pad1 < 2 ^ 64)
    (hm : (VkPolyStepFaceSlot fPtr ⋆ (R1 ⋆ Eq mStat)) m) :
    let m1 := storeMem m i32 fPtr (BitVec.ofNat 32 f.faceId)
    let m2 := storeMem m1 i32 (fPtr + 4#64) (BitVec.ofNat 32 f.sheetId)
    let m3 := storeMem m2 i32 (fPtr + 8#64) (BitVec.ofNat 32 f.surfKind)
    let m4 := storeMem m3 i32 (fPtr + 12#64) (BitVec.ofNat 32 f.orient)
    let m5 := storeMem m4 i32 (fPtr + 16#64) (BitVec.ofNat 32 f.loopStart)
    let m6 := storeMem m5 i32 (fPtr + 20#64) (BitVec.ofNat 32 f.loopCnt)
    let m7 := storeMem m6 i64 (fPtr + 24#64) (BitVec.ofInt 64 f.origXUm)
    let m8 := storeMem m7 i64 (fPtr + 32#64) (BitVec.ofInt 64 f.origYUm)
    let m9 := storeMem m8 i64 (fPtr + 40#64) (BitVec.ofInt 64 f.origZUm)
    let m10 := storeMem m9 i64 (fPtr + 48#64) (BitVec.ofInt 64 f.axXUm)
    let m11 := storeMem m10 i64 (fPtr + 56#64) (BitVec.ofInt 64 f.axYUm)
    let m12 := storeMem m11 i64 (fPtr + 64#64) (BitVec.ofInt 64 f.axZUm)
    let m13 := storeMem m12 i64 (fPtr + 72#64) (BitVec.ofInt 64 f.refXUm)
    let m14 := storeMem m13 i64 (fPtr + 80#64) (BitVec.ofInt 64 f.refYUm)
    let m15 := storeMem m14 i64 (fPtr + 88#64) (BitVec.ofInt 64 f.refZUm)
    let m16 := storeMem m15 i64 (fPtr + 96#64) (BitVec.ofNat 64 f.rMajorUm)
    let m17 := storeMem m16 i64 (fPtr + 104#64) (BitVec.ofNat 64 f.rMinorUm)
    let m18 := storeMem m17 i64 (fPtr + 112#64) (BitVec.ofNat 64 f.pad0)
    let m19 := storeMem m18 i64 (fPtr + 120#64) (BitVec.ofNat 64 f.pad1)
    storeOk m i32 fPtr ∧ storeOk m1 i32 (fPtr + 4#64) ∧ storeOk m2 i32 (fPtr + 8#64) ∧
    storeOk m3 i32 (fPtr + 12#64) ∧ storeOk m4 i32 (fPtr + 16#64) ∧
    storeOk m5 i32 (fPtr + 20#64) ∧ storeOk m6 i64 (fPtr + 24#64) ∧
    storeOk m7 i64 (fPtr + 32#64) ∧ storeOk m8 i64 (fPtr + 40#64) ∧
    storeOk m9 i64 (fPtr + 48#64) ∧ storeOk m10 i64 (fPtr + 56#64) ∧
    storeOk m11 i64 (fPtr + 64#64) ∧ storeOk m12 i64 (fPtr + 72#64) ∧
    storeOk m13 i64 (fPtr + 80#64) ∧ storeOk m14 i64 (fPtr + 88#64) ∧
    storeOk m15 i64 (fPtr + 96#64) ∧ storeOk m16 i64 (fPtr + 104#64) ∧
    storeOk m17 i64 (fPtr + 112#64) ∧ storeOk m18 i64 (fPtr + 120#64) ∧
    (VkPolyStepFaceAt fPtr f ⋆ (R1 ⋆ Eq mStat)) m19 ∧
    (∀ a v, loadVal mStat i64 a = some v →
      loadVal m1 i64 a = some v ∧ loadVal m2 i64 a = some v ∧ loadVal m3 i64 a = some v ∧
      loadVal m4 i64 a = some v ∧ loadVal m5 i64 a = some v ∧ loadVal m6 i64 a = some v ∧
      loadVal m7 i64 a = some v ∧ loadVal m8 i64 a = some v ∧ loadVal m9 i64 a = some v ∧
      loadVal m10 i64 a = some v ∧ loadVal m11 i64 a = some v ∧ loadVal m12 i64 a = some v ∧
      loadVal m13 i64 a = some v ∧ loadVal m14 i64 a = some v ∧ loadVal m15 i64 a = some v ∧
      loadVal m16 i64 a = some v ∧ loadVal m17 i64 a = some v ∧ loadVal m18 i64 a = some v) := by
  obtain ⟨mS, mR, hu, hdj, ⟨f0, hF0⟩, hR⟩ := sep_iff.mp hm
  have hM0 : ((cell (t := i32) fPtr (BitVec.ofNat 32 f0.faceId) ⋆
      (cell (t := i32) (fPtr + 4#64) (BitVec.ofNat 32 f0.sheetId) ⋆
       (cell (t := i32) (fPtr + 8#64) (BitVec.ofNat 32 f0.surfKind) ⋆
        (cell (t := i32) (fPtr + 12#64) (BitVec.ofNat 32 f0.orient) ⋆
         (cell (t := i32) (fPtr + 16#64) (BitVec.ofNat 32 f0.loopStart) ⋆
          (cell (t := i32) (fPtr + 20#64) (BitVec.ofNat 32 f0.loopCnt) ⋆
           (cell (t := i64) (fPtr + 24#64) (BitVec.ofInt 64 f0.origXUm) ⋆
            (cell (t := i64) (fPtr + 32#64) (BitVec.ofInt 64 f0.origYUm) ⋆
             (cell (t := i64) (fPtr + 40#64) (BitVec.ofInt 64 f0.origZUm) ⋆
              (cell (t := i64) (fPtr + 48#64) (BitVec.ofInt 64 f0.axXUm) ⋆
               (cell (t := i64) (fPtr + 56#64) (BitVec.ofInt 64 f0.axYUm) ⋆
                (cell (t := i64) (fPtr + 64#64) (BitVec.ofInt 64 f0.axZUm) ⋆
                 (cell (t := i64) (fPtr + 72#64) (BitVec.ofInt 64 f0.refXUm) ⋆
                  (cell (t := i64) (fPtr + 80#64) (BitVec.ofInt 64 f0.refYUm) ⋆
                   (cell (t := i64) (fPtr + 88#64) (BitVec.ofInt 64 f0.refZUm) ⋆
                    (cell (t := i64) (fPtr + 96#64) (BitVec.ofNat 64 f0.rMajorUm) ⋆
                     (cell (t := i64) (fPtr + 104#64) (BitVec.ofNat 64 f0.rMinorUm) ⋆
                      (cell (t := i64) (fPtr + 112#64) (BitVec.ofNat 64 f0.pad0) ⋆
                       (cell (t := i64) (fPtr + 120#64) (BitVec.ofNat 64 f0.pad1) ⋆ R1)
                      )))))))))))))))))) ⋆ Eq mStat) m := by
    have h := sep_iff.mpr ⟨mS, mR, hu, hdj,
      hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hR⟩; fperm h
  have ⟨s1, hm1⟩ := st_sc_first (t := i32) (BitVec.ofNat 32 f.faceId) (by decide) hM0
  have ⟨s2, hm2⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 f.sheetId) (by decide) hm1
  have ⟨s3, hm3⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 f.surfKind) (by decide) hm2
  have ⟨s4, hm4⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 f.orient) (by decide) hm3
  have ⟨s5, hm5⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 f.loopStart) (by decide) hm4
  have ⟨s6, hm6⟩ := st_sc_next (t := i32) (BitVec.ofNat 32 f.loopCnt) (by decide) hm5
  have ⟨s7, hm7⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.origXUm) (by decide) hm6
  have ⟨s8, hm8⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.origYUm) (by decide) hm7
  have ⟨s9, hm9⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.origZUm) (by decide) hm8
  have ⟨s10, hm10⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.axXUm) (by decide) hm9
  have ⟨s11, hm11⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.axYUm) (by decide) hm10
  have ⟨s12, hm12⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.axZUm) (by decide) hm11
  have ⟨s13, hm13⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.refXUm) (by decide) hm12
  have ⟨s14, hm14⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.refYUm) (by decide) hm13
  have ⟨s15, hm15⟩ := st_sc_next (t := i64) (BitVec.ofInt 64 f.refZUm) (by decide) hm14
  have ⟨s16, hm16⟩ := st_sc_next (t := i64) (BitVec.ofNat 64 f.rMajorUm) (by decide) hm15
  have ⟨s17, hm17⟩ := st_sc_next (t := i64) (BitVec.ofNat 64 f.rMinorUm) (by decide) hm16
  have ⟨s18, hm18⟩ := st_sc_next (t := i64) (BitVec.ofNat 64 f.pad0) (by decide) hm17
  have ⟨s19, hm19⟩ := st_sc_next (t := i64) (BitVec.ofNat 64 f.pad1) (by decide) hm18
  let m1 := storeMem m i32 fPtr (BitVec.ofNat 32 f.faceId)
  let m2 := storeMem m1 i32 (fPtr + 4#64) (BitVec.ofNat 32 f.sheetId)
  let m3 := storeMem m2 i32 (fPtr + 8#64) (BitVec.ofNat 32 f.surfKind)
  let m4 := storeMem m3 i32 (fPtr + 12#64) (BitVec.ofNat 32 f.orient)
  let m5 := storeMem m4 i32 (fPtr + 16#64) (BitVec.ofNat 32 f.loopStart)
  let m6 := storeMem m5 i32 (fPtr + 20#64) (BitVec.ofNat 32 f.loopCnt)
  let m7 := storeMem m6 i64 (fPtr + 24#64) (BitVec.ofInt 64 f.origXUm)
  let m8 := storeMem m7 i64 (fPtr + 32#64) (BitVec.ofInt 64 f.origYUm)
  let m9 := storeMem m8 i64 (fPtr + 40#64) (BitVec.ofInt 64 f.origZUm)
  let m10 := storeMem m9 i64 (fPtr + 48#64) (BitVec.ofInt 64 f.axXUm)
  let m11 := storeMem m10 i64 (fPtr + 56#64) (BitVec.ofInt 64 f.axYUm)
  let m12 := storeMem m11 i64 (fPtr + 64#64) (BitVec.ofInt 64 f.axZUm)
  let m13 := storeMem m12 i64 (fPtr + 72#64) (BitVec.ofInt 64 f.refXUm)
  let m14 := storeMem m13 i64 (fPtr + 80#64) (BitVec.ofInt 64 f.refYUm)
  let m15 := storeMem m14 i64 (fPtr + 88#64) (BitVec.ofInt 64 f.refZUm)
  let m16 := storeMem m15 i64 (fPtr + 96#64) (BitVec.ofNat 64 f.rMajorUm)
  let m17 := storeMem m16 i64 (fPtr + 104#64) (BitVec.ofNat 64 f.rMinorUm)
  let m18 := storeMem m17 i64 (fPtr + 112#64) (BitVec.ofNat 64 f.pad0)
  let m19 := storeMem m18 i64 (fPtr + 120#64) (BitVec.ofNat 64 f.pad1)
  have hm19' : ((cell (t := i32) fPtr (BitVec.ofNat 32 f.faceId) ⋆
      cell (t := i32) (fPtr + 4#64) (BitVec.ofNat 32 f.sheetId) ⋆
      cell (t := i32) (fPtr + 8#64) (BitVec.ofNat 32 f.surfKind) ⋆
      cell (t := i32) (fPtr + 12#64) (BitVec.ofNat 32 f.orient) ⋆
      cell (t := i32) (fPtr + 16#64) (BitVec.ofNat 32 f.loopStart) ⋆
      cell (t := i32) (fPtr + 20#64) (BitVec.ofNat 32 f.loopCnt) ⋆
      cell (t := i64) (fPtr + 24#64) (BitVec.ofInt 64 f.origXUm) ⋆
      cell (t := i64) (fPtr + 32#64) (BitVec.ofInt 64 f.origYUm) ⋆
      cell (t := i64) (fPtr + 40#64) (BitVec.ofInt 64 f.origZUm) ⋆
      cell (t := i64) (fPtr + 48#64) (BitVec.ofInt 64 f.axXUm) ⋆
      cell (t := i64) (fPtr + 56#64) (BitVec.ofInt 64 f.axYUm) ⋆
      cell (t := i64) (fPtr + 64#64) (BitVec.ofInt 64 f.axZUm) ⋆
      cell (t := i64) (fPtr + 72#64) (BitVec.ofInt 64 f.refXUm) ⋆
      cell (t := i64) (fPtr + 80#64) (BitVec.ofInt 64 f.refYUm) ⋆
      cell (t := i64) (fPtr + 88#64) (BitVec.ofInt 64 f.refZUm) ⋆
      cell (t := i64) (fPtr + 96#64) (BitVec.ofNat 64 f.rMajorUm) ⋆
      cell (t := i64) (fPtr + 104#64) (BitVec.ofNat 64 f.rMinorUm) ⋆
      cell (t := i64) (fPtr + 112#64) (BitVec.ofNat 64 f.pad0) ⋆
      cell (t := i64) (fPtr + 120#64) (BitVec.ofNat 64 f.pad1)) ⋆ (R1 ⋆ Eq mStat)) m19 := by
    fperm hm19
  obtain ⟨ma, mb, hua, hdja, ha, hb⟩ := sep_iff.mp hm19'
  refine ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11,
      hf12, hf13, hf14, hf15, hf16, hf17, hf18, ha⟩, hb⟩,
    fun a v hl => ⟨vkPoly_load_eq hm1 hl, vkPoly_load_eq hm2 hl, vkPoly_load_eq hm3 hl,
      vkPoly_load_eq hm4 hl, vkPoly_load_eq hm5 hl, vkPoly_load_eq hm6 hl,
      vkPoly_load_eq hm7 hl, vkPoly_load_eq hm8 hl, vkPoly_load_eq hm9 hl,
      vkPoly_load_eq hm10 hl, vkPoly_load_eq hm11 hl, vkPoly_load_eq hm12 hl,
      vkPoly_load_eq hm13 hl, vkPoly_load_eq hm14 hl, vkPoly_load_eq hm15 hl,
      vkPoly_load_eq hm16 hl, vkPoly_load_eq hm17 hl, vkPoly_load_eq hm18 hl⟩⟩

/-! ## 3. `41`: `brep_vk_step_pack_ve_wp` -/

private theorem st_ve_pack_err {sbufsPtr descPtr vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64}
    {vCap eCap hCap lCap fCap mCap : Nat}
    {vWs heMap : List (BitVec 64)} {hWs lWs : List (BitVec 32)}
    {es : List VkPolyStepEdgeModel} {R : Mem 64 → Prop} {m : Mem 64}
    (hvC : vCap < 2 ^ 55) (heC : eCap < 2 ^ 55) (hhC : hCap < 2 ^ 55)
    (hlC : lCap < 2 ^ 55) (hfC : fCap < 2 ^ 55) (hmC : mCap < 2 ^ 55)
    (hvL : vWs.length = 4 * vCap) (hhL : hWs.length = 4 * hCap)
    (hlL : lWs.length = 4 * lCap) (hmL : heMap.length = mCap) (heLe : es.length ≤ eCap)
    (hm : (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       VkPolyWordsBuf descPtr 12 ⋆ array64 vPtr vWs ⋆
       VkPolyStepEdgeArrayAt ePtr es ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
       array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap ⋆ R) m) :
    (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m := by
  have h1 : ((VkPolyStepEdgeArrayAt ePtr es ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length)) ⋆
      (array64 vPtr vWs ⋆ (array64 mPtr heMap ⋆
        (array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyStepFaceSlots fPtr fCap ⋆ R)))) m := by fperm hm
  obtain ⟨mE, mRest1, huE, hdjE, hEs, hRest1⟩ := sep_iff.mp h1
  have hESlots : VkPolyStepEdgeSlots ePtr eCap mE := by
    have hW := sep_mono (fun _ hx => st_edge_arr_weaken ePtr es hx) hEs
    rw [st_edge_slots_append, Nat.add_sub_cancel' heLe] at hW; exact hW
  obtain ⟨mV, mRest2, huV, hdjV, hV, hRest2⟩ := sep_iff.mp hRest1
  obtain ⟨mM, mRest3, huM, hdjM, hM, hRest3⟩ := sep_iff.mp hRest2
  have hAll : (VkPolyStepEdgeSlots ePtr eCap ⋆
      (VkPolyWordsBuf vPtr (4 * vCap) ⋆ (VkPolyWordsBuf mPtr mCap ⋆
        (array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyStepFaceSlots fPtr fCap ⋆ R)))) m :=
    sep_iff.mpr ⟨mE, mRest1, huE, hdjE, hESlots,
      sep_iff.mpr ⟨mV, mRest2, huV, hdjV, ⟨vWs, hvL, hV⟩,
        sep_iff.mpr ⟨mM, mRest3, huM, hdjM, ⟨heMap, hmL, hM⟩, hRest3⟩⟩⟩
  have hSplit : ((array64 sbufsPtr
      [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
      , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
      , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
     VkPolyWordsBuf descPtr 12 ⋆ VkPolyWordsBuf vPtr (4 * vCap) ⋆
     VkPolyStepEdgeSlots ePtr eCap ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
     VkPolyStepFaceSlots fPtr fCap ⋆ VkPolyWordsBuf mPtr mCap) ⋆ R) m := by fperm hAll
  obtain ⟨mS, mR, huS, hdjS, hS, hR⟩ := sep_iff.mp hSplit
  exact sep_iff.mpr ⟨mS, mR, huS, hdjS,
    ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, hWs, lWs, hvC, heC, hhC, hlC, hfC, hmC, hhL, hlL, hS⟩, hR⟩

private theorem st_ve_unpack {hdrPtr bufsPtr sbufsPtr descPtr : BitVec 64}
    {sh : VkPolyShellModel} {caps : VkPolyCaps} {vCap eCap hCap lCap fCap mCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) :
    ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64) (vWs heMap : List (BitVec 64))
      (hWs lWs : List (BitVec 32)) (mStat : Mem 64),
      vCap < 2 ^ 55 ∧ eCap < 2 ^ 55 ∧ hCap < 2 ^ 55 ∧
      lCap < 2 ^ 55 ∧ fCap < 2 ^ 55 ∧ mCap < 2 ^ 55 ∧
      vWs.length = 4 * vCap ∧ hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
      heMap.length = mCap ∧
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆ R) mStat ∧
      (array64 vPtr vWs ⋆ VkPolyStepEdgeSlots ePtr eCap ⋆ array64 mPtr heMap ⋆ Eq mStat) m ∧
      loadVal mStat i64 sbufsPtr = some vPtr ∧
      loadVal mStat i64 (sbufsPtr + 16#64) = some ePtr ∧
      loadVal mStat i64 (sbufsPtr + 80#64) = some mPtr ∧
      VkPolyShellRoAt hdrPtr bufsPtr sh caps mStat := by
  obtain ⟨mS, mR, hu, hdj, ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, hWs, lWs,
    hvC, heC, hhC, hlC, hfC, hmC, hhL, hlL, hmS⟩, hR⟩ := sep_iff.mp hm
  let sb := array64 sbufsPtr
    [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
    , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
    , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ]
  have hS1 : (VkPolyWordsBuf vPtr (4 * vCap) ⋆ (VkPolyWordsBuf mPtr mCap ⋆
      (sb ⋆ VkPolyWordsBuf descPtr 12 ⋆ VkPolyStepEdgeSlots ePtr eCap ⋆
       array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceSlots fPtr fCap))) mS := by fperm hmS
  obtain ⟨mV, mS2, huV, hdjV, ⟨vWs, hvL, hV⟩, hS2⟩ := sep_iff.mp hS1
  obtain ⟨mM, mS3, huM, hdjM, ⟨heMap, hmL, hM⟩, hS3⟩ := sep_iff.mp hS2
  have hAll := sep_iff.mpr ⟨mS, mR, hu, hdj,
    sep_iff.mpr ⟨mV, mS2, huV, hdjV, hV, sep_iff.mpr ⟨mM, mS3, huM, hdjM, hM, hS3⟩⟩, hR⟩
  have hFlat : ((array64 vPtr vWs ⋆ VkPolyStepEdgeSlots ePtr eCap ⋆ array64 mPtr heMap) ⋆
      (sb ⋆ VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆
       array (t := i32) lPtr lWs ⋆ VkPolyStepFaceSlots fPtr fCap ⋆ R)) m := by fperm hAll
  obtain ⟨mDyn, mStat, huSt, hdjSt, hmDyn, hStat⟩ := sep_iff.mp hFlat
  have hmSt : (array64 vPtr vWs ⋆ VkPolyStepEdgeSlots ePtr eCap ⋆ array64 mPtr heMap ⋆
      Eq mStat) m := by
    have h := sep_iff.mpr ⟨mDyn, mStat, huSt, hdjSt, hmDyn, rfl⟩; fperm h
  have hStatSb : (sb ⋆ (VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆
      array (t := i32) lPtr lWs ⋆ VkPolyStepFaceSlots fPtr fCap ⋆ R)) mStat := by fperm hStat
  have hShStat : VkPolyShellRoAt hdrPtr bufsPtr sh caps mStat := by
    have hR' : ((sb ⋆ VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆
        array (t := i32) lPtr lWs ⋆ VkPolyStepFaceSlots fPtr fCap) ⋆ R) mStat := by fperm hStat
    obtain ⟨ma, mb, hua, hdja, _, hmb⟩ := sep_iff.mp hR'
    exact vkPoly_shellRo_frame (sep_iff.mpr ⟨ma, mb, hua, hdja, rfl, rfl⟩) (hRoR mb hmb)
  exact ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, heMap, hWs, lWs, mStat,
    hvC, heC, hhC, hlC, hfC, hmC, hvL, hhL, hlL, hmL, hStat, hmSt,
    vkPoly_load_arr_base (by simp) hStatSb, vkPoly_load_arr_idx 2 (by simp) hStatSb,
    vkPoly_load_arr_idx 10 (by simp) hStatSb, hShStat⟩

private theorem st_ve_heMap_step {sh : VkPolyShellModel} {es : List VkPolyStepEdgeModel}
    {heMap : List (BitVec 64)} {i ne : BitVec 64} {newEd : VkPolyStepEdgeModel}
    {mCap : Nat} (hi2Lt : i.toNat < sh.hes.length) (hMapL : heMap.length = mCap)
    (hEsL : es.length = ne.toNat) (hNmCap : sh.hes.length ≤ mCap)
    (hTwLtNh : (sh.hes[i.toNat]'hi2Lt).twin < sh.hes.length)
    (hiLtTw : i.toNat < (sh.hes[i.toNat]'hi2Lt).twin)
    (hNewVs : newEd.vStart = (sh.hes[i.toNat]'hi2Lt).v0)
    (hNewVe : newEd.vEnd = (sh.hes[i.toNat]'hi2Lt).v1)
    (hTwBack0 : (sh.hes.getD (sh.hes[i.toNat]'hi2Lt).twin default).twin = i.toNat)
    (hTwV00 : (sh.hes.getD (sh.hes[i.toNat]'hi2Lt).twin default).v0 = (sh.hes[i.toNat]'hi2Lt).v1)
    (hTwV10 : (sh.hes.getD (sh.hes[i.toNat]'hi2Lt).twin default).v1 = (sh.hes[i.toNat]'hi2Lt).v0)
    (hTwInv : ∀ (h : Nat) (hh : h < sh.hes.length),
      (sh.hes.getD (sh.hes[h]'hh).twin default).twin = h)
    (hMapOk : ∀ (h : Nat) (hh : h < sh.hes.length),
      (h < i.toNat ∨ (sh.hes[h]'hh).twin < i.toNat) →
      let eid := (heMap.getD h 0#64).toNat
      eid < es.length ∧
      let ed := es.getD eid default
      let he := sh.hes[h]'hh
      (if h < he.twin then ed.vStart = he.v0 ∧ ed.vEnd = he.v1
       else ed.vStart = he.v1 ∧ ed.vEnd = he.v0)) :
    let twN := (sh.hes[i.toNat]'hi2Lt).twin
    let heMap' := (heMap.set i.toNat ne).set twN ne
    ∀ (h : Nat) (hh : h < sh.hes.length),
      (h < i.toNat + 1 ∨ (sh.hes[h]'hh).twin < i.toNat + 1) →
      let eid := (heMap'.getD h 0#64).toNat
      eid < (es ++ [newEd]).length ∧
      let ed := (es ++ [newEd]).getD eid default
      let he := sh.hes[h]'hh
      (if h < he.twin then ed.vStart = he.v0 ∧ ed.vEnd = he.v1
       else ed.vStart = he.v1 ∧ ed.vEnd = he.v0) := by
  intro twN heMap' h hh hCov
  by_cases hEqI : h = i.toNat
  · subst hEqI
    have hMapI : (heMap'.getD i.toNat 0#64).toNat = es.length := by
      dsimp only [heMap']
      rw [vkPoly_getD_set_ne _ (by omega), vkPoly_getD_set_self _ (by omega), hEsL]
    rw [hMapI]; refine ⟨by simp, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton, hiLtTw, ↓reduceIte]
    exact ⟨hNewVs, hNewVe⟩
  · by_cases hEqTw : h = twN
    · subst hEqTw
      have hMapTw : (heMap'.getD twN 0#64).toNat = es.length := by
        dsimp only [heMap']; rw [vkPoly_getD_set_self _ (by simp [hMapL]; omega), hEsL]
      have hTwBack : (sh.hes[twN]'hh).twin = i.toNat := by
        have h1 := hTwBack0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh, Option.getD_some] at h1
        exact h1
      have hTwV0 : (sh.hes[twN]'hh).v0 = (sh.hes[i.toNat]'hi2Lt).v1 := by
        have h1 := hTwV00
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh, Option.getD_some] at h1
        exact h1
      have hTwV1 : (sh.hes[twN]'hh).v1 = (sh.hes[i.toNat]'hi2Lt).v0 := by
        have h1 := hTwV10
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh, Option.getD_some] at h1
        exact h1
      rw [hMapTw]; refine ⟨by simp, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_append_right (Nat.le_refl _)]
      have hNotLt : ¬ twN < (sh.hes[twN]'hh).twin := by rw [hTwBack]; omega
      simp only [Nat.sub_self, List.getElem_singleton, hNotLt, ↓reduceIte]
      exact ⟨hNewVs.trans hTwV1.symm, hNewVe.trans hTwV0.symm⟩
    · have hMapOld : heMap'.getD h 0#64 = heMap.getD h 0#64 := by
        dsimp only [heMap']
        rw [vkPoly_getD_set_ne _ (Ne.symm hEqTw), vkPoly_getD_set_ne _ (Ne.symm hEqI)]
      have hPrev : h < i.toNat ∨ (sh.hes[h]'hh).twin < i.toNat := by
        rcases hCov with hlt | hlt
        · exact Or.inl (by omega)
        · by_cases hTwEqI : (sh.hes[h]'hh).twin = i.toNat
          · exfalso; apply hEqTw
            have h1 := hTwInv h hh; rw [hTwEqI] at h1
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2Lt, Option.getD_some] at h1
            exact h1.symm
          · exact Or.inr (by omega)
      have ⟨hEidLt, hEdOk⟩ := hMapOk h hh hPrev
      rw [hMapOld]; refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; omega),
        Option.getD_some, List.getElem_append_left hEidLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hEidLt, Option.getD_some] at hEdOk
      exact hEdOk

private theorem st_ve_heMap_skip {sh : VkPolyShellModel} {i : BitVec 64}
    (hi2Lt : i.toNat < sh.hes.length) (hTwLt : (sh.hes[i.toNat]'hi2Lt).twin < i.toNat)
    (hTwInv : ∀ (h : Nat) (hh : h < sh.hes.length),
      (sh.hes.getD (sh.hes[h]'hh).twin default).twin = h)
    {h : Nat} (hh : h < sh.hes.length)
    (hCov : h < i.toNat + 1 ∨ (sh.hes[h]'hh).twin < i.toNat + 1) :
    h < i.toNat ∨ (sh.hes[h]'hh).twin < i.toNat := by
  rcases hCov with hlt | hlt
  · by_cases heq : h = i.toNat
    · subst heq; exact Or.inr hTwLt
    · exact Or.inl (by omega)
  · by_cases heq : (sh.hes[h]'hh).twin = i.toNat
    · have h1 := hTwInv h hh; rw [heq] at h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2Lt, Option.getD_some] at h1
      exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem st_ve_pack_ok {sbufsPtr descPtr vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64}
    {vCap eCap hCap lCap fCap mCap nv : Nat}
    {vWs heMap : List (BitVec 64)} {hWs lWs : List (BitVec 32)}
    {es : List VkPolyStepEdgeModel} {R : Mem 64 → Prop} {mStat ml2 : Mem 64}
    (hvC : vCap < 2 ^ 55) (heC : eCap < 2 ^ 55) (hhC : hCap < 2 ^ 55)
    (hlC : lCap < 2 ^ 55) (hfC : fCap < 2 ^ 55) (hmC : mCap < 2 ^ 55)
    (hNvCap : nv ≤ vCap) (hEsCap : es.length ≤ eCap)
    (hvL : vWs.length = 4 * vCap) (hhL : hWs.length = 4 * hCap)
    (hlL : lWs.length = 4 * lCap) (hmL : heMap.length = mCap)
    (hStat : (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆ R) mStat)
    (hm2 : (array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr es ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
       array64 mPtr heMap ⋆ Eq mStat) ml2) :
    let verts : List VkPolyStepVertModel := (List.range nv).map (fun j =>
      ⟨(vWs.getD (4 * j) 0#64).toNat, (vWs.getD (4 * j + 1) 0#64).toInt,
       (vWs.getD (4 * j + 2) 0#64).toInt, (vWs.getD (4 * j + 3) 0#64).toInt⟩)
    (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts es heMap ⋆
      VkPolyWordsBuf descPtr 12 ⋆ R) ml2 := by
  intro verts
  have hA := vkPoly_sep_eq_weaken hStat (by fperm hm2 :
    ((array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr es ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
      array64 mPtr heMap) ⋆ Eq mStat) ml2)
  have hSp : ((array64 sbufsPtr
      [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
      , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
      , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
     array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr es ⋆
     VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
     array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
     VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap) ⋆
    (VkPolyWordsBuf descPtr 12 ⋆ R)) ml2 := by fperm hA
  obtain ⟨mVe, mDR, hu, hdj, hVe, hDR⟩ := sep_iff.mp hSp
  have hRes : (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts es heMap ⋆
      (VkPolyWordsBuf descPtr 12 ⋆ R)) ml2 :=
    sep_iff.mpr ⟨mVe, mDR, hu, hdj,
      ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
        hvC, heC, hhC, hlC, hfC, hmC, by simp [verts]; omega, hEsCap,
        hvL, hhL, hlL, hmL, by simp [verts], hVe⟩, hDR⟩
  fperm hRes

private theorem st_ve_den_ne0 {w sd : Int} (hw1 : 1 ≤ w) (hw2 : w ≤ 1073741824)
    (hs1 : 1 ≤ sd) (hs2 : sd ≤ 262144) :
    BitVec.ofInt 64 w * BitVec.ofInt 64 sd ≠ 0#64 := by
  intro h0
  have hwI : vkPolyInI64 w := by unfold vkPolyInI64; omega
  have hsI : vkPolyInI64 sd := by unfold vkPolyInI64; omega
  have hWN : (BitVec.ofInt 64 w).toNat = w.toNat := by
    have h := st_toInt_eq_toNat (x := BitVec.ofInt 64 w)
      (by rw [vkPoly_bv64_ofInt_toInt hwI]; omega)
    rw [vkPoly_bv64_ofInt_toInt hwI] at h; omega
  have hSN : (BitVec.ofInt 64 sd).toNat = sd.toNat := by
    have h := st_toInt_eq_toNat (x := BitVec.ofInt 64 sd)
      (by rw [vkPoly_bv64_ofInt_toInt hsI]; omega)
    rw [vkPoly_bv64_ofInt_toInt hsI] at h; omega
  have hMulN : (BitVec.ofInt 64 w * BitVec.ofInt 64 sd).toNat = w.toNat * sd.toNat := by
    rw [BitVec.toNat_mul, hWN, hSN,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul (by omega : w.toNat ≤ 1073741824) (by omega : sd.toNat ≤ 262144))
        (by decide))]
  have h0N := congrArg BitVec.toNat h0; rw [hMulN] at h0N
  have hPos : 0 < w.toNat * sd.toNat := Nat.mul_pos (by omega) (by omega)
  change _ = 0 at h0N; omega

private theorem st_ve_edge_merge {vPtr ePtr mPtr base : BitVec 64} {eCap : Nat}
    {vWs heMap : List (BitVec 64)} {es : List VkPolyStepEdgeModel} {newEd : VkPolyStepEdgeModel}
    {mStat m0 : Mem 64} (hBase : base = ePtr + BitVec.ofNat 64 (64 * es.length))
    (hmEd : (VkPolyStepEdgeAt base newEd ⋆
      ((VkPolyStepEdgeSlots (base + 64#64) (eCap - es.length - 1) ⋆ array64 vPtr vWs ⋆
        VkPolyStepEdgeArrayAt ePtr es ⋆ array64 mPtr heMap) ⋆ Eq mStat)) m0) :
    (array64 mPtr heMap ⋆
      ((array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr (es ++ [newEd]) ⋆
        VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * (es ++ [newEd]).length))
          (eCap - (es ++ [newEd]).length)) ⋆ Eq mStat)) m0 := by
  subst hBase
  have hSnoc := st_edge_arr_snoc ePtr es newEd
  have hOff : ePtr + BitVec.ofNat 64 (64 * es.length) + 64#64 =
      ePtr + BitVec.ofNat 64 (64 * (es ++ [newEd]).length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, List.length_append, List.length_singleton]; omega
  have hCnt : eCap - es.length - 1 = eCap - (es ++ [newEd]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have h0 : ((VkPolyStepEdgeArrayAt ePtr es ⋆
      VkPolyStepEdgeAt (ePtr + BitVec.ofNat 64 (64 * es.length)) newEd) ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length) + 64#64)
        (eCap - es.length - 1) ⋆ array64 vPtr vWs ⋆ array64 mPtr heMap ⋆ Eq mStat) m0 := by
    fperm hmEd
  rw [hSnoc, hOff, hCnt] at h0; fperm h0

public theorem brep_vk_step_pack_ve_wp (Γ : Env)
    (hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec) :
    ∀ xs m Q X, brepVkStepPackVeSpec xs m Q X →
      Func.wp Γ brep_vk_step_pack_ve.body xs m Q X := by
  dsimp only [brep_vk_step_pack_ve]
  rintro ⟨hdrPtr, bufsPtr, sbufsPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, vCap, eCap, hCap, lCap, fCap, mCap, descPtr, R,
     hWf, hNhEven, hNvCap, hNeCap, hNhCap, hNlCap, hNfCap, hNmCap, hm0, hRoR, hQ⟩
  have ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs0, heMap0, hWs0, lWs0, mStat,
    hvC, heC, hhC, hlC, hfC, hmC, hvL0, hhL0, hlL0, hmL0, hStat, hmSt0,
    lvP, leP, lmP, hShStat⟩ := st_ve_unpack hm0 hRoR
  rcases hWf with ⟨hVLen, hSLen, hFLen, hLLen, hHLen, hNvGe1, hNvMax, _, _, _, _, _, _, hNhGe1,
    hNhMax, hSdGe1, hSdMax, _, _, _, hVAll, _, _, _, hHAll, _, _⟩
  unfold vkPolyMaxCount at hNvMax
  unfold vkPolyMaxHes at hNhMax
  unfold vkPolyCoordBound at hSdMax
  rcases hShStat with ⟨svPtr, _, _, _, shPtr, hHdrRo, _, _, _, _, _,
    lsvP, _, _, _, _, _, _, _, lshP, _, _, _, _, _, _, hSVRo, _, _, _, hSHRo⟩
  rcases hHdrRo with ⟨_, _, _, _, _, hSdI64, _, _, lNvH, _, _, _, lNhH, lSdH, _, _⟩
  have hPackErr : ∀ (vWs heMap : List (BitVec 64)) (es : List VkPolyStepEdgeModel) (ml : Mem 64),
      vWs.length = 4 * vCap → heMap.length = mCap → es.length ≤ eCap →
      (array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr es ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
       array64 mPtr heMap ⋆ Eq mStat) ml →
      (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) ml := by
    intro vWs heMap es ml h1 h2 h3 hml
    have hA := vkPoly_sep_eq_weaken hStat (by fperm hml :
      ((array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr es ⋆
        VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
        array64 mPtr heMap) ⋆ Eq mStat) ml)
    exact st_ve_pack_err hvC heC hhC hlC hfC hmC h1 hhL0 hlL0 h2 h3 (by fperm hA)
  dsimp only [Func.wp, brep_vk_step_pack_ve_body]
  apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lNvH)
  apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lNhH)
  apply st_shr_vi; dsimp only
  apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lSdH)
  have hNeExpN : (BitVec.ofNat 64 sh.hdr.nHes >>> ((1 : BitVec 64).toNat % 64)).toNat =
      sh.hdr.nHes / 2 := by
    rw [st_shr1_toNat, vkPoly_bv64_ofNat_toNat (by omega)]
  -- Loop 1: pack micron vertices `while (i < nv)`
  floop_inv (inv := fun (i, ()) ml => i.toNat ≤ sh.hdr.nVerts ∧
      ∃ vWs : List (BitVec 64), vWs.length = 4 * vCap ∧
        (∀ j, j < i.toNat → (vWs.getD (4 * j) 0#64).toNat = j) ∧
        (array64 vPtr vWs ⋆ VkPolyStepEdgeSlots ePtr eCap ⋆ array64 mPtr heMap0 ⋆ Eq mStat) ml)
    (μ := fun (i, ()) => sh.hdr.nVerts - i.toNat)
  · fjump; exact ⟨Nat.zero_le _, vWs0, hvL0, fun _ h => False.elim (Nat.not_lt_zero _ h), hmSt0⟩
  rename_i ml1 ihV hiLe vWs1 hvL1 hVId1 hm1
  constructor
  · intro hcLt; dsimp only [Arg.val] at hcLt
    have hiLt : i.toNat < sh.hdr.nVerts := by
      have := vkPoly_ult_true hcLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have ⟨_, _, _, _, lvx, lvy, lvz, lvw⟩ := hSVRo i.toNat (by omega)
    have hVWf := hVAll i.toNat (by omega)
    have hVB := st_mul_stride svPtr i 32
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lsvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 (by rw [hVB]; exact lvw))
    apply st_mul_vv; dsimp only; apply st_shr_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lsvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 (by rw [hVB]; exact lvx))
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lsvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 (by rw [hVB]; exact lvy))
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lsvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 (by rw [hVB]; exact lvz))
    have hDenNe0 : BitVec.ofInt 64 (sh.verts[i.toNat]'(by omega)).w *
        BitVec.ofInt 64 sh.hdr.scaleDen ≠ 0#64 := by
      unfold VkPolyVertModel.Wf vkPolyHomBound at hVWf
      exact st_ve_den_ne0 hVWf.2.2.2.2.2.2.1 hVWf.2.2.2.2.2.2.2 hSdGe1 hSdMax
    intro Jax ⟨hJax, _⟩; suffices hAx : ∀ ax, Jax.1 (ax, ()) ml1 from
      ⟨fun _ => hAx _, fun _ => hAx _⟩
    intro ax; apply hJax; dsimp only
    intro Jay ⟨hJay, _⟩; suffices hAy : ∀ ay, Jay.1 (ay, ()) ml1 from
      ⟨fun _ => hAy _, fun _ => hAy _⟩
    intro ay; apply hJay; dsimp only
    intro Jaz ⟨hJaz, _⟩; suffices hAz : ∀ az, Jaz.1 (az, ()) ml1 from
      ⟨fun _ => hAz _, fun _ => hAz _⟩
    intro az; apply hJaz; dsimp only
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_udiv_vv hDenNe0; dsimp only
    intro Jsx ⟨hJsx, _⟩; suffices hSx : ∀ sx, Jsx.1 (sx, ()) ml1 from
      ⟨fun _ => hSx _, fun _ => hSx _⟩
    intro sx; apply hJsx; dsimp only
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_udiv_vv hDenNe0; dsimp only
    intro Jsy ⟨hJsy, _⟩; suffices hSy : ∀ sy, Jsy.1 (sy, ()) ml1 from
      ⟨fun _ => hSy _, fun _ => hSy _⟩
    intro sy; apply hJsy; dsimp only
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_udiv_vv hDenNe0; dsimp only
    intro Jsz ⟨hJsz, _⟩; suffices hSz : ∀ sz, Jsz.1 (sz, ()) ml1 from
      ⟨fun _ => hSz _, fun _ => hSz _⟩
    intro sz; apply hJsz; dsimp only
    have hm1V : (array64 vPtr vWs1 ⋆
        (VkPolyStepEdgeSlots ePtr eCap ⋆ array64 mPtr heMap0 ⋆ Eq mStat)) ml1 := by fperm hm1
    have ⟨hS0, hm11⟩ := vkPoly_st0 i 4 i (by decide) (by omega) hm1V
    have ⟨hS1, hm12⟩ := vkPoly_stOff i 4 1 sx (by decide) (by simp [hvL1]; omega) hm11
    have ⟨hS2, hm13⟩ := vkPoly_stOff i 4 2 sy (by decide) (by simp [hvL1]; omega) hm12
    have ⟨hS3, hm14⟩ := vkPoly_stOff i 4 3 sz (by decide) (by simp [hvL1]; omega) hm13
    apply vkPoly_wp_load64 (vkPoly_load_eq hm1 lvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only; apply vkPoly_wp_store64 hS0
    apply vkPoly_wp_load64 (vkPoly_load_eq2 hm11 lvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 hS1
    apply vkPoly_wp_load64 (vkPoly_load_eq2 hm12 lvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 hS2
    apply vkPoly_wp_load64 (vkPoly_load_eq2 hm13 lvP); apply st_mul_vi; dsimp only
    apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 hS3
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply ihV (i + 1, ()) _ (st_inc_dec hiLt (by omega))
    have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
    let vWs1' := (((vWs1.set (4 * i.toNat) i).set (4 * i.toNat + 1) sx).set
      (4 * i.toNat + 2) sy).set (4 * i.toNat + 3) sz
    refine ⟨st_inc_le hiLt (by omega), vWs1', by simp [vWs1', hvL1], fun j hj => ?_, by fperm hm14⟩
    rw [hInc] at hj
    by_cases heq : j = i.toNat
    · subst heq; dsimp only [vWs1']
      rw [vkPoly_getD_set_ne _ (show 4 * i.toNat + 3 ≠ 4 * i.toNat by omega),
        vkPoly_getD_set_ne _ (show 4 * i.toNat + 2 ≠ 4 * i.toNat by omega),
        vkPoly_getD_set_ne _ (show 4 * i.toNat + 1 ≠ 4 * i.toNat by omega),
        vkPoly_getD_set_self _ (by omega)]
    · dsimp only [vWs1']
      rw [vkPoly_getD_set_ne _ (show 4 * i.toNat + 3 ≠ 4 * j by omega),
        vkPoly_getD_set_ne _ (show 4 * i.toNat + 2 ≠ 4 * j by omega),
        vkPoly_getD_set_ne _ (show 4 * i.toNat + 1 ≠ 4 * j by omega),
        vkPoly_getD_set_ne _ (show 4 * i.toNat ≠ 4 * j by omega)]
      exact hVId1 j (by omega)
  -- Loop 1 finished; enter Loop 2 `while (i < nh)`
  intro hcVGe; dsimp only [Arg.val] at hcVGe
  have hiVEq : i.toNat = sh.hdr.nVerts := by
    have := vkPoly_ult_false hcVGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hm2Init : (array64 vPtr vWs1 ⋆ VkPolyStepEdgeArrayAt ePtr [] ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * ([] : List VkPolyStepEdgeModel).length))
        (eCap - ([] : List VkPolyStepEdgeModel).length) ⋆
      array64 mPtr heMap0 ⋆ Eq mStat) ml1 := by
    simp only [VkPolyStepEdgeArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero, sep_emp]; exact hm1
  floop_inv (inv := fun (i, ne, ()) ml => i.toNat ≤ sh.hdr.nHes ∧ ne.toNat ≤ sh.hdr.nHes / 2 ∧
      ∃ (es : List VkPolyStepEdgeModel) (heMap : List (BitVec 64)),
        es.length = ne.toNat ∧ heMap.length = mCap ∧
        (∀ (e : Nat) (he : e < es.length),
          let ed := es[e]'he
          ed.geomEdgeId = e ∧ ed.vStart < sh.hdr.nVerts ∧ ed.vEnd < sh.hdr.nVerts ∧
          ed.vStart ≠ ed.vEnd ∧ 0 < ed.lenUm ∧ ed.curveKind = 1) ∧
        (∀ (h : Nat) (hh : h < sh.hes.length),
          (h < i.toNat ∨ (sh.hes[h]'hh).twin < i.toNat) →
          let eid := (heMap.getD h 0#64).toNat
          eid < es.length ∧
          let ed := es.getD eid default
          let he := sh.hes[h]'hh
          (if h < he.twin then ed.vStart = he.v0 ∧ ed.vEnd = he.v1
           else ed.vStart = he.v1 ∧ ed.vEnd = he.v0)) ∧
        (array64 vPtr vWs1 ⋆ VkPolyStepEdgeArrayAt ePtr es ⋆
         VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
         array64 mPtr heMap ⋆ Eq mStat) ml)
    (μ := fun (i, _, ()) => sh.hdr.nHes - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, Nat.zero_le _, [], heMap0, rfl, hmL0,
      fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ _ h => False.elim (by change _ < 0 ∨ _ < 0 at h; omega), hm2Init⟩
  rename_i ml2 ihE hi2Le hneLe es heMap hEsL hMapL hEsOk hMapOk hm2
  constructor
  · intro hcELt; dsimp only [Arg.val] at hcELt
    have hi2Lt : i.toNat < sh.hdr.nHes := by
      have := vkPoly_ult_true hcELt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have ⟨_, _, _, _, _, _, lv0, lv1, ltw, _, _, _⟩ := hSHRo i.toNat (by omega)
    have ⟨hVsLt, hVeLt, hVsNeVe, _, hTwLtNh, hTwNe, _, _, _, _, hTwBack0, hTwV00, hTwV10, _⟩ :=
      hHAll i.toNat (by omega)
    have hHB := st_mul_stride shPtr i 48
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lshP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hm2 (by rw [hHB]; exact ltw))
    intro Jne ⟨hJne, _⟩
    suffices hStepE : ∀ ne' es' heMap' ml', ne'.toNat ≤ sh.hdr.nHes / 2 →
        es'.length = ne'.toNat → heMap'.length = mCap →
        (∀ (e : Nat) (he : e < es'.length),
          let ed := es'[e]'he
          ed.geomEdgeId = e ∧ ed.vStart < sh.hdr.nVerts ∧ ed.vEnd < sh.hdr.nVerts ∧
          ed.vStart ≠ ed.vEnd ∧ 0 < ed.lenUm ∧ ed.curveKind = 1) →
        (∀ (h : Nat) (hh : h < sh.hes.length),
          (h < i.toNat + 1 ∨ (sh.hes[h]'hh).twin < i.toNat + 1) →
          let eid := (heMap'.getD h 0#64).toNat
          eid < es'.length ∧
          let ed := es'.getD eid default
          let he := sh.hes[h]'hh
          (if h < he.twin then ed.vStart = he.v0 ∧ ed.vEnd = he.v1
           else ed.vStart = he.v1 ∧ ed.vEnd = he.v0)) →
        (array64 vPtr vWs1 ⋆ VkPolyStepEdgeArrayAt ePtr es' ⋆
         VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es'.length)) (eCap - es'.length) ⋆
         array64 mPtr heMap' ⋆ Eq mStat) ml' →
        Jne.1 (ne', ()) ml' by
      apply st_wp_cmp_vv_jnz
      · intro hcITw
        have hiLtTw : i.toNat < (sh.hes[i.toNat]'(by omega)).twin := by
          have := vkPoly_ult_true hcITw; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
        apply st_wp_cmp_vv_jnz
        · intro _
          exact hQ 6#64 ml2 (Or.inr (Or.inr rfl)) (fun h => by cases h)
            (fun _ => hPackErr vWs1 heMap es ml2 hvL1 hMapL (by omega) hm2)
        intro hcNeLt
        have hneLtExp : ne.toNat < sh.hdr.nHes / 2 := by
          have := vkPoly_uge_false hcNeLt; rw [hNeExpN] at this; omega
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lshP)
        apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 (by rw [hHB]; exact lv0))
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lshP)
        apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 (by rw [hHB]; exact lv1))
        let vsN := (sh.hes[i.toNat]'(by omega)).v0
        let veN := (sh.hes[i.toNat]'(by omega)).v1
        have hm2V : (array64 vPtr vWs1 ⋆ (VkPolyStepEdgeArrayAt ePtr es ⋆
            VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length)) (eCap - es.length) ⋆
            array64 mPtr heMap ⋆ Eq mStat)) ml2 := by fperm hm2
        have hLdV : ∀ (idx : Nat) (off : Nat) (_ : idx < sh.hdr.nVerts) (_ : off < 4),
            loadVal ml2 i64 (vPtr + BitVec.ofNat 64 idx * 32 + BitVec.ofNat 64 (8 * off)) =
              some (vWs1[4 * idx + off]'(by rw [hvL1]; omega)) := by
          intro idx off hi ho
          have hI64 : idx < 2 ^ 64 := by omega
          have h := vkPoly_load_arr_off (BitVec.ofNat 64 idx) 4 off (by decide)
            (by rw [vkPoly_bv64_ofNat_toNat hI64, hvL1]; omega) hm2V
          have h32 : (32 : BitVec 64) = BitVec.ofNat 64 (8 * 4) := rfl
          rw [h32]; simpa [vkPoly_bv64_ofNat_toNat hI64] using h
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lvP); apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (hLdV veN 1 hVeLt (by decide))
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lvP); apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (hLdV vsN 1 hVsLt (by decide)); apply st_sub_vv; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lvP); apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (hLdV veN 2 hVeLt (by decide))
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lvP); apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (hLdV vsN 2 hVsLt (by decide)); apply st_sub_vv; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lvP); apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (hLdV veN 3 hVeLt (by decide))
        apply vkPoly_wp_load64 (vkPoly_load_eq hm2 lvP); apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (hLdV vsN 3 hVsLt (by decide)); apply st_sub_vv; dsimp only
        apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        apply st_wp_cmp_jnz
        · intro _
          exact hQ 3#64 ml2 (Or.inr (Or.inl rfl)) (fun h => by cases h)
            (fun _ => hPackErr vWs1 heMap es ml2 hvL1 hMapL (by omega) hm2)
        intro _
        intro Jadx ⟨hJadx, _⟩; suffices hAdx : ∀ adx, Jadx.1 (adx, ()) ml2 from
          ⟨fun _ => hAdx _, fun _ => hAdx _⟩
        intro adx; apply hJadx; dsimp only
        intro Jady ⟨hJady, _⟩; suffices hAdy : ∀ ady, Jady.1 (ady, ()) ml2 from
          ⟨fun _ => hAdy _, fun _ => hAdy _⟩
        intro ady; apply hJady; dsimp only
        intro Jadz ⟨hJadz, _⟩; suffices hAdz : ∀ adz, Jadz.1 (adz, ()) ml2 from
          ⟨fun _ => hAdz _, fun _ => hAdz _⟩
        intro adz; apply hJadz; dsimp only
        apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
        apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
        intro Jg ⟨hJg, _⟩
        suffices hGg : ∀ a1 b1 c1 : BitVec 64, Jg.1 (a1, b1, c1, ()) ml2 by
          apply st_wp_cmp_jnz
          · intro hcG1
            have hgNe0 : BitVec.ofNat 64 (vkPolyGcdNat adx.toNat
                (BitVec.ofNat 64 (vkPolyGcdNat ady.toNat adz.toNat)).toNat) ≠ 0#64 := by
              have h1 := vkPoly_ugt_true hcG1
              rw [show (1 : BitVec 64).toNat = 1 from rfl] at h1
              intro h0; rw [h0] at h1; exact Nat.not_lt_zero _ h1
            apply st_udiv_vv hgNe0; dsimp only; apply st_udiv_vv hgNe0; dsimp only
            apply st_udiv_vv hgNe0; dsimp only; exact hGg _ _ _
          · intro _; exact hGg _ _ _
        intro a1 b1 c1; apply hJg; dsimp only
        intro Jm1 ⟨hJm1, _⟩; suffices hM1 : ∀ m1, Jm1.1 (m1, ()) ml2 from
          ⟨fun _ => hM1 _, fun _ => hM1 _⟩
        intro m1; apply hJm1; dsimp only
        intro Jm2 ⟨hJm2, _⟩; suffices hM2 : ∀ m2, Jm2.1 (m2, ()) ml2 from
          ⟨fun _ => hM2 _, fun _ => hM2 _⟩
        intro mx; apply hJm2; dsimp only
        intro Jsc ⟨hJsc, _⟩
        suffices hSc : ∀ a2 b2 c2 : BitVec 64, Jsc.1 (a2, b2, c2, ()) ml2 by
          apply st_wp_cmp_jnz
          · intro hcMx0
            have hMxNe0 : mx ≠ 0#64 := by
              have h1 := vkPoly_ugt_true hcMx0; intro h0; rw [h0] at h1; cases h1
            apply st_wp_cmp_jnz
            · intro _; apply st_udiv_iv hMxNe0; dsimp only; apply st_mul_vv; dsimp only
              apply st_mul_vv; dsimp only; apply st_mul_vv; dsimp only; exact hSc _ _ _
            · intro _; exact hSc _ _ _
          · intro _; exact hSc _ _ _
        intro a2 b2 c2; apply hJsc; dsimp only
        intro Jsx ⟨hJsx, _⟩; suffices hSx : ∀ sdx, Jsx.1 (sdx, ()) ml2 from
          ⟨fun _ => hSx _, fun _ => hSx _⟩
        intro sdx; apply hJsx; dsimp only
        intro Jsy ⟨hJsy, _⟩; suffices hSy : ∀ sdy, Jsy.1 (sdy, ()) ml2 from
          ⟨fun _ => hSy _, fun _ => hSy _⟩
        intro sdy; apply hJsy; dsimp only
        intro Jsz ⟨hJsz, _⟩; suffices hSz : ∀ sdz, Jsz.1 (sdz, ()) ml2 from
          ⟨fun _ => hSz _, fun _ => hSz _⟩
        intro sdz; apply hJsz; dsimp only
        -- Split next edge slot `VkPolyStepEdgeSlot (ePtr + 64 * ne)` and write 10 fields
        let newEd : VkPolyStepEdgeModel :=
          ⟨ne.toNat, vsN, veN, sdx.toInt, sdy.toInt, sdz.toInt, 1000000, 1, 0, 0⟩
        have hRemEq : eCap - es.length = (eCap - es.length - 1) + 1 := by omega
        have hSlotsSp : VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length))
            (eCap - es.length) =
            (VkPolyStepEdgeSlot (ePtr + BitVec.ofNat 64 (64 * es.length)) ⋆
             VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length) + 64#64)
               (eCap - es.length - 1)) := by
          rw [hRemEq]; rfl
        have hmSlot : (VkPolyStepEdgeSlot (ePtr + BitVec.ofNat 64 (64 * es.length)) ⋆
            ((VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * es.length) + 64#64)
               (eCap - es.length - 1) ⋆ array64 vPtr vWs1 ⋆
               VkPolyStepEdgeArrayAt ePtr es ⋆ array64 mPtr heMap) ⋆ Eq mStat)) ml2 := by
          have h := hm2; rw [hSlotsSp] at h; fperm h
        have ⟨st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, hmEd, hRd⟩ := st_edge_store10
          (e := newEd) (by dsimp only [newEd]; omega) (by dsimp only [newEd]; omega)
          (by dsimp only [newEd]; omega) (vkPoly_bv64_toInt_inRange sdx)
          (vkPoly_bv64_toInt_inRange sdy) (vkPoly_bv64_toInt_inRange sdz)
          (by dsimp only [newEd]; decide) (by dsimp only [newEd]; decide)
          (by dsimp only [newEd]; decide) (by dsimp only [newEd]; decide) hmSlot
        have hEB : ePtr + ne * 64 = ePtr + BitVec.ofNat 64 (64 * es.length) := by
          rw [st_mul_stride, hEsL]; rfl
        have hNeBv : BitVec.ofNat 64 newEd.geomEdgeId = ne := by
          dsimp only [newEd]; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hSdxBv : BitVec.ofInt 64 newEd.dirXUm = sdx := BitVec.ofInt_toInt
        have hSdyBv : BitVec.ofInt 64 newEd.dirYUm = sdy := BitVec.ofInt_toInt
        have hSdzBv : BitVec.ofInt 64 newEd.dirZUm = sdz := BitVec.ofInt_toInt
        have hVsTr : (BitVec.ofNat 64 vsN).setWidth 32 = BitVec.ofNat 32 newEd.vStart :=
          st_trunc_ofNat (by omega)
        have hVeTr : (BitVec.ofNat 64 veN).setWidth 32 = BitVec.ofNat 32 newEd.vEnd :=
          st_trunc_ofNat (by omega)
        have ⟨lE1, lE2, lE3, lE4, lE5, lE6, lE7, lE8, lE9⟩ := hRd _ _ leP
        have h1000 : BitVec.ofNat 64 newEd.lenUm = 1000000 := rfl
        have hCk1 : BitVec.ofNat 32 newEd.curveKind = 1 := rfl
        have hFl0 : BitVec.ofNat 32 newEd.flags = 0 := rfl
        have hPd0 : BitVec.ofNat 64 newEd.pad = 0 := rfl
        simp only [← hEB, hNeBv, ← hVsTr, ← hVeTr, hSdxBv, hSdyBv, hSdzBv, h1000, hCk1, hFl0,
          hPd0] at st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 hmEd lE1 lE2 lE3 lE4 lE5 lE6 lE7 lE8 lE9
        -- Step the 10 edge field stores
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hm2 leP)
        apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply vkPoly_wp_store64 st1
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE1; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_trunc64_32; dsimp only; apply st_add_vi; dsimp only
        apply st_wp_store32 st2
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE2; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_trunc64_32; dsimp only; apply st_add_vi; dsimp only
        apply st_wp_store32 st3
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE3; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 st4
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE4; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 st5
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE5; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 st6
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE6; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 st7
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE7; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply st_wp_store32 st8
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE8; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply st_wp_store32 st9
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 lE9; apply st_mul_vi; dsimp only
        apply st_add_vv; dsimp only; apply st_add_vi; dsimp only; apply vkPoly_wp_store64 st10
        have hmEdArr := st_ve_edge_merge hEB hmEd
        -- Store `he_edge_map[i] = ne` and `he_edge_map[tw] = ne`
        let twN := (sh.hes[i.toNat]'(by omega)).twin
        have ⟨hSm1, hmM1⟩ := vkPoly_stFlat i ne (by omega) hmEdArr
        have ⟨hSm2, hmM2⟩ := vkPoly_stFlat (BitVec.ofNat 64 twN) ne
          (by rw [List.length_set, vkPoly_bv64_ofNat_toNat (by omega)]; omega) hmM1
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmEdArr lmP)
        apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply vkPoly_wp_store64 hSm1
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmM1 lmP)
        apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply vkPoly_wp_store64 hSm2
        apply st_add_vi; dsimp only
        have hIncNe := vkPoly_bv64_add1_toNat (x := ne) (by omega)
        have hTwNToNat : (BitVec.ofNat 64 twN).toNat = twN := vkPoly_bv64_ofNat_toNat (by omega)
        let heMap' := (heMap.set i.toNat ne).set twN ne
        rw [hTwNToNat] at hmM2
        refine hStepE (ne + 1) (es ++ [newEd]) heMap' _ (by omega)
          (by rw [List.length_append, List.length_singleton, hEsL, hIncNe])
          (by simp [heMap', hMapL]) (fun e he => ?_)
          (st_ve_heMap_step (by omega) hMapL hEsL (by omega) (by omega) hiLtTw rfl rfl
            hTwBack0 hTwV00 hTwV10 (fun h hh => (hHAll h hh).2.2.2.2.2.2.2.2.2.2.1) hMapOk)
          (by fperm hmM2)
        simp only [List.length_append, List.length_singleton] at he
        by_cases hlt : e < es.length
        · rw [List.getElem_append_left hlt]; exact hEsOk e hlt
        · have heq : e = es.length := by omega
          subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton, newEd]
          exact ⟨hEsL.symm, hVsLt, hVeLt, hVsNeVe, by decide, trivial⟩
      · intro hcNotLt
        have hTwLe : (sh.hes[i.toNat]'(by omega)).twin ≤ i.toNat := by
          have := vkPoly_ult_false hcNotLt
          rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
        exact hStepE ne es heMap ml2 hneLe hEsL hMapL hEsOk (fun h hh hCov =>
          hMapOk h hh (st_ve_heMap_skip (by omega) (by omega)
            (fun h' hh' => (hHAll h' hh').2.2.2.2.2.2.2.2.2.2.1) hh hCov)) hm2
    intro ne' es' heMap' ml' hne' hEsL' hMapL' hEsOk' hMapOk' hm'
    exact hJne _ ml' (by
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      have hInc := vkPoly_bv64_add1_toNat (x := i) (by omega)
      exact ihE (i + 1, ne', ()) ml' (st_inc_dec hi2Lt (by omega))
        ⟨st_inc_le hi2Lt (by omega), hne', es', heMap', hEsL', hMapL', hEsOk',
         fun h hh hCov => hMapOk' h hh (by rw [hInc] at hCov; exact hCov), hm'⟩)
  -- Loop 2 finished: check `ne != ne_exp`, return `BREP_OK`
  intro hcEGe; dsimp only [Arg.val] at hcEGe
  have hi2Eq : i.toNat = sh.hdr.nHes := by
    have := vkPoly_ult_false hcEGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  apply st_wp_cmp_vv_jnz
  · intro _
    exact hQ 6#64 ml2 (Or.inr (Or.inr rfl)) (fun h => by cases h)
      (fun _ => hPackErr vWs1 heMap es ml2 hvL1 hMapL (by omega) hm2)
  intro hcNeEq
  have hNeEq : ne.toNat = sh.hdr.nHes / 2 := by
    have h := vkPoly_ne_false hcNeEq
    have h2 := congrArg BitVec.toNat h; rw [hNeExpN] at h2; exact h2
  refine hQ 1#64 ml2 (Or.inl rfl) (fun _ => ?_) (fun h => absurd rfl h)
  let verts : List VkPolyStepVertModel := (List.range sh.hdr.nVerts).map (fun j =>
    ⟨(vWs1.getD (4 * j) 0#64).toNat, (vWs1.getD (4 * j + 1) 0#64).toInt,
     (vWs1.getD (4 * j + 2) 0#64).toInt, (vWs1.getD (4 * j + 3) 0#64).toInt⟩)
  refine ⟨verts, es, heMap, by simp [verts], by omega, fun j hj => ?_, fun e he => ?_,
    fun h hh => hMapOk h hh (Or.inl (by omega)),
    st_ve_pack_ok hvC heC hhC hlC hfC hmC hNvCap (by omega) hvL1 hhL0 hlL0 hMapL hStat hm2⟩
  · simp only [verts, List.length_map, List.length_range] at hj
    simp only [verts, List.getElem_map, List.getElem_range]; exact hVId1 j (by omega)
  · have h := hEsOk e he; simp only [verts, List.length_map, List.length_range]; exact h

#assert_std3 brep_vk_step_pack_ve_wp

/-! ## 4. `42`: `brep_vk_step_pack_hl_wp` -/

private def stHeStartV (edges : List VkPolyStepEdgeModel) (hWs : List (BitVec 32))
    (idx : Nat) : Nat :=
  let e := edges.getD (hWs.getD (4 * idx) 0#32).toNat default
  if (hWs.getD (4 * idx + 1) 0#32).toNat ≠ 0 then e.vStart else e.vEnd

private def stHeEndV (edges : List VkPolyStepEdgeModel) (hWs : List (BitVec 32))
    (idx : Nat) : Nat :=
  let e := edges.getD (hWs.getD (4 * idx) 0#32).toNat default
  if (hWs.getD (4 * idx + 1) 0#32).toNat ≠ 0 then e.vEnd else e.vStart

private theorem st_he_set4_eq (hWs : List (BitVec 32)) {idx : Nat} (hi : 4 * idx + 3 < hWs.length)
    (w0 w1 w2 w3 : BitVec 32) :
    let hWs' := (((hWs.set (4 * idx) w0).set (4 * idx + 1) w1).set (4 * idx + 2) w2).set
      (4 * idx + 3) w3
    hWs'.getD (4 * idx) 0#32 = w0 ∧ hWs'.getD (4 * idx + 1) 0#32 = w1 ∧
    hWs'.getD (4 * idx + 2) 0#32 = w2 ∧ hWs'.getD (4 * idx + 3) 0#32 = w3 ∧
    (∀ j, j ≠ idx →
      hWs'.getD (4 * j) 0#32 = hWs.getD (4 * j) 0#32 ∧
      hWs'.getD (4 * j + 1) 0#32 = hWs.getD (4 * j + 1) 0#32 ∧
      hWs'.getD (4 * j + 2) 0#32 = hWs.getD (4 * j + 2) 0#32 ∧
      hWs'.getD (4 * j + 3) 0#32 = hWs.getD (4 * j + 3) 0#32) := by
  intro hWs'
  have hS0 : hWs'.getD (4 * idx) 0#32 = w0 := by
    dsimp only [hWs']
    rw [st_bv32_getD_set_ne _ (by omega), st_bv32_getD_set_ne _ (by omega),
      st_bv32_getD_set_ne _ (by omega), st_bv32_getD_set_self _ (by omega)]
  have hS1 : hWs'.getD (4 * idx + 1) 0#32 = w1 := by
    dsimp only [hWs']
    rw [st_bv32_getD_set_ne _ (by omega), st_bv32_getD_set_ne _ (by omega),
      st_bv32_getD_set_self _ (by simp; omega)]
  have hS2 : hWs'.getD (4 * idx + 2) 0#32 = w2 := by
    dsimp only [hWs']
    rw [st_bv32_getD_set_ne _ (by omega), st_bv32_getD_set_self _ (by simp; omega)]
  have hS3 : hWs'.getD (4 * idx + 3) 0#32 = w3 := by
    dsimp only [hWs']; rw [st_bv32_getD_set_self _ (by simp; omega)]
  refine ⟨hS0, hS1, hS2, hS3, fun j hne => ?_⟩
  dsimp only [hWs']
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [st_bv32_getD_set_ne _ (by omega), st_bv32_getD_set_ne _ (by omega),
      st_bv32_getD_set_ne _ (by omega), st_bv32_getD_set_ne _ (by omega)]

private theorem st_hl_unpack {hdrPtr bufsPtr sbufsPtr : BitVec 64}
    {sh : VkPolyShellModel} {caps : VkPolyCaps} {vCap eCap hCap lCap fCap mCap : Nat}
    {verts : List VkPolyStepVertModel} {edges : List VkPolyStepEdgeModel}
    {heMap : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges heMap ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) :
    ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64) (vWs : List (BitVec 64))
      (hWs lWs : List (BitVec 32)) (mStat : Mem 64),
      vCap < 2 ^ 55 ∧ eCap < 2 ^ 55 ∧ hCap < 2 ^ 55 ∧
      lCap < 2 ^ 55 ∧ fCap < 2 ^ 55 ∧ mCap < 2 ^ 55 ∧
      verts.length ≤ vCap ∧ edges.length ≤ eCap ∧
      vWs.length = 4 * vCap ∧ hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
      heMap.length = mCap ∧
      verts = (List.range verts.length).map (fun i =>
        ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
         (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩) ∧
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap ⋆ R) mStat ∧
      (array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆ Eq mStat) m ∧
      loadVal mStat i64 (sbufsPtr + 32#64) = some hPtr ∧
      loadVal mStat i64 (sbufsPtr + 48#64) = some lPtr ∧
      loadVal mStat i64 (sbufsPtr + 80#64) = some mPtr ∧
      (∀ (idx : Nat) (_ : idx < heMap.length),
        loadVal mStat i64 (mPtr + BitVec.ofNat 64 (8 * idx)) = some (heMap.getD idx 0#64)) ∧
      VkPolyShellRoAt hdrPtr bufsPtr sh caps mStat := by
  obtain ⟨mS, mR, hu, hdj, ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
    hvC, heC, hhC, hlC, hfC, hmC, hVL, hEL, hvL, hhL, hlL, hmL, hVEq, hmS⟩, hR⟩ := sep_iff.mp hm
  let sb := array64 sbufsPtr
    [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
    , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
    , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ]
  have hFlat : ((array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs) ⋆
      (sb ⋆ array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap ⋆ R)) m := by
    have h := sep_iff.mpr ⟨mS, mR, hu, hdj, hmS, hR⟩; fperm h
  obtain ⟨mDyn, mStat, huSt, hdjSt, hmDyn, hStat⟩ := sep_iff.mp hFlat
  have hmSt : (array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆ Eq mStat) m := by
    have h := sep_iff.mpr ⟨mDyn, mStat, huSt, hdjSt, hmDyn, rfl⟩; fperm h
  have hStatSb : (sb ⋆ (array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
      VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap ⋆ R)) mStat := by fperm hStat
  have hStatMap : (array64 mPtr heMap ⋆ (sb ⋆ array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
      VkPolyStepFaceSlots fPtr fCap ⋆ R)) mStat := by fperm hStat
  have hShStat : VkPolyShellRoAt hdrPtr bufsPtr sh caps mStat := by
    have hR' : ((sb ⋆ array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
        VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
        VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap) ⋆ R) mStat := by fperm hStat
    obtain ⟨ma, mb, hua, hdja, _, hmb⟩ := sep_iff.mp hR'
    exact vkPoly_shellRo_frame (sep_iff.mpr ⟨ma, mb, hua, hdja, rfl, rfl⟩) (hRoR mb hmb)
  refine ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs, mStat,
    hvC, heC, hhC, hlC, hfC, hmC, hVL, hEL, hvL, hhL, hlL, hmL, hVEq, hStat, hmSt,
    vkPoly_load_arr_idx 4 (by simp) hStatSb, vkPoly_load_arr_idx 6 (by simp) hStatSb,
    vkPoly_load_arr_idx 10 (by simp) hStatSb, fun idx hi => ?_, hShStat⟩
  have h0 := vkPoly_array64_load hStatMap hi
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem st_hl_pack_ve {sbufsPtr vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64}
    {vCap eCap hCap lCap fCap mCap : Nat}
    {verts : List VkPolyStepVertModel} {edges : List VkPolyStepEdgeModel}
    {vWs heMap : List (BitVec 64)} {hWs lWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {mStat ml : Mem 64}
    (hvC : vCap < 2 ^ 55) (heC : eCap < 2 ^ 55) (hhC : hCap < 2 ^ 55)
    (hlC : lCap < 2 ^ 55) (hfC : fCap < 2 ^ 55) (hmC : mCap < 2 ^ 55)
    (hVL : verts.length ≤ vCap) (hEL : edges.length ≤ eCap)
    (hvL : vWs.length = 4 * vCap) (hhL : hWs.length = 4 * hCap)
    (hlL : lWs.length = 4 * lCap) (hmL : heMap.length = mCap)
    (hVEq : verts = (List.range verts.length).map (fun i =>
      ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
       (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩))
    (hStat : (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap ⋆ R) mStat)
    (hm : (array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆ Eq mStat) ml) :
    (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges heMap ⋆ R) ml := by
  have hA := vkPoly_sep_eq_weaken hStat (by fperm hm :
    ((array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs) ⋆ Eq mStat) ml)
  have hSp : ((array64 sbufsPtr
      [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
      , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
      , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
     array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
     VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
     array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
     VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap) ⋆ R) ml := by fperm hA
  obtain ⟨mS, mR, hu, hdj, hS, hR⟩ := sep_iff.mp hSp
  exact sep_iff.mpr ⟨mS, mR, hu, hdj,
    ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
      hvC, heC, hhC, hlC, hfC, hmC, hVL, hEL, hvL, hhL, hlL, hmL, hVEq, hS⟩, hR⟩

private theorem st_hl_pack_ok {sbufsPtr vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64}
    {vCap eCap hCap lCap fCap mCap nh nl : Nat}
    {verts : List VkPolyStepVertModel} {edges : List VkPolyStepEdgeModel}
    {vWs heMap : List (BitVec 64)} {hWs lWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {mStat ml : Mem 64}
    (hvC : vCap < 2 ^ 55) (heC : eCap < 2 ^ 55) (hhC : hCap < 2 ^ 55)
    (hlC : lCap < 2 ^ 55) (hfC : fCap < 2 ^ 55) (hmC : mCap < 2 ^ 55)
    (hVL : verts.length ≤ vCap) (hEL : edges.length ≤ eCap)
    (hNhCap : nh ≤ hCap) (hNlCap : nl ≤ lCap)
    (hvL : vWs.length = 4 * vCap) (hhL : hWs.length = 4 * hCap)
    (hlL : lWs.length = 4 * lCap) (hmL : heMap.length = mCap)
    (hVEq : verts = (List.range verts.length).map (fun i =>
      ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
       (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩))
    (hStat : (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       VkPolyStepFaceSlots fPtr fCap ⋆ array64 mPtr heMap ⋆ R) mStat)
    (hm : (array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆ Eq mStat) ml) :
    let hes : List VkPolyStepHeModel := (List.range nh).map (fun i =>
      ⟨(hWs.getD (4 * i) 0#32).toNat, (hWs.getD (4 * i + 1) 0#32).toNat,
       (hWs.getD (4 * i + 2) 0#32).toNat, (hWs.getD (4 * i + 3) 0#32).toNat⟩)
    let loops : List VkPolyStepLoopModel := (List.range nl).map (fun i =>
      ⟨(lWs.getD (4 * i) 0#32).toNat, (lWs.getD (4 * i + 1) 0#32).toNat,
       (lWs.getD (4 * i + 2) 0#32).toNat, (lWs.getD (4 * i + 3) 0#32).toNat⟩)
    (VkPolyStepHlAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges hes loops ⋆ R) ml := by
  intro hes loops
  have hA := vkPoly_sep_eq_weaken hStat (by fperm hm :
    ((array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs) ⋆ Eq mStat) ml)
  have hSp : (array64 mPtr heMap ⋆
      ((array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
         VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
         array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyStepFaceSlots fPtr fCap) ⋆ R)) ml := by fperm hA
  obtain ⟨mM, mRest, huM, hdjM, hM, hRest⟩ := sep_iff.mp hSp
  have hAll : (VkPolyWordsBuf mPtr mCap ⋆
      ((array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
         VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
         array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyStepFaceSlots fPtr fCap) ⋆ R)) ml :=
    sep_iff.mpr ⟨mM, mRest, huM, hdjM, ⟨heMap, hmL, hM⟩, hRest⟩
  have hSp2 : ((array64 sbufsPtr
      [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
      , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
      , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
     array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
     VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
     array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
     VkPolyStepFaceSlots fPtr fCap ⋆ VkPolyWordsBuf mPtr mCap) ⋆ R) ml := by fperm hAll
  obtain ⟨mS, mR, hu, hdj, hS, hR⟩ := sep_iff.mp hSp2
  exact sep_iff.mpr ⟨mS, mR, hu, hdj,
    ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
      hvC, heC, hhC, hlC, hfC, hmC, hVL, hEL, by simp [hes]; omega, by simp [loops]; omega,
      hvL, hhL, hlL, hVEq, by simp [hes], by simp [loops], hS⟩, hR⟩

public theorem brep_vk_step_pack_hl_wp (Γ : Env) :
    ∀ xs m Q X, brepVkStepPackHlSpec xs m Q X →
      Func.wp Γ brep_vk_step_pack_hl.body xs m Q X := by
  dsimp only [brep_vk_step_pack_hl]
  rintro ⟨hdrPtr, bufsPtr, sbufsPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, vCap, eCap, hCap, lCap, fCap, mCap, verts, edges, heMap, R,
     hWf, hNhEven, hVLenE, hELenE, hNhCap, hNlCap, hNmCap, hHeMapOk, hm0, hRoR, hQ⟩
  have ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs0, hWs0, lWs0, mStat,
    hvC, heC, hhC, hlC, hfC, hmC, hVLCap, hELCap, hvL0, hhL0, hlL0, hmL0, hVEq0,
    hStat, hmSt0, lhP, llP, lmP, hLdMap, hShStat⟩ := st_hl_unpack hm0 hRoR
  have hWfSave := hWf
  rcases hWf with ⟨_, _, hFLen, hLLen, hHLen, _, _, _, _, _, hNfMax, hNlGe1, hNlMax, hNhGe1,
    hNhMax, _, _, _, _, _, _, _, _, hLAll, hHAll, _, _⟩
  unfold vkPolyMaxCount at hNfMax hNlMax
  unfold vkPolyMaxHes at hNhMax
  rcases hShStat with ⟨_, _, _, slPtr, shPtr, hHdrRo, _, _, _, _, _,
    _, _, _, _, _, _, lslP, _, lshP, _, _, _, _, _, _, _, _, _, hSLRo, hSHRo⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, _, _, _, _, _, lNlH, lNhH, _, _, _⟩
  have hPackFail : ∀ hWs lWs ml, hWs.length = 4 * hCap → lWs.length = 4 * lCap →
      (array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆ Eq mStat) ml →
      Q (6#64, ()) ml := fun hWs lWs ml h1 h2 hml =>
    hQ 6#64 ml (Or.inr rfl) (fun h => by cases h) (fun _ =>
      ⟨heMap, st_hl_pack_ve hvC heC hhC hlC hfC hmC hVLCap hELCap hvL0 h1 h2 hmL0 hVEq0 hStat hml⟩)
  dsimp only [Func.wp, brep_vk_step_pack_hl_body]
  apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lNlH)
  apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lNhH)
  -- Outer loop `while (l < nl)`
  floop_inv (inv := fun (heCur, l, ()) ml =>
      l.toNat ≤ sh.hdr.nLoops ∧ heCur.toNat = stSumLoopHes sh.loops l.toNat ∧
      ∃ (hWs lWs : List (BitVec 32)), hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
        (∀ h, h < heCur.toNat →
          (hWs.getD (4 * h) 0#32).toNat < edges.length ∧
          (hWs.getD (4 * h + 1) 0#32).toNat ≤ 1 ∧
          (hWs.getD (4 * h + 2) 0#32).toNat < sh.hdr.nLoops) ∧
        (∀ lp, lp < l.toNat →
          let hs := (lWs.getD (4 * lp) 0#32).toNat
          let hc := (lWs.getD (4 * lp + 1) 0#32).toNat
          let iso := (lWs.getD (4 * lp + 2) 0#32).toNat
          let fid := (lWs.getD (4 * lp + 3) 0#32).toNat
          2 ≤ hc ∧ hs ≤ heCur.toNat ∧ hc ≤ heCur.toNat - hs ∧
          iso ≤ 1 ∧ fid < sh.hdr.nFaces ∧
          ∀ j, j < hc →
            stHeEndV edges hWs (hs + j) =
              stHeStartV edges hWs (hs + (if j + 1 < hc then j + 1 else 0))) ∧
        (array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆ Eq mStat) ml)
    (μ := fun (_, l, ()) => sh.hdr.nLoops - l.toNat)
  · fjump
    exact ⟨Nat.zero_le _, rfl, hWs0, lWs0, hhL0, hlL0,
      fun _ h => False.elim (Nat.not_lt_zero _ h),
      fun _ h => False.elim (Nat.not_lt_zero _ h), hmSt0⟩
  rename_i mlL ihL hlLe hHeSum hWsL lWsL hhLL hlLL hHOkL hLOkL hmL
  constructor
  · intro hcLLt; dsimp only [Arg.val] at hcLLt
    have hlLt : l.toNat < sh.hdr.nLoops := by
      have := vkPoly_ult_true hcLLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have ⟨_, _, _, _, lfid, lfh, lhc, lish⟩ := hSLRo l.toNat (by omega)
    have ⟨hLpFid, hLpGe2, hLpFst, hLpCnt, hLpHole, _, _⟩ := hLAll l.toNat (by omega)
    let hcN := (sh.loops[l.toNat]'(by omega)).nHes
    let fstH := (sh.loops[l.toNat]'(by omega)).firstHe
    have hFstLt : fstH < sh.hes.length := by dsimp only [fstH]; omega
    have hSumNext : heCur.toNat + hcN ≤ sh.hdr.nHes := by
      have h1 := st_sum_loop_hes_le_nh hWfSave (l.toNat + 1) (by omega)
      rw [st_sum_loop_hes_succ sh.loops (by omega)] at h1; omega
    have hLB := st_mul_stride slPtr l 32
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmL lslP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmL (by rw [hLB]; exact lhc))
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmL lslP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmL (by rw [hLB]; exact lfh))
    -- Inner loop `while (k < hc)`
    floop_inv (inv := fun (hcCur, curH, k, ()) mlK =>
        k.toNat ≤ hcN ∧ hcCur.toNat = heCur.toNat + k.toNat ∧ curH.toNat < sh.hdr.nHes ∧
        (k.toNat = 0 → curH.toNat = fstH) ∧
        ∃ hWsK : List (BitVec 32), hWsK.length = 4 * hCap ∧
          (∀ h, h < heCur.toNat →
            hWsK.getD (4 * h) 0#32 = hWsL.getD (4 * h) 0#32 ∧
            hWsK.getD (4 * h + 1) 0#32 = hWsL.getD (4 * h + 1) 0#32 ∧
            hWsK.getD (4 * h + 2) 0#32 = hWsL.getD (4 * h + 2) 0#32 ∧
            hWsK.getD (4 * h + 3) 0#32 = hWsL.getD (4 * h + 3) 0#32) ∧
          (∀ h, h < hcCur.toNat →
            (hWsK.getD (4 * h) 0#32).toNat < edges.length ∧
            (hWsK.getD (4 * h + 1) 0#32).toNat ≤ 1 ∧
            (hWsK.getD (4 * h + 2) 0#32).toNat < sh.hdr.nLoops) ∧
          (0 < k.toNat → stHeStartV edges hWsK heCur.toNat = (sh.hes[fstH]'hFstLt).v0) ∧
          (0 < k.toNat →
            stHeEndV edges hWsK (heCur.toNat + k.toNat - 1) =
              (sh.hes.getD curH.toNat default).v0) ∧
          (∀ j, j + 1 < k.toNat →
            stHeEndV edges hWsK (heCur.toNat + j) = stHeStartV edges hWsK (heCur.toNat + j + 1)) ∧
          (array (t := i32) hPtr hWsK ⋆ array (t := i32) lPtr lWsL ⋆ Eq mStat) mlK)
      (μ := fun (_, _, k, ()) => hcN - k.toNat)
    · fjump
      have hFstToNat : (BitVec.ofNat 64 fstH).toNat = fstH := vkPoly_bv64_ofNat_toNat (by omega)
      exact ⟨Nat.zero_le _, by show heCur.toNat = heCur.toNat + 0; omega,
        by rw [hFstToNat]; omega, fun _ => hFstToNat, hWsL, hhLL,
        fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, hHOkL,
        fun h => False.elim (by change 0 < 0 at h; omega),
        fun h => False.elim (by change 0 < 0 at h; omega),
        fun _ h => False.elim (by change _ + 1 < 0 at h; omega), hmL⟩
    rename_i mlK ihK hkLe hHcCur hCurLt hK0 hWsK hhLK hPresK hHOkK hFirstK hLastK hChainK hmK
    constructor
    · intro hcKLt; dsimp only [Arg.val] at hcKLt
      have hkLt : k.toNat < hcN := by
        have := vkPoly_ult_true hcKLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
      have ⟨_, _, _, _, _, _, _, _, ltw, lnx, _, llid⟩ := hSHRo curH.toNat (by omega)
      have ⟨_, _, _, _, _, _, hNxLt, _, _, _, _, _, _, _, _, hNxV0, _⟩ :=
        hHAll curH.toNat (by omega)
      intro Jpre ⟨hJpre, _⟩
      suffices hPreOk : Jpre.1 () mlK by
        apply st_wp_cmp_jnz
        · intro _
          apply st_wp_cmp_vv_jnz
          · intro _; exact hPackFail hWsK lWsL mlK hhLK hlLL hmK
          · intro _; exact hPreOk
        · intro _; exact hPreOk
      apply hJpre; dsimp only
      have hHB := st_mul_stride shPtr curH 48
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lshP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmK (by rw [hHB]; exact llid))
      apply st_wp_cmp_vv_jnz
      · intro _; exact hPackFail hWsK lWsL mlK hhLK hlLL hmK
      intro _
      intro Jsn ⟨hJsn, _⟩
      suffices hSnK : ∀ sn : BitVec 32,
          (sn.toNat = if curH.toNat < (sh.hes[curH.toNat]'(by omega)).twin then 1 else 0) →
          Jsn.1 (sn, ()) mlK by
        apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lshP)
        apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hmK (by rw [hHB]; exact ltw))
        apply st_wp_cmp_vv_jnz
        · intro hcTwLt
          have hlt : curH.toNat < (sh.hes[curH.toNat]'(by omega)).twin := by
            have := vkPoly_ult_true hcTwLt
            rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
          exact hSnK 1#32 (by simp [hlt])
        · intro hcTwGe
          have hge : ¬ curH.toNat < (sh.hes[curH.toNat]'(by omega)).twin := by
            have := vkPoly_ult_false hcTwGe
            rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
          exact hSnK 0#32 (by simp [hge])
      intro sn hSnEq; apply hJsn; dsimp only
      have ⟨hEidLt, hEdMatch⟩ := hHeMapOk curH.toNat (by omega)
      have hMapBv := heMap.getD curH.toNat 0#64
      have hEid32 : (heMap.getD curH.toNat 0#64).setWidth 32 =
          BitVec.ofNat 32 (heMap.getD curH.toNat 0#64).toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [st_trunc_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hL32 : l.setWidth 32 = BitVec.ofNat 32 l.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [st_trunc_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hMB := st_mul_stride mPtr curH 8
      have hmKH : (array (t := i32) hPtr hWsK ⋆
          (array (t := i32) lPtr lWsL ⋆ Eq mStat)) mlK := by fperm hmK
      have ⟨hSh0, hmK1⟩ := st_st32_0 hcCur ((heMap.getD curH.toNat 0#64).setWidth 32)
        (by omega) hmKH
      have ⟨hSh1, hmK2⟩ := st_st32_off hcCur 1 sn (by simp [hhLK]; omega) hmK1
      have ⟨hSh2, hmK3⟩ := st_st32_off hcCur 2 (l.setWidth 32) (by simp [hhLK]; omega) hmK2
      have ⟨hSh3, hmK4⟩ := st_st32_off hcCur 3 0#32 (by simp [hhLK]; omega) hmK3
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lhP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lmP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmK (by rw [hMB]; exact hLdMap curH.toNat (by omega)))
      apply st_trunc64_32; dsimp only; apply st_wp_store32 hSh0
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmK1 lhP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
      apply st_wp_store32 hSh1
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmK2 lhP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_trunc64_32; dsimp only
      apply st_add_vi; dsimp only; apply st_wp_store32 hSh2
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmK3 lhP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
      apply st_wp_store32 hSh3
      apply st_add_vi; dsimp only
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmK4 lshP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq2 hmK4 (by rw [hHB]; exact lnx))
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      let hWsK' := (((hWsK.set (4 * hcCur.toNat) ((heMap.getD curH.toNat 0#64).setWidth 32)).set
        (4 * hcCur.toNat + 1) sn).set (4 * hcCur.toNat + 2) (l.setWidth 32)).set
        (4 * hcCur.toNat + 3) 0#32
      have ⟨hW0, hW1, hW2, _, hWOth⟩ := st_he_set4_eq hWsK (idx := hcCur.toNat) (by omega)
        ((heMap.getD curH.toNat 0#64).setWidth 32) sn (l.setWidth 32) 0#32
      have hIncK := vkPoly_bv64_add1_toNat (x := k) (by omega)
      have hIncHc := vkPoly_bv64_add1_toNat (x := hcCur) (by omega)
      have hNxToNat : (BitVec.ofNat 64 (sh.hes[curH.toNat]'(by omega)).next).toNat =
          (sh.hes[curH.toNat]'(by omega)).next := vkPoly_bv64_ofNat_toNat (by omega)
      have hCurStartEnd : stHeStartV edges hWsK' hcCur.toNat =
            (sh.hes[curH.toNat]'(by omega)).v0 ∧
          stHeEndV edges hWsK' hcCur.toNat = (sh.hes[curH.toNat]'(by omega)).v1 := by
        dsimp only [stHeStartV, stHeEndV]
        rw [hW0, hW1, st_trunc_toNat (by omega), hSnEq]
        by_cases hlt : curH.toNat < (sh.hes[curH.toNat]'(by omega)).twin
        · simp only [hlt, ↓reduceIte] at hEdMatch ⊢
          exact ⟨hEdMatch.1, hEdMatch.2⟩
        · simp only [hlt, ↓reduceIte] at hEdMatch ⊢
          exact ⟨hEdMatch.2, hEdMatch.1⟩
      have hNxV0Eq : (sh.hes[(sh.hes[curH.toNat]'(by omega)).next]'(by omega)).v0 =
          (sh.hes[curH.toNat]'(by omega)).v1 := by
        have h1 := hNxV0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
        exact h1
      apply ihK (hcCur + 1, BitVec.ofNat 64 (sh.hes[curH.toNat]'(by omega)).next, k + 1, ()) _
        (st_inc_dec hkLt (by omega))
      dsimp only
      refine ⟨st_inc_le hkLt (by omega), by rw [hIncHc, hIncK]; omega, by rw [hNxToNat]; omega,
        fun h0 => by rw [hIncK] at h0; omega, hWsK', by simp [hWsK', hhLK],
        fun h hh => by
          have ⟨a0, a1, a2, a3⟩ := hWOth h (by omega)
          have ⟨b0, b1, b2, b3⟩ := hPresK h hh
          exact ⟨a0.trans b0, a1.trans b1, a2.trans b2, a3.trans b3⟩,
        fun h hh => by
          rw [hIncHc] at hh
          by_cases heq : h = hcCur.toNat
          · subst heq; rw [hW0, hW1, hW2, st_trunc_toNat (by omega), st_trunc_toNat (by omega),
              hSnEq]
            exact ⟨hEidLt, by split <;> omega, hlLt⟩
          · have ⟨a0, a1, a2, _⟩ := hWOth h heq
            rw [a0, a1, a2]; exact hHOkK h (by omega),
        fun _ => by
          by_cases hk0 : k.toNat = 0
          · have hCurEq : curH.toNat = fstH := hK0 hk0
            have hIdxEq : hcCur.toNat = heCur.toNat := by omega
            rw [← hIdxEq, hCurStartEnd.1]; simp only [hCurEq]
          · have ⟨a0, a1, _, _⟩ := hWOth heCur.toNat (by omega)
            dsimp only [stHeStartV]; rw [a0, a1]; exact hFirstK (by omega),
        fun _ => by
          have hIdxEq : heCur.toNat + (k + 1).toNat - 1 = hcCur.toNat := by omega
          rw [hIdxEq, hCurStartEnd.2, hNxToNat, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hNxV0Eq.symm,
        fun j hj => by
          rw [hIncK] at hj
          by_cases hlt : j + 1 < k.toNat
          · have ⟨a0, a1, _, _⟩ := hWOth (heCur.toNat + j) (by omega)
            have ⟨b0, b1, _, _⟩ := hWOth (heCur.toNat + j + 1) (by omega)
            dsimp only [stHeEndV, stHeStartV]; rw [a0, a1, b0, b1]; exact hChainK j hlt
          · have hjEq : heCur.toNat + j = heCur.toNat + k.toNat - 1 := by omega
            have hj1Eq : heCur.toNat + j + 1 = hcCur.toNat := by omega
            have ⟨a0, a1, _, _⟩ := hWOth (heCur.toNat + j) (by omega)
            rw [hj1Eq, hCurStartEnd.1]
            dsimp only [stHeEndV]; rw [a0, a1, hjEq]
            have hL := hLastK (by omega)
            rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
              Option.getD_some] at hL,
        by fperm hmK4⟩
    -- Inner loop finished: check `cur_h != fhe`, compute `iso`, store `sbufs->loops[l]`
    intro hcKGe; dsimp only [Arg.val] at hcKGe
    have hkEq : k.toNat = hcN := by
      have := vkPoly_ult_false hcKGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
    apply st_wp_cmp_vv_jnz
    · intro _; exact hPackFail hWsK lWsL mlK hhLK hlLL hmK
    intro hcCurEqFst
    have hCurEqFst : curH.toNat = fstH := by
      have h := vkPoly_ne_false hcCurEqFst
      have h2 := congrArg BitVec.toNat h; rw [vkPoly_bv64_ofNat_toNat (by omega)] at h2; exact h2
    intro Jiso ⟨hJiso, _⟩
    suffices hIso : ∀ iso : BitVec 32, iso.toNat ≤ 1 → Jiso.1 (iso, ()) mlK by
      apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK lslP)
      apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmK (by rw [hLB]; exact lish))
      apply st_wp_cmp_jnz
      · intro _; exact hIso 0#32 (by decide)
      · intro _; exact hIso 1#32 (by decide)
    intro iso hIsoLe1; apply hJiso; dsimp only
    have hmKL : (array (t := i32) lPtr lWsL ⋆
        (array (t := i32) hPtr hWsK ⋆ Eq mStat)) mlK := by fperm hmK
    have ⟨hSl0, hmL1⟩ := st_st32_0 l (heCur.setWidth 32) (by omega) hmKL
    have ⟨hSl1, hmL2⟩ := st_st32_off l 1 ((BitVec.ofNat 64 hcN).setWidth 32)
      (by simp [hlLL]; omega) hmL1
    have ⟨hSl2, hmL3⟩ := st_st32_off l 2 iso (by simp [hlLL]; omega) hmL2
    have ⟨hSl3, hmL4⟩ := st_st32_off l 3
      ((BitVec.ofNat 64 (sh.loops[l.toNat]'(by omega)).faceId).setWidth 32)
      (by simp [hlLL]; omega) hmL3
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmK llP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_trunc64_32; dsimp only
    apply st_wp_store32 hSl0
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmL1 llP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_trunc64_32; dsimp only
    apply st_add_vi; dsimp only; apply st_wp_store32 hSl1
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmL2 llP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only; apply st_add_vi; dsimp only
    apply st_wp_store32 hSl2
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmL3 llP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only
    apply st_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq2 hmL3 lslP)
    apply st_mul_vi; dsimp only; apply st_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq2 hmL3 (by rw [hLB]; exact lfid))
    apply st_trunc64_32; dsimp only; apply st_add_vi; dsimp only; apply st_wp_store32 hSl3
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    let lWsL' := (((lWsL.set (4 * l.toNat) (heCur.setWidth 32)).set
      (4 * l.toNat + 1) ((BitVec.ofNat 64 hcN).setWidth 32)).set
      (4 * l.toNat + 2) iso).set
      (4 * l.toNat + 3) ((BitVec.ofNat 64 (sh.loops[l.toNat]'(by omega)).faceId).setWidth 32)
    have ⟨hLw0, hLw1, hLw2, hLw3, hLwOth⟩ := st_he_set4_eq lWsL (idx := l.toNat) (by omega)
      (heCur.setWidth 32) ((BitVec.ofNat 64 hcN).setWidth 32) iso
      ((BitVec.ofNat 64 (sh.loops[l.toNat]'(by omega)).faceId).setWidth 32)
    have hIncL := vkPoly_bv64_add1_toNat (x := l) (by omega)
    apply ihL (hcCur, l + 1, ()) _ (st_inc_dec hlLt (by omega))
    dsimp only
    refine ⟨st_inc_le hlLt (by omega), by
        rw [hIncL, st_sum_loop_hes_succ sh.loops (by omega), ← hHeSum, hHcCur, hkEq],
      hWsK, lWsL', hhLK, by simp [lWsL', hlLL], hHOkK, fun lp hlp => ?_, by fperm hmL4⟩
    rw [hIncL] at hlp
    by_cases hEqLp : lp = l.toNat
    · subst hEqLp
      have hHc64 : (BitVec.ofNat 64 hcN).toNat = hcN := vkPoly_bv64_ofNat_toNat (by omega)
      have hFid64 : (BitVec.ofNat 64 (sh.loops[l.toNat]'(by omega)).faceId).toNat =
          (sh.loops[l.toNat]'(by omega)).faceId := vkPoly_bv64_ofNat_toNat (by omega)
      rw [hLw0, hLw1, hLw2, hLw3, st_trunc_toNat (x := heCur) (by omega),
        st_trunc_toNat (x := BitVec.ofNat 64 hcN) (by rw [hHc64]; omega),
        st_trunc_toNat (x := BitVec.ofNat 64 (sh.loops[l.toNat]'(by omega)).faceId)
          (by rw [hFid64]; omega), hHc64, hFid64]
      refine ⟨hLpGe2, by omega, by omega, hIsoLe1, hLpFid, fun j hj => ?_⟩
      by_cases hlt1 : j + 1 < hcN
      · simp only [hlt1, ↓reduceIte]; have := hChainK j (by omega)
        rwa [Nat.add_assoc] at this
      · simp only [hlt1, ↓reduceIte, Nat.add_zero]
        have hjLast : heCur.toNat + j = heCur.toNat + k.toNat - 1 := by omega
        rw [hjLast, hLastK (by omega), hFirstK (by omega), hCurEqFst,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hFstLt, Option.getD_some]
    · have ⟨a0, a1, a2, a3⟩ := hLwOth lp hEqLp
      rw [a0, a1, a2, a3]
      have ⟨g1, g2, g3, g4, g5, g6⟩ := hLOkL lp (by omega)
      refine ⟨g1, by omega, by omega, g4, g5, fun j hj => ?_⟩
      have hP0 := hPresK ((lWsL.getD (4 * lp) 0#32).toNat + j) (by omega)
      have hP1 := hPresK ((lWsL.getD (4 * lp) 0#32).toNat +
        if j + 1 < (lWsL.getD (4 * lp + 1) 0#32).toNat then j + 1 else 0)
        (by split <;> omega)
      dsimp only [stHeEndV, stHeStartV]; rw [hP0.1, hP0.2.1, hP1.1, hP1.2.1]; exact g6 j hj
  -- Outer loop finished: check `he_cur != nh`, pack `VkPolyStepHlAt`
  intro hcLGe; dsimp only [Arg.val] at hcLGe
  have hlEq : l.toNat = sh.hdr.nLoops := by
    have := vkPoly_ult_false hcLGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  apply st_wp_cmp_vv_jnz
  · intro _; exact hPackFail hWsL lWsL mlL hhLL hlLL hmL
  intro hcHeEq
  have hHeEq : heCur.toNat = sh.hdr.nHes := by
    have h := vkPoly_ne_false hcHeEq
    have h2 := congrArg BitVec.toNat h; rw [vkPoly_bv64_ofNat_toNat (by omega)] at h2; exact h2
  refine hQ 1#64 mlL (Or.inl rfl) (fun _ => ?_) (fun h => absurd rfl h)
  let hes : List VkPolyStepHeModel := (List.range sh.hdr.nHes).map (fun i =>
    ⟨(hWsL.getD (4 * i) 0#32).toNat, (hWsL.getD (4 * i + 1) 0#32).toNat,
     (hWsL.getD (4 * i + 2) 0#32).toNat, (hWsL.getD (4 * i + 3) 0#32).toNat⟩)
  let loops : List VkPolyStepLoopModel := (List.range sh.hdr.nLoops).map (fun i =>
    ⟨(lWsL.getD (4 * i) 0#32).toNat, (lWsL.getD (4 * i + 1) 0#32).toNat,
     (lWsL.getD (4 * i + 2) 0#32).toNat, (lWsL.getD (4 * i + 3) 0#32).toNat⟩)
  refine ⟨hes, loops, by simp [hes], by simp [loops], fun h hh => ?_, fun lp hlp => ?_,
    st_hl_pack_ok hvC heC hhC hlC hfC hmC hVLCap hELCap hNhCap hNlCap hvL0 hhLL hlLL hmL0 hVEq0
      hStat hmL⟩
  · simp only [hes, List.length_map, List.length_range] at hh
    simp only [hes, loops, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    exact hHOkL h (by omega)
  · simp only [loops, List.length_map, List.length_range] at hlp
    simp only [loops, List.getElem_map, List.getElem_range, hes, List.length_map, List.length_range]
    have ⟨g1, g2, g3, g4, g5, g6⟩ := hLOkL lp (by omega)
    refine ⟨g1, by omega, by omega, g4, g5, fun j hj => ?_⟩
    have hGetH : ∀ idx, idx < sh.hdr.nHes →
        hes.getD idx default =
          ⟨(hWsL.getD (4 * idx) 0#32).toNat, (hWsL.getD (4 * idx + 1) 0#32).toNat,
           (hWsL.getD (4 * idx + 2) 0#32).toNat, (hWsL.getD (4 * idx + 3) 0#32).toNat⟩ := by
      intro idx hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hes]; omega),
        Option.getD_some]; simp [hes]
    rw [hGetH _ (by omega), hGetH _ (by split <;> omega)]
    exact g6 j hj

#assert_std3 brep_vk_step_pack_hl_wp

end LeanQbe.T.Examples.BRep.Proofs
