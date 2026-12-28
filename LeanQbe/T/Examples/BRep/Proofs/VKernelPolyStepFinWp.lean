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
# FrameCalc V2.10 `StepExport v2` Faces & Top-Level Packer WP Proofs (`43`–`44`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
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

/-! ## 1. Stepping, Arithmetic, & Struct-Array Helpers -/

private theorem sf_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem sf_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem sf_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem sf_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem sf_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem sf_udiv_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.var a, Arg.var b, ())) k) m := ⟨hb, h⟩

private theorem sf_udiv_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hb : b ≠ 0#64) (h : wp Γ Q X (k (a / b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.udiv 64) (Arg.imm a, Arg.var b, ())) k) m := ⟨hb, h⟩

private theorem sf_shr_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a >>> (b.toNat % 64), ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.lshr i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem sf_trunc64_32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.setWidth 32, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.trunc 64 32) (Arg.var a, ())) k) m := h

private theorem sf_zext32_64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a.setWidth 64, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.zext 32 64) (Arg.var a, ())) k) m := h

private theorem sf_wp_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.imm b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem sf_wp_cmp_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = true → wp Γ Q X t m)
    (he : liftCmp (fun {_n} => op.evalBits) op.evalBool i64 a b = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64) (Arg.var a, Arg.var b, ()))
      (fun c => Expr.jnz (Arg.var c.fst) t e)) m := ⟨ht, he⟩

private theorem sf_wp_store32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {va : Arg Val i32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a va.val)) :
    wp Γ Q X (Expr.store (t := i32) va (Arg.var a) k) m := ⟨hok, hk⟩

private theorem sf_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (hl : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, hl, hk⟩

private theorem sf_mul_stride (base idx : BitVec 64) (s : BitVec 64) :
    base + idx * s = base + BitVec.ofNat 64 (s.toNat * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem sf_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem sf_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem sf_shr1_toNat (x : BitVec 64) :
    (x >>> ((1 : BitVec 64).toNat % 64)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight]; change x.toNat >>> 1 = x.toNat / 2
  rw [Nat.shiftRight_eq_div_pow]

private theorem sf_and1_eq0_even {x : BitVec 64} (h : (x &&& 1#64) = 0#64) :
    x.toNat % 2 = 0 := by
  have h0 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at h0; change x.toNat &&& 1 = 0 at h0
  rw [Nat.and_one_is_mod] at h0; exact h0

private theorem sf_trunc_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

private theorem sf_trunc_self {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    x.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem sf_toInt_eq_toNat {x : BitVec 64} (h : 0 ≤ x.toInt) :
    x.toInt = (x.toNat : Int) := by
  have h1 := BitVec.toInt_eq_toNat_cond (x := x)
  by_cases hlt : 2 * x.toNat < 2 ^ 64
  · simp only [hlt, ↓reduceIte] at h1; exact h1
  · simp only [hlt, ↓reduceIte] at h1; omega

private theorem sf_neg_toInt {x : BitVec 64} (hLo : -(2 ^ 62 : Int) ≤ x.toInt)
    (hHi : x.toInt ≤ 2 ^ 62) : ((0 : BitVec 64) - x).toInt = -x.toInt := by
  have h := BitVec.toInt_sub (x := (0 : BitVec 64)) (y := x)
  rw [show (0 : BitVec 64).toInt = 0 from rfl, Int.zero_sub,
    Int.bmod_eq_of_le (by omega) (by omega)] at h
  exact h

private theorem sf_abs_toNat {x : BitVec 64} {B : Nat} (hB : B < 2 ^ 62)
    (hLo : -(B : Int) ≤ x.toInt) (hHi : x.toInt ≤ B) :
    let ax : BitVec 64 := if x.slt 0#64 then (0 : BitVec 64) - x else x
    ax.toNat = x.toInt.natAbs ∧ ax.toNat ≤ B := by
  by_cases hneg : x.slt 0#64 = true
  · have hlt : x.toInt < 0 := by simpa [BitVec.slt_iff_toInt_lt] using hneg
    simp only [hneg, ↓reduceIte]
    have hNeg := sf_neg_toInt (x := x) (by omega) (by omega)
    have h1 := sf_toInt_eq_toNat (x := (0 : BitVec 64) - x) (by omega)
    exact ⟨by omega, by omega⟩
  · have hf : x.slt 0#64 = false := by cases h : x.slt 0#64 <;> simp_all
    have hge : 0 ≤ x.toInt := by
      have hnot : ¬ x.toInt < 0 := fun hlt => by
        have := (BitVec.slt_iff_toInt_lt (x := x) (y := 0#64)).mpr hlt; rw [this] at hf; cases hf
      omega
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have h1 := sf_toInt_eq_toNat (x := x) hge
    exact ⟨by omega, by omega⟩

private theorem sf_restore_toInt {ax : BitVec 64} (neg : Bool) (hB : ax.toNat ≤ 1000000) :
    let r : BitVec 64 := if neg then (0 : BitVec 64) - ax else ax
    (-1000000 : Int) ≤ r.toInt ∧ r.toInt ≤ 1000000 ∧ (0 < ax.toNat → r.toInt ≠ 0) := by
  have hAxInt : ax.toInt = (ax.toNat : Int) := by
    have h := BitVec.toInt_eq_toNat_cond (x := ax)
    have hlt : 2 * ax.toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h; exact h
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by omega, fun _ => by omega⟩
  · simp only [↓reduceIte]
    have hNeg := sf_neg_toInt (x := ax) (by omega) (by omega)
    exact ⟨by omega, by omega, fun _ => by omega⟩

private theorem sf_scale_normal {a b c : Nat} (ha : a ≤ 262144) (hb : b ≤ 262144)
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

/-! ## 2. Edge/Face Array & Store Helpers -/

private theorem sf_edge_arr_weaken (base : BitVec 64) (es : List VkPolyStepEdgeModel)
    {m : Mem 64} (h : VkPolyStepEdgeArrayAt base es m) :
    VkPolyStepEdgeSlots base es.length m := by
  induction es generalizing base m with
  | nil => exact h
  | cons x rest ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨x, h1⟩, ih (base + 64#64) h2⟩

private theorem sf_edge_slots_append (base : BitVec 64) (a b : Nat) :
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

private theorem sf_face_arr_snoc (base : BitVec 64) (fs : List VkPolyStepFaceModel)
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

private theorem sf_face_arr_weaken (base : BitVec 64) (fs : List VkPolyStepFaceModel)
    {m : Mem 64} (h : VkPolyStepFaceArrayAt base fs m) :
    VkPolyStepFaceSlots base fs.length m := by
  induction fs generalizing base m with
  | nil => exact h
  | cons x rest ih =>
    obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨x, h1⟩, ih (base + 128#64) h2⟩

private theorem sf_face_slots_append (base : BitVec 64) (a b : Nat) :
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

private theorem sf_face_arr_load_sheet {base : BitVec 64} {fs : List VkPolyStepFaceModel}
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

private theorem sf_sc_first {t : Ty} {a : BitVec 64} {v0 : Val t} (v : Val t)
    {B : Mem 64 → Prop} {m mStat : Mem 64} (hb : t.bytes ≤ 2 ^ 64)
    (h : ((cell a v0 ⋆ B) ⋆ Eq mStat) m) :
    storeOk m t a ∧ ((cell a v ⋆ B) ⋆ Eq mStat) (storeMem m t a v) := by
  have ⟨h1, h2⟩ := store_cell v hb (by fperm h : (cell a v0 ⋆ (B ⋆ Eq mStat)) m)
  exact ⟨h1, by fperm h2⟩

private theorem sf_sc_next {t : Ty} {a : BitVec 64} {v0 : Val t} (v : Val t)
    {A B : Mem 64 → Prop} {m mStat : Mem 64} (hb : t.bytes ≤ 2 ^ 64)
    (h : ((A ⋆ (cell a v0 ⋆ B)) ⋆ Eq mStat) m) :
    storeOk m t a ∧ (((A ⋆ cell a v) ⋆ B) ⋆ Eq mStat) (storeMem m t a v) := by
  have ⟨h1, h2⟩ := store_cell v hb (by fperm h : (cell a v0 ⋆ (A ⋆ B ⋆ Eq mStat)) m)
  exact ⟨h1, by fperm h2⟩

private theorem sf_face_store19 {fPtr : BitVec 64} {f : VkPolyStepFaceModel}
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
  have ⟨s1, hm1⟩ := sf_sc_first (t := i32) (BitVec.ofNat 32 f.faceId) (by decide) hM0
  have ⟨s2, hm2⟩ := sf_sc_next (t := i32) (BitVec.ofNat 32 f.sheetId) (by decide) hm1
  have ⟨s3, hm3⟩ := sf_sc_next (t := i32) (BitVec.ofNat 32 f.surfKind) (by decide) hm2
  have ⟨s4, hm4⟩ := sf_sc_next (t := i32) (BitVec.ofNat 32 f.orient) (by decide) hm3
  have ⟨s5, hm5⟩ := sf_sc_next (t := i32) (BitVec.ofNat 32 f.loopStart) (by decide) hm4
  have ⟨s6, hm6⟩ := sf_sc_next (t := i32) (BitVec.ofNat 32 f.loopCnt) (by decide) hm5
  have ⟨s7, hm7⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.origXUm) (by decide) hm6
  have ⟨s8, hm8⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.origYUm) (by decide) hm7
  have ⟨s9, hm9⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.origZUm) (by decide) hm8
  have ⟨s10, hm10⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.axXUm) (by decide) hm9
  have ⟨s11, hm11⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.axYUm) (by decide) hm10
  have ⟨s12, hm12⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.axZUm) (by decide) hm11
  have ⟨s13, hm13⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.refXUm) (by decide) hm12
  have ⟨s14, hm14⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.refYUm) (by decide) hm13
  have ⟨s15, hm15⟩ := sf_sc_next (t := i64) (BitVec.ofInt 64 f.refZUm) (by decide) hm14
  have ⟨s16, hm16⟩ := sf_sc_next (t := i64) (BitVec.ofNat 64 f.rMajorUm) (by decide) hm15
  have ⟨s17, hm17⟩ := sf_sc_next (t := i64) (BitVec.ofNat 64 f.rMinorUm) (by decide) hm16
  have ⟨s18, hm18⟩ := sf_sc_next (t := i64) (BitVec.ofNat 64 f.pad0) (by decide) hm17
  have ⟨s19, hm19⟩ := sf_sc_next (t := i64) (BitVec.ofNat 64 f.pad1) (by decide) hm18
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

/-! ## 3. `43`: `brep_vk_step_pack_faces_wp` -/

private theorem sf_faces_unpack {hdrPtr bufsPtr sbufsPtr descPtr : BitVec 64}
    {sh : VkPolyShellModel} {caps : VkPolyCaps} {vCap eCap hCap lCap fCap mCap : Nat}
    {verts : List VkPolyStepVertModel} {edges : List VkPolyStepEdgeModel}
    {hes : List VkPolyStepHeModel} {loops : List VkPolyStepLoopModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyStepHlAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges hes loops ⋆
      VkPolyWordsBuf descPtr 12 ⋆ R) m)
    (hRoR : ∀ mR, R mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR) :
    ∃ (vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64) (vWs : List (BitVec 64))
      (hWs lWs : List (BitVec 32)) (mStat : Mem 64),
      vCap < 2 ^ 55 ∧ eCap < 2 ^ 55 ∧ hCap < 2 ^ 55 ∧
      lCap < 2 ^ 55 ∧ fCap < 2 ^ 55 ∧ mCap < 2 ^ 55 ∧
      verts.length ≤ vCap ∧ edges.length ≤ eCap ∧ hes.length ≤ hCap ∧ loops.length ≤ lCap ∧
      vWs.length = 4 * vCap ∧ hWs.length = 4 * hCap ∧ lWs.length = 4 * lCap ∧
      verts = (List.range verts.length).map (fun i =>
        ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
         (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩) ∧
      hes = (List.range hes.length).map (fun i =>
        ⟨(hWs.getD (4 * i) 0#32).toNat, (hWs.getD (4 * i + 1) 0#32).toNat,
         (hWs.getD (4 * i + 2) 0#32).toNat, (hWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
      loops = (List.range loops.length).map (fun i =>
        ⟨(lWs.getD (4 * i) 0#32).toNat, (lWs.getD (4 * i + 1) 0#32).toNat,
         (lWs.getD (4 * i + 2) 0#32).toNat, (lWs.getD (4 * i + 3) 0#32).toNat⟩) ∧
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       VkPolyWordsBuf descPtr 12 ⋆ array64 vPtr vWs ⋆
       VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
       VkPolyWordsBuf mPtr mCap ⋆ R) mStat ∧
      (VkPolyStepFaceSlots fPtr fCap ⋆ Eq mStat) m ∧
      loadVal mStat i64 sbufsPtr = some vPtr ∧
      loadVal mStat i64 (sbufsPtr + 64#64) = some fPtr ∧
      (∀ (idx off : Nat) (_ : idx < vCap) (_ : off < 4),
        loadVal mStat i64 (vPtr + BitVec.ofNat 64 idx * 32 + BitVec.ofNat 64 (8 * off)) =
          some (vWs.getD (4 * idx + off) 0#64)) ∧
      VkPolyShellRoAt hdrPtr bufsPtr sh caps mStat := by
  have hm0 : (VkPolyStepHlAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges hes loops ⋆
      (VkPolyWordsBuf descPtr 12 ⋆ R)) m := by fperm hm
  obtain ⟨mS, mDR, hu, hdj, ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
    hvC, heC, hhC, hlC, hfC, hmC, hVL, hEL, hHL, hLL, hvL, hhL, hlL, hVEq, hHEq, hLEq, hmS⟩,
    hDR⟩ := sep_iff.mp hm0
  let sb := array64 sbufsPtr
    [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
    , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
    , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ]
  have hFlat : (VkPolyStepFaceSlots fPtr fCap ⋆
      (sb ⋆ VkPolyWordsBuf descPtr 12 ⋆ array64 vPtr vWs ⋆
       VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
       VkPolyWordsBuf mPtr mCap ⋆ R)) m := by
    have h := sep_iff.mpr ⟨mS, mDR, hu, hdj, hmS, hDR⟩; fperm h
  obtain ⟨mDyn, mStat, huSt, hdjSt, hmDyn, hStat⟩ := sep_iff.mp hFlat
  have hmSt : (VkPolyStepFaceSlots fPtr fCap ⋆ Eq mStat) m :=
    sep_iff.mpr ⟨mDyn, mStat, huSt, hdjSt, hmDyn, rfl⟩
  have hStatSb : (sb ⋆ (VkPolyWordsBuf descPtr 12 ⋆ array64 vPtr vWs ⋆
      VkPolyStepEdgeArrayAt ePtr edges ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
      array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
      VkPolyWordsBuf mPtr mCap ⋆ R)) mStat := by fperm hStat
  have hStatV : (array64 vPtr vWs ⋆ (sb ⋆ VkPolyWordsBuf descPtr 12 ⋆
      VkPolyStepEdgeArrayAt ePtr edges ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
      array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
      VkPolyWordsBuf mPtr mCap ⋆ R)) mStat := by fperm hStat
  have hShStat : VkPolyShellRoAt hdrPtr bufsPtr sh caps mStat := by
    have hR' : ((sb ⋆ VkPolyWordsBuf descPtr 12 ⋆ array64 vPtr vWs ⋆
        VkPolyStepEdgeArrayAt ePtr edges ⋆
        VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
        array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
        VkPolyWordsBuf mPtr mCap) ⋆ R) mStat := by fperm hStat
    obtain ⟨ma, mb, hua, hdja, _, hmb⟩ := sep_iff.mp hR'
    exact vkPoly_shellRo_frame (sep_iff.mpr ⟨ma, mb, hua, hdja, rfl, rfl⟩) (hRoR mb hmb)
  refine ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs, mStat,
    hvC, heC, hhC, hlC, hfC, hmC, hVL, hEL, hHL, hLL, hvL, hhL, hlL, hVEq, hHEq, hLEq,
    hStat, hmSt, vkPoly_load_arr_base (by simp) hStatSb,
    vkPoly_load_arr_idx 8 (by simp) hStatSb, fun idx off hi ho => ?_, hShStat⟩
  have hI64 : idx < 2 ^ 64 := by omega
  have h := vkPoly_load_arr_off (BitVec.ofNat 64 idx) 4 off (by decide)
    (by rw [vkPoly_bv64_ofNat_toNat hI64, hvL]; omega) hStatV
  have h32 : (32 : BitVec 64) = BitVec.ofNat 64 (8 * 4) := rfl
  rw [h32, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simpa [vkPoly_bv64_ofNat_toNat hI64] using h

private theorem sf_faces_pack_err {sbufsPtr descPtr vPtr ePtr hPtr lPtr fPtr mPtr : BitVec 64}
    {vCap eCap hCap lCap fCap mCap : Nat}
    {edges : List VkPolyStepEdgeModel} {fs : List VkPolyStepFaceModel}
    {vWs : List (BitVec 64)} {hWs lWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {mStat ml : Mem 64}
    (hvC : vCap < 2 ^ 55) (heC : eCap < 2 ^ 55) (hhC : hCap < 2 ^ 55)
    (hlC : lCap < 2 ^ 55) (hfC : fCap < 2 ^ 55) (hmC : mCap < 2 ^ 55)
    (hEL : edges.length ≤ eCap) (hFL : fs.length ≤ fCap)
    (hvL : vWs.length = 4 * vCap) (hhL : hWs.length = 4 * hCap) (hlL : lWs.length = 4 * lCap)
    (hStat : (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       VkPolyWordsBuf descPtr 12 ⋆ array64 vPtr vWs ⋆
       VkPolyStepEdgeArrayAt ePtr edges ⋆
       VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
       array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
       VkPolyWordsBuf mPtr mCap ⋆ R) mStat)
    (hm : (VkPolyStepFaceArrayAt fPtr fs ⋆
       VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length) ⋆
       Eq mStat) ml) :
    (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) ml := by
  have hA := vkPoly_sep_eq_weaken hStat (by fperm hm :
    ((VkPolyStepFaceArrayAt fPtr fs ⋆
      VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length)) ⋆
      Eq mStat) ml)
  have h1 : ((VkPolyStepEdgeArrayAt ePtr edges ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length)) ⋆
      ((VkPolyStepFaceArrayAt fPtr fs ⋆
        VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length)) ⋆
       (array64 vPtr vWs ⋆
        (array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyWordsBuf mPtr mCap ⋆ R)))) ml := by fperm hA
  obtain ⟨mE, m1, huE, hdjE, hEs, hR1⟩ := sep_iff.mp h1
  obtain ⟨mF, m2, huF, hdjF, hFs, hR2⟩ := sep_iff.mp hR1
  obtain ⟨mV, m3, huV, hdjV, hV, hR3⟩ := sep_iff.mp hR2
  have hES : VkPolyStepEdgeSlots ePtr eCap mE := by
    have hW := sep_mono (fun _ hx => sf_edge_arr_weaken ePtr edges hx) hEs
    rw [sf_edge_slots_append, Nat.add_sub_cancel' hEL] at hW; exact hW
  have hFS : VkPolyStepFaceSlots fPtr fCap mF := by
    have hW := sep_mono (fun _ hx => sf_face_arr_weaken fPtr fs hx) hFs
    rw [sf_face_slots_append, Nat.add_sub_cancel' hFL] at hW; exact hW
  have hAll : (VkPolyStepEdgeSlots ePtr eCap ⋆
      (VkPolyStepFaceSlots fPtr fCap ⋆ (VkPolyWordsBuf vPtr (4 * vCap) ⋆
        (array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyWordsBuf mPtr mCap ⋆ R)))) ml :=
    sep_iff.mpr ⟨mE, m1, huE, hdjE, hES,
      sep_iff.mpr ⟨mF, m2, huF, hdjF, hFS, sep_iff.mpr ⟨mV, m3, huV, hdjV, ⟨vWs, hvL, hV⟩, hR3⟩⟩⟩
  have hSp : ((array64 sbufsPtr
      [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
      , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
      , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
     VkPolyWordsBuf descPtr 12 ⋆ VkPolyWordsBuf vPtr (4 * vCap) ⋆
     VkPolyStepEdgeSlots ePtr eCap ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
     VkPolyStepFaceSlots fPtr fCap ⋆ VkPolyWordsBuf mPtr mCap) ⋆ R) ml := by fperm hAll
  obtain ⟨mS, mR, huS, hdjS, hS, hR⟩ := sep_iff.mp hSp
  exact sep_iff.mpr ⟨mS, mR, huS, hdjS,
    ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, hWs, lWs, hvC, heC, hhC, hlC, hfC, hmC, hhL, hlL, hS⟩, hR⟩

private theorem sf_face_merge {fPtr base : BitVec 64} {fCap : Nat}
    {fs : List VkPolyStepFaceModel} {newF : VkPolyStepFaceModel} {mStat m0 : Mem 64}
    (hBase : base = fPtr + BitVec.ofNat 64 (128 * fs.length))
    (hmF : (VkPolyStepFaceAt base newF ⋆
      ((VkPolyStepFaceSlots (base + 128#64) (fCap - fs.length - 1) ⋆
        VkPolyStepFaceArrayAt fPtr fs) ⋆ Eq mStat)) m0) :
    (VkPolyStepFaceArrayAt fPtr (fs ++ [newF]) ⋆
      VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * (fs ++ [newF]).length))
        (fCap - (fs ++ [newF]).length) ⋆ Eq mStat) m0 := by
  subst hBase
  have hSnoc := sf_face_arr_snoc fPtr fs newF
  have hOff : fPtr + BitVec.ofNat 64 (128 * fs.length) + 128#64 =
      fPtr + BitVec.ofNat 64 (128 * (fs ++ [newF]).length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, List.length_append, List.length_singleton]; omega
  have hCnt : fCap - fs.length - 1 = fCap - (fs ++ [newF]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have h0 : ((VkPolyStepFaceArrayAt fPtr fs ⋆
      VkPolyStepFaceAt (fPtr + BitVec.ofNat 64 (128 * fs.length)) newF) ⋆
      VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length) + 128#64)
        (fCap - fs.length - 1) ⋆ Eq mStat) m0 := by fperm hmF
  rw [hSnoc, hOff, hCnt] at h0; fperm h0

private theorem sf_gcd_bounds {aa ab ac : BitVec 64}
    (haaLe : aa.toNat ≤ 262144) (habLe : ab.toNat ≤ 262144) (hacLe : ac.toNat ≤ 262144)
    (hNz : aa.toNat ≠ 0 ∨ ab.toNat ≠ 0 ∨ ac.toNat ≠ 0) :
    let gN := vkPolyGcdNat aa.toNat (vkPolyGcdNat ab.toNat ac.toNat)
    let a1 := if gN > 1 then aa.toNat / gN else aa.toNat
    let b1 := if gN > 1 then ab.toNat / gN else ab.toNat
    let c1 := if gN > 1 then ac.toNat / gN else ac.toNat
    let mx := max (max a1 b1) c1
    (BitVec.ofNat 64 (vkPolyGcdNat aa.toNat
      (BitVec.ofNat 64 (vkPolyGcdNat ab.toNat ac.toNat)).toNat)).toNat = gN ∧
    0 < gN ∧ 1 ≤ mx ∧ mx ≤ 1000000 ∧
    (let mult := 1000000 / mx
     a1 * mult ≤ 1000000 ∧ b1 * mult ≤ 1000000 ∧ c1 * mult ≤ 1000000 ∧
     (0 < a1 * mult ∨ 0 < b1 * mult ∨ 0 < c1 * mult)) := by
  have hGbcLt : vkPolyGcdNat ab.toNat ac.toNat < 2 ^ 64 := by
    have h1 : vkPolyGcdNat ab.toNat ac.toNat = Nat.gcd ab.toNat ac.toNat := rfl
    rw [h1]
    by_cases hb0 : ab.toNat = 0
    · rw [hb0, Nat.gcd_zero_left]; omega
    · have := Nat.gcd_le_left ac.toNat (Nat.pos_of_ne_zero hb0); omega
  have hGbcToNat : (BitVec.ofNat 64 (vkPolyGcdNat ab.toNat ac.toNat)).toNat =
      vkPolyGcdNat ab.toNat ac.toNat := vkPoly_bv64_ofNat_toNat hGbcLt
  have hgLt : vkPolyGcdNat aa.toNat (vkPolyGcdNat ab.toNat ac.toNat) < 2 ^ 64 := by
    have h1 : vkPolyGcdNat aa.toNat (vkPolyGcdNat ab.toNat ac.toNat) =
        Nat.gcd aa.toNat (vkPolyGcdNat ab.toNat ac.toNat) := rfl
    rw [h1]
    by_cases ha0 : aa.toNat = 0
    · rw [ha0, Nat.gcd_zero_left]; exact hGbcLt
    · have := Nat.gcd_le_left (vkPolyGcdNat ab.toNat ac.toNat) (Nat.pos_of_ne_zero ha0); omega
  have hgBv : (BitVec.ofNat 64 (vkPolyGcdNat aa.toNat
      (BitVec.ofNat 64 (vkPolyGcdNat ab.toNat ac.toNat)).toNat)).toNat =
      vkPolyGcdNat aa.toNat (vkPolyGcdNat ab.toNat ac.toNat) := by
    rw [hGbcToNat, vkPoly_bv64_ofNat_toNat hgLt]
  exact ⟨hgBv, sf_scale_normal haaLe habLe hacLe hNz⟩

private theorem sf_wp_stFaceField {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {sbufsPtr fPtr f off : BitVec 64} {va : Arg Val i64} {k : Expr Val Cont rs}
    (hl : loadVal m i64 (sbufsPtr + 64) = some fPtr)
    (hs : storeOk m i64 (fPtr + f * 128 + off))
    (hk : wp Γ Q X k (storeMem m i64 (fPtr + f * 128 + off) va.val)) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var sbufsPtr, Arg.imm 64, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun fp =>
      Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var f, Arg.imm 128, ())) fun q =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var fp, Arg.var q.fst, ())) fun a =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a.fst, Arg.imm off, ())) fun b =>
      Expr.store (t := i64) va (Arg.var b.fst) k) m :=
  ⟨fPtr, hl, hs, hk⟩

private theorem sf_face_prep {sbufsPtr bufsPtr fPtr vPtr sfPtr f shId ox oy oz axx axy axz rfx rfy
      rfz : BitVec 64} {fCap flpN nlpN vOrig : Nat} {fs : List VkPolyStepFaceModel}
    {mStat mlF : Mem 64}
    (hFsL : fs.length = f.toNat) (hFLt : fs.length < fCap)
    (hF32B : f.toNat < 2 ^ 32) (hSh32B : shId.toNat < 2 ^ 32)
    (hFlp32B : flpN < 2 ^ 32) (hNlp32B : nlpN < 2 ^ 32)
    (lfP : loadVal mStat i64 (sbufsPtr + 64#64) = some fPtr)
    (lvP : loadVal mStat i64 sbufsPtr = some vPtr)
    (hLsf0 : loadVal mStat i64 (bufsPtr + 32#64) = some sfPtr)
    (hLflp0 : loadVal mStat i64 (sfPtr + f * 32 + 8#64) = some (BitVec.ofNat 64 flpN))
    (hLnlp0 : loadVal mStat i64 (sfPtr + f * 32 + 16#64) = some (BitVec.ofNat 64 nlpN))
    (hLox0 : loadVal mStat i64 (vPtr + BitVec.ofNat 64 vOrig * 32 + 8#64) = some ox)
    (hLoy0 : loadVal mStat i64 (vPtr + BitVec.ofNat 64 vOrig * 32 + 16#64) = some oy)
    (hLoz0 : loadVal mStat i64 (vPtr + BitVec.ofNat 64 vOrig * 32 + 24#64) = some oz)
    (hmF : (VkPolyStepFaceArrayAt fPtr fs ⋆
      VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length) ⋆
      Eq mStat) mlF) :
    let newF : VkPolyStepFaceModel :=
      ⟨f.toNat, shId.toNat, 1, 1, flpN, nlpN, ox.toInt, oy.toInt, oz.toInt,
       axx.toInt, axy.toInt, axz.toInt, rfx.toInt, rfy.toInt, rfz.toInt, 0, 0, 0, 0⟩
    let base := fPtr + f * 128
    let m1 := storeMem mlF i32 base (f.setWidth 32)
    let m2 := storeMem m1 i32 (base + 4#64) (shId.setWidth 32)
    let m3 := storeMem m2 i32 (base + 8#64) 1#32
    let m4 := storeMem m3 i32 (base + 12#64) 1#32
    let m5 := storeMem m4 i32 (base + 16#64) ((BitVec.ofNat 64 flpN).setWidth 32)
    let m6 := storeMem m5 i32 (base + 20#64) ((BitVec.ofNat 64 nlpN).setWidth 32)
    let m7 := storeMem m6 i64 (base + 24#64) ox
    let m8 := storeMem m7 i64 (base + 32#64) oy
    let m9 := storeMem m8 i64 (base + 40#64) oz
    let m10 := storeMem m9 i64 (base + 48#64) axx
    let m11 := storeMem m10 i64 (base + 56#64) axy
    let m12 := storeMem m11 i64 (base + 64#64) axz
    let m13 := storeMem m12 i64 (base + 72#64) rfx
    let m14 := storeMem m13 i64 (base + 80#64) rfy
    let m15 := storeMem m14 i64 (base + 88#64) rfz
    let m16 := storeMem m15 i64 (base + 96#64) 0#64
    let m17 := storeMem m16 i64 (base + 104#64) 0#64
    let m18 := storeMem m17 i64 (base + 112#64) 0#64
    let m19 := storeMem m18 i64 (base + 120#64) 0#64
    storeOk mlF i32 base ∧ storeOk m1 i32 (base + 4#64) ∧ storeOk m2 i32 (base + 8#64) ∧
    storeOk m3 i32 (base + 12#64) ∧ storeOk m4 i32 (base + 16#64) ∧
    storeOk m5 i32 (base + 20#64) ∧ storeOk m6 i64 (base + 24#64) ∧
    storeOk m7 i64 (base + 32#64) ∧ storeOk m8 i64 (base + 40#64) ∧
    storeOk m9 i64 (base + 48#64) ∧ storeOk m10 i64 (base + 56#64) ∧
    storeOk m11 i64 (base + 64#64) ∧ storeOk m12 i64 (base + 72#64) ∧
    storeOk m13 i64 (base + 80#64) ∧ storeOk m14 i64 (base + 88#64) ∧
    storeOk m15 i64 (base + 96#64) ∧ storeOk m16 i64 (base + 104#64) ∧
    storeOk m17 i64 (base + 112#64) ∧ storeOk m18 i64 (base + 120#64) ∧
    (VkPolyStepFaceArrayAt fPtr (fs ++ [newF]) ⋆
      VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * (fs ++ [newF]).length))
        (fCap - (fs ++ [newF]).length) ⋆ Eq mStat) m19 ∧
    loadVal m1 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m2 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m3 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m4 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m4 i64 (bufsPtr + 32#64) = some sfPtr ∧
    loadVal m4 i64 (sfPtr + f * 32 + 8#64) = some (BitVec.ofNat 64 flpN) ∧
    loadVal m5 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m5 i64 (bufsPtr + 32#64) = some sfPtr ∧
    loadVal m5 i64 (sfPtr + f * 32 + 16#64) = some (BitVec.ofNat 64 nlpN) ∧
    loadVal m6 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m6 i64 sbufsPtr = some vPtr ∧
    loadVal m6 i64 (vPtr + BitVec.ofNat 64 vOrig * 32 + 8#64) = some ox ∧
    loadVal m7 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m7 i64 sbufsPtr = some vPtr ∧
    loadVal m7 i64 (vPtr + BitVec.ofNat 64 vOrig * 32 + 16#64) = some oy ∧
    loadVal m8 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m8 i64 sbufsPtr = some vPtr ∧
    loadVal m8 i64 (vPtr + BitVec.ofNat 64 vOrig * 32 + 24#64) = some oz ∧
    loadVal m9 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m10 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m11 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m12 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m13 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m14 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m15 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m16 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m17 i64 (sbufsPtr + 64#64) = some fPtr ∧
    loadVal m18 i64 (sbufsPtr + 64#64) = some fPtr := by
  let newF : VkPolyStepFaceModel :=
    ⟨f.toNat, shId.toNat, 1, 1, flpN, nlpN, ox.toInt, oy.toInt, oz.toInt,
     axx.toInt, axy.toInt, axz.toInt, rfx.toInt, rfy.toInt, rfz.toInt, 0, 0, 0, 0⟩
  have hRemEq : fCap - fs.length = (fCap - fs.length - 1) + 1 := by omega
  have hSlotsSp : VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length))
      (fCap - fs.length) =
      (VkPolyStepFaceSlot (fPtr + BitVec.ofNat 64 (128 * fs.length)) ⋆
       VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length) + 128#64)
         (fCap - fs.length - 1)) := by rw [hRemEq]; rfl
  have hmSlot : (VkPolyStepFaceSlot (fPtr + BitVec.ofNat 64 (128 * fs.length)) ⋆
      ((VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length) + 128#64)
         (fCap - fs.length - 1) ⋆ VkPolyStepFaceArrayAt fPtr fs) ⋆ Eq mStat)) mlF := by
    have h := hmF; rw [hSlotsSp] at h; fperm h
  have ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    hmF19, hRd⟩ := sf_face_store19 (f := newF)
    hF32B hSh32B (by dsimp only [newF]; decide) (by dsimp only [newF]; decide)
    hFlp32B hNlp32B (vkPoly_bv64_toInt_inRange ox) (vkPoly_bv64_toInt_inRange oy)
    (vkPoly_bv64_toInt_inRange oz) (vkPoly_bv64_toInt_inRange axx)
    (vkPoly_bv64_toInt_inRange axy) (vkPoly_bv64_toInt_inRange axz)
    (vkPoly_bv64_toInt_inRange rfx) (vkPoly_bv64_toInt_inRange rfy)
    (vkPoly_bv64_toInt_inRange rfz) (by dsimp only [newF]; decide)
    (by dsimp only [newF]; decide) (by dsimp only [newF]; decide)
    (by dsimp only [newF]; decide) hmSlot
  have hBase : fPtr + f * 128 = fPtr + BitVec.ofNat 64 (128 * fs.length) := by
    rw [sf_mul_stride, hFsL]; rfl
  have hF32 : f.setWidth 32 = BitVec.ofNat 32 newF.faceId := sf_trunc_self hF32B
  have hSh32 : shId.setWidth 32 = BitVec.ofNat 32 newF.sheetId := sf_trunc_self hSh32B
  have hFlp32 : (BitVec.ofNat 64 flpN).setWidth 32 = BitVec.ofNat 32 newF.loopStart :=
    sf_trunc_ofNat hFlp32B
  have hNlp32 : (BitVec.ofNat 64 nlpN).setWidth 32 = BitVec.ofNat 32 newF.loopCnt :=
    sf_trunc_ofNat hNlp32B
  have hOxBv : BitVec.ofInt 64 newF.origXUm = ox := BitVec.ofInt_toInt
  have hOyBv : BitVec.ofInt 64 newF.origYUm = oy := BitVec.ofInt_toInt
  have hOzBv : BitVec.ofInt 64 newF.origZUm = oz := BitVec.ofInt_toInt
  have hAxxBv : BitVec.ofInt 64 newF.axXUm = axx := BitVec.ofInt_toInt
  have hAxyBv : BitVec.ofInt 64 newF.axYUm = axy := BitVec.ofInt_toInt
  have hAxzBv : BitVec.ofInt 64 newF.axZUm = axz := BitVec.ofInt_toInt
  have hRfxBv : BitVec.ofInt 64 newF.refXUm = rfx := BitVec.ofInt_toInt
  have hRfyBv : BitVec.ofInt 64 newF.refYUm = rfy := BitVec.ofInt_toInt
  have hRfzBv : BitVec.ofInt 64 newF.refZUm = rfz := BitVec.ofInt_toInt
  have hSk1 : BitVec.ofNat 32 newF.surfKind = 1#32 := rfl
  have hOr1 : BitVec.ofNat 32 newF.orient = 1#32 := rfl
  have hRm0 : BitVec.ofNat 64 newF.rMajorUm = 0#64 := rfl
  have hRn0 : BitVec.ofNat 64 newF.rMinorUm = 0#64 := rfl
  have hP00 : BitVec.ofNat 64 newF.pad0 = 0#64 := rfl
  have hP10 : BitVec.ofNat 64 newF.pad1 = 0#64 := rfl
  have ⟨lf1, lf2, lf3, lf4, lf5, lf6, lf7, lf8, lf9, lf10, lf11, lf12, lf13, lf14, lf15, lf16,
    lf17, lf18⟩ := hRd _ _ lfP
  have hLv := hRd _ _ lvP; have hLsf := hRd _ _ hLsf0
  have hLflp := hRd _ _ hLflp0; have hLnlp := hRd _ _ hLnlp0
  have hLox := hRd _ _ hLox0; have hLoy := hRd _ _ hLoy0; have hLoz := hRd _ _ hLoz0
  have hmMrg := sf_face_merge rfl hmF19
  simp only [← hBase, ← hF32, ← hSh32, ← hFlp32, ← hNlp32, hOxBv, hOyBv, hOzBv,
    hAxxBv, hAxyBv, hAxzBv, hRfxBv, hRfyBv, hRfzBv, hSk1, hOr1, hRm0, hRn0, hP00, hP10]
    at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 hmMrg
      lf1 lf2 lf3 lf4 lf5 lf6 lf7 lf8 lf9 lf10 lf11 lf12 lf13 lf14 lf15 lf16 lf17 lf18
      hLv hLsf hLflp hLnlp hLox hLoy hLoz
  exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    hmMrg, lf1, lf2, lf3, lf4, hLsf.2.2.2.1, hLflp.2.2.2.1, lf5, hLsf.2.2.2.2.1, hLnlp.2.2.2.2.1,
    lf6, hLv.2.2.2.2.2.1, hLox.2.2.2.2.2.1, lf7, hLv.2.2.2.2.2.2.1, hLoy.2.2.2.2.2.2.1,
    lf8, hLv.2.2.2.2.2.2.2.1, hLoz.2.2.2.2.2.2.2.1, lf9, lf10, lf11, lf12, lf13, lf14, lf15, lf16,
    lf17, lf18⟩

private theorem sf_face_topo_bounds {sh : VkPolyShellModel} {slPtr shPtr : BitVec 64}
    {f vCap : Nat} (hWf : VkPolyShellWf sh) (hVLCap : sh.hdr.nVerts ≤ vCap)
    (hfL : f < sh.faces.length) :
    let fc := sh.faces[f]'hfL
    let flpN := fc.firstLoop
    let nlpN := fc.nLoops
    flpN < sh.hdr.nLoops ∧ flpN < sh.loops.length ∧ flpN < 2 ^ 32 ∧ nlpN < 2 ^ 32 ∧
    1 ≤ nlpN ∧ flpN ≤ sh.hdr.nLoops ∧ nlpN ≤ sh.hdr.nLoops - flpN ∧
    (slPtr + BitVec.ofNat 64 flpN * 32 = slPtr + BitVec.ofNat 64 (32 * flpN)) ∧
    ∀ (hFlpL : flpN < sh.loops.length),
      let fheN := (sh.loops[flpN]'hFlpL).firstHe
      fheN < sh.hdr.nHes ∧ fheN < sh.hes.length ∧
      (shPtr + BitVec.ofNat 64 fheN * 48 = shPtr + BitVec.ofNat 64 (48 * fheN)) ∧
      ∀ (hFheL : fheN < sh.hes.length),
        (sh.hes[fheN]'hFheL).v0 < sh.hdr.nVerts ∧ (sh.hes[fheN]'hFheL).v0 < vCap := by
  rcases hWf with ⟨_, _, hFLen, hLLen, hHLen, _, hNvMax, _, _, _, hNfMax, _, hNlMax, _, hNhMax,
    _, _, _, _, _, _, _, hFAll, hLAll, hHAll, _, _⟩
  unfold vkPolyMaxCount at hNvMax hNfMax hNlMax; unfold vkPolyMaxHes at hNhMax
  have ⟨_, hNlpGe1, hFlpLe, hNlpLe, _, _, _⟩ := hFAll f hfL
  have hFlpLt : (sh.faces[f]'hfL).firstLoop < sh.hdr.nLoops := by omega
  refine ⟨hFlpLt, by omega, by omega, by omega, hNlpGe1, hFlpLe, hNlpLe,
    by rw [sf_mul_stride, vkPoly_bv64_ofNat_toNat (by omega)]; rfl, fun hFlpL => ?_⟩
  have ⟨_, hLpGe2, hLpFst, hLpCnt, _, _, _⟩ := hLAll _ hFlpL
  have hFheLt : (sh.loops[(sh.faces[f]'hfL).firstLoop]'hFlpL).firstHe < sh.hdr.nHes := by
    omega
  refine ⟨hFheLt, by omega,
    by rw [sf_mul_stride, vkPoly_bv64_ofNat_toNat (by omega)]; rfl, fun hFheL => ?_⟩
  have hV0 := (hHAll _ hFheL).1
  exact ⟨hV0, by omega⟩

private theorem sf_face_snoc_ok {fs : List VkPolyStepFaceModel} {newF : VkPolyStepFaceModel}
    {nLoops nShells fN : Nat}
    (hFsL : fs.length = fN)
    (hFsOk : ∀ (k : Nat) (hk : k < fs.length),
      let fc := fs[k]'hk
      fc.faceId = k ∧ fc.sheetId < nShells ∧ fc.surfKind = 1 ∧ fc.orient = 1 ∧
      1 ≤ fc.loopCnt ∧ fc.loopStart ≤ nLoops ∧ fc.loopCnt ≤ nLoops - fc.loopStart ∧
      (fc.axXUm ≠ 0 ∨ fc.axYUm ≠ 0 ∨ fc.axZUm ≠ 0) ∧
      (fc.refXUm ≠ 0 ∨ fc.refYUm ≠ 0 ∨ fc.refZUm ≠ 0) ∧
      fc.axXUm * fc.refXUm + fc.axYUm * fc.refYUm + fc.axZUm * fc.refZUm = 0)
    (hNew : newF.faceId = fN ∧ newF.sheetId < nShells ∧ newF.surfKind = 1 ∧ newF.orient = 1 ∧
      1 ≤ newF.loopCnt ∧ newF.loopStart ≤ nLoops ∧ newF.loopCnt ≤ nLoops - newF.loopStart ∧
      (newF.axXUm ≠ 0 ∨ newF.axYUm ≠ 0 ∨ newF.axZUm ≠ 0) ∧
      (newF.refXUm ≠ 0 ∨ newF.refYUm ≠ 0 ∨ newF.refZUm ≠ 0) ∧
      newF.axXUm * newF.refXUm + newF.axYUm * newF.refYUm + newF.axZUm * newF.refZUm = 0) :
    ∀ (k : Nat) (hk : k < (fs ++ [newF]).length),
      let fc := (fs ++ [newF])[k]'hk
      fc.faceId = k ∧ fc.sheetId < nShells ∧ fc.surfKind = 1 ∧ fc.orient = 1 ∧
      1 ≤ fc.loopCnt ∧ fc.loopStart ≤ nLoops ∧ fc.loopCnt ≤ nLoops - fc.loopStart ∧
      (fc.axXUm ≠ 0 ∨ fc.axYUm ≠ 0 ∨ fc.axZUm ≠ 0) ∧
      (fc.refXUm ≠ 0 ∨ fc.refYUm ≠ 0 ∨ fc.refZUm ≠ 0) ∧
      fc.axXUm * fc.refXUm + fc.axYUm * fc.refYUm + fc.axZUm * fc.refZUm = 0 := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < fs.length
  · rw [List.getElem_append_left hlt]; exact hFsOk k hlt
  · have heq : k = fs.length := by omega
    subst heq; rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    rwa [← hFsL] at hNew

public theorem brep_vk_step_pack_faces_wp (Γ : Env)
    (hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec) :
    ∀ xs m Q X, brepVkStepPackFacesSpec xs m Q X →
      Func.wp Γ brep_vk_step_pack_faces.body xs m Q X := by
  dsimp only [brep_vk_step_pack_faces]
  rintro ⟨hdrPtr, bufsPtr, sbufsPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, vCap, eCap, hCap, lCap, fCap, mCap, descPtr, verts, edges, hes, loops, R,
     hWf, hVLenE, hELenE, hHLenE, hLLenE, hNfCap, hm0, hRoR, hQ⟩
  have ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs0, hWs0, lWs0, mStat,
    hvC, heC, hhC, hlC, hfC, hmC, hVLCap, hELCap, hHLCap, hLLCap, hvL0, hhL0, hlL0,
    hVEq0, hHEq0, hLEq0, hStat, hmSt0, lvP, lfP, hLdV, hShStat⟩ := sf_faces_unpack hm0 hRoR
  have hWfSave := hWf
  rcases hWf with ⟨hVLen, hSLen, hFLen, hLLen, hHLen, _, hNvMax, _, hNsMax, hNfGe1, hNfMax,
    _, hNlMax, _, hNhMax, _, _, hNshGe1, hNshLeNf, _, _, hSAll, hFAll, hLAll, hHAll, _, _⟩
  unfold vkPolyMaxCount at hNvMax hNsMax hNfMax hNlMax
  unfold vkPolyMaxHes at hNhMax
  rcases hShStat with ⟨_, ssPtr, sfPtr, slPtr, shPtr, hHdrRo, _, _, _, _, _,
    _, _, lssP, _, lsfP, _, lslP, _, lshP, _, _, _, _, _, _, _, hSSRo, hSFRo, hSLRo, hSHRo⟩
  rcases hHdrRo with ⟨_, _, _, _, _, _, _, _, _, _, lNfH, _, _, _, lNshH, _⟩
  have hPackErr : ∀ (rc : BitVec 64) (fs : List VkPolyStepFaceModel) (ml : Mem 64),
      (rc = 4#64 ∨ rc = 6#64) → fs.length ≤ fCap →
      (VkPolyStepFaceArrayAt fPtr fs ⋆
       VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length) ⋆
       Eq mStat) ml → Q (rc, ()) ml := fun rc fs ml hRc hFL hml =>
    hQ rc ml (by
      rcases hRc with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
      (fun h => by rcases hRc with rfl | rfl <;> cases h)
      (fun _ => sf_faces_pack_err hvC heC hhC hlC hfC hmC hELCap hFL hvL0 hhL0 hlL0 hStat hml)
  dsimp only [Func.wp, brep_vk_step_pack_faces_body]
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lNfH)
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmSt0 lNshH)
  have hmInit : (VkPolyStepFaceArrayAt fPtr [] ⋆
      VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * ([] : List VkPolyStepFaceModel).length))
        (fCap - ([] : List VkPolyStepFaceModel).length) ⋆ Eq mStat) m := by
    simp only [VkPolyStepFaceArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      Nat.sub_zero, emp_sep]; exact hmSt0
  -- Main face loop `while (f < nf)`
  floop_inv (inv := fun (f, ()) ml => f.toNat ≤ sh.hdr.nFaces ∧
      ∃ fs : List VkPolyStepFaceModel, fs.length = f.toNat ∧
        (∀ (k : Nat) (hk : k < fs.length),
          let fc := fs[k]'hk
          fc.faceId = k ∧ fc.sheetId < sh.hdr.nShells ∧ fc.surfKind = 1 ∧ fc.orient = 1 ∧
          1 ≤ fc.loopCnt ∧ fc.loopStart ≤ loops.length ∧ fc.loopCnt ≤ loops.length - fc.loopStart ∧
          (fc.axXUm ≠ 0 ∨ fc.axYUm ≠ 0 ∨ fc.axZUm ≠ 0) ∧
          (fc.refXUm ≠ 0 ∨ fc.refYUm ≠ 0 ∨ fc.refZUm ≠ 0) ∧
          fc.axXUm * fc.refXUm + fc.axYUm * fc.refYUm + fc.axZUm * fc.refZUm = 0) ∧
        (VkPolyStepFaceArrayAt fPtr fs ⋆
         VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length) ⋆
         Eq mStat) ml)
    (μ := fun (f, ()) => sh.hdr.nFaces - f.toNat)
  · fjump; exact ⟨Nat.zero_le _, [], rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), hmInit⟩
  rename_i mlF ihF hfLe fs hFsL hFsOk hmF
  constructor
  · intro hcFLt; dsimp only [Arg.val] at hcFLt
    have hfLt : f.toNat < sh.hdr.nFaces := by
      have := vkPoly_ult_true hcFLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
    have ⟨_, _, _, _, lsid, lflp, lnlp, _⟩ := hSFRo f.toNat (by omega)
    have ⟨hSidLt, hNlpGe1, hFlpLe, hNlpLe, _, _, _⟩ := hFAll f.toNat (by omega)
    let sidN := (sh.faces[f.toNat]'(by omega)).surfId
    have ⟨_, _, _, _, _, _, _, _, lsk, lsp0, lsp1, lsp2, _, lsor, lst0, _⟩ := hSSRo sidN (by omega)
    have ⟨_, hOrEq, _, _, hTagSh, hPlBnd⟩ := hSAll sidN (by omega)
    have hFB := sf_mul_stride sfPtr f 32
    have hSB : ssPtr + BitVec.ofNat 64 sidN * 64 = ssPtr + BitVec.ofNat 64 (64 * sidN) := by
      rw [sf_mul_stride, vkPoly_bv64_ofNat_toNat (by omega)]; rfl
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmF lssP)
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmF lsfP)
    apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hFB]; exact lsid))
    apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hSB]; exact lsk))
    apply sf_wp_cmp_jnz
    · intro _; exact hPackErr 4#64 fs mlF (Or.inl rfl) (by omega) hmF
    intro hcPl
    have hSk0 : (sh.surfs[sidN]'(by omega)).kind = vkPolySurfPlane := by
      have h := vkPoly_ne_false hcPl; have h2 := congrArg BitVec.toNat h
      rw [vkPoly_bv64_ofNat_toNat (by have := (hSAll sidN (by omega)).1; omega)] at h2
      exact h2
    have ⟨hp0Lo, hp0Hi, hp1Lo, hp1Hi, hp2Lo, hp2Hi, hPNz, _, _⟩ := hPlBnd hSk0
    unfold vkPolyCoordBound at hp0Lo hp0Hi hp1Lo hp1Hi hp2Lo hp2Hi
    apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hSB]; exact lsp0))
    apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hSB]; exact lsp1))
    apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hSB]; exact lsp2))
    -- `if (sf->orient < 0) { pa = -pa; pb = -pb; pc = -pc; }`
    intro Jor ⟨hJor, _⟩
    suffices hOr : ∀ pa pb pc : BitVec 64,
        -262144 ≤ pa.toInt ∧ pa.toInt ≤ 262144 ∧ -262144 ≤ pb.toInt ∧ pb.toInt ≤ 262144 ∧
        -262144 ≤ pc.toInt ∧ pc.toInt ≤ 262144 ∧ (pa.toInt ≠ 0 ∨ pb.toInt ≠ 0 ∨ pc.toInt ≠ 0) →
        Jor.1 (pa, pb, pc, ()) mlF by
      have hp0I : (BitVec.ofInt 64 (sh.surfs[sidN]'(by omega)).p0).toInt =
          (sh.surfs[sidN]'(by omega)).p0 := vkPoly_bv64_ofInt_toInt (by unfold vkPolyInI64; omega)
      have hp1I : (BitVec.ofInt 64 (sh.surfs[sidN]'(by omega)).p1).toInt =
          (sh.surfs[sidN]'(by omega)).p1 := vkPoly_bv64_ofInt_toInt (by unfold vkPolyInI64; omega)
      have hp2I : (BitVec.ofInt 64 (sh.surfs[sidN]'(by omega)).p2).toInt =
          (sh.surfs[sidN]'(by omega)).p2 := vkPoly_bv64_ofInt_toInt (by unfold vkPolyInI64; omega)
      apply sf_add_vi; dsimp only
      apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hSB]; exact lsor))
      apply sf_wp_cmp_jnz
      · intro _; apply sf_sub_iv; dsimp only; apply sf_sub_iv; dsimp only
        apply sf_sub_iv; dsimp only; refine hOr _ _ _ ?_; dsimp only [Arg.val]
        rw [sf_neg_toInt (by omega) (by omega), sf_neg_toInt (by omega) (by omega),
          sf_neg_toInt (by omega) (by omega), hp0I, hp1I, hp2I]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · intro _; refine hOr _ _ _ ?_; dsimp only [Arg.val]; rw [hp0I, hp1I, hp2I]
        exact ⟨hp0Lo, hp0Hi, hp1Lo, hp1Hi, hp2Lo, hp2Hi, hPNz⟩
    intro pa pb pc ⟨hpaLo, hpaHi, hpbLo, hpbHi, hpcLo, hpcHi, hPbcNz⟩
    apply hJor; clear hJor
    -- `aa = |pa|`, `ab = |pb|`, `ac = |pc|`
    intro Jaa ⟨hJaa, _⟩
    suffices hAa : ∀ aa : BitVec 64, aa.toNat = pa.toInt.natAbs ∧ aa.toNat ≤ 262144 →
        Jaa.1 (aa, ()) mlF by
      have hA := sf_abs_toNat (x := pa) (B := 262144) (by decide) hpaLo hpaHi
      apply sf_wp_cmp_jnz
      · intro hlt; apply sf_sub_iv; dsimp only
        have hs : pa.slt 0#64 = true := by simpa [liftCmp, CmpOp.evalBits] using hlt
        simp only [hs, ↓reduceIte] at hA; exact hAa _ hA
      · intro hge
        have hs : pa.slt 0#64 = false := by simpa [liftCmp, CmpOp.evalBits] using hge
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hA; exact hAa _ hA
    intro aa ⟨haaEq, haaLe⟩; apply hJaa; clear hJaa
    intro Jab ⟨hJab, _⟩
    suffices hAb : ∀ ab : BitVec 64, ab.toNat = pb.toInt.natAbs ∧ ab.toNat ≤ 262144 →
        Jab.1 (ab, ()) mlF by
      have hB := sf_abs_toNat (x := pb) (B := 262144) (by decide) hpbLo hpbHi
      apply sf_wp_cmp_jnz
      · intro hlt; apply sf_sub_iv; dsimp only
        have hs : pb.slt 0#64 = true := by simpa [liftCmp, CmpOp.evalBits] using hlt
        simp only [hs, ↓reduceIte] at hB; exact hAb _ hB
      · intro hge
        have hs : pb.slt 0#64 = false := by simpa [liftCmp, CmpOp.evalBits] using hge
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hB; exact hAb _ hB
    intro ab ⟨habEq, habLe⟩; apply hJab; clear hJab
    intro Jac ⟨hJac, _⟩
    suffices hAc : ∀ ac : BitVec 64, ac.toNat = pc.toInt.natAbs ∧ ac.toNat ≤ 262144 →
        Jac.1 (ac, ()) mlF by
      have hC := sf_abs_toNat (x := pc) (B := 262144) (by decide) hpcLo hpcHi
      apply sf_wp_cmp_jnz
      · intro hlt; apply sf_sub_iv; dsimp only
        have hs : pc.slt 0#64 = true := by simpa [liftCmp, CmpOp.evalBits] using hlt
        simp only [hs, ↓reduceIte] at hC; exact hAc _ hC
      · intro hge
        have hs : pc.slt 0#64 = false := by simpa [liftCmp, CmpOp.evalBits] using hge
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hC; exact hAc _ hC
    intro ac ⟨hacEq, hacLe⟩; apply hJac; clear hJac
    -- `g = gcd(aa, gcd(ab, ac))`
    apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
    apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
    let gN := vkPolyGcdNat aa.toNat (vkPolyGcdNat ab.toNat ac.toNat)
    have ⟨hgBvToNat, hgPos, hMxGe1, hMxLe, haM, hbM, hcM, hNzM⟩ :=
      sf_gcd_bounds haaLe habLe hacLe (by omega)
    -- `if (g > 1) { aa /= g; ab /= g; ac /= g; }`
    intro Jg ⟨hJg, _⟩
    suffices hGg : ∀ a1 b1 c1 : BitVec 64,
        a1.toNat = (if gN > 1 then aa.toNat / gN else aa.toNat) ∧
        b1.toNat = (if gN > 1 then ab.toNat / gN else ab.toNat) ∧
        c1.toNat = (if gN > 1 then ac.toNat / gN else ac.toNat) → Jg.1 (a1, b1, c1, ()) mlF by
      apply sf_wp_cmp_jnz
      · intro hcG1
        have hgGt1 : gN > 1 := by
          have := vkPoly_ugt_true hcG1; rw [hgBvToNat] at this; exact this
        have hgNe0 : BitVec.ofNat 64 (vkPolyGcdNat aa.toNat
            (BitVec.ofNat 64 (vkPolyGcdNat ab.toNat ac.toNat)).toNat) ≠ 0#64 := fun h0 => by
          have := congrArg BitVec.toNat h0; rw [hgBvToNat] at this; change gN = 0 at this; omega
        apply sf_udiv_vv hgNe0; dsimp only; apply sf_udiv_vv hgNe0; dsimp only
        apply sf_udiv_vv hgNe0; dsimp only; refine hGg _ _ _ ?_; dsimp only [Arg.val]
        simp only [BitVec.toNat_udiv, hgBvToNat, hgGt1, ↓reduceIte]; exact ⟨rfl, rfl, rfl⟩
      · intro hcGLe1
        have hgLe1 : ¬ gN > 1 := by
          have := vkPoly_ugt_false hcGLe1; rw [hgBvToNat] at this; exact this
        refine hGg _ _ _ ?_; dsimp only [Arg.val]
        simp only [hgLe1, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    intro a1 b1 c1 ⟨ha1Eq, hb1Eq, hc1Eq⟩; apply hJg; clear hJg
    intro Jm1 ⟨hJm1, _⟩
    suffices hM1 : ∀ m1 : BitVec 64, m1.toNat = max a1.toNat b1.toNat → Jm1.1 (m1, ()) mlF by
      apply sf_wp_cmp_vv_jnz
      · intro hgt; have := vkPoly_ugt_true hgt; dsimp only at this; exact hM1 b1 (by omega)
      · intro hle; have := vkPoly_ugt_false hle; dsimp only at this; exact hM1 a1 (by omega)
    intro m1 hm1Eq; apply hJm1; clear hJm1
    intro Jm2 ⟨hJm2, _⟩
    suffices hM2 : ∀ mx : BitVec 64, mx.toNat = max (max a1.toNat b1.toNat) c1.toNat →
        Jm2.1 (mx, ()) mlF by
      apply sf_wp_cmp_vv_jnz
      · intro hgt; have := vkPoly_ugt_true hgt; dsimp only at this; exact hM2 c1 (by omega)
      · intro hle; have := vkPoly_ugt_false hle; dsimp only at this; exact hM2 m1 (by omega)
    intro mx hmxEq; apply hJm2; clear hJm2
    have hMxEqN : mx.toNat = max (max (if gN > 1 then aa.toNat / gN else aa.toNat)
        (if gN > 1 then ab.toNat / gN else ab.toNat))
        (if gN > 1 then ac.toNat / gN else ac.toNat) := by rw [hmxEq, ha1Eq, hb1Eq, hc1Eq]
    intro Jsc ⟨hJsc, _⟩
    suffices hSc : ∀ a2 b2 c2 : BitVec 64,
        a2.toNat ≤ 1000000 ∧ b2.toNat ≤ 1000000 ∧ c2.toNat ≤ 1000000 ∧
        (0 < a2.toNat ∨ 0 < b2.toNat ∨ 0 < c2.toNat) → Jsc.1 (a2, b2, c2, ()) mlF by
      apply sf_wp_cmp_jnz
      · intro _
        have hMxGe1' : 1 ≤ mx.toNat := hMxEqN ▸ hMxGe1
        have hMxNe0 : mx ≠ 0#64 := fun h0 => by rw [h0] at hMxGe1'; change 1 ≤ 0 at hMxGe1'; omega
        apply sf_wp_cmp_jnz
        · intro _
          apply sf_udiv_iv hMxNe0; dsimp only; apply sf_mul_vv; dsimp only
          apply sf_mul_vv; dsimp only; apply sf_mul_vv; dsimp only
          have hDivN : ((1000000 : BitVec 64) / mx).toNat = 1000000 / mx.toNat := by
            rw [BitVec.toNat_udiv]; rfl
          have haM' : (if gN > 1 then aa.toNat / gN else aa.toNat) * (1000000 / mx.toNat) ≤
              1000000 := by rw [hMxEqN]; exact haM
          have hbM' : (if gN > 1 then ab.toNat / gN else ab.toNat) * (1000000 / mx.toNat) ≤
              1000000 := by rw [hMxEqN]; exact hbM
          have hcM' : (if gN > 1 then ac.toNat / gN else ac.toNat) * (1000000 / mx.toNat) ≤
              1000000 := by rw [hMxEqN]; exact hcM
          have hA2N : (a1 * ((1000000 : BitVec 64) / mx)).toNat =
              (if gN > 1 then aa.toNat / gN else aa.toNat) * (1000000 / mx.toNat) := by
            rw [BitVec.toNat_mul, hDivN, ha1Eq,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt haM' (by decide))]
          have hB2N : (b1 * ((1000000 : BitVec 64) / mx)).toNat =
              (if gN > 1 then ab.toNat / gN else ab.toNat) * (1000000 / mx.toNat) := by
            rw [BitVec.toNat_mul, hDivN, hb1Eq,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbM' (by decide))]
          have hC2N : (c1 * ((1000000 : BitVec 64) / mx)).toNat =
              (if gN > 1 then ac.toNat / gN else ac.toNat) * (1000000 / mx.toNat) := by
            rw [BitVec.toNat_mul, hDivN, hc1Eq,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcM' (by decide))]
          refine hSc _ _ _ ?_; dsimp only [Arg.val]; rw [hA2N, hB2N, hC2N, hMxEqN]
          exact ⟨haM, hbM, hcM, hNzM⟩
        · intro hNotLe
          have := vkPoly_ule_false hNotLe; rw [hMxEqN] at this; exact absurd hMxLe this
      · intro hNotGt
        have hMxGe1' : 1 ≤ mx.toNat := hMxEqN ▸ hMxGe1
        have := vkPoly_ugt_false hNotGt; change ¬ 0 < mx.toNat at this; omega
    intro a2 b2 c2 ⟨ha2Le, hb2Le, hc2Le, hNz2⟩; apply hJsc; clear hJsc gN hgBvToNat hgPos
      hMxGe1 hMxLe haM hbM hcM hNzM ha1Eq hb1Eq hc1Eq hm1Eq hmxEq hMxEqN haaEq haaLe habEq habLe
      hacEq hacLe
    intro Jax ⟨hJax, _⟩
    suffices hAx : ∀ axx : BitVec 64,
        -1000000 ≤ axx.toInt ∧ axx.toInt ≤ 1000000 ∧ (0 < a2.toNat → axx.toInt ≠ 0) →
        Jax.1 (axx, ()) mlF by
      apply sf_wp_cmp_jnz
      · intro _; apply sf_sub_iv; dsimp only; exact hAx _ (sf_restore_toInt true ha2Le)
      · intro _; exact hAx _ (sf_restore_toInt false ha2Le)
    intro axx ⟨haxxLo, haxxHi, haxxNz⟩; apply hJax; clear hJax
    intro Jay ⟨hJay, _⟩
    suffices hAy : ∀ axy : BitVec 64,
        -1000000 ≤ axy.toInt ∧ axy.toInt ≤ 1000000 ∧ (0 < b2.toNat → axy.toInt ≠ 0) →
        Jay.1 (axy, ()) mlF by
      apply sf_wp_cmp_jnz
      · intro _; apply sf_sub_iv; dsimp only; exact hAy _ (sf_restore_toInt true hb2Le)
      · intro _; exact hAy _ (sf_restore_toInt false hb2Le)
    intro axy ⟨haxyLo, haxyHi, haxyNz⟩; apply hJay; clear hJay
    intro Jaz ⟨hJaz, _⟩
    suffices hAz : ∀ axz : BitVec 64,
        -1000000 ≤ axz.toInt ∧ axz.toInt ≤ 1000000 ∧ (0 < c2.toNat → axz.toInt ≠ 0) →
        Jaz.1 (axz, ()) mlF by
      apply sf_wp_cmp_jnz
      · intro _; apply sf_sub_iv; dsimp only; exact hAz _ (sf_restore_toInt true hc2Le)
      · intro _; exact hAz _ (sf_restore_toInt false hc2Le)
    intro axz ⟨haxzLo, haxzHi, haxzNz⟩; apply hJaz; clear hJaz
    have hAxNz : axx.toInt ≠ 0 ∨ axy.toInt ≠ 0 ∨ axz.toInt ≠ 0 := by
      rcases hNz2 with h | h | h
      · exact Or.inl (haxxNz h)
      · exact Or.inr (Or.inl (haxyNz h))
      · exact Or.inr (Or.inr (haxzNz h))
    intro Jrf ⟨hJrf, _⟩
    suffices hRf : ∀ rfx rfy rfz : BitVec 64,
        (rfx.toInt ≠ 0 ∨ rfy.toInt ≠ 0 ∨ rfz.toInt ≠ 0) ∧
        axx.toInt * rfx.toInt + axy.toInt * rfy.toInt + axz.toInt * rfz.toInt = 0 →
        Jrf.1 (rfx, rfy, rfz, ()) mlF by
      intro Jth ⟨hJth, _⟩
      have hThen : (axx.toInt ≠ 0 ∨ axy.toInt ≠ 0) → Jth.1 () mlF := fun hNzXY => hJth () mlF (by
        apply sf_sub_iv; dsimp only; refine hRf ((0 : BitVec 64) - axy) axx 0#64 ⟨?_, ?_⟩
        · rw [sf_neg_toInt (by omega) (by omega)]; omega
        · rw [sf_neg_toInt (by omega) (by omega), show (0#64 : BitVec 64).toInt = 0 from rfl]
          have h1 : axx.toInt * -axy.toInt = -(axx.toInt * axy.toInt) := Int.mul_neg _ _
          have h2 : axy.toInt * axx.toInt = axx.toInt * axy.toInt := Int.mul_comm _ _
          rw [h1, h2, Int.mul_zero]; omega)
      apply sf_wp_cmp_jnz
      · intro hcXNe
        exact hThen (Or.inl fun h0 => vkPoly_ne_true hcXNe (BitVec.eq_of_toInt_eq h0))
      intro hcXEq; apply sf_wp_cmp_jnz
      · intro hcYNe
        exact hThen (Or.inr fun h0 => vkPoly_ne_true hcYNe (BitVec.eq_of_toInt_eq h0))
      intro hcYEq
      have hX0 : axx.toInt = 0 := congrArg BitVec.toInt (vkPoly_ne_false hcXEq)
      have hY0 : axy.toInt = 0 := congrArg BitVec.toInt (vkPoly_ne_false hcYEq)
      refine hRf 1000000 0 0 ⟨Or.inl (by decide), ?_⟩
      rw [hX0, hY0, show (0 : BitVec 64).toInt = 0 from rfl]; simp
    intro rfx rfy rfz ⟨hRfNz, hOrth⟩; apply hJrf; clear hJrf haxxLo haxxHi haxxNz haxyLo haxyHi
      haxyNz haxzLo haxzHi haxzNz ha2Le hb2Le hc2Le hNz2; dsimp only
    have ⟨hFlpLt, hFlpL, hFlp32, hNlp32, hNlpG1, hFlpLe', hNlpLe', hLpB, hRestT⟩ :=
      sf_face_topo_bounds (slPtr := slPtr) (shPtr := shPtr) hWfSave
        (hVLenE ▸ hVLCap) (hFLen.symm ▸ hfLt)
    let flpN := (sh.faces[f.toNat]'(hFLen.symm ▸ hfLt)).firstLoop
    let nlpN := (sh.faces[f.toNat]'(hFLen.symm ▸ hfLt)).nLoops
    have ⟨_, _, _, _, _, lFstHe, _, _⟩ := hSLRo flpN hFlpL
    have ⟨hFheLt, hFheL, hHeB, hV0T⟩ := hRestT hFlpL
    let fheN := (sh.loops[flpN]'hFlpL).firstHe
    have ⟨_, _, _, _, _, _, lv0O, _, _, _, _, _⟩ := hSHRo fheN hFheL
    have ⟨_, hVOrigCap⟩ := hV0T hFheL; let vOrig := (sh.hes[fheN]'hFheL).v0
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmF lshP); apply sf_add_vi
    dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmF lslP); apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF lsfP); apply sf_mul_vi; dsimp only; apply sf_add_vv
    dsimp only; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hFB]; exact lflp)); apply sf_mul_vi
    dsimp only; apply sf_add_vv; dsimp only; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hLpB]; exact lFstHe)); apply sf_mul_vi
    dsimp only; apply sf_add_vv; dsimp only
    apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hHeB]; exact lv0O))
    intro Jsh ⟨hJsh, _⟩
    suffices hSh : ∀ shId : BitVec 64, shId.toNat < sh.hdr.nShells → Jsh.1 (shId, ()) mlF by
      have hNsh64 : sh.hdr.nShells < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans hNshLeNf hNfMax) (by decide)
      apply sf_wp_cmp_jnz
      · intro hcGt1
        have hGt1 : sh.hdr.nShells > 1 := by
          have := vkPoly_ugt_true hcGt1; rw [vkPoly_bv64_ofNat_toNat hNsh64] at this; exact this
        apply sf_add_vi; dsimp only
        apply vkPoly_wp_load64 (vkPoly_load_eq hmF (by rw [hSB]; exact lst0))
        have hTg := hTagSh hGt1
        exact hSh _ (by
          dsimp only [Arg.val]; rw [vkPoly_bv64_ofNat_toNat (Nat.lt_trans hTg hNsh64)]; exact hTg)
      · intro _; exact hSh 0#64 (Nat.lt_of_lt_of_le Nat.zero_lt_one hNshGe1)
    intro shId hShIdLt; apply hJsh; clear hJsh; dsimp only
    let ox := vWs0.getD (4 * vOrig + 1) 0#64; let oy := vWs0.getD (4 * vOrig + 2) 0#64
    let oz := vWs0.getD (4 * vOrig + 3) 0#64
    let newF : VkPolyStepFaceModel :=
      ⟨f.toNat, shId.toNat, 1, 1, flpN, nlpN, ox.toInt, oy.toInt, oz.toInt,
       axx.toInt, axy.toInt, axz.toInt, rfx.toInt, rfy.toInt, rfz.toInt, 0, 0, 0, 0⟩
    have hFsLtCap : fs.length < fCap := hFsL ▸ Nat.lt_of_lt_of_le hfLt hNfCap
    have hF32B : f.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le hfLt (Nat.le_trans hNfMax (by decide))
    have hSh32B : shId.toNat < 2 ^ 32 :=
      Nat.lt_trans hShIdLt (Nat.lt_of_le_of_lt (Nat.le_trans hNshLeNf hNfMax) (by decide))
    have ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
      hmMrg, lf1, lf2, lf3, lf4, lsf4, lflp4, lf5, lsf5, lnlp5, lf6, lv6, lox6, lf7, lv7, loy7,
      lf8, lv8, loz8, lf9, lf10, lf11, lf12, lf13, lf14, lf15, lf16, lf17, lf18⟩ :=
      sf_face_prep (ox := ox) (oy := oy) (oz := oz) (axx := axx) (axy := axy) (axz := axz)
        (rfx := rfx) (rfy := rfy) (rfz := rfz) (flpN := flpN) (nlpN := nlpN) (vOrig := vOrig)
        hFsL hFsLtCap hF32B hSh32B hFlp32 hNlp32 lfP lvP lsfP (by rw [hFB]; exact lflp)
        (by rw [hFB]; exact lnlp) (hLdV vOrig 1 hVOrigCap (by decide))
        (hLdV vOrig 2 hVOrigCap (by decide)) (hLdV vOrig 3 hVOrigCap (by decide)) hmF
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmF lfP)
    apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only; apply sf_trunc64_32; dsimp only
    apply sf_wp_store32 s1; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lf1
    apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only; apply sf_trunc64_32; dsimp only
    apply sf_add_vi; dsimp only; apply sf_wp_store32 s2; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 lf2; apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only
    apply sf_add_vi; dsimp only; apply sf_wp_store32 s3; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 lf3; apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only
    apply sf_add_vi; dsimp only; apply sf_wp_store32 s4; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 lf4; apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lsf4; apply sf_mul_vi; dsimp only
    apply sf_add_vv; dsimp only; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lflp4
    apply sf_trunc64_32; dsimp only; apply sf_add_vi; dsimp only; apply sf_wp_store32 s5
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lf5; apply sf_mul_vi; dsimp only
    apply sf_add_vv; dsimp only; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lsf5
    apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 lnlp5; apply sf_trunc64_32; dsimp only; apply sf_add_vi; dsimp only
    apply sf_wp_store32 s6; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lf6
    apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only; apply vkPoly_wp_load64 lv6
    apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 lox6; apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 s7
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lf7; apply sf_mul_vi; dsimp only
    apply sf_add_vv; dsimp only; apply vkPoly_wp_load64 lv7; apply sf_mul_vi; dsimp only
    apply sf_add_vv; dsimp only; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 loy7
    apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 s8; apply sf_add_vi; dsimp only
    apply vkPoly_wp_load64 lf8; apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only
    apply vkPoly_wp_load64 lv8; apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only
    apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 loz8; apply sf_add_vi; dsimp only
    apply vkPoly_wp_store64 s9
    apply sf_wp_stFaceField lf9 s10; apply sf_wp_stFaceField lf10 s11
    apply sf_wp_stFaceField lf11 s12; apply sf_wp_stFaceField lf12 s13
    apply sf_wp_stFaceField lf13 s14; apply sf_wp_stFaceField lf14 s15
    apply sf_wp_stFaceField lf15 s16; apply sf_wp_stFaceField lf16 s17
    apply sf_wp_stFaceField lf17 s18; apply sf_wp_stFaceField lf18 s19
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have hNf64 : sh.hdr.nFaces < 2 ^ 64 := Nat.lt_of_le_of_lt hNfMax (by decide)
    have hIncF := vkPoly_bv64_add1_toNat (x := f) (Nat.lt_of_le_of_lt hfLt hNf64)
    apply ihF (f + 1, ()) _ (sf_inc_dec hfLt hNf64)
    refine ⟨sf_inc_le hfLt hNf64, fs ++ [newF],
      by rw [List.length_append, List.length_singleton, hFsL, hIncF],
      sf_face_snoc_ok hFsL hFsOk
        ⟨rfl, hShIdLt, rfl, rfl, hNlpG1, hLLenE.symm ▸ hFlpLe', hLLenE.symm ▸ hNlpLe',
          hAxNz, hRfNz, hOrth⟩, hmMrg⟩
  -- Main face loop done; check multi-sheet coverage `if (nsh > 1)`
  intro hcFGe; dsimp only [Arg.val] at hcFGe
  have hfEq : f.toNat = sh.hdr.nFaces := by
    have := vkPoly_ult_false hcFGe; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hRetOk : Q (1#64, ()) mlF := by
    refine hQ 1#64 mlF (Or.inl rfl) (fun _ => ?_) (fun h => absurd rfl h)
    refine ⟨fs, by omega, hFsOk, vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs0, hWs0, lWs0,
      hvL0, hhL0, hlL0, hVEq0, hHEq0, hLEq0, ?_⟩
    have hA := vkPoly_sep_eq_weaken hStat (by fperm hmF :
      ((VkPolyStepFaceArrayAt fPtr fs ⋆
        VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length)) ⋆
        Eq mStat) mlF)
    fperm hA
  intro Jfin ⟨hJfin, _⟩
  have hDone : ∀ f', Jfin.1 (f', ()) mlF := fun f' => hJfin (f', ()) mlF hRetOk
  apply sf_wp_cmp_jnz
  · intro _
    floop_inv (inv := fun (f', si, ()) mlS => mlF = mlS ∧ si.toNat ≤ sh.hdr.nShells)
      (μ := fun (_, si, ()) => sh.hdr.nShells - si.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _⟩
    rename_i ihSi hsiLe
    constructor
    · intro hcSiLt; dsimp only [Arg.val] at hcSiLt
      have hsiLt : si.toNat < sh.hdr.nShells := by
        have := vkPoly_ult_true hcSiLt; rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
      floop_inv (inv := fun (fi, hasF, ()) mlFi => mlF = mlFi ∧ fi.toNat ≤ sh.hdr.nFaces)
        (μ := fun (fi, _, ()) => sh.hdr.nFaces - fi.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _⟩
      rename_i ihFi hfiLe
      constructor
      · intro hcFiLt; dsimp only [Arg.val] at hcFiLt
        have hfiLt : fi.toNat < sh.hdr.nFaces := by
          have := vkPoly_ult_true hcFiLt
          rw [vkPoly_bv64_ofNat_toNat (by omega)] at this; exact this
        have hLdSh : loadVal mlF i32 (fPtr + fi * 128 + 4) =
            some (BitVec.ofNat 32 (fs[fi.toNat]'(by omega)).sheetId) := by
          rw [sf_mul_stride]
          exact sf_face_arr_load_sheet (by omega) (by fperm hmF :
            (VkPolyStepFaceArrayAt fPtr fs ⋆
             (VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * fs.length)) (fCap - fs.length) ⋆
              Eq mStat)) mlF)
        intro Jhf ⟨hJhf, _⟩
        have hGoFi : ∀ hf', Jhf.1 (hf', ()) mlF := fun hf' => hJhf _ mlF (by
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          exact ihFi (fi + 1, hf', ()) mlF (sf_inc_dec hfiLt (by omega))
            ⟨rfl, sf_inc_le hfiLt (by omega)⟩)
        apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 (vkPoly_load_eq hmF lfP)
        apply sf_mul_vi; dsimp only; apply sf_add_vv; dsimp only; apply sf_add_vi; dsimp only
        apply sf_wp_load32 hLdSh; apply sf_zext32_64; dsimp only
        apply sf_wp_cmp_vv_jnz
        · intro _; exact hGoFi 1#64
        · intro _; exact hGoFi hasF
      intro _
      apply sf_wp_cmp_jnz
      · intro _; exact hPackErr 6#64 fs mlF (Or.inr rfl) (by omega) hmF
      intro _; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihSi (fi, si + 1, ()) mlF (sf_inc_dec hsiLt (by omega))
        ⟨rfl, sf_inc_le hsiLt (by omega)⟩
    intro _; exact hDone f'
  · intro _; exact hDone f

#assert_std3 brep_vk_step_pack_faces_wp

/-! ## 4. `44`: `brep_vk_pack_step_export_v2_wp` -/

private theorem sf_ve_weaken_slots {sbufsPtr descPtr : BitVec 64}
    {vCap eCap hCap lCap fCap mCap : Nat}
    {verts : List VkPolyStepVertModel} {edges : List VkPolyStepEdgeModel}
    {heMap : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges heMap ⋆
      VkPolyWordsBuf descPtr 12 ⋆ R) m) :
    (VkPolyStepPackSlots sbufsPtr descPtr vCap eCap hCap lCap fCap mCap ⋆ R) m := by
  have hm0 : (VkPolyStepVeAt sbufsPtr vCap eCap hCap lCap fCap mCap verts edges heMap ⋆
      (VkPolyWordsBuf descPtr 12 ⋆ R)) m := by fperm hm
  obtain ⟨mS, mDR, hu, hdj, ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
    hvC, heC, hhC, hlC, hfC, hmC, _, hEL, hvL, hhL, hlL, hmL, _, hmS⟩, hDR⟩ := sep_iff.mp hm0
  have h1 : ((VkPolyStepEdgeArrayAt ePtr edges ⋆
      VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length)) ⋆
      (array64 vPtr vWs ⋆ (array64 mPtr heMap ⋆
        (array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyStepFaceSlots fPtr fCap ⋆ R)))) m := by
    have h := sep_iff.mpr ⟨mS, mDR, hu, hdj, hmS, hDR⟩; fperm h
  obtain ⟨mE, m1, huE, hdjE, hEs, hR1⟩ := sep_iff.mp h1
  obtain ⟨mV, m2, huV, hdjV, hV, hR2⟩ := sep_iff.mp hR1
  obtain ⟨mM, m3, huM, hdjM, hM, hR3⟩ := sep_iff.mp hR2
  have hES : VkPolyStepEdgeSlots ePtr eCap mE := by
    have hW := sep_mono (fun _ hx => sf_edge_arr_weaken ePtr edges hx) hEs
    rw [sf_edge_slots_append, Nat.add_sub_cancel' hEL] at hW; exact hW
  have hAll : (VkPolyStepEdgeSlots ePtr eCap ⋆
      (VkPolyWordsBuf vPtr (4 * vCap) ⋆ (VkPolyWordsBuf mPtr mCap ⋆
        (array64 sbufsPtr
          [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
          , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
          , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
         VkPolyWordsBuf descPtr 12 ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
         VkPolyStepFaceSlots fPtr fCap ⋆ R)))) m :=
    sep_iff.mpr ⟨mE, m1, huE, hdjE, hES,
      sep_iff.mpr ⟨mV, m2, huV, hdjV, ⟨vWs, hvL, hV⟩,
        sep_iff.mpr ⟨mM, m3, huM, hdjM, ⟨heMap, hmL, hM⟩, hR3⟩⟩⟩
  have hSp : ((array64 sbufsPtr
      [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
      , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
      , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
     VkPolyWordsBuf descPtr 12 ⋆ VkPolyWordsBuf vPtr (4 * vCap) ⋆
     VkPolyStepEdgeSlots ePtr eCap ⋆ array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
     VkPolyStepFaceSlots fPtr fCap ⋆ VkPolyWordsBuf mPtr mCap) ⋆ R) m := by fperm hAll
  obtain ⟨mP, mR, huP, hdjP, hP, hR⟩ := sep_iff.mp hSp
  exact sep_iff.mpr ⟨mP, mR, huP, hdjP,
    ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, hWs, lWs, hvC, heC, hhC, hlC, hfC, hmC, hhL, hlL, hP⟩, hR⟩

private theorem sf_desc_write12 {sbufsPtr descPtr vPtr ePtr hPtr lPtr fPtr mPtr
      nvBv neBv nhBv nlBv nfBv nshBv flagsBv : BitVec 64}
    {vCap eCap hCap lCap fCap mCap : Nat} {R1 : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkPolyWordsBuf descPtr 12 ⋆
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆ R1)) m) :
    let m1 := storeMem m i64 descPtr vPtr
    let m2 := storeMem m1 i64 (descPtr + 8#64) nvBv
    let m3 := storeMem m2 i64 (descPtr + 16#64) ePtr
    let m4 := storeMem m3 i64 (descPtr + 24#64) neBv
    let m5 := storeMem m4 i64 (descPtr + 32#64) hPtr
    let m6 := storeMem m5 i64 (descPtr + 40#64) nhBv
    let m7 := storeMem m6 i64 (descPtr + 48#64) lPtr
    let m8 := storeMem m7 i64 (descPtr + 56#64) nlBv
    let m9 := storeMem m8 i64 (descPtr + 64#64) fPtr
    let m10 := storeMem m9 i64 (descPtr + 72#64) nfBv
    let m11 := storeMem m10 i64 (descPtr + 80#64) nshBv
    let m12 := storeMem m11 i64 (descPtr + 88#64) flagsBv
    loadVal m i64 sbufsPtr = some vPtr ∧
    loadVal m2 i64 (sbufsPtr + 16#64) = some ePtr ∧
    loadVal m4 i64 (sbufsPtr + 32#64) = some hPtr ∧
    loadVal m6 i64 (sbufsPtr + 48#64) = some lPtr ∧
    loadVal m8 i64 (sbufsPtr + 64#64) = some fPtr ∧
    storeOk m i64 descPtr ∧ storeOk m1 i64 (descPtr + 8#64) ∧
    storeOk m2 i64 (descPtr + 16#64) ∧ storeOk m3 i64 (descPtr + 24#64) ∧
    storeOk m4 i64 (descPtr + 32#64) ∧ storeOk m5 i64 (descPtr + 40#64) ∧
    storeOk m6 i64 (descPtr + 48#64) ∧ storeOk m7 i64 (descPtr + 56#64) ∧
    storeOk m8 i64 (descPtr + 64#64) ∧ storeOk m9 i64 (descPtr + 72#64) ∧
    storeOk m10 i64 (descPtr + 80#64) ∧ storeOk m11 i64 (descPtr + 88#64) ∧
    (array64 descPtr [vPtr, nvBv, ePtr, neBv, hPtr, nhBv, lPtr, nlBv, fPtr, nfBv, nshBv, flagsBv] ⋆
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆ R1)) m12 := by
  obtain ⟨mD, mRest, hu, hdj, ⟨dWs, hDL, hD⟩, hRest⟩ := sep_iff.mp hm
  have hm0 : (array64 descPtr dWs ⋆
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆ R1)) m :=
    sep_iff.mpr ⟨mD, mRest, hu, hdj, hD, hRest⟩
  have ⟨s1, hm1⟩ := vkPoly_stBase vPtr (by omega) hm0
  have ⟨s2, hm2⟩ := vkPoly_stIdx 1 nvBv (by simp [hDL]) hm1
  have ⟨s3, hm3⟩ := vkPoly_stIdx 2 ePtr (by simp [hDL]) hm2
  have ⟨s4, hm4⟩ := vkPoly_stIdx 3 neBv (by simp [hDL]) hm3
  have ⟨s5, hm5⟩ := vkPoly_stIdx 4 hPtr (by simp [hDL]) hm4
  have ⟨s6, hm6⟩ := vkPoly_stIdx 5 nhBv (by simp [hDL]) hm5
  have ⟨s7, hm7⟩ := vkPoly_stIdx 6 lPtr (by simp [hDL]) hm6
  have ⟨s8, hm8⟩ := vkPoly_stIdx 7 nlBv (by simp [hDL]) hm7
  have ⟨s9, hm9⟩ := vkPoly_stIdx 8 fPtr (by simp [hDL]) hm8
  have ⟨s10, hm10⟩ := vkPoly_stIdx 9 nfBv (by simp [hDL]) hm9
  have ⟨s11, hm11⟩ := vkPoly_stIdx 10 nshBv (by simp [hDL]) hm10
  have ⟨s12, hm12⟩ := vkPoly_stIdx 11 flagsBv (by simp [hDL]) hm11
  have hListEq : ((((((((((((dWs.set 0 vPtr).set 1 nvBv).set 2 ePtr).set 3 neBv).set
      4 hPtr).set 5 nhBv).set 6 lPtr).set 7 nlBv).set 8 fPtr).set 9 nfBv).set
      10 nshBv).set 11 flagsBv) =
      [vPtr, nvBv, ePtr, neBv, hPtr, nhBv, lPtr, nlBv, fPtr, nfBv, nshBv, flagsBv] := by
    rcases dWs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ |
      ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hDL
    rfl
  rw [hListEq] at hm12
  exact ⟨vkPoly_load_arr_base (by simp) (vkPoly_sep_swap hm0),
    vkPoly_load_arr_idx 2 (by simp) (vkPoly_sep_swap hm2),
    vkPoly_load_arr_idx 4 (by simp) (vkPoly_sep_swap hm4),
    vkPoly_load_arr_idx 6 (by simp) (vkPoly_sep_swap hm6),
    vkPoly_load_arr_idx 8 (by simp) (vkPoly_sep_swap hm8),
    s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, hm12⟩

private theorem sf_pack_out_final {sbufsPtr descPtr vPtr ePtr hPtr lPtr fPtr mPtr
      nvBv neBv nhBv nlBv nfBv nshBv flagsBv : BitVec 64}
    {vCap eCap hCap lCap fCap mCap nSheets flags : Nat}
    {verts : List VkPolyStepVertModel} {edges : List VkPolyStepEdgeModel}
    {hes : List VkPolyStepHeModel} {loops : List VkPolyStepLoopModel}
    {faces : List VkPolyStepFaceModel} {vWs : List (BitVec 64)}
    {hWs lWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hNv : nvBv = BitVec.ofNat 64 verts.length) (hNe : neBv = BitVec.ofNat 64 edges.length)
    (hNh : nhBv = BitVec.ofNat 64 hes.length) (hNl : nlBv = BitVec.ofNat 64 loops.length)
    (hNf : nfBv = BitVec.ofNat 64 faces.length) (hNsh : nshBv = BitVec.ofNat 64 nSheets)
    (hFl : flagsBv = BitVec.ofNat 64 flags)
    (hVC : verts.length ≤ vCap) (hEC : edges.length ≤ eCap) (hHC : hes.length ≤ hCap)
    (hLC : loops.length ≤ lCap) (hFC : faces.length ≤ fCap)
    (hvL : vWs.length = 4 * vCap) (hhL : hWs.length = 4 * hCap) (hlL : lWs.length = 4 * lCap)
    (hVEq : verts = (List.range verts.length).map (fun i =>
      ⟨(vWs.getD (4 * i) 0#64).toNat, (vWs.getD (4 * i + 1) 0#64).toInt,
       (vWs.getD (4 * i + 2) 0#64).toInt, (vWs.getD (4 * i + 3) 0#64).toInt⟩))
    (hHEq : hes = (List.range hes.length).map (fun i =>
      ⟨(hWs.getD (4 * i) 0#32).toNat, (hWs.getD (4 * i + 1) 0#32).toNat,
       (hWs.getD (4 * i + 2) 0#32).toNat, (hWs.getD (4 * i + 3) 0#32).toNat⟩))
    (hLEq : loops = (List.range loops.length).map (fun i =>
      ⟨(lWs.getD (4 * i) 0#32).toNat, (lWs.getD (4 * i + 1) 0#32).toNat,
       (lWs.getD (4 * i + 2) 0#32).toNat, (lWs.getD (4 * i + 3) 0#32).toNat⟩))
    (hmFin : (array64 descPtr
        [ vPtr, nvBv, ePtr, neBv, hPtr, nhBv, lPtr, nlBv, fPtr, nfBv, nshBv, flagsBv ] ⋆
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
       (array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
        VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
        array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
        VkPolyStepFaceArrayAt fPtr faces ⋆
        VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * faces.length)) (fCap - faces.length) ⋆
        VkPolyWordsBuf mPtr mCap ⋆ R))) m) :
    (VkPolyStepPackOutAt sbufsPtr descPtr vCap eCap hCap lCap fCap mCap
      verts edges hes loops faces nSheets flags ⋆ R) m := by
  subst hNv; subst hNe; subst hNh; subst hNl; subst hNf; subst hNsh; subst hFl
  have hSp : ((array64 sbufsPtr
      [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
      , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
      , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆
     array64 descPtr
      [ vPtr, BitVec.ofNat 64 verts.length, ePtr, BitVec.ofNat 64 edges.length
      , hPtr, BitVec.ofNat 64 hes.length, lPtr, BitVec.ofNat 64 loops.length
      , fPtr, BitVec.ofNat 64 faces.length, BitVec.ofNat 64 nSheets
      , BitVec.ofNat 64 flags ] ⋆
     array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
     VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
     array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
     VkPolyStepFaceArrayAt fPtr faces ⋆
     VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * faces.length)) (fCap - faces.length) ⋆
     VkPolyWordsBuf mPtr mCap) ⋆ R) m := by fperm hmFin
  obtain ⟨mOut, mR, hu, hdj, hOut, hR⟩ := sep_iff.mp hSp
  exact sep_iff.mpr ⟨mOut, mR, hu, hdj,
    ⟨vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
      hVC, hEC, hHC, hLC, hFC, hvL, hhL, hlL, hVEq, hHEq, hLEq, hOut⟩, hR⟩

public theorem brep_vk_pack_step_export_v2_wp (Γ : Env)
    (hWfFn : Γ.Has "brep_vk_check_shell_wf" brepVkCheckShellWfSpec)
    (hVe : Γ.Has "brep_vk_step_pack_ve" brepVkStepPackVeSpec)
    (hHl : Γ.Has "brep_vk_step_pack_hl" brepVkStepPackHlSpec)
    (hFac : Γ.Has "brep_vk_step_pack_faces" brepVkStepPackFacesSpec) :
    ∀ xs m Q X, brepVkPackStepExportV2Spec xs m Q X →
      Func.wp Γ brep_vk_pack_step_export_v2.body xs m Q X := by
  dsimp only [brep_vk_pack_step_export_v2]
  rintro ⟨hdrPtr, bufsPtr, sbufsPtr, flagsBv, descPtr, ⟨⟩⟩ m Q X
    ⟨sh, caps, vCap, eCap, hCap, lCap, fCap, mCap, R, hm0, hRoR, hQ⟩
  have hFail6 : Q (6#64, ()) m :=
    hQ 6#64 m (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun h => by cases h) (fun _ => hm0)
  have hFail5 : Q (5#64, ()) m :=
    hQ 5#64 m (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun h => by cases h) (fun _ => hm0)
  have hShRo0 : VkPolyShellRoAt hdrPtr bufsPtr sh caps m := by
    obtain ⟨m1, mR, hu, hdj, _, hRm⟩ := sep_iff.mp hm0
    exact vkPoly_shellRo_frame (sep_iff.mpr ⟨m1, mR, hu, hdj, rfl, rfl⟩) (hRoR mR hRm)
  dsimp only [Func.wp, brep_vk_pack_step_export_v2_body]
  apply sf_wp_cmp_jnz; · (intro _; exact hFail6)
  intro hcFlLe1
  have hFlLe1 : flagsBv.toNat ≤ 1 := by
    have := vkPoly_ugt_false hcFlLe1; rw [show (1 : BitVec 64).toNat = 1 from rfl] at this; omega
  apply wp_call_of_spec; apply hWfFn; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, hShRo0, fun rcW hRcW hWfIff => ?_⟩
  apply sf_wp_cmp_jnz; · (intro _; exact hFail6)
  intro hcW1
  have hWf : VkPolyShellWf sh := (hWfIff.mp (vkPoly_ne_false hcW1)).1
  have hWfSave := hWf
  rcases hWf with ⟨_, _, _, _, _, hNvGe1, hNvMax, _, _, hNfGe1, hNfMax, hNlGe1, hNlMax,
    hNhGe1, hNhMax, _, _, hNshGe1, hNshLeNf, _, _, _, _, _, _⟩
  unfold vkPolyMaxCount at hNvMax hNfMax hNlMax; unfold vkPolyMaxHes at hNhMax
  rcases hShRo0 with ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, _, _, lNv, _, lNf, lNl, lNh, _, lNsh, _⟩, _⟩
  apply vkPoly_wp_load64 lNv
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lNf
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lNl
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lNh
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lNsh
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply sf_wp_cmp_jnz; · (intro _; exact hFail6)
  intro hcEven
  have hNhEven : sh.hdr.nHes % 2 = 0 := by
    have h1 := sf_and1_eq0_even (vkPoly_ne_false hcEven)
    rwa [vkPoly_bv64_ofNat_toNat (by omega)] at h1
  apply sf_shr_vi; dsimp only
  have hNeExpN : (BitVec.ofNat 64 sh.hdr.nHes >>> ((1 : BitVec 64).toNat % 64)).toNat =
      sh.hdr.nHes / 2 := by rw [sf_shr1_toNat, vkPoly_bv64_ofNat_toNat (by omega)]
  have hSbLoads : loadVal m i64 (sbufsPtr + 8#64) = some (BitVec.ofNat 64 vCap) ∧
      loadVal m i64 (sbufsPtr + 24#64) = some (BitVec.ofNat 64 eCap) ∧
      loadVal m i64 (sbufsPtr + 40#64) = some (BitVec.ofNat 64 hCap) ∧
      loadVal m i64 (sbufsPtr + 56#64) = some (BitVec.ofNat 64 lCap) ∧
      loadVal m i64 (sbufsPtr + 72#64) = some (BitVec.ofNat 64 fCap) ∧
      loadVal m i64 (sbufsPtr + 88#64) = some (BitVec.ofNat 64 mCap) ∧
      vCap < 2 ^ 55 ∧ eCap < 2 ^ 55 ∧ hCap < 2 ^ 55 ∧
      lCap < 2 ^ 55 ∧ fCap < 2 ^ 55 ∧ mCap < 2 ^ 55 := by
    obtain ⟨mS, mR, hu, hdj, ⟨vP, eP, hP, lP, fP, mP, hWs, lWs,
      c1, c2, c3, c4, c5, c6, _, _, hmS⟩, hR⟩ := sep_iff.mp hm0
    have hSb : (array64 sbufsPtr [vP, BitVec.ofNat 64 vCap, eP, BitVec.ofNat 64 eCap,
        hP, BitVec.ofNat 64 hCap, lP, BitVec.ofNat 64 lCap,
        fP, BitVec.ofNat 64 fCap, mP, BitVec.ofNat 64 mCap] ⋆
        (VkPolyWordsBuf descPtr 12 ⋆ VkPolyWordsBuf vP (4 * vCap) ⋆
         VkPolyStepEdgeSlots eP eCap ⋆ array (t := i32) hP hWs ⋆ array (t := i32) lP lWs ⋆
         VkPolyStepFaceSlots fP fCap ⋆ VkPolyWordsBuf mP mCap ⋆ R)) m := by
      have h := sep_iff.mpr ⟨mS, mR, hu, hdj, hmS, hR⟩; fperm h
    exact ⟨vkPoly_load_arr_idx 1 (by simp) hSb, vkPoly_load_arr_idx 3 (by simp) hSb,
      vkPoly_load_arr_idx 5 (by simp) hSb, vkPoly_load_arr_idx 7 (by simp) hSb,
      vkPoly_load_arr_idx 9 (by simp) hSb, vkPoly_load_arr_idx 11 (by simp) hSb,
      c1, c2, c3, c4, c5, c6⟩
  rcases hSbLoads with ⟨lvC, leC, lhC, llC, lfC, lmC, hv55, he55, hh55, hl55, hf55, hm55⟩
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lvC
  apply sf_wp_cmp_vv_jnz; · (intro _; exact hFail5)
  intro hcVC; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 leC
  apply sf_wp_cmp_vv_jnz; · (intro _; exact hFail5)
  intro hcEC; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lhC
  apply sf_wp_cmp_vv_jnz; · (intro _; exact hFail5)
  intro hcHC; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 llC
  apply sf_wp_cmp_vv_jnz; · (intro _; exact hFail5)
  intro hcLC; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lfC
  apply sf_wp_cmp_vv_jnz; · (intro _; exact hFail5)
  intro hcFC; apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 lmC
  apply sf_wp_cmp_vv_jnz; · (intro _; exact hFail5)
  intro hcMC
  have hNvCap : sh.hdr.nVerts ≤ vCap := by
    have := vkPoly_ult_false hcVC
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hNeCap : sh.hdr.nHes / 2 ≤ eCap := by
    have := vkPoly_ult_false hcEC
    rw [hNeExpN, vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hNhCap : sh.hdr.nHes ≤ hCap := by
    have := vkPoly_ult_false hcHC
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hNlCap : sh.hdr.nLoops ≤ lCap := by
    have := vkPoly_ult_false hcLC
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hNfCap : sh.hdr.nFaces ≤ fCap := by
    have := vkPoly_ult_false hcFC
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  have hNmCap : sh.hdr.nHes ≤ mCap := by
    have := vkPoly_ult_false hcMC
    rw [vkPoly_bv64_ofNat_toNat (by omega), vkPoly_bv64_ofNat_toNat (by omega)] at this; omega
  -- Call `brep_vk_step_pack_ve`
  apply wp_call_of_spec; apply hVe; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, vCap, eCap, hCap, lCap, fCap, mCap, descPtr, R,
    hWfSave, hNhEven, hNvCap, hNeCap, hNhCap, hNlCap, hNfCap, hNmCap, hm0, hRoR,
    fun rcVe m1 hRcVe hOkVe hErrVe => ?_⟩
  apply sf_wp_cmp_jnz
  · intro hcNe1
    have hNe1 : rcVe ≠ 1#64 := vkPoly_ne_true hcNe1
    exact hQ rcVe m1 (by rcases hRcVe with rfl | rfl | rfl
                         · exact Or.inl rfl
                         · exact Or.inr (Or.inl rfl)
                         · exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (fun h => absurd h hNe1) (fun _ => hErrVe hNe1)
  intro hcVe1
  obtain ⟨verts, edges, heMap, hVL, hEL, hVOk, hEOk, hMapOk, hm1⟩ := hOkVe (vkPoly_ne_false hcVe1)
  -- Call `brep_vk_step_pack_hl`
  apply wp_call_of_spec; apply hHl; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, vCap, eCap, hCap, lCap, fCap, mCap, verts, edges, heMap,
    VkPolyWordsBuf descPtr 12 ⋆ R, hWfSave, hNhEven, hVL, hEL, hNhCap, hNlCap, hNmCap, hMapOk,
    by fperm hm1, fun mR hRm => by
      obtain ⟨m1', m2', hu, hdj, _, h2⟩ := sep_iff.mp hRm
      exact vkPoly_shellRo_frame (sep_iff.mpr ⟨m1', m2', hu, hdj, rfl, rfl⟩) (hRoR m2' h2),
    fun rcHl m2 hRcHl hOkHl hErrHl => ?_⟩
  apply sf_wp_cmp_jnz
  · intro hcNe1
    have hNe1 : rcHl ≠ 1#64 := vkPoly_ne_true hcNe1
    obtain ⟨heMap', hm2⟩ := hErrHl hNe1
    exact hQ rcHl m2 (by rcases hRcHl with rfl | rfl
                         · exact Or.inl rfl
                         · exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (fun h => absurd h hNe1) (fun _ => sf_ve_weaken_slots (by fperm hm2))
  intro hcHl1
  obtain ⟨hes, loops, hHL, hLL, hHOk, hLOk, hm2⟩ := hOkHl (vkPoly_ne_false hcHl1)
  -- Call `brep_vk_step_pack_faces`
  apply wp_call_of_spec; apply hFac; dsimp only [vals, Arg.val]
  refine ⟨sh, caps, vCap, eCap, hCap, lCap, fCap, mCap, descPtr, verts, edges, hes, loops, R,
    hWfSave, hVL, hEL, hHL, hLL, hNfCap, by fperm hm2, hRoR,
    fun rcF m3 hRcF hOkF hErrF => ?_⟩
  apply sf_wp_cmp_jnz
  · intro hcNe1
    have hNe1 : rcF ≠ 1#64 := vkPoly_ne_true hcNe1
    exact hQ rcF m3 (by rcases hRcF with rfl | rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr (Or.inr (Or.inl rfl))
                        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (fun h => absurd h hNe1) (fun _ => hErrF hNe1)
  intro hcF1
  obtain ⟨faces, hFL, hFOk, vPtr, ePtr, hPtr, lPtr, fPtr, mPtr, vWs, hWs, lWs,
    hvL, hhL, hlL, hVEq, hHEq, hLEq, hm3⟩ := hOkF (vkPoly_ne_false hcF1)
  -- Write 12 words into `out_desc`
  let rRest := array64 vPtr vWs ⋆ VkPolyStepEdgeArrayAt ePtr edges ⋆
    VkPolyStepEdgeSlots (ePtr + BitVec.ofNat 64 (64 * edges.length)) (eCap - edges.length) ⋆
    array (t := i32) hPtr hWs ⋆ array (t := i32) lPtr lWs ⋆
    VkPolyStepFaceArrayAt fPtr faces ⋆
    VkPolyStepFaceSlots (fPtr + BitVec.ofNat 64 (128 * faces.length)) (fCap - faces.length) ⋆
    VkPolyWordsBuf mPtr mCap ⋆ R
  have hmD0 : (VkPolyWordsBuf descPtr 12 ⋆
      (array64 sbufsPtr
        [ vPtr, BitVec.ofNat 64 vCap, ePtr, BitVec.ofNat 64 eCap
        , hPtr, BitVec.ofNat 64 hCap, lPtr, BitVec.ofNat 64 lCap
        , fPtr, BitVec.ofNat 64 fCap, mPtr, BitVec.ofNat 64 mCap ] ⋆ rRest)) m3 := by fperm hm3
  have ⟨ld0, ld2, ld4, ld6, ld8, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, hmFin⟩ :=
    sf_desc_write12 (nvBv := BitVec.ofNat 64 sh.hdr.nVerts)
      (neBv := BitVec.ofNat 64 sh.hdr.nHes >>> ((1 : BitVec 64).toNat % 64))
      (nhBv := BitVec.ofNat 64 sh.hdr.nHes) (nlBv := BitVec.ofNat 64 sh.hdr.nLoops)
      (nfBv := BitVec.ofNat 64 sh.hdr.nFaces) (nshBv := BitVec.ofNat 64 sh.hdr.nShells)
      (flagsBv := flagsBv) hmD0
  apply vkPoly_wp_load64 ld0; apply vkPoly_wp_store64 d1
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d2
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 ld2
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d3
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d4
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 ld4
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d5
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d6
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 ld6
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d7
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d8
  apply sf_add_vi; dsimp only; apply vkPoly_wp_load64 ld8
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d9
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d10
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d11
  apply sf_add_vi; dsimp only; apply vkPoly_wp_store64 d12
  refine hQ 1#64 _ (Or.inl rfl) (fun _ => ?_) (fun h => absurd rfl h)
  have hNeBvEq : (BitVec.ofNat 64 sh.hdr.nHes >>> ((1 : BitVec 64).toNat % 64)) =
      BitVec.ofNat 64 edges.length := by
    apply BitVec.eq_of_toNat_eq; rw [hNeExpN, vkPoly_bv64_ofNat_toNat (by omega), hEL]
  have hFlBvEq : flagsBv = BitVec.ofNat 64 flagsBv.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨verts, edges, hes, loops, faces, hWfSave, hFlLe1,
    ⟨by omega, by omega, by omega, by omega, by omega, hNshGe1, by omega, hVOk, hEOk, hHOk,
      fun l hl => by
        have ⟨a1, a2, a3, a4, a5, a6⟩ := hLOk l hl
        exact ⟨a1, a2, a3, a4, by omega, a6⟩,
      hFOk⟩, ?_⟩
  exact sf_pack_out_final (congrArg (BitVec.ofNat 64) hVL.symm) hNeBvEq
    (congrArg (BitVec.ofNat 64) hHL.symm) (congrArg (BitVec.ofNat 64) hLL.symm)
    (congrArg (BitVec.ofNat 64) hFL.symm) rfl hFlBvEq (by omega) (by omega) (by omega)
    (by omega) (by omega) hvL hhL hlL hVEq hHEq hLEq hmFin

#assert_std3 brep_vk_pack_step_export_v2_wp

end LeanQbe.T.Examples.BRep.Proofs
