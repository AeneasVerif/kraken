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
# FrameCalc V2.10 Cramer & Convex Half-Space Materializer WP Proofs (`35`–`40`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for:
* `35`: `brep_vk_cramer_triple_wp`
* `36`: `brep_vk_check_pt_in_hspaces_wp`
* `37`: `brep_vk_reduce_cramer_vert_wp`
* `38`: `brep_vk_mat_collect_verts_wp`
* `39`: `brep_vk_mat_sort_face_wp`
* `40`: `brep_vk_materialize_hspaces_wp`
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

/-! ## 1. Reusable Pure-GPR 128-Bit Add-Carry, Negation, & Sign Lemmas -/

public theorem vkPoly_bv64_add_ofInt (a b : BitVec 64) :
    a + b = BitVec.ofInt 64 (a.toInt + b.toInt) := by
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

public theorem vkPoly_bv64_sub_ofInt (a b : BitVec 64) :
    a - b = BitVec.ofInt 64 (a.toInt - b.toInt) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
      BitVec.ofInt_toInt, BitVec.ofInt_toInt, ← BitVec.sub_eq_add_neg]

public theorem vkPoly_i128_add_carry (lo hi tl th : BitVec 64)
    (hSum : vkPolyInI64 (hi.toInt + th.toInt + if (lo + tl).toNat < lo.toNat then 1 else 0)) :
    let nlo := lo + tl
    let cy : BitVec 64 := if nlo.toNat < lo.toNat then 1#64 else 0#64
    let nhi := hi + th + cy
    nhi.toInt * (2 ^ 64 : Int) + (nlo.toNat : Int) =
      (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) +
      (th.toInt * (2 ^ 64 : Int) + (tl.toNat : Int)) := by
  dsimp only
  have hloLt := lo.isLt; have htlLt := tl.isLt
  have hAddNat : (lo + tl).toNat = (lo.toNat + tl.toNat) % 2 ^ 64 := BitVec.toNat_add lo tl
  by_cases hWrap : lo.toNat + tl.toNat < 2 ^ 64
  · have hNlo : (lo + tl).toNat = lo.toNat + tl.toNat := by
      rw [hAddNat, Nat.mod_eq_of_lt hWrap]
    have hNC : ¬ (lo + tl).toNat < lo.toNat := by omega
    simp only [hNC, ↓reduceIte, Int.add_zero] at hSum ⊢
    have hNhi : (hi + th + 0#64).toInt = hi.toInt + th.toInt := by
      rw [BitVec.add_zero, vkPoly_bv64_add_ofInt, vkPoly_bv64_ofInt_toInt hSum]
    rw [hNhi, hNlo]; omega
  · have hNlo : (lo + tl).toNat = lo.toNat + tl.toNat - 2 ^ 64 := by
      rw [hAddNat, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hC : (lo + tl).toNat < lo.toNat := by omega
    simp only [hC, ↓reduceIte] at hSum ⊢
    have hNhi : (hi + th + 1#64).toInt = hi.toInt + th.toInt + 1 := by
      have h1 : hi + th + 1#64 = BitVec.ofInt 64 (hi.toInt + th.toInt + 1) := by
        rw [vkPoly_bv64_add_ofInt hi th, show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
            ← BitVec.ofInt_add]
      rw [h1, vkPoly_bv64_ofInt_toInt hSum]
    rw [hNhi, hNlo]; omega

public theorem vkPoly_bv_i128_neg_exact (lo hi : BitVec 64)
    (hNeg : vkPolyInI64 (-(hi.toInt) - if lo = 0#64 then 0 else 1)) :
    let nlo : BitVec 64 := if lo = 0#64 then lo else 0#64 - lo
    let nhi : BitVec 64 := if lo = 0#64 then 0#64 - hi else (0#64 - hi) - 1#64
    nhi.toInt * (2 ^ 64 : Int) + (nlo.toNat : Int) =
      -(hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) := by
  dsimp only
  have hloLt := lo.isLt
  by_cases hz : lo = 0#64
  · simp only [hz, ↓reduceIte, Int.sub_zero] at hNeg ⊢
    have hNhi : (0#64 - hi).toInt = -(hi.toInt) := by
      rw [vkPoly_bv64_sub_ofInt, show (0#64 : BitVec 64).toInt = 0 from rfl,
          Int.zero_sub, vkPoly_bv64_ofInt_toInt hNeg]
    rw [hNhi, show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
  · simp only [hz, ↓reduceIte] at hNeg ⊢
    have hPos : 0 < lo.toNat := by
      cases Nat.eq_zero_or_pos lo.toNat with
      | inl h0 => exact absurd (BitVec.eq_of_toNat_eq h0) hz
      | inr hp => exact hp
    have hNlo : (0#64 - lo).toNat = 2 ^ 64 - lo.toNat := by
      rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have hNhi : ((0#64 - hi) - 1#64).toInt = -(hi.toInt) - 1 := by
      rw [vkPoly_bv64_sub_ofInt, vkPoly_bv64_sub_ofInt,
          show (0#64 : BitVec 64).toInt = 0 from rfl, show (1#64 : BitVec 64).toInt = 1 from rfl,
          Int.zero_sub, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_toInt,
          ← BitVec.ofInt_add, ← Int.sub_eq_add_neg, vkPoly_bv64_ofInt_toInt hNeg]
    rw [hNhi, hNlo]; omega

public theorem vkPoly_i128_pos_iff (lo hi : BitVec 64) :
    0 < hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) ↔
      (0 < hi.toInt ∨ (hi.toInt = 0 ∧ lo ≠ 0#64)) := by
  have hloLt := lo.isLt
  constructor
  · intro h
    by_cases hhi : 0 < hi.toInt
    · exact Or.inl hhi
    · right
      have h0 : hi.toInt = 0 := by omega
      refine ⟨h0, fun hz => ?_⟩
      rw [h0, hz, show (0#64 : BitVec 64).toNat = 0 from rfl] at h; omega
  · rintro (hhi | ⟨h0, hne⟩)
    · omega
    · have hPos : 0 < lo.toNat := by
        cases Nat.eq_zero_or_pos lo.toNat with
        | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) hne
        | inr hp => exact hp
      rw [h0]; omega

public theorem vkPoly_mul_u64_i64_reconstruct (ux c : BitVec 64) :
    vkPolyMulU64I64Hi ux.toNat c.toInt * (2 ^ 64 : Int) + ((ux * c).toNat : Int) =
      (ux.toNat : Int) * c.toInt := by
  unfold vkPolyMulU64I64Hi
  have hDivMod : ((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int) * (2 ^ 64 : Int) +
      ((ux.toNat : Int) * c.toInt) % (2 ^ 64 : Int) = (ux.toNat : Int) * c.toInt := by omega
  have hFdiv : ((ux.toNat : Int) * c.toInt).fdiv (2 ^ 64 : Int) =
      ((ux.toNat : Int) * c.toInt) / (2 ^ 64 : Int) := by
    rw [Int.fdiv_eq_ediv]; simp
  have hModEq : ((ux * c).toNat : Int) = ((ux.toNat : Int) * c.toInt) % (2 ^ 64 : Int) := by
    have hEq : ux * c = BitVec.ofInt 64 ((ux.toNat : Int) * c.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
          BitVec.ofInt_toInt]
    rw [hEq, BitVec.toNat_ofInt]
    have hnn : 0 ≤ ((ux.toNat : Int) * c.toInt) % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    omega
  rw [hFdiv, hModEq, hDivMod]

public theorem vkPoly_i128_mul_u64_i64_val (lo hi c : BitVec 64)
    (hHiIn : vkPolyInI64 (hi.toInt * c.toInt + vkPolyMulU64I64Hi lo.toNat c.toInt)) :
    let plo := lo * c
    let phi := hi * c + BitVec.ofInt 64 (vkPolyMulU64I64Hi lo.toNat c.toInt)
    phi.toInt * (2 ^ 64 : Int) + (plo.toNat : Int) =
      (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) * c.toInt := by
  dsimp only
  have hRec := vkPoly_mul_u64_i64_reconstruct lo c
  have hPhi : (hi * c + BitVec.ofInt 64 (vkPolyMulU64I64Hi lo.toNat c.toInt)).toInt =
      hi.toInt * c.toInt + vkPolyMulU64I64Hi lo.toNat c.toInt := by
    have hMul : hi * c = BitVec.ofInt 64 (hi.toInt * c.toInt) := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
    rw [hMul, ← BitVec.ofInt_add, vkPoly_bv64_ofInt_toInt hHiIn]
  rw [hPhi]
  have hDist : (hi.toInt * c.toInt + vkPolyMulU64I64Hi lo.toNat c.toInt) * (2 ^ 64 : Int) +
      ((lo * c).toNat : Int) =
      hi.toInt * (2 ^ 64 : Int) * c.toInt +
      (vkPolyMulU64I64Hi lo.toNat c.toInt * (2 ^ 64 : Int) + ((lo * c).toNat : Int)) := by
    grind
  rw [hDist, hRec]; grind

#assert_std3 vkPoly_bv64_add_ofInt
#assert_std3 vkPoly_bv64_sub_ofInt
#assert_std3 vkPoly_i128_add_carry
#assert_std3 vkPoly_bv_i128_neg_exact
#assert_std3 vkPoly_i128_pos_iff
#assert_std3 vkPoly_mul_u64_i64_reconstruct
#assert_std3 vkPoly_i128_mul_u64_i64_val

/-! ## 2. Local Pure-GPR Stepping & Cramer Algebraic Helpers (`35`–`36`) -/

private theorem mat_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem mat_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem mat_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem mat_sub_iv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm a, Arg.var b, ())) k) m := h

private theorem mat_mul_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem mat_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem mat_inc_dec {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    n - (i + 1).toNat < n - i.toNat := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem mat_inc_le {i : BitVec 64} {n : Nat} (hi : i.toNat < n) (hn : n < 2 ^ 64) :
    (i + 1).toNat ≤ n := by
  have := vkPoly_bv64_add1_toNat (x := i) (by omega); omega

private theorem mat_mul128_reconstruct (a b : BitVec 64) :
    vkPolyMul128Hi a.toInt b.toInt * (2 ^ 64 : Int) + ((a * b).toNat : Int) =
      a.toInt * b.toInt := by
  unfold vkPolyMul128Hi
  have hF : (a.toInt * b.toInt).fdiv (2 ^ 64 : Int) = (a.toInt * b.toInt) / (2 ^ 64 : Int) :=
    Int.fdiv_eq_ediv_of_nonneg _ (by decide)
  have hM : a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have hMod : ((a * b).toNat : Int) = (a.toInt * b.toInt) % (2 ^ 64 : Int) := by
    rw [hM, BitVec.toNat_ofInt]
    have hCast : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
    rw [hCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  rw [hF, hMod]; omega

private theorem mat_mul128_hi_inI64 {a b : BitVec 64}
    (hB : -(2 ^ 120 : Int) ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 2 ^ 120) :
    -(2 ^ 58 : Int) ≤ vkPolyMul128Hi a.toInt b.toInt ∧
      vkPolyMul128Hi a.toInt b.toInt ≤ 2 ^ 58 := by
  have hR := mat_mul128_reconstruct a b
  have hLt := (a * b).isLt; omega

private theorem mat_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

private theorem mat_wp_cmp_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {a b : BitVec 64} {eT eF : Expr Val Cont rs}
    (hT : op.evalBits a b = true → wp Γ Q X eT m)
    (hF : op.evalBits a b = false → wp Γ Q X eF m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool (by simp))
      (Arg.var a, Arg.imm b, ())) fun c => Expr.jnz (Arg.var c.fst) eT eF) m :=
  ⟨hT, hF⟩

private theorem mat_wp_carry_add {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {lo tl : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (if (lo + tl).toNat < lo.toNat then 1#64 else 0#64, ())) m) :
    wp Γ Q X (Expr.group (fun _J => Blocks.cons k Blocks.nil) fun J =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool (by simp))
        (Arg.var (lo + tl), Arg.var lo, ())) fun b =>
        Expr.jnz (Arg.var b.fst) (Expr.jump J.fst (Arg.imm 1#64, ()))
          (Expr.jump J.fst (Arg.imm 0#64, ()))) m := by
  intro J ⟨hJ, _⟩
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  refine ⟨fun ht => ?_, fun hf => ?_⟩
  · have hlt := vkPoly_ult_true ht
    apply hJ _ m; simp only [hlt, ↓reduceIte] at h; exact h
  · have hge := vkPoly_ult_false hf
    apply hJ _ m; simp only [show ¬ (lo + tl).toNat < lo.toNat by omega, ↓reduceIte] at h; exact h

private theorem mat_wp_i128_neg {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {lo hi : BitVec 64} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (if lo = 0#64 then lo else 0#64 - lo,
      if lo = 0#64 then 0#64 - hi else (0#64 - hi) - 1#64, ())) m) :
    wp Γ Q X (Expr.group (fun _J => Blocks.cons k Blocks.nil) fun J =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool (by simp))
        (Arg.var lo, Arg.imm 0#64, ())) fun b =>
        Expr.jnz (Arg.var b.fst)
          (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm 0#64, Arg.var hi, ())) fun p0 =>
            Expr.jump J.fst (Arg.var lo, Arg.var p0.fst, ()))
          (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm 0#64, Arg.var lo, ())) fun p1 =>
            Expr.let_ (Op.mk (OpCode.sub i64) (Arg.imm 0#64, Arg.var hi, ())) fun p2 =>
              Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var p2.fst, Arg.imm 1#64, ())) fun p3 =>
                Expr.jump J.fst (Arg.var p1.fst, Arg.var p3.fst, ()))) m := by
  intro J ⟨hJ, _⟩
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  refine ⟨fun ht => ?_, fun hf => ?_⟩
  · have hz := vkPoly_eq_true ht; apply hJ _ m; simpa [hz] using h
  · have hne := vkPoly_eq_false hf; apply hJ _ m; simpa [hne] using h

private theorem mat_cramer_minor_bv64 {p q r s : Int}
    (hp : -(65536 : Int) ≤ p ∧ p ≤ 65536) (hq : -(65536 : Int) ≤ q ∧ q ≤ 65536)
    (hr : -(65536 : Int) ≤ r ∧ r ≤ 65536) (hs : -(65536 : Int) ≤ s ∧ s ≤ 65536) :
    (BitVec.ofInt 64 p * BitVec.ofInt 64 q - BitVec.ofInt 64 r * BitVec.ofInt 64 s).toInt =
      p * q - r * s ∧ -(2 ^ 33 : Int) ≤ p * q - r * s ∧ p * q - r * s ≤ 2 ^ 33 := by
  have h1 : p.natAbs * q.natAbs ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : r.natAbs * s.natAbs ≤ 65536 * 65536 := Nat.mul_le_mul (by omega) (by omega)
  have he1 := Int.natAbs_mul p q; have he2 := Int.natAbs_mul r s
  refine ⟨?_, by omega, by omega⟩
  rw [← BitVec.ofInt_mul, ← BitVec.ofInt_mul, BitVec.toInt_sub,
    vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩,
    vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩,
    Int.bmod_eq_of_le (by omega) (by omega)]

private theorem mat_cramer_term_bnd {d m : Int}
    (hd : -(4294967296 : Int) ≤ d ∧ d ≤ 4294967296)
    (hm : -(2 ^ 33 : Int) ≤ m ∧ m ≤ 2 ^ 33) :
    -(2 ^ 65 : Int) ≤ d * m ∧ d * m ≤ 2 ^ 65 := by
  have h1 : d.natAbs * m.natAbs ≤ 4294967296 * 2 ^ 33 := Nat.mul_le_mul (by omega) (by omega)
  have he := Int.natAbs_mul d m; omega

private theorem mat_cramer_alg (p1 p2 p3 : Plane3D) :
    (-p1.d) * (p2.b * p3.c - p3.b * p2.c) + p2.d * (p1.b * p3.c - p3.b * p1.c) +
      (-p3.d) * (p1.b * p2.c - p2.b * p1.c) = vkPolyCramerNumX p1 p2 p3 ∧
    p1.d * (p2.a * p3.c - p3.a * p2.c) + (-p2.d) * (p1.a * p3.c - p3.a * p1.c) +
      p3.d * (p1.a * p2.c - p2.a * p1.c) = vkPolyCramerNumY p1 p2 p3 ∧
    (-p1.d) * (p2.a * p3.b - p3.a * p2.b) + p2.d * (p1.a * p3.b - p3.a * p1.b) +
      (-p3.d) * (p1.a * p2.b - p2.a * p1.b) = vkPolyCramerNumZ p1 p2 p3 := by
  unfold vkPolyCramerNumX vkPolyCramerNumY vkPolyCramerNumZ
  exact ⟨by grind, by grind, by grind⟩

private theorem mat_cramer_sum3 {x0 y0 x1 y1 x2 y2 : BitVec 64}
    (h0 : -(2 ^ 65 : Int) ≤ x0.toInt * y0.toInt ∧ x0.toInt * y0.toInt ≤ 2 ^ 65)
    (h1 : -(2 ^ 65 : Int) ≤ x1.toInt * y1.toInt ∧ x1.toInt * y1.toInt ≤ 2 ^ 65)
    (h2 : -(2 ^ 65 : Int) ≤ x2.toInt * y2.toInt ∧ x2.toInt * y2.toInt ≤ 2 ^ 65) :
    let lo0 := x0 * y0
    let hi0 := BitVec.ofInt 64 (vkPolyMul128Hi x0.toInt y0.toInt)
    let lo1 := lo0 + x1 * y1
    let c1 : BitVec 64 := if lo1.toNat < lo0.toNat then 1#64 else 0#64
    let hi1 := hi0 + BitVec.ofInt 64 (vkPolyMul128Hi x1.toInt y1.toInt) + c1
    let lo2 := lo1 + x2 * y2
    let c2 : BitVec 64 := if lo2.toNat < lo1.toNat then 1#64 else 0#64
    let hi2 := hi1 + BitVec.ofInt 64 (vkPolyMul128Hi x2.toInt y2.toInt) + c2
    hi2.toInt * (2 ^ 64 : Int) + (lo2.toNat : Int) =
      x0.toInt * y0.toInt + x1.toInt * y1.toInt + x2.toInt * y2.toInt ∧
    -(2 ^ 10 : Int) ≤ hi2.toInt ∧ hi2.toInt ≤ 2 ^ 10 := by
  have hr0 := mat_mul128_reconstruct x0 y0
  have hr1 := mat_mul128_reconstruct x1 y1
  have hr2 := mat_mul128_reconstruct x2 y2
  have hb0 := mat_mul128_hi_inI64 (a := x0) (b := y0) ⟨by omega, by omega⟩
  have hb1 := mat_mul128_hi_inI64 (a := x1) (b := y1) ⟨by omega, by omega⟩
  have hb2 := mat_mul128_hi_inI64 (a := x2) (b := y2) ⟨by omega, by omega⟩
  have hhi0 : (BitVec.ofInt 64 (vkPolyMul128Hi x0.toInt y0.toInt)).toInt =
      vkPolyMul128Hi x0.toInt y0.toInt := vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩
  have hhi1 : (BitVec.ofInt 64 (vkPolyMul128Hi x1.toInt y1.toInt)).toInt =
      vkPolyMul128Hi x1.toInt y1.toInt := vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩
  have hhi2 : (BitVec.ofInt 64 (vkPolyMul128Hi x2.toInt y2.toInt)).toInt =
      vkPolyMul128Hi x2.toInt y2.toInt := vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩
  have hS1 := vkPoly_i128_add_carry (x0 * y0)
    (BitVec.ofInt 64 (vkPolyMul128Hi x0.toInt y0.toInt)) (x1 * y1)
    (BitVec.ofInt 64 (vkPolyMul128Hi x1.toInt y1.toInt))
    (by rw [hhi0, hhi1]; split <;> exact ⟨by omega, by omega⟩)
  dsimp only at hS1; rw [hhi0, hhi1, hr0, hr1] at hS1
  have hLt1 := (x0 * y0 + x1 * y1).isLt
  have hHi1B : -(2 ^ 59 : Int) ≤ (BitVec.ofInt 64 (vkPolyMul128Hi x0.toInt y0.toInt) +
      BitVec.ofInt 64 (vkPolyMul128Hi x1.toInt y1.toInt) +
      if (x0 * y0 + x1 * y1).toNat < (x0 * y0).toNat then 1#64 else 0#64).toInt ∧
      (BitVec.ofInt 64 (vkPolyMul128Hi x0.toInt y0.toInt) +
      BitVec.ofInt 64 (vkPolyMul128Hi x1.toInt y1.toInt) +
      if (x0 * y0 + x1 * y1).toNat < (x0 * y0).toNat then 1#64 else 0#64).toInt ≤ 2 ^ 59 := by
    omega
  have hc2B : (0 : Int) ≤ (if (x0 * y0 + x1 * y1 + x2 * y2).toNat < (x0 * y0 + x1 * y1).toNat
      then (1 : Int) else 0) ∧
      (if (x0 * y0 + x1 * y1 + x2 * y2).toNat < (x0 * y0 + x1 * y1).toNat
      then (1 : Int) else 0) ≤ 1 := by split <;> omega
  have hS2 := vkPoly_i128_add_carry (x0 * y0 + x1 * y1)
    (BitVec.ofInt 64 (vkPolyMul128Hi x0.toInt y0.toInt) +
      BitVec.ofInt 64 (vkPolyMul128Hi x1.toInt y1.toInt) +
      if (x0 * y0 + x1 * y1).toNat < (x0 * y0).toNat then 1#64 else 0#64)
    (x2 * y2) (BitVec.ofInt 64 (vkPolyMul128Hi x2.toInt y2.toInt))
    (by rw [hhi2]; exact ⟨by omega, by omega⟩)
  dsimp only at hS2; rw [hhi2, hS1, hr2] at hS2
  have hLt2 := (x0 * y0 + x1 * y1 + x2 * y2).isLt
  dsimp only; exact ⟨hS2, by omega, by omega⟩

/-! ## 3. `35`: `brep_vk_cramer_triple_wp` -/

private theorem mat_set8_eq (ws : List (BitVec 64)) (hL : ws.length = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    (((((((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3).set 4 v4).set 5 v5).set 6 v6).set 7 v7 =
      [v0, v1, v2, v3, v4, v5, v6, v7] := by
  rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3,
    _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hL
  rfl

public theorem brep_vk_cramer_triple_wp (Γ : Env)
    (hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec) :
    ∀ xs m Q X, brepVkCramerTripleSpec xs m Q X →
      Func.wp Γ brep_vk_cramer_triple.body xs m Q X := by
  dsimp only [brep_vk_cramer_triple]
  rintro ⟨plPtr, iBv, jBv, lBv, outPtr, ⟨⟩⟩ m Q X
    ⟨planes, R, hiLt, hjLt, hlLt, hb1, hb2, hb3, hmOut, hRoR, hQ⟩
  obtain ⟨mO, mR0, hu0, hdj0, ⟨oWs, hoL, hoArr⟩, hRm0⟩ := sep_iff.mp hmOut
  have hmOutArr : (array64 outPtr oWs ⋆ R) m := sep_iff.mpr ⟨mO, mR0, hu0, hdj0, hoArr, hRm0⟩
  have hPlRo : VkPolyPlaneRoArrayAt plPtr planes m := by
    have hR := hRoR mR0 hRm0
    refine ⟨hR.1, fun k hk => ?_⟩
    have ⟨aI, bI, cI, dI, la, lb, lc, ld⟩ := hR.2 k hk
    have hF : (Eq mO ⋆ Eq mR0) m := sep_iff.mpr ⟨mO, mR0, hu0, hdj0, rfl, rfl⟩
    exact ⟨aI, bI, cI, dI, vkPoly_load_eq hF la, vkPoly_load_eq hF lb,
      vkPoly_load_eq hF lc, vkPoly_load_eq hF ld⟩
  have ⟨a1I, b1I, c1I, d1I, la1, lb1, lc1, ld1⟩ := hPlRo.2 iBv.toNat hiLt
  have ⟨a2I, b2I, c2I, d2I, la2, lb2, lc2, ld2⟩ := hPlRo.2 jBv.toNat hjLt
  have ⟨a3I, b3I, c3I, d3I, la3, lb3, lc3, ld3⟩ := hPlRo.2 lBv.toNat hlLt
  rw [vkPoly_getD_eq planes hiLt] at hb1
  rw [vkPoly_getD_eq planes hjLt] at hb2
  rw [vkPoly_getD_eq planes hlLt] at hb3
  rcases hb1 with ⟨a1a, a1b, b1a, b1b, c1a, c1b, _, d1a, d1b⟩
  rcases hb2 with ⟨a2a, a2b, b2a, b2b, c2a, c2b, _, d2a, d2b⟩
  rcases hb3 with ⟨a3a, a3b, b3a, b3b, c3a, c3b, _, d3a, d3b⟩
  unfold vkPolyHspaceNBound at a1a a1b b1a b1b c1a c1b a2a a2b b2a b2b c2a c2b
  unfold vkPolyHspaceNBound at a3a a3b b3a b3b c3a c3b
  unfold vkPolyHspaceDBound at d1a d1b d2a d2b d3a d3b
  let p1 := planes[iBv.toNat]'hiLt; let p2 := planes[jBv.toNat]'hjLt
  let p3 := planes[lBv.toNat]'hlLt
  have hB1 : plPtr + iBv * 32#64 = plPtr + BitVec.ofNat 64 (32 * iBv.toNat) :=
    vkPoly_bv64_mul_stride plPtr iBv 32 (by decide)
  have hB2 : plPtr + jBv * 32#64 = plPtr + BitVec.ofNat 64 (32 * jBv.toNat) :=
    vkPoly_bv64_mul_stride plPtr jBv 32 (by decide)
  have hB3 : plPtr + lBv * 32#64 = plPtr + BitVec.ofNat 64 (32 * lBv.toNat) :=
    vkPoly_bv64_mul_stride plPtr lBv 32 (by decide)
  have ⟨hm23bc, hm23bc1, hm23bc2⟩ :=
    mat_cramer_minor_bv64 ⟨b2a, b2b⟩ ⟨c3a, c3b⟩ ⟨b3a, b3b⟩ ⟨c2a, c2b⟩
  have ⟨hm23ac, hm23ac1, hm23ac2⟩ :=
    mat_cramer_minor_bv64 ⟨a2a, a2b⟩ ⟨c3a, c3b⟩ ⟨a3a, a3b⟩ ⟨c2a, c2b⟩
  have ⟨hm23ab, hm23ab1, hm23ab2⟩ :=
    mat_cramer_minor_bv64 ⟨a2a, a2b⟩ ⟨b3a, b3b⟩ ⟨a3a, a3b⟩ ⟨b2a, b2b⟩
  have ⟨hm13bc, hm13bc1, hm13bc2⟩ :=
    mat_cramer_minor_bv64 ⟨b1a, b1b⟩ ⟨c3a, c3b⟩ ⟨b3a, b3b⟩ ⟨c1a, c1b⟩
  have ⟨hm12bc, hm12bc1, hm12bc2⟩ :=
    mat_cramer_minor_bv64 ⟨b1a, b1b⟩ ⟨c2a, c2b⟩ ⟨b2a, b2b⟩ ⟨c1a, c1b⟩
  have ⟨hm13ac, hm13ac1, hm13ac2⟩ :=
    mat_cramer_minor_bv64 ⟨a1a, a1b⟩ ⟨c3a, c3b⟩ ⟨a3a, a3b⟩ ⟨c1a, c1b⟩
  have ⟨hm12ac, hm12ac1, hm12ac2⟩ :=
    mat_cramer_minor_bv64 ⟨a1a, a1b⟩ ⟨c2a, c2b⟩ ⟨a2a, a2b⟩ ⟨c1a, c1b⟩
  have ⟨hm13ab, hm13ab1, hm13ab2⟩ :=
    mat_cramer_minor_bv64 ⟨a1a, a1b⟩ ⟨b3a, b3b⟩ ⟨a3a, a3b⟩ ⟨b1a, b1b⟩
  have ⟨hm12ab, hm12ab1, hm12ab2⟩ :=
    mat_cramer_minor_bv64 ⟨a1a, a1b⟩ ⟨b2a, b2b⟩ ⟨a2a, a2b⟩ ⟨b1a, b1b⟩
  let m23bcBv := BitVec.ofInt 64 p2.b * BitVec.ofInt 64 p3.c -
    BitVec.ofInt 64 p3.b * BitVec.ofInt 64 p2.c
  let m23acBv := BitVec.ofInt 64 p2.a * BitVec.ofInt 64 p3.c -
    BitVec.ofInt 64 p3.a * BitVec.ofInt 64 p2.c
  let m23abBv := BitVec.ofInt 64 p2.a * BitVec.ofInt 64 p3.b -
    BitVec.ofInt 64 p3.a * BitVec.ofInt 64 p2.b
  let detBv := BitVec.ofInt 64 p1.a * m23bcBv - BitVec.ofInt 64 p1.b * m23acBv +
    BitVec.ofInt 64 p1.c * m23abBv
  have hDetEq : detBv.toInt = vkPolyCramerDet p1 p2 p3 ∧
      -(3 * 2 ^ 49 : Int) ≤ vkPolyCramerDet p1 p2 p3 ∧ vkPolyCramerDet p1 p2 p3 ≤ 3 * 2 ^ 49 := by
    have hM : ∀ x y : Int, -(65536 : Int) ≤ x → x ≤ 65536 → -(2 ^ 33 : Int) ≤ y → y ≤ 2 ^ 33 →
        -(2 ^ 49 : Int) ≤ x * y ∧ x * y ≤ 2 ^ 49 := fun x y _ _ _ _ => by
      have : x.natAbs * y.natAbs ≤ 65536 * 2 ^ 33 := Nat.mul_le_mul (by omega) (by omega)
      have he := Int.natAbs_mul x y; omega
    have h1 := hM p1.a _ a1a a1b hm23bc1 hm23bc2
    have h2 := hM p1.b _ b1a b1b hm23ac1 hm23ac2
    have h3 := hM p1.c _ c1a c1b hm23ab1 hm23ab2
    have hEqBv : detBv = BitVec.ofInt 64 (vkPolyCramerDet p1 p2 p3) := by
      dsimp only [detBv, m23bcBv, m23acBv, m23abBv, p1, p2, p3]; unfold vkPolyCramerDet
      calc _ = BitVec.ofInt 64 (planes[iBv.toNat]'hiLt).a *
                BitVec.ofInt 64 (BitVec.ofInt 64 (planes[jBv.toNat]'hjLt).b *
                  BitVec.ofInt 64 (planes[lBv.toNat]'hlLt).c -
                  BitVec.ofInt 64 (planes[lBv.toNat]'hlLt).b *
                  BitVec.ofInt 64 (planes[jBv.toNat]'hjLt).c).toInt -
              BitVec.ofInt 64 (planes[iBv.toNat]'hiLt).b *
                BitVec.ofInt 64 (BitVec.ofInt 64 (planes[jBv.toNat]'hjLt).a *
                  BitVec.ofInt 64 (planes[lBv.toNat]'hlLt).c -
                  BitVec.ofInt 64 (planes[lBv.toNat]'hlLt).a *
                  BitVec.ofInt 64 (planes[jBv.toNat]'hjLt).c).toInt +
              BitVec.ofInt 64 (planes[iBv.toNat]'hiLt).c *
                BitVec.ofInt 64 (BitVec.ofInt 64 (planes[jBv.toNat]'hjLt).a *
                  BitVec.ofInt 64 (planes[lBv.toNat]'hlLt).b -
                  BitVec.ofInt 64 (planes[lBv.toNat]'hlLt).a *
                  BitVec.ofInt 64 (planes[jBv.toNat]'hjLt).b).toInt := by
            simp only [BitVec.ofInt_toInt]
        _ = _ := by
            rw [hm23bc, hm23ac, hm23ab]
            simp only [← BitVec.ofInt_mul, ← mat_ofInt_sub, ← BitVec.ofInt_add]
    have hDetBnd : -(3 * 2 ^ 49 : Int) ≤ vkPolyCramerDet p1 p2 p3 ∧
        vkPolyCramerDet p1 p2 p3 ≤ 3 * 2 ^ 49 := by
      unfold vkPolyCramerDet; dsimp only [p1, p2, p3] at h1 h2 h3 ⊢; omega
    exact ⟨by rw [hEqBv, vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩], hDetBnd.1, hDetBnd.2⟩
  -- Step loads of all 12 plane coefficients
  dsimp only [Func.wp, brep_vk_cramer_triple_body]
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only
  apply vkPoly_wp_load64 (by change loadVal m i64 (plPtr + iBv * 32#64) = _; rw [hB1]; exact la1)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + iBv * 32#64 + 8#64) = _; rw [hB1]; exact lb1)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + iBv * 32#64 + 16#64) = _; rw [hB1]; exact lc1)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + iBv * 32#64 + 24#64) = _; rw [hB1]; exact ld1)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only
  apply vkPoly_wp_load64 (by change loadVal m i64 (plPtr + jBv * 32#64) = _; rw [hB2]; exact la2)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + jBv * 32#64 + 8#64) = _; rw [hB2]; exact lb2)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + jBv * 32#64 + 16#64) = _; rw [hB2]; exact lc2)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + jBv * 32#64 + 24#64) = _; rw [hB2]; exact ld2)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only
  apply vkPoly_wp_load64 (by change loadVal m i64 (plPtr + lBv * 32#64) = _; rw [hB3]; exact la3)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + lBv * 32#64 + 8#64) = _; rw [hB3]; exact lb3)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + lBv * 32#64 + 16#64) = _; rw [hB3]; exact lc3)
  apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
  apply vkPoly_wp_load64 (by
    change loadVal m i64 (plPtr + lBv * 32#64 + 24#64) = _; rw [hB3]; exact ld3)
  -- Compute m23_bc, m23_ac, m23_ab, det, branch `det == 0`
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_add_vv; dsimp only
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro hcZ
    have hDet0 : vkPolyCramerDet p1 p2 p3 = 0 := by
      have := congrArg BitVec.toInt (vkPoly_eq_true hcZ)
      rw [hDetEq.1, show (0 : BitVec 64).toInt = 0 from rfl] at this; exact this
    refine hQ 3#64 m (Or.inr rfl) ⟨(fun h => by cases h), fun hne => ?_⟩
      (fun h => by cases h) (fun _ => hmOut)
    rw [vkPoly_getD_eq planes hiLt, vkPoly_getD_eq planes hjLt, vkPoly_getD_eq planes hlLt] at hne
    exact absurd hDet0 hne
  intro hcNe0
  have hDetNe0 : vkPolyCramerDet p1 p2 p3 ≠ 0 := fun hz => by
    have hEq : detBv = 0#64 := BitVec.eq_of_toInt_eq (by rw [hDetEq.1, hz]; rfl)
    exact vkPoly_eq_false hcNe0 hEq
  -- Compute remaining 6 minors & `-d1, -d2, -d3`
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
  apply mat_sub_iv; dsimp only; apply mat_sub_iv; dsimp only; apply mat_sub_iv; dsimp only
  have hNegD : ∀ d : Int, -(4294967296 : Int) ≤ d → d ≤ 4294967296 →
      ((0 : BitVec 64) - BitVec.ofInt 64 d).toInt = -d := fun d _ _ => by
    rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl,
      vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  have hnd1 := hNegD p1.d d1a d1b; have hnd2 := hNegD p2.d d2a d2b; have hnd3 := hNegD p3.d d3a d3b
  have hd1 := vkPoly_bv64_ofInt_toInt d1I; have hd2 := vkPoly_bv64_ofInt_toInt d2I
  have hd3 := vkPoly_bv64_ofInt_toInt d3I
  have hd1B : -(4294967296 : Int) ≤ p1.d ∧ p1.d ≤ 4294967296 := ⟨d1a, d1b⟩
  have hd2B : -(4294967296 : Int) ≤ p2.d ∧ p2.d ≤ 4294967296 := ⟨d2a, d2b⟩
  have hd3B : -(4294967296 : Int) ≤ p3.d ∧ p3.d ≤ 4294967296 := ⟨d3a, d3b⟩
  -- Compute `x` (3 terms)
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_add_vv; dsimp only; apply mat_wp_carry_add
  apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_add_vv; dsimp only; apply mat_wp_carry_add
  apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
  -- Compute `y` (3 terms)
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_add_vv; dsimp only; apply mat_wp_carry_add
  apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_add_vv; dsimp only; apply mat_wp_carry_add
  apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
  -- Compute `z` (3 terms)
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_add_vv; dsimp only; apply mat_wp_carry_add
  apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
  apply mat_mul_vv; dsimp only
  apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
  apply mat_add_vv; dsimp only; apply mat_wp_carry_add
  apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
  have ⟨hAlgX, hAlgY, hAlgZ⟩ := mat_cramer_alg p1 p2 p3
  have ⟨hXVal0, hXh1, hXh2⟩ := mat_cramer_sum3
    (x0 := 0 - BitVec.ofInt 64 p1.d) (y0 := m23bcBv)
    (x1 := BitVec.ofInt 64 p2.d)
    (y1 := BitVec.ofInt 64 p1.b * BitVec.ofInt 64 p3.c -
      BitVec.ofInt 64 p3.b * BitVec.ofInt 64 p1.c)
    (x2 := 0 - BitVec.ofInt 64 p3.d)
    (y2 := BitVec.ofInt 64 p1.b * BitVec.ofInt 64 p2.c -
      BitVec.ofInt 64 p2.b * BitVec.ofInt 64 p1.c)
    (by rw [hnd1, hm23bc]; exact mat_cramer_term_bnd ⟨by omega, by omega⟩ ⟨hm23bc1, hm23bc2⟩)
    (by rw [hd2, hm13bc]; exact mat_cramer_term_bnd hd2B ⟨hm13bc1, hm13bc2⟩)
    (by rw [hnd3, hm12bc]; exact mat_cramer_term_bnd ⟨by omega, by omega⟩ ⟨hm12bc1, hm12bc2⟩)
  have hXVal : _ = vkPolyCramerNumX p1 p2 p3 :=
    hXVal0.trans (by rw [hnd1, hm23bc, hd2, hm13bc, hnd3, hm12bc]; exact hAlgX)
  have ⟨hYVal0, hYh1, hYh2⟩ := mat_cramer_sum3
    (x0 := BitVec.ofInt 64 p1.d) (y0 := m23acBv)
    (x1 := 0 - BitVec.ofInt 64 p2.d)
    (y1 := BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p3.c -
      BitVec.ofInt 64 p3.a * BitVec.ofInt 64 p1.c)
    (x2 := BitVec.ofInt 64 p3.d)
    (y2 := BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p2.c -
      BitVec.ofInt 64 p2.a * BitVec.ofInt 64 p1.c)
    (by rw [hd1, hm23ac]; exact mat_cramer_term_bnd hd1B ⟨hm23ac1, hm23ac2⟩)
    (by rw [hnd2, hm13ac]; exact mat_cramer_term_bnd ⟨by omega, by omega⟩ ⟨hm13ac1, hm13ac2⟩)
    (by rw [hd3, hm12ac]; exact mat_cramer_term_bnd hd3B ⟨hm12ac1, hm12ac2⟩)
  have hYVal : _ = vkPolyCramerNumY p1 p2 p3 :=
    hYVal0.trans (by rw [hd1, hm23ac, hnd2, hm13ac, hd3, hm12ac]; exact hAlgY)
  have ⟨hZVal0, hZh1, hZh2⟩ := mat_cramer_sum3
    (x0 := 0 - BitVec.ofInt 64 p1.d) (y0 := m23abBv)
    (x1 := BitVec.ofInt 64 p2.d)
    (y1 := BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p3.b -
      BitVec.ofInt 64 p3.a * BitVec.ofInt 64 p1.b)
    (x2 := 0 - BitVec.ofInt 64 p3.d)
    (y2 := BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p2.b -
      BitVec.ofInt 64 p2.a * BitVec.ofInt 64 p1.b)
    (by rw [hnd1, hm23ab]; exact mat_cramer_term_bnd ⟨by omega, by omega⟩ ⟨hm23ab1, hm23ab2⟩)
    (by rw [hd2, hm13ab]; exact mat_cramer_term_bnd hd2B ⟨hm13ab1, hm13ab2⟩)
    (by rw [hnd3, hm12ab]; exact mat_cramer_term_bnd ⟨by omega, by omega⟩ ⟨hm12ab1, hm12ab2⟩)
  have hZVal : _ = vkPolyCramerNumZ p1 p2 p3 :=
    hZVal0.trans (by rw [hnd1, hm23ab, hd2, hm13ab, hnd3, hm12ab]; exact hAlgZ)
  -- Join group for `if (det < 0)` sign normalization
  apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64, i64])
    (P := fun (det', xlo', xhi', ylo', yhi', zlo', zhi', ()) ml' =>
      m = ml' ∧
      let hp := vkPolyCramerHomPt p1 p2 p3
      det'.toInt = hp.w ∧
      xhi'.toInt * (2 ^ 64 : Int) + (xlo'.toNat : Int) = hp.x ∧
      yhi'.toInt * (2 ^ 64 : Int) + (ylo'.toNat : Int) = hp.y ∧
      zhi'.toInt * (2 ^ 64 : Int) + (zlo'.toNat : Int) = hp.z)
  · rintro _Js ⟨det', xlo', xhi', ylo', yhi', zlo', zhi', ⟨⟩⟩ ml'
      ⟨rfl, hDw, hDx, hDy, hDz⟩
    simp only [Blocks.get]
    dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    have ⟨hS0, hm1⟩ := vkPoly_stBase xlo' (by omega) hmOutArr
    have ⟨hS1, hm2⟩ := vkPoly_stIdx 1 xhi' (by simp [hoL]) hm1
    have ⟨hS2, hm3⟩ := vkPoly_stIdx 2 ylo' (by simp [hoL]) hm2
    have ⟨hS3, hm4⟩ := vkPoly_stIdx 3 yhi' (by simp [hoL]) hm3
    have ⟨hS4, hm5⟩ := vkPoly_stIdx 4 zlo' (by simp [hoL]) hm4
    have ⟨hS5, hm6⟩ := vkPoly_stIdx 5 zhi' (by simp [hoL]) hm5
    have ⟨hS6, hm7⟩ := vkPoly_stIdx 6 det' (by simp [hoL]) hm6
    have ⟨hS7, hm8⟩ := vkPoly_stIdx 7 0#64 (by simp [hoL]) hm7
    refine ⟨hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7,
      hQ 1#64 _ (Or.inl rfl) ⟨fun _ => ?_, fun _ => rfl⟩ (fun _ => ?_) (fun h => by cases h)⟩
    · rw [vkPoly_getD_eq planes hiLt, vkPoly_getD_eq planes hjLt, vkPoly_getD_eq planes hlLt]
      exact hDetNe0
    · rw [mat_set8_eq oWs hoL] at hm8
      rw [vkPoly_getD_eq planes hiLt, vkPoly_getD_eq planes hjLt, vkPoly_getD_eq planes hlLt]
      obtain ⟨m1, m2, hu, hdj, hArr, hRm⟩ := sep_iff.mp hm8
      refine sep_iff.mpr ⟨m1, m2, hu, hdj,
        ⟨⟨xlo'.toNat, xhi'.toInt⟩, ⟨ylo'.toNat, yhi'.toInt⟩, ⟨zlo'.toNat, zhi'.toInt⟩, 0,
          ⟨xlo'.isLt, vkPoly_bv64_toInt_inRange xhi'⟩,
          ⟨ylo'.isLt, vkPoly_bv64_toInt_inRange yhi'⟩,
          ⟨zlo'.isLt, vkPoly_bv64_toInt_inRange zhi'⟩,
          hDw ▸ vkPoly_bv64_toInt_inRange det', by decide, hDx, hDy, hDz, ?_⟩, hRm⟩
      rw [← hDw]
      simpa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_toInt] using hArr
  · intro Js hJs
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro hcNeg
      have hNeg : vkPolyCramerDet p1 p2 p3 < 0 := by
        have := vkPoly_slt_true hcNeg
        rw [hDetEq.1, show (0 : BitVec 64).toInt = 0 from rfl] at this; exact this
      apply mat_sub_iv; dsimp only
      apply mat_wp_i128_neg; dsimp only
      apply mat_wp_i128_neg; dsimp only
      apply mat_wp_i128_neg; dsimp only
      dsimp only [p1, p2, p3, m23bcBv, m23acBv, m23abBv] at hXh1 hXh2 hYh1 hYh2 hZh1 hZh2
      have hcB : ∀ x : BitVec 64, (if x = 0#64 then (0 : Int) else 1) ≤ 1 ∧
          0 ≤ (if x = 0#64 then (0 : Int) else 1) := fun _ => by split <;> omega
      apply hJs _ m; refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [Arg.val]; unfold vkPolyCramerHomPt; simp only [hNeg, ↓reduceIte]
        rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl, hDetEq.1,
          Int.bmod_eq_of_le (by omega) (by omega)]; omega
      · dsimp only [Arg.val]; unfold vkPolyCramerHomPt; simp only [hNeg, ↓reduceIte]
        rw [vkPoly_bv_i128_neg_exact, hXVal]
        have := hcB ((0 - BitVec.ofInt 64 p1.d) * m23bcBv + BitVec.ofInt 64 p2.d *
          (BitVec.ofInt 64 p1.b * BitVec.ofInt 64 p3.c -
           BitVec.ofInt 64 p3.b * BitVec.ofInt 64 p1.c) +
          (0 - BitVec.ofInt 64 p3.d) *
          (BitVec.ofInt 64 p1.b * BitVec.ofInt 64 p2.c -
           BitVec.ofInt 64 p2.b * BitVec.ofInt 64 p1.c))
        exact ⟨by omega, by omega⟩
      · dsimp only [Arg.val]; unfold vkPolyCramerHomPt; simp only [hNeg, ↓reduceIte]
        rw [vkPoly_bv_i128_neg_exact, hYVal]
        have := hcB (BitVec.ofInt 64 p1.d * m23acBv + (0 - BitVec.ofInt 64 p2.d) *
          (BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p3.c -
           BitVec.ofInt 64 p3.a * BitVec.ofInt 64 p1.c) +
          BitVec.ofInt 64 p3.d *
          (BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p2.c -
           BitVec.ofInt 64 p2.a * BitVec.ofInt 64 p1.c))
        exact ⟨by omega, by omega⟩
      · dsimp only [Arg.val]; unfold vkPolyCramerHomPt; simp only [hNeg, ↓reduceIte]
        rw [vkPoly_bv_i128_neg_exact, hZVal]
        have := hcB ((0 - BitVec.ofInt 64 p1.d) * m23abBv + BitVec.ofInt 64 p2.d *
          (BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p3.b -
           BitVec.ofInt 64 p3.a * BitVec.ofInt 64 p1.b) +
          (0 - BitVec.ofInt 64 p3.d) *
          (BitVec.ofInt 64 p1.a * BitVec.ofInt 64 p2.b -
           BitVec.ofInt 64 p2.a * BitVec.ofInt 64 p1.b))
        exact ⟨by omega, by omega⟩
    intro hcGe0
    have hGe0 : ¬ vkPolyCramerDet p1 p2 p3 < 0 := by
      have := vkPoly_slt_false hcGe0
      rw [hDetEq.1, show (0 : BitVec 64).toInt = 0 from rfl] at this; omega
    apply hJs _ m
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [Arg.val]; unfold vkPolyCramerHomPt; simp only [hGe0, ↓reduceIte])
    · exact hDetEq.1
    · exact hXVal
    · exact hYVal
    · exact hZVal

#assert_std3 brep_vk_cramer_triple_wp

/-! ## 4. `36`: `brep_vk_check_pt_in_hspaces_wp` -/

private theorem mat_evalHom_step {xlo xhi ylo yhi zlo zhi detBv pa pb pc pd : BitVec 64}
    (hxB : -(2 ^ 68 : Int) ≤ xhi.toInt * (2 ^ 64 : Int) + (xlo.toNat : Int) ∧
           xhi.toInt * (2 ^ 64 : Int) + (xlo.toNat : Int) ≤ 2 ^ 68)
    (hyB : -(2 ^ 68 : Int) ≤ yhi.toInt * (2 ^ 64 : Int) + (ylo.toNat : Int) ∧
           yhi.toInt * (2 ^ 64 : Int) + (ylo.toNat : Int) ≤ 2 ^ 68)
    (hzB : -(2 ^ 68 : Int) ≤ zhi.toInt * (2 ^ 64 : Int) + (zlo.toNat : Int) ∧
           zhi.toInt * (2 ^ 64 : Int) + (zlo.toNat : Int) ≤ 2 ^ 68)
    (hwB : 0 < detBv.toInt ∧ detBv.toInt ≤ 2 ^ 52)
    (hPl : VkPolyHspaceBounded ⟨pa.toInt, pb.toInt, pc.toInt, pd.toInt⟩) :
    let lo0 := xlo * pa
    let hi0 := xhi * pa + BitVec.ofInt 64 (vkPolyMulU64I64Hi xlo.toNat pa.toInt)
    let lo1 := lo0 + ylo * pb
    let c1 : BitVec 64 := if lo1.toNat < lo0.toNat then 1#64 else 0#64
    let hi1 := hi0 + (yhi * pb + BitVec.ofInt 64 (vkPolyMulU64I64Hi ylo.toNat pb.toInt)) + c1
    let lo2 := lo1 + zlo * pc
    let c2 : BitVec 64 := if lo2.toNat < lo1.toNat then 1#64 else 0#64
    let hi2 := hi1 + (zhi * pc + BitVec.ofInt 64 (vkPolyMulU64I64Hi zlo.toNat pc.toInt)) + c2
    let lo3 := lo2 + pd * detBv
    let c3 : BitVec 64 := if lo3.toNat < lo2.toNat then 1#64 else 0#64
    let hi3 := hi2 + BitVec.ofInt 64 (vkPolyMul128Hi pd.toInt detBv.toInt) + c3
    hi3.toInt * (2 ^ 64 : Int) + (lo3.toNat : Int) =
      (xhi.toInt * (2 ^ 64 : Int) + (xlo.toNat : Int)) * pa.toInt +
      (yhi.toInt * (2 ^ 64 : Int) + (ylo.toNat : Int)) * pb.toInt +
      (zhi.toInt * (2 ^ 64 : Int) + (zlo.toNat : Int)) * pc.toInt + pd.toInt * detBv.toInt := by
  rcases hPl with ⟨pa1, pa2, pb1, pb2, pc1, pc2, _, pd1, pd2⟩
  unfold vkPolyHspaceNBound at pa1 pa2 pb1 pb2 pc1 pc2
  unfold vkPolyHspaceDBound at pd1 pd2
  dsimp only at pa1 pa2 pb1 pb2 pc1 pc2 pd1 pd2 ⊢
  have hLox := xlo.isLt; have hLoy := ylo.isLt; have hLoz := zlo.isLt
  have hU : ∀ (lo hi c : BitVec 64),
      -(2 ^ 68 : Int) ≤ hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) →
      hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) ≤ 2 ^ 68 →
      -(65536 : Int) ≤ c.toInt → c.toInt ≤ 65536 →
      let phi := hi * c + BitVec.ofInt 64 (vkPolyMulU64I64Hi lo.toNat c.toInt)
      phi.toInt * (2 ^ 64 : Int) + ((lo * c).toNat : Int) =
        (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) * c.toInt ∧
      -(2 ^ 24 : Int) ≤ phi.toInt ∧ phi.toInt ≤ 2 ^ 24 := by
    intro lo hi c h1 h2 hc1 hc2
    have hLoLt := lo.isLt
    have hRec := vkPoly_mul_u64_i64_reconstruct lo c
    have hProd : -(2 ^ 84 : Int) ≤ (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) * c.toInt ∧
        (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) * c.toInt ≤ 2 ^ 84 := by
      have : (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)).natAbs * c.toInt.natAbs ≤
          2 ^ 68 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      have he := Int.natAbs_mul (hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)) c.toInt; omega
    have hHiB : -(20 : Int) ≤ hi.toInt ∧ hi.toInt ≤ 20 := by omega
    have hHcB : -(2 ^ 22 : Int) ≤ hi.toInt * c.toInt ∧ hi.toInt * c.toInt ≤ 2 ^ 22 := by
      have : hi.toInt.natAbs * c.toInt.natAbs ≤ 20 * 65536 := Nat.mul_le_mul (by omega) (by omega)
      have he := Int.natAbs_mul hi.toInt c.toInt; omega
    have hMuB : -(65536 : Int) ≤ vkPolyMulU64I64Hi lo.toNat c.toInt ∧
        vkPolyMulU64I64Hi lo.toNat c.toInt ≤ 65536 := by
      have h0 : ((lo.toNat : Int) * c.toInt).natAbs ≤ 2 ^ 64 * 65536 := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
      have hLt2 := (lo * c).isLt; omega
    have hVal := vkPoly_i128_mul_u64_i64_val lo hi c ⟨by omega, by omega⟩
    dsimp only at hVal ⊢
    have hLt2 := (lo * c).isLt
    exact ⟨hVal, by omega, by omega⟩
  have ⟨hX, hxH1, hxH2⟩ := hU xlo xhi pa hxB.1 hxB.2 pa1 pa2
  have ⟨hY, hyH1, hyH2⟩ := hU ylo yhi pb hyB.1 hyB.2 pb1 pb2
  have ⟨hZ, hzH1, hzH2⟩ := hU zlo zhi pc hzB.1 hzB.2 pc1 pc2
  have hWdB : -(2 ^ 84 : Int) ≤ pd.toInt * detBv.toInt ∧ pd.toInt * detBv.toInt ≤ 2 ^ 84 := by
    have : pd.toInt.natAbs * detBv.toInt.natAbs ≤ 4294967296 * 2 ^ 52 :=
      Nat.mul_le_mul (by omega) (by omega)
    have he := Int.natAbs_mul pd.toInt detBv.toInt; omega
  have hWr := mat_mul128_reconstruct pd detBv
  have hWhB := mat_mul128_hi_inI64 (a := pd) (b := detBv) ⟨by omega, by omega⟩
  have hWhEq : (BitVec.ofInt 64 (vkPolyMul128Hi pd.toInt detBv.toInt)).toInt =
      vkPolyMul128Hi pd.toInt detBv.toInt := vkPoly_bv64_ofInt_toInt ⟨by omega, by omega⟩
  let hxH := xhi * pa + BitVec.ofInt 64 (vkPolyMulU64I64Hi xlo.toNat pa.toInt)
  let hyH := yhi * pb + BitVec.ofInt 64 (vkPolyMulU64I64Hi ylo.toNat pb.toInt)
  let hzH := zhi * pc + BitVec.ofInt 64 (vkPolyMulU64I64Hi zlo.toNat pc.toInt)
  let hwH := BitVec.ofInt 64 (vkPolyMul128Hi pd.toInt detBv.toInt)
  have hc1B : (0 : Int) ≤ (if (xlo * pa + ylo * pb).toNat < (xlo * pa).toNat
      then (1 : Int) else 0) ∧
      (if (xlo * pa + ylo * pb).toNat < (xlo * pa).toNat then (1 : Int) else 0) ≤ 1 := by
    split <;> omega
  have hS1 := vkPoly_i128_add_carry (xlo * pa) hxH (ylo * pb) hyH
    (by dsimp only [hxH, hyH]; exact ⟨by omega, by omega⟩)
  dsimp only [hxH, hyH] at hS1; rw [hX, hY] at hS1
  let h1H := hxH + hyH + if (xlo * pa + ylo * pb).toNat < (xlo * pa).toNat then 1#64 else 0#64
  have hHi1B : -(2 ^ 26 : Int) ≤ h1H.toInt ∧ h1H.toInt ≤ 2 ^ 26 := by
    dsimp only [h1H, hxH, hyH]
    have h1 := (xlo * pa).isLt; have h2 := (ylo * pb).isLt; have h3 := (xlo * pa + ylo * pb).isLt
    omega
  have hc2B : (0 : Int) ≤ (if (xlo * pa + ylo * pb + zlo * pc).toNat < (xlo * pa + ylo * pb).toNat
      then (1 : Int) else 0) ∧
      (if (xlo * pa + ylo * pb + zlo * pc).toNat < (xlo * pa + ylo * pb).toNat
      then (1 : Int) else 0) ≤ 1 := by split <;> omega
  have hS2 := vkPoly_i128_add_carry (xlo * pa + ylo * pb) h1H (zlo * pc) hzH
    (by dsimp only [hzH]; exact ⟨by omega, by omega⟩)
  dsimp only [h1H, hxH, hyH, hzH] at hS2; rw [hS1, hZ] at hS2
  let h2H := h1H + hzH +
    if (xlo * pa + ylo * pb + zlo * pc).toNat < (xlo * pa + ylo * pb).toNat then 1#64 else 0#64
  have hHi2B : -(2 ^ 28 : Int) ≤ h2H.toInt ∧ h2H.toInt ≤ 2 ^ 28 := by
    dsimp only [h2H, h1H, hxH, hyH, hzH]
    have h1 := (xlo * pa + ylo * pb).isLt; have h2 := (zlo * pc).isLt
    have h3 := (xlo * pa + ylo * pb + zlo * pc).isLt; omega
  have hc3B : (0 : Int) ≤ (if (xlo * pa + ylo * pb + zlo * pc + pd * detBv).toNat <
      (xlo * pa + ylo * pb + zlo * pc).toNat then (1 : Int) else 0) ∧
      (if (xlo * pa + ylo * pb + zlo * pc + pd * detBv).toNat <
      (xlo * pa + ylo * pb + zlo * pc).toNat then (1 : Int) else 0) ≤ 1 := by split <;> omega
  have hS3 := vkPoly_i128_add_carry (xlo * pa + ylo * pb + zlo * pc) h2H (pd * detBv) hwH
    (by dsimp only [hwH]; rw [hWhEq]; exact ⟨by omega, by omega⟩)
  dsimp only [h2H, h1H, hxH, hyH, hzH, hwH] at hS3; rw [hWhEq, hS2, hWr] at hS3; exact hS3

public theorem brep_vk_check_pt_in_hspaces_wp (Γ : Env)
    (hMulU : Γ.Has "brep_vk_mul_u64_i64_hi" brepVkMulU64I64HiSpec)
    (hMulHi : Γ.Has "brep_vk_mul128_hi" brepVkMul128HiSpec) :
    ∀ xs m Q X, brepVkCheckPtInHspacesSpec xs m Q X →
      Func.wp Γ brep_vk_check_pt_in_hspaces.body xs m Q X := by
  dsimp only [brep_vk_check_pt_in_hspaces]
  rintro ⟨plPtr, kBv, ptPtr, ⟨⟩⟩ m Q X
    ⟨planes, pt, hPlRo, hPtRo, hLen, hPlBnd, hx1, hx2, hy1, hy2, hz1, hz2, hwLe, hQ⟩
  rcases hPtRo with ⟨nx, ny, nz, _, hnxW, hnyW, hnzW, hwI, _, hnxV, hnyV, hnzV,
    lxlo, lxhi, lylo, lyhi, lzlo, lzhi, ldet, _⟩
  dsimp only [Func.wp, brep_vk_check_pt_in_hspaces_body]
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 ldet
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  apply vkPoly_wp_jnz
  · intro hcLe0
    have hLe0 : pt.w ≤ 0 := by
      have := vkPoly_sle_true hcLe0
      rw [vkPoly_bv64_ofInt_toInt hwI, show (0 : BitVec 64).toInt = 0 from rfl] at this; exact this
    exact hQ 6#64 (Or.inr rfl) ⟨(fun h => by cases h), fun ⟨hwPos, _⟩ => by omega⟩
  intro hcGt0
  have hwPos : 0 < pt.w := by
    have := vkPoly_sle_false hcGt0
    rw [vkPoly_bv64_ofInt_toInt hwI, show (0 : BitVec 64).toInt = 0 from rfl] at this; omega
  have hDetToInt : (BitVec.ofInt 64 pt.w).toInt = pt.w := vkPoly_bv64_ofInt_toInt hwI
  have hxEq : (BitVec.ofInt 64 nx.hi).toInt * (2 ^ 64 : Int) +
      ((BitVec.ofNat 64 nx.lo).toNat : Int) = pt.x := by
    rw [vkPoly_bv64_ofInt_toInt ⟨hnxW.2.1, hnxW.2.2⟩, vkPoly_bv64_ofNat_toNat hnxW.1]; exact hnxV
  have hyEq : (BitVec.ofInt 64 ny.hi).toInt * (2 ^ 64 : Int) +
      ((BitVec.ofNat 64 ny.lo).toNat : Int) = pt.y := by
    rw [vkPoly_bv64_ofInt_toInt ⟨hnyW.2.1, hnyW.2.2⟩, vkPoly_bv64_ofNat_toNat hnyW.1]; exact hnyV
  have hzEq : (BitVec.ofInt 64 nz.hi).toInt * (2 ^ 64 : Int) +
      ((BitVec.ofNat 64 nz.lo).toNat : Int) = pt.z := by
    rw [vkPoly_bv64_ofInt_toInt ⟨hnzW.2.1, hnzW.2.2⟩, vkPoly_bv64_ofNat_toNat hnzW.1]; exact hnzV
  apply vkPoly_wp_load64 lxlo
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lxhi
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lylo
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lyhi
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lzlo
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lzhi
  floop_inv
    (inv := fun (mi, ()) ml =>
      m = ml ∧ mi.toNat ≤ planes.length ∧
      ∀ idx, idx < mi.toNat →
        evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD idx default)) ≤ 0)
    (μ := fun (mi, ()) => planes.length - mi.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  rename_i ihM hmiLe hPrev
  constructor
  · intro hcLt
    dsimp only [Arg.val] at hcLt
    have hmiLt : mi.toNat < planes.length := by have := vkPoly_ult_true hcLt; omega
    have ⟨paI, pbI, pcI, pdI, lpa, lpb, lpc, lpd⟩ := hPlRo.2 mi.toNat hmiLt
    have hBase : plPtr + mi * 32#64 = plPtr + BitVec.ofNat 64 (32 * mi.toNat) :=
      vkPoly_bv64_mul_stride plPtr mi 32 (by decide)
    have hPlEq : (⟨(BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a).toInt,
        (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b).toInt,
        (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c).toInt,
        (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).d).toInt⟩ : Plane3D) =
        planes[mi.toNat]'hmiLt := by
      rw [vkPoly_bv64_ofInt_toInt paI, vkPoly_bv64_ofInt_toInt pbI,
        vkPoly_bv64_ofInt_toInt pcI, vkPoly_bv64_ofInt_toInt pdI]
    apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only
    apply vkPoly_wp_load64 (by change loadVal m i64 (plPtr + mi * 32#64) = _; rw [hBase]; exact lpa)
    apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (plPtr + mi * 32#64 + 8#64) = _; rw [hBase]; exact lpb)
    apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (plPtr + mi * 32#64 + 16#64) = _; rw [hBase]; exact lpc)
    apply mat_mul_vi; dsimp only; apply mat_add_vv; dsimp only; apply mat_add_vi; dsimp only
    apply vkPoly_wp_load64 (by
      change loadVal m i64 (plPtr + mi * 32#64 + 24#64) = _; rw [hBase]; exact lpd)
    apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only
    apply wp_call_of_spec; apply hMulU; dsimp only [brepVkMulU64I64HiSpec, vals, Arg.val]
    apply mat_add_vv; dsimp only
    apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only
    apply wp_call_of_spec; apply hMulU; dsimp only [brepVkMulU64I64HiSpec, vals, Arg.val]
    apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
    apply mat_wp_carry_add; apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
    apply mat_mul_vv; dsimp only; apply mat_mul_vv; dsimp only
    apply wp_call_of_spec; apply hMulU; dsimp only [brepVkMulU64I64HiSpec, vals, Arg.val]
    apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
    apply mat_wp_carry_add; apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
    apply mat_mul_vv; dsimp only
    apply wp_call_of_spec; apply hMulHi; dsimp only [brepVkMul128HiSpec, vals, Arg.val]
    apply mat_add_vv; dsimp only; apply mat_wp_carry_add
    apply mat_add_vv; dsimp only; apply mat_add_vv; dsimp only
    have hEvalEq := mat_evalHom_step
      (xlo := BitVec.ofNat 64 nx.lo) (xhi := BitVec.ofInt 64 nx.hi)
      (ylo := BitVec.ofNat 64 ny.lo) (yhi := BitVec.ofInt 64 ny.hi)
      (zlo := BitVec.ofNat 64 nz.lo) (zhi := BitVec.ofInt 64 nz.hi)
      (detBv := BitVec.ofInt 64 pt.w)
      (pa := BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a)
      (pb := BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b)
      (pc := BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c)
      (pd := BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).d)
      (by rw [hxEq]; exact ⟨hx1, hx2⟩) (by rw [hyEq]; exact ⟨hy1, hy2⟩)
      (by rw [hzEq]; exact ⟨hz1, hz2⟩) (by rw [hDetToInt]; exact ⟨hwPos, hwLe⟩)
      (by rw [hPlEq]; exact hPlBnd mi.toNat hmiLt)
    dsimp only at hEvalEq
    rw [hxEq, hyEq, hzEq, hDetToInt, vkPoly_bv64_ofInt_toInt paI, vkPoly_bv64_ofInt_toInt pbI,
      vkPoly_bv64_ofInt_toInt pcI, vkPoly_bv64_ofInt_toInt pdI] at hEvalEq
    have hHomDef : pt.x * (planes[mi.toNat]'hmiLt).a + pt.y * (planes[mi.toNat]'hmiLt).b +
        pt.z * (planes[mi.toNat]'hmiLt).c + (planes[mi.toNat]'hmiLt).d * pt.w =
        evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default)) := by
      rw [vkPoly_getD_eq planes hmiLt]; unfold evalHomPlaneInt vkPolyPlaneToHom; dsimp only; grind
    rw [hHomDef] at hEvalEq
    let elo := BitVec.ofNat 64 nx.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a +
      BitVec.ofNat 64 ny.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b +
      BitVec.ofNat 64 nz.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c +
      BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).d * BitVec.ofInt 64 pt.w
    let ehi := BitVec.ofInt 64 nx.hi * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a +
      BitVec.ofInt 64 (vkPolyMulU64I64Hi (BitVec.ofNat 64 nx.lo).toNat
        (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a).toInt) +
      (BitVec.ofInt 64 ny.hi * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b +
        BitVec.ofInt 64 (vkPolyMulU64I64Hi (BitVec.ofNat 64 ny.lo).toNat
          (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b).toInt)) +
      (if (BitVec.ofNat 64 nx.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a +
          BitVec.ofNat 64 ny.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b).toNat <
          (BitVec.ofNat 64 nx.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a).toNat
        then 1#64 else 0#64) +
      (BitVec.ofInt 64 nz.hi * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c +
        BitVec.ofInt 64 (vkPolyMulU64I64Hi (BitVec.ofNat 64 nz.lo).toNat
          (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c).toInt)) +
      (if (BitVec.ofNat 64 nx.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a +
          BitVec.ofNat 64 ny.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b +
          BitVec.ofNat 64 nz.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c).toNat <
          (BitVec.ofNat 64 nx.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a +
          BitVec.ofNat 64 ny.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b).toNat
        then 1#64 else 0#64) +
      BitVec.ofInt 64 (vkPolyMul128Hi (BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).d).toInt
        (BitVec.ofInt 64 pt.w).toInt) +
      (if (BitVec.ofNat 64 nx.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a +
          BitVec.ofNat 64 ny.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b +
          BitVec.ofNat 64 nz.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c +
          BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).d * BitVec.ofInt 64 pt.w).toNat <
          (BitVec.ofNat 64 nx.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).a +
          BitVec.ofNat 64 ny.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).b +
          BitVec.ofNat 64 nz.lo * BitVec.ofInt 64 (planes[mi.toNat]'hmiLt).c).toNat
        then 1#64 else 0#64)
    have hPosIff := vkPoly_i128_pos_iff elo ehi
    have hEvalEq' : ehi.toInt * (2 ^ 64 : Int) + (elo.toNat : Int) =
        evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default)) := by
      dsimp only [elo, ehi]
      rw [vkPoly_bv64_ofInt_toInt paI, vkPoly_bv64_ofInt_toInt pbI,
        vkPoly_bv64_ofInt_toInt pcI, vkPoly_bv64_ofInt_toInt pdI, hDetToInt]
      exact hEvalEq
    rw [hEvalEq'] at hPosIff
    have hFail : 0 < evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default)) →
        Q (6#64, ()) m := fun hGt =>
      hQ 6#64 (Or.inr rfl) ⟨(fun h => by cases h), fun ⟨_, hAll⟩ => by
        have := hAll mi.toNat hmiLt; omega⟩
    have hStepInv : evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default)) ≤ 0 →
        (m = m ∧ (mi + 1).toNat ≤ planes.length ∧
         ∀ idx, idx < (mi + 1).toNat →
           evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD idx default)) ≤ 0) := fun hLe => by
      have hInc := vkPoly_bv64_add1_toNat (x := mi) (by have := hPlRo.1; omega)
      refine ⟨rfl, mat_inc_le hmiLt (by have := hPlRo.1; omega), fun idx hidx => ?_⟩
      rw [hInc] at hidx; by_cases hlt : idx < mi.toNat
      · exact hPrev idx hlt
      · have heq : idx = mi.toNat := by omega
        subst heq; exact hLe
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro hcHiGt
      have hGt : 0 < ehi.toInt := by
        have := vkPoly_sgt_true hcHiGt
        rw [show (0 : BitVec 64).toInt = 0 from rfl] at this; exact this
      exact hFail (hPosIff.mpr (Or.inl hGt))
    intro hcHiLe
    have hHiLe : ehi.toInt ≤ 0 := by
      have := vkPoly_sgt_false hcHiLe
      rw [show (0 : BitVec 64).toInt = 0 from rfl] at this; omega
    intro Jst ⟨hJst, _⟩
    have hGoStep : evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default)) ≤ 0 →
        Jst.1 () m := fun hLe => hJst () m (by
      dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      exact ihM (mi + 1, ()) m (mat_inc_dec hmiLt (by have := hPlRo.1; omega)) (hStepInv hLe))
    apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
    apply vkPoly_wp_jnz
    · intro hcHi0
      have hHi0 : ehi.toInt = 0 := by
        have := congrArg BitVec.toInt (vkPoly_eq_true hcHi0)
        rw [show (0 : BitVec 64).toInt = 0 from rfl] at this; exact this
      apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
      apply vkPoly_wp_jnz
      · intro hcLoNe0
        exact hFail (hPosIff.mpr (Or.inr ⟨hHi0, vkPoly_ne_true hcLoNe0⟩))
      intro hcLo0
      have hLo0 : elo = 0#64 := vkPoly_ne_false hcLo0
      have hLe : evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default)) ≤ 0 := by
        by_cases hPos : 0 < evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default))
        · rcases hPosIff.mp hPos with h1 | ⟨_, h2⟩
          · omega
          · exact absurd hLo0 h2
        · omega
      exact hGoStep hLe
    intro hcHiNe0
    have hHiNeg : ¬ 0 < ehi.toInt ∧ ehi.toInt ≠ 0 :=
      ⟨by omega, fun hz => vkPoly_eq_false hcHiNe0 (BitVec.eq_of_toInt_eq hz)⟩
    have hLe : evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default)) ≤ 0 := by
      by_cases hPos : 0 < evalHomPlaneInt pt (vkPolyPlaneToHom (planes.getD mi.toNat default))
      · rcases hPosIff.mp hPos with h1 | ⟨h2, _⟩
        · exact absurd h1 hHiNeg.1
        · exact absurd h2 hHiNeg.2
      · omega
    exact hGoStep hLe
  intro hcGe
  dsimp only [Arg.val] at hcGe
  have hmiEq : mi.toNat = planes.length := by have := vkPoly_ult_false hcGe; omega
  exact hQ 1#64 (Or.inl rfl) ⟨fun _ => ⟨hwPos, fun idx hidx => hPrev idx (by omega)⟩, fun _ => rfl⟩

#assert_std3 brep_vk_check_pt_in_hspaces_wp

/-! ## 5. `37`: `brep_vk_reduce_cramer_vert_wp` -/

private theorem mat_two_mul_or1 (a : Nat) : (2 * a) ||| 1 = 2 * a + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ n =>
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (1 : Nat) / 2 = 0 := rfl
    have h2 : (2 * a) / 2 = a := by omega
    have h3 : (2 * a + 1) / 2 = a := by omega
    rw [h1, h2, h3]; simp

private theorem mat_shl1_or_bit {r lo bit : BitVec 64}
    (hr : r.toNat < 2 ^ 62) (hbit : bit.toNat < 64) :
    ((r <<< ((1 : BitVec 64).toNat % 64)) ||| ((lo >>> (bit.toNat % 64)) &&& 1)).toNat =
      2 * r.toNat + (lo.toNat / 2 ^ bit.toNat) % 2 := by
  have h1 : (r <<< ((1 : BitVec 64).toNat % 64)).toNat = 2 * r.toNat := by
    rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have h2 : ((lo >>> (bit.toNat % 64)) &&& 1).toNat = (lo.toNat / 2 ^ bit.toNat) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hbit,
      Nat.shiftRight_eq_div_pow, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hDisj : ∀ a b : Nat, b ≤ 1 → (2 * a) ||| b = 2 * a + b := fun a b hb => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · simp
    · exact mat_two_mul_or1 a
  rw [BitVec.toNat_or, h1, h2]; exact hDisj r.toNat _ (by omega)

private theorem mat_shl1_toNat {q : BitVec 64} (hq : q.toNat < 2 ^ 63) :
    (q <<< ((1 : BitVec 64).toNat % 64)).toNat = 2 * q.toNat := by
  rw [BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat % 64 = 1 from rfl,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]

private theorem mat_shl1_or1_toNat {q : BitVec 64} (hq : q.toNat < 2 ^ 63) :
    ((q <<< ((1 : BitVec 64).toNat % 64)) ||| 1).toNat = 2 * q.toNat + 1 := by
  rw [BitVec.toNat_or, mat_shl1_toNat hq, show (1 : BitVec 64).toNat = 1 from rfl]
  exact mat_two_mul_or1 q.toNat

private theorem mat_div_pow2_step (x k : Nat) :
    x / 2 ^ k = 2 * (x / 2 ^ (k + 1)) + (x / 2 ^ k) % 2 := by
  have hD : x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hD]; omega

private theorem mat_mod_step {u x g r1 : Nat} (_hg : 0 < g) (hr : r1 < 2 * g)
    (hMod : r1 % g = (2 * u + x) % g) :
    (if g ≤ r1 then r1 - g else r1) < g ∧
    (if g ≤ r1 then r1 - g else r1) = (2 * u + x) % g := by
  by_cases hge : g ≤ r1
  · simp only [hge, ↓reduceIte]
    have hEq : (r1 - g) % g = r1 % g := by
      rw [← Nat.add_mod_right (r1 - g) g, Nat.sub_add_cancel hge]
    rw [← hMod, ← hEq, Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, rfl⟩
  · simp only [hge, ↓reduceIte]
    rw [← hMod, Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, rfl⟩

private theorem mat_i128_abs {lo hi : BitVec 64}
    (hB : -(2 ^ 68 : Int) ≤ hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) ∧
          hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) ≤ 2 ^ 68) :
    let val := hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int)
    let neg : BitVec 64 := if hi.slt 0#64 then 1#64 else 0#64
    let lo' : BitVec 64 := if hi.slt 0#64 then (if lo = 0#64 then lo else 0#64 - lo) else lo
    let uhi : BitVec 64 := if hi.slt 0#64 then
      (if lo = 0#64 then 0#64 - hi else (0#64 - hi) - 1#64) else hi
    uhi.toNat * 2 ^ 64 + lo'.toNat = val.natAbs ∧
    (neg = 1#64 ↔ val < 0) ∧ (neg = 0#64 ↔ 0 ≤ val) ∧ uhi.toNat ≤ 32 := by
  have hloLt := lo.isLt
  have hHiB : -(20 : Int) ≤ hi.toInt ∧ hi.toInt ≤ 20 := by omega
  dsimp only
  by_cases hNeg : hi.toInt < 0
  · have hSlt : hi.slt 0#64 = true := by
      simpa [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 from rfl] using hNeg
    simp only [hSlt, ↓reduceIte]
    have hNegEq := vkPoly_bv_i128_neg_exact lo hi (by split <;> exact ⟨by omega, by omega⟩)
    dsimp only at hNegEq
    have hValNeg : hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) < 0 := by omega
    have hUhiNN : 0 ≤ (if lo = 0#64 then 0#64 - hi else (0#64 - hi) - 1#64).toInt := by
      have h1 := (if lo = 0#64 then lo else 0#64 - lo).isLt; omega
    have hUhiToNat : ((if lo = 0#64 then 0#64 - hi else (0#64 - hi) - 1#64).toNat : Int) =
        (if lo = 0#64 then 0#64 - hi else (0#64 - hi) - 1#64).toInt := by
      let u := if lo = 0#64 then 0#64 - hi else (0#64 - hi) - 1#64
      have hC := BitVec.toInt_eq_toNat_cond (x := u)
      by_cases hc : 2 * u.toNat < 2 ^ 64
      · simp only [u, hc, ↓reduceIte] at hC; exact hC.symm
      · simp only [u, hc, ↓reduceIte] at hC; have := u.isLt; omega
    refine ⟨by omega, ⟨fun _ => hValNeg, fun _ => trivial⟩,
      ⟨(fun h => by cases h), fun h => by omega⟩, by omega⟩
  · have hSlt : hi.slt 0#64 = false := by
      simp [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 from rfl]; omega
    simp only [hSlt, Bool.false_eq_true, ↓reduceIte]
    have hValNN : 0 ≤ hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) := by omega
    have hHiToNat : (hi.toNat : Int) = hi.toInt := by
      have hC := BitVec.toInt_eq_toNat_cond (x := hi)
      by_cases hc : 2 * hi.toNat < 2 ^ 64
      · simp only [hc, ↓reduceIte] at hC; exact hC.symm
      · simp only [hc, ↓reduceIte] at hC; have := hi.isLt; omega
    refine ⟨by omega, ⟨(fun h => by cases h), fun h => by omega⟩,
      ⟨fun _ => hValNN, fun _ => trivial⟩, by omega⟩

private theorem mat_homPtEq_of_scale {vx vy vz vw px py pz pw g : Int}
    (_hg : 0 < g) (_hw : 0 < pw)
    (hx : vx * g = px) (hy : vy * g = py) (hz : vz * g = pz) (hvw : vw * g = pw) :
    homPtEq ⟨vx, vy, vz, vw⟩ ⟨px, py, pz, pw⟩ = true := by
  unfold homPtEq
  have h1 : vx * pw = px * vw := by rw [← hvw, ← hx]; grind
  have h2 : vy * pw = py * vw := by rw [← hvw, ← hy]; grind
  have h3 : vz * pw = pz * vw := by rw [← hvw, ← hz]; grind
  simp [h1, h2, h3]

private theorem mat_set4_eq (ws : List (BitVec 64)) (hL : ws.length = 4)
    (v0 v1 v2 v3 : BitVec 64) :
    (((ws.set 0 v0).set 1 v1).set 2 v2).set 3 v3 = [v0, v1, v2, v3] := by
  rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  all_goals simp at hL
  rfl

private theorem mat_cramer_pt_ro_frame {ptPtr outPtr : BitVec 64} {pt : HomPt3}
    {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 outPtr ws ⋆ R) m) (hRoR : ∀ mR, R mR → VkPolyCramerPtRoAt ptPtr pt mR) :
    ∃ (nx ny nz : VkPolyI128Model),
      vkPolyInI64 pt.w ∧
      (BitVec.ofInt 64 nx.hi).toInt * (2 ^ 64 : Int) + ((BitVec.ofNat 64 nx.lo).toNat : Int) =
        pt.x ∧
      (BitVec.ofInt 64 ny.hi).toInt * (2 ^ 64 : Int) + ((BitVec.ofNat 64 ny.lo).toNat : Int) =
        pt.y ∧
      (BitVec.ofInt 64 nz.hi).toInt * (2 ^ 64 : Int) + ((BitVec.ofNat 64 nz.lo).toNat : Int) =
        pt.z ∧
      loadVal m i64 ptPtr = some (BitVec.ofNat 64 nx.lo) ∧
      loadVal m i64 (ptPtr + 8#64) = some (BitVec.ofInt 64 nx.hi) ∧
      loadVal m i64 (ptPtr + 16#64) = some (BitVec.ofNat 64 ny.lo) ∧
      loadVal m i64 (ptPtr + 24#64) = some (BitVec.ofInt 64 ny.hi) ∧
      loadVal m i64 (ptPtr + 32#64) = some (BitVec.ofNat 64 nz.lo) ∧
      loadVal m i64 (ptPtr + 40#64) = some (BitVec.ofInt 64 nz.hi) ∧
      loadVal m i64 (ptPtr + 48#64) = some (BitVec.ofInt 64 pt.w) := by
  obtain ⟨m1, m2, hu, hdj, _, hRm⟩ := sep_iff.mp hm
  rcases hRoR m2 hRm with ⟨nx, ny, nz, _, hnxW, hnyW, hnzW, hwI, _, hnxV, hnyV, hnzV,
    l0, l1, l2, l3, l4, l5, l6, _⟩
  have hF : (Eq m1 ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, rfl, rfl⟩
  refine ⟨nx, ny, nz, hwI, ?_, ?_, ?_,
    vkPoly_load_eq hF l0, vkPoly_load_eq hF l1, vkPoly_load_eq hF l2, vkPoly_load_eq hF l3,
    vkPoly_load_eq hF l4, vkPoly_load_eq hF l5, vkPoly_load_eq hF l6⟩
  · rw [vkPoly_bv64_ofInt_toInt ⟨hnxW.2.1, hnxW.2.2⟩, vkPoly_bv64_ofNat_toNat hnxW.1]; exact hnxV
  · rw [vkPoly_bv64_ofInt_toInt ⟨hnyW.2.1, hnyW.2.2⟩, vkPoly_bv64_ofNat_toNat hnyW.1]; exact hnyV
  · rw [vkPoly_bv64_ofInt_toInt ⟨hnzW.2.1, hnzW.2.2⟩, vkPoly_bv64_ofNat_toNat hnzW.1]; exact hnzV

private theorem mat_mod_bit_preserve {uhi lo' r g bit : BitVec 64}
    (hgPos : 1 ≤ g.toNat) (hgLe : g.toNat ≤ 2 ^ 52)
    (hBitPos : 0 < bit.toNat) (hBitLe : bit.toNat ≤ 64) (hrLt : r.toNat < g.toNat)
    (hrEq : r.toNat = (uhi.toNat * 2 ^ (64 - bit.toNat) + lo'.toNat / 2 ^ bit.toNat) % g.toNat) :
    let r1 := (r <<< ((1 : BitVec 64).toNat % 64)) ||| ((lo' >>> ((bit - 1).toNat % 64)) &&& 1)
    (bit - 1).toNat = bit.toNat - 1 ∧
    (g.toNat ≤ r1.toNat → (r1 - g).toNat < g.toNat ∧
      (r1 - g).toNat =
        (uhi.toNat * 2 ^ (64 - (bit - 1).toNat) + lo'.toNat / 2 ^ (bit - 1).toNat) % g.toNat) ∧
    (¬ g.toNat ≤ r1.toNat → r1.toNat < g.toNat ∧
      r1.toNat =
        (uhi.toNat * 2 ^ (64 - (bit - 1).toNat) + lo'.toNat / 2 ^ (bit - 1).toNat) % g.toNat) := by
  have hBit1 : (bit - (1 : BitVec 64)).toNat = bit.toNat - 1 := by
    rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
      show (1 : BitVec 64).toNat = 1 from rfl]
  let r1 := (r <<< ((1 : BitVec 64).toNat % 64)) ||| ((lo' >>> ((bit - 1).toNat % 64)) &&& 1)
  have hR1Eq : r1.toNat = 2 * r.toNat + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 := by
    rw [show (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 =
        (lo'.toNat / 2 ^ (bit - 1).toNat) % 2 by rw [hBit1]]
    exact mat_shl1_or_bit (r := r) (lo := lo') (bit := bit - 1) (by omega) (by omega)
  have hModStep : (2 * r.toNat + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2) % g.toNat =
      (uhi.toNat * 2 ^ (64 - (bit.toNat - 1)) + lo'.toNat / 2 ^ (bit.toNat - 1)) % g.toNat := by
    have hPow : 2 ^ (64 - (bit.toNat - 1)) = 2 * 2 ^ (64 - bit.toNat) := by
      rw [show 64 - (bit.toNat - 1) = (64 - bit.toNat) + 1 by omega, Nat.pow_succ]; omega
    have hDivStep := mat_div_pow2_step lo'.toNat (bit.toNat - 1)
    rw [show bit.toNat - 1 + 1 = bit.toNat by omega] at hDivStep
    have hA : uhi.toNat * 2 ^ (64 - (bit.toNat - 1)) + lo'.toNat / 2 ^ (bit.toNat - 1) =
        2 * (uhi.toNat * 2 ^ (64 - bit.toNat) + lo'.toNat / 2 ^ bit.toNat) +
          (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 := by rw [hPow, hDivStep]; grind
    rw [hrEq, hA, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have ⟨_, hMS2⟩ := mat_mod_step (u := r.toNat)
    (x := (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2) (g := g.toNat) (r1 := r1.toNat)
    (by omega) (by rw [hR1Eq]; omega) (by rw [hR1Eq])
  refine ⟨hBit1, fun hGe => ?_, fun hLt => ?_⟩
  · have hSub := vkPoly_bv64_sub_toNat hGe
    refine ⟨by rw [hSub, hR1Eq]; omega, ?_⟩
    rw [hSub, hR1Eq, hBit1, ← hModStep]
    rw [hR1Eq] at hGe hMS2; simp only [hGe, ↓reduceIte] at hMS2; exact hMS2
  · refine ⟨by rw [hR1Eq] at hLt ⊢; omega, ?_⟩
    rw [hR1Eq, hBit1, ← hModStep]
    rw [hR1Eq] at hLt hMS2; simp only [hLt, ↓reduceIte] at hMS2; exact hMS2

private theorem mat_div_bit_preserve {uhi lo' r qlo g bit : BitVec 64}
    (hgPos : 1 ≤ g.toNat) (hgLe : g.toNat ≤ 2 ^ 52)
    (hBitPos : 0 < bit.toNat) (hBitLe : bit.toNat ≤ 64)
    (hrLt : r.toNat < g.toNat) (hqLt : qlo.toNat < 2 ^ (64 - bit.toNat))
    (hDivInv : qlo.toNat * g.toNat + r.toNat =
      uhi.toNat * 2 ^ (64 - bit.toNat) + lo'.toNat / 2 ^ bit.toNat) :
    let r1 := (r <<< ((1 : BitVec 64).toNat % 64)) ||| ((lo' >>> ((bit - 1).toNat % 64)) &&& 1)
    let q1 := qlo <<< ((1 : BitVec 64).toNat % 64)
    (bit - 1).toNat = bit.toNat - 1 ∧
    (g.toNat ≤ r1.toNat → (r1 - g).toNat < g.toNat ∧
      (q1 ||| 1).toNat < 2 ^ (64 - (bit - 1).toNat) ∧
      (q1 ||| 1).toNat * g.toNat + (r1 - g).toNat =
        uhi.toNat * 2 ^ (64 - (bit - 1).toNat) + lo'.toNat / 2 ^ (bit - 1).toNat) ∧
    (¬ g.toNat ≤ r1.toNat → r1.toNat < g.toNat ∧ q1.toNat < 2 ^ (64 - (bit - 1).toNat) ∧
      q1.toNat * g.toNat + r1.toNat =
        uhi.toNat * 2 ^ (64 - (bit - 1).toNat) + lo'.toNat / 2 ^ (bit - 1).toNat) := by
  have hBit1 : (bit - (1 : BitVec 64)).toNat = bit.toNat - 1 := by
    rw [vkPoly_bv64_sub_toNat (by rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega),
      show (1 : BitVec 64).toNat = 1 from rfl]
  have hPowStep : 2 ^ (64 - (bit.toNat - 1)) = 2 * 2 ^ (64 - bit.toNat) := by
    rw [show 64 - (bit.toNat - 1) = (64 - bit.toNat) + 1 by omega, Nat.pow_succ]; omega
  have hQloLt63 : qlo.toNat < 2 ^ 63 := by
    have : 2 ^ (64 - bit.toNat) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega); omega
  let r1 := (r <<< ((1 : BitVec 64).toNat % 64)) ||| ((lo' >>> ((bit - 1).toNat % 64)) &&& 1)
  have hR1Eq : r1.toNat = 2 * r.toNat + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 := by
    rw [show (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 =
        (lo'.toNat / 2 ^ (bit - 1).toNat) % 2 by rw [hBit1]]
    exact mat_shl1_or_bit (r := r) (lo := lo') (bit := bit - 1) (by omega) (by omega)
  have hQ1Eq := mat_shl1_toNat hQloLt63
  have hQ1OrEq := mat_shl1_or1_toNat hQloLt63
  have hDivStep := mat_div_pow2_step lo'.toNat (bit.toNat - 1)
  rw [show bit.toNat - 1 + 1 = bit.toNat by omega] at hDivStep
  refine ⟨hBit1, fun hGe => ?_, fun hLt => ?_⟩
  · have hSub := vkPoly_bv64_sub_toNat hGe
    refine ⟨by rw [hSub, hR1Eq]; omega, by rw [hQ1OrEq, hBit1, hPowStep]; omega, ?_⟩
    rw [hSub, hR1Eq, hQ1OrEq, hBit1, hPowStep]
    have hGe' : g.toNat ≤ 2 * r.toNat + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 := by
      rwa [hR1Eq] at hGe
    have hL : (2 * qlo.toNat + 1) * g.toNat +
        (2 * r.toNat + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 - g.toNat) =
        2 * (qlo.toNat * g.toNat + r.toNat) + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 := by
      have : (2 * qlo.toNat + 1) * g.toNat = 2 * (qlo.toNat * g.toNat) + g.toNat := by grind
      omega
    rw [hL, hDivInv]; rw [hDivStep]; grind
  · refine ⟨by rw [hR1Eq] at hLt ⊢; omega, by rw [hQ1Eq, hBit1, hPowStep]; omega, ?_⟩
    rw [hR1Eq, hQ1Eq, hBit1, hPowStep]
    have hL : (2 * qlo.toNat) * g.toNat +
        (2 * r.toNat + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2) =
        2 * (qlo.toNat * g.toNat + r.toNat) + (lo'.toNat / 2 ^ (bit.toNat - 1)) % 2 := by grind
    rw [hL, hDivInv]; rw [hDivStep]; grind

public theorem brep_vk_reduce_cramer_vert_wp (Γ : Env)
    (hGcd : Γ.Has "brep_vk_gcd_u64" brepVkGcdU64Spec) :
    ∀ xs m Q X, brepVkReduceCramerVertSpec xs m Q X →
      Func.wp Γ brep_vk_reduce_cramer_vert.body xs m Q X := by
  dsimp only [brep_vk_reduce_cramer_vert]
  rintro ⟨ptPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨pt, R, hx1, hx2, hy1, hy2, hz1, hz2, hwLe, hmOut, hRoR, hQ⟩
  obtain ⟨mO, mR0, hu0, hdj0, ⟨oWs, hoL, hoArr⟩, hRm0⟩ := sep_iff.mp hmOut
  have hmOutArr : (array64 outPtr oWs ⋆ R) m := sep_iff.mpr ⟨mO, mR0, hu0, hdj0, hoArr, hRm0⟩
  have ⟨nx, ny, nz, hwI, hxEq, hyEq, hzEq, lxlo, lxhi, lylo, lyhi, lzlo, lzhi, ldet⟩ :=
    mat_cramer_pt_ro_frame hmOutArr hRoR
  have hFail5 : ∀ ws' ml, ws'.length = 4 → (array64 outPtr ws' ⋆ R) ml → Q (5#64, ()) ml :=
    fun ws' ml hL hm' => by
      obtain ⟨m1, m2, hu, hdj, h1, h2⟩ := sep_iff.mp hm'
      exact hQ 5#64 ml (Or.inr (Or.inl rfl)) (fun h => by cases h)
        (fun _ => sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨ws', hL, h1⟩, h2⟩)
  dsimp only [Func.wp, brep_vk_reduce_cramer_vert_body]
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 ldet
  apply mat_wp_cmp_jnz
  · intro _; exact hQ 6#64 m (Or.inr (Or.inr rfl)) (fun h => by cases h) (fun _ => hmOut)
  intro hcGt0
  have hwPos : 0 < pt.w := by
    have := vkPoly_sle_false hcGt0
    rw [vkPoly_bv64_ofInt_toInt hwI, show (0 : BitVec 64).toInt = 0 from rfl] at this; omega
  have hwNat : (BitVec.ofInt 64 pt.w).toNat = pt.w.toNat := by
    rw [BitVec.toNat_ofInt]
    have hC : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
    rw [hC, Int.emod_eq_of_lt (by omega) (by omega)]
  apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 ldet
  -- Loop 1: `g = gcd(w, |x|, |y|, |z|)`
  floop_inv (inv := fun (g, cIdx, ()) ml => m = ml ∧ cIdx.toNat ≤ 3 ∧ 1 ≤ g.toNat ∧
      g.toNat ≤ pt.w.toNat ∧ g.toNat ∣ pt.w.toNat ∧
      (1 ≤ cIdx.toNat → g.toNat ∣ pt.x.natAbs) ∧ (2 ≤ cIdx.toNat → g.toNat ∣ pt.y.natAbs) ∧
      (3 ≤ cIdx.toNat → g.toNat ∣ pt.z.natAbs))
    (μ := fun (_, cIdx, ()) => 3 - cIdx.toNat)
  · fjump
    refine ⟨rfl, Nat.zero_le _, by rw [hwNat]; omega, by rw [hwNat]; omega,
      by rw [hwNat]; exact Nat.dvd_refl _,
      fun h => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega,
      fun h => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega,
      fun h => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega⟩
  rename_i ih1 hcLe1 hgPos hgLeW hgDvdW hgDvdX hgDvdY hgDvdZ
  constructor
  · intro hcLt; dsimp only [Arg.val] at hcLt
    have hcLtN : cIdx.toNat < 3 := by
      have := vkPoly_ult_true hcLt; rw [show (3 : BitVec 64).toNat = 3 from rfl] at this; exact this
    let curVal : Int := if cIdx.toNat = 0 then pt.x else if cIdx.toNat = 1 then pt.y else pt.z
    have hCurB : -(2 ^ 68 : Int) ≤ curVal ∧ curVal ≤ 2 ^ 68 := by
      dsimp only [curVal]; split; exact ⟨hx1, hx2⟩; split; exact ⟨hy1, hy2⟩; exact ⟨hz1, hz2⟩
    apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lzlo
    apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lzhi
    apply wp_join_group (ts := [i64, i64])
      (P := fun (lo, hi, ()) ml' => m = ml' ∧ hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) = curVal)
    · rintro _Jlh ⟨lo, hi, ⟨⟩⟩ ml' ⟨rfl, hValEq⟩
      simp only [Blocks.get]
      apply wp_join_group (ts := [i64, i64])
        (P := fun (lo', uhi, ()) ml' => m = ml' ∧
          uhi.toNat * 2 ^ 64 + lo'.toNat = curVal.natAbs ∧ uhi.toNat ≤ 32)
      · rintro _Jab ⟨lo', uhi, ⟨⟩⟩ ml' ⟨rfl, hAbsEq, hUhiLe⟩
        simp only [Blocks.get]
        have hgNe0 : g ≠ 0#64 := fun hz => by
          have := congrArg BitVec.toNat hz; simp at this; omega
        apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨hgNe0, ?_⟩
        apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
        have hR0Eq : (uhi - (uhi / g) * g).toNat = uhi.toNat % g.toNat := by
          have hDiv : (uhi / g).toNat = uhi.toNat / g.toNat := BitVec.toNat_udiv
          have hMul : ((uhi / g) * g).toNat = (uhi.toNat / g.toNat) * g.toNat := by
            have hLe := Nat.div_mul_le_self uhi.toNat g.toNat
            rw [vkPoly_bv64_mul_toNat (by rw [hDiv]; exact Nat.lt_of_le_of_lt hLe uhi.isLt), hDiv]
          rw [vkPoly_bv64_sub_toNat (by rw [hMul]; exact Nat.div_mul_le_self _ _), hMul]
          have hDm := Nat.div_add_mod uhi.toNat g.toNat; rw [Nat.mul_comm] at hDm; omega
        floop_inv (inv := fun (r, bit, ()) mlB => m = mlB ∧ bit.toNat ≤ 64 ∧ r.toNat < g.toNat ∧
            r.toNat = (uhi.toNat * 2 ^ (64 - bit.toNat) + lo'.toNat / 2 ^ bit.toNat) % g.toNat)
          (μ := fun (_, bit, ()) => bit.toNat)
        · fjump
          refine ⟨rfl, by rw [show (64 : BitVec 64).toNat = 64 from rfl]; omega,
            by rw [hR0Eq]; exact Nat.mod_lt _ (by omega), ?_⟩
          rw [hR0Eq, show (64 : BitVec 64).toNat = 64 from rfl, Nat.sub_self, Nat.pow_zero,
            Nat.mul_one, Nat.div_eq_of_lt lo'.isLt, Nat.add_zero]
        rename_i ihB hBitLe hrLt hrEq
        constructor
        · intro hcBitPos; dsimp only [Arg.val] at hcBitPos
          have hBitPos : 0 < bit.toNat := by
            have := vkPoly_ugt_true hcBitPos
            rw [show (0 : BitVec 64).toNat = 0 from rfl] at this; exact this
          have ⟨hBit1, hGeStep, hLtStep⟩ := mat_mod_bit_preserve
            (uhi := uhi) (lo' := lo') (r := r) (g := g) (bit := bit)
            hgPos (by omega) hBitPos hBitLe hrLt hrEq
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          intro Jr ⟨hJr, _⟩
          refine ⟨fun hcGe => hJr _ m ?_, fun hcLt => hJr _ m ?_⟩
          · have ⟨h1, h2⟩ := hGeStep (vkPoly_uge_true hcGe)
            apply ihB (_, bit - 1, ()) m (by dsimp only; omega); dsimp only [Arg.val]
            exact ⟨rfl, by omega, h1, h2⟩
          · have ⟨h1, h2⟩ := hLtStep (vkPoly_uge_false hcLt)
            apply ihB (_, bit - 1, ()) m (by dsimp only; omega); dsimp only [Arg.val]
            exact ⟨rfl, by omega, h1, h2⟩
        intro hcBitZ; dsimp only [Arg.val] at hcBitZ
        have hBitZ : bit.toNat = 0 := by
          have := vkPoly_ugt_false hcBitZ
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at this; omega
        rw [hBitZ, Nat.sub_zero, Nat.pow_zero, Nat.div_one, hAbsEq] at hrEq
        apply wp_call_of_spec; apply hGcd; dsimp only [brepVkGcdU64Spec, vals, Arg.val]
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        have hGcdEq : vkPolyGcdNat g.toNat r.toNat = Nat.gcd g.toNat curVal.natAbs := by
          unfold vkPolyGcdNat
          rw [hrEq, Nat.gcd_comm g.toNat (curVal.natAbs % g.toNat), ← Nat.gcd_rec]
        have hGcdLe := Nat.gcd_le_left curVal.natAbs (by omega : 0 < g.toNat)
        have hGcdPos : 1 ≤ Nat.gcd g.toNat curVal.natAbs :=
          Nat.pos_of_ne_zero (fun h => by have := Nat.eq_zero_of_gcd_eq_zero_left h; omega)
        have hGcdDvdG := Nat.gcd_dvd_left g.toNat curVal.natAbs
        have hGcdDvdC := Nat.gcd_dvd_right g.toNat curVal.natAbs
        apply ih1 (BitVec.ofNat 64 (vkPolyGcdNat g.toNat r.toNat), cIdx + 1, ()) m
          (mat_inc_dec hcLtN (by decide)); dsimp only
        have hIncC := vkPoly_bv64_add1_toNat (x := cIdx) (by omega)
        have hGN : (BitVec.ofNat 64 (vkPolyGcdNat g.toNat r.toNat)).toNat =
            Nat.gcd g.toNat curVal.natAbs := by rw [hGcdEq, vkPoly_bv64_ofNat_toNat (by omega)]
        refine ⟨rfl, mat_inc_le hcLtN (by decide), by rw [hGN]; exact hGcdPos, by rw [hGN]; omega,
          by rw [hGN]; exact Nat.dvd_trans hGcdDvdG hgDvdW, fun h1 => ?_, fun h2 => ?_,
          fun h3 => ?_⟩
        · rw [hGN]; by_cases hc0 : cIdx.toNat = 0
          · simpa [curVal, hc0] using hGcdDvdC
          · exact Nat.dvd_trans hGcdDvdG (hgDvdX (by omega))
        · rw [hGN]; by_cases hc1 : cIdx.toNat = 1
          · simpa [curVal, hc1] using hGcdDvdC
          · exact Nat.dvd_trans hGcdDvdG (hgDvdY (by omega))
        · rw [hGN]; have hc2 : cIdx.toNat = 2 := by omega
          simpa [curVal, hc2] using hGcdDvdC
      · intro Jab hJab; apply mat_wp_cmp_jnz
        · intro hcHiNeg
          have hSlt : hi.slt 0#64 = true := by
            simpa [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 from rfl] using
              vkPoly_slt_true hcHiNeg
          apply mat_wp_i128_neg; dsimp only
          have ⟨hA1, _, _, hA4⟩ := mat_i128_abs (lo := lo) (hi := hi) (by rw [hValEq]; exact hCurB)
          simp only [hSlt, ↓reduceIte, hValEq] at hA1 hA4; exact hJab _ m ⟨rfl, hA1, hA4⟩
        intro hcHiNN
        have hSlt : hi.slt 0#64 = false := by
          have := vkPoly_slt_false hcHiNN; rw [show (0 : BitVec 64).toInt = 0 from rfl] at this
          simp [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 from rfl]; omega
        have ⟨hA1, _, _, hA4⟩ := mat_i128_abs (lo := lo) (hi := hi) (by rw [hValEq]; exact hCurB)
        simp only [hSlt, Bool.false_eq_true, ↓reduceIte, hValEq] at hA1 hA4
        exact hJab _ m ⟨rfl, hA1, hA4⟩
    · intro Jlh hJlh; apply mat_wp_cmp_jnz
      · intro hc0
        have h0 : cIdx.toNat = 0 := by
          have := congrArg BitVec.toNat (vkPoly_eq_true hc0); simp at this; exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ⟨_, lxlo, _, lxhi, hJlh _ m ⟨rfl, by simp only [curVal, h0, ↓reduceIte, hxEq]⟩⟩
      intro hcNe0
      have hNe0 : cIdx.toNat ≠ 0 := fun h => vkPoly_eq_false hcNe0 (BitVec.eq_of_toNat_eq h)
      intro Js ⟨hJs, _⟩; apply mat_wp_cmp_jnz
      · intro hc1
        have h1 : cIdx.toNat = 1 := by
          have := congrArg BitVec.toNat (vkPoly_eq_true hc1); simp at this; exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ⟨_, lylo, _, lyhi, hJs _ m (hJlh _ m
          ⟨rfl, by dsimp only [Arg.val, curVal]; simp only [h1, ↓reduceIte]; exact hyEq⟩)⟩
      intro hcNe1
      have hNe1 : cIdx.toNat ≠ 1 := fun h => vkPoly_eq_false hcNe1 (BitVec.eq_of_toNat_eq h)
      exact hJs _ m (hJlh _ m
        ⟨rfl, by dsimp only [Arg.val, curVal]; simp only [hNe0, hNe1, ↓reduceIte]; exact hzEq⟩)
  -- Loop 1 done: compute `w_red = w / g`
  intro hcGe1; dsimp only [Arg.val] at hcGe1
  have hcEq1 : cIdx.toNat = 3 := by
    have := vkPoly_ult_false hcGe1; rw [show (3 : BitVec 64).toNat = 3 from rfl] at this; omega
  have hgDvdX' := hgDvdX (by omega); have hgDvdY' := hgDvdY (by omega)
  have hgDvdZ' := hgDvdZ (by omega)
  have hgNe0 : g ≠ 0#64 := fun hz => by have := congrArg BitVec.toNat hz; simp at this; omega
  apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  refine ⟨hgNe0, ?_⟩
  apply mat_wp_cmp_jnz; · (intro _; exact hFail5 oWs m hoL hmOutArr)
  intro hcWredNe0
  apply mat_wp_cmp_jnz; · (intro _; exact hFail5 oWs m hoL hmOutArr)
  intro hcWredLe
  have hWredN : (BitVec.ofInt 64 pt.w / g).toNat = pt.w.toNat / g.toNat := by
    rw [BitVec.toNat_udiv, hwNat]
  have hWredPos : 1 ≤ (BitVec.ofInt 64 pt.w / g).toNat := by
    cases Nat.eq_zero_or_pos (BitVec.ofInt 64 pt.w / g).toNat with
    | inl hz => exact absurd (BitVec.eq_of_toNat_eq hz) (vkPoly_eq_false hcWredNe0)
    | inr hp => exact hp
  have hWredLe : (BitVec.ofInt 64 pt.w / g).toNat ≤ 1073741824 := by
    have := vkPoly_ugt_false hcWredLe
    rw [show (1073741824 : BitVec 64).toNat = 1073741824 from rfl] at this; omega
  have hWredMul : ((BitVec.ofInt 64 pt.w / g).toNat : Int) * (g.toNat : Int) = pt.w := by
    rw [hWredN]
    have hD : ((pt.w.toNat / g.toNat : Nat) : Int) * (g.toNat : Int) = (pt.w.toNat : Int) := by
      have h0 := congrArg Int.ofNat (Nat.div_mul_cancel hgDvdW); push_cast at h0; exact h0
    rw [hD]; exact Int.toNat_of_nonneg (by omega)
  -- Loop 2: restoring 128/64 division & writing `out_v->{x, y, z}`
  floop_inv (inv := fun (cIdx2, ()) ml2 => cIdx2.toNat ≤ 3 ∧
      ∃ ws2, ws2.length = 4 ∧ (array64 outPtr ws2 ⋆ R) ml2 ∧
      (1 ≤ cIdx2.toNat → -vkPolyHomBound ≤ (ws2.getD 0 0#64).toInt ∧
        (ws2.getD 0 0#64).toInt ≤ vkPolyHomBound ∧
        (ws2.getD 0 0#64).toInt * (g.toNat : Int) = pt.x) ∧
      (2 ≤ cIdx2.toNat → -vkPolyHomBound ≤ (ws2.getD 1 0#64).toInt ∧
        (ws2.getD 1 0#64).toInt ≤ vkPolyHomBound ∧
        (ws2.getD 1 0#64).toInt * (g.toNat : Int) = pt.y) ∧
      (3 ≤ cIdx2.toNat → -vkPolyHomBound ≤ (ws2.getD 2 0#64).toInt ∧
        (ws2.getD 2 0#64).toInt ≤ vkPolyHomBound ∧
        (ws2.getD 2 0#64).toInt * (g.toNat : Int) = pt.z))
    (μ := fun (cIdx2, ()) => 3 - cIdx2.toNat)
  · fjump; exact ⟨Nat.zero_le _, oWs, hoL, hmOutArr,
      fun h => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega,
      fun h => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega,
      fun h => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at h; omega⟩
  rename_i ml2 ih2 hcLe2 ws2 hWs2L hm2 hXOk hYOk hZOk
  constructor
  · intro hcLt2; dsimp only [Arg.val] at hcLt2
    have hcLt2N : cIdx2.toNat < 3 := by
      have := vkPoly_ult_true hcLt2
      rw [show (3 : BitVec 64).toNat = 3 from rfl] at this; exact this
    let curV : Int := if cIdx2.toNat = 0 then pt.x else if cIdx2.toNat = 1 then pt.y else pt.z
    have hCurB : -(2 ^ 68 : Int) ≤ curV ∧ curV ≤ 2 ^ 68 := by
      dsimp only [curV]; split; exact ⟨hx1, hx2⟩; split; exact ⟨hy1, hy2⟩; exact ⟨hz1, hz2⟩
    have hCurDvd : g.toNat ∣ curV.natAbs := by
      dsimp only [curV]; split; exact hgDvdX'; split; exact hgDvdY'; exact hgDvdZ'
    have ⟨nx2, ny2, nz2, _, hxEq2, hyEq2, hzEq2, lxlo2, lxhi2, lylo2, lyhi2, lzlo2, lzhi2, _⟩ :=
      mat_cramer_pt_ro_frame hm2 hRoR
    apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lzlo2
    apply mat_add_vi; dsimp only; apply vkPoly_wp_load64 lzhi2
    apply wp_join_group (ts := [i64, i64])
      (P := fun (lo, hi, ()) ml' => ml2 = ml' ∧ hi.toInt * (2 ^ 64 : Int) + (lo.toNat : Int) = curV)
    · rintro _Jlh2 ⟨lo, hi, ⟨⟩⟩ ml' ⟨rfl, hValEq⟩
      simp only [Blocks.get]
      apply wp_join_group (ts := [i64, i64, i64])
        (P := fun (lo', neg, uhi, ()) ml' => ml2 = ml' ∧
          uhi.toNat * 2 ^ 64 + lo'.toNat = curV.natAbs ∧ uhi.toNat ≤ 32 ∧
          (neg = 1#64 ↔ curV < 0) ∧ (neg = 0#64 ↔ 0 ≤ curV))
      · rintro _Jab2 ⟨lo', neg, uhi, ⟨⟩⟩ ml' ⟨rfl, hAbsEq, hUhiLe, hNeg1, hNeg0⟩
        simp only [Blocks.get]
        apply vkPoly_wp_let; dsimp only [Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        refine ⟨hgNe0, ?_⟩
        apply mat_wp_cmp_jnz; · (intro _; exact hFail5 ws2 ml2 hWs2L hm2)
        intro hcQhi0
        have hQhi0 : uhi / g = 0#64 := vkPoly_ne_false hcQhi0
        have hUhiLtG : uhi.toNat < g.toNat := by
          have h0 := congrArg BitVec.toNat hQhi0
          rw [BitVec.toNat_udiv, show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
          exact (Nat.div_eq_zero_iff.mp h0).resolve_left (by omega)
        apply mat_mul_vv; dsimp only; apply mat_sub_vv; dsimp only
        have hR0 : uhi - (uhi / g) * g = uhi := by rw [hQhi0]; simp
        floop_inv (inv := fun (r, qlo, bit, ()) mlD => ml2 = mlD ∧ bit.toNat ≤ 64 ∧
            r.toNat < g.toNat ∧ qlo.toNat < 2 ^ (64 - bit.toNat) ∧
            qlo.toNat * g.toNat + r.toNat =
              uhi.toNat * 2 ^ (64 - bit.toNat) + lo'.toNat / 2 ^ bit.toNat)
          (μ := fun (_, _, bit, ()) => bit.toNat)
        · fjump
          refine ⟨rfl, by rw [show (64 : BitVec 64).toNat = 64 from rfl]; omega,
            by rw [hR0]; exact hUhiLtG,
            by rw [show (0 : BitVec 64).toNat = 0 from rfl,
                show (64 : BitVec 64).toNat = 64 from rfl]; decide,
            by rw [hR0, show (0 : BitVec 64).toNat = 0 from rfl,
                show (64 : BitVec 64).toNat = 64 from rfl, Nat.zero_mul, Nat.zero_add,
                Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.div_eq_of_lt lo'.isLt, Nat.add_zero]⟩
        rename_i ihD hBitLe hrLt hqLt hDivInv
        constructor
        · intro hcBitPos; dsimp only [Arg.val] at hcBitPos
          have hBitPos : 0 < bit.toNat := by
            have := vkPoly_ugt_true hcBitPos
            rw [show (0 : BitVec 64).toNat = 0 from rfl] at this; exact this
          have ⟨hBit1, hGeStep, hLtStep⟩ := mat_div_bit_preserve
            (uhi := uhi) (lo' := lo') (r := r) (qlo := qlo) (g := g) (bit := bit)
            hgPos (by omega) hBitPos hBitLe hrLt hqLt hDivInv
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          intro Jd ⟨hJd, _⟩
          refine ⟨fun hcGe => hJd _ ml2 ?_, fun hcLt => hJd _ ml2 ?_⟩
          · have ⟨h1, h2, h3⟩ := hGeStep (vkPoly_uge_true hcGe)
            apply ihD (_, _, bit - 1, ()) ml2 (by dsimp only; omega); dsimp only [Arg.val]
            exact ⟨rfl, by omega, h1, h2, h3⟩
          · have ⟨h1, h2, h3⟩ := hLtStep (vkPoly_uge_false hcLt)
            apply ihD (_, _, bit - 1, ()) ml2 (by dsimp only; omega); dsimp only [Arg.val]
            exact ⟨rfl, by omega, h1, h2, h3⟩
        intro hcBitZ; dsimp only [Arg.val] at hcBitZ
        have hBitZ : bit.toNat = 0 := by
          have := vkPoly_ugt_false hcBitZ
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at this; omega
        rw [hBitZ, Nat.sub_zero, Nat.pow_zero, Nat.div_one, hAbsEq] at hDivInv
        have hRem0 : r.toNat = 0 := by
          have hMod : (qlo.toNat * g.toNat + r.toNat) % g.toNat = 0 := by
            rw [hDivInv]; exact Nat.mod_eq_zero_of_dvd hCurDvd
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrLt] at hMod; exact hMod
        have hExactDiv : qlo.toNat * g.toNat = curV.natAbs := by omega
        apply mat_wp_cmp_jnz; · (intro _; exact hFail5 ws2 ml2 hWs2L hm2)
        intro hcQloLe
        have hQloLe : qlo.toNat ≤ 1073741824 := by
          have := vkPoly_ugt_false hcQloLe; dsimp only at this
          rw [show (1073741824 : BitVec 64).toNat = 1073741824 from rfl] at this; omega
        have hQloToInt : qlo.toInt = (qlo.toNat : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]; split; rfl; omega
        apply wp_join_group (ts := [i64]) (P := fun (sv, ()) ml' => ml2 = ml' ∧
            -vkPolyHomBound ≤ sv.toInt ∧ sv.toInt ≤ vkPolyHomBound ∧
            sv.toInt * (g.toNat : Int) = curV)
        · rintro _Jsv ⟨sv, ⟨⟩⟩ ml' ⟨rfl, hSv1, hSv2, hSvEq⟩
          simp only [Blocks.get]
          apply wp_join_group (ts := [])
            (P := fun _ ml3 => ∃ ws3, ws3.length = 4 ∧ (array64 outPtr ws3 ⋆ R) ml3 ∧
              (1 ≤ cIdx2.toNat + 1 → -vkPolyHomBound ≤ (ws3.getD 0 0#64).toInt ∧
                (ws3.getD 0 0#64).toInt ≤ vkPolyHomBound ∧
                (ws3.getD 0 0#64).toInt * (g.toNat : Int) = pt.x) ∧
              (2 ≤ cIdx2.toNat + 1 → -vkPolyHomBound ≤ (ws3.getD 1 0#64).toInt ∧
                (ws3.getD 1 0#64).toInt ≤ vkPolyHomBound ∧
                (ws3.getD 1 0#64).toInt * (g.toNat : Int) = pt.y) ∧
              (3 ≤ cIdx2.toNat + 1 → -vkPolyHomBound ≤ (ws3.getD 2 0#64).toInt ∧
                (ws3.getD 2 0#64).toInt ≤ vkPolyHomBound ∧
                (ws3.getD 2 0#64).toInt * (g.toNat : Int) = pt.z))
          · rintro _Jst ⟨⟩ ml3 ⟨ws3, h3L, hm3, h3X, h3Y, h3Z⟩
            simp only [Blocks.get]; dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            apply ih2 (cIdx2 + 1, ()) ml3 (mat_inc_dec hcLt2N (by decide)); dsimp only
            have hInc := vkPoly_bv64_add1_toNat (x := cIdx2) (by omega)
            rw [hInc]; exact ⟨by omega, ws3, h3L, hm3, h3X, h3Y, h3Z⟩
          · intro Jst hJst; apply mat_wp_cmp_jnz
            · intro hc0
              have h0 : cIdx2.toNat = 0 := by
                have := congrArg BitVec.toNat (vkPoly_eq_true hc0); simp at this; exact this
              have ⟨hSt, hm3⟩ := vkPoly_stBase sv (by omega) hm2
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              refine ⟨hSt, hJst () _ ⟨ws2.set 0 sv, by simp [hWs2L], hm3, fun _ => ?_,
                fun h => by omega, fun h => by omega⟩⟩
              rw [vkPoly_getD_set_self ws2 (by omega)]
              simpa [curV, h0] using And.intro hSv1 (And.intro hSv2 hSvEq)
            intro hcNe0
            have hNe0 : cIdx2.toNat ≠ 0 := fun h => vkPoly_eq_false hcNe0 (BitVec.eq_of_toNat_eq h)
            intro Js ⟨hJs, _⟩; apply mat_wp_cmp_jnz
            · intro hc1
              have h1 : cIdx2.toNat = 1 := by
                have := congrArg BitVec.toNat (vkPoly_eq_true hc1); simp at this; exact this
              have ⟨hSt, hm3⟩ := vkPoly_stIdx 1 sv (by omega) hm2
              dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
              refine ⟨hSt, hJs () _ (hJst () _ ⟨ws2.set 1 sv, by simp [hWs2L], hm3,
                fun _ => by rw [vkPoly_getD_set_ne ws2 (by decide)]; exact hXOk (by omega),
                fun _ => by
                  rw [vkPoly_getD_set_self ws2 (by omega)]
                  simpa [curV, h1] using And.intro hSv1 (And.intro hSv2 hSvEq),
                fun h => by omega⟩)⟩
            intro hcNe1
            have hNe1 : cIdx2.toNat ≠ 1 := fun h => vkPoly_eq_false hcNe1 (BitVec.eq_of_toNat_eq h)
            have h2 : cIdx2.toNat = 2 := by omega
            have ⟨hSt, hm3⟩ := vkPoly_stIdx 2 sv (by omega) hm2
            dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
            refine ⟨hSt, hJs () _ (hJst () _ ⟨ws2.set 2 sv, by simp [hWs2L], hm3,
              fun _ => by rw [vkPoly_getD_set_ne ws2 (by decide)]; exact hXOk (by omega),
              fun _ => by rw [vkPoly_getD_set_ne ws2 (by decide)]; exact hYOk (by omega),
              fun _ => by
                rw [vkPoly_getD_set_self ws2 (by omega)]
                simpa [curV, h2] using And.intro hSv1 (And.intro hSv2 hSvEq)⟩)⟩
        · intro Jsv hJsv
          dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
          have hExactInt : (qlo.toNat : Int) * (g.toNat : Int) = (curV.natAbs : Int) := by
            have := congrArg Int.ofNat hExactDiv; push_cast at this; exact this
          refine ⟨fun hcNeg => ?_, fun hcPos => ?_⟩
          · have hNegCur : curV < 0 := by
              have hne := vkPoly_ne_true hcNeg
              by_cases h0 : 0 ≤ curV; · exact absurd (hNeg0.mpr h0) hne
              omega
            have hNegToInt : ((0 : BitVec 64) - qlo).toInt = -(qlo.toNat : Int) := by
              rw [BitVec.toInt_sub, show (0 : BitVec 64).toInt = 0 from rfl, hQloToInt,
                Int.bmod_eq_of_le (by omega) (by omega)]; omega
            apply hJsv _ ml2 ⟨rfl, ?_, ?_, ?_⟩ <;> (dsimp only [Arg.val]; rw [hNegToInt])
            · unfold vkPolyHomBound; omega
            · unfold vkPolyHomBound; omega
            · have : (-(qlo.toNat : Int)) * (g.toNat : Int) =
                  -((qlo.toNat : Int) * (g.toNat : Int)) := by grind
              rw [this, hExactInt]; omega
          · have hPosCur : 0 ≤ curV := hNeg0.mp (vkPoly_ne_false hcPos)
            apply hJsv _ ml2 ⟨rfl, ?_, ?_, ?_⟩ <;> (dsimp only [Arg.val]; rw [hQloToInt])
            · unfold vkPolyHomBound; omega
            · unfold vkPolyHomBound; omega
            · rw [hExactInt]; omega
      · intro Jab2 hJab2; apply mat_wp_cmp_jnz
        · intro hcHiNeg
          have hSlt : hi.slt 0#64 = true := by
            simpa [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 from rfl] using
              vkPoly_slt_true hcHiNeg
          apply mat_wp_i128_neg; dsimp only
          have ⟨hA1, hA2, hA3, hA4⟩ :=
            mat_i128_abs (lo := lo) (hi := hi) (by rw [hValEq]; exact hCurB)
          simp only [hSlt, ↓reduceIte, hValEq] at hA1 hA2 hA3 hA4
          exact hJab2 _ ml2 ⟨rfl, hA1, hA4, by simpa using hA2, by simpa using hA3⟩
        intro hcHiNN
        have hSlt : hi.slt 0#64 = false := by
          have := vkPoly_slt_false hcHiNN; rw [show (0 : BitVec 64).toInt = 0 from rfl] at this
          simp [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 from rfl]; omega
        have ⟨hA1, hA2, hA3, hA4⟩ :=
          mat_i128_abs (lo := lo) (hi := hi) (by rw [hValEq]; exact hCurB)
        simp only [hSlt, Bool.false_eq_true, ↓reduceIte, hValEq] at hA1 hA2 hA3 hA4
        exact hJab2 _ ml2 ⟨rfl, hA1, hA4, by simpa using hA2, by simpa using hA3⟩
    · intro Jlh2 hJlh2; apply mat_wp_cmp_jnz
      · intro hc0
        have h0 : cIdx2.toNat = 0 := by
          have := congrArg BitVec.toNat (vkPoly_eq_true hc0); simp at this; exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ⟨_, lxlo2, _, lxhi2, hJlh2 _ ml2 ⟨rfl, by simp only [curV, h0, ↓reduceIte, hxEq2]⟩⟩
      intro hcNe0
      have hNe0 : cIdx2.toNat ≠ 0 := fun h => vkPoly_eq_false hcNe0 (BitVec.eq_of_toNat_eq h)
      intro Js ⟨hJs, _⟩; apply mat_wp_cmp_jnz
      · intro hc1
        have h1 : cIdx2.toNat = 1 := by
          have := congrArg BitVec.toNat (vkPoly_eq_true hc1); simp at this; exact this
        dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
        exact ⟨_, lylo2, _, lyhi2, hJs _ ml2 (hJlh2 _ ml2
          ⟨rfl, by dsimp only [Arg.val, curV]; simp only [h1, ↓reduceIte]; exact hyEq2⟩)⟩
      intro hcNe1
      have hNe1 : cIdx2.toNat ≠ 1 := fun h => vkPoly_eq_false hcNe1 (BitVec.eq_of_toNat_eq h)
      exact hJs _ ml2 (hJlh2 _ ml2
        ⟨rfl, by dsimp only [Arg.val, curV]; simp only [hNe0, hNe1, ↓reduceIte]; exact hzEq2⟩)
  -- Loop 2 done: store `out_v->w = w_red` and return `1#64`
  intro hcGe2; dsimp only [Arg.val] at hcGe2
  have hcEq2 : cIdx2.toNat = 3 := by
    have := vkPoly_ult_false hcGe2; rw [show (3 : BitVec 64).toNat = 3 from rfl] at this; omega
  have ⟨hxB1, hxB2, hxSc⟩ := hXOk (by omega); have ⟨hyB1, hyB2, hySc⟩ := hYOk (by omega)
  have ⟨hzB1, hzB2, hzSc⟩ := hZOk (by omega)
  have hWredToInt : (BitVec.ofInt 64 pt.w / g).toInt =
      ((BitVec.ofInt 64 pt.w / g).toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split; rfl; omega
  have ⟨hStW, hmFin⟩ := vkPoly_stIdx 3 (BitVec.ofInt 64 pt.w / g) (by omega) hm2
  dsimp only [wp, Op.wp, OpCode.wp, lift2, lift1, vals, Arg.val]
  refine ⟨hStW, hQ 1#64 _ (Or.inl rfl) (fun _ => ?_) (fun h => absurd rfl h)⟩
  let vOut : VkPolyVertModel :=
    ⟨(ws2.getD 0 0#64).toInt, (ws2.getD 1 0#64).toInt, (ws2.getD 2 0#64).toInt,
     ((BitVec.ofInt 64 pt.w / g).toNat : Int)⟩
  refine ⟨vOut, ⟨hxB1, hxB2, hyB1, hyB2, hzB1, hzB2, by dsimp only [vOut]; omega,
      by dsimp only [vOut]; unfold vkPolyHomBound; omega⟩,
    hwPos, mat_homPtEq_of_scale (by omega) hwPos hxSc hySc hzSc hWredMul, ?_⟩
  have hWsFin : ws2.set 3 (BitVec.ofInt 64 pt.w / g) =
      [ws2.getD 0 0#64, ws2.getD 1 0#64, ws2.getD 2 0#64, BitVec.ofInt 64 pt.w / g] := by
    rcases ws2 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
    all_goals simp at hWs2L
    rfl
  rw [hWsFin] at hmFin
  obtain ⟨m1, m2, hu, hdj, hArr, hRm⟩ := sep_iff.mp hmFin
  refine sep_iff.mpr ⟨m1, m2, hu, hdj,
    ⟨vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _, vkPoly_bv64_toInt_inRange _,
      ⟨by dsimp only [vOut]; omega, by dsimp only [vOut]; omega⟩, ?_⟩, hRm⟩
  dsimp only [vOut]; rw [← hWredToInt]
  simpa [BitVec.ofInt_toInt] using hArr

#assert_std3 brep_vk_reduce_cramer_vert_wp

end LeanQbe.T.Examples.BRep.Proofs
