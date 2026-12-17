/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Spec.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdMath
public import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdCoreWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Track `T2a` (`P6-5`) Curved SSI Pair Classifier & Sector Jet Comparator WP
  (`BRep/Proofs/QuadricCsgProdSsiWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions
`6a`–`6c`, `6` (`brep_qcsg_classify_ssi_pair`), and `7` (`brep_qcsg_sector_jet_cmp`), plus
shared array & separation-logic lemmas for `QuadricCsgProdCellsWp` and `QuadricCsgProdWp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem qcsg_ssi_rw_ab {outPtr a1 a2 b1 b2 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w12 w13 w14 w15 :
    BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (ha : a1 = a2) (hb : b1 = b2)
    (hm : QcSsiMem outPtr
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, a1, b1, w12, w13, w14, w15] R m) :
    QcSsiMem outPtr
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, a2, b2, w12, w13, w14, w15] R m := by
  subst ha; subst hb; exact hm

local macro "qst " s:ident : tactic => do
  let h := Lean.mkIdent `hm; let m := Lean.mkIdent `m
  `(tactic| ((try dsimp only [Prod.fst]); apply $s $h; clear $h; intro $m $h))
local macro "qsta " s:ident : tactic => do
  let h := Lean.mkIdent `hm; let m := Lean.mkIdent `m
  `(tactic| (apply wp_add_vc; apply $s $h; clear $h; intro $m $h))
local macro "qfin " e:term : tactic => do
  let h := Lean.mkIdent `hm; let q := Lean.mkIdent `hQ
  let a := Lean.mkIdent `hAEq; let b := Lean.mkIdent `hBEq
  `(tactic| (first
    | exact qcsg_ssi_finish1 (qcsg_ssi_rw_ab $a $b $h) $e $q
    | exact wp_ret_c (qcsg_ssi_finish1 (qcsg_ssi_rw_ab $a $b $h) $e $q)))

/-! ## 1. Shared BitVec, Capacity-Post, & Bounds Helpers -/

public theorem qcsg_wp_add_vv_w {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := hk

private theorem wp_neg_c {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (-a, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.neg i64) (Arg.imm a, ())) k) m := hk

public theorem qcsg_wp_eq_vc_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {kt kf : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X kt m) (hf : a ≠ b → wp Γ Q X kf m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool) (Arg.var a, Arg.imm b, ()))
      fun p => Expr.jnz (Arg.var p.fst) kt kf) m :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun h => hf (beq_eq_false_iff_ne.mp h)⟩

public theorem qcsg_wp_ne_vc_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {kt kf : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X kt m) (hf : a = b → wp Γ Q X kf m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool) (Arg.var a, Arg.imm b, ()))
      fun p => Expr.jnz (Arg.var p.fst) kt kf) m :=
  ⟨fun h => ht (bne_iff_ne.mp h), fun h => hf (bne_eq_false_iff_eq.mp h)⟩

public theorem qcsg_wp_ugt_vc_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {kt kf : Expr Val Cont rs}
    (ht : b.toNat < a.toNat → wp Γ Q X kt m) (hf : a.toNat ≤ b.toNat → wp Γ Q X kf m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool) (Arg.var a, Arg.imm b, ()))
      fun p => Expr.jnz (Arg.var p.fst) kt kf) m :=
  ⟨fun h => ht (by simpa [liftCmp, CmpOp.evalBits, BitVec.ult_iff_toNat_lt] using h),
   fun h => hf (by
     have hF : ¬ b.toNat < a.toNat := by
       intro hlt; have : (b.ult a) = true := BitVec.ult_iff_toNat_lt.mpr hlt
       simp [liftCmp, CmpOp.evalBits] at h; rw [this] at h; exact Bool.noConfusion h
     omega)⟩

public theorem qcsg_wp_mul_vc_w {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.imm b, ())) k) m := hk

public theorem qcsg_wp_sub_vc_w {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.imm b, ())) k) m := hk

public theorem qcsg_wp_eq_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {kt kf : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X kt m) (hf : a ≠ b → wp Γ Q X kf m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool) (Arg.var a, Arg.var b, ()))
      fun p => Expr.jnz (Arg.var p.fst) kt kf) m :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun h => hf (beq_eq_false_iff_ne.mp h)⟩

private theorem wp_slt_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {kt kf : Expr Val Cont rs}
    (ht : a.slt b = true → wp Γ Q X kt m) (hf : a.slt b = false → wp Γ Q X kf m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp CmpOp.slt i64 Ty.bool) (Arg.var a, Arg.var b, ()))
      fun p => Expr.jnz (Arg.var p.fst) kt kf) m := ⟨ht, hf⟩

private theorem wp_sgt_vv_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {kt kf : Expr Val Cont rs}
    (ht : b.slt a = true → wp Γ Q X kt m) (hf : b.slt a = false → wp Γ Q X kf m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.cmp CmpOp.sgt i64 Ty.bool) (Arg.var a, Arg.var b, ()))
      fun p => Expr.jnz (Arg.var p.fst) kt kf) m := ⟨ht, hf⟩

private theorem wp_fwd_eq_vc_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {J : Cont []} {a b : BitVec 64} {kt : Tup Cont [[]] → Expr Val Cont rs}
    (ht : ∀ J' : Cont [], (∀ xs ml, J xs ml → J' xs ml) → a = b → wp Γ Q X (kt (J', ())) m)
    (hf : a ≠ b → J () m) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
      fun Js => Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool) (Arg.var a, Arg.imm b, ()))
        fun p => Expr.jnz (Arg.var p.fst) (kt Js) (Expr.jump Js.1 ())) m :=
  wp_join_group (ts := []) (P := J) (fun _ _ _ hJ => hJ) fun J' hJ' =>
    qcsg_wp_eq_vc_jnz (fun h => ht J' hJ' h) (fun h => hJ' () m (hf h))

private theorem wp_fwd_group {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {J : Cont []} {body : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ J' : Cont [], (∀ xs ml, J xs ml → J' xs ml) → wp Γ Q X (body (J', ())) m) :
    wp Γ Q X (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => Expr.jump J ()) Blocks.nil)
      fun Js => body Js) m :=
  wp_join_group (ts := []) (P := J) (fun _ _ _ hJ => hJ) h

private theorem fail5_iff_w {P : Prop} (hN : ¬ P) : (5#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hN hp)⟩

private theorem fail6_eq5_iff_w {P : Prop} (hN : ¬ P) : (6#64 : BitVec 64) = 5#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hN hp)⟩

public theorem qcsg_fail6_cap_post {P1 P5 : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m :
  Mem 64}
    (hN1 : ¬ P1) (hN5 : ¬ P5)
    (hQ : QcHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P1) →
      (rc = 5#64 ↔ P5) → (rc = 1#64 → OkM m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_qc hN1) (fail6_eq5_iff_w hN5)
    (fun h => absurd h (by decide)) (fun _ => rfl)

public theorem qcsg_fail5_cap_post {P1 P5 : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m :
  Mem 64}
    (hN1 : ¬ P1) (h5 : P5)
    (hQ : QcHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P1) →
      (rc = 5#64 ↔ P5) → (rc = 1#64 → OkM m') → (rc ≠ 1#64 → m' = m) → Q (rc, ()) m')) :
    Q (5#64, ()) m :=
  hQ.val 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_w hN1) ⟨fun _ => h5, fun _ => rfl⟩
    (fun h => absurd h (by decide)) (fun _ => rfl)

private theorem bv64_add1_toNat_w {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := bv64_add1_toNat_qc hx

public theorem qcsg_bv64_ofNat_toNat_eq_w (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc x.isLt)

public theorem qcsg_bv64_sub1_toNat_w {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - (1 : BitVec 64)).toNat = x.toNat - 1 := by
  have hlt := x.isLt; rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; omega

public theorem qcsg_bv64_and1_eq0_iff_w (x : BitVec 64) :
    (x &&& (1 : BitVec 64)) = 0#64 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h; have hn := congrArg BitVec.toNat h
    rwa [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at hn
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]; exact h

private theorem bv64_shr1_toNat_w (x : BitVec 64) :
    (x >>> (1 : BitVec 64)).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem qcsg_bv64_bool_or_w {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (BitVec.ofNat 64 a ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (qssiBoolOpBit 0 a b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

public theorem qcsg_bv64_bool_and_w {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (BitVec.ofNat 64 a &&& BitVec.ofNat 64 b) = BitVec.ofNat 64 (qssiBoolOpBit 1 a b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

public theorem qcsg_bv64_bool_diff_w {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    (BitVec.ofNat 64 a &&& ((1 : BitVec 64) - BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (qssiBoolOpBit 2 a b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> decide

public theorem qcsg_qc_i64_sm {n : Int} (h1 : -10 ≤ n) (h2 : n ≤ 10) : qcsgInI64Range n := by
  unfold qcsgInI64Range; omega

private theorem qc_d2_bounds {p1 p2 : QcsgSurfModel} (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) :
    let dx := p2.cx - p1.cx; let dy := p2.cy - p1.cy; let dz := p2.cz - p1.cz
    let d2 := dx * dx + dy * dy + dz * dz
    (-16384 ≤ dx ∧ dx ≤ 16384) ∧ (-16384 ≤ dy ∧ dy ≤ 16384) ∧ (-16384 ≤ dz ∧ dz ≤ 16384) ∧
    (0 ≤ d2 ∧ d2 ≤ 805306368) ∧ qcsgInI64Range d2 := by
  have hx1 := h1.2.2.2.2.2.2.1; have hy1 := h1.2.2.2.2.2.2.2.1; have hz1 := h1.2.2.2.2.2.2.2.2.1
  have hx2 := h2.2.2.2.2.2.2.1; have hy2 := h2.2.2.2.2.2.2.2.1; have hz2 := h2.2.2.2.2.2.2.2.2.1
  unfold qcsgInEvalBound qcsgEvalBound at *
  have _ := qc_norm3_le (a := p2.cx - p1.cx) (b := p2.cy - p1.cy) (c := p2.cz - p1.cz)
    (A := 16384) (by omega) (by omega) (by omega)
  exact ⟨by omega, by omega, by omega, by omega,
    qc_i64_of_abs (B := 805306368) (by omega) (by decide)⟩

private theorem qc_cr_bounds {ax1 ay1 az1 ax2 ay2 az2 : Int}
    (h1x : qcsgInQuadAxisBound ax1) (h1y : qcsgInQuadAxisBound ay1)
    (h1z : qcsgInQuadAxisBound az1) (h2x : qcsgInQuadAxisBound ax2)
    (h2y : qcsgInQuadAxisBound ay2) (h2z : qcsgInQuadAxisBound az2) :
    let crx := ay1 * az2 - az1 * ay2; let cry := az1 * ax2 - ax1 * az2
    let crz := ax1 * ay2 - ay1 * ax2; let cr2 := crx * crx + cry * cry + crz * crz
    (-2048 ≤ crx ∧ crx ≤ 2048) ∧ (-2048 ≤ cry ∧ cry ≤ 2048) ∧ (-2048 ≤ crz ∧ crz ≤ 2048) ∧
    (0 ≤ cr2 ∧ cr2 ≤ 12582912) ∧ qcsgInI64Range crx ∧ qcsgInI64Range cry ∧
    qcsgInI64Range crz ∧ qcsgInI64Range cr2 := by
  unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
  have _ := qc_mul_le h1y h2z; have _ := qc_mul_le h1z h2y; have _ := qc_mul_le h1z h2x
  have _ := qc_mul_le h1x h2z; have _ := qc_mul_le h1x h2y; have _ := qc_mul_le h1y h2x
  have _ := qc_norm3_le (a := ay1 * az2 - az1 * ay2) (b := az1 * ax2 - ax1 * az2)
    (c := ax1 * ay2 - ay1 * ax2) (A := 2048) (by omega) (by omega) (by omega)
  exact ⟨by omega, by omega, by omega, by omega, qc_i64_of_abs (B := 2048) (by omega) (by decide),
    qc_i64_of_abs (B := 2048) (by omega) (by decide),
    qc_i64_of_abs (B := 2048) (by omega) (by decide),
    qc_i64_of_abs (B := 12582912) (by omega) (by decide)⟩

private theorem qc_cyl_r2n_bounds {dx dy dz ax1 ay1 az1 r1 r2 : Int}
    (hdx : -16384 ≤ dx ∧ dx ≤ 16384) (hdy : -16384 ≤ dy ∧ dy ≤ 16384)
    (hdz : -16384 ≤ dz ∧ dz ≤ 16384)
    (hax : qcsgInQuadAxisBound ax1) (hay : qcsgInQuadAxisBound ay1) (haz : qcsgInQuadAxisBound az1)
    (hr1 : 1 ≤ r1 ∧ r1 ≤ 8192) (hr2 : 1 ≤ r2 ∧ r2 ≤ 8192) :
    let u2 := ax1 * ax1 + ay1 * ay1 + az1 * az1
    let d2 := dx * dx + dy * dy + dz * dz; let dot := dx * ax1 + dy * ay1 + dz * az1
    let r2n := d2 * u2 - dot * dot
    let sum2 := (r1 + r2) * (r1 + r2) * u2; let dif2 := (r1 - r2) * (r1 - r2) * u2
    (0 ≤ u2 ∧ u2 ≤ 3072) ∧ qcsgInI64Range u2 ∧ qcsgInI64Range r1 ∧ qcsgInI64Range r2 ∧
    qcsgInI64Range r2n ∧ qcsgInI64Range sum2 ∧ qcsgInI64Range dif2 ∧
    qcsgInI64Range (sum2 - r2n) ∧ qcsgInI64Range (r2n - dif2) ∧ dif2 ≤ sum2 := by
  unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
  have hu := qc_norm3_le hax hay haz; have _ := qc_norm3_le hdx hdy hdz
  have _ := qc_mul_le (a := dx * dx + dy * dy + dz * dz) (b := ax1 * ax1 + ay1 * ay1 + az1 * az1)
    (A := 805306368) (B := 3072) (by omega) (by omega)
  have _ := qc_sq_le (qc_dot3_le hdx hdy hdz hax hay haz)
  have _ := qc_sq_le (a := r1 + r2) (A := 16384) (by omega)
  have _ := qc_sq_le (a := r1 - r2) (A := 8192) (by omega)
  have hsd := qc_sq_le (a := r1 - r2) (A := r1 + r2) (by omega)
  have _ := qc_mul_le (a := (r1 + r2) * (r1 + r2)) (b := ax1 * ax1 + ay1 * ay1 + az1 * az1)
    (A := 268435456) (B := 3072) (by omega) (by omega)
  have _ := qc_mul_le (a := (r1 - r2) * (r1 - r2)) (b := ax1 * ax1 + ay1 * ay1 + az1 * az1)
    (A := 67108864) (B := 3072) (by omega) (by omega)
  exact ⟨by omega, qc_i64_of_abs (B := 3072) (by omega) (by decide),
    qc_i64_of_abs (B := 8192) (by omega) (by decide),
    qc_i64_of_abs (B := 8192) (by omega) (by decide),
    qc_i64_of_abs (B := 5000000000000) (by omega) (by decide),
    qc_i64_of_abs (B := 900000000000) (by omega) (by decide),
    qc_i64_of_abs (B := 300000000000) (by omega) (by decide),
    qc_i64_of_abs (B := 6000000000000) (by omega) (by decide),
    qc_i64_of_abs (B := 6000000000000) (by omega) (by decide),
    Int.mul_le_mul_of_nonneg_right hsd.2 (by omega)⟩

private theorem qcsgSurfOk_cyl {s : QcsgSurfModel} (h : QcsgSurfOk s)
    (hk : s.kind = qssiSurfCylinder) :
    qcsgInQuadAxisBound s.ax ∧ qcsgInQuadAxisBound s.ay ∧ qcsgInQuadAxisBound s.az ∧
    (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) ∧ 1 ≤ s.param1 ∧ s.param1 ≤ qcsgEvalBound ∧ s.param2 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk

private theorem qcsgSurfOk_cone {s : QcsgSurfModel} (h : QcsgSurfOk s)
    (hk : s.kind = qssiSurfCone) :
    qcsgInQuadAxisBound s.ax ∧ qcsgInQuadAxisBound s.ay ∧ qcsgInQuadAxisBound s.az ∧
    (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) ∧ 1 ≤ s.param1 ∧ s.param1 ≤ qcsgQuadAxisBound ∧
    1 ≤ s.param2 ∧ s.param2 ≤ qcsgQuadAxisBound :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk

private theorem qcsgSurfOk_sph {s : QcsgSurfModel} (h : QcsgSurfOk s)
    (hk : s.kind = qssiSurfSphere) :
    s.ax = 0 ∧ s.ay = 0 ∧ s.az = 0 ∧ 1 ≤ s.param1 ∧ s.param1 ≤ qcsgEvalBound ∧ s.param2 = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk

private theorem qcsgSurfOk_tor {s : QcsgSurfModel} (h : QcsgSurfOk s)
    (hk : s.kind = qssiSurfTorus) :
    qcsgInQuadAxisBound s.ax ∧ qcsgInQuadAxisBound s.ay ∧ qcsgInQuadAxisBound s.az ∧
    s.ax * s.ax + s.ay * s.ay + s.az * s.az = 1 ∧ 1 ≤ s.param2 ∧ s.param2 < s.param1 ∧
    s.param1 ≤ qcsgEvalBound :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk

private theorem qcsg_coinc_ok {i1 i2 origA origB : Nat} {a1 : Int} {s : BitVec 64}
    (hI1 : i1 < 2 ^ 64) (hI2 : i2 < 2 ^ 64) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (ha1 : qcsgInI64Range a1)
    (hs1 : BitVec.ofNat 64 i1 = BitVec.ofNat 64 i2 → s = 1)
    (hs2 : BitVec.ofNat 64 i1 ≠ BitVec.ofNat 64 i2 → s = -1) :
    QcsgSsiOk (QcsgSsiResultModel.mk 1 (if i1 = i2 then 1 else -1) 0 0 0 0 0 0 0 0 origA origB 0
      a1 0 0) [1, s, 0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 origA, BitVec.ofNat 64 origB, 0,
        BitVec.ofInt 64 a1, 0, 0] := by
  have hZ := qc_i64_zero
  by_cases hi : BitVec.ofNat 64 i1 = BitVec.ofNat 64 i2
  · rw [hs1 hi, ite_eq_left ((bv64_ofNat_eq_iff_qc hI1 hI2).mp hi)]
    exact qcsg_ssi_ok_mk (by decide) (qcsg_qc_i64_sm (by omega) (by omega)) hZ hZ hZ hZ hZ hZ
      hZ hA hB hZ
      ha1 (by decide) rfl
  · rw [hs2 hi, ite_eq_right (fun h => hi (congrArg _ h))]
    exact qcsg_ssi_ok_mk (by decide) (qcsg_qc_i64_sm (by omega) (by omega)) hZ hZ hZ hZ hZ hZ
      hZ hA hB hZ
      ha1 (by decide) rfl

/-! ## 2. Exact Curved–Curved SSI Classifiers (`6a`, `6b`, `6c`, `6`) -/

private theorem qcsg_cc_cyl_ok {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (hI1 : p1.inward < 2 ^ 64) (hI2 : p2.inward < 2 ^ 64)
    (hk1 : p1.kind = qssiSurfCylinder) (hk2 : p2.kind = qssiSurfCylinder) :
    let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
    let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
    let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
    let d2 := dx * dx + dy * dy + dz * dz
    let ax1 := BitVec.ofInt 64 p1.ax; let ay1 := BitVec.ofInt 64 p1.ay
    let az1 := BitVec.ofInt 64 p1.az; let ax2 := BitVec.ofInt 64 p2.ax
    let ay2 := BitVec.ofInt 64 p2.ay; let az2 := BitVec.ofInt 64 p2.az
    let crx := ay1 * az2 - az1 * ay2; let cry := az1 * ax2 - ax1 * az2
    let crz := ax1 * ay2 - ay1 * ax2; let cr2 := crx * crx + cry * cry + crz * crz
    let r1 := BitVec.ofInt 64 p1.param1; let r2 := BitVec.ofInt 64 p2.param1
    let sumR := r1 + r2; let difR := r1 - r2; let u1sq := ax1 * ax1 + ay1 * ay1 + az1 * az1
    let dot := dx * ax1 + dy * ay1 + dz * az1; let r2n := d2 * u1sq - dot * dot
    let sum2P := sumR * sumR * u1sq; let dif2P := difR * difR * u1sq
    let sk := dx * crx + dy * cry + dz * crz; let sk2 := sk * sk
    let sum2S := sumR * sumR * cr2; let dif2S := difR * difR * cr2
    let u2sq := ax2 * ax2 + ay2 * ay2 + az2 * az2; let udot := ax1 * ax2 + ay1 * ay2 + az1 * az2
    let sa := BitVec.ofNat 64 origA; let sb := BitVec.ofNat 64 origB
    let res := qcsgClassifyCurvedPair p1 p2 origA origB
    (cr2 = 0 → sum2P.slt r2n = true →
      QcsgSsiOk res [0, 0, 0, sum2P - r2n, 0, 0, 0, 0, 0, 0, sa, sb, r2n, u1sq, 0, 0]) ∧
    (cr2 = 0 → sum2P.slt r2n = false → r2n.slt dif2P = true →
      QcsgSsiOk res [0, 0, 0, r2n - dif2P, 0, 0, 0, 0, 0, 0, sa, sb, r2n, u1sq, 0, 0]) ∧
    (cr2 = 0 → sum2P.slt r2n = false → r2n.slt dif2P = false → r2n = 0 → r1 = r2 →
      ∀ s, (BitVec.ofNat 64 p1.inward = BitVec.ofNat 64 p2.inward → s = 1) →
        (BitVec.ofNat 64 p1.inward ≠ BitVec.ofNat 64 p2.inward → s = -1) →
        QcsgSsiOk res [1, s, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, 0, u1sq, 0, 0]) ∧
    (cr2 = 0 → sum2P.slt r2n = false → r2n.slt dif2P = false → (r2n ≠ 0 ∨ r1 ≠ r2) →
      (r2n = sum2P ∨ r2n = dif2P) →
      QcsgSsiOk res [3, 0, 1, 0, ax1, ay1, az1, 0, 0, 0, sa, sb, r2n, u1sq, 1, 0]) ∧
    (cr2 = 0 → sum2P.slt r2n = false → r2n.slt dif2P = false → (r2n ≠ 0 ∨ r1 ≠ r2) →
      r2n ≠ sum2P → r2n ≠ dif2P →
      QcsgSsiOk res [4, 0, 1, sum2P - r2n, ax1, ay1, az1, 0, 0, 0, sa, sb, r2n, u1sq, 0, 0]) ∧
    (cr2 ≠ 0 → sum2S.slt sk2 = true →
      QcsgSsiOk res [0, 0, 0, sum2S - sk2, 0, 0, 0, 0, 0, 0, sa, sb, sk2, cr2, 0, 0]) ∧
    (cr2 ≠ 0 → sum2S.slt sk2 = false → sk2 = sum2S →
      QcsgSsiOk res [2, 0, 4, 0, 0, 0, 0, 0, 0, 0, sa, sb, sk2, cr2, 1, 0]) ∧
    (cr2 ≠ 0 → sum2S.slt sk2 = false → sk2 ≠ sum2S →
      ∀ t, (sk2 = dif2S → t = 1) → (sk2 ≠ dif2S → t = 0) → QcsgSsiOk res
        [9, 0, 4, sum2S - sk2, u1sq, 2 * udot, u2sq, 0, 0, -(r1 * r1),
          sa, sb, sk2, cr2, t, 0]) := by
  obtain ⟨hdx, hdy, hdz, _, _⟩ := qc_d2_bounds h1 h2
  obtain ⟨ha1x, ha1y, ha1z, _, hr1l, hr1u, _⟩ := qcsgSurfOk_cyl h1 hk1
  obtain ⟨ha2x, ha2y, ha2z, _, hr2l, hr2u, _⟩ := qcsgSurfOk_cyl h2 hk2
  obtain ⟨hcxB, hcyB, hczB, hcr2B, _, _, _, hcr2R⟩ := qc_cr_bounds ha1x ha1y ha1z ha2x ha2y ha2z
  unfold qcsgEvalBound at hr1u hr2u
  obtain ⟨_, hu1R, hr1R, hr2R, hr2nR, hsum2PR, hdif2PR, hsdPR, hrdPR, _⟩ :=
    qc_cyl_r2n_bounds hdx hdy hdz ha1x ha1y ha1z ⟨hr1l, hr1u⟩ ⟨hr2l, hr2u⟩
  unfold qcsgInQuadAxisBound qcsgQuadAxisBound at ha1x ha1y ha1z ha2x ha2y ha2z
  let dx := p2.cx - p1.cx; let dy := p2.cy - p1.cy; let dz := p2.cz - p1.cz
  let d2 := dx * dx + dy * dy + dz * dz
  let crx := p1.ay * p2.az - p1.az * p2.ay; let cry := p1.az * p2.ax - p1.ax * p2.az
  let crz := p1.ax * p2.ay - p1.ay * p2.ax; let cr2 := crx * crx + cry * cry + crz * crz
  let sumR := p1.param1 + p2.param1; let difR := p1.param1 - p2.param1
  let u1sq := p1.ax * p1.ax + p1.ay * p1.ay + p1.az * p1.az
  let u2sq := p2.ax * p2.ax + p2.ay * p2.ay + p2.az * p2.az
  let udot := p1.ax * p2.ax + p1.ay * p2.ay + p1.az * p2.az
  let dot := dx * p1.ax + dy * p1.ay + dz * p1.az; let r2n := d2 * u1sq - dot * dot
  let sum2P := sumR * sumR * u1sq; let dif2P := difR * difR * u1sq
  let sk := dx * crx + dy * cry + dz * crz; let sk2 := sk * sk
  let sum2S := sumR * sumR * cr2; let dif2S := difR * difR * cr2
  have _ := qc_norm3_le ha2x ha2y ha2z; have _ := qc_dot3_le ha1x ha1y ha1z ha2x ha2y ha2z
  have _ := qc_sq_le (a := p1.param1) (A := 8192) (by omega)
  have hSR := qc_sq_le (a := sumR) (A := 16384) (by omega)
  have hDR := qc_sq_le (a := difR) (A := 8192) (by omega)
  have hsk2B := qc_sq_le (qc_dot3_le hdx hdy hdz hcxB hcyB hczB)
  have hcr2A : -12582912 ≤ cr2 ∧ cr2 ≤ 12582912 := by
    dsimp only [cr2, crx, cry, crz]; exact ⟨by omega, hcr2B.2⟩
  have hs2SB := qc_mul_le (a := sumR * sumR) (b := cr2) (A := 268435456) (B := 12582912)
    ⟨by omega, hSR.2⟩ hcr2A
  have hd2SB := qc_mul_le (a := difR * difR) (b := cr2) (A := 67108864) (B := 12582912)
    ⟨by omega, hDR.2⟩ hcr2A
  have hu2R : qcsgInI64Range u2sq := qc_i64_of_abs (B := 3072) (by omega) (by decide)
  have hud2R : qcsgInI64Range (2 * udot) := qc_i64_of_abs (B := 6144) (by omega) (by decide)
  have hnr1R : qcsgInI64Range (-(p1.param1 * p1.param1)) :=
    qc_i64_of_abs (B := 67108864) (by omega) (by decide)
  have hsk2B' : -20000000000000000 ≤ sk2 ∧ sk2 ≤ 20000000000000000 := by
    dsimp only [sk2, sk, dx, dy, dz, crx, cry, crz]; omega
  have hsk2R : qcsgInI64Range sk2 := qc_i64_of_abs hsk2B' (by decide)
  have hsum2SR : qcsgInI64Range sum2S :=
    qc_i64_of_abs (B := 4000000000000000) (by dsimp only [sum2S]; omega) (by decide)
  have hdif2SR : qcsgInI64Range dif2S :=
    qc_i64_of_abs (B := 1000000000000000) (by dsimp only [dif2S]; omega) (by decide)
  have hsdSR : qcsgInI64Range (sum2S - sk2) :=
    qc_i64_of_abs (B := 25000000000000000) (by dsimp only [sum2S]; omega) (by decide)
  have hZ := qc_i64_zero; have h1R := qcsg_qc_i64_sm (n := 1) (by omega) (by omega)
  have h4R := qcsg_qc_i64_sm (n := 4) (by omega) (by omega)
  have hAx1R := qc_i64_of_abs ha1x (by decide); have hAy1R := qc_i64_of_abs ha1y (by decide)
  have hAz1R := qc_i64_of_abs ha1z (by decide)
  dsimp only [dx, dy, dz, d2, crx, cry, crz, cr2, sumR, difR, u1sq, u2sq, udot, dot, r2n,
    sum2P, dif2P, sk, sk2, sum2S, dif2S] at hu2R hud2R hnr1R hsk2R hsum2SR hdif2SR hsdSR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcr hgt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_slt_true_iff_qc hsum2PR hr2nR] at hcr hgt ⊢
    have hNC : ¬ (r2n = 0 ∧ p1.param1 = p2.param1) := by
      rintro ⟨hz, _⟩; have hU := qc_norm3_le ha1x ha1y ha1z
      have hPos := Int.mul_nonneg (a := sumR * sumR) (b := u1sq) hSR.1 hU.1
      dsimp only [dx, dy, dz, d2, u1sq, dot, r2n, sumR] at hz hPos; omega
    dsimp only [dx, dy, dz, d2, u1sq, dot, r2n] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hcr, hNC, hgt, true_or]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hsdPR hZ hZ hZ hZ hZ hA hB hr2nR hu1R (by decide) rfl
  · intro hcr hle hlt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_slt_false_iff_qc hsum2PR hr2nR,
      bv64_ofInt_slt_true_iff_qc hr2nR hdif2PR] at hcr hle hlt ⊢
    have hNC : ¬ (r2n = 0 ∧ p1.param1 = p2.param1) := by
      rintro ⟨hz, hr⟩; have : dif2P = 0 := by dsimp only [dif2P, difR]; rw [hr]; simp
      dsimp only [dx, dy, dz, d2, u1sq, dot, r2n, dif2P, difR] at hz this; omega
    dsimp only [dx, dy, dz, d2, u1sq, dot, r2n] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hcr, hNC, Int.not_lt.mpr hle, hlt, or_true]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hrdPR hZ hZ hZ hZ hZ hA hB hr2nR hu1R (by decide) rfl
  · intro hcr _ _ hr0 hreq s hs1 hs2
    simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_eq_0_iff_qc hr2nR, bv64_ofInt_eq_iff_qc hr1R hr2R]
      at hcr hr0 hreq ⊢
    dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hk2, and_self, ↓reduceIte, hcr, hr0, hreq]
    exact qcsg_coinc_ok hI1 hI2 hA hB hu1R hs1 hs2
  · intro hcr hle hge hnc htan; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_slt_false_iff_qc hsum2PR hr2nR,
      bv64_ofInt_slt_false_iff_qc hr2nR hdif2PR, bv64_ofInt_eq_0_iff_qc hr2nR,
      bv64_ofInt_eq_iff_qc hr1R hr2R, bv64_ofInt_eq_iff_qc hr2nR hsum2PR,
      bv64_ofInt_eq_iff_qc hr2nR hdif2PR] at hcr hle hge hnc htan ⊢
    have hNC : ¬ (r2n = 0 ∧ p1.param1 = p2.param1) := fun ⟨ha, hb⟩ => hnc.elim (· ha) (· hb)
    dsimp only [dx, dy, dz, d2, u1sq, dot, r2n] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hcr, hNC, Int.not_lt.mpr hle, Int.not_lt.mpr hge,
      or_self]; rw [ite_eq_left htan]
    exact qcsg_ssi_ok_mk (by decide) hZ h1R hZ hAx1R hAy1R hAz1R hZ hZ hA hB hr2nR hu1R (by decide)
      rfl
  · intro hcr hle hge hnc hns hnd; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc,
      bv64_ofInt_add_qc, ne_eq, bv64_ofInt_eq_0_iff_qc hcr2R,
      bv64_ofInt_slt_false_iff_qc hsum2PR hr2nR, bv64_ofInt_slt_false_iff_qc hr2nR hdif2PR,
      bv64_ofInt_eq_0_iff_qc hr2nR, bv64_ofInt_eq_iff_qc hr1R hr2R,
      bv64_ofInt_eq_iff_qc hr2nR hsum2PR, bv64_ofInt_eq_iff_qc hr2nR hdif2PR]
      at hcr hle hge hnc hns hnd ⊢
    have hNC : ¬ (r2n = 0 ∧ p1.param1 = p2.param1) := fun ⟨ha, hb⟩ => hnc.elim (· ha) (· hb)
    dsimp only [dx, dy, dz, d2, u1sq, dot, r2n] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hcr, hNC, Int.not_lt.mpr hle, Int.not_lt.mpr hge,
      hns, hnd, or_self]
    exact qcsg_ssi_ok_mk (by decide) hZ h1R hsdPR hAx1R hAy1R hAz1R hZ hZ hA hB hr2nR hu1R
      (by decide) rfl
  · intro hcr hgt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, ne_eq,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_slt_true_iff_qc hsum2SR hsk2R] at hcr hgt ⊢
    dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hk2, and_self, ↓reduceIte, hcr, hgt]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hsdSR hZ hZ hZ hZ hZ hA hB hsk2R hcr2R (by decide) rfl
  · intro hcr hle heq; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, ne_eq,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_slt_false_iff_qc hsum2SR hsk2R,
      bv64_ofInt_eq_iff_qc hsk2R hsum2SR] at hcr hle heq ⊢
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hcr]
    rw [ite_eq_right (Int.not_lt.mpr hle), ite_eq_left heq]
    exact qcsg_ssi_ok_mk (by decide) hZ h4R hZ hZ hZ hZ hZ hZ hA hB hsk2R hcr2R (by decide) rfl
  · intro hcr hle hns t ht1 ht0; simp only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc, ne_eq,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_slt_false_iff_qc hsum2SR hsk2R,
      bv64_ofInt_eq_iff_qc hsk2R hsum2SR, bv64_ofInt_eq_iff_qc hsk2R hdif2SR]
      at hcr hle hns ht1 ht0 ⊢
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hcr, Int.not_lt.mpr hle, hns]
    by_cases hd : sk2 = dif2S
    · dsimp only [dx, dy, dz, crx, cry, crz, cr2, difR, sk, sk2, dif2S] at hd
      rw [ht1 hd, ite_eq_left hd]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hsdSR hu1R hud2R hu2R hZ hnr1R hA hB hsk2R hcr2R
        (by decide) rfl
    · dsimp only [dx, dy, dz, crx, cry, crz, cr2, difR, sk, sk2, dif2S] at hd
      rw [ht0 hd, ite_eq_right hd]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hsdSR hu1R hud2R hu2R hZ hnr1R hA hB hsk2R hcr2R
        (by decide) rfl

private theorem qcsg_cc_cyl_sph_ok {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (hk1 : p1.kind = qssiSurfCylinder) (hk2 : p2.kind = qssiSurfSphere) :
    let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
    let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
    let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
    let d2 := dx * dx + dy * dy + dz * dz
    let ax1 := BitVec.ofInt 64 p1.ax; let ay1 := BitVec.ofInt 64 p1.ay
    let az1 := BitVec.ofInt 64 p1.az; let u2 := ax1 * ax1 + ay1 * ay1 + az1 * az1
    let dot := dx * ax1 + dy * ay1 + dz * az1; let r2n := d2 * u2 - dot * dot
    let r1 := BitVec.ofInt 64 p1.param1; let r2 := BitVec.ofInt 64 p2.param1
    let sum2 := (r1 + r2) * (r1 + r2) * u2; let dif2 := (r1 - r2) * (r1 - r2) * u2
    let sa := BitVec.ofNat 64 origA; let sb := BitVec.ofNat 64 origB
    let res := qcsgClassifyCurvedPair p1 p2 origA origB
    (sum2.slt r2n = true →
      QcsgSsiOk res [0, 0, 0, sum2 - r2n, 0, 0, 0, 0, 0, 0, sa, sb, r2n, u2, 0, 0]) ∧
    (sum2.slt r2n = false → r2.slt r1 = true → r2n.slt dif2 = true →
      QcsgSsiOk res [0, 0, 0, r2n - dif2, 0, 0, 0, 0, 0, 0, sa, sb, r2n, u2, 0, 0]) ∧
    (sum2.slt r2n = false → (r2n = sum2 ∨ (r2.slt r1 = true ∧ r2n = dif2)) →
      QcsgSsiOk res [2, 0, 4, 0, 0, 0, 0, 0, 0, 0, sa, sb, r2n, u2, 1, 0]) ∧
    (sum2.slt r2n = false → r2.slt r1 = true → r2n.slt dif2 = false →
      r2n ≠ sum2 → r2n ≠ dif2 → QcsgSsiOk res
        [9, 0, 4, sum2 - r2n, u2, 0, u2, 0, 0, -(r2 * r2 * u2), sa, sb, r2n, u2, 0, 0]) ∧
    (sum2.slt r2n = false → r2.slt r1 = false → r2n ≠ sum2 → r2n = 0 → r1.slt r2 = true →
      QcsgSsiOk res
        [5, 0, 2, -(4 * u2 * u2), u2, 0, u2, 0, 0, -(r1 * r1 * u2), sa, sb, 0, u2, 0, 0]) ∧
    (sum2.slt r2n = false → r2.slt r1 = false → r2n ≠ sum2 → (r2n ≠ 0 ∨ r1.slt r2 = false) →
      ∀ t, (r2n = dif2 → t = 1) → (r2n ≠ dif2 → t = 0) → QcsgSsiOk res
        [9, 0, 4, sum2 - r2n, u2, 0, u2, 0, 0, -(r2 * r2 * u2), sa, sb, r2n, u2, t, 0]) := by
  obtain ⟨hdx, hdy, hdz, _, _⟩ := qc_d2_bounds h1 h2
  obtain ⟨ha1x, ha1y, ha1z, _, hr1l, hr1u, _⟩ := qcsgSurfOk_cyl h1 hk1
  obtain ⟨_, _, _, hr2l, hr2u, _⟩ := qcsgSurfOk_sph h2 hk2; unfold qcsgEvalBound at hr1u hr2u
  obtain ⟨hu2B, hu2R, hr1R, hr2R, hr2nR, hsum2R, hdif2R, hsdR, hrdR, hDS⟩ :=
    qc_cyl_r2n_bounds hdx hdy hdz ha1x ha1y ha1z ⟨hr1l, hr1u⟩ ⟨hr2l, hr2u⟩
  let dx := p2.cx - p1.cx; let dy := p2.cy - p1.cy; let dz := p2.cz - p1.cz
  let d2 := dx * dx + dy * dy + dz * dz
  let u2 := p1.ax * p1.ax + p1.ay * p1.ay + p1.az * p1.az
  let dot := dx * p1.ax + dy * p1.ay + dz * p1.az; let r2n := d2 * u2 - dot * dot
  let sum2 := (p1.param1 + p2.param1) * (p1.param1 + p2.param1) * u2
  let dif2 := (p1.param1 - p2.param1) * (p1.param1 - p2.param1) * u2
  have _ := qc_sq_le (a := u2) (A := 3072) (by omega)
  have _ : 4 * u2 * u2 = 4 * (u2 * u2) := Int.mul_assoc _ _ _
  have hd4R : qcsgInI64Range (-(4 * u2 * u2)) :=
    qc_i64_of_abs (B := 37748736) (by omega) (by decide)
  have _ := qc_sq_le (a := p1.param1) (A := 8192) (by omega)
  have _ := qc_sq_le (a := p2.param1) (A := 8192) (by omega)
  have _ := qc_mul_le (a := p1.param1 * p1.param1) (b := u2) (A := 67108864) (B := 3072)
    (by omega) (by omega)
  have _ := qc_mul_le (a := p2.param1 * p2.param1) (b := u2) (A := 67108864) (B := 3072)
    (by omega) (by omega)
  have hF1R : qcsgInI64Range (-(p1.param1 * p1.param1 * u2)) :=
    qc_i64_of_abs (B := 300000000000) (by omega) (by decide)
  have hF2R : qcsgInI64Range (-(p2.param1 * p2.param1 * u2)) :=
    qc_i64_of_abs (B := 300000000000) (by omega) (by decide)
  have hZ := qc_i64_zero; have h2R := qcsg_qc_i64_sm (n := 2) (by omega) (by omega)
  have h4R := qcsg_qc_i64_sm (n := 4) (by omega) (by omega)
  dsimp only [u2] at hd4R hF1R hF2R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hgt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_true_iff_qc hsum2R hr2nR] at hgt ⊢
    dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hk2, and_self, ↓reduceIte, hgt, true_or]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hsdR hZ hZ hZ hZ hZ hA hB hr2nR hu2R (by decide) rfl
  · intro hle hrl hlt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_false_iff_qc hsum2R hr2nR, bv64_ofInt_slt_true_iff_qc hr2R hr1R,
      bv64_ofInt_slt_true_iff_qc hr2nR hdif2R] at hle hrl hlt ⊢
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, Int.not_lt.mpr hle, hrl, hlt, and_self, or_true]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hrdR hZ hZ hZ hZ hZ hA hB hr2nR hu2R (by decide) rfl
  · intro hle htan; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_false_iff_qc hsum2R hr2nR, bv64_ofInt_eq_iff_qc hr2nR hsum2R,
      bv64_ofInt_slt_true_iff_qc hr2R hr1R, bv64_ofInt_eq_iff_qc hr2nR hdif2R] at hle htan ⊢
    have hNE : ¬ (sum2 < r2n ∨ p2.param1 < p1.param1 ∧ r2n < dif2) := by
      dsimp only [dx, dy, dz, d2, u2, dot, r2n, sum2, dif2] at *
      rcases htan with h | ⟨_, h⟩ <;> omega
    dsimp only [dx, dy, dz, d2, u2, dot, r2n, sum2, dif2] at hNE
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hNE]; rw [ite_eq_left htan]
    exact qcsg_ssi_ok_mk (by decide) hZ h4R hZ hZ hZ hZ hZ hZ hA hB hr2nR hu2R (by decide) rfl
  · intro hle hrl hge hns hnd; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_neg_ofInt_qc, ne_eq, bv64_ofInt_slt_false_iff_qc hsum2R hr2nR,
      bv64_ofInt_slt_true_iff_qc hr2R hr1R, bv64_ofInt_slt_false_iff_qc hr2nR hdif2R,
      bv64_ofInt_eq_iff_qc hr2nR hsum2R, bv64_ofInt_eq_iff_qc hr2nR hdif2R]
      at hle hrl hge hns hnd ⊢
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, Int.not_lt.mpr hle, Int.not_lt.mpr hge, hns, hnd,
      show ¬ p1.param1 < p2.param1 by omega, and_false, or_self]
    exact qcsg_ssi_ok_mk (by decide) hZ h4R hsdR hu2R hZ hu2R hZ hF2R hA hB hr2nR hu2R
      (by decide) rfl
  · intro hle hrg hns hr0 hrl; simp only [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc, ne_eq,
      bv64_ofInt_slt_false_iff_qc hsum2R hr2nR, bv64_ofInt_slt_false_iff_qc hr2R hr1R,
      bv64_ofInt_eq_iff_qc hr2nR hsum2R, bv64_ofInt_eq_0_iff_qc hr2nR,
      bv64_ofInt_slt_true_iff_qc hr1R hr2R] at hle hrg hns hr0 hrl ⊢
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, show qssiSurfSphere ≠ qssiSurfCylinder by decide, and_false, and_self,
      ↓reduceIte]
    have hE0 : ¬ (sum2 < r2n ∨ p2.param1 < p1.param1 ∧ r2n < dif2) := by
      dsimp only [dx, dy, dz, d2, u2, dot, r2n, sum2, dif2] at *; omega
    have hT0 : ¬ (r2n = sum2 ∨ p2.param1 < p1.param1 ∧ r2n = dif2) := by
      dsimp only [dx, dy, dz, d2, u2, dot, r2n, sum2, dif2] at *; omega
    dsimp only [dx, dy, dz, d2, u2, dot, r2n, sum2, dif2] at hE0 hT0 hr0
    rw [ite_eq_right hE0, ite_eq_right hT0, ite_eq_left ⟨hr0, hrl⟩]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hd4R hu2R hZ hu2R hZ hF1R hA hB hZ hu2R
      (by decide) rfl
  · intro hle hrg hns hnc t ht1 ht0; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc,
      bv64_ofInt_add_qc, bv64_neg_ofInt_qc, ne_eq, bv64_ofInt_slt_false_iff_qc hsum2R hr2nR,
      bv64_ofInt_slt_false_iff_qc hr2R hr1R, bv64_ofInt_eq_iff_qc hr2nR hsum2R,
      bv64_ofInt_eq_0_iff_qc hr2nR, bv64_ofInt_slt_false_iff_qc hr1R hr2R,
      bv64_ofInt_eq_iff_qc hr2nR hdif2R] at hle hrg hns hnc ht1 ht0 ⊢
    have hNC : ¬ (r2n = 0 ∧ p1.param1 < p2.param1) := by
      rintro ⟨h0, hl⟩; dsimp only [dx, dy, dz, d2, u2, dot, r2n] at h0
      exact hnc.elim (· h0) (fun hge => by omega)
    dsimp only [dx, dy, dz, d2, u2, dot, r2n] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, Int.not_lt.mpr hle, Int.not_lt.mpr hrg, hns, hNC,
      false_and, or_self]
    by_cases hd : r2n = dif2
    · dsimp only [dx, dy, dz, d2, u2, dot, r2n, dif2] at hd; rw [ht1 hd, ite_eq_left hd]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hsdR hu2R hZ hu2R hZ hF2R hA hB hr2nR hu2R
        (by decide) rfl
    · dsimp only [dx, dy, dz, d2, u2, dot, r2n, dif2] at hd; rw [ht0 hd, ite_eq_right hd]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hsdR hu2R hZ hu2R hZ hF2R hA hB hr2nR hu2R
        (by decide) rfl

private theorem qcsg_cc_cyl_other_ok {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (hk1 : p1.kind = qssiSurfCylinder) (hn1 : p2.kind ≠ qssiSurfCylinder)
    (hn3 : p2.kind ≠ qssiSurfSphere) :
    let d2 := (BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx) *
      (BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx) +
      (BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy) *
      (BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy) +
      (BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz) *
      (BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz)
    QcsgSsiOk (qcsgClassifyCurvedPair p1 p2 origA origB)
      [9, 0, 4, d2, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 origA,
        BitVec.ofNat 64 origB, d2, 0, 0, 0] := by
  obtain ⟨_, _, _, _, hd2R⟩ := qc_d2_bounds h1 h2
  have hZ := qc_i64_zero; have h4R := qcsg_qc_i64_sm (n := 4) (by omega) (by omega)
  simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc]
  dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hn1, hn3, and_false, ↓reduceIte]
  exact qcsg_ssi_ok_mk (by decide) hZ h4R hd2R hZ hZ hZ hZ hZ hA hB hd2R hZ (by decide) rfl

private theorem wp_qcsg_cyl_ax_st {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {p1Ptr outPtr : BitVec 64} {p1 : QcsgSurfModel} {R : Mem 64 → Prop}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64}
    {k : Expr Val Cont rs}
    (hm : QcSsiMem outPtr
      [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] R m)
    (hR1 : ∀ mR, R mR → QcsgSurfRoAt p1Ptr p1 mR)
    (hk : ∀ m', QcSsiMem outPtr [w0, w1, w2, w3, BitVec.ofInt 64 p1.ax, BitVec.ofInt 64 p1.ay,
      BitVec.ofInt 64 p1.az, w7, w8, w9, w10, w11, w12, w13, w14, w15] R m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1Ptr, Arg.imm 56, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ax =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 32, ())) fun q =>
      Expr.store (Arg.var ax) (Arg.var q.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1Ptr, Arg.imm 64, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ay =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40, ())) fun q =>
      Expr.store (Arg.var ay) (Arg.var q.fst) (
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p1Ptr, Arg.imm 72, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun az =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 48, ())) fun q =>
      Expr.store (Arg.var az) (Arg.var q.fst) k))) m := by
  have l7 := (qcsgSurfRoAt_frame hm.val hR1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply wp_add_vc; apply wp_load64_qc l7; apply wp_add_vc; apply wp_s4 hm; intro m1 hm1
  have l8 := (qcsgSurfRoAt_frame hm1.val hR1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply wp_add_vc; apply wp_load64_qc l8; apply wp_add_vc; apply wp_s5 hm1; intro m2 hm2
  have l9 := (qcsgSurfRoAt_frame hm2.val hR1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply wp_add_vc; apply wp_load64_qc l9; apply wp_add_vc; apply wp_s6 hm2; exact hk

/-- Internal 6a. FrameCalc V2.10 WP proof for `brep_qcsg_cc_cyl`. -/
public theorem brep_qcsg_cc_cyl_wp (Γ : Env) :
    ∀ xs m Q X, brepQcsgCcCylSpec xs m Q X → Func.wp Γ brep_qcsg_cc_cyl.body xs m Q X := by
  dsimp [brep_qcsg_cc_cyl]
  rintro ⟨p1Ptr, p2Ptr, origABv, origBBv, outPtr, ⟨⟩⟩ m Q X
    ⟨p1, p2, R, h1Ok, h2Ok, hk1, hle, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRo1 := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRo2 := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  rcases hRo1 with ⟨_, _, _, hI1, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, l14, l15, l16, _, _, _, _, _, _, _, _, _⟩
  rcases hRo2 with ⟨_, hK2, _, hI2, _, _, _, _, _, _, _, _, _, _, _, _,
    _, l21, _, _, l24, l25, l26, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨ws, hLen, hm⟩ := qcsgSsiSlot_to_arr hm
  match ws, hLen, hm with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, hm =>
    unfold Func.wp brep_qcsg_cc_cyl_body; dsimp only [Prod.fst, Prod.snd]
    repeat (
      first
      | apply wp_add_vc | apply wp_sub_vv | apply wp_mul_vv | apply qcsg_wp_add_vv_w
      | apply wp_load64_qc l21 | apply wp_load64_qc l24 | apply wp_load64_qc l14
      | apply wp_load64_qc l25 | apply wp_load64_qc l15 | apply wp_load64_qc l26
      | apply wp_load64_qc l16)
    clear l21 l14 l15 l16 l24 l25 l26; dsimp only [Prod.fst]
    apply wp_s16_init_direct hm; clear hm; intro m hm
    have hRo1' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).1)
    have hRo2' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
    rcases hRo1' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, l17', l18', l19', l110', _, _, _, _, _⟩
    rcases hRo2' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, l27', l28', l29', l210', _, _, _, _, _⟩
    have hA := origABv.isLt; have hB := origBBv.isLt
    have hAEq : origABv = BitVec.ofNat 64 origABv.toNat :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc hA).symm
    have hBEq : origBBv = BitVec.ofNat 64 origBBv.toNat :=
      BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc hB).symm
    apply qcsg_wp_eq_vc_jnz
    · intro hk2b
      have hk2 := (bv64_ofNat_eq_iff_qc hK2 (b := 1) (by decide)).mp hk2b
      have hP : QcHoldQ _ := ⟨qcsg_cc_cyl_ok h1Ok h2Ok hA hB hI1 hI2 hk1 hk2⟩
      repeat (
        first
        | apply wp_add_vc | apply wp_sub_vv | apply wp_mul_vv | apply qcsg_wp_add_vv_w
        | apply wp_load64_qc l17' | apply wp_load64_qc l18' | apply wp_load64_qc l19'
        | apply wp_load64_qc l110' | apply wp_load64_qc l27' | apply wp_load64_qc l28'
        | apply wp_load64_qc l29' | apply wp_load64_qc l210')
      clear h1Ok h2Ok hk1 hk2 hle hK2 hI1 hI2; dsimp only [Prod.fst]
      apply qcsg_wp_eq_vc_jnz
      · intro hcr0; clear l27' l28' l29'
        repeat (
          first
          | apply wp_add_vc | apply wp_mul_vv | apply qcsg_wp_add_vv_w | apply wp_sub_vv
          | apply wp_load64_qc l17' | apply wp_load64_qc l18' | apply wp_load64_qc l19')
        clear l17' l18' l19' l110' l210'; dsimp only [Prod.fst]
        qst wp_s12; qsta wp_s13
        have hRo1'' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).1)
        have hRo2'' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
        rcases hRo1'' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, l110', _, _, _, _, _⟩
        rcases hRo2'' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, l210', _, _, _, _, _⟩
        apply wp_sgt_vv_jnz
        · intro hgt; qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3
          qfin (hP.val.1 hcr0 hgt)
        · intro hle; apply wp_slt_vv_jnz
          · intro hlt; qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3
            qfin (hP.val.2.1 hcr0 hle hlt)
          · intro hge
            let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
            let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
            let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
            let ax1 := BitVec.ofInt 64 p1.ax; let ay1 := BitVec.ofInt 64 p1.ay
            let az1 := BitVec.ofInt 64 p1.az
            let u1 := ax1 * ax1 + ay1 * ay1 + az1 * az1
            let dot := dx * ax1 + dy * ay1 + dz * az1
            let r2n := (dx * dx + dy * dy + dz * dz) * u1 - dot * dot
            apply wp_join_group (ts := []) (P := fun ⟨⟩ ml => QcHoldQ (m = ml ∧
              (r2n ≠ 0 ∨ BitVec.ofInt 64 p1.param1 ≠ BitVec.ofInt 64 p2.param1)))
            · rintro _J ⟨⟩ ml ⟨⟨rfl, hnc⟩⟩
              apply qcsg_wp_eq_vv_jnz
              · intro he; qst wp_s0; qsta wp_s2; qsta wp_s3
                apply wp_qcsg_cyl_ax_st hm (fun mR h => (hR mR h).1); clear hm
                intro m hm; qsta wp_s14
                qfin (hP.val.2.2.2.1 hcr0 hle hge hnc (Or.inl he))
              · intro hns; apply qcsg_wp_eq_vv_jnz
                · intro he; qst wp_s0; qsta wp_s2; qsta wp_s3
                  apply wp_qcsg_cyl_ax_st hm (fun mR h => (hR mR h).1); clear hm
                  intro m hm; qsta wp_s14
                  qfin (hP.val.2.2.2.1 hcr0 hle hge hnc (Or.inr he))
                · intro hnd; qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3
                  apply wp_qcsg_cyl_ax_st hm (fun mR h => (hR mR h).1); clear hm
                  intro m hm; qfin (hP.val.2.2.2.2.1 hcr0 hle hge hnc hns hnd)
            · intro _J _hJ
              apply qcsg_wp_eq_vc_jnz
              · intro hr0
                apply wp_add_vc; apply wp_load64_qc l110'
                apply wp_add_vc; apply wp_load64_qc l210'
                apply qcsg_wp_eq_vv_jnz
                · intro hreq
                  qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s12
                  have l13'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                    (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have l23'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                    (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  apply wp_add_vc; apply wp_load64_qc l13''
                  apply wp_add_vc; apply wp_load64_qc l23''
                  apply qcsg_wp_eq_vv_jnz
                  · intro hi; qsta wp_s1; qfin (hP.val.2.2.1 hcr0 hle hge hr0 hreq 1
                      (fun _ => rfl) (fun hn => absurd hi hn))
                  · intro hi; apply wp_neg_c; qsta wp_s1; qfin (hP.val.2.2.1 hcr0 hle
                      hge hr0 hreq (-1) (fun he => absurd he hi) (fun _ => rfl))
                · intro hne; exact _hJ () m ⟨⟨rfl, Or.inr hne⟩⟩
              · intro hne; exact _hJ () m ⟨⟨rfl, Or.inl hne⟩⟩
      · intro hcrn; clear l17' l18' l19' l110' l27' l28' l29' l210'
        repeat (first | apply wp_mul_vv | apply qcsg_wp_add_vv_w | apply wp_sub_vv | apply
          wp_add_vc)
        dsimp only [Prod.fst]; qst wp_s12; qsta wp_s13
        have hRo1'' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).1)
        have hRo2'' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
        rcases hRo1'' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, l17', l18', l19', _, _, _, _, _, _⟩
        rcases hRo2'' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, l27', l28', l29', _, _, _, _, _, _⟩
        apply wp_sgt_vv_jnz
        · intro hgt; qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3
          qfin (hP.val.2.2.2.2.2.1 hcrn hgt)
        · intro hle; apply qcsg_wp_eq_vv_jnz
          · intro he; qst wp_s0; qsta wp_s3; qsta wp_s14
            qfin (hP.val.2.2.2.2.2.2.1 hcrn hle he)
          · intro hns
            apply wp_add_vc; apply wp_load64_qc l17'; apply wp_add_vc; apply wp_load64_qc l17'
            apply wp_mul_vv; apply wp_add_vc; apply wp_load64_qc l18'; apply wp_add_vc
            apply wp_load64_qc l18'; apply wp_mul_vv; apply qcsg_wp_add_vv_w; apply wp_add_vc
            apply wp_load64_qc l19'; apply wp_add_vc; apply wp_load64_qc l19'; apply wp_mul_vv
            apply qcsg_wp_add_vv_w
            apply wp_add_vc; apply wp_load64_qc l27'; apply wp_add_vc; apply wp_load64_qc l27'
            apply wp_mul_vv; apply wp_add_vc; apply wp_load64_qc l28'; apply wp_add_vc
            apply wp_load64_qc l28'; apply wp_mul_vv; apply qcsg_wp_add_vv_w; apply wp_add_vc
            apply wp_load64_qc l29'; apply wp_add_vc; apply wp_load64_qc l29'; apply wp_mul_vv
            apply qcsg_wp_add_vv_w
            apply wp_add_vc; apply wp_load64_qc l17'; apply wp_add_vc; apply wp_load64_qc l27'
            apply wp_mul_vv; apply wp_add_vc; apply wp_load64_qc l18'; apply wp_add_vc
            apply wp_load64_qc l28'; apply wp_mul_vv; apply qcsg_wp_add_vv_w; apply wp_add_vc
            apply wp_load64_qc l19'; apply wp_add_vc; apply wp_load64_qc l29'; apply wp_mul_vv
            apply qcsg_wp_add_vv_w
            apply wp_sub_vv; qsta wp_s3; qsta wp_s4; apply wp_mul_cv; qsta wp_s5; qsta wp_s6
            have l110'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
              (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            apply wp_add_vc; apply wp_load64_qc l110''; apply wp_add_vc; apply wp_load64_qc l110''
            apply wp_mul_vv; apply wp_neg_v; qsta wp_s9
            apply qcsg_wp_eq_vv_jnz
            · intro he; qsta wp_s14
              qfin (hP.val.2.2.2.2.2.2.2 hcrn hle hns 1 (fun _ => rfl) (fun hn => absurd he hn))
            · intro hne; qfin (hP.val.2.2.2.2.2.2.2 hcrn hle hns 0
                (fun he => absurd he hne) (fun _ => rfl))
    · intro hne1b
      have hne1 : p2.kind ≠ qssiSurfCylinder := fun h =>
        hne1b ((bv64_ofNat_eq_iff_qc hK2 (b := 1) (by decide)).mpr h)
      clear l27' l28' l29' hI1 hI2
      apply qcsg_wp_eq_vc_jnz
      · intro hk2b
        have hk2 := (bv64_ofNat_eq_iff_qc hK2 (b := 3) (by decide)).mp hk2b
        have hP : QcHoldQ _ := ⟨qcsg_cc_cyl_sph_ok h1Ok h2Ok hA hB hk1 hk2⟩
        repeat (
          first
          | apply wp_add_vc | apply wp_sub_vv | apply wp_mul_vv | apply qcsg_wp_add_vv_w
          | apply wp_load64_qc l17' | apply wp_load64_qc l18' | apply wp_load64_qc l19'
          | apply wp_load64_qc l110' | apply wp_load64_qc l210')
        clear h1Ok h2Ok hk1 hk2 hle hK2 hne1 l17' l18' l19' l110' l210'; dsimp only [Prod.fst]
        qst wp_s12; qsta wp_s13
        have l110'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
          (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have l210'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
          (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        apply wp_sgt_vv_jnz
        · intro hgt; qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3; qfin (hP.val.1 hgt)
        · intro hle
          apply wp_add_vc; apply wp_load64_qc l210''; apply wp_add_vc; apply wp_load64_qc l110''
          apply wp_slt_vv_jnz
          · intro hrl; apply wp_slt_vv_jnz
            · intro hlt; qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3
              qfin (hP.val.2.1 hle hrl hlt)
            · intro hge; apply qcsg_wp_eq_vv_jnz
              · intro he; qst wp_s0; qsta wp_s3; qsta wp_s14
                qfin (hP.val.2.2.1 hle (Or.inl he))
              · intro hns; apply qcsg_wp_eq_vv_jnz
                · intro he; qst wp_s0; qsta wp_s3; qsta wp_s14
                  qfin (hP.val.2.2.1 hle (Or.inr ⟨hrl, he⟩))
                · intro hnd
                  apply wp_sub_vv; qsta wp_s3; qsta wp_s4; qsta wp_s6
                  have l210''' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                    (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  apply wp_add_vc; apply wp_load64_qc l210'''; apply wp_add_vc
                  apply wp_load64_qc l210'''; apply wp_mul_vv; apply wp_mul_vv; apply wp_neg_v
                  qsta wp_s9; qfin (hP.val.2.2.2.1 hle hrl hge hns hnd)
          · intro hrg; apply qcsg_wp_eq_vv_jnz
            · intro he; qst wp_s0; qsta wp_s3; qsta wp_s14; qfin (hP.val.2.2.1 hle (Or.inl he))
            · intro hns
              let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
              let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
              let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
              let ax1 := BitVec.ofInt 64 p1.ax; let ay1 := BitVec.ofInt 64 p1.ay
              let az1 := BitVec.ofInt 64 p1.az
              let u2 := ax1 * ax1 + ay1 * ay1 + az1 * az1
              let dot := dx * ax1 + dy * ay1 + dz * az1
              let r2n := (dx * dx + dy * dy + dz * dz) * u2 - dot * dot
              apply wp_join_group (ts := []) (P := fun ⟨⟩ ml => QcHoldQ
                (m = ml ∧ (r2n ≠ 0 ∨ (BitVec.ofInt 64 p1.param1).slt
                  (BitVec.ofInt 64 p2.param1) = false)))
              · rintro _J ⟨⟩ ml ⟨⟨rfl, hnc⟩⟩
                apply wp_sub_vv; qsta wp_s3; qsta wp_s4; qsta wp_s6
                have l210''' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                  (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                apply wp_add_vc; apply wp_load64_qc l210'''; apply wp_add_vc
                apply wp_load64_qc l210'''; apply wp_mul_vv; apply wp_mul_vv; apply wp_neg_v
                qsta wp_s9; apply qcsg_wp_eq_vv_jnz
                · intro he; qsta wp_s14; qfin (hP.val.2.2.2.2.2 hle hrg
                    hns hnc 1 (fun _ => rfl) (fun hn => absurd he hn))
                · intro hne; qfin (hP.val.2.2.2.2.2 hle hrg hns hnc 0
                    (fun he => absurd he hne) (fun _ => rfl))
              · intro _J _hJ; apply qcsg_wp_eq_vc_jnz
                · intro hr0
                  apply wp_add_vc; apply wp_load64_qc l110''; apply wp_add_vc
                  apply wp_load64_qc l210''; apply wp_slt_vv_jnz
                  · intro hrl
                    qst wp_s0; qsta wp_s2; apply wp_mul_cv; apply wp_mul_vv; apply wp_neg_v
                    qsta wp_s3; qsta wp_s4; qsta wp_s6
                    have l110''' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                      (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    apply wp_add_vc; apply wp_load64_qc l110'''; apply wp_add_vc
                    apply wp_load64_qc l110'''; apply wp_mul_vv; apply wp_mul_vv; apply wp_neg_v
                    qsta wp_s9; rw [hr0] at hm; qfin (hP.val.2.2.2.2.1 hle hrg hns hr0 hrl)
                  · intro hge; exact _hJ () m ⟨⟨rfl, Or.inr hge⟩⟩
                · intro hne; exact _hJ () m ⟨⟨rfl, Or.inl hne⟩⟩
      · intro hne3b
        have hne3 : p2.kind ≠ qssiSurfSphere := fun h =>
          hne3b ((bv64_ofNat_eq_iff_qc hK2 (b := 3) (by decide)).mpr h)
        qfin (qcsg_cc_cyl_other_ok h1Ok h2Ok hA hB hk1 hne1 hne3)

#assert_std3 brep_qcsg_cc_cyl_wp

private theorem qcsg_cc_sph_ok {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (hI1 : p1.inward < 2 ^ 64) (hI2 : p2.inward < 2 ^ 64)
    (hk1 : p1.kind = qssiSurfSphere) (hk2 : p2.kind = qssiSurfSphere) :
    let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
    let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
    let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
    let d2 := dx * dx + dy * dy + dz * dz
    let r1 := BitVec.ofInt 64 p1.param1; let r2 := BitVec.ofInt 64 p2.param1
    let sum2 := (r1 + r2) * (r1 + r2); let dif2 := (r1 - r2) * (r1 - r2)
    let radn := d2 + r1 * r1 - r2 * r2; let gap := 4 * d2 * (r1 * r1) - radn * radn
    let sa := BitVec.ofNat 64 origA; let sb := BitVec.ofNat 64 origB
    let res := qcsgClassifyCurvedPair p1 p2 origA origB
    (sum2.slt d2 = true →
      QcsgSsiOk res [0, 0, 0, sum2 - d2, 0, 0, 0, 0, 0, 0, sa, sb, d2, sum2, 0, 0]) ∧
    (sum2.slt d2 = false → d2.slt dif2 = true →
      QcsgSsiOk res [0, 0, 0, d2 - dif2, 0, 0, 0, 0, 0, 0, sa, sb, d2, sum2, 0, 0]) ∧
    (sum2.slt d2 = false → d2.slt dif2 = false → d2 = 0 → r1 = r2 →
      ∀ s, (BitVec.ofNat 64 p1.inward = BitVec.ofNat 64 p2.inward → s = 1) →
        (BitVec.ofNat 64 p1.inward ≠ BitVec.ofNat 64 p2.inward → s = -1) →
        QcsgSsiOk res [1, s, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, 0, 0, 0, 0]) ∧
    (sum2.slt d2 = false → d2.slt dif2 = false → (d2 ≠ 0 ∨ r1 ≠ r2) → (d2 = sum2 ∨ d2 = dif2) →
      QcsgSsiOk res [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, sa, sb, d2, sum2, 1, 0]) ∧
    (sum2.slt d2 = false → d2.slt dif2 = false → (d2 ≠ 0 ∨ r1 ≠ r2) → d2 ≠ sum2 → d2 ≠ dif2 →
      QcsgSsiOk res [5, 0, 2, -gap, 4 * d2, 0, 4 * d2, 0, 0, -gap, sa, sb, d2, radn, 0, 0]) := by
  obtain ⟨_, _, _, hd2B, hd2R⟩ := qc_d2_bounds h1 h2
  obtain ⟨_, _, _, hr1l, hr1u, _⟩ := qcsgSurfOk_sph h1 hk1
  obtain ⟨_, _, _, hr2l, hr2u, _⟩ := qcsgSurfOk_sph h2 hk2; unfold qcsgEvalBound at hr1u hr2u
  let d2 := (p2.cx - p1.cx) * (p2.cx - p1.cx) + (p2.cy - p1.cy) * (p2.cy - p1.cy) +
    (p2.cz - p1.cz) * (p2.cz - p1.cz)
  let sum2 := (p1.param1 + p2.param1) * (p1.param1 + p2.param1)
  let dif2 := (p1.param1 - p2.param1) * (p1.param1 - p2.param1)
  let radn := d2 + p1.param1 * p1.param1 - p2.param1 * p2.param1
  let gap := 4 * d2 * (p1.param1 * p1.param1) - radn * radn
  have _ := qc_sq_le (a := p1.param1 + p2.param1) (A := 16384) (by omega)
  have _ := qc_sq_le (a := p1.param1 - p2.param1) (A := 8192) (by omega)
  have _ := qc_sq_le (a := p1.param1) (A := 8192) (by omega)
  have _ := qc_sq_le (a := p2.param1) (A := 8192) (by omega)
  have _ := qc_sq_le (a := radn) (A := 900000000) (by omega)
  have _ := qc_mul_le (a := 4 * d2) (b := p1.param1 * p1.param1) (A := 3221225472) (B := 67108864)
    (by omega) (by omega)
  have h4d2R : qcsgInI64Range (4 * d2) := qc_i64_of_abs (B := 3221225472) (by omega) (by decide)
  have hr1R : qcsgInI64Range p1.param1 := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have hr2R : qcsgInI64Range p2.param1 := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have hsum2R : qcsgInI64Range sum2 := qc_i64_of_abs (B := 268435456) (by omega) (by decide)
  have hdif2R : qcsgInI64Range dif2 := qc_i64_of_abs (B := 67108864) (by omega) (by decide)
  have hsdR : qcsgInI64Range (sum2 - d2) := qc_i64_of_abs (B := 2000000000) (by omega) (by decide)
  have hddR : qcsgInI64Range (d2 - dif2) := qc_i64_of_abs (B := 2000000000) (by omega) (by decide)
  have hradR : qcsgInI64Range radn := qc_i64_of_abs (B := 900000000) (by omega) (by decide)
  have hngapR : qcsgInI64Range (-gap) :=
    qc_i64_of_abs (B := 2000000000000000000) (by omega) (by decide)
  have hZ := qc_i64_zero; have h2R := qcsg_qc_i64_sm (n := 2) (by omega) (by omega)
  dsimp only [d2, sum2, dif2, radn, gap] at h4d2R hsum2R hdif2R hsdR hddR hradR hngapR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hgt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_true_iff_qc hsum2R hd2R] at hgt ⊢
    have hNC : ¬ (d2 = 0 ∧ p1.param1 = p2.param1) := by
      rintro ⟨hz, _⟩; dsimp only [d2, sum2] at *; omega
    dsimp only [d2] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hNC, hgt, true_or]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hsdR hZ hZ hZ hZ hZ hA hB hd2R hsum2R (by decide) rfl
  · intro hle hlt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_false_iff_qc hsum2R hd2R, bv64_ofInt_slt_true_iff_qc hd2R hdif2R]
      at hle hlt ⊢
    have hNC : ¬ (d2 = 0 ∧ p1.param1 = p2.param1) := by
      rintro ⟨hz, hr⟩; have : dif2 = 0 := by dsimp only [dif2]; rw [hr]; simp
      dsimp only [d2, dif2] at *; omega
    dsimp only [d2] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hNC, Int.not_lt.mpr hle, hlt, or_true]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hddR hZ hZ hZ hZ hZ hA hB hd2R hsum2R (by decide) rfl
  · intro _ _ hd0 hr s hs1 hs2
    simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hd2R, bv64_ofInt_eq_iff_qc hr1R hr2R] at hd0 hr ⊢
    dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hk2, and_self, ↓reduceIte, hd0, hr]
    exact qcsg_coinc_ok hI1 hI2 hA hB hZ hs1 hs2
  · intro hle hge hnc htan; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      ne_eq, bv64_ofInt_slt_false_iff_qc hsum2R hd2R, bv64_ofInt_slt_false_iff_qc hd2R hdif2R,
      bv64_ofInt_eq_0_iff_qc hd2R, bv64_ofInt_eq_iff_qc hr1R hr2R,
      bv64_ofInt_eq_iff_qc hd2R hsum2R, bv64_ofInt_eq_iff_qc hd2R hdif2R] at hle hge hnc htan ⊢
    have hNC : ¬ (d2 = 0 ∧ p1.param1 = p2.param1) := fun ⟨ha, hb⟩ => hnc.elim (· ha) (· hb)
    dsimp only [d2] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hNC, Int.not_lt.mpr hle,
      Int.not_lt.mpr hge, or_self]; rw [ite_eq_left htan]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hZ hZ hZ hZ hZ hZ hA hB hd2R hsum2R (by decide) rfl
  · intro hle hge hnc hns hnd; simp only [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc, ne_eq,
      bv64_ofInt_slt_false_iff_qc hsum2R hd2R, bv64_ofInt_slt_false_iff_qc hd2R hdif2R,
      bv64_ofInt_eq_0_iff_qc hd2R, bv64_ofInt_eq_iff_qc hr1R hr2R,
      bv64_ofInt_eq_iff_qc hd2R hsum2R, bv64_ofInt_eq_iff_qc hd2R hdif2R] at hle hge hnc hns hnd ⊢
    have hNC : ¬ (d2 = 0 ∧ p1.param1 = p2.param1) := fun ⟨ha, hb⟩ => hnc.elim (· ha) (· hb)
    dsimp only [d2] at hNC; dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, hNC, Int.not_lt.mpr hle,
      Int.not_lt.mpr hge, hns, hnd, or_self]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hngapR h4d2R hZ h4d2R hZ hngapR hA hB hd2R hradR
      (by decide) rfl

private theorem qcsg_cc_sph_tor_ok {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (hk1 : p1.kind = qssiSurfSphere) (hk2 : p2.kind = qssiSurfTorus) :
    let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
    let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
    let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
    let d2 := dx * dx + dy * dy + dz * dz; let r1 := BitVec.ofInt 64 p1.param1
    let outerT := BitVec.ofInt 64 p2.param1 + BitVec.ofInt 64 p2.param2
    let innerT := BitVec.ofInt 64 p2.param1 - BitVec.ofInt 64 p2.param2
    let sumO2 := (outerT + r1) * (outerT + r1)
    let difO2 := (r1 - outerT) * (r1 - outerT); let difI2 := (innerT - r1) * (innerT - r1)
    let sa := BitVec.ofNat 64 origA; let sb := BitVec.ofNat 64 origB
    let res := qcsgClassifyCurvedPair p1 p2 origA origB
    (outerT.slt r1 = true → r1.slt innerT = false) ∧
    ((sumO2.slt d2 = true ∨ (outerT.slt r1 = true ∧ d2.slt difO2 = true) ∨
        (r1.slt innerT = true ∧ d2.slt difI2 = true)) →
      QcsgSsiOk res [0, 0, 0, sumO2 - d2, 0, 0, 0, 0, 0, 0, sa, sb, d2, sumO2, 0, 0]) ∧
    (sumO2.slt d2 = false →
      (outerT.slt r1 = false ∨ d2.slt difO2 = false) →
      (r1.slt innerT = false ∨ d2.slt difI2 = false) →
      ∀ t, ((d2 = sumO2 ∨ (outerT.slt r1 = true ∧ d2 = difO2) ∨
          (r1.slt innerT = true ∧ d2 = difI2)) → t = 1) →
        (d2 ≠ sumO2 → (outerT.slt r1 = false ∨ d2 ≠ difO2) →
          (r1.slt innerT = false ∨ d2 ≠ difI2) → t = 0) →
        QcsgSsiOk res [9, 0, 4, sumO2 - d2, 0, 0, 0, 0, 0, 0, sa, sb, d2, sumO2, t, 0]) := by
  obtain ⟨_, _, _, hd2B, hd2R⟩ := qc_d2_bounds h1 h2
  obtain ⟨_, _, _, hr1l, hr1u, _⟩ := qcsgSurfOk_sph h1 hk1
  obtain ⟨_, _, _, _, hr2l, hr2lt, hr2u⟩ := qcsgSurfOk_tor h2 hk2
  unfold qcsgEvalBound at hr1u hr2u
  let d2 := (p2.cx - p1.cx) * (p2.cx - p1.cx) + (p2.cy - p1.cy) * (p2.cy - p1.cy) +
    (p2.cz - p1.cz) * (p2.cz - p1.cz)
  let outerT := p2.param1 + p2.param2; let innerT := p2.param1 - p2.param2
  let sumO2 := (outerT + p1.param1) * (outerT + p1.param1)
  let difO2 := (p1.param1 - outerT) * (p1.param1 - outerT)
  let difI2 := (innerT - p1.param1) * (innerT - p1.param1)
  have hr1R : qcsgInI64Range p1.param1 := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have hoR : qcsgInI64Range outerT := qc_i64_of_abs (B := 16384) (by omega) (by decide)
  have hiR : qcsgInI64Range innerT := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have _ := qc_sq_le (a := outerT + p1.param1) (A := 24576) (by omega)
  have _ := qc_sq_le (a := p1.param1 - outerT) (A := 16384) (by omega)
  have _ := qc_sq_le (a := innerT - p1.param1) (A := 16384) (by omega)
  have hsO2R : qcsgInI64Range sumO2 := qc_i64_of_abs (B := 603979776) (by omega) (by decide)
  have hdO2R : qcsgInI64Range difO2 := qc_i64_of_abs (B := 268435456) (by omega) (by decide)
  have hdI2R : qcsgInI64Range difI2 := qc_i64_of_abs (B := 268435456) (by omega) (by decide)
  have hsdR : qcsgInI64Range (sumO2 - d2) := qc_i64_of_abs (B := 2000000000) (by omega) (by decide)
  have hZ := qc_i64_zero; have h4R := qcsg_qc_i64_sm (n := 4) (by omega) (by omega)
  dsimp only [d2, outerT, innerT, sumO2, difO2, difI2] at hoR hiR hsO2R hdO2R hdI2R hsdR
  refine ⟨?_, ?_, ?_⟩
  · intro hro; simp only [bv64_ofInt_add_qc, bv64_ofInt_sub_qc, bv64_ofInt_slt_true_iff_qc hoR hr1R,
      bv64_ofInt_slt_false_iff_qc hr1R hiR] at hro ⊢; omega
  · intro hE; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_true_iff_qc hsO2R hd2R, bv64_ofInt_slt_true_iff_qc hoR hr1R,
      bv64_ofInt_slt_true_iff_qc hd2R hdO2R, bv64_ofInt_slt_true_iff_qc hr1R hiR,
      bv64_ofInt_slt_true_iff_qc hd2R hdI2R] at hE ⊢
    dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hk2, and_self, ↓reduceIte]
    rw [ite_eq_left hE]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hsdR hZ hZ hZ hZ hZ hA hB hd2R hsO2R (by decide) rfl
  · intro h1e h2e h3e t ht1 ht0; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc,
      bv64_ofInt_add_qc, ne_eq, bv64_ofInt_slt_false_iff_qc hsO2R hd2R,
      bv64_ofInt_slt_false_iff_qc hoR hr1R, bv64_ofInt_slt_false_iff_qc hd2R hdO2R,
      bv64_ofInt_slt_false_iff_qc hr1R hiR, bv64_ofInt_slt_false_iff_qc hd2R hdI2R,
      bv64_ofInt_eq_iff_qc hd2R hsO2R, bv64_ofInt_slt_true_iff_qc hoR hr1R,
      bv64_ofInt_eq_iff_qc hd2R hdO2R, bv64_ofInt_slt_true_iff_qc hr1R hiR,
      bv64_ofInt_eq_iff_qc hd2R hdI2R] at h1e h2e h3e ht1 ht0 ⊢
    have hNE : ¬ (sumO2 < d2 ∨ (outerT < p1.param1 ∧ d2 < difO2) ∨
        (p1.param1 < innerT ∧ d2 < difI2)) := by
      dsimp only [d2, outerT, innerT, sumO2, difO2, difI2] at *; omega
    dsimp only [d2, outerT, innerT, sumO2, difO2, difI2] at hNE
    dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hk2, and_self, ↓reduceIte, hNE]
    by_cases hT : d2 = sumO2 ∨ (outerT < p1.param1 ∧ d2 = difO2) ∨ (p1.param1 < innerT ∧ d2 = difI2)
    · dsimp only [d2, outerT, innerT, sumO2, difO2, difI2] at hT
      rw [ht1 hT, ite_eq_left hT]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hsdR hZ hZ hZ hZ hZ hA hB hd2R hsO2R (by decide) rfl
    · dsimp only [d2, outerT, innerT, sumO2, difO2, difI2] at hT
      have ht0' : t = 0 := ht0 (fun h => hT (Or.inl h))
        (by by_cases ho : outerT < p1.param1
            · exact Or.inr (fun h => hT (Or.inr (Or.inl ⟨ho, h⟩)))
            · exact Or.inl (by omega))
        (by by_cases hi : p1.param1 < innerT
            · exact Or.inr (fun h => hT (Or.inr (Or.inr ⟨hi, h⟩)))
            · exact Or.inl (by omega))
      rw [ht0', ite_eq_right hT]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hsdR hZ hZ hZ hZ hZ hA hB hd2R hsO2R (by decide) rfl

/-- Internal 6b. FrameCalc V2.10 WP proof for `brep_qcsg_cc_sph`. -/
public theorem brep_qcsg_cc_sph_wp (Γ : Env) :
    ∀ xs m Q X, brepQcsgCcSphSpec xs m Q X → Func.wp Γ brep_qcsg_cc_sph.body xs m Q X := by
  dsimp [brep_qcsg_cc_sph]
  rintro ⟨p1Ptr, p2Ptr, origABv, origBBv, outPtr, ⟨⟩⟩ m Q X
    ⟨p1, p2, R, h1Ok, h2Ok, hk1, hle, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRo1 := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRo2 := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  rcases hRo1 with ⟨_, _, _, hI1, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, l14, l15, l16, _, _, _, _, _, _, _, _, _⟩
  rcases hRo2 with ⟨_, hK2, _, hI2, _, _, _, _, _, _, _, _, _, _, _, _,
    _, l21, _, _, l24, l25, l26, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨ws, hLen, hm⟩ := qcsgSsiSlot_to_arr hm
  match ws, hLen, hm with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, hm =>
    unfold Func.wp brep_qcsg_cc_sph_body; dsimp only [Prod.fst, Prod.snd]
    repeat (
      first
      | apply wp_add_vc | apply wp_load64_qc l21 | apply wp_load64_qc l24
      | apply wp_load64_qc l14 | apply wp_load64_qc l25 | apply wp_load64_qc l15
      | apply wp_load64_qc l26 | apply wp_load64_qc l16)
    clear l21 l14 l15 l16 l24 l25 l26
    sym =>
      fsteps_nogrp; ftactic =>
        apply wp_s16_init_direct hm; clear hm; intro m hm
        have hRo1' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).1)
        have hRo2' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
        rcases hRo1' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, l110', _, _, _, _, _⟩
        rcases hRo2' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, l210', l211', _, _, _, _⟩
        have hA := origABv.isLt; have hB := origBBv.isLt
        have hAEq : origABv = BitVec.ofNat 64 origABv.toNat :=
          BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc hA).symm
        have hBEq : origBBv = BitVec.ofNat 64 origBBv.toNat :=
          BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc hB).symm
        sym =>
          fstep; fstep
          · ftactic =>
              have hk2 := (bv64_ofNat_eq_iff_qc hK2 (b := 3) (by decide)).mp hc
              have hP : QcHoldQ _ := ⟨qcsg_cc_sph_ok h1Ok h2Ok hA hB hI1 hI2 hk1 hk2⟩
              apply wp_add_vc; apply wp_load64_qc l110'; apply wp_add_vc; apply wp_load64_qc l210'
              clear h1Ok h2Ok hk1 hk2 hle hK2 hI1 hI2 l110' l210' l211'
              sym =>
                fsteps_nogrp; ftactic =>
                  qst wp_s13
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3; qfin (hP.val.1 hc)
                    · ftactic =>
                        rename_i hle; qst wp_s0; qsta wp_s2; apply wp_sub_vv; qsta wp_s3
                        qfin (hP.val.2.1 hle hc)
                    · ftactic =>
                        have hge := hc; rename_i hle
                        let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
                        let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
                        let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
                        let d2 := dx * dx + dy * dy + dz * dz
                        apply wp_join_group (ts := []) (P := fun ⟨⟩ ml => m = ml ∧
                          (d2 ≠ 0 ∨ BitVec.ofInt 64 p1.param1 ≠ BitVec.ofInt 64 p2.param1))
                        · rintro _J ⟨⟩ ml ⟨rfl, hnc⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s14
                                qfin (hP.val.2.2.2.1 hle hge hnc (Or.inl hc))
                            · ftactic =>
                                qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s14
                                qfin (hP.val.2.2.2.1 hle hge hnc (Or.inr hc))
                            · ftactic =>
                                rename_i hns
                                qst wp_s0; qsta wp_s2; apply wp_neg_v; qsta wp_s3; apply wp_mul_cv
                                qsta wp_s4; apply wp_mul_cv; qsta wp_s6; apply wp_neg_v; qsta wp_s9
                                qsta wp_s13; qfin (hP.val.2.2.2.2 hle hge hnc hns hc)
                        · intro _J _hJ; sym =>
                            fsteps
                            · ftactic =>
                                have hreq := hc; rename_i hd0
                                qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s12; qsta wp_s13
                                have l13'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                                  (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                have l23'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                                  (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                apply wp_add_vc; apply wp_load64_qc l13''
                                apply wp_add_vc; apply wp_load64_qc l23''
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => qst wp_s1; qfin (hP.val.2.2.1 hle hge hd0 hreq 1
                                      (fun _ => rfl) (fun hn => absurd hc hn))
                                  · ftactic => qst wp_s1; qfin (hP.val.2.2.1 hle hge hd0 hreq (-1)
                                      (fun he => absurd he hc) (fun _ => rfl))
                            · ftactic => exact ⟨rfl, Or.inr hc⟩
                            · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic =>
              have hk2 : p2.kind = qssiSurfTorus := by
                have h2le := h2Ok.1
                have hn3 : p2.kind ≠ 3 := fun h =>
                  hc ((bv64_ofNat_eq_iff_qc hK2 (b := 3) (by decide)).mpr h)
                unfold qssiSurfSphere qssiSurfTorus at *; omega
              have hP : QcHoldQ _ := ⟨qcsg_cc_sph_tor_ok h1Ok h2Ok hA hB hk1 hk2⟩
              try dsimp only [Prod.fst]
              repeat (
                first
                | apply wp_add_vc | apply qcsg_wp_add_vv_w | apply wp_sub_vv | apply wp_mul_vv
                | apply wp_load64_qc l110' | apply wp_load64_qc l210' | apply wp_load64_qc l211')
              clear h1Ok h2Ok hk1 hk2 hle hK2 hI1 hI2 l110' l210' l211' hR
              qst wp_s13; apply wp_sub_vv; qsta wp_s3
              sym =>
                fsteps_nogrp
                · ftactic => qst wp_s0; qsta wp_s2; qfin (hP.val.2.1 (Or.inl hc))
                · ftactic =>
                    rename_i hle hro; qst wp_s0; qsta wp_s2
                    qfin (hP.val.2.1 (Or.inr (Or.inl ⟨hro, hc⟩)))
                · ftactic =>
                    rename_i hle hro hge; have hni := hP.val.1 hro
                    qst wp_s14; qfin (hP.val.2.2 hle (Or.inr hge) (Or.inl hni) 1 (fun _ => rfl)
                      (fun hns _ _ => absurd hc hns))
                · ftactic =>
                    rename_i hle hro hge _; have hni := hP.val.1 hro
                    qst wp_s14; qfin (hP.val.2.2 hle (Or.inr hge) (Or.inl hni) 1 (fun _ => rfl)
                      (fun _ ho _ => absurd hc (ho.resolve_left (by rw [hro]; decide))))
                · ftactic =>
                    rename_i hle hro hge hns; have hni := hP.val.1 hro
                    qfin (hP.val.2.2 hle (Or.inr hge) (Or.inl hni) 0 (fun h => by
                      rcases h with h | ⟨_, h⟩ | ⟨hi, _⟩
                      · exact absurd h hns
                      · exact absurd h hc
                      · rw [hni] at hi; exact absurd hi (by decide)) (fun _ _ _ => rfl))
                · ftactic =>
                    rename_i hle _ hri; qst wp_s0; qsta wp_s2
                    qfin (hP.val.2.1 (Or.inr (Or.inr ⟨hri, hc⟩)))
                · ftactic =>
                    rename_i hle hno _ hge; qst wp_s14
                    qfin (hP.val.2.2 hle (Or.inl hno) (Or.inr hge) 1 (fun _ => rfl)
                      (fun hns _ _ => absurd hc hns))
                · ftactic =>
                    rename_i hle hno hri hge _; qst wp_s14
                    qfin (hP.val.2.2 hle (Or.inl hno) (Or.inr hge) 1 (fun _ => rfl)
                      (fun _ _ hi => absurd hc (hi.resolve_left (by rw [hri]; decide))))
                · ftactic =>
                    rename_i hle hno _ hge hns
                    qfin (hP.val.2.2 hle (Or.inl hno) (Or.inr hge) 0 (fun h => by
                      rcases h with h | ⟨ho, _⟩ | ⟨_, h⟩
                      · exact absurd h hns
                      · rw [hno] at ho; exact absurd ho (by decide)
                      · exact absurd h hc) (fun _ _ _ => rfl))
                · ftactic =>
                    rename_i hle hno hni; qst wp_s14
                    qfin (hP.val.2.2 hle (Or.inl hno) (Or.inl hni) 1 (fun _ => rfl)
                      (fun hns _ _ => absurd hc hns))
                · ftactic =>
                    rename_i hle hno hni
                    qfin (hP.val.2.2 hle (Or.inl hno) (Or.inl hni) 0 (fun h => by
                      rcases h with h | ⟨ho, _⟩ | ⟨hi, _⟩
                      · exact absurd h hc
                      · rw [hno] at ho; exact absurd ho (by decide)
                      · rw [hni] at hi; exact absurd hi (by decide)) (fun _ _ _ => rfl))

#assert_std3 brep_qcsg_cc_sph_wp

private theorem qcsg_cc_tor_ok {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (hI1 : p1.inward < 2 ^ 64) (hI2 : p2.inward < 2 ^ 64)
    (hk1 : p1.kind = qssiSurfTorus) (hk2 : p2.kind = qssiSurfTorus) :
    let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
    let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
    let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
    let d2 := dx * dx + dy * dy + dz * dz
    let crx := BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.az -
      BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ay
    let cry := BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ax -
      BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.az
    let crz := BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.ay -
      BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.ax
    let p1a := BitVec.ofInt 64 p1.param1; let p1b := BitVec.ofInt 64 p1.param2
    let p2a := BitVec.ofInt 64 p2.param1; let p2b := BitVec.ofInt 64 p2.param2
    let sumO2 := (p1a + p1b + p2a + p2b) * (p1a + p1b + p2a + p2b)
    let sa := BitVec.ofNat 64 origA; let sb := BitVec.ofNat 64 origB
    let res := qcsgClassifyCurvedPair p1 p2 origA origB
    (d2 = 0 → crx = 0 → cry = 0 → crz = 0 → p1a = p2a → p1b = p2b →
      ∀ s, (BitVec.ofNat 64 p1.inward = BitVec.ofNat 64 p2.inward → s = 1) →
        (BitVec.ofNat 64 p1.inward ≠ BitVec.ofNat 64 p2.inward → s = -1) →
        QcsgSsiOk res [1, s, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, 0, 0, 0, 0]) ∧
    ((d2 ≠ 0 ∨ crx ≠ 0 ∨ cry ≠ 0 ∨ crz ≠ 0 ∨ p1a ≠ p2a ∨ p1b ≠ p2b) →
      (sumO2.slt d2 = true →
        QcsgSsiOk res [0, 0, 0, sumO2 - d2, 0, 0, 0, 0, 0, 0, sa, sb, d2, sumO2, 0, 0]) ∧
      (sumO2.slt d2 = false →
        ∀ t, (d2 = sumO2 → t = 1) → (d2 ≠ sumO2 → t = 0) →
          QcsgSsiOk res [9, 0, 8, sumO2 - d2, 0, 0, 0, 0, 0, 0, sa, sb, d2, sumO2, t, 0])) := by
  obtain ⟨_, _, _, hd2B, hd2R⟩ := qc_d2_bounds h1 h2
  obtain ⟨ha1x, ha1y, ha1z, _, h1bl, h1blt, h1au⟩ := qcsgSurfOk_tor h1 hk1
  obtain ⟨ha2x, ha2y, ha2z, _, h2bl, h2blt, h2au⟩ := qcsgSurfOk_tor h2 hk2
  obtain ⟨_, _, _, _, hcxR, hcyR, hczR, _⟩ := qc_cr_bounds ha1x ha1y ha1z ha2x ha2y ha2z
  unfold qcsgEvalBound at h1au h2au
  let d2 := (p2.cx - p1.cx) * (p2.cx - p1.cx) + (p2.cy - p1.cy) * (p2.cy - p1.cy) +
    (p2.cz - p1.cz) * (p2.cz - p1.cz)
  let crx := p1.ay * p2.az - p1.az * p2.ay; let cry := p1.az * p2.ax - p1.ax * p2.az
  let crz := p1.ax * p2.ay - p1.ay * p2.ax
  let sumO2 := (p1.param1 + p1.param2 + p2.param1 + p2.param2) *
    (p1.param1 + p1.param2 + p2.param1 + p2.param2)
  have h1aR : qcsgInI64Range p1.param1 := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have h1bR : qcsgInI64Range p1.param2 := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have h2aR : qcsgInI64Range p2.param1 := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have h2bR : qcsgInI64Range p2.param2 := qc_i64_of_abs (B := 8192) (by omega) (by decide)
  have _ := qc_sq_le (a := p1.param1 + p1.param2 + p2.param1 + p2.param2) (A := 32768) (by omega)
  have hsO2R : qcsgInI64Range sumO2 := qc_i64_of_abs (B := 1073741824) (by omega) (by decide)
  have hsdR : qcsgInI64Range (sumO2 - d2) := qc_i64_of_abs (B := 2000000000) (by omega) (by decide)
  have hZ := qc_i64_zero; have h8R := qcsg_qc_i64_sm (n := 8) (by omega) (by omega)
  dsimp only [d2, sumO2] at hsO2R hsdR
  refine ⟨?_, ?_⟩
  · intro h0 hx hy hz ha hb s hs1 hs2
    simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hd2R, bv64_ofInt_eq_0_iff_qc hcxR, bv64_ofInt_eq_0_iff_qc hcyR,
      bv64_ofInt_eq_0_iff_qc hczR, bv64_ofInt_eq_iff_qc h1aR h2aR,
      bv64_ofInt_eq_iff_qc h1bR h2bR] at h0 hx hy hz ha hb ⊢
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, h0, hx, hy, hz, ha, hb]
    exact qcsg_coinc_ok hI1 hI2 hA hB hZ hs1 hs2
  · intro hnc; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, ne_eq,
      bv64_ofInt_eq_0_iff_qc hd2R, bv64_ofInt_eq_0_iff_qc hcxR, bv64_ofInt_eq_0_iff_qc hcyR,
      bv64_ofInt_eq_0_iff_qc hczR, bv64_ofInt_eq_iff_qc h1aR h2aR,
      bv64_ofInt_eq_iff_qc h1bR h2bR] at hnc
    have hNC : ¬ (d2 = 0 ∧ crx = 0 ∧ cry = 0 ∧ crz = 0 ∧
        p1.param1 = p2.param1 ∧ p1.param2 = p2.param2) := by
      rintro ⟨h0, hx, hy, hz, ha, hb⟩; dsimp only [d2, crx, cry, crz] at *
      rcases hnc with h | h | h | h | h | h <;> exact h (by assumption)
    dsimp only [d2, crx, cry, crz] at hNC
    refine ⟨?_, ?_⟩
    · intro hgt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
        bv64_ofInt_slt_true_iff_qc hsO2R hd2R] at hgt ⊢
      dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hk2, and_self, ↓reduceIte, hNC, hgt]
      exact qcsg_ssi_ok_mk (by decide) hZ hZ hsdR hZ hZ hZ hZ hZ hA hB hd2R hsO2R (by decide) rfl
    · intro hle t ht1 ht0; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
        ne_eq, bv64_ofInt_slt_false_iff_qc hsO2R hd2R, bv64_ofInt_eq_iff_qc hd2R hsO2R]
        at hle ht1 ht0 ⊢
      dsimp only [qcsgClassifyCurvedPair]
      simp only [hk1, hk2, and_self, ↓reduceIte, hNC, Int.not_lt.mpr hle]
      by_cases he : d2 = sumO2
      · dsimp only [d2, sumO2] at he; rw [ht1 he, ite_eq_left he]
        exact qcsg_ssi_ok_mk (by decide) hZ h8R hsdR hZ hZ hZ hZ hZ hA hB hd2R hsO2R (by decide) rfl
      · dsimp only [d2, sumO2] at he; rw [ht0 he, ite_eq_right he]
        exact qcsg_ssi_ok_mk (by decide) hZ h8R hsdR hZ hZ hZ hZ hZ hA hB hd2R hsO2R (by decide) rfl

private theorem qcsg_cc_cone_ok {p1 p2 : QcsgSurfModel} {origA origB : Nat}
    (h1 : QcsgSurfOk p1) (h2 : QcsgSurfOk p2) (hA : origA < 2 ^ 64) (hB : origB < 2 ^ 64)
    (hI1 : p1.inward < 2 ^ 64) (hI2 : p2.inward < 2 ^ 64) (hk1 : p1.kind = qssiSurfCone) :
    let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
    let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
    let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
    let d2 := dx * dx + dy * dy + dz * dz
    let crx := BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.az -
      BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ay
    let cry := BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ax -
      BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.az
    let crz := BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.ay -
      BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.ax
    let lh := BitVec.ofInt 64 p1.param1 * BitVec.ofInt 64 p2.param2
    let rh := BitVec.ofInt 64 p2.param1 * BitVec.ofInt 64 p1.param2
    let sa := BitVec.ofNat 64 origA; let sb := BitVec.ofNat 64 origB
    let res := qcsgClassifyCurvedPair p1 p2 origA origB
    (p2.kind = qssiSurfCone → d2 = 0 → crx = 0 → cry = 0 → crz = 0 → lh = rh →
      ∀ s, (BitVec.ofNat 64 p1.inward = BitVec.ofNat 64 p2.inward → s = 1) →
        (BitVec.ofNat 64 p1.inward ≠ BitVec.ofNat 64 p2.inward → s = -1) →
        QcsgSsiOk res [1, s, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, 0, 0, 0, 0]) ∧
    ((p2.kind ≠ qssiSurfCone ∨ (p2.kind = qssiSurfCone ∧
        (d2 ≠ 0 ∨ crx ≠ 0 ∨ cry ≠ 0 ∨ crz ≠ 0 ∨ lh ≠ rh))) →
      QcsgSsiOk res [9, 0, 4, d2, 0, 0, 0, 0, 0, 0, sa, sb, d2, 0, 0, 0]) := by
  obtain ⟨_, _, _, _, hd2R⟩ := qc_d2_bounds h1 h2
  obtain ⟨ha1x, ha1y, ha1z, _, h1al, h1au, h1bl, h1bu⟩ := qcsgSurfOk_cone h1 hk1
  let d2 := (p2.cx - p1.cx) * (p2.cx - p1.cx) + (p2.cy - p1.cy) * (p2.cy - p1.cy) +
    (p2.cz - p1.cz) * (p2.cz - p1.cz)
  have hZ := qc_i64_zero; have h4R := qcsg_qc_i64_sm (n := 4) (by omega) (by omega)
  have hConeR : p2.kind = qssiSurfCone →
      qcsgInI64Range (p1.ay * p2.az - p1.az * p2.ay) ∧
      qcsgInI64Range (p1.az * p2.ax - p1.ax * p2.az) ∧
      qcsgInI64Range (p1.ax * p2.ay - p1.ay * p2.ax) ∧
      qcsgInI64Range (p1.param1 * p2.param2) ∧ qcsgInI64Range (p2.param1 * p1.param2) := by
    intro hk2; obtain ⟨ha2x, ha2y, ha2z, _, h2al, h2au, h2bl, h2bu⟩ := qcsgSurfOk_cone h2 hk2
    obtain ⟨_, _, _, _, hcxR, hcyR, hczR, _⟩ := qc_cr_bounds ha1x ha1y ha1z ha2x ha2y ha2z
    unfold qcsgQuadAxisBound at h1au h1bu h2au h2bu
    have _ := qc_mul_le (a := p1.param1) (b := p2.param2) (A := 32) (B := 32) (by omega) (by omega)
    have _ := qc_mul_le (a := p2.param1) (b := p1.param2) (A := 32) (B := 32) (by omega) (by omega)
    exact ⟨hcxR, hcyR, hczR, qc_i64_of_abs (B := 1024) (by omega) (by decide),
      qc_i64_of_abs (B := 1024) (by omega) (by decide)⟩
  refine ⟨?_, ?_⟩
  · intro hk2 h0 hx hy hz hlh s hs1 hs2; obtain ⟨hcxR, hcyR, hczR, hlR, hrR⟩ := hConeR hk2
    simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hd2R, bv64_ofInt_eq_0_iff_qc hcxR, bv64_ofInt_eq_0_iff_qc hcyR,
      bv64_ofInt_eq_0_iff_qc hczR, bv64_ofInt_eq_iff_qc hlR hrR] at h0 hx hy hz hlh ⊢
    dsimp only [qcsgClassifyCurvedPair]
    simp only [hk1, hk2, and_self, ↓reduceIte, h0, hx, hy, hz, hlh]
    exact qcsg_coinc_ok hI1 hI2 hA hB hZ hs1 hs2
  · intro hCond; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc]
    rcases hCond with hnk | ⟨hk2, hnc⟩
    · dsimp only [qcsgClassifyCurvedPair]; simp only [hk1, hnk, and_false, ↓reduceIte]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hd2R hZ hZ hZ hZ hZ hA hB hd2R hZ (by decide) rfl
    · obtain ⟨hcxR, hcyR, hczR, hlR, hrR⟩ := hConeR hk2
      simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, ne_eq,
        bv64_ofInt_eq_0_iff_qc hd2R, bv64_ofInt_eq_0_iff_qc hcxR, bv64_ofInt_eq_0_iff_qc hcyR,
        bv64_ofInt_eq_0_iff_qc hczR, bv64_ofInt_eq_iff_qc hlR hrR] at hnc
      have hNC : ¬ (d2 = 0 ∧ (p1.ay * p2.az - p1.az * p2.ay) = 0 ∧
          (p1.az * p2.ax - p1.ax * p2.az) = 0 ∧ (p1.ax * p2.ay - p1.ay * p2.ax) = 0 ∧
          p1.param1 * p2.param2 = p2.param1 * p1.param2) := by
        rintro ⟨h0, hx, hy, hz, hlh⟩; dsimp only [d2] at *
        rcases hnc with h | h | h | h | h <;> exact h (by assumption)
      dsimp only [d2] at hNC; dsimp only [qcsgClassifyCurvedPair]
      simp only [hk1, hk2, and_self, ↓reduceIte, hNC]
      exact qcsg_ssi_ok_mk (by decide) hZ h4R hd2R hZ hZ hZ hZ hZ hA hB hd2R hZ (by decide) rfl

/-- Internal 6c. FrameCalc V2.10 WP proof for `brep_qcsg_cc_tor_cone`. -/
public theorem brep_qcsg_cc_tor_cone_wp (Γ : Env) :
    ∀ xs m Q X, brepQcsgCcTorConeSpec xs m Q X → Func.wp Γ brep_qcsg_cc_tor_cone.body xs m Q X := by
  dsimp [brep_qcsg_cc_tor_cone]
  rintro ⟨p1Ptr, p2Ptr, origABv, origBBv, outPtr, ⟨⟩⟩ m Q X
    ⟨p1, p2, R, h1Ok, h2Ok, hk1C, hle, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRo1 := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRo2 := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  rcases hRo1 with ⟨_, hK1, _, hI1, _, _, _, _, _, _, _, _, _, _, _, _,
    _, l11, _, _, l14, l15, l16, _, _, _, _, _, _, _, _, _⟩
  rcases hRo2 with ⟨_, hK2, _, hI2, _, _, _, _, _, _, _, _, _, _, _, _,
    _, l21, _, _, l24, l25, l26, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨ws, hLen, hm⟩ := qcsgSsiSlot_to_arr hm
  match ws, hLen, hm with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, hm =>
    unfold Func.wp brep_qcsg_cc_tor_cone_body; dsimp only [Prod.fst, Prod.snd]
    repeat (
      first
      | apply wp_add_vc | apply wp_load64_qc l11 | apply wp_load64_qc l21
      | apply wp_load64_qc l24 | apply wp_load64_qc l14 | apply wp_load64_qc l25
      | apply wp_load64_qc l15 | apply wp_load64_qc l26 | apply wp_load64_qc l16)
    clear l11 l21 l14 l15 l16 l24 l25 l26
    sym =>
      fsteps_nogrp; ftactic =>
        apply wp_s16_init_direct hm; clear hm; intro m hm
        have hRo1' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).1)
        have hRo2' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
        rcases hRo1' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, l17', l18', l19', l110', l111', _, _, _, _⟩
        rcases hRo2' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, l27', l28', l29', l210', l211', _, _, _, _⟩
        have hA := origABv.isLt; have hB := origBBv.isLt
        have hAEq : origABv = BitVec.ofNat 64 origABv.toNat :=
          BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc hA).symm
        have hBEq : origBBv = BitVec.ofNat 64 origBBv.toNat :=
          BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc hB).symm
        sym =>
          fstep; fstep
          · ftactic =>
              have hk1 := (bv64_ofNat_eq_iff_qc hK1 (b := 4) (by decide)).mp hc
              have hk2 : p2.kind = qssiSurfTorus := by
                have := h2Ok.1; unfold qssiSurfTorus at *; omega
              have hP : QcHoldQ _ := ⟨qcsg_cc_tor_ok h1Ok h2Ok hA hB hI1 hI2 hk1 hk2⟩
              repeat (
                first
                | apply wp_add_vc | apply wp_load64_qc l17' | apply wp_load64_qc l18'
                | apply wp_load64_qc l19' | apply wp_load64_qc l110' | apply wp_load64_qc l111'
                | apply wp_load64_qc l27' | apply wp_load64_qc l28' | apply wp_load64_qc l29'
                | apply wp_load64_qc l210' | apply wp_load64_qc l211')
              clear h1Ok h2Ok hk1C hle hK1 hK2 hI1 hI2 hk1 hk2 l17' l18' l19' l110' l111'
                l27' l28' l29' l210' l211'
              let Pnc : Tup Val [] → Mem 64 → Prop := fun ⟨⟩ ml =>
                m = ml ∧ (let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
                  let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
                  let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
                  let crx := BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.az -
                    BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ay
                  let cry := BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ax -
                    BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.az
                  let crz := BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.ay -
                    BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.ax
                  dx * dx + dy * dy + dz * dz ≠ 0 ∨ crx ≠ 0 ∨ cry ≠ 0 ∨ crz ≠ 0 ∨
                  BitVec.ofInt 64 p1.param1 ≠ BitVec.ofInt 64 p2.param1 ∨
                  BitVec.ofInt 64 p1.param2 ≠ BitVec.ofInt 64 p2.param2)
              sym =>
                fsteps_nogrp; ftactic =>
                  apply wp_join_group (ts := []) (P := Pnc)
                  · rintro _Jnc ⟨⟩ ml ⟨rfl, hnc⟩
                    apply wp_sub_vv; qsta wp_s3; qsta wp_s13
                    sym =>
                      fsteps_nogrp
                      · ftactic => qst wp_s0; qsta wp_s2; qfin ((hP.val.2 hnc).1 hc)
                      · ftactic =>
                          have hle := hc; qst wp_s2
                          sym =>
                            fsteps_nogrp
                            · ftactic => qst wp_s14; qfin ((hP.val.2 hnc).2 hle 1 (fun _ => rfl)
                                (fun hn => absurd hc hn))
                            · ftactic => qfin ((hP.val.2 hnc).2 hle 0 (fun he => absurd he hc)
                                (fun _ => rfl))
                  · intro _Jnc _hJnc; sym =>
                      fsteps
                      · ftactic =>
                          have hb := hc; rename_i h0 hx hy hz ha
                          qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s12
                          have l13'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                            (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          have l23'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                            (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                          apply wp_add_vc; apply wp_load64_qc l13''
                          apply wp_add_vc; apply wp_load64_qc l23''
                          sym =>
                            fsteps_nogrp
                            · ftactic => qst wp_s1; qfin (hP.val.1 h0 hx hy hz ha hb 1
                                (fun _ => rfl) (fun hn => absurd hc hn))
                            · ftactic => qst wp_s1; qfin (hP.val.1 h0 hx hy hz ha hb (-1)
                                (fun he => absurd he hc) (fun _ => rfl))
                      · ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))⟩
                      · ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))⟩
                      · ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hc)))⟩
                      · ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inl hc))⟩
                      · ftactic => exact ⟨rfl, Or.inr (Or.inl hc)⟩
                      · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic =>
              have hk1 : p1.kind = qssiSurfCone := hk1C.elim id fun h =>
                absurd ((bv64_ofNat_eq_iff_qc hK1 (b := 4) (by decide)).mpr h) hc
              have hP : QcHoldQ _ := ⟨qcsg_cc_cone_ok h1Ok h2Ok hA hB hI1 hI2 hk1⟩
              clear h1Ok h2Ok hk1C hle hK1 hI1 hI2 hk1
              let PncC : Tup Val [] → Mem 64 → Prop := fun ⟨⟩ ml => QcHoldQ
                (m = ml ∧ (p2.kind ≠ qssiSurfCone ∨ (p2.kind = qssiSurfCone ∧
                  (let dx := BitVec.ofInt 64 p2.cx - BitVec.ofInt 64 p1.cx
                   let dy := BitVec.ofInt 64 p2.cy - BitVec.ofInt 64 p1.cy
                   let dz := BitVec.ofInt 64 p2.cz - BitVec.ofInt 64 p1.cz
                   let crx := BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.az -
                     BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ay
                   let cry := BitVec.ofInt 64 p1.az * BitVec.ofInt 64 p2.ax -
                     BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.az
                   let crz := BitVec.ofInt 64 p1.ax * BitVec.ofInt 64 p2.ay -
                     BitVec.ofInt 64 p1.ay * BitVec.ofInt 64 p2.ax
                   dx * dx + dy * dy + dz * dz ≠ 0 ∨ crx ≠ 0 ∨ cry ≠ 0 ∨ crz ≠ 0 ∨
                   BitVec.ofInt 64 p1.param1 * BitVec.ofInt 64 p2.param2 ≠
                     BitVec.ofInt 64 p2.param1 * BitVec.ofInt 64 p1.param2))))
              apply wp_join_group (ts := []) (P := PncC)
              · rintro _Jc ⟨⟩ ml ⟨⟨rfl, hnc⟩⟩; qfin (hP.val.2 hnc)
              · intro _Jc _hJc
                apply qcsg_wp_eq_vc_jnz
                · intro hk2b
                  have hk2 := (bv64_ofNat_eq_iff_qc hK2 (b := 2) (by decide)).mp hk2b
                  repeat (
                    first
                    | apply wp_add_vc | apply wp_mul_vv | apply wp_sub_vv
                    | apply wp_load64_qc l17' | apply wp_load64_qc l18'
                    | apply wp_load64_qc l19' | apply wp_load64_qc l27'
                    | apply wp_load64_qc l28' | apply wp_load64_qc l29')
                  clear l17' l18' l19' l27' l28' l29' hK2
                  dsimp only [Prod.fst]
                  apply wp_fwd_eq_vc_jnz
                  · intro J1 hJ1 h0; apply wp_fwd_eq_vc_jnz
                    · intro J2 hJ2 hx; apply wp_fwd_eq_vc_jnz
                      · intro J3 hJ3 hy; apply wp_fwd_eq_vc_jnz
                        · intro J4 hJ4 hz
                          repeat (
                            first
                            | apply wp_add_vc | apply wp_mul_vv
                            | apply wp_load64_qc l110' | apply wp_load64_qc l111'
                            | apply wp_load64_qc l210' | apply wp_load64_qc l211')
                          clear l110' l111' l210' l211'; dsimp only [Prod.fst]
                          apply qcsg_wp_eq_vv_jnz
                          · intro hlh
                            qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s12
                            have l13'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                              (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            have l23'' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                              (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            apply wp_add_vc; apply wp_load64_qc l13''
                            apply wp_add_vc; apply wp_load64_qc l23''
                            apply qcsg_wp_eq_vv_jnz
                            · intro hi; qsta wp_s1; qfin (hP.val.1 hk2 h0 hx hy hz hlh 1
                                (fun _ => rfl) (fun hn => absurd hi hn))
                            · intro hi; apply wp_neg_c; qsta wp_s1; qfin (hP.val.1 hk2 h0 hx hy
                                hz hlh (-1) (fun he => absurd he hi) (fun _ => rfl))
                          · intro hne
                            exact hJ4 () m (hJ3 () m (hJ2 () m (hJ1 () m (_hJc () m
                              ⟨⟨rfl, Or.inr ⟨hk2, Or.inr (Or.inr (Or.inr (Or.inr hne)))⟩⟩⟩))))
                        · intro hne
                          exact hJ3 () m (hJ2 () m (hJ1 () m (_hJc () m
                            ⟨⟨rfl, Or.inr ⟨hk2, Or.inr (Or.inr (Or.inr (Or.inl hne)))⟩⟩⟩)))
                      · intro hne
                        exact hJ2 () m (hJ1 () m (_hJc () m
                          ⟨⟨rfl, Or.inr ⟨hk2, Or.inr (Or.inr (Or.inl hne))⟩⟩⟩))
                    · intro hne
                      exact hJ1 () m (_hJc () m ⟨⟨rfl, Or.inr ⟨hk2, Or.inr (Or.inl hne)⟩⟩⟩)
                  · intro hne; exact _hJc () m ⟨⟨rfl, Or.inr ⟨hk2, Or.inl hne⟩⟩⟩
                · intro hnk2b
                  have hnk2 : p2.kind ≠ qssiSurfCone := fun h =>
                    hnk2b ((bv64_ofNat_eq_iff_qc hK2 (b := 2) (by decide)).mpr h)
                  exact _hJc () m ⟨⟨rfl, Or.inl hnk2⟩⟩

#assert_std3 brep_qcsg_cc_tor_cone_wp

/-- 6. FrameCalc V2.10 WP proof for `brep_qcsg_classify_ssi_pair`. -/
public theorem brep_qcsg_classify_ssi_pair_wp (Γ : Env)
    (hChk : Γ.Has "brep_qcsg_check_surf" brepQcsgCheckSurfSpec)
    (hPQ : Γ.Has "brep_qcsg_classify_plane_quadric" brepQcsgClassifyPlaneQuadricSpec)
    (hCyl : Γ.Has "brep_qcsg_cc_cyl" brepQcsgCcCylSpec)
    (hSph : Γ.Has "brep_qcsg_cc_sph" brepQcsgCcSphSpec)
    (hTC : Γ.Has "brep_qcsg_cc_tor_cone" brepQcsgCcTorConeSpec) :
    ∀ xs m Q X, brepQcsgClassifySsiPairSpec xs m Q X →
      Func.wp Γ brep_qcsg_classify_ssi_pair.body xs m Q X := by
  dsimp [brep_qcsg_classify_ssi_pair]
  rintro ⟨saPtr, sbPtr, outPtr, ⟨⟩⟩ m Q X ⟨sa, sb, R, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoA := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRoB := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  have hIdA := hRoA.1; have hKA := hRoA.2.1; have la0 := hRoA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have la1 := hRoA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIdB := hRoB.1; have hKB := hRoB.2.1; have lb0 := hRoB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lb1 := hRoB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Func.wp brep_qcsg_classify_ssi_pair_body; apply wp_call_of_spec; apply hChk
  dsimp only [vals, Arg.val, brepQcsgCheckSurfSpec]; refine ⟨sa, hRoA, fun r1 _ hIff1 => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_mut_post (fun hOk => hc (hIff1.mpr hOk.1)) hQ
    ftactic =>
      have hAOk := hIff1.mp hc; apply wp_call_of_spec; apply hChk
      dsimp only [vals, Arg.val, brepQcsgCheckSurfSpec]; refine ⟨sb, hRoB, fun r2 _ hIff2 => ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic => exact fail6_mut_post (fun hOk => hc (hIff2.mpr hOk.2)) hQ
        ftactic =>
          have hBOk := hIff2.mp hc
          have hRet : ∀ m', (QcsgSsiResultAt outPtr (qcsgClassifySsiPair sa sb) ⋆ R) m' →
              Q (1#64, ()) m' := fun m' hm' => hQ.val 1#64 m' (Or.inl rfl)
            ⟨fun _ => ⟨hAOk, hBOk⟩, fun _ => rfl⟩ (fun _ => hm') (fun h => absurd h (by decide))
          apply wp_load64_qc la0; apply wp_load64_qc lb0; apply wp_add_vc; apply wp_load64_qc la1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hk0 := (bv64_ofNat_eq_iff_qc hKA (b := 0) (by decide)).mp hc
                apply wp_call_of_spec; apply hPQ
                dsimp only [vals, Arg.val, brepQcsgClassifyPlaneQuadricSpec]
                refine ⟨sa, sb, R, hm, hR, fun rc m' _ hIff hOk _ => ?_⟩
                have h1 := hIff.mpr ⟨hAOk, hBOk, hk0⟩; subst h1; have hm' := hOk rfl
                unfold qcsgClassifySsiPair at hRet; simp only [hk0, ↓reduceIte] at hRet
                exact hRet m' hm'
            ftactic =>
              have hneA : sa.kind ≠ qssiSurfPlane := fun h =>
                hc ((bv64_ofNat_eq_iff_qc hKA (b := 0) (by decide)).mpr h)
              apply wp_load64_qc lb1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hk0 := (bv64_ofNat_eq_iff_qc hKB (b := 0) (by decide)).mp hc
                    apply wp_call_of_spec; apply hPQ
                    dsimp only [vals, Arg.val, brepQcsgClassifyPlaneQuadricSpec]
                    refine ⟨sb, sa, R, hm, fun mR h => ⟨(hR mR h).2, (hR mR h).1⟩,
                      fun rc m' _ hIff hOk _ => ?_⟩
                    have h1 := hIff.mpr ⟨hBOk, hAOk, hk0⟩; subst h1; have hm' := hOk rfl
                    obtain ⟨ok10, ok11, hm2⟩ := qcsgSsiResultAt_set_surfs _ sa.surfId sb.surfId
                      hIdA hIdB hm'
                    sym =>
                      fsteps_nogrp; ftactic =>
                        apply wp_store64_qc ok10; apply wp_add_vc; apply wp_store64_qc ok11
                        unfold qcsgClassifySsiPair at hRet
                        simp only [hneA, hk0, ↓reduceIte] at hRet; exact wp_ret_c (hRet _ hm2)
                ftactic =>
                  have hneB : sb.kind ≠ qssiSurfPlane := fun h =>
                    hc ((bv64_ofNat_eq_iff_qc hKB (b := 0) (by decide)).mpr h)
                  have hKAn := bv64_ofNat_toNat_qc hKA; have hKBn := bv64_ofNat_toNat_qc hKB
                  have hIdAn := bv64_ofNat_toNat_qc hIdA; have hIdBn := bv64_ofNat_toNat_qc hIdB
                  let Pord : Tup Val [i64, i64] → Mem 64 → Prop := fun (p1V, p2V, ()) ml =>
                    m = ml ∧ ((sa.kind ≤ sb.kind ∧ p1V = saPtr ∧ p2V = sbPtr) ∨
                      (sb.kind < sa.kind ∧ p1V = sbPtr ∧ p2V = saPtr))
                  apply wp_join_group (ts := [i64, i64]) (P := Pord)
                  · rintro _Jord ⟨p1V, p2V, ⟨⟩⟩ ml ⟨rfl, hCase⟩
                    have hEx : ∃ (q1 q2 : QcsgSurfModel), QcsgSurfOk q1 ∧ QcsgSurfOk q2 ∧
                        q1.kind ≠ qssiSurfPlane ∧ q1.kind ≤ q2.kind ∧
                        (∀ mR, R mR → QcsgSurfRoAt p1V q1 mR ∧ QcsgSurfRoAt p2V q2 mR) ∧
                        qcsgClassifySsiPair sa sb =
                          qcsgClassifyCurvedPair q1 q2 sa.surfId sb.surfId := by
                      rcases hCase with ⟨hAB, rfl, rfl⟩ | ⟨hBA, rfl, rfl⟩
                      · exact ⟨sa, sb, hAOk, hBOk, hneA, hAB, hR, by
                          unfold qcsgClassifySsiPair; simp only [hneA, hneB, hAB, ↓reduceIte]⟩
                      · exact ⟨sb, sa, hBOk, hAOk, hneB, by omega,
                          fun mR h => ⟨(hR mR h).2, (hR mR h).1⟩, by
                          unfold qcsgClassifySsiPair
                          simp only [hneA, hneB, show ¬ sa.kind ≤ sb.kind by omega, ↓reduceIte]⟩
                    obtain ⟨q1, q2, hq1, hq2, hq1n0, hqle, hRq, hResEq⟩ := hEx
                    have hRq1 := qcsgSurfRoAt_frame hm (fun mR h => (hRq mR h).1)
                    have hqk1 := hRq1.2.1; have lq1 := hRq1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                    apply wp_add_vc; apply wp_load64_qc lq1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk1 := (bv64_ofNat_eq_iff_qc hqk1 (b := 1) (by decide)).mp hc
                          apply wp_call_of_spec; apply hCyl
                          dsimp only [vals, Arg.val, brepQcsgCcCylSpec]
                          refine ⟨q1, q2, R, hq1, hq2, hk1, hqle, hm, hRq, fun m' hm' => ?_⟩
                          rw [hIdAn, hIdBn, ← hResEq] at hm'; exact hRet m' hm'
                      · ftactic =>
                          have hk3 := (bv64_ofNat_eq_iff_qc hqk1 (b := 3) (by decide)).mp hc
                          apply wp_call_of_spec; apply hSph
                          dsimp only [vals, Arg.val, brepQcsgCcSphSpec]
                          refine ⟨q1, q2, R, hq1, hq2, hk3, hqle, hm, hRq, fun m' hm' => ?_⟩
                          rw [hIdAn, hIdBn, ← hResEq] at hm'; exact hRet m' hm'
                      · ftactic =>
                          have hn3 := hc; rename_i hn1
                          have hk24 : q1.kind = qssiSurfCone ∨ q1.kind = qssiSurfTorus := by
                            have h1 := hq1.1
                            have n1 : q1.kind ≠ 1 := fun h =>
                              hn1 ((bv64_ofNat_eq_iff_qc hqk1 (b := 1) (by decide)).mpr h)
                            have n3 : q1.kind ≠ 3 := fun h =>
                              hn3 ((bv64_ofNat_eq_iff_qc hqk1 (b := 3) (by decide)).mpr h)
                            unfold qssiSurfPlane qssiSurfCone qssiSurfTorus at *; omega
                          apply wp_call_of_spec; apply hTC
                          dsimp only [vals, Arg.val, brepQcsgCcTorConeSpec]
                          refine ⟨q1, q2, R, hq1, hq2, hk24, hqle, hm, hRq, fun m' hm' => ?_⟩
                          rw [hIdAn, hIdBn, ← hResEq] at hm'; exact hRet m' hm'
                  · intro _Jord _hJord
                    apply wp_add_vc; apply wp_load64_qc la1; apply wp_add_vc; apply wp_load64_qc lb1
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact ⟨rfl, Or.inr ⟨by omega, rfl, rfl⟩⟩
                      · ftactic => exact ⟨rfl, Or.inl ⟨by omega, rfl, rfl⟩⟩

#assert_std3 brep_qcsg_classify_ssi_pair_wp

/-- 7. FrameCalc V2.10 WP proof for `brep_qcsg_sector_jet_cmp`. -/
public theorem brep_qcsg_sector_jet_cmp_wp (Γ : Env) :
    ∀ xs m Q X, brepQcsgSectorJetCmpSpec xs m Q X →
      Func.wp Γ brep_qcsg_sector_jet_cmp.body xs m Q X := by
  dsimp [brep_qcsg_sector_jet_cmp]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hA with ⟨_, _, _, _, _, hAxR, hAyR, hKaR, _, _, _, _, _, la5, la6, la7⟩
  rcases hB with ⟨_, _, _, _, _, hBxR, hByR, hKbR, _, _, _, _, _, lb5, lb6, lb7⟩
  unfold Func.wp brep_qcsg_sector_jet_cmp_body; dsimp only [Prod.fst, Prod.snd]
  repeat (
    first
    | apply wp_add_vc | apply wp_load64_qc la5 | apply wp_load64_qc la6 | apply wp_load64_qc la7
    | apply wp_load64_qc lb5 | apply wp_load64_qc lb6 | apply wp_load64_qc lb7)
  clear la5 la6 la7 lb5 lb6 lb7
  sym =>
    fsteps_nogrp
    · ftactic => exact fail2_eval_post (fun h => bv64_sec_fail_qc hAxR hc h.1.1) hQ
    · ftactic => exact fail2_eval_post (fun h => bv64_sec_fail_qc hAyR hc h.1.2.1) hQ
    · ftactic => exact fail2_eval_post (fun h => bv64_sec_fail_qc hKaR hc h.1.2.2.1) hQ
    · ftactic =>
        obtain ⟨hx0, hy0⟩ := (bv64_or_eq_zero_iff_qc _ _).mp hc
        exact fail2_eval_post (fun h => h.1.2.2.2.elim
          (· ((bv64_ofInt_eq_zero_iff_qc hAxR).mp hx0))
          (· ((bv64_ofInt_eq_zero_iff_qc hAyR).mp hy0))) hQ
    · ftactic => exact fail2_eval_post (fun h => bv64_sec_fail_qc hBxR hc h.2.1) hQ
    · ftactic => exact fail2_eval_post (fun h => bv64_sec_fail_qc hByR hc h.2.2.1) hQ
    · ftactic => exact fail2_eval_post (fun h => bv64_sec_fail_qc hKbR hc h.2.2.2.1) hQ
    · ftactic =>
        obtain ⟨hx0, hy0⟩ := (bv64_or_eq_zero_iff_qc _ _).mp hc
        exact fail2_eval_post (fun h => h.2.2.2.2.elim
          (· ((bv64_ofInt_eq_zero_iff_qc hBxR).mp hx0))
          (· ((bv64_ofInt_eq_zero_iff_qc hByR).mp hy0))) hQ
    ftactic =>
      have hbNz := hc; rename_i hAxB hAyB hKaB haNz hBxB hByB hKbB
      have mkV : ∀ {s : QcsgSectorModel}, qcsgInI64Range s.tx → qcsgInI64Range s.ty →
          qcsgInI64Range s.kappa →
          ¬ (2097152#64 : BitVec 64).toNat <
            ((BitVec.ofInt 64 s.tx).toNat + (1048576#64 : BitVec 64).toNat) % 2 ^ 64 →
          ¬ (2097152#64 : BitVec 64).toNat <
            ((BitVec.ofInt 64 s.ty).toNat + (1048576#64 : BitVec 64).toNat) % 2 ^ 64 →
          ¬ (2097152#64 : BitVec 64).toNat <
            ((BitVec.ofInt 64 s.kappa).toNat + (1048576#64 : BitVec 64).toNat) % 2 ^ 64 →
          ¬ (BitVec.ofInt 64 s.tx ||| BitVec.ofInt 64 s.ty) = 0#64 → qcsgSectorJetValid s :=
        fun hxr hyr hkr hxb hyb hkb hnz => ⟨bv64_sec_ok_qc hxr hxb, bv64_sec_ok_qc hyr hyb,
          bv64_sec_ok_qc hkr hkb, Classical.byContradiction fun h => hnz <|
            (bv64_or_eq_zero_iff_qc _ _).mpr ⟨(bv64_ofInt_eq_zero_iff_qc hxr).mpr
              (Classical.byContradiction (h ∘ Or.inl)),
              (bv64_ofInt_eq_zero_iff_qc hyr).mpr (Classical.byContradiction (h ∘ Or.inr))⟩⟩
      have hV1 := mkV hAxR hAyR hKaR hAxB hAyB hKaB haNz
      have hV2 := mkV hBxR hByR hKbR hBxB hByB hKbB hbNz
      have hCrR := qcsg_sectorJet_cross_in_i64 hV1 hV2
      have hRet : ∀ (v : Int), (v = -1 ∨ v = 0 ∨ v = 1) → qcsgSectorJetCmp a b = v →
          Q (BitVec.ofInt 64 v, ()) m := fun v hv heq => by
        rw [← heq]
        have hM : (BitVec.ofInt 64 (qcsgSectorJetCmp a b) = BitVec.ofInt 64 (-1) ∨
            BitVec.ofInt 64 (qcsgSectorJetCmp a b) = 0#64 ∨
            BitVec.ofInt 64 (qcsgSectorJetCmp a b) = 1#64 ∨
            BitVec.ofInt 64 (qcsgSectorJetCmp a b) = 2#64) ∧
            BitVec.ofInt 64 (qcsgSectorJetCmp a b) ≠ 2#64 := by
          rw [heq]; rcases hv with rfl | rfl | rfl <;> decide
        exact hQ.val _ hM.1 ⟨fun _ => ⟨hV1, hV2⟩, fun _ => hM.2⟩ (fun _ => rfl)
      apply wp_join_group (ts := [i64]) (P := fun (haV, ()) ml =>
        m = ml ∧ haV = BitVec.ofNat 64 (qssiHalfPlane a.tx a.ty))
      · rintro _Jha ⟨haV, ⟨⟩⟩ ml ⟨rfl, rfl⟩
        apply wp_join_group (ts := [i64]) (P := fun (hbV, ()) m2 =>
          m = m2 ∧ hbV = BitVec.ofNat 64 (qssiHalfPlane b.tx b.ty))
        · rintro _Jhb ⟨hbV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          have hHaLt : qssiHalfPlane a.tx a.ty < 2 ^ 64 := by unfold qssiHalfPlane; split <;> decide
          have hHbLt : qssiHalfPlane b.tx b.ty < 2 ^ 64 := by unfold qssiHalfPlane; split <;> decide
          have _ := bv64_ofNat_toNat_qc hHaLt; have _ := bv64_ofNat_toNat_qc hHbLt
          sym =>
            fsteps_nogrp
            · ftactic => exact hRet (-1) (Or.inl rfl) (by
                unfold qcsgSectorJetCmp; rw [ite_eq_left (by omega), ite_eq_left (by omega)])
            · ftactic =>
                rename_i hneB; have hne : qssiHalfPlane a.tx a.ty ≠ qssiHalfPlane b.tx b.ty :=
                  fun h => hneB ((bv64_ofNat_eq_iff_qc hHaLt hHbLt).mpr h)
                exact hRet 1 (Or.inr (Or.inr rfl)) (by
                  unfold qcsgSectorJetCmp; rw [ite_eq_left hne, ite_eq_right (by omega)])
            · ftactic =>
                have hpos := hc; rename_i hheqB
                have hheq := (bv64_ofNat_eq_iff_qc hHaLt hHbLt).mp hheqB
                simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc,
                  bv64_0_slt_ofInt_true_qc hCrR] at hpos
                exact hRet (-1) (Or.inl rfl) (by
                  unfold qcsgSectorJetCmp; rw [ite_eq_right (by omega), ite_eq_left hpos])
            · ftactic =>
                have hneg := hc; rename_i hheqB hnp
                have hheq := (bv64_ofNat_eq_iff_qc hHaLt hHbLt).mp hheqB
                simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_0_slt_ofInt_false_qc hCrR,
                  bv64_ofInt_slt_0_true_qc hCrR] at hnp hneg
                exact hRet 1 (Or.inr (Or.inr rfl)) (by
                  unfold qcsgSectorJetCmp
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hneg])
            · ftactic =>
                have hkl := hc; rename_i hheqB hnp hnn
                have hheq := (bv64_ofNat_eq_iff_qc hHaLt hHbLt).mp hheqB
                simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_0_slt_ofInt_false_qc hCrR,
                  bv64_ofInt_slt_0_false_qc hCrR] at hnp hnn
                have hk := (bv64_ofInt_slt_true_iff_qc hKaR hKbR).mp hkl
                exact hRet (-1) (Or.inl rfl) (by
                  unfold qcsgSectorJetCmp
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_left hk])
            · ftactic =>
                have hkg := hc; rename_i hheqB hnp hnn hknl
                have hheq := (bv64_ofNat_eq_iff_qc hHaLt hHbLt).mp hheqB
                simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_0_slt_ofInt_false_qc hCrR,
                  bv64_ofInt_slt_0_false_qc hCrR] at hnp hnn
                have _ := (bv64_ofInt_slt_false_iff_qc hKaR hKbR).mp hknl
                have h2 := (bv64_ofInt_slt_true_iff_qc hKbR hKaR).mp hkg
                exact hRet 1 (Or.inr (Or.inr rfl)) (by
                  unfold qcsgSectorJetCmp
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_left h2])
            · ftactic =>
                have hkng := hc; rename_i hheqB hnp hnn hknl
                have hheq := (bv64_ofNat_eq_iff_qc hHaLt hHbLt).mp hheqB
                simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_0_slt_ofInt_false_qc hCrR,
                  bv64_ofInt_slt_0_false_qc hCrR] at hnp hnn
                have _ := (bv64_ofInt_slt_false_iff_qc hKaR hKbR).mp hknl
                have _ := (bv64_ofInt_slt_false_iff_qc hKbR hKaR).mp hkng
                exact hRet 0 (Or.inr (Or.inl rfl)) (by
                  unfold qcsgSectorJetCmp
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega)])
        · intro _Jhb _hJhb; sym =>
            fsteps_nogrp
            · ftactic =>
                have hgt := (bv64_0_slt_ofInt_true_qc hByR).mp hc
                exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_left (Or.inl hgt)]; rfl⟩
            · ftactic =>
                have hgt := (bv64_0_slt_ofInt_true_qc hBxR).mp hc; rename_i _ hy0
                have hy := (bv64_ofInt_eq_0_iff_qc hByR).mp hy0
                exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_left (Or.inr ⟨hy, hgt⟩)]; rfl⟩
            · ftactic =>
                have hxle := (bv64_0_slt_ofInt_false_qc hBxR).mp hc; rename_i hyle _
                have hyle' := (bv64_0_slt_ofInt_false_qc hByR).mp hyle
                exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_right (by omega)]; rfl⟩
            · ftactic =>
                have hyn0 := hc; rename_i hyle
                have hyle' := (bv64_0_slt_ofInt_false_qc hByR).mp hyle
                have hyn : b.ty ≠ 0 := fun h => hyn0 ((bv64_ofInt_eq_0_iff_qc hByR).mpr h)
                exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_right (by omega)]; rfl⟩
      · intro _Jha _hJha; sym =>
          fsteps_nogrp
          · ftactic =>
              have hgt := (bv64_0_slt_ofInt_true_qc hAyR).mp hc
              exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_left (Or.inl hgt)]; rfl⟩
          · ftactic =>
              have hgt := (bv64_0_slt_ofInt_true_qc hAxR).mp hc; rename_i _ hy0
              have hy := (bv64_ofInt_eq_0_iff_qc hAyR).mp hy0
              exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_left (Or.inr ⟨hy, hgt⟩)]; rfl⟩
          · ftactic =>
              have hxle := (bv64_0_slt_ofInt_false_qc hAxR).mp hc; rename_i hyle _
              have hyle' := (bv64_0_slt_ofInt_false_qc hAyR).mp hyle
              exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_right (by omega)]; rfl⟩
          · ftactic =>
              have hyn0 := hc; rename_i hyle
              have hyle' := (bv64_0_slt_ofInt_false_qc hAyR).mp hyle
              have hyn : a.ty ≠ 0 := fun h => hyn0 ((bv64_ofInt_eq_0_iff_qc hAyR).mpr h)
              exact ⟨rfl, by unfold qssiHalfPlane; rw [ite_eq_right (by omega)]; rfl⟩

#assert_std3 brep_qcsg_sector_jet_cmp_wp

/-! ## 3. Polymorphic Owned-Array & Read-Only Separation Helpers -/

@[expose] public def QcsgGenArrAt {α : Type} (E : BitVec 64 → α → Mem 64 → Prop) (st : BitVec 64)
    (base : BitVec 64) : List α → Mem 64 → Prop
  | [] => emp
  | x :: xs => E base x ⋆ QcsgGenArrAt E st (base + st) xs

public theorem qcsg_genArrAt_append {α : Type} {E : BitVec 64 → α → Mem 64 → Prop} {st base :
  BitVec 64}
    (xs ys : List α) :
    QcsgGenArrAt E st base (xs ++ ys) = (QcsgGenArrAt E st base xs ⋆
      QcsgGenArrAt E st (base + BitVec.ofNat 64 (st.toNat * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    funext m; simp only [List.nil_append, QcsgGenArrAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m; simp only [List.cons_append, QcsgGenArrAt, List.length_cons]; rw [ih (base :=
      base + st)]
    have hA : base + st + BitVec.ofNat 64 (st.toNat * xs.length) =
        base + BitVec.ofNat 64 (st.toNat * (xs.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
    rw [hA]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem qcsg_genArrAt_split {α : Type} {E : BitVec 64 → α → Mem 64 → Prop} {st base :
  BitVec 64}
    {xs : List α} {i : Nat} (hi : i < xs.length) :
    QcsgGenArrAt E st base xs = (QcsgGenArrAt E st base (xs.take i) ⋆
      E (base + BitVec.ofNat 64 (st.toNat * i)) (xs[i]'hi) ⋆
      QcsgGenArrAt E st (base + BitVec.ofNat 64 (st.toNat * (i + 1))) (xs.drop (i + 1))) := by
  have hS : xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
    have h1 := List.take_append_drop i xs
    rw [List.drop_eq_getElem_cons hi] at h1
    simp only [List.append_assoc, List.cons_append, List.nil_append]; exact h1.symm
  calc QcsgGenArrAt E st base xs
      = QcsgGenArrAt E st base (xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1)) := by rw [← hS]
    _ = _ := by
      rw [qcsg_genArrAt_append, qcsg_genArrAt_append]; simp only [List.length_take_of_le
        (Nat.le_of_lt hi),
        List.length_append, List.length_cons, List.length_nil, QcsgGenArrAt, sep_emp]

public theorem qcsg_genArrAt_split_adj {α : Type} {E : BitVec 64 → α → Mem 64 → Prop}
    {st base : BitVec 64} {xs : List α} {i : Nat} (hi : i + 1 < xs.length) :
    QcsgGenArrAt E st base xs =
      (QcsgGenArrAt E st base (xs.take i) ⋆
        E (base + BitVec.ofNat 64 (st.toNat * i)) (xs[i]'(by omega)) ⋆
        E (base + BitVec.ofNat 64 (st.toNat * (i + 1))) (xs[i + 1]'hi) ⋆
        QcsgGenArrAt E st (base + BitVec.ofNat 64 (st.toNat * (i + 2))) (xs.drop (i + 2))) := by
  have hS : xs = xs.take i ++ [xs[i]'(by omega), xs[i + 1]'hi] ++ xs.drop (i + 2) := by
    have h1 := List.take_append_drop i xs
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi] at h1
    simp only [List.append_assoc, List.cons_append, List.nil_append]; exact h1.symm
  have hA : base + BitVec.ofNat 64 (st.toNat * i) + st =
      base + BitVec.ofNat 64 (st.toNat * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  calc QcsgGenArrAt E st base xs
      = QcsgGenArrAt E st base (xs.take i ++ [xs[i]'(by omega), xs[i + 1]'hi] ++ xs.drop (i +
        2)) := by
        rw [← hS]
    _ = _ := by
      rw [qcsg_genArrAt_append, qcsg_genArrAt_append]
      simp only [List.length_take_of_le (by omega : i ≤ xs.length), List.length_append,
        List.length_cons, List.length_nil, QcsgGenArrAt, sep_emp, hA]
      funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem qcsgSectorArrayAt_eq_gen (p : BitVec 64) (xs : List QcsgSectorModel) :
    QcsgSectorArrayAt p xs = QcsgGenArrAt QcsgSectorAt 64#64 p xs := by
  induction xs generalizing p with
  | nil => rfl | cons _ _ ih => simp [QcsgSectorArrayAt, QcsgGenArrAt, ih]
public theorem qcsgCellArrayAt_eq_gen (p : BitVec 64) (xs : List QcsgCellModel) :
    QcsgCellArrayAt p xs = QcsgGenArrAt QcsgCellAt 64#64 p xs := by
  induction xs generalizing p with
  | nil => rfl | cons _ _ ih => simp [QcsgCellArrayAt, QcsgGenArrAt, ih]
public theorem qcsgFacePatchArrayAt_eq_gen (p : BitVec 64) (xs : List QcsgFacePatchModel) :
    QcsgFacePatchArrayAt p xs = QcsgGenArrAt QcsgFacePatchAt 64#64 p xs := by
  induction xs generalizing p with
  | nil => rfl | cons _ _ ih => simp [QcsgFacePatchArrayAt, QcsgGenArrAt, ih]
public theorem qcsgOutFaceArrayAt_eq_gen (p : BitVec 64) (xs : List QcsgOutFaceModel) :
    QcsgOutFaceArrayAt p xs = QcsgGenArrAt QcsgOutFaceAt 64#64 p xs := by
  induction xs generalizing p with
  | nil => rfl | cons _ _ ih => simp [QcsgOutFaceArrayAt, QcsgGenArrAt, ih]
public theorem qcsgTwinPairArrayAt_eq_gen (p : BitVec 64) (xs : List QcsgTwinPairModel) :
    QcsgTwinPairArrayAt p xs = QcsgGenArrAt QcsgTwinPairAt 32#64 p xs := by
  induction xs generalizing p with
  | nil => rfl | cons _ _ ih => simp [QcsgTwinPairArrayAt, QcsgGenArrAt, ih]

public theorem qcsg_array64_8_loads {p : BitVec 64} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) m) :
    loadVal m i64 p = some w0 ∧ loadVal m i64 (p + 8#64) = some w1 ∧
    loadVal m i64 (p + 16#64) = some w2 ∧ loadVal m i64 (p + 24#64) = some w3 ∧
    loadVal m i64 (p + 32#64) = some w4 ∧ loadVal m i64 (p + 40#64) = some w5 ∧
    loadVal m i64 (p + 48#64) = some w6 ∧ loadVal m i64 (p + 56#64) = some w7 := by
  have l0 := loadVal_array64 (i := 0) (by simp) hm; simp only [Nat.mul_zero, BitVec.add_zero] at l0
  exact ⟨l0, loadVal_array64 (i := 1) (by simp) hm, loadVal_array64 (i := 2) (by simp) hm,
    loadVal_array64 (i := 3) (by simp) hm, loadVal_array64 (i := 4) (by simp) hm,
    loadVal_array64 (i := 5) (by simp) hm, loadVal_array64 (i := 6) (by simp) hm,
    loadVal_array64 (i := 7) (by simp) hm⟩

public theorem qcsgSectorAt_to_ro {p : BitVec 64} {s : QcsgSectorModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (QcsgSectorAt p s ⋆ R) m) : QcsgSectorRoAt p s m := by
  obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, b6, b7, harr⟩, hmb⟩ := sep_iff.mp hm
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, qcsg_array64_8_loads (sep_iff.mpr ⟨ma, mb, hu, hdj,
    harr, hmb⟩)⟩

public theorem qcsgCellAt_to_ro {p : BitVec 64} {c : QcsgCellModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (QcsgCellAt p c ⋆ R) m) : QcsgCellRoAt p c m := by
  obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, b6, b7, harr⟩, hmb⟩ := sep_iff.mp hm
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, qcsg_array64_8_loads (sep_iff.mpr ⟨ma, mb, hu, hdj,
    harr, hmb⟩)⟩

public theorem qcsgFacePatchAt_to_ro {p : BitVec 64} {f : QcsgFacePatchModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (QcsgFacePatchAt p f ⋆ R) m) : QcsgFacePatchRoAt p f m := by
  obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, b6, b7, harr⟩, hmb⟩ := sep_iff.mp hm
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, qcsg_array64_8_loads (sep_iff.mpr ⟨ma, mb, hu, hdj,
    harr, hmb⟩)⟩

private theorem array64_store8 {p v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64} {ws : List (BitVec 64)}
    (hlen : ws.length = 8) {R : Mem 64 → Prop} {m : Mem 64} (hm : (array64 p ws ⋆ R) m) :
    let m1 := storeMem m i64 p v0; let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2; let m4 := storeMem m3 i64 (p + 24#64) v3
    let m5 := storeMem m4 i64 (p + 32#64) v4; let m6 := storeMem m5 i64 (p + 40#64) v5
    let m7 := storeMem m6 i64 (p + 48#64) v6; let m8 := storeMem m7 i64 (p + 56#64) v7
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (array64 p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m8 := by
  match ws, hlen, hm with
  | [_, _, _, _, _, _, _, _], _, hm =>
    obtain ⟨ok0, hm1⟩ := store_array64 (i := 0) v0 (by simp) hm
    simp only [Nat.mul_zero, BitVec.add_zero] at ok0 hm1
    obtain ⟨ok1, hm2⟩ := store_array64 (i := 1) v1 (by simp) hm1
    obtain ⟨ok2, hm3⟩ := store_array64 (i := 2) v2 (by simp) hm2
    obtain ⟨ok3, hm4⟩ := store_array64 (i := 3) v3 (by simp) hm3
    obtain ⟨ok4, hm5⟩ := store_array64 (i := 4) v4 (by simp) hm4
    obtain ⟨ok5, hm6⟩ := store_array64 (i := 5) v5 (by simp) hm5
    obtain ⟨ok6, hm7⟩ := store_array64 (i := 6) v6 (by simp) hm6
    obtain ⟨ok7, hm8⟩ := store_array64 (i := 7) v7 (by simp) hm7
    exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩

private theorem qcsgSectorAt_store8 {p : BitVec 64} {s1 s2 : QcsgSectorModel} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (QcsgSectorAt p s1 ⋆ R) m)
    (b0 : s2.branchId < 2 ^ 64) (b1 : s2.faceId < 2 ^ 64) (b2 : s2.cellCw < 2 ^ 64)
    (b3 : s2.cellCcw < 2 ^ 64) (b4 : s2.orientBit < 2 ^ 64) (b5 : qcsgInI64Range s2.tx)
    (b6 : qcsgInI64Range s2.ty) (b7 : qcsgInI64Range s2.kappa) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 s2.branchId)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 s2.faceId)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 s2.cellCw)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 s2.cellCcw)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 s2.orientBit)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofInt 64 s2.tx)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 s2.ty)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofInt 64 s2.kappa)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ (QcsgSectorAt p s2 ⋆ R) m8 := by
  obtain ⟨ma, mb, hu, hdj, ⟨_, _, _, _, _, _, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ := array64_store8
    (v0 := BitVec.ofNat 64 s2.branchId) (v1 := BitVec.ofNat 64 s2.faceId)
    (v2 := BitVec.ofNat 64 s2.cellCw) (v3 := BitVec.ofNat 64 s2.cellCcw)
    (v4 := BitVec.ofNat 64 s2.orientBit) (v5 := BitVec.ofInt 64 s2.tx)
    (v6 := BitVec.ofInt 64 s2.ty) (v7 := BitVec.ofInt 64 s2.kappa)
    rfl (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm8
  exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7,
    sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨b0, b1, b2, b3, b4, b5, b6, b7, hA'⟩, hB'⟩⟩

public theorem qcsgCellAt_store_kept {p : BitVec 64} {c : QcsgCellModel} {kp : Nat}
    (hkp : kp < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64} (hm : (QcsgCellAt p c ⋆ R) m) :
    storeOk m i64 (p + 24#64) ∧
    (QcsgCellAt p { c with kept := kp } ⋆ R) (storeMem m i64 (p + 24#64) (BitVec.ofNat 64 kp)) := by
  obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, _, b4, b5, b6, b7, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨ok, hm'⟩ := store_array64 (i := 3) (BitVec.ofNat 64 kp) (by simp)
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm'
  exact ⟨ok, sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨b0, b1, b2, hkp, b4, b5, b6, b7, hA'⟩, hB'⟩⟩

public theorem qcsgFacePatchAt_store_bnd {p : BitVec 64} {f : QcsgFacePatchModel}
    {ob : Nat} {ori : Int} (hob : ob < 2 ^ 64) (hori : qcsgInI64Range ori)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (QcsgFacePatchAt p f ⋆ R) m) :
    let m1 := storeMem m i64 (p + 48#64) (BitVec.ofNat 64 ob)
    let m2 := storeMem m1 i64 (p + 56#64) (BitVec.ofInt 64 ori)
    storeOk m i64 (p + 48#64) ∧ storeOk m1 i64 (p + 56#64) ∧
    (QcsgFacePatchAt p { f with onBoundary := ob, outOrient := ori } ⋆ R) m2 := by
  obtain ⟨ma, mb, hu, hdj, ⟨b0, b1, b2, b3, b4, b5, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨ok6, hm1⟩ := store_array64 (i := 6) (BitVec.ofNat 64 ob) (by simp)
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  obtain ⟨ok7, hm2⟩ := store_array64 (i := 7) (BitVec.ofInt 64 ori) (by simp) hm1
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm2
  exact ⟨ok6, ok7, sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨b0, b1, b2, b3, b4, b5, hob, hori, hA'⟩, hB'⟩⟩

private theorem qcsgOutFaceSlot_store {p : BitVec 64} (f : QcsgOutFaceModel)
    (b0 : f.outIdx < 2 ^ 64) (b1 : f.srcFaceId < 2 ^ 64) (b2 : f.surfId < 2 ^ 64)
    (b3 : f.origShell < 2 ^ 64) (b4 : f.cellIn < 2 ^ 64) (b5 : f.cellOut < 2 ^ 64)
    (b6 : qcsgInI64Range f.orient) (b7 : f.uvLoopId < 2 ^ 64)
    {n : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hm : (QcsgOutFaceSlots p (n + 1) ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 f.outIdx)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 f.srcFaceId)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 f.surfId)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 f.origShell)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 f.cellIn)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 f.cellOut)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 f.orient)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 f.uvLoopId)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (QcsgOutFaceAt p f ⋆ QcsgOutFaceSlots (p + 64#64) n ⋆ R) m8 := by
  simp only [QcsgOutFaceSlots] at hm
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ :=
    sep_iff.mp (fperm% hm : ((fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m) ⋆
      (QcsgOutFaceSlots (p + 64#64) n ⋆ R)) m)
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ := array64_store8
    (v0 := BitVec.ofNat 64 f.outIdx) (v1 := BitVec.ofNat 64 f.srcFaceId)
    (v2 := BitVec.ofNat 64 f.surfId) (v3 := BitVec.ofNat 64 f.origShell)
    (v4 := BitVec.ofNat 64 f.cellIn) (v5 := BitVec.ofNat 64 f.cellOut)
    (v6 := BitVec.ofInt 64 f.orient) (v7 := BitVec.ofNat 64 f.uvLoopId) hlen
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm8
  have hRes : (QcsgOutFaceAt p f ⋆ (QcsgOutFaceSlots (p + 64#64) n ⋆ R)) _ :=
    sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨b0, b1, b2, b3, b4, b5, b6, b7, hA'⟩, hB'⟩
  exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, fperm% hRes⟩

public theorem qcsgSectorAt_swap2 {pA pB : BitVec 64} {sA sB : QcsgSectorModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QcsgSectorAt pA sA ⋆ QcsgSectorAt pB sB ⋆ R) m) :
    let m1 := storeMem m i64 pA (BitVec.ofNat 64 sB.branchId)
    let m2 := storeMem m1 i64 (pA + 8#64) (BitVec.ofNat 64 sB.faceId)
    let m3 := storeMem m2 i64 (pA + 16#64) (BitVec.ofNat 64 sB.cellCw)
    let m4 := storeMem m3 i64 (pA + 24#64) (BitVec.ofNat 64 sB.cellCcw)
    let m5 := storeMem m4 i64 (pA + 32#64) (BitVec.ofNat 64 sB.orientBit)
    let m6 := storeMem m5 i64 (pA + 40#64) (BitVec.ofInt 64 sB.tx)
    let m7 := storeMem m6 i64 (pA + 48#64) (BitVec.ofInt 64 sB.ty)
    let m8 := storeMem m7 i64 (pA + 56#64) (BitVec.ofInt 64 sB.kappa)
    let m9 := storeMem m8 i64 pB (BitVec.ofNat 64 sA.branchId)
    let m10 := storeMem m9 i64 (pB + 8#64) (BitVec.ofNat 64 sA.faceId)
    let m11 := storeMem m10 i64 (pB + 16#64) (BitVec.ofNat 64 sA.cellCw)
    let m12 := storeMem m11 i64 (pB + 24#64) (BitVec.ofNat 64 sA.cellCcw)
    let m13 := storeMem m12 i64 (pB + 32#64) (BitVec.ofNat 64 sA.orientBit)
    let m14 := storeMem m13 i64 (pB + 40#64) (BitVec.ofInt 64 sA.tx)
    let m15 := storeMem m14 i64 (pB + 48#64) (BitVec.ofInt 64 sA.ty)
    let m16 := storeMem m15 i64 (pB + 56#64) (BitVec.ofInt 64 sA.kappa)
    loadVal m i64 pA = some (BitVec.ofNat 64 sA.branchId) ∧
    loadVal m i64 (pA + 8#64) = some (BitVec.ofNat 64 sA.faceId) ∧
    loadVal m i64 (pA + 16#64) = some (BitVec.ofNat 64 sA.cellCw) ∧
    loadVal m i64 (pA + 24#64) = some (BitVec.ofNat 64 sA.cellCcw) ∧
    loadVal m i64 (pA + 32#64) = some (BitVec.ofNat 64 sA.orientBit) ∧
    loadVal m i64 (pA + 40#64) = some (BitVec.ofInt 64 sA.tx) ∧
    loadVal m i64 (pA + 48#64) = some (BitVec.ofInt 64 sA.ty) ∧
    loadVal m i64 (pA + 56#64) = some (BitVec.ofInt 64 sA.kappa) ∧
    loadVal m i64 pB = some (BitVec.ofNat 64 sB.branchId) ∧ storeOk m i64 pA ∧
    loadVal m1 i64 (pB + 8#64) = some (BitVec.ofNat 64 sB.faceId) ∧ storeOk m1 i64 (pA + 8#64) ∧
    loadVal m2 i64 (pB + 16#64) = some (BitVec.ofNat 64 sB.cellCw) ∧ storeOk m2 i64 (pA + 16#64) ∧
    loadVal m3 i64 (pB + 24#64) = some (BitVec.ofNat 64 sB.cellCcw) ∧ storeOk m3 i64 (pA + 24#64) ∧
    loadVal m4 i64 (pB + 32#64) = some (BitVec.ofNat 64 sB.orientBit) ∧
    storeOk m4 i64 (pA + 32#64) ∧
    loadVal m5 i64 (pB + 40#64) = some (BitVec.ofInt 64 sB.tx) ∧ storeOk m5 i64 (pA + 40#64) ∧
    loadVal m6 i64 (pB + 48#64) = some (BitVec.ofInt 64 sB.ty) ∧ storeOk m6 i64 (pA + 48#64) ∧
    loadVal m7 i64 (pB + 56#64) = some (BitVec.ofInt 64 sB.kappa) ∧ storeOk m7 i64 (pA + 56#64) ∧
    storeOk m8 i64 pB ∧ storeOk m9 i64 (pB + 8#64) ∧ storeOk m10 i64 (pB + 16#64) ∧
    storeOk m11 i64 (pB + 24#64) ∧ storeOk m12 i64 (pB + 32#64) ∧ storeOk m13 i64 (pB + 40#64) ∧
    storeOk m14 i64 (pB + 48#64) ∧ storeOk m15 i64 (pB + 56#64) ∧
    (QcsgSectorAt pA sB ⋆ QcsgSectorAt pB sA ⋆ R) m16 := by
  have hmA : (QcsgSectorAt pA sA ⋆ (QcsgSectorAt pB sB ⋆ R)) m := fperm% hm
  have hmB : (QcsgSectorAt pB sB ⋆ (QcsgSectorAt pA sA ⋆ R)) m := fperm% hm
  have hRoA := qcsgSectorAt_to_ro hmA
  rcases hRoA with ⟨ba0, ba1, ba2, ba3, ba4, ba5, ba6, ba7, lp0, lp1, lp2, lp3, lp4, lp5, lp6, lp7⟩
  have hRoB0 := qcsgSectorAt_to_ro hmB
  rcases hRoB0 with ⟨bb0, bb1, bb2, bb3, bb4, bb5, bb6, bb7, lc0, _, _, _, _, _, _, _⟩
  obtain ⟨ma, mb, hu, hdj, ⟨_, _, _, _, _, _, _, _, ha⟩, hmb⟩ := sep_iff.mp hmA
  have h0 : (array64 pA _ ⋆ (QcsgSectorAt pB sB ⋆ R)) m := sep_iff.mpr ⟨ma, mb, hu, hdj, ha, hmb⟩
  obtain ⟨sp0, hm1⟩ := store_array64 (i := 0) (BitVec.ofNat 64 sB.branchId) (by simp) h0
  simp only [Nat.mul_zero, BitVec.add_zero] at sp0 hm1
  have lc1 := (qcsgSectorAt_to_ro (fperm% hm1 : (QcsgSectorAt pB sB ⋆ _) _)).2.2.2.2.2.2.2.2.2.1
  obtain ⟨sp1, hm2⟩ := store_array64 (i := 1) (BitVec.ofNat 64 sB.faceId) (by simp) hm1
  have lc2 := (qcsgSectorAt_to_ro (fperm% hm2 : (QcsgSectorAt pB sB ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sp2, hm3⟩ := store_array64 (i := 2) (BitVec.ofNat 64 sB.cellCw) (by simp) hm2
  have lc3 := (qcsgSectorAt_to_ro (fperm% hm3 : (QcsgSectorAt pB sB ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sp3, hm4⟩ := store_array64 (i := 3) (BitVec.ofNat 64 sB.cellCcw) (by simp) hm3
  have lc4 :=
    (qcsgSectorAt_to_ro (fperm% hm4 : (QcsgSectorAt pB sB ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sp4, hm5⟩ := store_array64 (i := 4) (BitVec.ofNat 64 sB.orientBit) (by simp) hm4
  have lc5 :=
    (qcsgSectorAt_to_ro (fperm% hm5 : (QcsgSectorAt pB sB ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sp5, hm6⟩ := store_array64 (i := 5) (BitVec.ofInt 64 sB.tx) (by simp) hm5
  have lc6 :=
    (qcsgSectorAt_to_ro (fperm% hm6 : (QcsgSectorAt pB sB ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sp6, hm7⟩ := store_array64 (i := 6) (BitVec.ofInt 64 sB.ty) (by simp) hm6
  have lc7 :=
    (qcsgSectorAt_to_ro (fperm% hm7 : (QcsgSectorAt pB sB ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨sp7, hm8⟩ := store_array64 (i := 7) (BitVec.ofInt 64 sB.kappa) (by simp) hm7
  obtain ⟨mA8, mB8, hu8, hdj8, hA8, hB8⟩ := sep_iff.mp hm8
  have hm8' : (QcsgSectorAt pB sB ⋆ (QcsgSectorAt pA sB ⋆ R)) _ :=
    fperm% (sep_iff.mpr ⟨mA8, mB8, hu8, hdj8,
      ⟨bb0, bb1, bb2, bb3, bb4, bb5, bb6, bb7, hA8⟩, hB8⟩ :
      (QcsgSectorAt pA sB ⋆ (QcsgSectorAt pB sB ⋆ R)) _)
  obtain ⟨sc0, sc1, sc2, sc3, sc4, sc5, sc6, sc7, hm16⟩ :=
    qcsgSectorAt_store8 (s2 := sA) hm8' ba0 ba1 ba2 ba3 ba4 ba5 ba6 ba7
  exact ⟨lp0, lp1, lp2, lp3, lp4, lp5, lp6, lp7, lc0, sp0, lc1, sp1, lc2, sp2, lc3, sp3,
    lc4, sp4, lc5, sp5, lc6, sp6, lc7, sp7, sc0, sc1, sc2, sc3, sc4, sc5, sc6, sc7, fperm% hm16⟩

public theorem qcsgOutFaceSlot_store_with_patch {p pF : BitVec 64} (f : QcsgOutFaceModel)
    {pf : QcsgFacePatchModel} (b0 : f.outIdx < 2 ^ 64) (b1 : f.srcFaceId < 2 ^ 64)
    (b2 : f.surfId < 2 ^ 64) (b3 : f.origShell < 2 ^ 64) (b4 : f.cellIn < 2 ^ 64)
    (b5 : f.cellOut < 2 ^ 64) (b6 : qcsgInI64Range f.orient) (b7 : f.uvLoopId < 2 ^ 64)
    {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QcsgOutFaceSlots p (n + 1) ⋆ QcsgFacePatchAt pF pf ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 f.outIdx)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 f.srcFaceId)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 f.surfId)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 f.origShell)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 f.cellIn)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 f.cellOut)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofInt 64 f.orient)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 f.uvLoopId)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧
    loadVal m2 i64 (pF + 8#64) = some (BitVec.ofNat 64 pf.surfId) ∧
    storeOk m2 i64 (p + 16#64) ∧
    loadVal m3 i64 (pF + 32#64) = some (BitVec.ofNat 64 pf.origShell) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧
    loadVal m7 i64 (pF + 40#64) = some (BitVec.ofNat 64 pf.uvLoopId) ∧
    storeOk m7 i64 (p + 56#64) ∧
    (QcsgOutFaceAt p f ⋆ QcsgOutFaceSlots (p + 64#64) n ⋆ QcsgFacePatchAt pF pf ⋆ R) m8 := by
  simp only [QcsgOutFaceSlots] at hm
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ :=
    sep_iff.mp (fperm% hm : ((fun m => ∃ ws : List (BitVec 64), ws.length = 8 ∧ array64 p ws m) ⋆
      (QcsgOutFaceSlots (p + 64#64) n ⋆ QcsgFacePatchAt pF pf ⋆ R)) m)
  match ws, hlen, harr with
  | [_, _, _, _, _, _, _, _], _, harr =>
    have h0 := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, hm1⟩ := store_array64 (i := 0) (BitVec.ofNat 64 f.outIdx) (by simp) h0
    simp only [Nat.mul_zero, BitVec.add_zero] at ok0 hm1
    obtain ⟨ok1, hm2⟩ := store_array64 (i := 1) (BitVec.ofNat 64 f.srcFaceId) (by simp) hm1
    have l1 :=
      (qcsgFacePatchAt_to_ro (fperm% hm2 : (QcsgFacePatchAt pF pf ⋆ _) _)).2.2.2.2.2.2.2.2.2.1
    obtain ⟨ok2, hm3⟩ := store_array64 (i := 2) (BitVec.ofNat 64 f.surfId) (by simp) hm2
    have l4 :=
      (qcsgFacePatchAt_to_ro (fperm% hm3 : (QcsgFacePatchAt pF pf ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨ok3, hm4⟩ := store_array64 (i := 3) (BitVec.ofNat 64 f.origShell) (by simp) hm3
    obtain ⟨ok4, hm5⟩ := store_array64 (i := 4) (BitVec.ofNat 64 f.cellIn) (by simp) hm4
    obtain ⟨ok5, hm6⟩ := store_array64 (i := 5) (BitVec.ofNat 64 f.cellOut) (by simp) hm5
    obtain ⟨ok6, hm7⟩ := store_array64 (i := 6) (BitVec.ofInt 64 f.orient) (by simp) hm6
    have l5 :=
      (qcsgFacePatchAt_to_ro
        (fperm% hm7 : (QcsgFacePatchAt pF pf ⋆ _) _)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨ok7, hm8⟩ := store_array64 (i := 7) (BitVec.ofNat 64 f.uvLoopId) (by simp) hm7
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm8
    have hRes : (QcsgOutFaceAt p f ⋆
        (QcsgOutFaceSlots (p + 64#64) n ⋆ QcsgFacePatchAt pF pf ⋆ R)) _ :=
      sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨b0, b1, b2, b3, b4, b5, b6, b7, hA'⟩, hB'⟩
    exact ⟨ok0, ok1, l1, ok2, l4, ok3, ok4, ok5, ok6, l5, ok7, fperm% hRes⟩

public theorem qcsgTwinPairSlot_store {p : BitVec 64} (t : QcsgTwinPairModel)
    (b0 : t.branchId < 2 ^ 64) (b1 : t.secA < 2 ^ 64) (b2 : t.secB < 2 ^ 64)
    (b3 : t.sharedCell < 2 ^ 64) {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QcsgTwinPairSlots p (n + 1) ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofNat 64 t.branchId)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofNat 64 t.secA)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofNat 64 t.secB)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofNat 64 t.sharedCell)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧
    (QcsgTwinPairAt p t ⋆ QcsgTwinPairSlots (p + 32#64) n ⋆ R) m4 := by
  simp only [QcsgTwinPairSlots] at hm
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ :=
    sep_iff.mp (fperm% hm : ((fun m => ∃ ws : List (BitVec 64), ws.length = 4 ∧ array64 p ws m) ⋆
      (QcsgTwinPairSlots (p + 32#64) n ⋆ R)) m)
  match ws, hlen, harr with
  | [_, _, _, _], _, harr =>
    have h0 := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, hm1⟩ := store_array64 (i := 0) (BitVec.ofNat 64 t.branchId) (by simp) h0
    simp only [Nat.mul_zero, BitVec.add_zero] at ok0 hm1
    obtain ⟨ok1, hm2⟩ := store_array64 (i := 1) (BitVec.ofNat 64 t.secA) (by simp) hm1
    obtain ⟨ok2, hm3⟩ := store_array64 (i := 2) (BitVec.ofNat 64 t.secB) (by simp) hm2
    obtain ⟨ok3, hm4⟩ := store_array64 (i := 3) (BitVec.ofNat 64 t.sharedCell) (by simp) hm3
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm4
    have hRes : (QcsgTwinPairAt p t ⋆ (QcsgTwinPairSlots (p + 32#64) n ⋆ R)) _ :=
      sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨b0, b1, b2, b3, hA'⟩, hB'⟩
    exact ⟨ok0, ok1, ok2, ok3, fperm% hRes⟩

private theorem qcsgRo8_frame {P R : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64}
    {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64} (hm : (P ⋆ R) m)
    (hR : ∀ mR, R mR → loadVal mR i64 p = some w0 ∧ loadVal mR i64 (p + 8#64) = some w1 ∧
      loadVal mR i64 (p + 16#64) = some w2 ∧ loadVal mR i64 (p + 24#64) = some w3 ∧
      loadVal mR i64 (p + 32#64) = some w4 ∧ loadVal mR i64 (p + 40#64) = some w5 ∧
      loadVal mR i64 (p + 48#64) = some w6 ∧ loadVal mR i64 (p + 56#64) = some w7) :
    loadVal m i64 p = some w0 ∧ loadVal m i64 (p + 8#64) = some w1 ∧
    loadVal m i64 (p + 16#64) = some w2 ∧ loadVal m i64 (p + 24#64) = some w3 ∧
    loadVal m i64 (p + 32#64) = some w4 ∧ loadVal m i64 (p + 40#64) = some w5 ∧
    loadVal m i64 (p + 48#64) = some w6 ∧ loadVal m i64 (p + 56#64) = some w7 := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7⟩

public theorem qcsgCellRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64} {base : BitVec 64}
    {cs : List QcsgCellModel} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → QcsgCellRoArrayAt base cs mR) :
    QcsgCellRoArrayAt base cs m := by
  obtain ⟨_, mR, _, _, _, hRm⟩ := sep_iff.mp hm
  refine ⟨(hR mR hRm).1, fun i hi => ?_⟩
  rcases (hR mR hRm).2 i hi with ⟨b0, b1, b2, b3, b4, b5, b6, b7, _⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7,
    qcsgRo8_frame hm (fun mR h => ((hR mR h).2 i hi).2.2.2.2.2.2.2.2)⟩

public theorem qcsgSectorRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64} {base : BitVec 64}
    {ss : List QcsgSectorModel} (hm : (P ⋆ R) m)
    (hR : ∀ mR, R mR → QcsgSectorRoArrayAt base ss mR) : QcsgSectorRoArrayAt base ss m := by
  obtain ⟨_, mR, _, _, _, hRm⟩ := sep_iff.mp hm
  refine ⟨(hR mR hRm).1, fun i hi => ?_⟩
  rcases (hR mR hRm).2 i hi with ⟨b0, b1, b2, b3, b4, b5, b6, b7, _⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7,
    qcsgRo8_frame hm (fun mR h => ((hR mR h).2 i hi).2.2.2.2.2.2.2.2)⟩

public theorem qcsgFacePatchRoArrayAt_frame {P R : Mem 64 → Prop} {m : Mem 64} {base : BitVec 64}
    {fs : List QcsgFacePatchModel} (hm : (P ⋆ R) m)
    (hR : ∀ mR, R mR → QcsgFacePatchRoArrayAt base fs mR) : QcsgFacePatchRoArrayAt base fs m := by
  obtain ⟨_, mR, _, _, _, hRm⟩ := sep_iff.mp hm
  refine ⟨(hR mR hRm).1, fun i hi => ?_⟩
  rcases (hR mR hRm).2 i hi with ⟨b0, b1, b2, b3, b4, b5, b6, b7, _⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7,
    qcsgRo8_frame hm (fun mR h => ((hR mR h).2 i hi).2.2.2.2.2.2.2.2)⟩

public theorem qcsgCellRoArrayAt_at_bv {base : BitVec 64} {cs : List QcsgCellModel} {m : Mem 64}
    (hArr : QcsgCellRoArrayAt base cs m) (k : BitVec 64) (hk : k.toNat < cs.length) :
    QcsgCellRoAt (base + k * (64 : BitVec 64)) (cs[k.toNat]'hk) m := by
  rw [bv64_mul64_qc]; exact hArr.2 k.toNat hk

public theorem qcsgCellRoArrayAt_ofNat_bv {base : BitVec 64} {cs : List QcsgCellModel}
    {m : Mem 64} (hArr : QcsgCellRoArrayAt base cs m) {idx : Nat} (h64 : idx < 2 ^ 64)
    (hlt : idx < cs.length) :
    QcsgCellRoAt (base + BitVec.ofNat 64 idx * (64 : BitVec 64)) (cs[idx]'hlt) m := by
  rw [bv64_mul64_qc, bv64_ofNat_toNat_qc h64]; exact hArr.2 idx hlt

public theorem qcsgFacePatchRoArrayAt_at_bv {base : BitVec 64} {fs : List QcsgFacePatchModel}
    {m : Mem 64} (hArr : QcsgFacePatchRoArrayAt base fs m) (k : BitVec 64)
    (hk : k.toNat < fs.length) :
    QcsgFacePatchRoAt (base + k * (64 : BitVec 64)) (fs[k.toNat]'hk) m := by
  rw [bv64_mul64_qc]; exact hArr.2 k.toNat hk

public theorem qcsgBranchRoArrayAt_at_bv {base : BitVec 64} {bs : List QcsgBranchModel}
    {m : Mem 64} (hArr : QcsgBranchRoArrayAt base bs m) (k : BitVec 64)
    (hk : k.toNat < bs.length) :
    QcsgBranchRoAt (base + k * (64 : BitVec 64)) (bs[k.toNat]'hk) m := by
  rw [bv64_mul64_qc]; exact hArr.2 k.toNat hk

private theorem qcsgSectorRoArrayAt_at_bv {base : BitVec 64} {ss : List QcsgSectorModel}
    {m : Mem 64} (hArr : QcsgSectorRoArrayAt base ss m) (k : BitVec 64)
    (hk : k.toNat < ss.length) :
    QcsgSectorRoAt (base + k * (64 : BitVec 64)) (ss[k.toNat]'hk) m := by
  rw [bv64_mul64_qc]; exact hArr.2 k.toNat hk

public theorem qcsg_bv64_slice_idx64 (secPtr sf k : BitVec 64) :
    secPtr + (sf + k) * (64 : BitVec 64) =
      (secPtr + BitVec.ofNat 64 (64 * sf.toNat)) + BitVec.ofNat 64 (64 * k.toNat) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem qcsg_bv64_slice_sub1_idx64 {secPtr sf j : BitVec 64} (hj : 0 < j.toNat) :
    secPtr + (sf + j - (1 : BitVec 64)) * (64 : BitVec 64) =
      (secPtr + BitVec.ofNat 64 (64 * sf.toNat)) + BitVec.ofNat 64 (64 * (j.toNat - 1)) := by
  have hsub : sf + j - (1 : BitVec 64) = sf + BitVec.ofNat 64 (j.toNat - 1) := by
    have _ := sf.isLt; have _ := j.isLt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j.toNat - 1 < 2 ^ 64),
      show (1 : BitVec 64).toNat = 1 from rfl]
    omega
  rw [hsub, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind


#assert_std3 qcsg_wp_add_vv_w
#assert_std3 qcsg_wp_eq_vc_jnz
#assert_std3 qcsg_wp_ne_vc_jnz
#assert_std3 qcsg_wp_ugt_vc_jnz
#assert_std3 qcsg_wp_mul_vc_w
#assert_std3 qcsg_wp_sub_vc_w
#assert_std3 qcsg_wp_eq_vv_jnz
#assert_std3 qcsg_fail6_cap_post
#assert_std3 qcsg_fail5_cap_post
#assert_std3 qcsg_bv64_ofNat_toNat_eq_w
#assert_std3 qcsg_bv64_sub1_toNat_w
#assert_std3 qcsg_bv64_and1_eq0_iff_w
#assert_std3 qcsg_bv64_bool_or_w
#assert_std3 qcsg_bv64_bool_and_w
#assert_std3 qcsg_bv64_bool_diff_w
#assert_std3 qcsg_qc_i64_sm
#assert_std3 QcsgGenArrAt
#assert_std3 qcsg_genArrAt_append
#assert_std3 qcsg_genArrAt_split
#assert_std3 qcsg_genArrAt_split_adj
#assert_std3 qcsgSectorArrayAt_eq_gen
#assert_std3 qcsgCellArrayAt_eq_gen
#assert_std3 qcsgFacePatchArrayAt_eq_gen
#assert_std3 qcsgOutFaceArrayAt_eq_gen
#assert_std3 qcsgTwinPairArrayAt_eq_gen
#assert_std3 qcsg_array64_8_loads
#assert_std3 qcsgSectorAt_to_ro
#assert_std3 qcsgCellAt_to_ro
#assert_std3 qcsgFacePatchAt_to_ro
#assert_std3 qcsgCellAt_store_kept
#assert_std3 qcsgFacePatchAt_store_bnd
#assert_std3 qcsgSectorAt_swap2
#assert_std3 qcsgOutFaceSlot_store_with_patch
#assert_std3 qcsgTwinPairSlot_store
#assert_std3 qcsgCellRoArrayAt_frame
#assert_std3 qcsgSectorRoArrayAt_frame
#assert_std3 qcsgFacePatchRoArrayAt_frame
#assert_std3 qcsgCellRoArrayAt_at_bv
#assert_std3 qcsgCellRoArrayAt_ofNat_bv
#assert_std3 qcsgFacePatchRoArrayAt_at_bv
#assert_std3 qcsgBranchRoArrayAt_at_bv
#assert_std3 qcsg_bv64_slice_idx64
#assert_std3 qcsg_bv64_slice_sub1_idx64

end LeanQbe.T.Examples.BRep.Proofs
