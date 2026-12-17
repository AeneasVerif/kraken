/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Spec.QuadricCsgProd
public import LeanQbe.T.Examples.BRep.Proofs.QuadricCsgProdMath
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
# FrameCalc V2.10 Core WP Proofs for Track `T2a` (`P6-5`) `QuadricCsgProd`
  (`BRep/Proofs/QuadricCsgProdCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `1`–`6`
of `BRep/Src/QuadricCsgProd.lean`:
1. `brep_qcsg_check_surf`
2. `brep_qcsg_eval_surf_sign`
3. `brep_qcsg_eval_surf_grad`
4. `brep_qcsg_point_in_analytic_solid`
5. `brep_qcsg_classify_plane_quadric`
6. `brep_qcsg_classify_ssi_pair`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricCsgProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Load/Store, BitVec, Range, & Separation-Logic Helpers -/
public structure QcHoldQ (P : Prop) : Prop where val : P
public theorem wp_load64_qc {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩
public theorem wp_store64_qc {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩
public theorem wp_store64_qc_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {v v' a : BitVec 64} {k : Expr Val Cont rs} (hv : v = v') (hok : storeOk m i64 a)
    (hk : wp Γ Q X k (storeMem m i64 a v')) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by subst hv; exact ⟨hok, hk⟩
public theorem wp_add_vc {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := hk
private theorem wp_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := hk
public theorem wp_sub_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var a, Arg.var b, ())) k) m := hk
public theorem wp_mul_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var a, Arg.var b, ())) k) m := hk
public theorem wp_mul_cv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm a, Arg.var b, ())) k) m := hk
public theorem wp_neg_v {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (-a, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.neg i64) (Arg.var a, ())) k) m := hk
public theorem wp_ret_c {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64} {v : BitVec 64}
    (h : Q (v, ()) m) : wp Γ Q X (Expr.ret (Arg.imm v, ())) m := h
public theorem bv64_ofNat_toNat_qc {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
public theorem bv64_add1_toNat_qc {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]
public theorem bv64_mul32_qc (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul64_qc (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul128_qc (base i : BitVec 64) :
    base + i * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_ofInt_toInt_qc {v : Int} (hv : qcsgInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; unfold qcsgInI64Range at hv; omega
private theorem bv64_toInt_inRange_qc (x : BitVec 64) : qcsgInI64Range x.toInt := by
  unfold qcsgInI64Range; have h1 := x.le_toInt; have h2 := x.toInt_lt; constructor <;> omega
private theorem bv64_ofInt_toNat_int_qc {v : Int} (hv : qcsgInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_qc hv; rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt; unfold qcsgInI64Range at hv; split at h1 <;> split <;> omega
public theorem bv64_ofNat_eq_iff_qc {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have hn := congrArg BitVec.toNat h
               rw [bv64_ofNat_toNat_qc ha, bv64_ofNat_toNat_qc hb] at hn; exact hn,
   fun h => by subst h; rfl⟩
public theorem bv64_ofInt_eq_iff_qc {a b : Int} (ha : qcsgInI64Range a) (hb : qcsgInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rw [bv64_ofInt_toInt_qc ha, bv64_ofInt_toInt_qc hb] at hi; exact hi,
   fun h => by subst h; rfl⟩
public theorem bv64_ofInt_eq_zero_iff_qc {v : Int} (hv : qcsgInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 :=
  bv64_ofInt_eq_iff_qc (b := 0) hv (by unfold qcsgInI64Range; omega)
public theorem bv64_ofInt_slt_true_iff_qc {a b : Int} (ha : qcsgInI64Range a)
    (hb : qcsgInI64Range b) : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_qc ha, bv64_ofInt_toInt_qc hb]
public theorem bv64_ofInt_slt_false_iff_qc {a b : Int} (ha : qcsgInI64Range a)
    (hb : qcsgInI64Range b) : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_qc ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h; exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h; exact ⟨fun hf => (by cases hf), fun _ => by omega⟩
private theorem bv64_ofInt_sle_true_iff_qc {a b : Int} (ha : qcsgInI64Range a)
    (hb : qcsgInI64Range b) : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, bv64_ofInt_toInt_qc ha, bv64_ofInt_toInt_qc hb]
private theorem bv64_ofInt_sle_false_iff_qc {a b : Int} (ha : qcsgInI64Range a)
    (hb : qcsgInI64Range b) : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  have h := bv64_ofInt_sle_true_iff_qc ha hb
  cases hcmp : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h; exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h; exact ⟨fun hf => (by cases hf), fun _ => by omega⟩
public theorem bv64_ofInt_mul_qc (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm
public theorem bv64_ofInt_add_qc (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega
public theorem bv64_ofInt_sub_qc (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega
private theorem bv64_zero_sub_ofInt_qc (a : Int) :
    0#64 - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  have h0 : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl; rw [h0, bv64_ofInt_sub_qc]; simp
public theorem bv64_neg_ofInt_qc (a : Int) : -(BitVec.ofInt 64 a) = BitVec.ofInt 64 (-a) := by
  have h : -(BitVec.ofInt 64 a) = 0#64 - BitVec.ofInt 64 a := by simp
  rw [h, bv64_zero_sub_ofInt_qc]
private theorem bv64_ofInt_toInt_eq_qc (x : BitVec 64) : BitVec.ofInt 64 x.toInt = x :=
  BitVec.ofInt_toInt
private theorem bv64_ofNat_toNat_eq_qc (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (bv64_ofNat_toNat_qc x.isLt)
private theorem bv64_ofNat_eq_ofInt_qc (n : Nat) : BitVec.ofNat 64 n = BitVec.ofInt 64 (n : Int) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega)
private theorem bv64_shift_le_iff_qc {v : Int} (hv : qcsgInI64Range v) {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_qc hv; unfold qcsgInI64Range at hv; split at h
  · have : (BitVec.ofInt 64 v).toNat = v.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hsum : (BitVec.ofInt 64 v).toNat + B = if -(B : Int) ≤ v then
        (v + (B : Int)).toNat + 2 ^ 64 else (v + (B : Int) + 2 ^ 64).toNat := by split <;> omega
    rw [hsum]; split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
private theorem bv64_range_ok_qc {v : Int} {B S : Nat} (hv : qcsgInI64Range v) (hB : B < 2 ^ 60)
    (hS : S = 2 * B) (h : ¬ BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    -(B : Int) ≤ v ∧ v ≤ (B : Int) := by
  rw [bv64_ofNat_toNat_qc (by omega), bv64_ofNat_toNat_qc (by omega)] at h
  exact (bv64_shift_le_iff_qc hv hB).mp (by omega)
private theorem bv64_range_fail_qc {v : Int} {B S : Nat} (hv : qcsgInI64Range v) (hB : B < 2 ^ 60)
    (hS : S = 2 * B) (h : BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  rw [bv64_ofNat_toNat_qc (by omega), bv64_ofNat_toNat_qc (by omega)] at h
  intro hb; have := (bv64_shift_le_iff_qc hv hB).mpr hb; omega
private theorem bv64_eval_ok_qc {v : Int} (hv : qcsgInI64Range v)
    (h : ¬ BitVec.toNat (16384 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (8192 : BitVec 64)) % 2 ^ 64) : qcsgInEvalBound v :=
  bv64_range_ok_qc hv (B := 8192) (S := 16384) (by omega) rfl h
private theorem bv64_eval_fail_qc {v : Int} (hv : qcsgInI64Range v)
    (h : BitVec.toNat (16384 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (8192 : BitVec 64)) % 2 ^ 64) : ¬ qcsgInEvalBound v :=
  bv64_range_fail_qc hv (B := 8192) (S := 16384) (by omega) rfl h
private theorem bv64_bv_eval_ok_qc {x : BitVec 64} (h : ¬ BitVec.toNat (16384 : BitVec 64) <
    (x.toNat + BitVec.toNat (8192 : BitVec 64)) % 2 ^ 64) : qcsgInEvalBound x.toInt :=
  bv64_eval_ok_qc (bv64_toInt_inRange_qc x) (by rw [BitVec.ofInt_toInt]; exact h)
private theorem bv64_bv_eval_fail_qc {x : BitVec 64} (h : BitVec.toNat (16384 : BitVec 64) <
    (x.toNat + BitVec.toNat (8192 : BitVec 64)) % 2 ^ 64) : ¬ qcsgInEvalBound x.toInt :=
  bv64_eval_fail_qc (bv64_toInt_inRange_qc x) (by rw [BitVec.ofInt_toInt]; exact h)
private theorem bv64_planeAx_ok_qc {v : Int} (hv : qcsgInI64Range v)
    (h : ¬ BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64) : qcsgInPlaneAxisBound v :=
  bv64_range_ok_qc hv (B := 64) (S := 128) (by omega) rfl h
private theorem bv64_planeAx_fail_qc {v : Int} (hv : qcsgInI64Range v)
    (h : BitVec.toNat (128 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (64 : BitVec 64)) % 2 ^ 64) : ¬ qcsgInPlaneAxisBound v :=
  bv64_range_fail_qc hv (B := 64) (S := 128) (by omega) rfl h
private theorem bv64_quadAx_ok_qc {v : Int} (hv : qcsgInI64Range v)
    (h : ¬ BitVec.toNat (64 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (32 : BitVec 64)) % 2 ^ 64) : qcsgInQuadAxisBound v :=
  bv64_range_ok_qc hv (B := 32) (S := 64) (by omega) rfl h
private theorem bv64_quadAx_fail_qc {v : Int} (hv : qcsgInI64Range v)
    (h : BitVec.toNat (64 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (32 : BitVec 64)) % 2 ^ 64) : ¬ qcsgInQuadAxisBound v :=
  bv64_range_fail_qc hv (B := 32) (S := 64) (by omega) rfl h
private theorem bv64_planeD_ok_qc {v : Int} (hv : qcsgInI64Range v)
    (h : ¬ BitVec.toNat (536870912 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (268435456 : BitVec 64)) % 2 ^ 64) : qcsgInPlaneDBound v :=
  bv64_range_ok_qc hv (B := 268435456) (S := 536870912) (by omega) rfl h
private theorem bv64_planeD_fail_qc {v : Int} (hv : qcsgInI64Range v)
    (h : BitVec.toNat (536870912 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (268435456 : BitVec 64)) % 2 ^ 64) : ¬ qcsgInPlaneDBound v :=
  bv64_range_fail_qc hv (B := 268435456) (S := 536870912) (by omega) rfl h
public theorem bv64_sec_ok_qc {v : Int} (hv : qcsgInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) : qcsgInSectorBound v :=
  bv64_range_ok_qc hv (B := 1048576) (S := 2097152) (by omega) rfl h
public theorem bv64_sec_fail_qc {v : Int} (hv : qcsgInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) < ((BitVec.ofInt 64 v).toNat +
      BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) : ¬ qcsgInSectorBound v :=
  bv64_range_fail_qc hv (B := 1048576) (S := 2097152) (by omega) rfl h
public theorem bv64_or_eq_zero_iff_qc (x y : BitVec 64) : (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 :=
  ⟨fun h => ⟨BitVec.eq_of_getElem_eq fun k hk => by
               have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
               simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
               exact h1.1,
             BitVec.eq_of_getElem_eq fun k hk => by
               have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
               simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
               exact h1.2⟩,
   fun ⟨hx, hy⟩ => by rw [hx, hy]; rfl⟩
private theorem bv64_or3_eq_zero_iff_qc (x y z : BitVec 64) :
    ((x ||| y) ||| z) = 0#64 ↔ x = 0#64 ∧ y = 0#64 ∧ z = 0#64 := by
  rw [bv64_or_eq_zero_iff_qc, bv64_or_eq_zero_iff_qc, and_assoc]
private theorem qc_nz3_of_or3 {a b c : Int} (ha : qcsgInI64Range a) (hb : qcsgInI64Range b)
    (hc : qcsgInI64Range c)
    (h : ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) ||| BitVec.ofInt 64 c) ≠ 0#64) :
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := Classical.byContradiction fun hAll =>
  h ((bv64_or3_eq_zero_iff_qc _ _ _).mpr
    ⟨(bv64_ofInt_eq_zero_iff_qc ha).mpr (Classical.byContradiction fun h0 => hAll (Or.inl h0)),
     (bv64_ofInt_eq_zero_iff_qc hb).mpr (Classical.byContradiction fun h0 =>
       hAll (Or.inr (Or.inl h0))),
     (bv64_ofInt_eq_zero_iff_qc hc).mpr (Classical.byContradiction fun h0 =>
       hAll (Or.inr (Or.inr h0)))⟩)
private theorem qc_zero3_of_or3 {a b c : Int} (ha : qcsgInI64Range a) (hb : qcsgInI64Range b)
    (hc : qcsgInI64Range c)
    (h : ((BitVec.ofInt 64 a ||| BitVec.ofInt 64 b) ||| BitVec.ofInt 64 c) = 0#64) :
    ¬ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) := by
  obtain ⟨h1, h2, h3⟩ := (bv64_or3_eq_zero_iff_qc _ _ _).mp h
  have := (bv64_ofInt_eq_zero_iff_qc ha).mp h1; have := (bv64_ofInt_eq_zero_iff_qc hb).mp h2
  have := (bv64_ofInt_eq_zero_iff_qc hc).mp h3; rintro (h0 | h0 | h0) <;> exact h0 (by assumption)
public theorem fail6_iff_qc {P : Prop} (hNot : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩
private theorem fail2_ne2_iff_qc {P : Prop} (hNot : ¬ P) : (2#64 : BitVec 64) ≠ 2#64 ↔ P :=
  ⟨fun h => absurd rfl h, fun hp => False.elim (hNot hp)⟩
public theorem qcsgSurfRoAt_frame {P R : Mem 64 → Prop} {m : Mem 64} {p : BitVec 64}
    {s : QcsgSurfModel} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → QcsgSurfRoAt p s mR) :
    QcsgSurfRoAt p s m := by
  obtain ⟨mP, mR, hu, hdj, hPm, hRm⟩ := sep_iff.mp hm
  have hEq : (Eq mR ⋆ P) m := by
    have h1 : (P ⋆ Eq mR) m := sep_iff.mpr ⟨mP, mR, hu, hdj, hPm, rfl⟩; fperm h1
  rcases hR mR hRm with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15⟩
public theorem qcsgSurfRoArrayAt_at_bv {base : BitVec 64} {surfs : List QcsgSurfModel}
    {m : Mem 64} (hArr : QcsgSurfRoArrayAt base surfs m) (k : BitVec 64)
    (hk : k.toNat < surfs.length) :
    QcsgSurfRoAt (base + k * (128 : BitVec 64)) (surfs[k.toNat]'hk) m := by
  rw [bv64_mul128_qc]; exact hArr.2 k.toNat hk
private theorem qcsgGradOutSlot_store {p : BitVec 64} (g : QcsgGradOutModel)
    (hx : qcsgInI64Range g.gx) (hy : qcsgInI64Range g.gy) (hz : qcsgInI64Range g.gz)
    (hs : qcsgInI64Range g.sign) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QcsgGradOutSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 g.gx)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 g.gy)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 g.gz)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 g.sign)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ (QcsgGradOutAt p g ⋆ R) m4 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3], _, harr =>
    have h0 : (array64 p [w0, w1, w2, w3] ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_array64 (i := 0) (BitVec.ofInt 64 g.gx) (by simp) h0
    simp only [Nat.mul_zero, BitVec.add_zero] at ok0 m1
    obtain ⟨ok1, m2⟩ := store_array64 (i := 1) (BitVec.ofInt 64 g.gy) (by simp) m1
    obtain ⟨ok2, m3⟩ := store_array64 (i := 2) (BitVec.ofInt 64 g.gz) (by simp) m2
    obtain ⟨ok3, m4⟩ := store_array64 (i := 3) (BitVec.ofInt 64 g.sign) (by simp) m3
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp m4
    exact ⟨ok0, ok1, ok2, ok3, sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hx, hy, hz, hs, hA'⟩, hB'⟩⟩
@[expose] public def QcsgSsiResultInRange (r : QcsgSsiResultModel) : Prop :=
  r.ssiKind < 2 ^ 64 ∧ qcsgInI64Range r.sameSense ∧ qcsgInI64Range r.algDeg ∧
  qcsgInI64Range r.disc ∧ qcsgInI64Range r.cA ∧ qcsgInI64Range r.cB ∧
  qcsgInI64Range r.cC ∧ qcsgInI64Range r.cD ∧ qcsgInI64Range r.cE ∧ qcsgInI64Range r.cF ∧
  r.surfA < 2 ^ 64 ∧ r.surfB < 2 ^ 64 ∧ qcsgInI64Range r.aux0 ∧ qcsgInI64Range r.aux1 ∧
  r.isTangent < 2 ^ 64 ∧ r.pad < 2 ^ 64
public theorem qcsgSsiResultAt_set_surfs {p : BitVec 64} (r : QcsgSsiResultModel) (a b : Nat)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QcsgSsiResultAt p r ⋆ R) m) :
    let m1 := storeMem m i64 (p + 80#64) (BitVec.ofNat 64 a)
    let m2 := storeMem m1 i64 (p + 88#64) (BitVec.ofNat 64 b)
    storeOk m i64 (p + 80#64) ∧ storeOk m1 i64 (p + 88#64) ∧
    (QcsgSsiResultAt p { r with surfA := a, surfB := b } ⋆ R) m2 := by
  obtain ⟨ma, mb, hu, hdj, ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, _, _, i12, i13, i14, i15,
    harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨ok10, hm1⟩ := store_array64 (i := 10) (BitVec.ofNat 64 a) (by simp)
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  obtain ⟨ok11, hm2⟩ := store_array64 (i := 11) (BitVec.ofNat 64 b) (by simp) hm1
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hm2
  exact ⟨ok10, ok11, sep_iff.mpr ⟨mA, mB, hu', hdj',
    ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, ha, hb, i12, i13, i14, i15, hA'⟩, hB'⟩⟩
public theorem fail6_ro_post {P : Prop} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : QcHoldQ (∀ rc, (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) → Q (rc, ()) m)) :
    Q (6#64, ()) m := hQ.val 6#64 (Or.inr rfl) (fail6_iff_qc hN)
public theorem fail6_mut_post {P : Prop} {OkM : Mem 64 → Prop} {Q : Cont [i64]} {m : Mem 64}
    (hN : ¬ P) (hQ : QcHoldQ (∀ rc m', (rc = 1#64 ∨ rc = 6#64) → (rc = 1#64 ↔ P) →
      (rc = 1#64 → OkM m') → (rc = 6#64 → m' = m) → Q (rc, ()) m')) : Q (6#64, ()) m :=
  hQ.val 6#64 m (Or.inr rfl) (fail6_iff_qc hN) (fun h => absurd h (by decide)) (fun _ => rfl)
public theorem fail2_eval_post {P : Prop} {v : Int} {Q : Cont [i64]} {m : Mem 64} (hN : ¬ P)
    (hQ : QcHoldQ (∀ rc, (rc = BitVec.ofInt 64 (-1) ∨ rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64) →
      (rc ≠ 2#64 ↔ P) → (rc ≠ 2#64 → rc = BitVec.ofInt 64 v) → Q (rc, ()) m)) : Q (2#64, ()) m :=
  hQ.val 2#64 (Or.inr (Or.inr (Or.inr rfl))) (fail2_ne2_iff_qc hN) (fun h => absurd rfl h)

/-! ## 2. Analytic Surface Validator, Sign/Grad Evaluators, & Point-in-Solid WP (`1`–`4`) -/
private theorem qc_sq_nonneg (a : Int) : 0 ≤ a * a :=
  if h : 0 ≤ a then Int.mul_nonneg h h else Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
private theorem qcsg_int_sign_cases (v : Int) :
    qcsgIntSign v = -1 ∨ qcsgIntSign v = 0 ∨ qcsgIntSign v = 1 := by
  unfold qcsgIntSign
  repeat (
    first
    | split | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
private theorem qcsg_evalSurfSign_cases (s : QcsgSurfModel) (x y z : Int) :
    let v := qcsgEvalSurfSign s x y z; v = -1 ∨ v = 0 ∨ v = 1 := by
  unfold qcsgEvalSurfSign
  rcases qcsg_int_sign_cases (qcsgSurfEvalRaw s x y z) with h | h | h <;> rw [h] <;> split <;> simp
private theorem qcsg_combineInter_cases (a b : Int) :
    let v := qcsgCombineInterSign a b; v = -1 ∨ v = 0 ∨ v = 1 := by
  unfold qcsgCombineInterSign
  repeat (first | split | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
private theorem qcsg_slabSign_cases (s : QcsgSurfModel) (x y z : Int) :
    let v := qcsgSurfSlabSign s x y z; v = -1 ∨ v = 0 ∨ v = 1 := by
  unfold qcsgSurfSlabSign; dsimp only
  repeat (first | split | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
private theorem qcsg_primSolidSign_cases (s : QcsgSurfModel) (x y z : Int) :
    qcsgEvalPrimSolidSign s x y z = -1 ∨ qcsgEvalPrimSolidSign s x y z = 0 ∨
    qcsgEvalPrimSolidSign s x y z = 1 := by
  unfold qcsgEvalPrimSolidSign; split
  · exact qcsg_combineInter_cases _ _
  · exact qcsg_evalSurfSign_cases s x y z
private theorem qcsg_sign_i64 {v : Int} (h : v = -1 ∨ v = 0 ∨ v = 1) : qcsgInI64Range v := by
  unfold qcsgInI64Range; rcases h with rfl | rfl | rfl <;> omega
private theorem qcsg_sign_ne2 {v : Int} (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    (BitVec.ofInt 64 v = BitVec.ofInt 64 (-1) ∨ BitVec.ofInt 64 v = 0#64 ∨
      BitVec.ofInt 64 v = 1#64 ∨ BitVec.ofInt 64 v = 2#64) ∧ BitVec.ofInt 64 v ≠ 2#64 := by
  rcases hv with rfl | rfl | rfl <;> decide
public theorem qc_mul_le {a b A B : Int} (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have _ := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have _ := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have _ := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have _ := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind
public theorem qc_sq_le {a A : Int} (ha : -A ≤ a ∧ a ≤ A) : 0 ≤ a * a ∧ a * a ≤ A * A :=
  ⟨qc_sq_nonneg a, by
    have _ := Int.mul_nonneg (a := A - a) (b := A + a) (by omega) (by omega); grind⟩
public theorem qc_norm3_le {a b c A : Int} (ha : -A ≤ a ∧ a ≤ A) (hb : -A ≤ b ∧ b ≤ A)
    (hc : -A ≤ c ∧ c ≤ A) : 0 ≤ a * a + b * b + c * c ∧ a * a + b * b + c * c ≤ 3 * (A * A) := by
  have _ := qc_sq_le ha; have _ := qc_sq_le hb; have _ := qc_sq_le hc; omega
public theorem qc_dot3_le {a1 a2 a3 b1 b2 b3 A B : Int}
    (ha1 : -A ≤ a1 ∧ a1 ≤ A) (ha2 : -A ≤ a2 ∧ a2 ≤ A) (ha3 : -A ≤ a3 ∧ a3 ≤ A)
    (hb1 : -B ≤ b1 ∧ b1 ≤ B) (hb2 : -B ≤ b2 ∧ b2 ≤ B) (hb3 : -B ≤ b3 ∧ b3 ≤ B) :
    -(3 * (A * B)) ≤ a1 * b1 + a2 * b2 + a3 * b3 ∧ a1 * b1 + a2 * b2 + a3 * b3 ≤ 3 * (A * B) := by
  have _ := qc_mul_le ha1 hb1; have _ := qc_mul_le ha2 hb2; have _ := qc_mul_le ha3 hb3; omega
public theorem qc_i64_of_abs {v B : Int} (hv : -B ≤ v ∧ v ≤ B) (hB : B < 2 ^ 63) :
    qcsgInI64Range v := by unfold qcsgInI64Range; omega
public theorem qc_i64_zero : qcsgInI64Range 0 := by unfold qcsgInI64Range; omega
private theorem qcsg_torus_ax2_in_i64 {ax ay az : Int} (hx : qcsgInQuadAxisBound ax)
    (hy : qcsgInQuadAxisBound ay) (hz : qcsgInQuadAxisBound az) :
    qcsgInI64Range (ax * ax + ay * ay + az * az) := by
  unfold qcsgInQuadAxisBound qcsgQuadAxisBound at *
  have := qc_norm3_le hx hy hz; exact qc_i64_of_abs (B := 3072) (by omega) (by decide)
private def QcsgSurfBaseOk (s : QcsgSurfModel) : Prop :=
  s.kind ≤ qssiSurfTorus ∧ s.solidId ≤ 1 ∧ s.inward ≤ 1 ∧ 1 ≤ s.denom ∧ s.denom ≤ qcsgMaxDenom ∧
  (s.flags = qcsgSurfActiveFlag ∨ s.flags = qcsgSurfFiniteSlabFlag) ∧
  qcsgInEvalBound s.cx ∧ qcsgInEvalBound s.cy ∧ qcsgInEvalBound s.cz ∧
  qcsgInEvalBound s.zLo ∧ qcsgInEvalBound s.zHi ∧ (s.flags = qcsgSurfFiniteSlabFlag →
    (s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfCone) ∧ s.zLo < s.zHi)
private theorem qcsg_kind4_of_ne0123 {k : Nat} (hkLt : k < 2 ^ 64) (hLe : k ≤ qssiSurfTorus)
    (h0 : BitVec.ofNat 64 k ≠ 0#64) (h1 : BitVec.ofNat 64 k ≠ 1#64)
    (h2 : BitVec.ofNat 64 k ≠ 2#64) (h3 : BitVec.ofNat 64 k ≠ 3#64) : k = qssiSurfTorus := by
  have n0 : k ≠ 0 := fun h => h0 ((bv64_ofNat_eq_iff_qc hkLt (b := 0) (by decide)).mpr h)
  have n1 : k ≠ 1 := fun h => h1 ((bv64_ofNat_eq_iff_qc hkLt (b := 1) (by decide)).mpr h)
  have n2 : k ≠ 2 := fun h => h2 ((bv64_ofNat_eq_iff_qc hkLt (b := 2) (by decide)).mpr h)
  have n3 : k ≠ 3 := fun h => h3 ((bv64_ofNat_eq_iff_qc hkLt (b := 3) (by decide)).mpr h)
  unfold qssiSurfTorus at *; omega
private theorem qcsg_surfOk_plane {s : QcsgSurfModel} (hb : QcsgSurfBaseOk s)
    (hk : s.kind = qssiSurfPlane) (hax : qcsgInPlaneAxisBound s.ax)
    (hay : qcsgInPlaneAxisBound s.ay) (haz : qcsgInPlaneAxisBound s.az)
    (hnz : s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) (hp1 : qcsgInPlaneDBound s.param1) (hp2 : s.param2 = 0) :
    QcsgSurfOk s := by
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, fun _ => ⟨hax, hay, haz, hnz, hp1, hp2⟩,
    (fun h => by rw [hk] at h; cases h), (fun h => by rw [hk] at h; cases h),
    (fun h => by rw [hk] at h; cases h), (fun h => by rw [hk] at h; cases h)⟩
private theorem qcsg_surfOk_cyl {s : QcsgSurfModel} (hb : QcsgSurfBaseOk s)
    (hk : s.kind = qssiSurfCylinder) (hax : qcsgInQuadAxisBound s.ax)
    (hay : qcsgInQuadAxisBound s.ay) (haz : qcsgInQuadAxisBound s.az)
    (hnz : s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) (hp1l : 1 ≤ s.param1) (hp1u : s.param1 ≤ qcsgEvalBound)
    (hp2 : s.param2 = 0) : QcsgSurfOk s := by
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, (fun h => by rw [hk] at h; cases h),
    fun _ => ⟨hax, hay, haz, hnz, hp1l, hp1u, hp2⟩, (fun h => by rw [hk] at h; cases h),
    (fun h => by rw [hk] at h; cases h), (fun h => by rw [hk] at h; cases h)⟩
private theorem qcsg_surfOk_cone {s : QcsgSurfModel} (hb : QcsgSurfBaseOk s)
    (hk : s.kind = qssiSurfCone) (hax : qcsgInQuadAxisBound s.ax) (hay : qcsgInQuadAxisBound s.ay)
    (haz : qcsgInQuadAxisBound s.az) (hnz : s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0) (hp1l : 1 ≤ s.param1)
    (hp1u : s.param1 ≤ qcsgQuadAxisBound) (hp2l : 1 ≤ s.param2)
    (hp2u : s.param2 ≤ qcsgQuadAxisBound) : QcsgSurfOk s := by
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, (fun h => by rw [hk] at h; cases h),
    (fun h => by rw [hk] at h; cases h), fun _ => ⟨hax, hay, haz, hnz, hp1l, hp1u, hp2l, hp2u⟩,
    (fun h => by rw [hk] at h; cases h), (fun h => by rw [hk] at h; cases h)⟩
private theorem qcsg_surfOk_sphere {s : QcsgSurfModel} (hb : QcsgSurfBaseOk s)
    (hk : s.kind = qssiSurfSphere) (hax : s.ax = 0) (hay : s.ay = 0) (haz : s.az = 0)
    (hp1l : 1 ≤ s.param1) (hp1u : s.param1 ≤ qcsgEvalBound) (hp2 : s.param2 = 0) :
    QcsgSurfOk s := by
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, (fun h => by rw [hk] at h; cases h),
    (fun h => by rw [hk] at h; cases h), (fun h => by rw [hk] at h; cases h),
    fun _ => ⟨hax, hay, haz, hp1l, hp1u, hp2⟩, (fun h => by rw [hk] at h; cases h)⟩
private theorem qcsg_surfOk_torus {s : QcsgSurfModel} (hb : QcsgSurfBaseOk s)
    (hk : s.kind = qssiSurfTorus) (hax : qcsgInQuadAxisBound s.ax) (hay : qcsgInQuadAxisBound s.ay)
    (haz : qcsgInQuadAxisBound s.az) (hun : s.ax * s.ax + s.ay * s.ay + s.az * s.az = 1)
    (hp2l : 1 ≤ s.param2) (hp2lt : s.param2 < s.param1) (hp1u : s.param1 ≤ qcsgEvalBound) :
    QcsgSurfOk s := by
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, (fun h => by rw [hk] at h; cases h),
    (fun h => by rw [hk] at h; cases h), (fun h => by rw [hk] at h; cases h),
    (fun h => by rw [hk] at h; cases h), fun _ => ⟨hax, hay, haz, hun, hp2l, hp2lt, hp1u⟩⟩
/-- 1. FrameCalc V2.10 WP proof for `brep_qcsg_check_surf`. -/
public theorem brep_qcsg_check_surf_wp (Γ : Env) : ∀ xs m Q X, brepQcsgCheckSurfSpec xs m Q X →
      Func.wp Γ brep_qcsg_check_surf.body xs m Q X := by
  dsimp [brep_qcsg_check_surf]; rintro ⟨sPtr, ⟨⟩⟩ m Q X ⟨s, hS, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hS with ⟨_, hKind, hSol, hInw, hCxR, hCyR, hCzR, hAxR, hAyR, hAzR,
    hP1R, hP2R, hLoR, hHiR, hDen, hFl, _, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12,
    l13, l14, l15⟩
  have hR1 : qcsgInI64Range 1 := by unfold qcsgInI64Range; omega
  have hR32 : qcsgInI64Range 32 := by unfold qcsgInI64Range; omega
  have hR8192 : qcsgInI64Range 8192 := by unfold qcsgInI64Range; omega
  have h1N : (1 : BitVec 64).toNat = 1 := rfl; have h4N : (4 : BitVec 64).toNat = 4 := rfl
  have hMDN : (1048576 : BitVec 64).toNat = 1048576 := rfl; have hKn := bv64_ofNat_toNat_qc hKind
  have hSn := bv64_ofNat_toNat_qc hSol; have hIn := bv64_ofNat_toNat_qc hInw
  have hDn := bv64_ofNat_toNat_qc hDen; unfold Func.wp brep_qcsg_check_surf_body
  dsimp only [Prod.fst, Prod.snd]
  repeat (
    first
    | apply wp_add_vc
    | apply wp_load64_qc l1 | apply wp_load64_qc l2 | apply wp_load64_qc l3
    | apply wp_load64_qc l4 | apply wp_load64_qc l5 | apply wp_load64_qc l6
    | apply wp_load64_qc l7 | apply wp_load64_qc l8 | apply wp_load64_qc l9
    | apply wp_load64_qc l10 | apply wp_load64_qc l11 | apply wp_load64_qc l12
    | apply wp_load64_qc l13 | apply wp_load64_qc l14 | apply wp_load64_qc l15)
  clear l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15
  let F := fun (hN : ¬ QcsgSurfOk s) => fail6_ro_post hN hQ
  let Ok1 := fun (hOk : QcsgSurfOk s) => hQ.val 1#64 (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact F fun hOk => by have := hOk.1; unfold qssiSurfTorus at this; omega
    · ftactic => exact F fun hOk => by have := hOk.2.1; omega
    · ftactic => exact F fun hOk => by have := hOk.2.2.1; omega
    · ftactic =>
        have h0 := (bv64_ofNat_eq_iff_qc hDen (b := 0) (by decide)).mp hc
        exact F fun hOk => by have := hOk.2.2.2.1; omega
    · ftactic => exact F fun hOk => by have := hOk.2.2.2.2.1; unfold qcsgMaxDenom at this; omega
    ftactic =>
      have hDLeB := hc; rename_i hKLeB hSLeB hILeB hDNe
      have hKindLe : s.kind ≤ qssiSurfTorus := by unfold qssiSurfTorus; omega
      have hSolLe : s.solidId ≤ 1 := by omega
      have hInwLe : s.inward ≤ 1 := by omega
      have hDenPos : 1 ≤ s.denom := Classical.byContradiction fun h0 =>
        hDNe ((bv64_ofNat_eq_iff_qc hDen (b := 0) (by decide)).mpr (by omega))
      have hDenLe : s.denom ≤ qcsgMaxDenom := by unfold qcsgMaxDenom; omega
      apply wp_join_group (ts := [])
        (P := fun _ m1 => m = m1 ∧
          (s.flags = qcsgSurfActiveFlag ∨ s.flags = qcsgSurfFiniteSlabFlag))
      · rintro _Jfl ⟨⟩ m1 ⟨rfl, hFlDisj⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact F fun hOk => bv64_eval_fail_qc hCxR hc hOk.2.2.2.2.2.2.1
          · ftactic => exact F fun hOk => bv64_eval_fail_qc hCyR hc hOk.2.2.2.2.2.2.2.1
          · ftactic => exact F fun hOk => bv64_eval_fail_qc hCzR hc hOk.2.2.2.2.2.2.2.2.1
          · ftactic => exact F fun hOk => bv64_eval_fail_qc hLoR hc hOk.2.2.2.2.2.2.2.2.2.1
          · ftactic => exact F fun hOk => bv64_eval_fail_qc hHiR hc hOk.2.2.2.2.2.2.2.2.2.2.1
          ftactic =>
            have hHiB := hc; rename_i hCxB hCyB hCzB hLoB
            have hCxOk := bv64_eval_ok_qc hCxR hCxB; have hCyOk := bv64_eval_ok_qc hCyR hCyB
            have hCzOk := bv64_eval_ok_qc hCzR hCzB; have hLoOk := bv64_eval_ok_qc hLoR hLoB
            have hHiOk := bv64_eval_ok_qc hHiR hHiB
            apply wp_join_group (ts := [])
              (P := fun _ m2 => m = m2 ∧ (s.flags = qcsgSurfFiniteSlabFlag →
                  (s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfCone) ∧ s.zLo < s.zHi))
            · rintro _Jsl ⟨⟩ m2 ⟨rfl, hSlabOk⟩
              have hBase : QcsgSurfBaseOk s := ⟨hKindLe, hSolLe, hInwLe, hDenPos, hDenLe, hFlDisj,
                hCxOk, hCyOk, hCzOk, hLoOk, hHiOk, hSlabOk⟩
              clear hSol hInw hCxR hCyR hCzR hLoR hHiR hDen hFl h1N h4N hMDN hKn hSn hIn hDn
                hSolLe hInwLe hDenPos hDenLe hFlDisj hCxOk hCyOk hCzOk hLoOk hHiOk hSlabOk
              let zOf := fun {v} => @bv64_ofInt_eq_zero_iff_qc v
              let ltOf := fun {a b} => @bv64_ofInt_slt_true_iff_qc a b
              let qaF := fun {v} => @bv64_quadAx_fail_qc v
              sym =>
                fstep; fstep
                · ftactic =>
                    have hk0 := (bv64_ofNat_eq_iff_qc hKind (b := 0) (by decide)).mp hc
                    let hp := fun h : QcsgSurfOk s => h.2.2.2.2.2.2.2.2.2.2.2.2.1 hk0
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact F fun h => bv64_planeAx_fail_qc hAxR hc (hp h).1
                      · ftactic => exact F fun h => bv64_planeAx_fail_qc hAyR hc (hp h).2.1
                      · ftactic => exact F fun h => bv64_planeAx_fail_qc hAzR hc (hp h).2.2.1
                      · ftactic => exact F fun h => qc_zero3_of_or3 hAxR hAyR hAzR hc (hp h).2.2.2.1
                      · ftactic => exact F fun h => bv64_planeD_fail_qc hP1R hc (hp h).2.2.2.2.1
                      · ftactic =>
                          exact F fun h =>
                            hc ((bv64_ofInt_eq_zero_iff_qc hP2R).mpr (hp h).2.2.2.2.2)
                      · ftactic =>
                          have hP2B := hc; rename_i hAxB hAyB hAzB hNzB hP1B
                          have hOk := qcsg_surfOk_plane hBase hk0
                            (bv64_planeAx_ok_qc hAxR hAxB) (bv64_planeAx_ok_qc hAyR hAyB)
                            (bv64_planeAx_ok_qc hAzR hAzB) (qc_nz3_of_or3 hAxR hAyR hAzR hNzB)
                            (bv64_planeD_ok_qc hP1R hP1B) ((bv64_ofInt_eq_zero_iff_qc hP2R).mp hP2B)
                          exact hQ.val 1#64 (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩
                · ftactic =>
                    have hN0 := hc; sym =>
                      fstep; fstep
                      · ftactic =>
                          have hk1 := (bv64_ofNat_eq_iff_qc hKind (b := 1) (by decide)).mp hc
                          let hp := fun h : QcsgSurfOk s => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk1
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact F fun h => bv64_quadAx_fail_qc hAxR hc (hp h).1
                            · ftactic => exact F fun h => bv64_quadAx_fail_qc hAyR hc (hp h).2.1
                            · ftactic => exact F fun h => bv64_quadAx_fail_qc hAzR hc (hp h).2.2.1
                            · ftactic =>
                                exact F fun h => qc_zero3_of_or3 hAxR hAyR hAzR hc (hp h).2.2.2.1
                            · ftactic =>
                                exact F fun h => Int.not_le.mpr ((ltOf hP1R hR1).mp hc)
                                  (hp h).2.2.2.2.1
                            · ftactic =>
                                exact F fun h => Int.not_le.mpr ((ltOf hR8192 hP1R).mp hc)
                                  (hp h).2.2.2.2.2.1
                            · ftactic =>
                                exact F fun h => hc ((zOf hP2R).mpr (hp h).2.2.2.2.2.2)
                            · ftactic =>
                                have hP2B := hc; rename_i hAxB hAyB hAzB hNzB hP1Lo hP1Hi
                                exact Ok1 <| qcsg_surfOk_cyl hBase hk1
                                  (bv64_quadAx_ok_qc hAxR hAxB) (bv64_quadAx_ok_qc hAyR hAyB)
                                  (bv64_quadAx_ok_qc hAzR hAzB) (qc_nz3_of_or3 hAxR hAyR hAzR hNzB)
                                  ((bv64_ofInt_slt_false_iff_qc hP1R hR1).mp hP1Lo)
                                  ((bv64_ofInt_slt_false_iff_qc hR8192 hP1R).mp hP1Hi)
                                  ((zOf hP2R).mp hP2B)
                      · ftactic =>
                          have hN1 := hc; sym =>
                            fstep; fstep
                            · ftactic =>
                                have hk2 := (bv64_ofNat_eq_iff_qc hKind (b := 2) (by decide)).mp hc
                                let hp := fun h : QcsgSurfOk s =>
                                  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact F fun h => qaF hAxR hc (hp h).1
                                  · ftactic => exact F fun h => qaF hAyR hc (hp h).2.1
                                  · ftactic => exact F fun h => qaF hAzR hc (hp h).2.2.1
                                  · ftactic =>
                                      exact F fun h =>
                                        qc_zero3_of_or3 hAxR hAyR hAzR hc (hp h).2.2.2.1
                                  · ftactic =>
                                      exact F fun h => Int.not_le.mpr ((ltOf hP1R hR1).mp hc)
                                        (hp h).2.2.2.2.1
                                  · ftactic =>
                                      exact F fun h => Int.not_le.mpr ((ltOf hR32 hP1R).mp hc)
                                        (hp h).2.2.2.2.2.1
                                  · ftactic =>
                                      exact F fun h => Int.not_le.mpr ((ltOf hP2R hR1).mp hc)
                                        (hp h).2.2.2.2.2.2.1
                                  · ftactic =>
                                      exact F fun h => Int.not_le.mpr ((ltOf hR32 hP2R).mp hc)
                                        (hp h).2.2.2.2.2.2.2
                                  · ftactic =>
                                      have hP2Hi := hc
                                      rename_i hAxB hAyB hAzB hNzB hP1Lo hP1Hi hP2Lo
                                      exact Ok1 <| qcsg_surfOk_cone hBase hk2
                                        (bv64_quadAx_ok_qc hAxR hAxB) (bv64_quadAx_ok_qc hAyR hAyB)
                                        (bv64_quadAx_ok_qc hAzR hAzB)
                                        (qc_nz3_of_or3 hAxR hAyR hAzR hNzB)
                                        ((bv64_ofInt_slt_false_iff_qc hP1R hR1).mp hP1Lo)
                                        ((bv64_ofInt_slt_false_iff_qc hR32 hP1R).mp hP1Hi)
                                        ((bv64_ofInt_slt_false_iff_qc hP2R hR1).mp hP2Lo)
                                        ((bv64_ofInt_slt_false_iff_qc hR32 hP2R).mp hP2Hi)
                            · ftactic =>
                                have hN2 := hc; sym =>
                                  fstep; fstep
                                  · ftactic =>
                                      have hk3 :=
                                        (bv64_ofNat_eq_iff_qc hKind (b := 3) (by decide)).mp hc
                                      let hp := fun h : QcsgSurfOk s =>
                                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk3
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact F fun h => hc ((zOf hAxR).mpr (hp h).1)
                                        · ftactic =>
                                            exact F fun h => hc ((zOf hAyR).mpr (hp h).2.1)
                                        · ftactic =>
                                            exact F fun h => hc ((zOf hAzR).mpr (hp h).2.2.1)
                                        · ftactic =>
                                            exact F fun h => Int.not_le.mpr
                                              ((ltOf hP1R hR1).mp hc) (hp h).2.2.2.1
                                        · ftactic =>
                                            exact F fun h => Int.not_le.mpr
                                              ((ltOf hR8192 hP1R).mp hc) (hp h).2.2.2.2.1
                                        · ftactic =>
                                            exact F fun h => hc ((zOf hP2R).mpr (hp h).2.2.2.2.2)
                                        · ftactic =>
                                            have hP20 := hc; rename_i hAx0 hAy0 hAz0 hP1Lo hP1Hi
                                            exact Ok1 <| qcsg_surfOk_sphere hBase hk3
                                              ((zOf hAxR).mp hAx0) ((zOf hAyR).mp hAy0)
                                              ((zOf hAzR).mp hAz0)
                                              ((bv64_ofInt_slt_false_iff_qc hP1R hR1).mp hP1Lo)
                                              ((bv64_ofInt_slt_false_iff_qc hR8192 hP1R).mp hP1Hi)
                                              ((zOf hP2R).mp hP20)
                                  · ftactic =>
                                      have hk4 := qcsg_kind4_of_ne0123 hKind hKindLe hN0 hN1 hN2 hc
                                      let hp := fun h : QcsgSurfOk s =>
                                        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk4
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact F fun h => qaF hAxR hc (hp h).1
                                        · ftactic => exact F fun h => qaF hAyR hc (hp h).2.1
                                        · ftactic => exact F fun h => qaF hAzR hc (hp h).2.2.1
                                        · ftactic =>
                                            have hUn := hc; rename_i hAxB hAyB hAzB
                                            have hSqR := qcsg_torus_ax2_in_i64
                                              (bv64_quadAx_ok_qc hAxR hAxB)
                                              (bv64_quadAx_ok_qc hAyR hAyB)
                                              (bv64_quadAx_ok_qc hAzR hAzB)
                                            simp only [bv64_ofInt_mul_qc, bv64_ofInt_add_qc] at hUn
                                            exact F fun h => hUn
                                              ((bv64_ofInt_eq_iff_qc hSqR hR1).mpr (hp h).2.2.2.1)
                                        · ftactic =>
                                            exact F fun h => Int.not_le.mpr
                                              ((ltOf hP2R hR1).mp hc) (hp h).2.2.2.2.1
                                        · ftactic =>
                                            exact F fun h => Int.not_lt.mpr
                                              ((bv64_ofInt_sle_true_iff_qc hP1R hP2R).mp hc)
                                              (hp h).2.2.2.2.2.1
                                        · ftactic =>
                                            exact F fun h => Int.not_le.mpr
                                              ((ltOf hR8192 hP1R).mp hc) (hp h).2.2.2.2.2.2
                                        · ftactic =>
                                            have hP1Hi := hc; rename_i hAxB hAyB hAzB hUn hP2Lo hP12
                                            have hAxO := bv64_quadAx_ok_qc hAxR hAxB
                                            have hAyO := bv64_quadAx_ok_qc hAyR hAyB
                                            have hAzO := bv64_quadAx_ok_qc hAzR hAzB
                                            have hSqR := qcsg_torus_ax2_in_i64 hAxO hAyO hAzO
                                            simp only [bv64_ofInt_mul_qc, bv64_ofInt_add_qc] at hUn
                                            exact Ok1 <| qcsg_surfOk_torus hBase hk4 hAxO hAyO hAzO
                                              ((bv64_ofInt_eq_iff_qc hSqR hR1).mp hUn)
                                              ((bv64_ofInt_slt_false_iff_qc hP2R hR1).mp hP2Lo)
                                              ((bv64_ofInt_sle_false_iff_qc hP1R hP2R).mp hP12)
                                              ((bv64_ofInt_slt_false_iff_qc hR8192 hP1R).mp hP1Hi)
            · intro _Jsl _hJsl; sym =>
                fsteps_nogrp
                · ftactic =>
                    have hF3 := (bv64_ofNat_eq_iff_qc hFl (b := 3) (by decide)).mp hc
                    apply wp_join_group (ts := [])
                      (P := fun _ m3 => m = m3 ∧
                        (s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfCone))
                    · rintro _Jkc ⟨⟩ m3 ⟨rfl, hKindC⟩; sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hge := (bv64_ofInt_sle_true_iff_qc hHiR hLoR).mp hc
                            exact F fun hOk => by have := (hOk.2.2.2.2.2.2.2.2.2.2.2.1 hF3).2; omega
                        · ftactic =>
                            exact ⟨rfl, fun _ =>
                              ⟨hKindC, (bv64_ofInt_sle_false_iff_qc hHiR hLoR).mp hc⟩⟩
                    · intro _Jkc _hJkc; sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hn2B := hc; rename_i hn1B
                            have hn1 : s.kind ≠ qssiSurfCylinder := fun h =>
                              hn1B ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                            have hn2 : s.kind ≠ qssiSurfCone := fun h =>
                              hn2B ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                            exact F fun hOk => (hOk.2.2.2.2.2.2.2.2.2.2.2.1 hF3).1.elim hn1 hn2
                        · ftactic =>
                            exact ⟨rfl,
                              Or.inr ((bv64_ofNat_eq_iff_qc hKind (b := 2) (by decide)).mp hc)⟩
                        · ftactic =>
                            exact ⟨rfl,
                              Or.inl ((bv64_ofNat_eq_iff_qc hKind (b := 1) (by decide)).mp hc)⟩
                · ftactic =>
                    exact ⟨rfl, fun hF3 =>
                      absurd ((bv64_ofNat_eq_iff_qc hFl (by decide)).mpr hF3) hc⟩
      · intro _Jfl _hJfl; sym =>
          fsteps_nogrp
          · ftactic =>
              have hn3B := hc; rename_i hn1B
              have hn1 : s.flags ≠ 1 := fun h => hn1B ((bv64_ofNat_eq_iff_qc hFl (by decide)).mpr h)
              have hn3 : s.flags ≠ 3 := fun h => hn3B ((bv64_ofNat_eq_iff_qc hFl (by decide)).mpr h)
              exact F fun hOk => by
                rcases hOk.2.2.2.2.2.1 with h | h <;>
                  simp only [qcsgSurfActiveFlag, qcsgSurfFiniteSlabFlag] at h <;> omega
          · ftactic =>
              exact ⟨rfl, Or.inr ((bv64_ofNat_eq_iff_qc hFl (b := 3) (by decide)).mp hc)⟩
          · ftactic =>
              exact ⟨rfl, Or.inl ((bv64_ofNat_eq_iff_qc hFl (b := 1) (by decide)).mp hc)⟩
#assert_std3 brep_qcsg_check_surf_wp
/-- 2. FrameCalc V2.10 WP proof for `brep_qcsg_eval_surf_sign`. -/
public theorem brep_qcsg_eval_surf_sign_wp (Γ : Env)
    (hChk : Γ.Has "brep_qcsg_check_surf" brepQcsgCheckSurfSpec) :
    ∀ xs m Q X, brepQcsgEvalSurfSignSpec xs m Q X →
      Func.wp Γ brep_qcsg_eval_surf_sign.body xs m Q X := by
  dsimp [brep_qcsg_eval_surf_sign]; rintro ⟨sPtr, xBv, yBv, zBv, ⟨⟩⟩ m Q X ⟨s, hS, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0; have hRo := hS
  rcases hS with ⟨_, hKind, _, hInw, _, _, _, _, _, _, _, _, _, _, _, _,
    _, l1, _, l3, l4, l5, l6, l7, l8, l9, l10, l11, _, _, _, _⟩
  unfold Func.wp brep_qcsg_eval_surf_sign_body; apply wp_call_of_spec; apply hChk
  dsimp only [vals, Arg.val, brepQcsgCheckSurfSpec]; refine ⟨s, hRo, fun rc hrc hIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact fail2_eval_post (fun hOk => hc (hIff.mpr hOk.1)) hQ
    · ftactic => exact fail2_eval_post (fun hOk => bv64_bv_eval_fail_qc hc hOk.2.1) hQ
    · ftactic => exact fail2_eval_post (fun hOk => bv64_bv_eval_fail_qc hc hOk.2.2.1) hQ
    · ftactic => exact fail2_eval_post (fun hOk => bv64_bv_eval_fail_qc hc hOk.2.2.2) hQ
    ftactic =>
      have hZB := hc; rename_i hChk1 hXB hYB; have hSOk : QcsgSurfOk s := hIff.mp hChk1
      have hxOk := bv64_bv_eval_ok_qc hXB; have hyOk := bv64_bv_eval_ok_qc hYB
      have hzOk := bv64_bv_eval_ok_qc hZB
      have hAllOk : QcsgSurfOk s ∧ qcsgInEvalBound xBv.toInt ∧ qcsgInEvalBound yBv.toInt ∧
          qcsgInEvalBound zBv.toInt := ⟨hSOk, hxOk, hyOk, hzOk⟩
      have hRawR := qcsg_surfEvalRaw_in_i64 hSOk hxOk hyOk hzOk; have hR0 := qc_i64_zero
      have hXEq := (bv64_ofInt_toInt_eq_qc xBv).symm; have hYEq := (bv64_ofInt_toInt_eq_qc yBv).symm
      have hZEq := (bv64_ofInt_toInt_eq_qc zBv).symm
      have hXti := bv64_ofInt_toInt_qc (bv64_toInt_inRange_qc xBv)
      have hYti := bv64_ofInt_toInt_qc (bv64_toInt_inRange_qc yBv)
      have hZti := bv64_ofInt_toInt_qc (bv64_toInt_inRange_qc zBv)
      repeat (
        first
        | apply wp_add_vc | apply wp_load64_qc l1 | apply wp_load64_qc l3
        | apply wp_load64_qc l7 | apply wp_load64_qc l8 | apply wp_load64_qc l9
        | apply wp_load64_qc l10)
      let Pval : Tup Val [i64] → Mem 64 → Prop := fun (valV, ()) m1 =>
        m = m1 ∧ valV = BitVec.ofInt 64 (qcsgSurfEvalRaw s xBv.toInt yBv.toInt zBv.toInt)
      apply wp_join_group (ts := [i64]) (P := Pval)
      · rintro _Jc ⟨valV, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        let Psgn : Tup Val [i64] → Mem 64 → Prop := fun (sgnV, ()) m2 =>
          m = m2 ∧ sgnV = BitVec.ofInt 64
            (qcsgIntSign (qcsgSurfEvalRaw s xBv.toInt yBv.toInt zBv.toInt))
        apply wp_join_group (ts := [i64]) (P := Psgn)
        · rintro _Jc2 ⟨sgnV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          have ⟨hMem, hNe2⟩ :=
            qcsg_sign_ne2 (qcsg_evalSurfSign_cases s xBv.toInt yBv.toInt zBv.toInt)
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hI1 := (bv64_ofNat_eq_iff_qc hInw (by decide)).mp hc
                rw [show -BitVec.ofInt 64 (qcsgIntSign (qcsgSurfEvalRaw s xBv.toInt yBv.toInt
                    zBv.toInt)) = BitVec.ofInt 64 (qcsgEvalSurfSign s xBv.toInt yBv.toInt
                    zBv.toInt) by rw [bv64_neg_ofInt_qc]; unfold qcsgEvalSurfSign; simp [hI1]]
                exact hQ.val _ hMem ⟨fun _ => hAllOk, fun _ => hNe2⟩ (fun _ => rfl)
            · ftactic =>
                have hI0 : s.inward ≠ 1 := fun h =>
                  hc ((bv64_ofNat_eq_iff_qc hInw (by decide)).mpr h)
                rw [show BitVec.ofInt 64 (qcsgIntSign (qcsgSurfEvalRaw s xBv.toInt yBv.toInt
                    zBv.toInt)) = BitVec.ofInt 64 (qcsgEvalSurfSign s xBv.toInt yBv.toInt
                    zBv.toInt) by unfold qcsgEvalSurfSign; simp [hI0]]
                exact hQ.val _ hMem ⟨fun _ => hAllOk, fun _ => hNe2⟩ (fun _ => rfl)
        · intro _Jc2 _hJc2; sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt := (bv64_ofInt_slt_true_iff_qc hRawR hR0).mp hc
                exact ⟨rfl, by unfold qcsgIntSign; simp only [hlt, ↓reduceIte]; rfl⟩
            · ftactic =>
                have hge := (bv64_ofInt_slt_false_iff_qc hRawR hR0).mp hc
                apply wp_join_group (ts := [i64]) (P := Psgn)
                · rintro _J3 ⟨v, ⟨⟩⟩ m3 hP; exact _hJc2 (v, ()) m3 hP
                · intro _J3 _hJ3; sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hgt := (bv64_ofInt_slt_true_iff_qc hR0 hRawR).mp hc
                        exact ⟨rfl, by unfold qcsgIntSign; simp only [Int.not_lt.mpr hge, hgt,
                                         ↓reduceIte]; rfl⟩
                    · ftactic =>
                        have hle := (bv64_ofInt_slt_false_iff_qc hR0 hRawR).mp hc
                        exact ⟨rfl, by unfold qcsgIntSign; simp only [Int.not_lt.mpr hge,
                                         Int.not_lt.mpr hle, ↓reduceIte]; rfl⟩
      · intro _Jc _hJc; sym =>
          fsteps_nogrp
          · ftactic =>
              have hk0 := (bv64_ofNat_eq_iff_qc hKind (b := 0) (by decide)).mp hc
              refine ⟨rfl, ?_⟩; rw [hXEq, hYEq, hZEq]
              simp only [bv64_ofInt_mul_qc, bv64_ofInt_add_qc, hXti, hYti, hZti]
              unfold qcsgSurfEvalRaw; simp only [hk0, ↓reduceIte]
          · ftactic =>
              have hne0 : s.kind ≠ qssiSurfPlane := fun h =>
                hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
              sym =>
                fsteps_nogrp; ftactic => apply wp_load64_qc l4
                fsteps_nogrp; ftactic => apply wp_load64_qc l5
                fsteps_nogrp; ftactic => apply wp_load64_qc l6
                fsteps_nogrp; ftactic =>
                  apply wp_join_group (ts := [i64]) (P := Pval)
                  · rintro _J1 ⟨v, ⟨⟩⟩ m1 hP; exact _hJc (v, ()) m1 hP
                  · intro _J1 _hJ1; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk1 := (bv64_ofNat_eq_iff_qc hKind (b := 1) (by decide)).mp hc
                          refine ⟨rfl, ?_⟩; rw [hXEq, hYEq, hZEq]
                          simp only [bv64_ofInt_sub_qc, bv64_ofInt_mul_qc, bv64_ofInt_add_qc,
                            hXti, hYti, hZti]
                          unfold qcsgSurfEvalRaw; rw [hk1]; simp [qssiSurfPlane, qssiSurfCylinder]
                      · ftactic =>
                          have hne1 : s.kind ≠ qssiSurfCylinder := fun h =>
                            hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                          apply wp_join_group (ts := [i64]) (P := Pval)
                          · rintro _J2 ⟨v, ⟨⟩⟩ m2 hP; exact _hJ1 (v, ()) m2 hP
                          · intro _J2 _hJ2; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk2 :=
                                    (bv64_ofNat_eq_iff_qc hKind (b := 2) (by decide)).mp hc
                                  apply wp_load64_qc l11; sym =>
                                    fsteps_nogrp; ftactic =>
                                      refine ⟨rfl, ?_⟩; rw [hXEq, hYEq, hZEq]
                                      simp only [bv64_ofInt_sub_qc, bv64_ofInt_mul_qc,
                                        bv64_ofInt_add_qc, hXti, hYti, hZti]
                                      unfold qcsgSurfEvalRaw; rw [hk2]
                                      simp [qssiSurfPlane, qssiSurfCylinder, qssiSurfCone]
                              · ftactic =>
                                  have hne2 : s.kind ≠ qssiSurfCone := fun h =>
                                    hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                                  apply wp_join_group (ts := [i64]) (P := Pval)
                                  · rintro _J3 ⟨v, ⟨⟩⟩ m3 hP; exact _hJ2 (v, ()) m3 hP
                                  · intro _J3 _hJ3; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hk3 :=
                                            (bv64_ofNat_eq_iff_qc hKind (b := 3) (by decide)).mp hc
                                          refine ⟨rfl, ?_⟩; rw [hXEq, hYEq, hZEq]
                                          simp only [bv64_ofInt_sub_qc, bv64_ofInt_mul_qc,
                                            bv64_ofInt_add_qc, hXti, hYti, hZti]
                                          unfold qcsgSurfEvalRaw; rw [hk3]
                                          simp [qssiSurfPlane, qssiSurfCylinder, qssiSurfCone,
                                            qssiSurfSphere]
                                      · ftactic =>
                                          have hne3 : s.kind ≠ qssiSurfSphere := fun h =>
                                            hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                                          apply wp_load64_qc l11; sym =>
                                            fsteps_nogrp; ftactic =>
                                              refine ⟨rfl, ?_⟩; rw [hXEq, hYEq, hZEq,
                                                show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl]
                                              simp only [bv64_ofInt_sub_qc, bv64_ofInt_mul_qc,
                                                bv64_ofInt_add_qc, hXti, hYti, hZti]
                                              unfold qcsgSurfEvalRaw
                                              simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
#assert_std3 brep_qcsg_eval_surf_sign_wp
/-- 3. FrameCalc V2.10 WP proof for `brep_qcsg_eval_surf_grad`. -/
public theorem brep_qcsg_eval_surf_grad_wp (Γ : Env)
    (hSgn : Γ.Has "brep_qcsg_eval_surf_sign" brepQcsgEvalSurfSignSpec) :
    ∀ xs m Q X, brepQcsgEvalSurfGradSpec xs m Q X →
      Func.wp Γ brep_qcsg_eval_surf_grad.body xs m Q X := by
  dsimp [brep_qcsg_eval_surf_grad]
  rintro ⟨sPtr, xBv, yBv, zBv, outPtr, ⟨⟩⟩ m Q X ⟨s, R, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRo : QcsgSurfRoAt sPtr s m := qcsgSurfRoAt_frame hm hR
  rcases hRo with ⟨_, hKind, _, hInw, _, _, _, _, _, _, _, _, _, _, _, _,
    _, l1, _, l3, l4, l5, l6, l7, l8, l9, l10, l11, _, _, _, _⟩
  unfold Func.wp brep_qcsg_eval_surf_grad_body; apply wp_call_of_spec; apply hSgn
  dsimp only [vals, Arg.val, brepQcsgEvalSurfSignSpec]
  refine ⟨s, qcsgSurfRoAt_frame hm hR, fun sgnV hSgnCases hIff hVal => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_mut_post (fun hOk => (hIff.mpr hOk) hc) hQ
    ftactic =>
      have hNe2 : sgnV ≠ 2#64 := by assumption
      have hAllOk := hIff.mp hNe2; have ⟨hSOk, hxOk, hyOk, hzOk⟩ := hAllOk
      have hXEq : xBv = BitVec.ofInt 64 xBv.toInt := (bv64_ofInt_toInt_eq_qc xBv).symm
      have hYEq : yBv = BitVec.ofInt 64 yBv.toInt := (bv64_ofInt_toInt_eq_qc yBv).symm
      have hZEq : zBv = BitVec.ofInt 64 zBv.toInt := (bv64_ofInt_toInt_eq_qc zBv).symm
      let g := qcsgEvalSurfGrad s xBv.toInt yBv.toInt zBv.toInt
      have hSgnEq : sgnV = BitVec.ofInt 64 g.sign := by
        have hv := hVal hNe2
        have hs : g.sign = qcsgEvalSurfSign s xBv.toInt yBv.toInt zBv.toInt := by
          dsimp only [g, qcsgEvalSurfGrad]; split <;> rfl
        rw [hs]; exact hv
      obtain ⟨hgxR, hgyR, hgzR, hgsR⟩ := qcsg_evalSurfGrad_in_i64 hSOk hxOk hyOk hzOk
      obtain ⟨ok0, ok1, ok2, ok3, hm'⟩ := qcsgGradOutSlot_store g hgxR hgyR hgzR hgsR hm
      let g0 : Int × Int × Int :=
        if s.kind = qssiSurfPlane then (s.ax, s.ay, s.az)
        else if s.kind = qssiSurfCylinder then
          let dx := xBv.toInt - s.cx; let dy := yBv.toInt - s.cy; let dz := zBv.toInt - s.cz
          let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
          let dot := dx * s.ax + dy * s.ay + dz * s.az
          (sa * dx - dot * s.ax, sa * dy - dot * s.ay, sa * dz - dot * s.az)
        else if s.kind = qssiSurfCone then
          let dx := xBv.toInt - s.cx; let dy := yBv.toInt - s.cy; let dz := zBv.toInt - s.cz
          let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
          let dot := dx * s.ax + dy * s.ay + dz * s.az
          let kn2 := s.param1 * s.param1; let kd2 := s.param2 * s.param2
          let kSum := kd2 + kn2; let ksa := kd2 * sa
          (ksa * dx - kSum * dot * s.ax, ksa * dy - kSum * dot * s.ay, ksa * dz - kSum * dot * s.az)
        else if s.kind = qssiSurfSphere then
          (xBv.toInt - s.cx, yBv.toInt - s.cy, zBv.toInt - s.cz)
        else
          let dx := xBv.toInt - s.cx; let dy := yBv.toInt - s.cy; let dz := zBv.toInt - s.cz
          let d2 := dx * dx + dy * dy + dz * dz; let dot := dx * s.ax + dy * s.ay + dz * s.az
          let r2 := s.param1 * s.param1; let m2 := s.param2 * s.param2
          let sv := d2 + r2 - m2; let c0 := sv - 2 * r2; let c1 := 2 * r2 * dot
          (c0 * dx + c1 * s.ax, c0 * dy + c1 * s.ay, c0 * dz + c1 * s.az)
      let Pg0 : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (gxV, gyV, gzV, ()) m1 =>
        m = m1 ∧ gxV = BitVec.ofInt 64 g0.1 ∧ gyV = BitVec.ofInt 64 g0.2.1 ∧
        gzV = BitVec.ofInt 64 g0.2.2
      repeat (
        first
        | apply wp_add_vc | apply wp_load64_qc l1 | apply wp_load64_qc l3
        | apply wp_load64_qc l7 | apply wp_load64_qc l8 | apply wp_load64_qc l9)
      apply wp_join_group (ts := [i64, i64, i64]) (P := Pg0)
      · rintro _Jc ⟨gxV, gyV, gzV, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
        apply wp_join_group (ts := [i64, i64, i64]) (P := fun (fxV, fyV, fzV, ()) m2 =>
          m = m2 ∧ fxV = BitVec.ofInt 64 g.gx ∧ fyV = BitVec.ofInt 64 g.gy ∧
          fzV = BitVec.ofInt 64 g.gz)
        · rintro _Jc2 ⟨fxV, fyV, fzV, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl, rfl⟩
          apply wp_store64_qc ok0; apply wp_add_vc; apply wp_store64_qc ok1
          apply wp_add_vc; apply wp_store64_qc ok2; apply wp_add_vc
          apply wp_store64_qc_eq hSgnEq ok3
          exact wp_ret_c (hQ.val 1#64 _ (Or.inl rfl) ⟨fun _ => hAllOk, fun _ => rfl⟩
            (fun _ => hm') (fun h => absurd h (by decide)))
        · intro _Jc2 _hJc2; sym =>
            fsteps_nogrp
            · ftactic =>
                have hI1 := (bv64_ofNat_eq_iff_qc hInw (by decide)).mp hc
                refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                  (rw [bv64_neg_ofInt_qc]; dsimp only [g, g0, qcsgEvalSurfGrad];
                    simp only [hI1, ↓reduceIte])
            · ftactic =>
                have hI0 : s.inward ≠ 1 := fun h =>
                  hc ((bv64_ofNat_eq_iff_qc hInw (by decide)).mpr h)
                refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                  (dsimp only [g, g0, qcsgEvalSurfGrad]; simp only [hI0, ↓reduceIte])
      · intro _Jc _hJc; sym =>
          fsteps_nogrp
          · ftactic =>
              have hk0 := (bv64_ofNat_eq_iff_qc hKind (b := 0) (by decide)).mp hc
              exact ⟨rfl, by dsimp only [g0]; simp only [hk0, ↓reduceIte],
                by dsimp only [g0]; simp only [hk0, ↓reduceIte],
                by dsimp only [g0]; simp only [hk0, ↓reduceIte]⟩
          · ftactic =>
              have hne0 : s.kind ≠ qssiSurfPlane := fun h =>
                hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
              sym =>
                fsteps_nogrp; ftactic => apply wp_load64_qc l4
                fsteps_nogrp; ftactic => apply wp_load64_qc l5
                fsteps_nogrp; ftactic => apply wp_load64_qc l6
                fsteps_nogrp; ftactic =>
                  apply wp_join_group (ts := [i64, i64, i64]) (P := Pg0)
                  · rintro _J1 ⟨a, b, c, ⟨⟩⟩ m1 hP; exact _hJc (a, b, c, ()) m1 hP
                  · intro _J1 _hJ1; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hk1 := (bv64_ofNat_eq_iff_qc hKind (b := 1) (by decide)).mp hc
                          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                            (rw [hXEq, hYEq, hZEq]; simp only [bv64_ofInt_sub_qc, bv64_ofInt_mul_qc,
                              bv64_ofInt_add_qc]; dsimp only [g0]; rw [hk1]; simp)
                      · ftactic =>
                          have hne1 : s.kind ≠ qssiSurfCylinder := fun h =>
                            hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                          apply wp_join_group (ts := [i64, i64, i64]) (P := Pg0)
                          · rintro _J2 ⟨a, b, c, ⟨⟩⟩ m2 hP; exact _hJ1 (a, b, c, ()) m2 hP
                          · intro _J2 _hJ2; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk2 :=
                                    (bv64_ofNat_eq_iff_qc hKind (b := 2) (by decide)).mp hc
                                  apply wp_load64_qc l10; apply wp_add_vc; apply wp_load64_qc l11
                                  sym =>
                                    fsteps_nogrp; ftactic =>
                                      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                                        (rw [hXEq, hYEq, hZEq]; simp only [bv64_ofInt_sub_qc,
                                          bv64_ofInt_mul_qc, bv64_ofInt_add_qc];
                                          dsimp only [g0]; rw [hk2]; simp)
                              · ftactic =>
                                  have hne2 : s.kind ≠ qssiSurfCone := fun h =>
                                    hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                                  apply wp_join_group (ts := [i64, i64, i64]) (P := Pg0)
                                  · rintro _J3 ⟨a, b, c, ⟨⟩⟩ m3 hP; exact _hJ2 (a, b, c, ()) m3 hP
                                  · intro _J3 _hJ3; sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hk3 :=
                                            (bv64_ofNat_eq_iff_qc hKind (b := 3) (by decide)).mp hc
                                          refine ⟨rfl, ?_, ?_, ?_⟩
                                          · rw [hXEq]; simp only [bv64_ofInt_sub_qc]
                                            dsimp only [g0]; rw [hk3]; simp
                                          · rw [hYEq]; simp only [bv64_ofInt_sub_qc]
                                            dsimp only [g0]; rw [hk3]; simp
                                          · rw [hZEq]; simp only [bv64_ofInt_sub_qc]
                                            dsimp only [g0]; rw [hk3]; simp
                                      · ftactic =>
                                          have hne3 : s.kind ≠ qssiSurfSphere := fun h =>
                                            hc ((bv64_ofNat_eq_iff_qc hKind (by decide)).mpr h)
                                          apply wp_load64_qc l10; apply wp_add_vc
                                          apply wp_load64_qc l11; sym =>
                                            fsteps_nogrp; ftactic =>
                                              refine ⟨rfl, ?_, ?_, ?_⟩ <;>
                                                (rw [hXEq, hYEq, hZEq,
                                                  show (2 : BitVec 64) = BitVec.ofInt 64 2
                                                    from rfl];
                                                  simp only [bv64_ofInt_sub_qc, bv64_ofInt_mul_qc,
                                                    bv64_ofInt_add_qc]; dsimp only [g0];
                                                  simp only [hne0, hne1, hne2, hne3, ↓reduceIte])
#assert_std3 brep_qcsg_eval_surf_grad_wp
private theorem qcsg_slab_dot_bounds {s : QcsgSurfModel} {x y z : Int}
    (hs : QcsgSurfOk s) (hFl : s.flags = qcsgSurfFiniteSlabFlag)
    (hx : qcsgInEvalBound x) (hy : qcsgInEvalBound y) (hz : qcsgInEvalBound z) :
    let sa := s.ax * s.ax + s.ay * s.ay + s.az * s.az
    let dot := (x - s.cx) * s.ax + (y - s.cy) * s.ay + (z - s.cz) * s.az
    qcsgInI64Range dot ∧ qcsgInI64Range (s.zLo * sa) ∧ qcsgInI64Range (s.zHi * sa) := by
  obtain ⟨_, _, _, _, _, _, hcx, hcy, hcz, hlo, hhi, hSl, _, hCy, hCo, _, _⟩ := hs
  have ⟨hax, hay, haz⟩ : qcsgInQuadAxisBound s.ax ∧ qcsgInQuadAxisBound s.ay ∧
      qcsgInQuadAxisBound s.az :=
    (hSl hFl).1.elim (fun h => ⟨(hCy h).1, (hCy h).2.1, (hCy h).2.2.1⟩)
      (fun h => ⟨(hCo h).1, (hCo h).2.1, (hCo h).2.2.1⟩)
  unfold qcsgInEvalBound qcsgEvalBound qcsgInQuadAxisBound qcsgQuadAxisBound at *
  have hd := qc_dot3_le (a1 := x - s.cx) (a2 := y - s.cy) (a3 := z - s.cz)
    (A := 16384) (B := 32) (by omega) (by omega) (by omega) hax hay haz
  have hsa := qc_norm3_le hax hay haz
  have hL := qc_mul_le (a := s.zLo) (b := s.ax * s.ax + s.ay * s.ay + s.az * s.az)
    (A := 8192) (B := 3072) hlo (by omega)
  have hH := qc_mul_le (a := s.zHi) (b := s.ax * s.ax + s.ay * s.ay + s.az * s.az)
    (A := 8192) (B := 3072) hhi (by omega)
  exact ⟨qc_i64_of_abs hd (by decide), qc_i64_of_abs hL (by decide), qc_i64_of_abs hH (by decide)⟩
private theorem qcsg_foldl_take_step {surfs : List QcsgSurfModel} {x y z : Int} {i : Nat}
    (hi : i < surfs.length) :
    (surfs.take (i + 1)).foldl
        (fun acc s => qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z)) (-1) =
      qcsgCombineInterSign
        ((surfs.take i).foldl
          (fun acc s => qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z)) (-1))
        (qcsgEvalPrimSolidSign (surfs[i]'hi) x y z) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]; rfl
private theorem qcsg_foldl_cases (surfs : List QcsgSurfModel) (x y z : Int) (acc0 : Int)
    (h0 : acc0 = -1 ∨ acc0 = 0 ∨ acc0 = 1) :
    let v := surfs.foldl (fun acc s => qcsgCombineInterSign acc (qcsgEvalPrimSolidSign s x y z))
      acc0
    v = -1 ∨ v = 0 ∨ v = 1 := by
  induction surfs generalizing acc0 with
  | nil => exact h0
  | cons _ _ ih => exact ih _ (qcsg_combineInter_cases _ _)
/-- 4. FrameCalc V2.10 WP proof for `brep_qcsg_point_in_analytic_solid`. -/
public theorem brep_qcsg_point_in_analytic_solid_wp (Γ : Env)
    (hSgn : Γ.Has "brep_qcsg_eval_surf_sign" brepQcsgEvalSurfSignSpec) :
    ∀ xs m Q X, brepQcsgPointInAnalyticSolidSpec xs m Q X →
      Func.wp Γ brep_qcsg_point_in_analytic_solid.body xs m Q X := by
  dsimp [brep_qcsg_point_in_analytic_solid]
  rintro ⟨surfsPtr, nSurfsBv, xBv, yBv, zBv, ⟨⟩⟩ m Q X ⟨surfs, hArr, hNS, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0; have hLenLt := hArr.1
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have hMaxN : (4096 : BitVec 64).toNat = 4096 := rfl
  have hXEq : xBv = BitVec.ofInt 64 xBv.toInt := (bv64_ofInt_toInt_eq_qc xBv).symm
  have hYEq : yBv = BitVec.ofInt 64 yBv.toInt := (bv64_ofInt_toInt_eq_qc yBv).symm
  have hZEq : zBv = BitVec.ofInt 64 zBv.toInt := (bv64_ofInt_toInt_eq_qc zBv).symm
  unfold Func.wp brep_qcsg_point_in_analytic_solid_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have h0 : surfs.length = 0 := by
          have hn := congrArg BitVec.toNat hc; rw [hNS, h0N] at hn; exact hn
        exact fail2_eval_post (fun hOk => by have := hOk.1; omega) hQ
    · ftactic =>
        exact fail2_eval_post (fun hOk => by
          have := hOk.2.1; unfold qcsgMaxSurfs at this; omega) hQ
    · ftactic => exact fail2_eval_post (fun hOk => bv64_bv_eval_fail_qc hc hOk.2.2.1) hQ
    · ftactic => exact fail2_eval_post (fun hOk => bv64_bv_eval_fail_qc hc hOk.2.2.2.1) hQ
    · ftactic => exact fail2_eval_post (fun hOk => bv64_bv_eval_fail_qc hc hOk.2.2.2.2.1) hQ
    ftactic =>
      have hZB := hc; rename_i hNne0 hNleB hXB hYB
      have hNPos : 1 ≤ surfs.length := Classical.byContradiction fun h0 =>
        hNne0 (BitVec.eq_of_toNat_eq (by rw [hNS]; change surfs.length = 0; omega))
      have hNLe : surfs.length ≤ qcsgMaxSurfs := by unfold qcsgMaxSurfs; omega
      have hxOk := bv64_bv_eval_ok_qc hXB; have hyOk := bv64_bv_eval_ok_qc hYB
      have hzOk := bv64_bv_eval_ok_qc hZB
      floop_inv
        (inv := fun (accV, iBv, ()) ml =>
          m = ml ∧ iBv.toNat ≤ surfs.length ∧ accV = BitVec.ofInt 64 ((surfs.take iBv.toNat).foldl
            (fun a s => qcsgCombineInterSign a (qcsgEvalPrimSolidSign s xBv.toInt yBv.toInt
              zBv.toInt)) (-1)) ∧
          ∀ (k : Nat) (hk : k < surfs.length), k < iBv.toNat → QcsgSurfOk (surfs[k]'hk))
        (μ := fun (_, iBv, ()) => surfs.length - iBv.toNat)
      · fjump
        exact ⟨rfl, by omega, rfl, fun _ _ hk => by omega⟩
      · rename_i ih hiLe hAccEq hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : iBv.toNat < surfs.length := by omega
              have hi1Nat : (iBv + 1#64).toNat = iBv.toNat + 1 :=
                bv64_add1_toNat_qc (x := iBv) (by omega)
              have hSi := qcsgSurfRoArrayAt_at_bv hArr iBv hiLt; let si := surfs[iBv.toNat]'hiLt
              apply wp_call_of_spec; apply hSgn
              dsimp only [vals, Arg.val, brepQcsgEvalSurfSignSpec]
              refine ⟨si, hSi, fun sgV hSgC hSgIff hSgVal => ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact fail2_eval_post (fun hOk =>
                      (hSgIff.mpr ⟨hOk.2.2.2.2.2 iBv.toNat hiLt, hxOk, hyOk, hzOk⟩) hc) hQ
                ftactic =>
                  have hSgNe2 : sgV ≠ 2#64 := by assumption
                  have hSiOk : QcsgSurfOk si := (hSgIff.mp hSgNe2).1
                  have hSgEq : sgV = BitVec.ofInt 64
                      (qcsgEvalSurfSign si xBv.toInt yBv.toInt zBv.toInt) := hSgVal hSgNe2
                  rcases hSi with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFlLt,
                    _, _, _, _, l4, l5, l6, l7, l8, l9, _, _, l12, l13, _, l15⟩
                  let Psg : Tup Val [i64] → Mem 64 → Prop := fun (sgFin, ()) m1 =>
                    m = m1 ∧ sgFin = BitVec.ofInt 64
                      (qcsgEvalPrimSolidSign si xBv.toInt yBv.toInt zBv.toInt)
                  apply wp_join_group (ts := [i64]) (P := Psg)
                  · rintro _Jc ⟨sgFin, ⟨⟩⟩ m1 ⟨rfl, hSgFinEq⟩
                    let accI := (surfs.take iBv.toNat).foldl
                      (fun a s => qcsgCombineInterSign a
                        (qcsgEvalPrimSolidSign s xBv.toInt yBv.toInt zBv.toInt)) (-1)
                    let primI := qcsgEvalPrimSolidSign si xBv.toInt yBv.toInt zBv.toInt
                    have hAccC := qcsg_foldl_cases (surfs.take iBv.toNat) xBv.toInt yBv.toInt
                      zBv.toInt (-1) (Or.inl rfl)
                    have hPrimC := qcsg_primSolidSign_cases si xBv.toInt yBv.toInt zBv.toInt
                    have hAccR : qcsgInI64Range accI := qcsg_sign_i64 hAccC
                    have hPrimR : qcsgInI64Range primI := qcsg_sign_i64 hPrimC
                    have hR0 : qcsgInI64Range 0 := by unfold qcsgInI64Range; omega
                    have hR1 : qcsgInI64Range 1 := by unfold qcsgInI64Range; omega
                    let Pnext : Tup Val [i64] → Mem 64 → Prop := fun (accNext, ()) m2 =>
                      m = m2 ∧ accNext = BitVec.ofInt 64 (qcsgCombineInterSign accI primI)
                    apply wp_join_group (ts := [i64]) (P := Pnext)
                    · rintro _Jc2 ⟨accNext, ⟨⟩⟩ m2 ⟨rfl, hNextEq⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            change surfs.length - (iBv + 1#64).toNat <
                              surfs.length - iBv.toNat; omega
                        · ftactic =>
                            refine ⟨rfl, by change (iBv + 1#64).toNat ≤ surfs.length; omega,
                              ?_, fun k hk hkl => ?_⟩
                            · change accNext = BitVec.ofInt 64
                                ((surfs.take (iBv + 1#64).toNat).foldl _ (-1))
                              dsimp only [accI, primI] at hNextEq
                              rw [hNextEq, hi1Nat, qcsg_foldl_take_step hiLt]
                            · have hkl' : k < (iBv + 1#64).toNat := hkl
                              by_cases hkeq : k = iBv.toNat
                              · subst hkeq; exact hSiOk
                              · exact hPrev k hk (by omega)
                    · intro _Jc2 _hJc2; rw [hAccEq, hSgFinEq]; sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have h1 := (bv64_ofInt_eq_iff_qc hAccR hR1).mp hc
                            exact ⟨rfl, by unfold qcsgCombineInterSign
                                           simp only [h1, true_or, ↓reduceIte]; rfl⟩
                        · ftactic =>
                            have h1 := (bv64_ofInt_eq_iff_qc hPrimR hR1).mp hc
                            exact ⟨rfl, by unfold qcsgCombineInterSign
                                           simp only [h1, or_true, ↓reduceIte]; rfl⟩
                        · ftactic =>
                            have hnpB := hc; rename_i hnaB
                            have hna : accI ≠ 1 := fun h =>
                              hnaB ((bv64_ofInt_eq_iff_qc hAccR hR1).mpr h)
                            have hnp : primI ≠ 1 := fun h =>
                              hnpB ((bv64_ofInt_eq_iff_qc hPrimR hR1).mpr h)
                            apply wp_join_group (ts := [i64]) (P := Pnext)
                            · rintro _J3 ⟨v, ⟨⟩⟩ m3 hP; exact _hJc2 (v, ()) m3 hP
                            · intro _J3 _hJ3; sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have h0 := (bv64_ofInt_eq_zero_iff_qc hAccR).mp hc
                                    exact ⟨rfl, by unfold qcsgCombineInterSign
                                                   simp only [h0, hnp, true_or, ↓reduceIte]; simp⟩
                                · ftactic =>
                                    have h0 := (bv64_ofInt_eq_zero_iff_qc hPrimR).mp hc
                                    exact ⟨rfl, by unfold qcsgCombineInterSign
                                                   simp only [hna, h0, or_true, ↓reduceIte]; simp⟩
                                · ftactic =>
                                    have hnp0B := hc; rename_i hna0B
                                    have hna0 : accI ≠ 0 := fun h =>
                                      hna0B ((bv64_ofInt_eq_zero_iff_qc hAccR).mpr h)
                                    have hnp0 : primI ≠ 0 := fun h =>
                                      hnp0B ((bv64_ofInt_eq_zero_iff_qc hPrimR).mpr h)
                                    exact ⟨rfl, by unfold qcsgCombineInterSign
                                                   simp only [hna, hnp, hna0, hnp0, or_self,
                                                     ↓reduceIte]; rfl⟩
                  · intro _Jc _hJc
                    sym =>
                      fsteps_nogrp; ftactic => apply wp_load64_qc l15
                      fsteps_nogrp
                      · ftactic =>
                          have hF3 : si.flags = qcsgSurfFiniteSlabFlag :=
                            (bv64_ofNat_eq_iff_qc hFlLt (b := 3) (by decide)).mp hc
                          obtain ⟨hDotR, hLoR, hHiR⟩ :=
                            qcsg_slab_dot_bounds hSiOk hF3 hxOk hyOk hzOk
                          let sgI := qcsgEvalSurfSign si xBv.toInt yBv.toInt zBv.toInt
                          let slI := qcsgSurfSlabSign si xBv.toInt yBv.toInt zBv.toInt
                          have hSgC0 := qcsg_evalSurfSign_cases si xBv.toInt yBv.toInt zBv.toInt
                          have hSlC0 := qcsg_slabSign_cases si xBv.toInt yBv.toInt zBv.toInt
                          have hSgR : qcsgInI64Range sgI := qcsg_sign_i64 hSgC0
                          have hSlR : qcsgInI64Range slI := qcsg_sign_i64 hSlC0
                          have hR0 := qc_i64_zero
                          have hR1 : qcsgInI64Range 1 := by unfold qcsgInI64Range; omega
                          sym =>
                            fsteps_nogrp; ftactic => apply wp_load64_qc l4
                            fsteps_nogrp; ftactic => apply wp_load64_qc l5
                            fsteps_nogrp; ftactic => apply wp_load64_qc l6
                            fsteps_nogrp; ftactic => apply wp_load64_qc l7
                            fsteps_nogrp; ftactic => apply wp_load64_qc l8
                            fsteps_nogrp; ftactic => apply wp_load64_qc l9
                            fsteps_nogrp; ftactic => apply wp_load64_qc l12
                            fsteps_nogrp; ftactic => apply wp_load64_qc l13
                            fsteps_nogrp; ftactic =>
                              let Psl : Tup Val [i64] → Mem 64 → Prop := fun (slV, ()) m2 =>
                                m = m2 ∧ slV = BitVec.ofInt 64 slI
                              apply wp_join_group (ts := [i64]) (P := Psl)
                              · rintro _Jc3 ⟨slV, ⟨⟩⟩ m2 ⟨rfl, hSlEq⟩
                                rw [hSgEq, hSlEq]; apply wp_join_group (ts := [i64]) (P := Psg)
                                · rintro _J4 ⟨v, ⟨⟩⟩ m4 hP; exact _hJc (v, ()) m4 hP
                                · intro _J4 _hJ4; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have h1 := (bv64_ofInt_eq_iff_qc hSgR hR1).mp hc
                                        dsimp only [sgI] at h1
                                        exact ⟨rfl, by
                                          unfold qcsgEvalPrimSolidSign qcsgCombineInterSign
                                          simp only [hF3, h1, true_or, ↓reduceIte]; rfl⟩
                                    · ftactic =>
                                        have h1 := (bv64_ofInt_eq_iff_qc hSlR hR1).mp hc
                                        dsimp only [slI] at h1
                                        exact ⟨rfl, by
                                          unfold qcsgEvalPrimSolidSign qcsgCombineInterSign
                                          simp only [hF3, h1, or_true, ↓reduceIte]; rfl⟩
                                    · ftactic =>
                                        have hn2B := hc; rename_i hn1B
                                        have hn1 : sgI ≠ 1 := fun h =>
                                          hn1B ((bv64_ofInt_eq_iff_qc hSgR hR1).mpr h)
                                        have hn2 : slI ≠ 1 := fun h =>
                                          hn2B ((bv64_ofInt_eq_iff_qc hSlR hR1).mpr h)
                                        dsimp only [sgI] at hn1; dsimp only [slI] at hn2
                                        apply wp_join_group (ts := [i64]) (P := Psg)
                                        · rintro _J5 ⟨v, ⟨⟩⟩ m5 hP; exact _hJ4 (v, ()) m5 hP
                                        · intro _J5 _hJ5; sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have h0 := (bv64_ofInt_eq_zero_iff_qc hSgR).mp hc
                                                dsimp only [sgI] at h0
                                                exact ⟨rfl, by unfold qcsgEvalPrimSolidSign
                                                                 qcsgCombineInterSign
                                                               simp only [hF3, hn2, h0, true_or,
                                                                 ↓reduceIte]; simp⟩
                                            · ftactic =>
                                                have h0 := (bv64_ofInt_eq_zero_iff_qc hSlR).mp hc
                                                dsimp only [slI] at h0
                                                exact ⟨rfl, by unfold qcsgEvalPrimSolidSign
                                                                 qcsgCombineInterSign
                                                               simp only [hF3, hn1, h0, or_true,
                                                                 ↓reduceIte]; simp⟩
                                            · ftactic =>
                                                have hn4B := hc; rename_i hn3B
                                                have hn3 : sgI ≠ 0 := fun h =>
                                                  hn3B ((bv64_ofInt_eq_zero_iff_qc hSgR).mpr h)
                                                have hn4 : slI ≠ 0 := fun h =>
                                                  hn4B ((bv64_ofInt_eq_zero_iff_qc hSlR).mpr h)
                                                dsimp only [sgI] at hn3; dsimp only [slI] at hn4
                                                exact ⟨rfl, by unfold qcsgEvalPrimSolidSign
                                                                 qcsgCombineInterSign
                                                               simp only [hF3, hn1, hn2, hn3, hn4,
                                                                 or_self, ↓reduceIte]; rfl⟩
                              · intro _Jc3 _hJc3; rw [hXEq, hYEq, hZEq]
                                simp only [bv64_ofInt_sub_qc, bv64_ofInt_mul_qc, bv64_ofInt_add_qc]
                                let dotI := (xBv.toInt - si.cx) * si.ax +
                                  (yBv.toInt - si.cy) * si.ay + (zBv.toInt - si.cz) * si.az
                                let saI := si.ax * si.ax + si.ay * si.ay + si.az * si.az
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hlt := (bv64_ofInt_slt_true_iff_qc hDotR hLoR).mp hc
                                      exact ⟨rfl, by dsimp only [slI, qcsgSurfSlabSign]
                                                     simp only [hlt, true_or, ↓reduceIte]; rfl⟩
                                  · ftactic =>
                                      have hgt := (bv64_ofInt_slt_true_iff_qc hHiR hDotR).mp hc
                                      exact ⟨rfl, by dsimp only [slI, qcsgSurfSlabSign]
                                                     simp only [hgt, or_true, ↓reduceIte]; rfl⟩
                                  · ftactic =>
                                      have hleB := hc; rename_i hgeB
                                      have hge := (bv64_ofInt_slt_false_iff_qc hDotR hLoR).mp hgeB
                                      have hle := (bv64_ofInt_slt_false_iff_qc hHiR hDotR).mp hleB
                                      have hn1 : ¬ dotI < si.zLo * saI := by
                                        dsimp only [dotI, saI]; omega
                                      have hn2 : ¬ si.zHi * saI < dotI := by
                                        dsimp only [dotI, saI]; omega
                                      dsimp only [dotI, saI] at hn1 hn2
                                      apply wp_join_group (ts := [i64]) (P := Psl)
                                      · rintro _J4 ⟨v, ⟨⟩⟩ m4 hP; exact _hJc3 (v, ()) m4 hP
                                      · intro _J4 _hJ4; sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have heq := (bv64_ofInt_eq_iff_qc hDotR hLoR).mp hc
                                              exact ⟨rfl, by dsimp only [slI, qcsgSurfSlabSign]
                                                             simp only [hn1, hn2, or_self,
                                                               ↓reduceIte]; simp only [heq,
                                                               true_or, ↓reduceIte]; rfl⟩
                                          · ftactic =>
                                              have heq := (bv64_ofInt_eq_iff_qc hDotR hHiR).mp hc
                                              exact ⟨rfl, by dsimp only [slI, qcsgSurfSlabSign]
                                                             simp only [hn1, hn2, or_self,
                                                               ↓reduceIte]; simp only [heq,
                                                               or_true, ↓reduceIte]; rfl⟩
                                          · ftactic =>
                                              have hne2B := hc; rename_i hne1B
                                              have hne1 : dotI ≠ si.zLo * saI := fun h =>
                                                hne1B ((bv64_ofInt_eq_iff_qc hDotR hLoR).mpr h)
                                              have hne2 : dotI ≠ si.zHi * saI := fun h =>
                                                hne2B ((bv64_ofInt_eq_iff_qc hDotR hHiR).mpr h)
                                              dsimp only [dotI, saI] at hne1 hne2
                                              exact ⟨rfl, by dsimp only [slI, qcsgSurfSlabSign]
                                                             simp only [hn1, hn2, hne1, hne2,
                                                               or_self, ↓reduceIte]; rfl⟩
                      · ftactic =>
                          have hNF3 : si.flags ≠ qcsgSurfFiniteSlabFlag := fun h =>
                            hc ((bv64_ofNat_eq_iff_qc hFlLt (by decide)).mpr h)
                          exact ⟨rfl, by rw [hSgEq]; unfold qcsgEvalPrimSolidSign
                                         simp only [hNF3, ↓reduceIte]⟩
          · ftactic =>
              have hiEq : iBv.toNat = surfs.length := by omega
              have hFinEq : accV = BitVec.ofInt 64
                  (qcsgPointInAnalyticSolid surfs xBv.toInt yBv.toInt zBv.toInt) := by
                rw [hAccEq, hiEq, List.take_length]; rfl
              have hAllOk : 1 ≤ surfs.length ∧ surfs.length ≤ qcsgMaxSurfs ∧
                  qcsgInEvalBound xBv.toInt ∧ qcsgInEvalBound yBv.toInt ∧
                  qcsgInEvalBound zBv.toInt ∧
                  ∀ (k : Nat) (hk : k < surfs.length), QcsgSurfOk (surfs[k]'hk) :=
                ⟨hNPos, hNLe, hxOk, hyOk, hzOk, fun k hk => hPrev k hk (by omega)⟩
              have ⟨hMem, hNe2⟩ := qcsg_sign_ne2 (qcsg_foldl_cases surfs xBv.toInt yBv.toInt
                zBv.toInt (-1) (Or.inl rfl))
              rw [hFinEq]; exact hQ.val _ hMem ⟨fun _ => hAllOk, fun _ => hNe2⟩ (fun _ => rfl)
#assert_std3 brep_qcsg_point_in_analytic_solid_wp

/-! ## 3. Exact Plane–Quadric SSI Classifier WP (`5a`, `5b`, `5c`, `5`) & Shared `array64` Store -/
public theorem bv64_ofInt_eq_0_iff_qc {v : Int} (hv : qcsgInI64Range v) :
    BitVec.ofInt 64 v = (0 : BitVec 64) ↔ v = 0 := bv64_ofInt_eq_zero_iff_qc hv
public theorem bv64_ofInt_slt_0_true_qc {v : Int} (hv : qcsgInI64Range v) :
    (BitVec.ofInt 64 v).slt (0 : BitVec 64) = true ↔ v < 0 :=
  bv64_ofInt_slt_true_iff_qc hv qc_i64_zero
public theorem bv64_ofInt_slt_0_false_qc {v : Int} (hv : qcsgInI64Range v) :
    (BitVec.ofInt 64 v).slt (0 : BitVec 64) = false ↔ 0 ≤ v :=
  bv64_ofInt_slt_false_iff_qc hv qc_i64_zero
public theorem bv64_0_slt_ofInt_true_qc {v : Int} (hv : qcsgInI64Range v) :
    (0 : BitVec 64).slt (BitVec.ofInt 64 v) = true ↔ 0 < v :=
  bv64_ofInt_slt_true_iff_qc qc_i64_zero hv
public theorem bv64_0_slt_ofInt_false_qc {v : Int} (hv : qcsgInI64Range v) :
    (0 : BitVec 64).slt (BitVec.ofInt 64 v) = false ↔ v ≤ 0 :=
  bv64_ofInt_slt_false_iff_qc qc_i64_zero hv
/-- Exact 16-word BitVec encoding of `QcsgSsiResultModel` for `QcsgSsiResultAt`. -/
@[expose] public def qcsgSsiWords (r : QcsgSsiResultModel) : List (BitVec 64) :=
  [BitVec.ofNat 64 r.ssiKind, BitVec.ofInt 64 r.sameSense, BitVec.ofInt 64 r.algDeg,
   BitVec.ofInt 64 r.disc, BitVec.ofInt 64 r.cA, BitVec.ofInt 64 r.cB, BitVec.ofInt 64 r.cC,
   BitVec.ofInt 64 r.cD, BitVec.ofInt 64 r.cE, BitVec.ofInt 64 r.cF, BitVec.ofNat 64 r.surfA,
   BitVec.ofNat 64 r.surfB, BitVec.ofInt 64 r.aux0, BitVec.ofInt 64 r.aux1,
   BitVec.ofNat 64 r.isTangent, BitVec.ofNat 64 r.pad]
/-- Bundled `i64`/`u64` representability + 16-word equality for `BrepQcsgSsiResult`. -/
@[expose] public def QcsgSsiOk (r : QcsgSsiResultModel) (ws : List (BitVec 64)) : Prop :=
  QcsgSsiResultInRange r ∧ ws = qcsgSsiWords r
public theorem qcsg_ssi_ok_mk {k sa sb tan : Nat} {ss deg d cA cB cC cE cF a0 a1 : Int}
    {ws : List (BitVec 64)}
    (hk : k < 2 ^ 64) (hss : qcsgInI64Range ss) (hdeg : qcsgInI64Range deg)
    (hd : qcsgInI64Range d) (hA : qcsgInI64Range cA) (hB : qcsgInI64Range cB)
    (hC : qcsgInI64Range cC) (hE : qcsgInI64Range cE) (hF : qcsgInI64Range cF)
    (hsa : sa < 2 ^ 64) (hsb : sb < 2 ^ 64)
    (ha0 : qcsgInI64Range a0) (ha1 : qcsgInI64Range a1) (htan : tan < 2 ^ 64)
    (hWs : ws = [BitVec.ofNat 64 k, BitVec.ofInt 64 ss, BitVec.ofInt 64 deg, BitVec.ofInt 64 d,
      BitVec.ofInt 64 cA, BitVec.ofInt 64 cB, BitVec.ofInt 64 cC, 0, BitVec.ofInt 64 cE,
      BitVec.ofInt 64 cF, BitVec.ofNat 64 sa, BitVec.ofNat 64 sb, BitVec.ofInt 64 a0,
      BitVec.ofInt 64 a1, BitVec.ofNat 64 tan, 0]) :
    QcsgSsiOk (QcsgSsiResultModel.mk k ss deg d cA cB cC 0 cE cF sa sb a0 a1 tan 0) ws :=
  ⟨⟨hk, hss, hdeg, hd, hA, hB, hC, qc_i64_zero, hE, hF, hsa, hsb, ha0, ha1, htan,
    by dsimp only; decide⟩, hWs⟩
/-- Opaque `array64 p ws ⋆ R` wrapper hiding the output buffer from `fsteps_nogrp` unpacking. -/
public structure QcSsiMem (p : BitVec 64) (ws : List (BitVec 64)) (R : Mem 64 → Prop)
    (m : Mem 64) : Prop where
  val : (array64 p ws ⋆ R) m
private theorem wp_ssi_st_i {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {p off : BitVec 64} {i : Nat} {xs : List (BitVec 64)} {av : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hi : i < xs.length) (hoff : off = BitVec.ofNat 64 (8 * i)) (hm : QcSsiMem p xs R m)
    (hk : ∀ m', QcSsiMem p (xs.set i av.val) R m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + off)) k) m := by
  have ⟨ok, hm'⟩ := store_array64 (i := i) av.val hi hm.val
  rw [← hoff] at ok hm'; exact ⟨ok, hk _ ⟨hm'⟩⟩
section SsiStores
variable {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
  {p w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64}
  {av : Arg Val i64} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
public theorem wp_s0 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [av.val,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var p) k) m := by
  have ⟨ok, hm'⟩ := store_array64 (i := 0) av.val (by simp) hm.val
  simp only [Nat.mul_zero, BitVec.add_zero] at ok hm'; exact ⟨ok, hk _ ⟨hm'⟩⟩
public theorem wp_s1 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,av.val,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 8)) k) m :=
  wp_ssi_st_i (i := 1) (by simp) rfl hm hk
public theorem wp_s2 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,av.val,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 16)) k) m :=
  wp_ssi_st_i (i := 2) (by simp) rfl hm hk
public theorem wp_s3 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,av.val,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 24)) k) m :=
  wp_ssi_st_i (i := 3) (by simp) rfl hm hk
public theorem wp_s4 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,av.val,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 32)) k) m :=
  wp_ssi_st_i (i := 4) (by simp) rfl hm hk
public theorem wp_s5 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,av.val,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 40)) k) m :=
  wp_ssi_st_i (i := 5) (by simp) rfl hm hk
public theorem wp_s6 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,av.val,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 48)) k) m :=
  wp_ssi_st_i (i := 6) (by simp) rfl hm hk
private theorem wp_s7 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,av.val,w8,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 56)) k) m :=
  wp_ssi_st_i (i := 7) (by simp) rfl hm hk
private theorem wp_s8 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,av.val,w9,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 64)) k) m :=
  wp_ssi_st_i (i := 8) (by simp) rfl hm hk
public theorem wp_s9 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,av.val,w10,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 72)) k) m :=
  wp_ssi_st_i (i := 9) (by simp) rfl hm hk
private theorem wp_s10 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,av.val,w11,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 80)) k) m :=
  wp_ssi_st_i (i := 10) (by simp) rfl hm hk
private theorem wp_s11 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,av.val,w12,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 88)) k) m :=
  wp_ssi_st_i (i := 11) (by simp) rfl hm hk
public theorem wp_s12 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,av.val,w13,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 96)) k) m :=
  wp_ssi_st_i (i := 12) (by simp) rfl hm hk
public theorem wp_s13 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,av.val,w14,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 104)) k) m :=
  wp_ssi_st_i (i := 13) (by simp) rfl hm hk
public theorem wp_s14 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,av.val,w15] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 112)) k) m :=
  wp_ssi_st_i (i := 14) (by simp) rfl hm hk
private theorem wp_s15 (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,av.val] R m' →
      wp Γ Q X k m') : wp Γ Q X (Expr.store (t := i64) av (Arg.var (p + 120)) k) m :=
  wp_ssi_st_i (i := 15) (by simp) rfl hm hk
public abbrev qcsgStOff {rs : List Ty} (p off : BitVec 64) (v : Arg Val i64)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p, Arg.imm off, ())) fun q =>
    Expr.store (t := i64) v (Arg.var q.fst) k
private theorem wp_s16_init {sa sb saV sbV : BitVec 64}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v12 v13 v14 v15 : Arg Val i64}
    (hSa : ∀ m', QcSsiMem p [v0.val,v1.val,v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,
      v8.val,v9.val,w10,w11,w12,w13,w14,w15] R m' → loadVal m' i64 sa = some saV)
    (hSb : ∀ m', QcSsiMem p [v0.val,v1.val,v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,
      v8.val,v9.val,saV,w11,w12,w13,w14,w15] R m' → loadVal m' i64 sb = some sbV)
    (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [v0.val,v1.val,v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,
      v8.val,v9.val,saV,sbV,v12.val,v13.val,v14.val,v15.val] R m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) v0 (Arg.var p)
      (qcsgStOff p 8 v1 (qcsgStOff p 16 v2 (qcsgStOff p 24 v3 (qcsgStOff p 32 v4
      (qcsgStOff p 40 v5 (qcsgStOff p 48 v6 (qcsgStOff p 56 v7 (qcsgStOff p 64 v8
      (qcsgStOff p 72 v9
      (Expr.load i64 (Arg.var sa) fun lsa => qcsgStOff p 80 (Arg.var lsa)
      (Expr.load i64 (Arg.var sb) fun lsb => qcsgStOff p 88 (Arg.var lsb)
      (qcsgStOff p 96 v12 (qcsgStOff p 104 v13 (qcsgStOff p 112 v14
      (qcsgStOff p 120 v15 k)))))))))))))))) m :=
  wp_s0 hm fun _ hm => wp_s1 hm fun _ hm => wp_s2 hm fun _ hm => wp_s3 hm fun _ hm =>
  wp_s4 hm fun _ hm => wp_s5 hm fun _ hm => wp_s6 hm fun _ hm => wp_s7 hm fun _ hm =>
  wp_s8 hm fun _ hm => wp_s9 hm fun _ hm => wp_load64_qc (hSa _ hm) (wp_s10 hm fun _ hm =>
  wp_load64_qc (hSb _ hm) (wp_s11 hm fun _ hm => wp_s12 hm fun _ hm => wp_s13 hm fun _ hm =>
  wp_s14 hm fun _ hm => wp_s15 hm hk))
public theorem wp_s16_init_direct
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Arg Val i64}
    (hm : QcSsiMem p [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15] R m)
    (hk : ∀ m', QcSsiMem p [v0.val,v1.val,v2.val,v3.val,v4.val,v5.val,v6.val,v7.val,
      v8.val,v9.val,v10.val,v11.val,v12.val,v13.val,v14.val,v15.val] R m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) v0 (Arg.var p)
      (qcsgStOff p 8 v1 (qcsgStOff p 16 v2 (qcsgStOff p 24 v3 (qcsgStOff p 32 v4
      (qcsgStOff p 40 v5 (qcsgStOff p 48 v6 (qcsgStOff p 56 v7 (qcsgStOff p 64 v8
      (qcsgStOff p 72 v9 (qcsgStOff p 80 v10 (qcsgStOff p 88 v11 (qcsgStOff p 96 v12
      (qcsgStOff p 104 v13 (qcsgStOff p 112 v14 (qcsgStOff p 120 v15 k)))))))))))))))) m :=
  wp_s0 hm fun _ hm => wp_s1 hm fun _ hm => wp_s2 hm fun _ hm => wp_s3 hm fun _ hm =>
  wp_s4 hm fun _ hm => wp_s5 hm fun _ hm => wp_s6 hm fun _ hm => wp_s7 hm fun _ hm =>
  wp_s8 hm fun _ hm => wp_s9 hm fun _ hm => wp_s10 hm fun _ hm => wp_s11 hm fun _ hm =>
  wp_s12 hm fun _ hm => wp_s13 hm fun _ hm => wp_s14 hm fun _ hm => wp_s15 hm hk
end SsiStores
local macro "qst " s:ident : tactic => do
  let h := Lean.mkIdent `hm; let m := Lean.mkIdent `m
  `(tactic| (apply $s $h; clear $h; intro $m $h))
local macro "qsta " s:ident : tactic => do
  let h := Lean.mkIdent `hm; let m := Lean.mkIdent `m
  `(tactic| (apply wp_add_vc; apply $s $h; clear $h; intro $m $h))
public theorem qcsgSsiSlot_to_arr {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QcsgSsiResultSlot p ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = 16 ∧ QcSsiMem p ws R m := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  exact ⟨ws, hlen, ⟨sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩⟩⟩
public theorem qcsg_ssi_finish1 {outPtr : BitVec 64} {res : QcsgSsiResultModel}
    {ws : List (BitVec 64)} {R : Mem 64 → Prop} {Q : Cont [i64]} {m' : Mem 64}
    (hm : QcSsiMem outPtr ws R m') (hOk : QcsgSsiOk res ws)
    (hQ : QcHoldQ (∀ m1, (QcsgSsiResultAt outPtr res ⋆ R) m1 → Q (1#64, ()) m1)) :
    Q (1#64, ()) m' := by
  rcases hOk with ⟨⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15⟩, hEq⟩
  have hm' := hm.val; rw [hEq] at hm'; obtain ⟨ma, mb, hu, hdj, ha, hb⟩ := sep_iff.mp hm'
  exact hQ.val m' (sep_iff.mpr ⟨ma, mb, hu, hdj,
    ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, ha⟩, hb⟩)
private theorem qcsg_ro_id1 {p sa sb : BitVec 64} {pl q : QcsgSurfModel} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : QcSsiMem p ws R m)
    (hR : ∀ mR, R mR → QcsgSurfRoAt sa pl mR ∧ QcsgSurfRoAt sb q mR) :
    loadVal m i64 sa = some (BitVec.ofNat 64 pl.surfId) :=
  (qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem qcsg_ro_id2 {p sa sb : BitVec 64} {pl q : QcsgSurfModel} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : QcSsiMem p ws R m)
    (hR : ∀ mR, R mR → QcsgSurfRoAt sa pl mR ∧ QcsgSurfRoAt sb q mR) :
    loadVal m i64 sb = some (BitVec.ofNat 64 q.surfId) :=
  (qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem qcsg_pq_plane_ok {pl q : QcsgSurfModel}
    (hPl : QcsgSurfOk pl) (hQ : QcsgSurfOk q) (hIdA : pl.surfId < 2 ^ 64)
    (hIdB : q.surfId < 2 ^ 64) (hPlInw : pl.inward < 2 ^ 64) (hQInw : q.inward < 2 ^ 64)
    (hpk : pl.kind = qssiSurfPlane) (hqk : q.kind = qssiSurfPlane) :
    let pax := BitVec.ofInt 64 pl.ax; let pay := BitVec.ofInt 64 pl.ay
    let paz := BitVec.ofInt 64 pl.az; let pd := BitVec.ofInt 64 pl.param1
    let na2 := pax * pax + pay * pay + paz * paz
    let qax := BitVec.ofInt 64 q.ax; let qay := BitVec.ofInt 64 q.ay
    let qaz := BitVec.ofInt 64 q.az
    let nx := pay * qaz - paz * qay; let ny := paz * qax - pax * qaz
    let nz := pax * qay - pay * qax; let cr2 := nx * nx + ny * ny + nz * nz
    let dot := pax * qax + pay * qay + paz * qaz
    let gap := BitVec.ofInt 64 q.param1 * na2 - pd * dot
    let sa := BitVec.ofNat 64 pl.surfId; let sb := BitVec.ofNat 64 q.surfId
    let res := qcsgClassifyPlaneQuadric pl q
    (cr2 ≠ 0 → QcsgSsiOk res [4, 0, 1, cr2, nx, ny, nz, 0, 0, 0, sa, sb, 0, na2, 0, 0]) ∧
    (cr2 = 0 → gap = 0 → (0 : BitVec 64).slt dot = true →
      BitVec.ofNat 64 pl.inward = BitVec.ofNat 64 q.inward →
      QcsgSsiOk res [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, dot, na2, 0, 0]) ∧
    (cr2 = 0 → gap = 0 → (0 : BitVec 64).slt dot = true →
      BitVec.ofNat 64 pl.inward ≠ BitVec.ofNat 64 q.inward →
      QcsgSsiOk res [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, dot, na2, 0, 0]) ∧
    (cr2 = 0 → gap = 0 → (0 : BitVec 64).slt dot = false →
      BitVec.ofNat 64 pl.inward = BitVec.ofNat 64 q.inward →
      QcsgSsiOk res [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, dot, na2, 0, 0]) ∧
    (cr2 = 0 → gap = 0 → (0 : BitVec 64).slt dot = false →
      BitVec.ofNat 64 pl.inward ≠ BitVec.ofNat 64 q.inward →
      QcsgSsiOk res [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, sa, sb, dot, na2, 0, 0]) ∧
    (cr2 = 0 → gap ≠ 0 →
      QcsgSsiOk res [0, 0, 0, gap, 0, 0, 0, 0, 0, 0, sa, sb, gap, na2, 0, 0]) := by
  obtain ⟨hpax, hpay, hpaz, _, hpd, _⟩ := hPl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk
  obtain ⟨hqax, hqay, hqaz, _, hqd, _⟩ := hQ.2.2.2.2.2.2.2.2.2.2.2.2.1 hqk
  unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound qcsgInPlaneDBound qcsgPlaneDBound at *
  let na2 := pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az
  let nx := pl.ay * q.az - pl.az * q.ay; let ny := pl.az * q.ax - pl.ax * q.az
  let nz := pl.ax * q.ay - pl.ay * q.ax; let cr2 := nx * nx + ny * ny + nz * nz
  let dt := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az; have hna2B := qc_norm3_le hpax hpay hpaz
  have hna2R : qcsgInI64Range na2 := qc_i64_of_abs (B := 12288) (by omega) (by decide)
  have _ := qc_mul_le hpay hqaz; have _ := qc_mul_le hpaz hqay; have _ := qc_mul_le hpaz hqax
  have _ := qc_mul_le hpax hqaz; have _ := qc_mul_le hpax hqay; have _ := qc_mul_le hpay hqax
  have hcr2B := qc_norm3_le (a := nx) (b := ny) (c := nz) (A := 8192)
    (by omega) (by omega) (by omega)
  have hcr2R : qcsgInI64Range cr2 := qc_i64_of_abs (B := 201326592) (by omega) (by decide)
  have hdotB := qc_dot3_le hpax hpay hpaz hqax hqay hqaz
  have hdotR : qcsgInI64Range dt := qc_i64_of_abs hdotB (by decide)
  have _ := qc_mul_le (a := q.param1) (b := na2) (A := 268435456) (B := 12288) hqd (by omega)
  have _ := qc_mul_le (a := pl.param1) (b := dt) (A := 268435456) (B := 12288) hpd hdotB
  have hgapR : qcsgInI64Range (q.param1 * na2 - pl.param1 * dt) :=
    qc_i64_of_abs (B := 6597069766656) (by omega) (by decide)
  have hZ := qc_i64_zero; have h1R : qcsgInI64Range 1 := by unfold qcsgInI64Range; omega
  have hM1R : qcsgInI64Range (-1) := by unfold qcsgInI64Range; omega
  dsimp only [na2, nx, ny, nz, cr2, dt] at hna2R hcr2R hdotR hgapR; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnz; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hcr2R] at hnz ⊢
    dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hqk, hnz, ne_eq, not_false_eq_true, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h1R hcr2R (qc_i64_of_abs (B := 8192) (by omega) (by decide))
      (qc_i64_of_abs (B := 8192) (by omega) (by decide))
      (qc_i64_of_abs (B := 8192) (by omega) (by decide)) hZ hZ hIdA hIdB hZ hna2R (by decide) rfl
  · intro hz hg hd hi; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_eq_0_iff_qc hgapR, bv64_0_slt_ofInt_true_qc hdotR,
      bv64_ofNat_eq_iff_qc hPlInw hQInw] at hz hg hd hi ⊢
    dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hqk, hz, hg, hd, hi, ne_eq, not_true_eq_false, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) h1R hZ hZ hZ hZ hZ hZ hZ hIdA hIdB hdotR hna2R (by decide) rfl
  · intro hz hg hd hi; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, ne_eq,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_eq_0_iff_qc hgapR, bv64_0_slt_ofInt_true_qc hdotR,
      bv64_ofNat_eq_iff_qc hPlInw hQInw] at hz hg hd hi ⊢
    dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hqk, hz, hg, hd, hi, ne_eq, not_true_eq_false, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hM1R hZ hZ hZ hZ hZ hZ hZ hIdA hIdB hdotR hna2R (by decide) rfl
  · intro hz hg hd hi; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_eq_0_iff_qc hgapR, bv64_0_slt_ofInt_false_qc hdotR,
      bv64_ofNat_eq_iff_qc hPlInw hQInw] at hz hg hd hi ⊢
    dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hqk, hz, hg, Int.not_lt.mpr hd, hi, ne_eq, not_true_eq_false, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hM1R hZ hZ hZ hZ hZ hZ hZ hIdA hIdB hdotR hna2R (by decide) rfl
  · intro hz hg hd hi; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, ne_eq,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_eq_0_iff_qc hgapR, bv64_0_slt_ofInt_false_qc hdotR,
      bv64_ofNat_eq_iff_qc hPlInw hQInw] at hz hg hd hi ⊢
    dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hqk, hz, hg, Int.not_lt.mpr hd, hi, ne_eq, not_true_eq_false, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) h1R hZ hZ hZ hZ hZ hZ hZ hIdA hIdB hdotR hna2R (by decide) rfl
  · intro hz hg; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, ne_eq,
      bv64_ofInt_eq_0_iff_qc hcr2R, bv64_ofInt_eq_0_iff_qc hgapR] at hz hg ⊢
    dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hqk, hz, hg, ne_eq, not_true_eq_false, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hgapR hZ hZ hZ hZ hZ hIdA hIdB hgapR hna2R
      (by decide) rfl
private theorem qcsg_pq_cyl_ok {pl q : QcsgSurfModel}
    (hPl : QcsgSurfOk pl) (hQ : QcsgSurfOk q) (hIdA : pl.surfId < 2 ^ 64)
    (hIdB : q.surfId < 2 ^ 64) (hpk : pl.kind = qssiSurfPlane) (hqk : q.kind = qssiSurfCylinder) :
    let pax := BitVec.ofInt 64 pl.ax; let pay := BitVec.ofInt 64 pl.ay
    let paz := BitVec.ofInt 64 pl.az; let pd := BitVec.ofInt 64 pl.param1
    let na2 := pax * pax + pay * pay + paz * paz
    let ux := BitVec.ofInt 64 q.ax; let uy := BitVec.ofInt 64 q.ay; let uz := BitVec.ofInt 64 q.az
    let u2 := ux * ux + uy * uy + uz * uz; let nu := pax * ux + pay * uy + paz * uz
    let h := pax * BitVec.ofInt 64 q.cx + pay * BitVec.ofInt 64 q.cy +
      paz * BitVec.ofInt 64 q.cz + pd
    let r := BitVec.ofInt 64 q.param1; let gap := r * r * na2 - h * h
    let cA := na2 * u2; let cC := nu * nu
    let sa := BitVec.ofNat 64 pl.surfId; let sb := BitVec.ofNat 64 q.surfId
    let res := qcsgClassifyPlaneQuadric pl q
    (nu = 0 → gap.slt 0 = true →
      QcsgSsiOk res [0, 0, 0, gap, 0, 0, 0, 0, 0, 0, sa, sb, h, na2, 0, 0]) ∧
    (nu = 0 → gap.slt 0 = false → gap = 0 →
      QcsgSsiOk res [3, 0, 1, 0, ux, uy, uz, 0, 0, 0, sa, sb, h, na2, 1, 0]) ∧
    (nu = 0 → gap.slt 0 = false → gap ≠ 0 →
      QcsgSsiOk res [4, 0, 1, gap, ux, uy, uz, 0, 0, 0, sa, sb, h, na2, 0, 0]) ∧
    (nu ≠ 0 → cA = cC → QcsgSsiOk res
      [5, 0, 2, -(4 * cA * cC), cA, 0, cC, 0, 0, -(r * r * cA), sa, sb, nu, cA - cC, 0, 0]) ∧
    (nu ≠ 0 → cA ≠ cC → QcsgSsiOk res
      [6, 0, 2, -(4 * cA * cC), cA, 0, cC, 0, 0, -(r * r * cA), sa, sb, nu, cA - cC, 0, 0]) := by
  obtain ⟨hpax, hpay, hpaz, _, hpd, _⟩ := hPl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk
  obtain ⟨hux, huy, huz, _, hr1, hr2, _⟩ := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqk
  have hqcx := hQ.2.2.2.2.2.2.1; have hqcy := hQ.2.2.2.2.2.2.2.1; have hqcz := hQ.2.2.2.2.2.2.2.2.1
  unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound qcsgInPlaneDBound qcsgPlaneDBound
    qcsgInQuadAxisBound qcsgQuadAxisBound qcsgInEvalBound qcsgEvalBound at *
  let na2 := pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az
  let u2 := q.ax * q.ax + q.ay * q.ay + q.az * q.az
  let nu := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az
  let h := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
  let cA := na2 * u2; let cC := nu * nu
  have _ := qc_norm3_le hpax hpay hpaz; have _ := qc_norm3_le hux huy huz
  have hna2R : qcsgInI64Range na2 := qc_i64_of_abs (B := 12288) (by omega) (by decide)
  have _ := qc_dot3_le hpax hpay hpaz hqcx hqcy hqcz
  have hhR : qcsgInI64Range h := qc_i64_of_abs (B := 270008320) (by omega) (by decide)
  have _ := qc_sq_le (a := h) (A := 270008320) (by omega)
  have hnuB := qc_dot3_le hpax hpay hpaz hux huy huz
  have hnuR : qcsgInI64Range nu := qc_i64_of_abs hnuB (by decide)
  have hnuSq := qc_sq_le hnuB; have hcCB : 0 ≤ cC ∧ cC ≤ 37748736 := hnuSq
  have _ := qc_sq_le (a := q.param1) (A := 8192) (by omega)
  have _ := qc_mul_le (a := q.param1 * q.param1) (b := na2) (A := 67108864) (B := 12288)
    (by omega) (by omega)
  have hgapR : qcsgInI64Range (q.param1 * q.param1 * na2 - h * h) :=
    qc_i64_of_abs (B := 80000000000000000) (by omega) (by decide)
  have hcAB := qc_mul_le (a := na2) (b := u2) (A := 12288) (B := 3072) (by omega) (by omega)
  have hcAR : qcsgInI64Range cA := qc_i64_of_abs hcAB (by decide)
  have hcCR : qcsgInI64Range cC := qc_i64_of_abs (B := 37748736) (by omega) (by decide)
  have _ := qc_mul_le (a := q.param1 * q.param1) (b := cA) (A := 67108864) (B := 37748736)
    (by omega) (by omega)
  have _ := qc_mul_le (a := cA) (b := cC) (A := 37748736) (B := 37748736) (by omega) (by omega)
  have _ : 4 * cA * cC = 4 * (cA * cC) := Int.mul_assoc _ _ _
  have hne0 : q.kind ≠ qssiSurfPlane := by rw [hqk]; decide
  have hZ := qc_i64_zero; have h1R : qcsgInI64Range 1 := by unfold qcsgInI64Range; omega
  have h2R : qcsgInI64Range 2 := by unfold qcsgInI64Range; omega
  have hD4R : qcsgInI64Range (-(4 * cA * cC)) :=
    qc_i64_of_abs (B := 6000000000000000) (by omega) (by decide)
  have hFR : qcsgInI64Range (-(q.param1 * q.param1 * cA)) :=
    qc_i64_of_abs (B := 3000000000000000) (by omega) (by decide)
  have hDiffR : qcsgInI64Range (cA - cC) := qc_i64_of_abs (B := 75497472) (by omega) (by decide)
  dsimp only [na2, u2, nu, h, cA, cC] at hna2R hhR hnuR hgapR hcAR hcCR hD4R hFR hDiffR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0 hl; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hnuR, bv64_ofInt_slt_0_true_qc hgapR] at h0 hl ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, ↓reduceIte]; simp only [hqk, h0, hl,
      ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hgapR hZ hZ hZ hZ hZ hIdA hIdB hhR hna2R (by decide) rfl
  · intro h0 hge he; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hnuR, bv64_ofInt_slt_0_false_qc hgapR,
      bv64_ofInt_eq_0_iff_qc hgapR] at h0 hge he ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, ↓reduceIte]; simp only [hqk, h0, he,
      ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h1R hZ (qc_i64_of_abs hux (by decide))
      (qc_i64_of_abs huy (by decide)) (qc_i64_of_abs huz (by decide)) hZ hZ hIdA hIdB hhR hna2R
      (by decide) rfl
  · intro h0 hge hne; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hnuR, bv64_ofInt_slt_0_false_qc hgapR,
      bv64_ofInt_eq_0_iff_qc hgapR] at h0 hge hne ⊢
    have hnl := Int.not_lt.mpr hge; dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hne0, ↓reduceIte]; simp only [hqk, h0, hnl, hne, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h1R hgapR (qc_i64_of_abs hux (by decide))
      (qc_i64_of_abs huy (by decide)) (qc_i64_of_abs huz (by decide)) hZ hZ hIdA hIdB hhR hna2R
      (by decide) rfl
  · intro hn heq; simp only [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hnuR, bv64_ofInt_eq_iff_qc hcAR hcCR] at hn heq ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, ↓reduceIte]
    simp only [hqk, hn, ↓reduceIte]; rw [ite_eq_left heq]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hD4R hcAR hZ hcCR hZ hFR hIdA hIdB hnuR hDiffR
      (by decide) rfl
  · intro hn hne; simp only [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hnuR, bv64_ofInt_eq_iff_qc hcAR hcCR] at hn hne ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, ↓reduceIte]
    simp only [hqk, hn, hne, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hD4R hcAR hZ hcCR hZ hFR hIdA hIdB hnuR hDiffR
      (by decide) rfl
private theorem qcsg_pq_cone_ok {pl q : QcsgSurfModel}
    (hPl : QcsgSurfOk pl) (hQ : QcsgSurfOk q) (hIdA : pl.surfId < 2 ^ 64)
    (hIdB : q.surfId < 2 ^ 64) (hpk : pl.kind = qssiSurfPlane) (hqk : q.kind = qssiSurfCone) :
    let pax := BitVec.ofInt 64 pl.ax; let pay := BitVec.ofInt 64 pl.ay
    let paz := BitVec.ofInt 64 pl.az; let pd := BitVec.ofInt 64 pl.param1
    let na2 := pax * pax + pay * pay + paz * paz
    let ux := BitVec.ofInt 64 q.ax; let uy := BitVec.ofInt 64 q.ay; let uz := BitVec.ofInt 64 q.az
    let u2 := ux * ux + uy * uy + uz * uz; let nu := pax * ux + pay * uy + paz * uz
    let m := na2 * u2 - nu * nu
    let h := pax * BitVec.ofInt 64 q.cx + pay * BitVec.ofInt 64 q.cy +
      paz * BitVec.ofInt 64 q.cz + pd
    let kn := BitVec.ofInt 64 q.param1; let kd := BitVec.ofInt 64 q.param2
    let kn2 := kn * kn; let kd2 := kd * kd; let cC0 := (kd2 + kn2) * (nu * nu) - kn2 * (na2 * u2)
    let cA := kd2 * u2 * m; let cC := m * cC0; let cE := -(2 * (kd2 + kn2) * nu * m)
    let cF := kd2 * (u2 * na2) - (kd2 + kn2) * (nu * nu)
    let sa := BitVec.ofNat 64 pl.surfId; let sb := BitVec.ofNat 64 q.surfId
    let res := qcsgClassifyPlaneQuadric pl q
    (h = 0 → (0 : BitVec 64).slt cC0 = true →
      QcsgSsiOk res [2, 0, 2, -cC0, 0, 0, 0, 0, 0, 0, sa, sb, h, m, 1, 0]) ∧
    (h = 0 → (0 : BitVec 64).slt cC0 = false → cC0 = 0 →
      QcsgSsiOk res [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, sa, sb, h, m, 1, 0]) ∧
    (h = 0 → (0 : BitVec 64).slt cC0 = false → cC0 ≠ 0 →
      QcsgSsiOk res [4, 0, 1, -cC0, 0, 0, 0, 0, 0, 0, sa, sb, h, m, 0, 0]) ∧
    (h ≠ 0 → m = 0 →
      QcsgSsiOk res [5, 0, 2, -(4 * kd2 * kd2), kd2, 0, kd2, 0, 0, -kn2, sa, sb, h, m, 0, 0]) ∧
    (h ≠ 0 → m ≠ 0 → (0 : BitVec 64).slt cC0 = true →
      QcsgSsiOk res [6, 0, 2, -cC0, cA, 0, cC, 0, cE, cF, sa, sb, h, m, 0, 0]) ∧
    (h ≠ 0 → m ≠ 0 → (0 : BitVec 64).slt cC0 = false → cC0 = 0 →
      QcsgSsiOk res [7, 0, 2, -cC0, cA, 0, cC, 0, cE, cF, sa, sb, h, m, 0, 0]) ∧
    (h ≠ 0 → m ≠ 0 → (0 : BitVec 64).slt cC0 = false → cC0 ≠ 0 →
      QcsgSsiOk res [8, 0, 2, -cC0, cA, 0, cC, 0, cE, cF, sa, sb, h, m, 0, 0]) := by
  obtain ⟨hpax, hpay, hpaz, _, hpd, _⟩ := hPl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk
  obtain ⟨hux, huy, huz, _, hkn1, hkn2, hkd1, hkd2⟩ := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqk
  have hqcx := hQ.2.2.2.2.2.2.1; have hqcy := hQ.2.2.2.2.2.2.2.1; have hqcz := hQ.2.2.2.2.2.2.2.2.1
  unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound qcsgInPlaneDBound qcsgPlaneDBound
    qcsgInQuadAxisBound qcsgQuadAxisBound qcsgInEvalBound qcsgEvalBound at *
  let na2 := pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az
  let u2 := q.ax * q.ax + q.ay * q.ay + q.az * q.az
  let nu := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az; let mv := na2 * u2 - nu * nu
  let hv := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
  let kn2 := q.param1 * q.param1; let kd2 := q.param2 * q.param2
  let cC0 := (kd2 + kn2) * (nu * nu) - kn2 * (na2 * u2)
  have _ := qc_norm3_le hpax hpay hpaz; have _ := qc_dot3_le hpax hpay hpaz hqcx hqcy hqcz
  have hhR : qcsgInI64Range hv := qc_i64_of_abs (B := 270008320) (by omega) (by decide)
  have _ := qc_norm3_le hux huy huz; have hnuB := qc_dot3_le hpax hpay hpaz hux huy huz
  have hnuSq := qc_sq_le hnuB; have _ : 0 ≤ nu * nu ∧ nu * nu ≤ 37748736 := hnuSq
  have _ := qc_mul_le (a := na2) (b := u2) (A := 12288) (B := 3072) (by omega) (by omega)
  have _ := Int.mul_nonneg (a := na2) (b := u2) (by omega) (by omega)
  have _ := qc_mul_le (a := u2) (b := na2) (A := 3072) (B := 12288) (by omega) (by omega)
  have hmR : qcsgInI64Range mv := qc_i64_of_abs (B := 37748736) (by omega) (by decide)
  have _ := qc_sq_le (a := q.param1) (A := 32) (by omega)
  have _ := qc_sq_le (a := q.param2) (A := 32) (by omega)
  have _ := qc_mul_le (a := kd2 + kn2) (b := nu * nu) (A := 2048) (B := 37748736)
    (by omega) (by omega)
  have _ := qc_mul_le (a := kn2) (b := na2 * u2) (A := 1024) (B := 37748736) (by omega) (by omega)
  have _ := qc_mul_le (a := kd2) (b := u2 * na2) (A := 1024) (B := 37748736) (by omega) (by omega)
  have hcC0R : qcsgInI64Range cC0 := qc_i64_of_abs (B := 115964116992) (by omega) (by decide)
  have hcC0N : qcsgInI64Range (-cC0) := qc_i64_of_abs (B := 115964116992) (by omega) (by decide)
  have _ := qc_mul_le (a := kd2) (b := u2) (A := 1024) (B := 3072) (by omega) (by omega)
  have _ := qc_mul_le (a := kd2 * u2) (b := mv) (A := 3145728) (B := 37748736) (by omega) (by omega)
  have _ := qc_mul_le (a := mv) (b := cC0) (A := 37748736) (B := 115964116992) (by omega) (by omega)
  have _ := qc_mul_le (a := 2 * (kd2 + kn2)) (b := nu) (A := 4096) (B := 6144) (by omega) hnuB
  have _ := qc_mul_le (a := 2 * (kd2 + kn2) * nu) (b := mv) (A := 25165824) (B := 37748736)
    (by omega) (by omega)
  have _ := qc_sq_le (a := kd2) (A := 1024) (by omega)
  have _ : 4 * kd2 * kd2 = 4 * (kd2 * kd2) := Int.mul_assoc _ _ _
  have hne0 : q.kind ≠ qssiSurfPlane := by rw [hqk]; decide
  have hne1 : q.kind ≠ qssiSurfCylinder := by rw [hqk]; decide
  have hZ := qc_i64_zero; have h1R : qcsgInI64Range 1 := by unfold qcsgInI64Range; omega
  have h2R : qcsgInI64Range 2 := by unfold qcsgInI64Range; omega
  have hAR : qcsgInI64Range (kd2 * u2 * mv) :=
    qc_i64_of_abs (B := 200000000000000) (by omega) (by decide)
  have hCR : qcsgInI64Range (mv * cC0) :=
    qc_i64_of_abs (B := 5000000000000000000) (by omega) (by decide)
  have hER : qcsgInI64Range (-(2 * (kd2 + kn2) * nu * mv)) :=
    qc_i64_of_abs (B := 1000000000000000) (by omega) (by decide)
  have hFR : qcsgInI64Range (kd2 * (u2 * na2) - (kd2 + kn2) * (nu * nu)) :=
    qc_i64_of_abs (B := 200000000000) (by omega) (by decide)
  have hKd4R : qcsgInI64Range (-(4 * kd2 * kd2)) :=
    qc_i64_of_abs (B := 4194304) (by omega) (by decide)
  have hKd2R : qcsgInI64Range kd2 := qc_i64_of_abs (B := 1024) (by omega) (by decide)
  have hKn2N : qcsgInI64Range (-kn2) := qc_i64_of_abs (B := 1024) (by omega) (by decide)
  dsimp only [na2, u2, nu, mv, hv, kn2, kd2, cC0] at hhR hmR hcC0R hcC0N hAR hCR hER hFR hKd4R
  dsimp only [kn2, kd2] at hKd2R hKn2N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh hgt; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_neg_ofInt_qc, bv64_ofInt_eq_0_iff_qc hhR, bv64_0_slt_ofInt_true_qc hcC0R] at hh hgt ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, ↓reduceIte]
    simp only [hqk, hh, hgt, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hcC0N hZ hZ hZ hZ hZ hIdA hIdB hZ hmR (by decide) rfl
  · intro hh hle heq; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_eq_0_iff_qc hhR, bv64_0_slt_ofInt_false_qc hcC0R,
      bv64_ofInt_eq_0_iff_qc hcC0R] at hh hle heq ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, ↓reduceIte]
    simp only [hqk, hh, heq, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h1R hZ hZ hZ hZ hZ hZ hIdA hIdB hZ hmR (by decide) rfl
  · intro hh hle hne; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_neg_ofInt_qc, ne_eq, bv64_ofInt_eq_0_iff_qc hhR, bv64_0_slt_ofInt_false_qc hcC0R,
      bv64_ofInt_eq_0_iff_qc hcC0R] at hh hle hne ⊢
    have hng := Int.not_lt.mpr hle; dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hne0, hne1, ↓reduceIte]; simp only [hqk, hh, hng, hne, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h1R hcC0N hZ hZ hZ hZ hZ hIdA hIdB hZ hmR (by decide) rfl
  · intro hh hm; simp only [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hhR, bv64_ofInt_eq_0_iff_qc hmR] at hh hm ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, ↓reduceIte]
    simp only [hqk, hh, hm, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hKd4R hKd2R hZ hKd2R hZ hKn2N hIdA hIdB hhR hZ
      (by decide) rfl
  · intro hh hm hgt; simp only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hhR, bv64_ofInt_eq_0_iff_qc hmR,
      bv64_0_slt_ofInt_true_qc hcC0R] at hh hm hgt ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, ↓reduceIte]; simp only [hqk, hh,
      hm, hgt, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hcC0N hAR hZ hCR hER hFR hIdA hIdB hhR hmR (by decide)
      rfl
  · intro hh hm hle heq; simp only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hhR, bv64_ofInt_eq_0_iff_qc hmR,
      bv64_0_slt_ofInt_false_qc hcC0R, bv64_ofInt_eq_0_iff_qc hcC0R] at hh hm hle heq ⊢
    have hng := Int.not_lt.mpr hle
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, ↓reduceIte]; simp only [hqk, hh,
      hm, hng, ↓reduceIte]; rw [ite_eq_left heq]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hcC0N hAR hZ hCR hER hFR hIdA hIdB hhR hmR (by decide)
      rfl
  · intro hh hm hle hne; simp only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc,
      ne_eq, bv64_ofInt_eq_0_iff_qc hhR, bv64_ofInt_eq_0_iff_qc hmR,
      bv64_0_slt_ofInt_false_qc hcC0R, bv64_ofInt_eq_0_iff_qc hcC0R] at hh hm hle hne ⊢
    have hng := Int.not_lt.mpr hle
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, ↓reduceIte]; simp only [hqk, hh,
      hm, hng, hne, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hcC0N hAR hZ hCR hER hFR hIdA hIdB hhR hmR (by decide)
      rfl
private theorem qcsg_pq_sphere_ok {pl q : QcsgSurfModel}
    (hPl : QcsgSurfOk pl) (hQ : QcsgSurfOk q) (hIdA : pl.surfId < 2 ^ 64)
    (hIdB : q.surfId < 2 ^ 64) (hpk : pl.kind = qssiSurfPlane) (hqk : q.kind = qssiSurfSphere) :
    let pax := BitVec.ofInt 64 pl.ax; let pay := BitVec.ofInt 64 pl.ay
    let paz := BitVec.ofInt 64 pl.az; let pd := BitVec.ofInt 64 pl.param1
    let na2 := pax * pax + pay * pay + paz * paz
    let h := pax * BitVec.ofInt 64 q.cx + pay * BitVec.ofInt 64 q.cy +
      paz * BitVec.ofInt 64 q.cz + pd
    let r := BitVec.ofInt 64 q.param1; let gap := r * r * na2 - h * h
    let sa := BitVec.ofNat 64 pl.surfId; let sb := BitVec.ofNat 64 q.surfId
    let res := qcsgClassifyPlaneQuadric pl q
    (gap.slt 0 = true → QcsgSsiOk res [0, 0, 0, gap, 0, 0, 0, 0, 0, 0, sa, sb, h, na2, 0, 0]) ∧
    (gap.slt 0 = false → gap = 0 →
      QcsgSsiOk res [2, 0, 2, 0, na2, 0, na2, 0, 0, 0, sa, sb, h, na2, 1, 0]) ∧
    (gap.slt 0 = false → gap ≠ 0 →
      QcsgSsiOk res [5, 0, 2, -(4 * na2 * na2), na2, 0, na2, 0, 0, -gap,
        sa, sb, h, na2, 0, 0]) := by
  obtain ⟨hpax, hpay, hpaz, _, hpd, _⟩ := hPl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk
  obtain ⟨_, _, _, hr1, hr2, _⟩ := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hqk
  have hqcx := hQ.2.2.2.2.2.2.1; have hqcy := hQ.2.2.2.2.2.2.2.1; have hqcz := hQ.2.2.2.2.2.2.2.2.1
  unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound qcsgInPlaneDBound qcsgPlaneDBound
    qcsgInEvalBound qcsgEvalBound at *
  let na2 := pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az
  let hv := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
  let gp := q.param1 * q.param1 * na2 - hv * hv; have _ := qc_norm3_le hpax hpay hpaz
  have hna2R : qcsgInI64Range na2 := qc_i64_of_abs (B := 12288) (by omega) (by decide)
  have _ := qc_sq_le (a := na2) (A := 12288) (by omega)
  have _ : 4 * na2 * na2 = 4 * (na2 * na2) := Int.mul_assoc _ _ _
  have _ := qc_dot3_le hpax hpay hpaz hqcx hqcy hqcz
  have hhR : qcsgInI64Range hv := qc_i64_of_abs (B := 270008320) (by omega) (by decide)
  have _ := qc_sq_le (a := hv) (A := 270008320) (by omega)
  have _ := qc_sq_le (a := q.param1) (A := 8192) (by omega)
  have _ := qc_mul_le (a := q.param1 * q.param1) (b := na2) (A := 67108864) (B := 12288)
    (by omega) (by omega)
  have hgapR : qcsgInI64Range gp := qc_i64_of_abs (B := 80000000000000000) (by omega) (by decide)
  have hgapN : qcsgInI64Range (-gp) := qc_i64_of_abs (B := 80000000000000000) (by omega) (by decide)
  have hD4R : qcsgInI64Range (-(4 * na2 * na2)) :=
    qc_i64_of_abs (B := 603979776) (by omega) (by decide)
  have hne0 : q.kind ≠ qssiSurfPlane := by rw [hqk]; decide
  have hne1 : q.kind ≠ qssiSurfCylinder := by rw [hqk]; decide
  have hne2 : q.kind ≠ qssiSurfCone := by rw [hqk]; decide
  have hZ := qc_i64_zero; have h2R : qcsgInI64Range 2 := by unfold qcsgInI64Range; omega
  dsimp only [na2, hv, gp] at hna2R hhR hgapR hgapN hD4R; refine ⟨?_, ?_, ?_⟩
  · intro hl; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_0_true_qc hgapR] at hl ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, hne2, ↓reduceIte]
    simp only [hqk, hl, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hgapR hZ hZ hZ hZ hZ hIdA hIdB hhR hna2R (by decide) rfl
  · intro hge he; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_0_false_qc hgapR, bv64_ofInt_eq_0_iff_qc hgapR] at hge he ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, hne2, ↓reduceIte]
    simp only [hqk, he, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hZ hna2R hZ hna2R hZ hZ hIdA hIdB hhR hna2R
      (by decide) rfl
  · intro hge hne; simp only [show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
      bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc, bv64_neg_ofInt_qc,
      ne_eq, bv64_ofInt_slt_0_false_qc hgapR, bv64_ofInt_eq_0_iff_qc hgapR] at hge hne ⊢
    have hnl := Int.not_lt.mpr hge; dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hne0, hne1, hne2, ↓reduceIte]; simp only [hqk, hnl, hne, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ h2R hD4R hna2R hZ hna2R hZ hgapN hIdA hIdB hhR hna2R
      (by decide) rfl
private theorem qcsg_pq_torus_ok {pl q : QcsgSurfModel}
    (hPl : QcsgSurfOk pl) (hQ : QcsgSurfOk q) (hIdA : pl.surfId < 2 ^ 64)
    (hIdB : q.surfId < 2 ^ 64) (hpk : pl.kind = qssiSurfPlane) (hqk : q.kind = qssiSurfTorus) :
    let pax := BitVec.ofInt 64 pl.ax; let pay := BitVec.ofInt 64 pl.ay
    let paz := BitVec.ofInt 64 pl.az; let pd := BitVec.ofInt 64 pl.param1
    let na2 := pax * pax + pay * pay + paz * paz
    let h := pax * BitVec.ofInt 64 q.cx + pay * BitVec.ofInt 64 q.cy +
      paz * BitVec.ofInt 64 q.cz + pd
    let sumR := BitVec.ofInt 64 q.param1 + BitVec.ofInt 64 q.param2
    let gap := sumR * sumR * na2 - h * h
    let na := pax * BitVec.ofInt 64 q.ax + pay * BitVec.ofInt 64 q.ay +
      paz * BitVec.ofInt 64 q.az
    let sg := BitVec.ofInt 64 q.param2 * BitVec.ofInt 64 q.param2 * na2 - h * h
    let sa := BitVec.ofNat 64 pl.surfId; let sb := BitVec.ofNat 64 q.surfId
    let res := qcsgClassifyPlaneQuadric pl q
    (gap.slt 0 = true → QcsgSsiOk res [0, 0, 0, gap, 0, 0, 0, 0, 0, 0, sa, sb, h, na2, 0, 0]) ∧
    (gap.slt 0 = false → na2 = na * na → sg.slt 0 = true →
      QcsgSsiOk res [0, 0, 0, sg, 0, 0, 0, 0, 0, 0, sa, sb, h, na2, 0, 0]) ∧
    (gap.slt 0 = false → (na2 ≠ na * na ∨ sg.slt 0 = false) → (gap = 0 ∨ (na2 = na * na ∧ sg = 0)) →
      QcsgSsiOk res [9, 0, 4, 0, 0, 0, 0, 0, 0, 0, sa, sb, h, na2, 1, 0]) ∧
    (gap.slt 0 = false → (na2 ≠ na * na ∨ sg.slt 0 = false) → gap ≠ 0 → (na2 ≠ na * na ∨ sg ≠ 0) →
      QcsgSsiOk res [9, 0, 4, gap, 0, 0, 0, 0, 0, 0, sa, sb, h, na2, 0, 0]) := by
  obtain ⟨hpax, hpay, hpaz, _, hpd, _⟩ := hPl.2.2.2.2.2.2.2.2.2.2.2.2.1 hpk
  obtain ⟨hux, huy, huz, _, hp2l, hp2lt, hp1u⟩ := hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hqk
  have hqcx := hQ.2.2.2.2.2.2.1; have hqcy := hQ.2.2.2.2.2.2.2.1; have hqcz := hQ.2.2.2.2.2.2.2.2.1
  unfold qcsgInPlaneAxisBound qcsgPlaneAxisBound qcsgInPlaneDBound qcsgPlaneDBound
    qcsgInQuadAxisBound qcsgQuadAxisBound qcsgInEvalBound qcsgEvalBound at *
  let na2 := pl.ax * pl.ax + pl.ay * pl.ay + pl.az * pl.az
  let hv := pl.ax * q.cx + pl.ay * q.cy + pl.az * q.cz + pl.param1
  let na := pl.ax * q.ax + pl.ay * q.ay + pl.az * q.az
  let gp := (q.param1 + q.param2) * (q.param1 + q.param2) * na2 - hv * hv
  let sg := q.param2 * q.param2 * na2 - hv * hv; have _ := qc_norm3_le hpax hpay hpaz
  have hna2R : qcsgInI64Range na2 := qc_i64_of_abs (B := 12288) (by omega) (by decide)
  have _ := qc_dot3_le hpax hpay hpaz hqcx hqcy hqcz
  have hhR : qcsgInI64Range hv := qc_i64_of_abs (B := 270008320) (by omega) (by decide)
  have _ := qc_sq_le (a := hv) (A := 270008320) (by omega)
  have _ := qc_sq_le (a := q.param1 + q.param2) (A := 16384) (by omega)
  have _ := qc_mul_le (a := (q.param1 + q.param2) * (q.param1 + q.param2)) (b := na2)
    (A := 268435456) (B := 12288) (by omega) (by omega)
  have hgapR : qcsgInI64Range gp := qc_i64_of_abs (B := 80000000000000000) (by omega) (by decide)
  have _ := qc_sq_le (qc_dot3_le hpax hpay hpaz hux huy huz)
  have hnaSqR : qcsgInI64Range (na * na) :=
    qc_i64_of_abs (B := 37748736) (by dsimp only [na]; omega) (by decide)
  have _ := qc_sq_le (a := q.param2) (A := 8192) (by omega)
  have _ := qc_mul_le (a := q.param2 * q.param2) (b := na2) (A := 67108864) (B := 12288)
    (by omega) (by omega)
  have hslabR : qcsgInI64Range sg := qc_i64_of_abs (B := 80000000000000000) (by omega) (by decide)
  have hne0 : q.kind ≠ qssiSurfPlane := by rw [hqk]; decide
  have hne1 : q.kind ≠ qssiSurfCylinder := by rw [hqk]; decide
  have hne2 : q.kind ≠ qssiSurfCone := by rw [hqk]; decide
  have hne3 : q.kind ≠ qssiSurfSphere := by rw [hqk]; decide
  have hZ := qc_i64_zero; have h4R : qcsgInI64Range 4 := by unfold qcsgInI64Range; omega
  dsimp only [na2, hv, na, gp, sg] at hna2R hhR hgapR hnaSqR hslabR; refine ⟨?_, ?_, ?_, ?_⟩
  · intro hl; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_0_true_qc hgapR] at hl ⊢
    dsimp only [qcsgClassifyPlaneQuadric]; simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
    simp only [hl, true_or, ↓reduceIte]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hgapR hZ hZ hZ hZ hZ hIdA hIdB hhR hna2R (by decide) rfl
  · intro hge heq hsl; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      bv64_ofInt_slt_0_false_qc hgapR, bv64_ofInt_eq_iff_qc hna2R hnaSqR,
      bv64_ofInt_slt_0_true_qc hslabR] at hge heq hsl ⊢
    have hnl := Int.not_lt.mpr hge; dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
    simp only [hnl, hsl, false_or, and_true, ↓reduceIte]; rw [ite_eq_left heq]
    exact qcsg_ssi_ok_mk (by decide) hZ hZ hslabR hZ hZ hZ hZ hZ hIdA hIdB hhR hna2R (by decide) rfl
  · intro hge hnot htan; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      ne_eq, bv64_ofInt_slt_0_false_qc hgapR, bv64_ofInt_slt_0_false_qc hslabR,
      bv64_ofInt_eq_0_iff_qc hgapR, bv64_ofInt_eq_0_iff_qc hslabR,
      bv64_ofInt_eq_iff_qc hna2R hnaSqR] at hge hnot htan ⊢
    have hnl := Int.not_lt.mpr hge; dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
    have hOk := qcsg_ssi_ok_mk (k := qcsgSsiQuarticSpace) (ss := 0) (deg := 4) (d := 0)
      (cA := 0) (cB := 0) (cC := 0) (cE := 0) (cF := 0) (sa := pl.surfId) (sb := q.surfId)
      (a0 := hv) (a1 := na2) (tan := 1) (by decide) hZ h4R hZ hZ hZ hZ hZ hZ hIdA hIdB hhR hna2R
      (by decide) rfl
    rcases hnot with hn | hn
    · rcases htan with ht | ⟨ha, _⟩
      · simp only [hn, ht, false_and, true_or, ↓reduceIte]; exact hOk
      · exact absurd ha hn
    · have hns := Int.not_lt.mpr hn; rcases htan with ht | ⟨ha, hb⟩
      · simp only [hns, ht, and_false, true_or, ↓reduceIte]; exact hOk
      · simp only [hnl, hns, and_false, or_self, ↓reduceIte]
        rw [ite_eq_left (Or.inr ⟨ha, hb⟩)]; exact hOk
  · intro hge hnot hgn hsn; simp only [bv64_ofInt_mul_qc, bv64_ofInt_sub_qc, bv64_ofInt_add_qc,
      ne_eq, bv64_ofInt_slt_0_false_qc hgapR, bv64_ofInt_slt_0_false_qc hslabR,
      bv64_ofInt_eq_0_iff_qc hgapR, bv64_ofInt_eq_0_iff_qc hslabR,
      bv64_ofInt_eq_iff_qc hna2R hnaSqR] at hge hnot hgn hsn ⊢
    have hnl := Int.not_lt.mpr hge; dsimp only [qcsgClassifyPlaneQuadric]
    simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
    have hOk := qcsg_ssi_ok_mk (k := qcsgSsiQuarticSpace) (ss := 0) (deg := 4) (d := gp)
      (cA := 0) (cB := 0) (cC := 0) (cE := 0) (cF := 0) (sa := pl.surfId) (sb := q.surfId)
      (a0 := hv) (a1 := na2) (tan := 0) (by decide) hZ h4R hgapR hZ hZ hZ hZ hZ hIdA hIdB hhR hna2R
      (by decide) rfl
    rcases hnot with hn | hn <;> rcases hsn with hs | hs
    · simp only [hnl, hn, hgn, false_and, or_self, ↓reduceIte]; exact hOk
    · simp only [hnl, hn, hgn, false_and, or_self, ↓reduceIte]; exact hOk
    · have hns := Int.not_lt.mpr hn
      simp only [hnl, hns, hgn, hs, and_false, false_and, or_self, ↓reduceIte]; exact hOk
    · have hns := Int.not_lt.mpr hn
      simp only [hnl, hns, hgn, hs, and_false, or_self, ↓reduceIte]; exact hOk
/-- Internal 5a. FrameCalc V2.10 WP proof for `brep_qcsg_pq_plane_cyl`. -/
public theorem brep_qcsg_pq_plane_cyl_wp (Γ : Env) : ∀ xs m Q X, brepQcsgPqPlaneCylSpec xs m Q X →
      Func.wp Γ brep_qcsg_pq_plane_cyl.body xs m Q X := by
  dsimp [brep_qcsg_pq_plane_cyl]
  rintro ⟨plPtr, qPtr, outPtr, ⟨⟩⟩ m Q X ⟨pl, q, R, hPlOk, hQOk, hPlKind0, hQLe1, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoPl := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRoQ := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  rcases hRoPl with ⟨hPlId, _, _, hPlInw, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, lp7, lp8, lp9, lp10, _, _, _, _, _⟩
  rcases hRoQ with ⟨hQId, hQK, _, hQInw, _, _, _, _, _, _, _, _, _, _, _, _,
    _, lq1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨ws, hLen, hm⟩ := qcsgSsiSlot_to_arr hm
  match ws, hLen, hm with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, hm =>
    unfold Func.wp brep_qcsg_pq_plane_cyl_body; dsimp only [Prod.fst, Prod.snd]
    repeat (
      first
      | apply wp_add_vc | apply wp_load64_qc lp7 | apply wp_load64_qc lp8
      | apply wp_load64_qc lp9 | apply wp_load64_qc lp10 | apply wp_load64_qc lq1)
    clear lp7 lp8 lp9 lp10 lq1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_s16_init (fun _ h => qcsg_ro_id1 h hR) (fun _ h => qcsg_ro_id2 h hR) hm
        clear hm; intro m hm; have hRoQ' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
        rcases hRoQ' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, lq4', lq5', lq6', lq7', lq8', lq9', lq10', _, _, _, _, _⟩
        sym =>
          fstep; fstep
          · ftactic =>
              have hk0 := (bv64_ofNat_eq_iff_qc hQK (b := 0) (by decide)).mp hc
              obtain ⟨hP1, hP2, hP3, hP4, hP5, hP6⟩ :=
                qcsg_pq_plane_ok hPlOk hQOk hPlId hQId hPlInw hQInw hPlKind0 hk0
              clear lq4' lq5' lq6' hPlOk hQOk hPlId hQId hPlInw hQInw hPlKind0 hQLe1 hQK hk0
              apply wp_add_vc; apply wp_load64_qc lq7'; apply wp_add_vc; apply wp_load64_qc lq8'
              apply wp_add_vc; apply wp_load64_qc lq9'; clear lq7' lq8' lq9'
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnz := hc; clear hP2 hP3 hP4 hP5 hP6 lq10' hR
                    qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s4; qsta wp_s5; qsta wp_s6
                    exact wp_ret_c (qcsg_ssi_finish1 hm (hP1 hnz) hQ)
                · ftactic =>
                    have hcr0 := hc; clear hP1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_load64_qc lq10'; clear lq10'
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hgp0 := hc; clear hP6; qst wp_s0; qsta wp_s12
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hdp := hc; clear hP4 hP5
                                    have lp3' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                                      (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                    have lq3' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                                      (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                    clear hR; apply wp_load64_qc lp3'; apply wp_add_vc
                                    apply wp_load64_qc lq3'; clear lp3' lq3'
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hi := hc; qst wp_s1
                                          exact wp_ret_c (qcsg_ssi_finish1 hm
                                            (hP2 hcr0 hgp0 hdp hi) hQ)
                                      · ftactic =>
                                          have hi := hc; qst wp_s1
                                          exact wp_ret_c (qcsg_ssi_finish1 hm
                                            (hP3 hcr0 hgp0 hdp hi) hQ)
                                · ftactic =>
                                    have hdn := hc; clear hP2 hP3
                                    have lp3' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                                      (hR mR h).1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                    have lq3' := (qcsgSurfRoAt_frame hm.val (fun mR h =>
                                      (hR mR h).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                    clear hR; apply wp_load64_qc lp3'; apply wp_add_vc
                                    apply wp_load64_qc lq3'; clear lp3' lq3'
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hi := hc; qst wp_s1
                                          exact wp_ret_c (qcsg_ssi_finish1 hm
                                            (hP4 hcr0 hgp0 hdn hi) hQ)
                                      · ftactic =>
                                          have hi := hc; qst wp_s1
                                          exact wp_ret_c (qcsg_ssi_finish1 hm
                                            (hP5 hcr0 hgp0 hdn hi) hQ)
                          · ftactic =>
                              have hgn := hc; clear hP2 hP3 hP4 hP5 hR; qst wp_s3; qsta wp_s12
                              exact wp_ret_c (qcsg_ssi_finish1 hm (hP6 hcr0 hgn) hQ)
          · ftactic =>
              have hk1 : q.kind = qssiSurfCylinder := by
                have hne0 : q.kind ≠ 0 := fun h =>
                  hc ((bv64_ofNat_eq_iff_qc hQK (b := 0) (by decide)).mpr h)
                unfold qssiSurfCylinder at *; omega
              obtain ⟨hC1, hC2, hC3, hC4, hC5⟩ :=
                qcsg_pq_cyl_ok hPlOk hQOk hPlId hQId hPlKind0 hk1
              repeat (
                first
                | apply wp_add_vc | apply wp_load64_qc lq7' | apply wp_load64_qc lq8'
                | apply wp_load64_qc lq9' | apply wp_load64_qc lq4' | apply wp_load64_qc lq5'
                | apply wp_load64_qc lq6' | apply wp_load64_qc lq10')
              clear lq4' lq5' lq6' lq7' lq8' lq9' lq10' hR hPlOk hQOk hPlId hQId
                hPlInw hQInw hPlKind0 hQLe1 hQK hk1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hnu0 := hc; clear hC4 hC5; qst wp_s12
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hlt := hc; qst wp_s3
                          exact wp_ret_c (qcsg_ssi_finish1 hm (hC1 hnu0 hlt) hQ)
                      · ftactic =>
                          have heq := hc; rename_i hge
                          qst wp_s0; qsta wp_s2; qsta wp_s4; qsta wp_s5; qsta wp_s6; qsta wp_s14
                          exact wp_ret_c (qcsg_ssi_finish1 hm (hC2 hnu0 hge heq) hQ)
                      · ftactic =>
                          have hne := hc; rename_i hge
                          qst wp_s0; qsta wp_s2; qsta wp_s3; qsta wp_s4; qsta wp_s5; qsta wp_s6
                          exact wp_ret_c (qcsg_ssi_finish1 hm (hC3 hnu0 hge hne) hQ)
                · ftactic =>
                    have hnuN := hc; clear hC1 hC2 hC3; qst wp_s2
                    apply wp_mul_cv; apply wp_mul_vv; apply wp_neg_v; qsta wp_s3
                    qsta wp_s4; qsta wp_s6; apply wp_mul_vv; apply wp_mul_vv; apply wp_neg_v
                    qsta wp_s9; qsta wp_s12; apply wp_sub_vv; qsta wp_s13
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have heq := hc; qst wp_s0
                          exact wp_ret_c (qcsg_ssi_finish1 hm (hC4 hnuN heq) hQ)
                      · ftactic =>
                          have hne := hc; qst wp_s0
                          exact wp_ret_c (qcsg_ssi_finish1 hm (hC5 hnuN hne) hQ)
#assert_std3 brep_qcsg_pq_plane_cyl_wp
/-- Internal 5b. FrameCalc V2.10 WP proof for `brep_qcsg_pq_cone`. -/
public theorem brep_qcsg_pq_cone_wp (Γ : Env) :
    ∀ xs m Q X, brepQcsgPqConeSpec xs m Q X → Func.wp Γ brep_qcsg_pq_cone.body xs m Q X := by
  dsimp [brep_qcsg_pq_cone]
  rintro ⟨plPtr, qPtr, outPtr, ⟨⟩⟩ m Q X ⟨pl, q, R, hPlOk, hQOk, hPlKind0, hk2, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoPl := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRoQ := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  rcases hRoPl with ⟨hPlId, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, lp7, lp8, lp9, lp10, _, _, _, _, _⟩
  obtain ⟨hK1, hK2, hK3, hK4, hK5, hK6, hK7⟩ :=
    qcsg_pq_cone_ok hPlOk hQOk hPlId hRoQ.1 hPlKind0 hk2
  obtain ⟨ws, hLen, hm⟩ := qcsgSsiSlot_to_arr hm
  match ws, hLen, hm with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, hm =>
    unfold Func.wp brep_qcsg_pq_cone_body; dsimp only [Prod.fst, Prod.snd]
    repeat (
      first
      | apply wp_add_vc | apply wp_load64_qc lp7 | apply wp_load64_qc lp8
      | apply wp_load64_qc lp9 | apply wp_load64_qc lp10)
    clear lp7 lp8 lp9 lp10 hPlId hPlOk hQOk hPlKind0 hk2 hRoQ
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_s16_init (fun _ h => qcsg_ro_id1 h hR) (fun _ h => qcsg_ro_id2 h hR) hm
        clear hm; intro m hm; have hRoQ' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
        rcases hRoQ' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, lq4', lq5', lq6', lq7', lq8', lq9', lq10', lq11', _, _, _, _⟩
        clear hR
        repeat (
          first
          | apply wp_add_vc | apply wp_load64_qc lq7' | apply wp_load64_qc lq8'
          | apply wp_load64_qc lq9' | apply wp_load64_qc lq4' | apply wp_load64_qc lq5'
          | apply wp_load64_qc lq6' | apply wp_load64_qc lq10' | apply wp_load64_qc lq11')
        clear lq4' lq5' lq6' lq7' lq8' lq9' lq10' lq11'
        sym =>
          fsteps_nogrp
          ftactic =>
            qst wp_s12; qsta wp_s13
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hgt := hc; rename_i hh0
                  qst wp_s0; qsta wp_s2; apply wp_neg_v; qsta wp_s3; qsta wp_s14
                  exact wp_ret_c (qcsg_ssi_finish1 hm (hK1 hh0 hgt) hQ)
              · ftactic =>
                  have heq := hc; rename_i hh0 hle; qst wp_s0; qsta wp_s2; qsta wp_s14
                  exact wp_ret_c (qcsg_ssi_finish1 hm (hK2 hh0 hle heq) hQ)
              · ftactic =>
                  have hne := hc; rename_i hh0 hle
                  qst wp_s0; qsta wp_s2; apply wp_neg_v; qsta wp_s3
                  exact wp_ret_c (qcsg_ssi_finish1 hm (hK3 hh0 hle hne) hQ)
              · ftactic =>
                  have hm0 := hc; rename_i hhN; qst wp_s0; qsta wp_s2
                  apply wp_mul_cv; apply wp_mul_vv; apply wp_neg_v
                  qsta wp_s3; qsta wp_s4; qsta wp_s6; apply wp_neg_v; qsta wp_s9
                  exact wp_ret_c (qcsg_ssi_finish1 hm (hK4 hhN hm0) hQ)
              · ftactic =>
                  have hmN := hc; rename_i hhN
                  qst wp_s2; apply wp_neg_v; qsta wp_s3
                  apply wp_mul_vv; apply wp_mul_vv; qsta wp_s4; apply wp_mul_vv; qsta wp_s6
                  apply wp_add_vv; apply wp_mul_cv; apply wp_mul_vv; apply wp_mul_vv
                  apply wp_neg_v; qsta wp_s8
                  apply wp_mul_vv; apply wp_mul_vv; apply wp_add_vv; apply wp_mul_vv
                  apply wp_mul_vv; apply wp_sub_vv; qsta wp_s9
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hgt := hc; qst wp_s0
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hK5 hhN hmN hgt) hQ)
                    · ftactic =>
                        have heq := hc; rename_i hle; qst wp_s0
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hK6 hhN hmN hle heq) hQ)
                    · ftactic =>
                        have hne := hc; rename_i hle; qst wp_s0
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hK7 hhN hmN hle hne) hQ)
#assert_std3 brep_qcsg_pq_cone_wp
/-- Internal 5c. FrameCalc V2.10 WP proof for `brep_qcsg_pq_sph_tor`. -/
public theorem brep_qcsg_pq_sph_tor_wp (Γ : Env) :
    ∀ xs m Q X, brepQcsgPqSphTorSpec xs m Q X → Func.wp Γ brep_qcsg_pq_sph_tor.body xs m Q X := by
  dsimp [brep_qcsg_pq_sph_tor]
  rintro ⟨plPtr, qPtr, outPtr, ⟨⟩⟩ m Q X ⟨pl, q, R, hPlOk, hQOk, hPlKind0, hQGe3, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoPl := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRoQ := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  rcases hRoPl with ⟨hPlId, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, lp7, lp8, lp9, lp10, _, _, _, _, _⟩
  rcases hRoQ with ⟨hQId, hQK, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, lq1, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨ws, hLen, hm⟩ := qcsgSsiSlot_to_arr hm
  match ws, hLen, hm with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], _, hm =>
    unfold Func.wp brep_qcsg_pq_sph_tor_body; dsimp only [Prod.fst, Prod.snd]
    repeat (
      first
      | apply wp_add_vc | apply wp_load64_qc lp7 | apply wp_load64_qc lp8
      | apply wp_load64_qc lp9 | apply wp_load64_qc lp10 | apply wp_load64_qc lq1)
    clear lp7 lp8 lp9 lp10 lq1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_s16_init (fun _ h => qcsg_ro_id1 h hR) (fun _ h => qcsg_ro_id2 h hR) hm
        clear hm; intro m hm; have hRoQ' := qcsgSurfRoAt_frame hm.val (fun mR h => (hR mR h).2)
        rcases hRoQ' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, lq4', lq5', lq6', lq7', lq8', lq9', lq10', lq11', _, _, _, _⟩
        clear hR
        sym =>
          fstep; fstep
          · ftactic =>
              have hk3 := (bv64_ofNat_eq_iff_qc hQK (b := 3) (by decide)).mp hc
              obtain ⟨hS1, hS2, hS3⟩ := qcsg_pq_sphere_ok hPlOk hQOk hPlId hQId hPlKind0 hk3
              repeat (
                first
                | apply wp_add_vc | apply wp_load64_qc lq4' | apply wp_load64_qc lq5'
                | apply wp_load64_qc lq6' | apply wp_load64_qc lq10')
              clear lq4' lq5' lq6' lq7' lq8' lq9' lq10' lq11' hPlOk hQOk hPlKind0 hQGe3
                hQK hPlId hQId hk3
              sym =>
                fsteps_nogrp
                ftactic =>
                  qst wp_s12
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt := hc; qst wp_s3
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hS1 hlt) hQ)
                    · ftactic =>
                        have heq := hc; rename_i hge
                        qst wp_s0; qsta wp_s2; qsta wp_s4; qsta wp_s6; qsta wp_s14
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hS2 hge heq) hQ)
                    · ftactic =>
                        have hne := hc; rename_i hge; qst wp_s0; qsta wp_s2
                        apply wp_mul_cv; apply wp_mul_vv; apply wp_neg_v
                        qsta wp_s3; qsta wp_s4; qsta wp_s6; apply wp_neg_v; qsta wp_s9
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hS3 hge hne) hQ)
          · ftactic =>
              have hk4 : q.kind = qssiSurfTorus := by
                have hle := hQOk.1
                have n3 : q.kind ≠ 3 := fun h =>
                  hc ((bv64_ofNat_eq_iff_qc hQK (b := 3) (by decide)).mpr h)
                unfold qssiSurfSphere qssiSurfTorus at *; omega
              obtain ⟨hT1, hT2, hT3, hT4⟩ := qcsg_pq_torus_ok hPlOk hQOk hPlId hQId hPlKind0 hk4
              repeat (
                first
                | apply wp_add_vc | apply wp_load64_qc lq4' | apply wp_load64_qc lq5'
                | apply wp_load64_qc lq6' | apply wp_load64_qc lq11' | apply wp_load64_qc lq10'
                | apply wp_load64_qc lq7' | apply wp_load64_qc lq8' | apply wp_load64_qc lq9')
              clear lq4' lq5' lq6' lq7' lq8' lq9' lq10' lq11' hPlOk hQOk hPlKind0 hQGe3
                hQK hPlId hQId hk4
              sym =>
                fsteps_nogrp
                ftactic =>
                  qst wp_s12
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt := hc; qst wp_s3
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hT1 hlt) hQ)
                    · ftactic =>
                        have hsl := hc; rename_i hge heq; qst wp_s3
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hT2 hge heq hsl) hQ)
                    · ftactic =>
                        have hg0 := hc; rename_i hge heq hsl; qst wp_s0; qsta wp_s2; qsta wp_s14
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hT3 hge (Or.inr hsl) (Or.inl hg0)) hQ)
                    · ftactic =>
                        have hs0 := hc; rename_i hge heq hsl hgn; qst wp_s0; qsta wp_s2; qsta wp_s14
                        exact wp_ret_c (qcsg_ssi_finish1 hm
                          (hT3 hge (Or.inr hsl) (Or.inr ⟨heq, hs0⟩)) hQ)
                    · ftactic =>
                        have hsn := hc; rename_i hge heq hsl hgn; qst wp_s0; qsta wp_s2; qsta wp_s3
                        exact wp_ret_c (qcsg_ssi_finish1 hm
                          (hT4 hge (Or.inr hsl) hgn (Or.inr hsn)) hQ)
                    · ftactic =>
                        have hg0 := hc; rename_i hge hna; qst wp_s0; qsta wp_s2; qsta wp_s14
                        exact wp_ret_c (qcsg_ssi_finish1 hm (hT3 hge (Or.inl hna) (Or.inl hg0)) hQ)
                    · ftactic =>
                        have hgn := hc; rename_i hge hna; qst wp_s0; qsta wp_s2; qsta wp_s3
                        exact wp_ret_c (qcsg_ssi_finish1 hm
                          (hT4 hge (Or.inl hna) hgn (Or.inl hna)) hQ)
#assert_std3 brep_qcsg_pq_sph_tor_wp
/-- 5. FrameCalc V2.10 WP proof for `brep_qcsg_classify_plane_quadric`. -/
public theorem brep_qcsg_classify_plane_quadric_wp (Γ : Env)
    (hChk : Γ.Has "brep_qcsg_check_surf" brepQcsgCheckSurfSpec)
    (hPC : Γ.Has "brep_qcsg_pq_plane_cyl" brepQcsgPqPlaneCylSpec)
    (hCone : Γ.Has "brep_qcsg_pq_cone" brepQcsgPqConeSpec)
    (hST : Γ.Has "brep_qcsg_pq_sph_tor" brepQcsgPqSphTorSpec) :
    ∀ xs m Q X, brepQcsgClassifyPlaneQuadricSpec xs m Q X →
      Func.wp Γ brep_qcsg_classify_plane_quadric.body xs m Q X := by
  dsimp [brep_qcsg_classify_plane_quadric]
  rintro ⟨plPtr, qPtr, outPtr, ⟨⟩⟩ m Q X ⟨pl, q, R, hm, hR, hQ0⟩
  have hQ : QcHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hRoPl := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).1)
  have hRoQ := qcsgSurfRoAt_frame hm (fun mR h => (hR mR h).2)
  have hPlK := hRoPl.2.1; have lp1 := hRoPl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQK := hRoQ.2.1; have lq1 := hRoQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1N : (1 : BitVec 64).toNat = 1 := rfl; have hQKn := bv64_ofNat_toNat_qc hQK
  unfold Func.wp brep_qcsg_classify_plane_quadric_body; apply wp_call_of_spec; apply hChk
  dsimp only [vals, Arg.val, brepQcsgCheckSurfSpec]; refine ⟨pl, hRoPl, fun r1 _ hIff1 => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => exact fail6_mut_post (fun hOk => hc (hIff1.mpr hOk.1)) hQ
    ftactic =>
      have hPlOk : QcsgSurfOk pl := hIff1.mp hc; apply wp_call_of_spec; apply hChk
      dsimp only [vals, Arg.val, brepQcsgCheckSurfSpec]; refine ⟨q, hRoQ, fun r2 _ hIff2 => ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic => exact fail6_mut_post (fun hOk => hc (hIff2.mpr hOk.2.1)) hQ
        ftactic =>
          have hQOk : QcsgSurfOk q := hIff2.mp hc
          sym =>
            fsteps_nogrp; ftactic => apply wp_load64_qc lp1
            fsteps_nogrp
            · ftactic =>
                exact fail6_mut_post (fun hOk =>
                  hc ((bv64_ofNat_eq_iff_qc hPlK (b := 0) (by decide)).mpr hOk.2.2)) hQ
            ftactic =>
              have hPlKind0 : pl.kind = qssiSurfPlane :=
                (bv64_ofNat_eq_iff_qc hPlK (b := 0) (by decide)).mp hc
              have hAllOk : QcsgSurfOk pl ∧ QcsgSurfOk q ∧ pl.kind = qssiSurfPlane :=
                ⟨hPlOk, hQOk, hPlKind0⟩
              have hRet : ∀ m', (QcsgSsiResultAt outPtr (qcsgClassifyPlaneQuadric pl q) ⋆ R) m' →
                  Q (1#64, ()) m' := fun m' hm' =>
                hQ.val 1#64 m' (Or.inl rfl) ⟨fun _ => hAllOk, fun _ => rfl⟩
                  (fun _ => hm') (fun h => absurd h (by decide))
              sym =>
                fsteps_nogrp; ftactic => apply wp_load64_qc lq1
                fsteps_nogrp
                · ftactic =>
                    have hLe : q.kind ≤ qssiSurfCylinder := by unfold qssiSurfCylinder; omega
                    apply wp_call_of_spec; apply hPC
                    dsimp only [vals, Arg.val, brepQcsgPqPlaneCylSpec]
                    exact ⟨pl, q, R, hPlOk, hQOk, hPlKind0, hLe, hm, hR, hRet⟩
                · ftactic =>
                    have hk2 : q.kind = qssiSurfCone :=
                      (bv64_ofNat_eq_iff_qc hQK (b := 2) (by decide)).mp hc
                    apply wp_call_of_spec; apply hCone
                    dsimp only [vals, Arg.val, brepQcsgPqConeSpec]
                    exact ⟨pl, q, R, hPlOk, hQOk, hPlKind0, hk2, hm, hR, hRet⟩
                · ftactic =>
                    have hne2 : q.kind ≠ 2 := fun h =>
                      hc ((bv64_ofNat_eq_iff_qc hQK (b := 2) (by decide)).mpr h)
                    have hGe : qssiSurfSphere ≤ q.kind := by unfold qssiSurfSphere; omega
                    apply wp_call_of_spec; apply hST
                    dsimp only [vals, Arg.val, brepQcsgPqSphTorSpec]
                    exact ⟨pl, q, R, hPlOk, hQOk, hPlKind0, hGe, hm, hR, hRet⟩
#assert_std3 brep_qcsg_classify_plane_quadric_wp
/-! ## 4. `<= std3` Compile-Time Axiom Guards (`100%` of Public Decls) -/
#assert_std3 QcHoldQ
#assert_std3 wp_load64_qc
#assert_std3 wp_store64_qc
#assert_std3 wp_store64_qc_eq
#assert_std3 bv64_ofNat_toNat_qc
#assert_std3 bv64_add1_toNat_qc
#assert_std3 bv64_mul32_qc
#assert_std3 bv64_mul64_qc
#assert_std3 bv64_mul128_qc
#assert_std3 bv64_ofInt_toInt_qc
#assert_std3 bv64_ofNat_eq_iff_qc
#assert_std3 bv64_ofInt_eq_iff_qc
#assert_std3 bv64_ofInt_eq_zero_iff_qc
#assert_std3 bv64_ofInt_slt_true_iff_qc
#assert_std3 bv64_ofInt_slt_false_iff_qc
#assert_std3 bv64_ofInt_mul_qc
#assert_std3 bv64_ofInt_add_qc
#assert_std3 bv64_ofInt_sub_qc
#assert_std3 bv64_neg_ofInt_qc
#assert_std3 bv64_sec_ok_qc
#assert_std3 bv64_sec_fail_qc
#assert_std3 bv64_or_eq_zero_iff_qc
#assert_std3 fail6_iff_qc
#assert_std3 qcsgSurfRoAt_frame
#assert_std3 qcsgSurfRoArrayAt_at_bv
#assert_std3 QcsgSsiResultInRange
#assert_std3 qcsgSsiResultAt_set_surfs
#assert_std3 fail6_ro_post
#assert_std3 fail6_mut_post
#assert_std3 fail2_eval_post
#assert_std3 qc_mul_le
#assert_std3 qc_sq_le
#assert_std3 qc_norm3_le
#assert_std3 qc_dot3_le
#assert_std3 qc_i64_of_abs
#assert_std3 qc_i64_zero
#assert_std3 bv64_ofInt_eq_0_iff_qc
#assert_std3 bv64_ofInt_slt_0_true_qc
#assert_std3 bv64_ofInt_slt_0_false_qc
#assert_std3 bv64_0_slt_ofInt_true_qc
#assert_std3 bv64_0_slt_ofInt_false_qc
#assert_std3 qcsgSsiWords
#assert_std3 QcsgSsiOk
#assert_std3 qcsg_ssi_ok_mk
#assert_std3 QcSsiMem
#assert_std3 wp_add_vc
#assert_std3 wp_sub_vv
#assert_std3 wp_mul_vv
#assert_std3 wp_mul_cv
#assert_std3 wp_neg_v
#assert_std3 wp_ret_c
#assert_std3 wp_s0
#assert_std3 wp_s1
#assert_std3 wp_s2
#assert_std3 wp_s3
#assert_std3 wp_s4
#assert_std3 wp_s5
#assert_std3 wp_s6
#assert_std3 wp_s9
#assert_std3 wp_s12
#assert_std3 wp_s13
#assert_std3 wp_s14
#assert_std3 qcsgStOff
#assert_std3 wp_s16_init_direct
#assert_std3 qcsgSsiSlot_to_arr
#assert_std3 qcsg_ssi_finish1

end LeanQbe.T.Examples.BRep.Proofs
