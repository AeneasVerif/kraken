/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk1
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard

/-!
# Fractional `REAL_LIT` Scaling & Bounded LCM Pre-Pass WP Proofs (`Sub.LfkScale`)

FrameCalc `<= std3` WP proofs for `cpc_lin_scale_const` and `cpc_lin_expr_lcm`, plus pure
`RealField` scaling / GCD-normalization soundness lemmas used by `Sub.Lfk2`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Pure Arithmetic, `RealField` Scaling & Rational Literal Lemmas -/

private theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ x.toNat from h))]
  rfl
private theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem u32_zext64_add_toNat {u : BitVec 32} {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.setWidth 64 u + BitVec.ofNat 64 k).toNat = u.toNat + k := by
  rw [BitVec.toNat_add, zext32_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add u.isLt hk) (by decide))]
private theorem u32_zext64_add_u32 (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, zext32_toNat, zext32_toNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide))]
private theorem u32_toNat_of_bv_eq {u : UInt32} {r k : BitVec 32}
    (h1 : r = u.toBitVec) (h2 : r = k) : u.toNat = k.toNat :=
  congrArg BitVec.toNat (h1.symm.trans h2)
private theorem lt_of_add3_le {a sz : Nat} (h : a + 3 ≤ sz) :
    a < sz ∧ a + 1 < sz ∧ a + 2 < sz :=
  ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h,
   Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) a) h,
   Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) a) h⟩
private theorem int_natAbs_lt {x : Int} {n : Nat}
    (hlo : -(n : Int) < x) (hhi : x < (n : Int)) : x.natAbs < n := by
  by_cases hnn : 0 ≤ x
  · exact Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg hnn]; exact hhi)
  · exact Int.ofNat_lt.mp (by
      rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge hnn))]
      exact Int.neg_lt_of_neg_lt hlo)
private theorem div16_lt_pow60 {pS : BitVec 64} {scrLen : Nat}
    (hfit : pS.toNat + scrLen < 2 ^ 64) : scrLen / 16 < 2 ^ 60 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
private theorem mul16_lt_pow64 {pS : BitVec 64} {scrLen k : Nat}
    (hfit : pS.toNat + scrLen < 2 ^ 64) (hk : k ≤ scrLen / 16) : 16 * k < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 16 hk) (Nat.mul_div_le scrLen 16))
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
private theorem mul16_add8_lt_pow64 {pS : BitVec 64} {scrLen k : Nat}
    (hfit : pS.toNat + scrLen < 2 ^ 64) (hk : k < scrLen / 16) : 16 * k + 8 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_left (by decide : 8 < 16) (16 * k))
    (Nat.mul_succ 16 k ▸ mul16_lt_pow64 hfit hk)
private theorem two_mul_lt {k cap : Nat} (h : k < cap) : 2 * k < 2 * cap :=
  Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem two_mul_add1_lt {k cap : Nat} (h : k < cap) : 2 * k + 1 < 2 * cap :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _)
    (Nat.mul_succ 2 k ▸ Nat.mul_le_mul_left 2 h)
private theorem lcm_sp1_add_le_cap {sp cap d : Nat} (hpos : 0 < sp) (hspLt : sp < 2 ^ 60)
    (hdLt : d < 2 ^ 32) (hnot : ¬ cap < (2 ^ 64 - 1 + sp + d) % 2 ^ 64) : sp - 1 + d ≤ cap := by
  have hsum : 2 ^ 64 - 1 + sp + d = 2 ^ 64 + (sp - 1 + d) := calc
    2 ^ 64 - 1 + sp + d = 2 ^ 64 - 1 + (1 + (sp - 1)) + d := by rw [Nat.add_sub_of_le hpos]
    _ = 2 ^ 64 + (sp - 1 + d) := by
      rw [← Nat.add_assoc (2 ^ 64 - 1) 1, Nat.sub_add_cancel (by decide : 1 ≤ 2 ^ 64),
        Nat.add_assoc]
  have hlt : sp - 1 + d < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hspLt) hdLt) (by decide)
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at hnot; exact Nat.le_of_not_lt hnot
private theorem extractLitLimbs?_one_sc {lits : Array UInt64} {a0 : Nat} (h : a0 < lits.size) :
    extractLitLimbs? lits a0 1 = some [lits.getD a0 0] := by simp [extractLitLimbs?, h, Array.getD]
private theorem extractLitLimbs?_three_sc {lits : Array UInt64} {a0 : Nat}
    (h : a0 + 3 ≤ lits.size) :
    extractLitLimbs? lits a0 3 =
      some [lits.getD a0 0, lits.getD (a0 + 1) 0, lits.getD (a0 + 2) 0] := by
  rcases lt_of_add3_le h with ⟨h0, h1, h2⟩; simp [extractLitLimbs?, Array.getD, h0, h1, h2]

private theorem limbsToRat?_three_ofFrac_mul {R : Type} [RealField R]
    {hdr mag den : UInt64} {q : Rat} {sc qSc cv : Int}
    (hhdr : hdr = 2 ∨ hdr = 3) (hdP : 1 < den.toNat)
    (hqDec : limbsToRat? [hdr, mag, den] = some q)
    (hsc : sc = qSc * (den.toNat : Int))
    (hcv : cv = if hdr = 2 then (mag.toNat : Int) else -(mag.toNat : Int)) :
    RealField.ofInt (R := R) sc * RealField.ofRat (R := R) q =
      RealField.ofInt (R := R) (qSc * cv) := by
  have hdenNe0 : den.toNat ≠ 0 := Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hdP)
  have hqEq : q = mkRat cv den.toNat := by
    rcases hhdr with rfl | rfl <;> (
      unfold limbsToRat? at hqDec
      simp only [show ((2 : UInt64) >>> 1).toNat = 1 from rfl,
        show ((3 : UInt64) >>> 1).toNat = 1 from rfl,
        show ((2 : UInt64) &&& 1) = 0 from rfl, show ((3 : UInt64) &&& 1) = 1 from rfl,
        show (UInt64.ofNat 1 <<< 1) = 2 from rfl,
        show ((0 : UInt64) ||| 2) = 2 from rfl, show ((1 : UInt64) ||| 2) = 3 from rfl,
        show splitAtExact 1 [mag, den] = some ([mag], [den]) from rfl] at hqDec
      split at hqDec
      · cases hqDec
      · split at hqDec
        · cases hqDec
        · split at hqDec
          · cases hqDec
          · simp only [Option.some.injEq] at hqDec
            rw [← hqDec, hcv]; simp [limbsToNat])
  rw [hqEq, hsc, RealField.ofRat_mkRat _ hdenNe0, RealField.ofInt_mul, RealField.ofInt_natCast,
    Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Semiring.mul_assoc,
    Lean.Grind.CommSemiring.mul_comm (RealField.ofInt (R := R) cv),
    ← Lean.Grind.Semiring.mul_assoc (RealField.fromNat (R := R) den.toNat),
    Lean.Grind.Field.mul_inv_cancel (RealField.fromNat_ne_zero hdenNe0),
    Lean.Grind.Semiring.one_mul, ← RealField.ofInt_mul]

public theorem linAccEvalReal_scale_of_mul {R : Type} [RealField R]
    (val : Nat → R) (g : Int) {xs ys : List Int}
    (hlen : xs.length = ys.length) (hpos : 0 < xs.length)
    (hmul : ∀ i < xs.length, xs.getD i 0 = g * ys.getD i 0) :
    linAccEvalReal val xs = RealField.ofInt (R := R) g * linAccEvalReal val ys := by
  have hfold : ∀ n, n + 1 ≤ xs.length →
      (List.range n).foldl (fun s k => s + RealField.ofInt (xs.getD (k + 1) 0) * val (k + 1))
        (RealField.ofInt (xs.getD 0 0)) =
      RealField.ofInt (R := R) g *
        (List.range n).foldl (fun s k => s + RealField.ofInt (ys.getD (k + 1) 0) * val (k + 1))
          (RealField.ofInt (ys.getD 0 0)) := by
    intro n; induction n with
    | zero =>
      intro _; simp only [List.range_zero, List.foldl_nil]; rw [hmul 0 hpos, RealField.ofInt_mul]
    | succ k ih =>
      intro h
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_succ_le h), hmul (k + 1) (Nat.lt_of_succ_le h), RealField.ofInt_mul,
        Lean.Grind.Semiring.mul_assoc, ← Lean.Grind.Semiring.left_distrib]
  unfold linAccEvalReal; rw [← hlen]
  exact hfold (xs.length - 1) (Nat.le_of_eq (Nat.sub_add_cancel hpos))

public theorem lfk_atom_holds_of_acc_zero_real_scaled {R : Type} [RealField R]
    {ctx : Lean.Grind.Linarith.Context R} {kind : Linarith.HypKind}
    {terms : List Linarith.LinTerm} {rel : Nat} {a b : R} {scale g : Int}
    (hsPos : 0 < scale) (hgPos : 0 < g)
    (hrel : (rel = 0 ∧ a ≤ b) ∨ (rel = 1 ∧ a < b) ∨ (rel = 2 ∧ a = b))
    (hmatch : (kind = .le ∧ (rel = 0 ∨ rel = 1 ∨ rel = 2)) ∨
              (kind = .lt ∧ rel = 1) ∨ (kind = .eq ∧ rel = 2))
    (hden : RealField.ofInt (R := R) g * Linarith.denoteTerms ctx terms =
            RealField.ofInt (R := R) scale * (a - b)) :
    Linarith.LinHyp.holds ctx ⟨kind, terms⟩ := by
  have hsR : (0 : R) < RealField.ofInt (R := R) scale := by
    rw [← RealField.ofInt_zero (R := R)]; exact RealField.ofInt_lt_iff.mpr hsPos
  have hgR : (0 : R) < RealField.ofInt (R := R) g := by
    rw [← RealField.ofInt_zero (R := R)]; exact RealField.ofInt_lt_iff.mpr hgPos
  have hgNe0 : RealField.ofInt (R := R) g ≠ 0 :=
    RealField.ofInt_ne_zero_iff.mpr (Int.ne_of_gt hgPos)
  have hle_of_mul : ∀ {x : R}, RealField.ofInt (R := R) g * x ≤ 0 → x ≤ 0 := fun {x} hx => by
    by_cases h : x ≤ 0
    · exact h
    · have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (Std.not_le.mp h) hgR
      rw [Lean.Grind.Semiring.mul_zero] at h1; exact absurd hx (Std.not_le.mpr h1)
  have hlt_of_mul : ∀ {x : R}, RealField.ofInt (R := R) g * x < 0 → x < 0 := fun {x} hx => by
    by_cases h : x < 0
    · exact h
    · have h1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (Std.not_lt.mp h)
        (Std.le_of_lt hgR)
      rw [Lean.Grind.Semiring.mul_zero] at h1; exact absurd hx (Std.not_lt.mpr h1)
  have heq_of_mul : ∀ {x : R}, RealField.ofInt (R := R) g * x = 0 → x = 0 := fun hx => by
    have h1 := congrArg ((RealField.ofInt (R := R) g)⁻¹ * ·) hx
    rwa [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel hgNe0,
      Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.mul_zero] at h1
  have hab_le : a ≤ b → RealField.ofInt (R := R) g * Linarith.denoteTerms ctx terms ≤ 0 := by
    intro h
    have hsub : a - b ≤ 0 := by
      have h1 := Lean.Grind.OrderedAdd.add_le_left h (-b)
      rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h1
    rw [hden]
    have h2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hsub (Std.le_of_lt hsR)
    rwa [Lean.Grind.Semiring.mul_zero] at h2
  have hab_lt : a < b → RealField.ofInt (R := R) g * Linarith.denoteTerms ctx terms < 0 := by
    intro h
    have hsub : a - b < 0 := by
      have h1 := Lean.Grind.OrderedAdd.add_lt_left h (-b)
      rwa [← Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommGroup.add_neg_cancel] at h1
    rw [hden]
    have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hsub hsR
    rwa [Lean.Grind.Semiring.mul_zero] at h2
  have hab_eq : a = b → RealField.ofInt (R := R) g * Linarith.denoteTerms ctx terms = 0 := by
    intro h; rw [hden, h, Lean.Grind.AddCommGroup.sub_self, Lean.Grind.Semiring.mul_zero]
  unfold Linarith.LinHyp.holds
  rcases hmatch with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hrel with ⟨_, hle⟩ | ⟨_, hlt⟩ | ⟨_, heq⟩
    · exact hle_of_mul (hab_le hle)
    · exact hle_of_mul (Std.le_of_lt (hab_lt hlt))
    · rw [heq_of_mul (hab_eq heq)]; exact Std.IsPreorder.le_refl 0
  · rcases hrel with ⟨h0, _⟩ | ⟨_, hlt⟩ | ⟨h2, _⟩
    · exact absurd h0 (by decide)
    · exact hlt_of_mul (hab_lt hlt)
    · exact absurd h2 (by decide)
  · rcases hrel with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, heq⟩
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · exact heq_of_mul (hab_eq heq)

/-! ## 2. Local Helpers for `cpc_lin_scale_const_wp` & `cpc_lin_expr_lcm_wp` -/

public theorem bv64_abs_i64 {sc : BitVec 64}
    (hlo : -0x10000000000000 < sc.toInt) (hhi : sc.toInt < 0x10000000000000) :
    (sc.toInt < 0 → (-sc).toNat = sc.toInt.natAbs) ∧
    (0 ≤ sc.toInt → sc.toNat = sc.toInt.natAbs) := by
  have _ := hhi
  have toNat_of_nonneg : ∀ (x : BitVec 64), 0 ≤ x.toInt → x.toNat = x.toInt.natAbs := by
    intro x hnn; have h2 := BitVec.toInt_eq_toNat_cond x
    split at h2
    · rw [h2, Int.natAbs_natCast]
    · have hneg : x.toInt < 0 := by rw [h2]; exact Int.sub_neg_of_lt (Int.ofNat_lt.mpr x.isLt)
      exact absurd hneg (Int.not_lt.mpr hnn)
  refine ⟨fun hlt => ?_, toNat_of_nonneg sc⟩
  have hneg : (-sc).toInt = -sc.toInt := by
    rw [BitVec.toInt_neg_of_ne_intMin]; intro hm
    have h1 : (BitVec.intMin 64).toInt = -(2 ^ 63 : Int) := by decide
    rw [hm, h1] at hlo; exact absurd hlo (by decide)
  have h1 := toNat_of_nonneg (-sc) (by rw [hneg]; exact Int.le_of_lt (Int.neg_pos.mpr hlt))
  rwa [hneg, Int.natAbs_neg] at h1

private theorem wp_lit_base_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hLitBase : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec) {aIn0 aCert : Arg Val i64}
    {aNid : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} (hdag : RawDagFramed true aIn0.val in0 aCert.val cert)
    (hm : (bytes aIn0.val in0 ⋆ bytes aCert.val cert ⋆ R) m)
    (hk : wp Γ Q X (k (if aNid.val.toNat < (probHdrAt in0).toWire.nNodes.toNat then
      aIn0.val + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
      else aCert.val + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_lit_base" (aIn0, aCert, aNid, ()) k) m
      := by
  apply wp_call_of_spec; dsimp only [vals]; exact hLitBase _ m _ X ⟨in0, cert, R, hdag, hm, hk⟩

private theorem wp_lit_bnd_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hLitBnd : Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec) {aIn0 aCert : Arg Val i64}
    {aNid : Arg Val i32} {k : Tup Val [i32] → Expr Val Cont rs} {in0 cert : List UInt8}
    {R : Mem 64 → Prop} (hdag : RawDagFramed true aIn0.val in0 aCert.val cert)
    (hm : (bytes aIn0.val in0 ⋆ bytes aCert.val cert ⋆ R) m)
    (hk : wp Γ Q X (k (if aNid.val.toNat < (probHdrAt in0).toWire.nNodes.toNat then
      (probHdrAt in0).toWire.nLit.toBitVec else (certHdrAt cert).toWire.nLitX.toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_lit_bound" (aIn0, aCert, aNid, ()) k) m
      := by
  apply wp_call_of_spec; dsimp only [vals]; exact hLitBnd _ m _ X ⟨in0, cert, R, hdag, hm, hk⟩

private theorem wp_lit_u64_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {R : Mem 64 → Prop} {nid : Nat} {aBase aIdx : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hbase : aBase.val = if nid < (probHdrAt in0).toWire.nNodes.toNat then
      p0 + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
      else pC + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff)
    (hidx : aIdx.val.toNat < ((⟨p, c⟩ : DagView).litsForNode nid).size)
    (hk : wp Γ Q X
      (k ((((⟨p, c⟩ : DagView).litsForNode nid).getD aIdx.val.toNat 0).toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u64" (aBase, aIdx, ()) k) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  apply wp_call_of_spec; dsimp only [vals]
  by_cases hlt : nid < p.nodes.size
  · have hltH : nid < (probHdrAt in0).toWire.nNodes.toNat := by rwa [← hpHdr, ← hnP]
    simp only [DagView.litsForNode, hlt, ↓reduceIte] at hidx hk
    rcases prob_lit_eq_u64AtByteOff hctx.2.1 hidx with ⟨hbnd, hlitEq⟩
    refine hRd64 _ m _ X ⟨p0, in0, p.header.layout.litOff, bytes pC cert ⋆ R,
      by rw [hbase]; simp only [hltH, ↓reduceIte, hpHdr], hctx.1.2.1,
      by rwa [Nat.mul_succ, ← Nat.add_assoc] at hbnd, by fperm hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hlitEq]
      at hk
  · have hltH : ¬ nid < (probHdrAt in0).toWire.nNodes.toNat := by rwa [← hpHdr, ← hnP]
    simp only [DagView.litsForNode, hlt, ↓reduceIte] at hidx hk
    rcases cert_litX_eq_u64AtByteOff hctx.2.2.1 hidx with ⟨hbnd, hlitEq⟩
    have hcertFit : pC.toNat + cert.length < 2 ^ 64 := (rawDagCtx_bounds hctx).2.1
    refine hRd64 _ m _ X ⟨pC, cert, c.header.layout.litXOff, bytes p0 in0 ⋆ R,
      by rw [hbase]; simp only [hltH, ↓reduceIte, hcHdr],
      hcertFit, by rwa [Nat.mul_succ, ← Nat.add_assoc] at hbnd, by fperm hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hlitEq]
      at hk

private theorem realLit_isSome_of_rawDagCtx {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {tid : Nat} {nr : NodeRec}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (hnr : (⟨p, c⟩ : DagView).nodeRec? tid = some nr)
    (har : nr.ar = .literal) (hop : nr.op = NodeOp.realLit.toUInt16)
    {limbs : List UInt64}
    (hex : extractLitLimbs? ((⟨p, c⟩ : DagView).litsForNode tid) nr.a0.toNat nr.a1.toNat =
      some limbs) :
    (⟨p, c⟩ : DagView).nodeSortExt tid = .real ∧ ∃ q : Rat, limbsToRat? limbs = some q := by
  rcases dag_node_val hctx htid hnr with ⟨sorts, syms, syR, pref, info, _, _, hsortEq, hvnM⟩
  have hvalEq : validateNodeRec? ((⟨p, c⟩ : DagView).poolForNode tid)
      ((⟨p, c⟩ : DagView).litsForNode tid) sorts syms pref nr = some info := by
    cases wfMode with
    | qfBasic => exact hvnM
    | fullDtQuant =>
      unfold validateNodeRecMode? at hvnM
      by_cases hS : nr.sortId.toNat < sorts.size
      · simp only [hS, ↓reduceDIte, Bind.bind, Option.bind, hop, NodeOp.ofUInt16?_toUInt16, har]
          at hvnM
        exact hvnM
      · simp [hS] at hvnM
  unfold validateNodeRec? at hvalEq
  have hopS : NodeOp.ofUInt16? nr.op = some .realLit := by rw [hop]; rfl
  split at hvalEq
  · simp only [Bind.bind, Option.bind, hopS, har] at hvalEq
    split at hvalEq
    · cases hvalEq
    · rw [hex] at hvalEq; dsimp only [NodeOp.casesOn] at hvalEq
      split at hvalEq
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hcond
        simp only [Option.some.injEq] at hvalEq
        subst hvalEq
        exact ⟨hsortEq.symm, hcond.2⟩
      · cases hvalEq
  · cases hvalEq

/-! ## 3. `cpc_lin_scale_const_wp` -/

local fc_recipe! lfk_ret0 (herr h) :=
  "c0_hsplit_nobound\n· c0fg; exact $herr\nrevert hc; intro $h"
local fc_recipe! lfk_ret0_ (herr) := "c0_hsplit_nobound\n· c0fg; exact $herr\nclear hc"
local fc_recipe! lfk_ret0_r (herr h) :=
  "c0_hsplit_nobound\nrotate_left\n· c0fg; exact $herr\nrevert hc; intro $h"
local fc_recipe! lfk_ret0_r_ (herr) :=
  "c0_hsplit_nobound\nrotate_left\n· c0fg; exact $herr\nclear hc"
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail3 {α β γ : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → γ → Expr Val Cont [i64]} {a : α} {b : β} {c : γ}
    (h : ∀ k1 k2 k3, a = k1 → b = k2 → c = k3 → wp Γ Q X (f k1 k2 k3) m) :
    wp Γ Q X (f a b c) m := h a b c rfl rfl rfl
private theorem wp_let_tail5 {α β γ δ ε : Type} {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {f : α → β → γ → δ → ε → Expr Val Cont [i64]}
    {a : α} {b : β} {c : γ} {d : δ} {e : ε}
    (h : ∀ k1 k2 k3 k4 k5, a = k1 → b = k2 → c = k3 → d = k4 → e = k5 →
      wp Γ Q X (f k1 k2 k3 k4 k5) m) : wp Γ Q X (f a b c d e) m :=
  h a b c d e rfl rfl rfl rfl rfl

private c0_subexpr_slice! scaleConstSlice from cpc_lin_scale_const_body at []
  cut [kScaleBody at [after_call "cpc_lin_read_const", to_jnz, jnzF, after_call "cpc_rd_u64",
         after_call "cpc_rd_u64", after_call "cpc_rd_u64", to_group, body 0]]

public theorem cpc_lin_scale_const_wp (Γ : Env)
    (hReadC : Γ.Has "cpc_lin_read_const" cpcLinReadConstSpec)
    (hMul : Γ.Has "cpc_lin_mul_i64" cpcLinMulI64Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hLitBase : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hLitBnd : Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) :
    ∀ xs m Q X, cpcLinScaleConstSpec xs m Q X →
      Func.wp Γ cpc_lin_scale_const_body xs m Q X := by
  rintro ⟨p0, pC, tid, sc, aS, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, hasLe, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (fun h => absurd h (by decide))
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := (rawDagCtx_bounds hctx).2.2.1
  have htidD : tid.toNat < d.nNodes := htL
  fsplit_wp scaleConstSlice_eq
  refine wp_let_tail fun kScaleBody hkScaleBody => ?_
  unfold scaleConstSlice
  c0_hcall hReadC
  refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, hasLe, hm,
    fun cenc hcencOk => ?_⟩
  c0_hsplit_nobound
  · rcases hcencOk hc with ⟨_, _, hshLt, hcvVal⟩
    have hcvBv : ((cenc >>> (OfNat.ofNat 1 : Nat)) - (4503599627370496 : Val i64)).toInt = _ :=
      bv64_sub_off52_toInt hshLt
    c0fg; c0_hcall hMul
    intro r hrOk; apply hQ r; intro hr1
    rcases hrOk hr1 with ⟨hpLo, hpHi, hpSh, hpMul⟩
    rw [hcvBv] at hpMul
    refine ⟨hpLo, hpHi, hpSh, ?_⟩
    by_cases has0 : aS = 0#64 <;> simp only [has0, ↓reduceIte] at hcvVal ⊢
    · rcases hcvVal with ⟨hsI, hvI⟩
      exact ⟨hsI, fun ival hih => by rw [hvI ival hih, hpMul]⟩
    · rcases hcvVal with ⟨hsI, hvI⟩ | ⟨hsR, hvR⟩
      · exact Or.inl ⟨hsI, fun ival hih => by rw [hvI ival hih, hpMul]⟩
      · exact Or.inr ⟨hsR, fun R _ ival rval hrh => by
          rw [hvR R ival rval hrh, ← RealField.ofInt_mul, hpMul]⟩
  · frecipe lfk_ret0 hret0 hasNe
    obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htidD
    have hbNr := nodeRec_bounds_of_rawDagCtx hctx htidD hnr
    refine wp_call_node_addr hAddr hdag hm rfl rfl (by dsimp [Arg.val]; rwa [hnbEq]) ?_
    refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
      (congrArg (_ + ·) rfl) ?_
    c0fg
    refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
      (congrArg (_ + ·) rfl) ?_
    frecipe lfk_ret0 hret0 har4B; frecipe lfk_ret0 hret0 hopRB
    refine wp_load_nr_a1 hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
      (congrArg (_ + ·) rfl) ?_
    frecipe lfk_ret0 hret0 ha13B
    have harLit : nr.ar = .literal :=
      cpc_arity_eq_of_bv32 (hbNr.2.2.2.2.2.2.2.2.1.symm.trans har4B)
    have hopR : nr.op = NodeOp.realLit.toUInt16 :=
      cpc_u16_eq_of_bv32 (hbNr.2.2.2.2.2.2.2.1.symm.trans hopRB)
    have ha1_3 : nr.a1.toNat = 3 := u32_toNat_of_bv_eq hbNr.2.2.2.2.2.1 ha13B
    have hlit3 : nr.a0.toNat + 3 ≤ (d.litsForNode tid.toNat).size :=
      ha1_3 ▸ hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harLit
    rcases lt_of_add3_le hlit3 with ⟨h0Lt, h1Lt, h2Lt⟩
    refine wp_lit_base_sc hLitBase hdag hm ?_
    refine wp_lit_bnd_sc hLitBnd hdag hm ?_
    refine wp_load_nr_a0 hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
    frecipe lfk_ret0_ hret0
    have ha0Eq : (rawNodeRec in0 cert tid.toNat).a0 = nr.a0.toBitVec := hbNr.2.2.2.2.1
    have ha0W : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0).toNat = nr.a0.toNat := by
      rw [ha0Eq, zext32_toNat]; rfl
    have ha0W1 : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (1 : Val i64)).toNat =
        nr.a0.toNat + 1 := by rw [ha0Eq]; exact u32_zext64_add_toNat (k := 1) (by decide)
    have ha0W2 : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (2 : Val i64)).toNat =
        nr.a0.toNat + 2 := by rw [ha0Eq]; exact u32_zext64_add_toNat (k := 2) (by decide)
    c0fg; refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
      (by dsimp only [Arg.val]; rw [ha0W]; exact h0Lt) ?_
    c0fg; refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
      (by dsimp only [Arg.val]; rw [ha0W1]; exact h1Lt) ?_
    c0fg; refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
      (by dsimp only [Arg.val]; rw [ha0W2]; exact h2Lt) ?_
    let lits := d.litsForNode tid.toNat
    let hdrU := lits.getD nr.a0.toNat 0
    let magU := lits.getD (nr.a0.toNat + 1) 0
    let denU := lits.getD (nr.a0.toNat + 2) 0
    have hex3 : extractLitLimbs? lits nr.a0.toNat nr.a1.toNat = some [hdrU, magU, denU] := by
      rw [ha1_3]; exact extractLitLimbs?_three_sc hlit3
    rcases realLit_isSome_of_rawDagCtx hctx htidD hnr harLit hopR hex3 with ⟨hsortR, qRat, hqDec⟩
    refine wp_join_grp_mem (fun _ => hdrU = 2 ∨ hdrU = 3) (fun _ hhdrU => ?_) (fun _ hJh => ?_)
    · rw [← hkScaleBody]
      frecipe lfk_ret0_ hret0; frecipe lfk_ret0 hret0 hmagLtB
      frecipe lfk_ret0 hret0 hdenGt1B; frecipe lfk_ret0 hret0 hscLoB
      frecipe lfk_ret0 hret0 hscHiB
      have hmLt : magU.toNat < 0x10000000000000 := by
        dsimp only [Arg.val] at hmagLtB; rw [ha0W1] at hmagLtB; exact Nat.lt_of_not_ge hmagLtB
      have hdGt1 : 1 < denU.toNat := by
        dsimp only [Arg.val] at hdenGt1B; rw [ha0W2] at hdenGt1B; exact Nat.lt_of_not_ge hdenGt1B
      have hscLo : -0x10000000000000 < sc.toInt := bv64_gt_neg52 hscLoB
      have hscHi : sc.toInt < 0x10000000000000 := bv64_lt_pos52 hscHiB
      have habs := bv64_abs_i64 hscLo hscHi
      refine wp_join_grp_mem (ts := [i64]) (fun (absSc, ()) => absSc.toNat = sc.toInt.natAbs)
        (fun ⟨absSc, ⟨⟩⟩ habsEq => ?_) (fun _ hJabs => ?_)
      · have hdenNe0 : denU.toBitVec ≠ 0#64 := fun hz =>
          Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hdGt1) (congrArg BitVec.toNat hz)
        c0_hstep_nobound
        try (dsimp only [Arg.val]; rw [ha0W2]; exact hdenNe0)
        frecipe lfk_ret0 hret0 hmod0B
        have hmod0 : sc.toInt.natAbs % denU.toNat = 0 := by
          dsimp only [Arg.val] at hmod0B
          have h1 : (absSc % denU.toBitVec) = 0#64 := by rwa [ha0W2] at hmod0B
          have h2 := congrArg BitVec.toNat h1
          rw [BitVec.toNat_umod, habsEq] at h2; exact h2
        have hqNat : (absSc / denU.toBitVec).toNat = sc.toInt.natAbs / denU.toNat := by
          rw [BitVec.toNat_udiv, habsEq]; rfl
        have hqLt : (absSc / denU.toBitVec).toNat < 0x10000000000000 := by
          rw [hqNat]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (int_natAbs_lt hscLo hscHi)
        c0_hstep_nobound
        try (dsimp only [Arg.val]; rw [ha0W2]; exact hdenNe0)
        refine wp_join_grp_mem (ts := [i64])
          (fun (qScBv, ()) => sc.toInt = qScBv.toInt * (denU.toNat : Int))
          (fun ⟨qScBv, ⟨⟩⟩ hqScEq => ?_) (fun _ hJqSc => ?_)
        · refine wp_join_grp_mem (ts := [i64])
            (fun (cvBv, ()) => cvBv.toInt =
              if hdrU = 2 then (magU.toNat : Int) else -(magU.toNat : Int))
            (fun ⟨cvBv, ⟨⟩⟩ hcvEq => ?_) (fun _ hJcv => ?_)
          · c0fg; c0_hcall hMul
            intro r hrOk; apply hQ r; intro hr1
            rcases hrOk hr1 with ⟨hpLo, hpHi, hpSh, hpMul⟩
            refine ⟨hpLo, hpHi, hpSh, ?_⟩
            have hasNe' : aS ≠ 0#64 := hasNe
            simp only [hasNe', ↓reduceIte]
            refine Or.inr ⟨hsortR, fun R _ ival rval hrh => ?_⟩
            rw [hrh.2.1 tid.toNat htidD nr [hdrU, magU, denU] qRat hnr harLit hopR hex3 hqDec,
              limbsToRat?_three_ofFrac_mul (R := R) hhdrU hdGt1 hqDec hqScEq hcvEq, hpMul]
          · c0_hsplit_nobound
            · dsimp only [Arg.val] at hc
              have hh2 : hdrU = 2 := UInt64.eq_of_toBitVec_eq (by rwa [ha0W] at hc)
              c0fg; apply hJcv; simp only [hh2, ↓reduceIte]
              dsimp only [Arg.val]; rw [ha0W1]; exact (bv64_toInt_of_toNat_lt52 hmLt).1
            · dsimp only [Arg.val] at hc
              have hhNe2 : hdrU ≠ 2 := fun h2 => by
                rw [ha0W] at hc; exact hc (congrArg UInt64.toBitVec h2)
              c0fg; apply hJcv; simp only [hhNe2, ↓reduceIte]
              dsimp only [Arg.val]; rw [ha0W1]; exact (bv64_toInt_of_toNat_lt52 hmLt).2
        · c0_hsplit_nobound
          · have hlt0 : sc.toInt < 0 := by simpa [BitVec.slt] using hc
            c0fg; apply hJqSc
            dsimp only [Arg.val]; rw [ha0W2, (bv64_toInt_of_toNat_lt52 hqLt).2, hqNat]
            have hmul : (((sc.toInt.natAbs / denU.toNat : Nat) : Int)) * (denU.toNat : Int) =
                (sc.toInt.natAbs : Int) := by
              rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)]
            rw [Int.neg_mul, hmul, Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt0), Int.neg_neg]
          · have hge0 : 0 ≤ sc.toInt := Int.not_lt.mp (by simpa [BitVec.slt] using hc)
            c0fg; apply hJqSc
            dsimp only [Arg.val]; rw [ha0W2, (bv64_toInt_of_toNat_lt52 hqLt).1, hqNat]
            have hmul : (((sc.toInt.natAbs / denU.toNat : Nat) : Int)) * (denU.toNat : Int) =
                (sc.toInt.natAbs : Int) := by
              rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)]
            rw [hmul, Int.natAbs_of_nonneg hge0]
      · c0_hsplit_nobound
        · c0fg; exact hJabs _ (habs.1 (by simpa [BitVec.slt] using hc))
        · c0fg; exact hJabs _ (habs.2 (Int.not_lt.mp (by simpa [BitVec.slt] using hc)))
    · c0_hsplit_nobound
      · frecipe lfk_ret0 hret0 heq3B; dsimp only [Arg.val] at heq3B
        have hh3 : hdrU = 3 := UInt64.eq_of_toBitVec_eq (by rwa [ha0W] at heq3B)
        c0fg; exact hJh () (Or.inr hh3)
      · dsimp only [Arg.val] at hc
        have hh2 : hdrU = 2 := UInt64.eq_of_toBitVec_eq (by rwa [ha0W] at hc)
        c0fg; exact hJh () (Or.inl hh2)

/-! ## 4. `cpc_lin_expr_lcm_wp` Helpers & `cpc_lin_const_den_wp` -/

private abbrev LcmStkInv (nNodes : Nat) (sW : List (BitVec 64)) (sp : Nat) : Prop :=
  ∀ i < sp, (sW.getD (2 * i) 0#64).toNat < nNodes ∧
    1 ≤ (sW.getD (2 * i + 1) 0#64).toNat ∧ (sW.getD (2 * i + 1) 0#64).toNat < 0x04000000

private abbrev LcmMem (p0 pC pW pS : BitVec 64) (in0 cert : List UInt8) (st : CpcState)
    (scrLen : Nat) (sW : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let sCp := scrLen / 16
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
    array (t := i64) pS sW ⋆ region (pS + BitVec.ofNat 64 (16 * sCp)) (scrLen - 16 * sCp) ⋆ F

private theorem lcm_stk_off_even {pS idx : BitVec 64} (h : 16 * idx.toNat < 2 ^ 64) :
    pS + (idx <<< (OfNat.ofNat 1 : Nat)) * 8#64 =
      pS + BitVec.ofNat 64 (8 * (2 * idx.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  change ((idx <<< (1 : Nat)) * 8#64).toNat = _
  have h2 : 2 * idx.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)) h
  have hsh : (idx <<< (1 : Nat)).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h2]
  have h82 : 8 * (2 * idx.toNat) = 16 * idx.toNat := by rw [← Nat.mul_assoc]
  rw [BitVec.toNat_mul, hsh, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm (2 * idx.toNat) 8, h82, Nat.mod_eq_of_lt h]

private theorem lcm_stk_off_odd {pS idx : BitVec 64} (h : 16 * idx.toNat + 8 < 2 ^ 64) :
    pS + ((idx <<< (OfNat.ofNat 1 : Nat)) + 1#64) * 8#64 =
      pS + BitVec.ofNat 64 (8 * (2 * idx.toNat + 1)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  change (((idx <<< (1 : Nat)) + 1#64) * 8#64).toNat = _
  have h21 : 2 * idx.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16)) (by decide : 1 ≤ 8)) h
  have hsh : (idx <<< (1 : Nat)).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) h21)]
  have h1 : ((idx <<< (1 : Nat)) + 1#64).toNat = 2 * idx.toNat + 1 := by
    rw [BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h21]
  have h821 : 8 * (2 * idx.toNat + 1) = 16 * idx.toNat + 8 := by rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [BitVec.toNat_mul, h1, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm (2 * idx.toNat + 1) 8, h821, Nat.mod_eq_of_lt h]

private theorem nat_mul_pos_lt64 {a b : Nat} (ha1 : 1 ≤ a) (haHi : a < 0x04000000)
    (hb1 : 1 ≤ b) (hbHi : b < 0x04000000) : 1 ≤ a * b ∧ a * b < 2 ^ 64 :=
  ⟨Nat.mul_pos ha1 hb1, Nat.lt_trans (Nat.mul_lt_mul'' haHi hbHi) (by decide)⟩

private theorem bv64_gcd_ne0 {a b : BitVec 64} (ha1 : 1 ≤ a.toNat) (haHi : a.toNat < 0x04000000) :
    BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) ≠ 0#64 := by
  have h1 : 0 < Nat.gcd a.toNat b.toNat := Nat.gcd_pos_of_pos_left b.toNat ha1
  have h2 : Nat.gcd a.toNat b.toNat ≤ a.toNat := Nat.gcd_le_left b.toNat ha1
  intro hz; have h3 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt h2 haHi) (by decide))] at h3
  exact Nat.ne_of_gt h1 h3

private theorem lcm_stk_push1 {nNodes sp sCp : Nat} {sW : List (BitVec 64)}
    {t0 m0 : BitVec 64} (hsp : sp < sCp) (hsL : sW.length = 2 * sCp)
    (hinv : LcmStkInv nNodes sW sp) (ht0 : t0.toNat < nNodes)
    (hm1 : 1 ≤ m0.toNat) (hmHi : m0.toNat < 0x04000000) :
    LcmStkInv nNodes ((sW.set (2 * sp) t0).set (2 * sp + 1) m0) (sp + 1) := by
  intro i hi
  by_cases his : i < sp
  · have h2i : 2 * i + 1 < 2 * sp := two_mul_add1_lt his
    have h4 : 2 * sp ≠ 2 * i + 1 := Nat.ne_of_gt h2i
    have h2 : 2 * sp ≠ 2 * i := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) h2i)
    have h3 : 2 * sp + 1 ≠ 2 * i + 1 := Nat.ne_of_gt (Nat.lt_trans h2i (Nat.lt_succ_self _))
    have h1 : 2 * sp + 1 ≠ 2 * i :=
      Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_trans h2i (Nat.lt_succ_self _)))
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h1, List.getElem?_set_ne h2,
      List.getElem?_set_ne h3, List.getElem?_set_ne h4]
    simpa [List.getD_eq_getElem?_getD] using hinv i his
  · have hiE : i = sp := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt his)
    subst i
    have h1 : 2 * sp + 1 ≠ 2 * sp := Nat.ne_of_gt (Nat.lt_succ_self _)
    have h2 : 2 * sp < sW.length := hsL ▸ two_mul_lt hsp
    have h3 : 2 * sp + 1 < (sW.set (2 * sp) t0).length := by
      rw [List.length_set, hsL]; exact two_mul_add1_lt hsp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h1, List.getElem?_set_self h2,
      List.getElem?_set_self h3, Option.getD_some]
    exact ⟨ht0, hm1, hmHi⟩

private theorem lcm_stk_push2 {nNodes sp sCp : Nat} {sW : List (BitVec 64)}
    {t0 t1 m0 : BitVec 64} (hsp : sp + 2 ≤ sCp) (hsL : sW.length = 2 * sCp)
    (hinv : LcmStkInv nNodes sW sp) (ht0 : t0.toNat < nNodes) (ht1 : t1.toNat < nNodes)
    (hm1 : 1 ≤ m0.toNat) (hmHi : m0.toNat < 0x04000000) :
    LcmStkInv nNodes
      ((((sW.set (2 * sp) t0).set (2 * sp + 1) m0).set (2 * (sp + 1)) t1).set
        (2 * (sp + 1) + 1) m0) (sp + 2) := by
  have h1 := lcm_stk_push1 (sp := sp) (sCp := sCp)
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hsp) hsL hinv ht0 hm1 hmHi
  exact lcm_stk_push1 (sp := sp + 1) (sCp := sCp) hsp
    (by rw [List.length_set, List.length_set, hsL]) h1 ht1 hm1 hmHi

private theorem lcm_mem_views {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : LcmMem p0 pC pW pS in0 cert st scrLen sW F m) :
    let sCp := scrLen / 16
    (array (t := i64) pS sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      region (pS + BitVec.ofNat 64 (16 * sCp)) (scrLen - 16 * sCp) ⋆ F)) m ∧
    (bytes p0 in0 ⋆ bytes pC cert ⋆ (bytes pW st.toBytes ⋆ array (t := i64) pS sW ⋆
      region (pS + BitVec.ofNat 64 (16 * sCp)) (scrLen - 16 * sCp) ⋆ F)) m ∧
    (bytes pC cert ⋆ (bytes p0 in0 ⋆ bytes pW st.toBytes ⋆ array (t := i64) pS sW ⋆
      region (pS + BitVec.ofNat 64 (16 * sCp)) (scrLen - 16 * sCp) ⋆ F)) m := by
  unfold LcmMem at hm
  exact ⟨(by fperm hm), (by fperm hm), (by fperm hm)⟩

private theorem lcm_mem_of_stk {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) pS sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m) :
    LcmMem p0 pC pW pS in0 cert st scrLen sW F m := by
  fperm [LcmMem] hm

private theorem lcm_mem_uncarve_out {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : pS.toNat + scrLen < 2 ^ 64) (hsL : sW.length = 2 * (scrLen / 16))
    (hm : LcmMem p0 pC pW pS in0 cert st scrLen sW F m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m := by
  unfold LcmMem at hm
  have hr := uncarve_stk (R := bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)
    (m := m) hfit hsL (by fperm hm)
  fperm hr

public theorem cpc_lin_const_den_wp (Γ : Env)
    (hReadC : Γ.Has "cpc_lin_read_const" cpcLinReadConstSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hLitBase : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hLitBnd : Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) :
    ∀ xs m Q X, cpcLinConstDenSpec xs m Q X →
      Func.wp Γ cpc_lin_const_den_body xs m Q X := by
  rintro ⟨p0, pC, tid, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := (rawDagCtx_bounds hctx).2.2.1
  have htidD : tid.toNat < d.nNodes := htL
  dsimp only [Func.wp, cpc_lin_const_den_body]
  c0_hcall hReadC
  refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, by decide, hm, fun _ _ => ?_⟩
  c0_hsplit_nobound
  · c0fg; exact hQ 1#64 (Or.inr ⟨by decide, by decide⟩)
  obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htidD
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx htidD hnr
  refine wp_call_node_addr hAddr hdag hm rfl rfl (by dsimp [Arg.val]; rwa [hnbEq]) ?_
  refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0fg
  refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  frecipe lfk_ret0 hret0 har4B; frecipe lfk_ret0_ hret0
  refine wp_load_nr_a1 hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  frecipe lfk_ret0 hret0 ha13B
  have harLit : nr.ar = .literal :=
    cpc_arity_eq_of_bv32 (hbNr.2.2.2.2.2.2.2.2.1.symm.trans har4B)
  have ha1_3 : nr.a1.toNat = 3 := u32_toNat_of_bv_eq hbNr.2.2.2.2.2.1 ha13B
  have hlit3 : nr.a0.toNat + 3 ≤ (d.litsForNode tid.toNat).size :=
    ha1_3 ▸ hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harLit
  refine wp_lit_base_sc hLitBase hdag hm ?_
  refine wp_lit_bnd_sc hLitBnd hdag hm ?_
  refine wp_load_nr_a0 hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
  frecipe lfk_ret0_ hret0
  have ha0Eq : (rawNodeRec in0 cert tid.toNat).a0 = nr.a0.toBitVec := hbNr.2.2.2.2.1
  have ha0W2 : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (2 : Val i64)).toNat =
      nr.a0.toNat + 2 := by rw [ha0Eq]; exact u32_zext64_add_toNat (k := 2) (by decide)
  refine wp_load_nr_a0 hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
  c0fg; refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
    (by dsimp only [Arg.val]; rw [ha0W2]; exact (lt_of_add3_le hlit3).2.2) ?_
  frecipe lfk_ret0 hret0 hdenNzB; frecipe lfk_ret0 hret0 hdenLtB
  let denBv := (((⟨p, c⟩ : DagView).litsForNode tid.toNat).getD
    (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (2 : Val i64)).toNat 0).toBitVec
  have hd1 : 1 ≤ denBv.toNat :=
    Nat.pos_of_ne_zero fun hz => hdenNzB (BitVec.eq_of_toNat_eq hz)
  have hdHi : denBv.toNat < 0x04000000 := Nat.lt_of_not_ge hdenLtB
  c0fg; exact hQ denBv (Or.inr ⟨hd1, hdHi⟩)

/-! ## 5. `cpc_lin_expr_lcm_wp` -/

private theorem lcm_step_bound {l d : BitVec 64}
    (hl1 : 1 ≤ l.toNat) (hlHi : l.toNat < 0x04000000)
    (hd1 : 1 ≤ d.toNat) (hdHi : d.toNat < 0x04000000)
    (hqHi : (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)).toNat < 0x04000000)
    (hmHi : (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat < 0x04000000) :
    1 ≤ (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat ∧
    (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat < 0x04000000 := by
  refine ⟨?_, hmHi⟩
  have hgPos : 0 < Nat.gcd l.toNat d.toNat := Nat.gcd_pos_of_pos_left d.toNat hl1
  have hgLe : Nat.gcd l.toNat d.toNat ≤ d.toNat := Nat.gcd_le_right l.toNat hd1
  have hgBv : (BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)).toNat = Nat.gcd l.toNat d.toNat := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt hgLe hdHi) (by decide))]
  have hqPos : 1 ≤ (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)).toNat := by
    rw [BitVec.toNat_udiv, hgBv]; exact Nat.div_pos hgLe hgPos
  have hm := nat_mul_pos_lt64 hl1 hlHi hqPos hqHi
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hm.2]; exact hm.1

private theorem vloop_off_le {base v nv len : Nat} (hv : v < nv)
    (hbnd : base + 4 * (1 + nv) ≤ len) : base + 4 * (1 + v) + 4 ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hv 1)) base)
    hbnd

private theorem wp_lcm_vloop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {pC vmP nvBv : Val i64} {tid32 : Val i32} {cert : List UInt8}
    {auxOff vmO : Nat} {R : Mem 64 → Prop} {h1 h2 : _}
    {k : Tup Val [i32, i64] → Expr Val Cont rs}
    (hnvPos : 0 < nvBv.toNat) (hnvLe : nvBv.toNat ≤ 0x04000001)
    (hvmPtr : vmP = pC + BitVec.ofNat 64 (auxOff + vmO))
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hvmBnd : auxOff + vmO + 4 * (1 + nvBv.toNat) ≤ cert.length)
    (hmCert : (bytes pC cert ⋆ R) m)
    (hk : ∀ (mv : Val i32) (v : Val i64), (mv = 0#32 ∨ mv = 1#32) →
      wp Γ Q X (k (mv, v, ())) m) :
    wp Γ Q X (.group (sig := [[i32, i64]])
      (fun J => .cons (fun q =>
        .let_ (Op.mk (.cmp .ult i64 .bool h1) (Arg.var q.2.1, Arg.var nvBv, ())) fun c0 =>
          .jnz (Arg.var c0.1)
            (.group (sig := [[i32, i64]])
              (fun _ => .cons (fun q1 => .jump J.1 (Arg.var q1.1, Arg.var q1.2.1, ())) .nil)
              fun J1 =>
              .let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var q.2.1, ())) fun v1 =>
              .let_ (Op.mk (.shl i64) (Arg.var v1.1, Arg.imm 2, ())) fun off =>
              .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                (Arg.var vmP, Arg.var off.1, ()) fun rd =>
              .let_ (Op.mk (.zext 32 64) (Arg.var tid32, ())) fun t64 =>
              .let_ (Op.mk (.cmp .eq i64 .bool h2) (Arg.var rd.1, Arg.var t64.1, ())) fun ce =>
              .jnz (Arg.var ce.1) (.jump J1.1 (Arg.imm 1, Arg.var nvBv, ()))
                (.let_ (Op.mk (.add i64) (Arg.var q.2.1, Arg.imm 1, ())) fun vn =>
                  .jump J1.1 (Arg.var q.1, Arg.var vn.1, ())))
            (k q)) .nil)
      (fun J => .jump J.1 (Arg.imm 0, Arg.imm 1, ()))) m := by
  refine wp_loop_inv (ts := [i32, i64])
    (fun (mvBv, vBv, ()) mlV => mlV = m ∧ (mvBv = 0#32 ∨ mvBv = 1#32) ∧ vBv.toNat ≤ nvBv.toNat)
    (fun (_, vBv, ()) _ => nvBv.toNat - vBv.toNat)
    (fun _ hJv0 => by
      c0_hfast_nogrp_nobound
      exact hJv0 (0#32, 1#64, ()) m ⟨rfl, Or.inl rfl, hnvPos⟩)
    (fun _ ⟨mvBv, vBv, ⟨⟩⟩ mlV ⟨hmlV, hmv01, hvLe⟩ ihV => ?_)
  subst mlV; (try dsimp only [Blocks.get]); c0_hsplit_nobound
  rotate_left; · exact hk mvBv vBv hmv01
  have hvLt : vBv.toNat < nvBv.toNat := hc
  have hv1Lt60 : 1 + vBv.toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hvLe hnvLe) 1) (by decide)
  have hv1 : (1#64 + vBv).toNat = 1 + vBv.toNat := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hv1Lt60 (by decide))]
  have hvmOff : (((1 : Val i64) + vBv) <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + vBv.toNat) := by
    change ((1#64 + vBv) <<< (2 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, hv1, Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv1Lt60 (by decide)) (by decide))]
  refine wp_join_grp (fun (mv1, v1, ()) m1 => m1 = m ∧ (mv1 = 0#32 ∨ mv1 = 1#32) ∧
      v1.toNat ≤ nvBv.toNat ∧ vBv.toNat < v1.toNat)
    (fun ⟨mv1, v1, ⟨⟩⟩ m1 ⟨hm1, hmv1, hv1Le, hvInc⟩ => by
      subst m1; c0fg
      exact ihV (mv1, v1, ()) m (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hvInc hv1Le) hvInc)
        ⟨rfl, hmv1, hv1Le⟩)
    (fun _ hJv1 => by
      c0fg; c0_hcall hAux32
      refine ⟨pC, cert, auxOff + vmO, R, hvmPtr, hcertFit,
        by rw [hvmOff]; exact vloop_off_le hvLt hvmBnd, hmCert, ?_⟩
      c0_hsplit_nobound
      · c0fg; exact hJv1 (1#32, nvBv, ()) m ⟨rfl, Or.inr rfl, Nat.le_refl _, hvLt⟩
      · have hvInc : (vBv + (1 : Val i64)).toNat = vBv.toNat + 1 :=
          bv64_add1_toNat (Nat.lt_of_le_of_lt (Nat.le_trans hvLt hnvLe) (by decide))
        c0fg
        exact hJv1 (mvBv, vBv + (1 : Val i64), ()) m
          ⟨rfl, hmv01, hvInc ▸ hvLt, hvInc ▸ Nat.lt_succ_self _⟩)

private theorem wp_lcm_ploop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {ml : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {p0 pC pW pS pbase : Val i64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {st : CpcState} {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop}
    {tid32 : Val i32} {nr : NodeRec} {sp1Bv mden : Val i64} {h1 : _}
    {Jout : Cont [i64]}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (htid32Lt : tid32.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hnbEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes)
    (hscrFit : pS.toNat + scrLen < 2 ^ 64)
    (ha0Eq : (rawNodeRec in0 cert tid32.toNat).a0 = nr.a0.toBitVec)
    (ha1Eq : (rawNodeRec in0 cert tid32.toNat).a1 = nr.a1.toBitVec)
    (hpbase : pbase = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ tid32.toNat))
      p0 pC in0 cert)
    (hpoolFit : nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode tid32.toNat).size)
    (hpoolCh : ∀ j < nr.a1.toNat,
      ∀ h : nr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode tid32.toNat).size,
      (((⟨p, c⟩ : DagView).poolForNode tid32.toNat)[nr.a0.toNat + j]'h).toNat < tid32.toNat)
    (hspPLe : sp1Bv.toNat + nr.a1.toNat ≤ scrLen / 16)
    (hsL : sW.length = 2 * (scrLen / 16))
    (hmL : LcmMem p0 pC pW pS in0 cert st scrLen sW F ml)
    (hstk1 : LcmStkInv (⟨p, c⟩ : DagView).nNodes sW sp1Bv.toNat)
    (hmden1 : 1 ≤ mden.toNat) (hmdenHi : mden.toNat < 0x04000000)
    (hJout : ∀ (spC : Val i64) (mK : Mem 64),
      spC.toNat ≤ scrLen / 16 →
      (∃ stkC : List (BitVec 64), stkC.length = 2 * (scrLen / 16) ∧
        LcmMem p0 pC pW pS in0 cert st scrLen stkC F mK ∧
        LcmStkInv (⟨p, c⟩ : DagView).nNodes stkC spC.toNat) →
      Jout (spC, ()) mK) :
    let nrAddr : Val i64 := rawNodeAddr p0 pC in0 cert tid32.toNat
    wp Γ Q X (.group (sig := [[i64, i32]])
      (fun Jk => .cons (fun q =>
        .let_ (Op.mk (.add i64) (Arg.var nrAddr, Arg.imm 4, ())) fun a1p =>
        .load i32 (Arg.var a1p.1) fun a1v =>
        .let_ (Op.mk (.cmp .ult i32 .bool h1) (Arg.var q.2.1, Arg.var a1v, ())) fun ck =>
        .jnz (Arg.var ck.1)
          (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 1, ())) fun s2 =>
           .let_ (Op.mk (.mul i64) (Arg.var s2.1, Arg.imm 8, ())) fun o0 =>
           .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var o0.1, ())) fun ap0 =>
           .load i32 (Arg.var nrAddr) fun a0v =>
           .let_ (Op.mk (.zext 32 64) (Arg.var a0v, ())) fun a0w =>
           .let_ (Op.mk (.zext 32 64) (Arg.var q.2.1, ())) fun kw =>
           .let_ (Op.mk (.add i64) (Arg.var a0w.1, Arg.var kw.1, ())) fun idx =>
           .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
             (Arg.var pbase, Arg.var idx.1, ()) fun ch =>
           .let_ (Op.mk (.zext 32 64) (Arg.var ch.1, ())) fun chw =>
           .store (Arg.var chw.1) (Arg.var ap0.1)
             (.let_ (Op.mk (.shl i64) (Arg.var q.1, Arg.imm 1, ())) fun s2' =>
              .let_ (Op.mk (.add i64) (Arg.var s2'.1, Arg.imm 1, ())) fun s21 =>
              .let_ (Op.mk (.mul i64) (Arg.var s21.1, Arg.imm 8, ())) fun o1 =>
              .let_ (Op.mk (.add i64) (Arg.var pS, Arg.var o1.1, ())) fun ap1 =>
              .store (Arg.var mden) (Arg.var ap1.1)
                (.let_ (Op.mk (.add i64) (Arg.var q.1, Arg.imm 1, ())) fun spN =>
                 .let_ (Op.mk (.add i32) (Arg.var q.2.1, Arg.imm 1, ())) fun kN =>
                 .jump Jk.1 (Arg.var spN.1, Arg.var kN.1, ()))))
          (.jump Jout (Arg.var q.1, ()))) .nil)
      (fun Jk => .jump Jk.1 (Arg.var sp1Bv, Arg.imm 0, ()))) ml := by
  let d : DagView := ⟨p, c⟩
  let sCp := scrLen / 16
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  refine wp_loop_inv (ts := [i64, i32])
    (fun (spC, kC, ()) mlK => kC.toNat ≤ nr.a1.toNat ∧ spC.toNat = sp1Bv.toNat + kC.toNat ∧
      ∃ stkC : List (BitVec 64), stkC.length = 2 * sCp ∧
        LcmMem p0 pC pW pS in0 cert st scrLen stkC F mlK ∧ LcmStkInv d.nNodes stkC spC.toNat)
    (fun (_, kC, ()) _ => nr.a1.toNat - kC.toNat)
    (fun _ hJk => by
      c0_hfast_nogrp_nobound
      exact hJk (sp1Bv, 0#32, ()) ml ⟨Nat.zero_le _,
        by rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero], sW, hsL, hmL, hstk1⟩)
    (fun _ ⟨spC, kC, ⟨⟩⟩ mlK ⟨hkLe, hspCEq, stkC, hsCL, hmK, hstkCK⟩ ihK => ?_)
  (try dsimp only [Blocks.get])
  obtain ⟨hmStkK, hmDagK, _⟩ := lcm_mem_views hmK
  c0fg; refine wp_load_nr_a1 hdag hmDagK (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
    (congrArg (_ + ·) rfl) ?_
  c0_hsplit_nobound
  rotate_left
  · c0fg
    exact hJout spC mlK (hspCEq.symm ▸ Nat.le_trans (Nat.add_le_add_left hkLe _) hspPLe)
      ⟨stkC, hsCL, hmK, hstkCK⟩
  have hkLt : kC.toNat < nr.a1.toNat := by
    have h1 : kC.toNat < (rawNodeRec in0 cert tid32.toNat).a1.toNat := hc
    rw [ha1Eq, UInt32.toNat_toBitVec] at h1; exact h1
  have hspCLt : spC.toNat < sCp :=
    hspCEq.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hspPLe
  c0fg; refine wp_load_nr_a0 hdag hmDagK (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt) rfl ?_
  have ha0kEq : (BitVec.setWidth 64 (rawNodeRec in0 cert tid32.toNat).a0 +
      BitVec.setWidth 64 kC).toNat = nr.a0.toNat + kC.toNat := by
    rw [ha0Eq]; exact u32_zext64_add_u32 _ _
  have hidxLt : nr.a0.toNat + kC.toNat < (d.poolForNode tid32.toNat).size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkLt _) hpoolFit
  c0fg; refine wp_call_rd_pool_at (nid := tid32.toNat) hRd32 hctx hmDagK hpbase
    (by dsimp only [Arg.val]; exact ha0kEq) hidxLt ?_
  have hckLt : ((d.poolForNode tid32.toNat)[nr.a0.toNat + kC.toNat]'hidxLt).toNat < d.nNodes :=
    Nat.lt_trans (hpoolCh kC.toNat hkLt hidxLt) htid32Lt
  c0fg; refine wp_st_u64 pS (2 * spC.toNat) (hsCL ▸ two_mul_lt hspCLt) hmStkK
    (by dsimp [Arg.val]; exact lcm_stk_off_even (mul16_lt_pow64 hscrFit (Nat.le_of_lt hspCLt)))
    fun mK1 hmK1 => ?_
  dsimp only [Arg.val] at hmK1; c0fg
  refine wp_st_u64 pS (2 * spC.toNat + 1)
    (by rw [List.length_set, hsCL]; exact two_mul_add1_lt hspCLt) hmK1
    (by dsimp [Arg.val]; exact lcm_stk_off_odd (mul16_add8_lt_pow64 hscrFit hspCLt))
    fun mK2 hmK2 => ?_
  dsimp only [Arg.val] at hmK2; c0fg
  have hspCN : (spC + (1 : Val i64)).toNat = spC.toNat + 1 :=
    bv64_add1_toNat (Nat.lt_of_le_of_lt hspCLt (Nat.lt_trans (div16_lt_pow60 hscrFit) (by decide)))
  have hkCN : (kC + (1 : Val i32)).toNat = kC.toNat + 1 :=
    bv32_add1_toNat (Nat.lt_of_le_of_lt hkLt nr.a1.toNat_lt)
  refine ihK (spC + (1 : Val i64), kC + (1 : Val i32), ()) mK2
    (by dsimp only; rw [hkCN]; exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _))
    ⟨hkCN ▸ hkLt, by rw [hspCN, hkCN, hspCEq, Nat.add_assoc], _,
     by rw [List.length_set, List.length_set, hsCL], lcm_mem_of_stk hmK2, ?_⟩
  rw [hspCN]
  exact lcm_stk_push1 (sp := spC.toNat) hspCLt hsCL hstkCK
    (by rw [zext32_toNat, UInt32.toNat_toBitVec]; exact hckLt) hmden1 hmdenHi

private theorem lcm_ne_dt_of_and16 {op_ar : BitVec 32} {op : UInt16} {k : BitVec 32}
    (hopEq : (op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 op.toNat)
    (hk : (op_ar &&& 0xFFFF#32) = k)
    (hne : k ≠ BitVec.ofNat 32 NodeOp.dtTester.toUInt16.toNat) :
    op ≠ NodeOp.dtTester.toUInt16 :=
  fun hdt => hne (hk.symm.trans (hopEq.trans (by rw [hdt])))

private theorem lcm_step_of_not_le {l d : BitVec 64}
    (hl1 : 1 ≤ l.toNat) (hlHi : l.toNat < 0x04000000)
    (hd1 : 1 ≤ d.toNat) (hdHi : d.toNat < 0x04000000)
    (hqB : ¬ (0x04000000#64 : BitVec 64).toNat ≤
      (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)).toNat)
    (hmB : ¬ (0x04000000#64 : BitVec 64).toNat ≤
      (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat) :
    1 ≤ (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat ∧
    (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat < 0x04000000 :=
  lcm_step_bound hl1 hlHi hd1 hdHi (Nat.lt_of_not_ge hqB) (Nat.lt_of_not_ge hmB)

private theorem lcm_sp1_add_eq {spBv : BitVec 64} {k : Nat}
    (hsp1N : (spBv - 1#64).toNat = spBv.toNat - 1)
    (hk : spBv.toNat - 1 + k < 2 ^ 64) :
    ((spBv - 1#64) + BitVec.ofNat 64 k).toNat = spBv.toNat - 1 + k := by
  rw [BitVec.toNat_add, hsp1N, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hk), Nat.mod_eq_of_lt hk]

private theorem lcm_push1_cont {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {scrLen : Nat} {d : DagView} {sW : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} {spBv lcmBv t0 m0 : BitVec 64}
    (hspPos : 0 < spBv.toNat) (hspLe : spBv.toNat ≤ scrLen / 16)
    (hspBack : ((spBv - 1#64) + 1#64).toNat = spBv.toNat)
    (hlcm1 : 1 ≤ lcmBv.toNat) (hlcmHi : lcmBv.toNat < 0x04000000)
    (hsL : sW.length = 2 * (scrLen / 16))
    (hstk1 : LcmStkInv d.nNodes sW (spBv.toNat - 1))
    (ht0 : t0.toNat < d.nNodes) (hm1 : 1 ≤ m0.toNat) (hmHi : m0.toNat < 0x04000000)
    (hm : (array (t := i64) pS ((sW.set (2 * (spBv.toNat - 1)) t0).set
      (2 * (spBv.toNat - 1) + 1) m0) ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m) :
    ((spBv - 1#64) + 1#64).toNat ≤ scrLen / 16 ∧ 1 ≤ lcmBv.toNat ∧ lcmBv.toNat < 0x04000000 ∧
    ∃ sW' : List (BitVec 64), sW'.length = 2 * (scrLen / 16) ∧
      LcmMem p0 pC pW pS in0 cert st scrLen sW' F m ∧
      LcmStkInv d.nNodes sW' ((spBv - 1#64) + 1#64).toNat :=
  ⟨hspBack ▸ hspLe, hlcm1, hlcmHi, _, by rw [List.length_set, List.length_set, hsL],
   lcm_mem_of_stk hm, by
     have hlt : spBv.toNat - 1 < scrLen / 16 :=
       Nat.lt_of_lt_of_le (Nat.sub_lt hspPos Nat.zero_lt_one) hspLe
     rw [hspBack, ← Nat.sub_add_cancel hspPos]
     exact lcm_stk_push1 hlt hsL hstk1 ht0 hm1 hmHi⟩

private c0_subexpr_slice! lcmMainSlice from cpc_lin_expr_lcm_body at []
  cut [kLcmExit at [to_loop, body 0, to_group, body 0],
       kLcmUn1 at [to_loop, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_loop, body 0,
         to_jnz, jnzF, to_group, entry, to_jnz, jnzF, after_call "cpc_lin_const_den", to_group,
         entry, to_jnz, jnzF, after_call "cpc_node_addr", to_group, entry, to_group, entry],
       kLcmAdd2 at [to_loop, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_loop, body 0,
         to_jnz, jnzF, to_group, entry, to_jnz, jnzF, after_call "cpc_lin_const_den", to_group,
         entry, to_jnz, jnzF, after_call "cpc_node_addr", to_group, entry, to_group, body 0,
         to_group, entry, to_group, entry],
       kLcmPool at [to_loop, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_loop, body 0,
         to_jnz, jnzF, to_group, entry, to_jnz, jnzF, after_call "cpc_lin_const_den", to_group,
         entry, to_jnz, jnzF, after_call "cpc_node_addr", to_group, entry, to_group, body 0,
         to_group, entry, to_group, body 0, to_group, entry, to_group, entry],
       kLcmMul at [to_loop, body 0, to_group, entry, to_jnz, jnzT, to_jnz, jnzT, to_loop, body 0,
         to_jnz, jnzF, to_group, entry, to_jnz, jnzF, after_call "cpc_lin_const_den", to_group,
         entry, to_jnz, jnzF, after_call "cpc_node_addr", to_group, entry, to_group, body 0,
         to_group, entry, to_group, body 0, to_group, entry, to_group, body 0]]

public theorem cpc_lin_expr_lcm_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGcd64 : Γ.Has "cpc_gcd64" cpcGcd64Spec)
    (hConstDen : Γ.Has "cpc_lin_const_den" cpcLinConstDenSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcLinExprLcmSpec xs m Q X →
      Func.wp Γ cpc_lin_expr_lcm_body xs m Q X := by
  rintro ⟨pW, rT, vmP, nvBv, pS, ⟨⟩⟩ m Q X
    ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c,
     aSr, aSy, aNd, st, vmO, scrLen, F,
     hctx, hwFit, hstEq, hnvPos, hnvLe, hrootLt, hvmPtr, hvmBnd, hscrGe, hscrEnd, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let sCp := scrLen / 16
  have hscrFit : pS.toNat + scrLen < 2 ^ 64 := by rw [hscrEnd]; exact hwFit
  have hret0_init : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  rcases rawDagCtx_bounds hctx with ⟨hdLtNone, hcertFit, hnbEq, _, _⟩
  have hstIn0 : st.in0_ptr = p0 := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = pC := by rw [hstEq]; rfl
  have hstWlen : st.work_len = workLen := by rw [hstEq]; rfl
  have hmSt : (bytes pW st.toBytes ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ region pS scrLen ⋆ F)) m := by
    fperm hm
  fsplit_wp lcmMainSlice_eq
  refine wp_let_tail5 fun kLcmExit kLcmUn1 kLcmAdd2 kLcmPool kLcmMul
    hkLcmExit hkLcmUn1 hkLcmAdd2 hkLcmPool hkLcmMul => ?_
  unfold lcmMainSlice
  refine wp_load_state_0 hmSt rfl (hstIn0 ▸ ?_); c0fg
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr
    (hstCert ▸ ?_); c0fg
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_work_len
    (hstWlen ▸ ?_)
  frecipe lfk_ret0_ hret0_init; frecipe lfk_ret0 hret0_init hcapGe4B
  have hweEq : (pW + workLen - pS).toNat = scrLen := by
    have h1 : (pW + workLen).toNat = pW.toNat + workLen.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwFit]
    have hle : pS ≤ pW + workLen :=
      BitVec.le_def.mpr (by rw [h1, ← hscrEnd]; exact Nat.le_add_right _ _)
    rw [BitVec.toNat_sub_of_le hle, h1, ← hscrEnd, Nat.add_sub_cancel_left]
  have hcapEq : ((pW + workLen - pS) >>> (OfNat.ofNat 4 : Nat)).toNat = sCp := by
    rw [BitVec.toNat_ushiftRight, hweEq, Nat.shiftRight_eq_div_pow]
  have hcapGe4 : 4 ≤ sCp := by rw [hcapEq] at hcapGe4B; exact Nat.le_of_not_lt hcapGe4B
  have hcapPos : 0 < sCp := Nat.lt_of_lt_of_le (by decide) hcapGe4
  obtain ⟨stkWs0, hs0L, hmCarved⟩ := carve_stk (m := m) hscrFit (by fperm hm)
  have hret0_mem : ∀ {sW : List (BitVec 64)} {mS : Mem 64}, sW.length = 2 * sCp →
      LcmMem p0 pC pW pS in0 cert st scrLen sW F mS → Q (0#64, ()) mS :=
    fun hsL hmS => hQ 0#64 _ (Or.inl rfl) (lcm_mem_uncarve_out hscrFit hsL hmS)
  c0fg; refine wp_st_u64 pS 0 (hs0L ▸ two_mul_lt hcapPos) (by fperm hmCarved)
    (by dsimp [Arg.val]) fun m1 hmStk1 => ?_
  dsimp only [Arg.val] at hmStk1; c0fg
  refine wp_st_u64 pS 1 (by rw [List.length_set, hs0L]; exact two_mul_add1_lt hcapPos) hmStk1
    (by dsimp [Arg.val]) fun m2 hmStk2 => ?_
  dsimp only [Arg.val] at hmStk2
  refine wp_load_state_u32 108 (by fperm hmStk2) (congrArg (_ + ·) rfl) (by decide)
    st.slice_total_nodes ?_
  c0fg
  let LcmLoopInv (stL : Tup Val [i64, i64, i64]) (ml : Mem 64) : Prop :=
    let (spBv, lcmBv, _budBv, ()) := stL
    spBv.toNat ≤ sCp ∧ 1 ≤ lcmBv.toNat ∧ lcmBv.toNat < 0x04000000 ∧
    ∃ sW : List (BitVec 64), sW.length = 2 * sCp ∧
      LcmMem p0 pC pW pS in0 cert st scrLen sW F ml ∧ LcmStkInv d.nNodes sW spBv.toNat
  refine wp_loop_inv (ts := [i64, i64, i64]) LcmLoopInv (fun (_, _, budBv, ()) _ => budBv.toNat)
    (fun _ hJ0 => by
      c0fg
      exact hJ0 (1#64, 1#64, _, ()) m2 ⟨hcapPos, by decide, by decide, _,
        by simp [hs0L, sCp], by fperm [LcmMem] hmStk2,
        lcm_stk_push1 (sp := 0) hcapPos hs0L (fun _ h => absurd h (Nat.not_lt_zero _))
          (by rw [zext32_toNat]; exact hrootLt) (by decide) (by decide)⟩)
    (fun _ ⟨spBv, lcmBv, budBv, ⟨⟩⟩ ml ⟨hspLe, hlcm1, hlcmHi, sW, hsL, hmL, hstkInv⟩ ihL => ?_)
  (try dsimp only [Blocks.get])
  have hret0_L : Q (0#64, ()) ml := hret0_mem hsL hmL
  have hexit_L : wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun r => .ret (Arg.var r.1, ()))
      .nil) (fun Jr => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var spBv, Arg.imm 0, ()))
      fun c0 => .jnz (Arg.var c0.1) (.jump Jr.1 (Arg.var lcmBv, ())) (.jump Jr.1 (Arg.imm 0, ()))))
      ml := by
    refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
      (fun r m' => m' = ml ∧ (r = 0#64 ∨ (1 ≤ r.toNat ∧ r.toNat < 0x04000000)))
      (fun _ r m' ⟨hm', hr⟩ => by
        subst m'; c0fg; exact hQ r ml hr (lcm_mem_uncarve_out hscrFit hsL hmL))
      (fun _ hJr => by
        c0_hsplit_nobound
        · c0fg; exact hJr lcmBv ml ⟨rfl, Or.inr ⟨hlcm1, hlcmHi⟩⟩
        · c0fg; exact hJr 0#64 ml ⟨rfl, Or.inl rfl⟩)
  refine wp_join_grp_mem (fun _ => True) (fun _ _ => by rw [← hkLcmExit]; exact hexit_L)
    (fun _ hJex => ?_)
  c0_hsplit_nobound; rotate_left; · c0fg; exact hJex () trivial
  have hspPos : 0 < spBv.toNat := hc
  c0_hsplit_nobound; rotate_left; · c0fg; exact hJex () trivial
  have hbudPos : 0 < budBv.toNat := hc
  have hsp1N : (spBv - 1#64).toNat = spBv.toNat - 1 := bv64_sub1_toNat hspPos
  have hbud1N : (budBv - 1#64).toNat = budBv.toNat - 1 := bv64_sub1_toNat hbudPos
  have hsp1LtSp : spBv.toNat - 1 < spBv.toNat := Nat.sub_lt hspPos Nat.zero_lt_one
  have hsp1LtCap : spBv.toNat - 1 < sCp := Nat.lt_of_lt_of_le hsp1LtSp hspLe
  have hsp1LeCap : spBv.toNat - 1 ≤ sCp := Nat.le_of_lt hsp1LtCap
  have hspLt60 : spBv.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hspLe (div16_lt_pow60 hscrFit)
  have hsp1Lt64 : spBv.toNat - 1 + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.sub_add_cancel hspPos ▸ hspLt60) (by decide)
  have hspBack : ((spBv - 1#64) + 1#64).toNat = spBv.toNat := by
    rw [lcm_sp1_add_eq (k := 1) hsp1N hsp1Lt64, Nat.sub_add_cancel hspPos]
  have hstkInv1 : LcmStkInv d.nNodes sW (spBv.toNat - 1) :=
    fun i hi => hstkInv i (Nat.lt_trans hi hsp1LtSp)
  have hpopInv := hstkInv (spBv.toNat - 1) hsp1LtSp
  have hoffEv1 := lcm_stk_off_even (pS := pS) (idx := spBv - 1#64)
    (hsp1N ▸ mul16_lt_pow64 hscrFit hsp1LeCap)
  have hoffOd1 := lcm_stk_off_odd (pS := pS) (idx := spBv - 1#64)
    (hsp1N ▸ mul16_add8_lt_pow64 hscrFit hsp1LtCap)
  obtain ⟨hmStkL, hmDagL, hmCertL⟩ := lcm_mem_views hmL
  c0fg; refine wp_ld_u64 pS (2 * (spBv.toNat - 1)) (hsL ▸ two_mul_lt hsp1LtCap) hmStkL
    (by dsimp [Arg.val]; rw [hoffEv1, hsp1N]) ?_; c0fg
  refine wp_ld_u64 pS (2 * (spBv.toNat - 1) + 1) (hsL ▸ two_mul_add1_lt hsp1LtCap) hmStkL
    (by dsimp [Arg.val]; rw [hoffOd1, hsp1N]) ?_
  let tid64 := sW.getD (2 * (spBv.toNat - 1)) 0#64
  let mden := sW.getD (2 * (spBv.toNat - 1) + 1) 0#64
  have htid32Lt : (BitVec.setWidth 32 tid64).toNat < d.nNodes := by
    have h1 : d.nNodes < 2 ^ 32 := Nat.lt_trans hdLtNone (by decide)
    have ht1 : tid64.toNat < d.nNodes := hpopInv.1
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans ht1 h1)]; exact ht1
  have hmden1 : 1 ≤ mden.toNat := hpopInv.2.1; have hmdenHi : mden.toNat < 0x04000000 := hpopInv.2.2
  let LcmCont (stN : Tup Val [i64, i64]) (mN : Mem 64) : Prop :=
    stN.1.toNat ≤ sCp ∧ 1 ≤ stN.2.1.toNat ∧ stN.2.1.toNat < 0x04000000 ∧
    ∃ sW' : List (BitVec 64), sW'.length = 2 * sCp ∧
      LcmMem p0 pC pW pS in0 cert st scrLen sW' F mN ∧ LcmStkInv d.nNodes sW' stN.1.toNat
  refine wp_lcm_vloop hAux32 hnvPos hnvLe hvmPtr hcertFit hvmBnd hmCertL fun mvBv _ _ => ?_
  refine wp_join_grp LcmCont
    (fun ⟨spN, lcmN, ⟨⟩⟩ mN hN => by
      c0fg
      exact ihL (spN, lcmN, budBv - 1#64, ()) mN
        (by dsimp only; rw [hbud1N]; exact Nat.sub_lt hbudPos Nat.zero_lt_one) hN)
    (fun _ hJcont => ?_)
  c0_hsplit_nobound
  · c0fg; c0_hcall hGcd64; dsimp only [cpcGcd64Spec]
    c0_hstep_nobound; · exact bv64_gcd_ne0 hlcm1 hlcmHi
    frecipe lfk_ret0 hret0_L hqLtB; frecipe lfk_ret0 hret0_L hmLtB
    have hlb := lcm_step_of_not_le hlcm1 hlcmHi hmden1 hmdenHi hqLtB hmLtB
    c0fg; exact hJcont (spBv - 1#64, _, ()) ml ⟨by dsimp only; rw [hsp1N]; exact hsp1LeCap,
      hlb.1, hlb.2, sW, hsL, hmL, by dsimp only; rw [hsp1N]; exact hstkInv1⟩
  · let tid32 : BitVec 32 := BitVec.setWidth 32 tid64
    c0_hcall hConstDen
    refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, _, hctx, htid32Lt, hmDagL,
      fun cden0 hcden0 => ?_⟩
    refine wp_join_grp LcmCont
      (fun stN mN hN => by c0fg; exact hJcont stN mN hN) (fun _ hJcont => ?_)
    c0_hsplit_nobound
    · rcases hcden0.resolve_left hc with ⟨hc0_1, hc0_Hi⟩
      frecipe lfk_ret0 hret0_L hmdLtB
      have hmdHi : (mden * cden0).toNat < 0x04000000 := Nat.lt_of_not_ge hmdLtB
      have hmd1 : 1 ≤ (mden * cden0).toNat := by
        have hm := nat_mul_pos_lt64 hmden1 hmdenHi hc0_1 hc0_Hi
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hm.2]; exact hm.1
      c0fg; c0_hcall hGcd64; dsimp only [cpcGcd64Spec]
      c0_hstep_nobound; · exact bv64_gcd_ne0 hlcm1 hlcmHi
      frecipe lfk_ret0 hret0_L hqLtB; frecipe lfk_ret0 hret0_L hmLtB
      have hlb := lcm_step_of_not_le hlcm1 hlcmHi hmd1 hmdHi hqLtB hmLtB
      c0fg; exact hJcont (spBv - 1#64, _, ()) ml ⟨by dsimp only; rw [hsp1N]; exact hsp1LeCap,
        hlb.1, hlb.2, sW, hsL, hmL, by dsimp only; rw [hsp1N]; exact hstkInv1⟩
    · obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htid32Lt
      have hbNr := nodeRec_bounds_of_rawDagCtx hctx htid32Lt hnr
      have ha0Eq : (rawNodeRec in0 cert tid32.toNat).a0 = nr.a0.toBitVec := hbNr.2.2.2.2.1
      have ha1Eq : (rawNodeRec in0 cert tid32.toNat).a1 = nr.a1.toBitVec := hbNr.2.2.2.2.2.1
      have hopEq : ((rawNodeRec in0 cert tid32.toNat).op_ar &&& 0xFFFF#32) =
          BitVec.ofNat 32 nr.op.toNat := hbNr.2.2.2.2.2.2.2.1
      have harEq : ((rawNodeRec in0 cert tid32.toNat).op_ar >>> 16) =
          BitVec.ofNat 32 nr.ar.toUInt16.toNat := hbNr.2.2.2.2.2.2.2.2.1
      refine wp_call_node_addr hAddr hdag hmDagL rfl rfl
        (by dsimp [Arg.val]; rw [hnbEq]; exact htid32Lt) ?_
      refine wp_load_nr_op_ar hdag hmDagL (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
        (congrArg (_ + ·) rfl) ?_; c0fg
      refine wp_load_nr_op_ar hdag hmDagL (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
        (congrArg (_ + ·) rfl) ?_; c0fg
      let LcmSpCont (spN : Tup Val [i64]) (mN : Mem 64) : Prop := LcmCont (spN.1, lcmBv, ()) mN
      refine wp_join_grp LcmSpCont
        (fun spN mN hN => by c0fg; exact hJcont (spN.1, lcmBv, ()) mN hN)
        (fun _ hJ1 => ?_)
      refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJe1 => ?_)
      · refine wp_join_grp LcmSpCont
          (fun spN mN hN => by c0fg; exact hJ1 spN mN hN) (fun _ hJ2 => ?_)
        refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJe2 => ?_)
        · refine wp_join_grp LcmSpCont
            (fun spN mN hN => by c0fg; exact hJ2 spN mN hN) (fun _ hJ3 => ?_)
          refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJe3 => ?_)
          · rw [← hkLcmMul]; frecipe lfk_ret0_r hret0_L har2B
            have har2 : nr.ar = .inline2 := cpc_arity_eq_of_bv32 (harEq.symm.trans har2B)
            refine wp_join_grp_mem (fun _ => nr.op = NodeOp.realMul.toUInt16 ∨
                nr.op = NodeOp.intMul.toUInt16)
              (fun _ hopMul => ?_) (fun _ hJopM => ?_)
            · frecipe lfk_ret0_ hret0_L
              have hchLt : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
                rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
                · rcases hopMul with ho | ho <;> rw [ho] at hdt <;> exact absurd hdt (by decide)
                · exact ⟨Nat.lt_trans h0 htid32Lt, Nat.lt_trans h1 htid32Lt⟩
              refine wp_load_nr_a0 hdag hmDagL (nid := tid32.toNat)
                (by rw [hnbEq]; exact htid32Lt) rfl ?_
              c0_hcall hConstDen
              refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, _, hctx,
                by rw [ha0Eq]; exact hchLt.1, hmDagL, fun cden0 hcden0 => ?_⟩; c0fg
              refine wp_load_nr_a1 hdag hmDagL (nid := tid32.toNat)
                (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_; c0fg
              refine wp_join_grp_mem (ts := [i64, i32])
                (fun (cdenBv, xBv, ()) => xBv.toNat < d.nNodes ∧
                  1 ≤ cdenBv.toNat ∧ cdenBv.toNat < 0x04000000)
                (fun ⟨cdenBv, xBv, ⟨⟩⟩ ⟨hxLt, hcd1, hcdHi⟩ => ?_) (fun _ hJmul => ?_)
              · frecipe lfk_ret0 hret0_L hmcLtB
                have hmcHi : (mden * cdenBv).toNat < 0x04000000 := Nat.lt_of_not_ge hmcLtB
                have hmc1 : 1 ≤ (mden * cdenBv).toNat := by
                  have hm := nat_mul_pos_lt64 hmden1 hmdenHi hcd1 hcdHi
                  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hm.2]; exact hm.1
                c0fg; refine wp_st_u64 pS (2 * (spBv.toNat - 1)) (hsL ▸ two_mul_lt hsp1LtCap) hmStkL
                  (by dsimp [Arg.val]; rw [hoffEv1, hsp1N]) fun m1 hm1 => ?_
                dsimp only [Arg.val] at hm1; c0fg
                refine wp_st_u64 pS (2 * (spBv.toNat - 1) + 1)
                  (by rw [List.length_set, hsL]; exact two_mul_add1_lt hsp1LtCap) hm1
                  (by dsimp [Arg.val]; rw [hoffOd1, hsp1N]) fun m2 hm2 => ?_
                dsimp only [Arg.val] at hm2; c0fg
                exact hJ3 ((spBv - 1#64) + 1#64, ()) m2
                  (lcm_push1_cont hspPos hspLe hspBack hlcm1 hlcmHi hsL hstkInv1
                    (by rw [zext32_toNat]; exact hxLt) hmc1 hmcHi hm2)
              · c0_hsplit_nobound
                · refine wp_load_nr_a1 hdag hmDagL (nid := tid32.toNat)
                    (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_
                  c0_hcall hConstDen
                  refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, _, hctx,
                    by rw [ha1Eq]; exact hchLt.2, hmDagL, fun cden1 hcden1 => ?_⟩
                  frecipe lfk_ret0 hret0_L hcd1NzB
                  rcases hcden1.resolve_left hcd1NzB with ⟨hc1_1, hc1_Hi⟩
                  refine wp_load_nr_a0 hdag hmDagL (nid := tid32.toNat)
                    (by rw [hnbEq]; exact htid32Lt) rfl ?_; c0fg
                  exact hJmul (cden1, _, ()) ⟨by rw [ha0Eq]; exact hchLt.1, hc1_1, hc1_Hi⟩
                · rcases hcden0.resolve_left hc with ⟨hc0_1, hc0_Hi⟩
                  c0fg; exact hJmul (cden0, _, ()) ⟨by rw [ha1Eq]; exact hchLt.2, hc0_1, hc0_Hi⟩
            · c0_hsplit_nobound
              · c0fg; exact hJopM () (Or.inl (cpc_u16_eq_of_bv32 (hopEq.symm.trans hc)))
              · frecipe lfk_ret0_r hret0_L hoIB
                c0fg; exact hJopM () (Or.inr (cpc_u16_eq_of_bv32 (hopEq.symm.trans hoIB)))
          · rw [← hkLcmPool]; c0_hsplit_nobound
            rotate_left; · c0fg; exact hJe3 () trivial
            have har3 : nr.ar = .pooled := cpc_arity_eq_of_bv32 (harEq.symm.trans hc)
            refine wp_join_grp_mem (fun _ => nr.op = NodeOp.realAdd.toUInt16 ∨
                nr.op = NodeOp.intAdd.toUInt16)
              (fun _ hopP => ?_) (fun _ hJopP => ?_)
            · c0fg; refine wp_load_nr_a1 hdag hmDagL (nid := tid32.toNat)
                (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_
              frecipe lfk_ret0 hret0_L hspPB
              have hspPLe : (spBv - 1#64).toNat + nr.a1.toNat ≤ sCp := by
                rw [hcapEq, ha1Eq, UInt32.toNat_toBitVec,
                  show (1 : BitVec 64).toNat = 1 from rfl] at hspPB
                rw [hsp1N]; exact lcm_sp1_add_le_cap hspPos hspLt60 nr.a1.toNat_lt hspPB
              rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 har3 with ⟨hpoolFit, hpoolCases⟩
              change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid32.toNat).size at hpoolFit
              have hpoolCh : ∀ j < nr.a1.toNat,
                  ∀ h : nr.a0.toNat + j < (d.poolForNode tid32.toNat).size,
                  ((d.poolForNode tid32.toNat)[nr.a0.toNat + j]'h).toNat < tid32.toNat := by
                rcases hpoolCases with ⟨hdt, _⟩ | ⟨_, _, hall⟩
                · rcases hopP with ho | ho <;> rw [ho] at hdt <;> exact absurd hdt (by decide)
                · exact hall
              c0_hcall hPoolBase; refine ⟨in0, cert, _, hdag, hmDagL, ?_⟩
              exact wp_lcm_ploop hRd32 hctx htid32Lt hnbEq hscrFit ha0Eq ha1Eq rfl hpoolFit
                hpoolCh hspPLe hsL hmL
                (by change LcmStkInv _ _ (spBv - 1#64).toNat; rw [hsp1N]; exact hstkInv1)
                hmden1 hmdenHi
                (fun spC mK hspCLe hstk => hJ3 (spC, ()) mK ⟨hspCLe, hlcm1, hlcmHi, hstk⟩)
            · c0_hsplit_nobound
              · c0fg; exact hJopP () (Or.inl (cpc_u16_eq_of_bv32 (hopEq.symm.trans hc)))
              · c0_hsplit_nobound
                · c0fg; exact hJopP () (Or.inr (cpc_u16_eq_of_bv32 (hopEq.symm.trans hc)))
                · c0fg; exact hJe3 () trivial
        · rw [← hkLcmAdd2]; c0_hsplit_nobound
          rotate_left; · c0fg; exact hJe2 () trivial
          have har2 : nr.ar = .inline2 := cpc_arity_eq_of_bv32 (harEq.symm.trans hc)
          refine wp_join_grp_mem (fun _ => nr.op ≠ NodeOp.dtTester.toUInt16)
            (fun _ hneDt => ?_) (fun _ hJop2 => ?_)
          · frecipe lfk_ret0 hret0_L hsp2B
            have hsp2Le : (spBv.toNat - 1) + 2 ≤ sCp := by
              rw [hcapEq, show (1 : BitVec 64).toNat = 1 from rfl,
                show (2 : BitVec 64).toNat = 2 from rfl] at hsp2B
              exact lcm_sp1_add_le_cap hspPos hspLt60 (by decide) hsp2B
            have hsp1p1LtCap : spBv.toNat - 1 + 1 < sCp :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hsp2Le
            have hsp1p1 := lcm_sp1_add_eq (k := 1) hsp1N hsp1Lt64
            have hsp1p2 := lcm_sp1_add_eq (k := 2) hsp1N
              (Nat.lt_trans (Nat.lt_of_le_of_lt hsp2Le (div16_lt_pow60 hscrFit)) (by decide))
            have hchLt : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
              rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
              · exact absurd hdt hneDt
              · exact ⟨Nat.lt_trans h0 htid32Lt, Nat.lt_trans h1 htid32Lt⟩
            c0fg; refine wp_load_nr_a0 hdag hmDagL (nid := tid32.toNat)
              (by rw [hnbEq]; exact htid32Lt) rfl ?_; c0fg
            refine wp_st_u64 pS (2 * (spBv.toNat - 1)) (hsL ▸ two_mul_lt hsp1LtCap) hmStkL
              (by dsimp [Arg.val, lift2]; rw [hoffEv1, hsp1N]) fun m1 hm1 => ?_
            dsimp only [Arg.val] at hm1; c0fg
            refine wp_st_u64 pS (2 * (spBv.toNat - 1) + 1)
              (by rw [List.length_set, hsL]; exact two_mul_add1_lt hsp1LtCap) hm1
              (by dsimp [Arg.val, lift2]; rw [hoffOd1, hsp1N]) fun m2 hm2 => ?_
            dsimp only [Arg.val] at hm2; c0fg
            refine wp_load_nr_a1 hdag (by fperm hm2) (nid := tid32.toNat)
              (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_; c0fg
            refine wp_st_u64 pS (2 * (spBv.toNat - 1 + 1))
              (by simp only [List.length_set, hsL]; exact two_mul_lt hsp1p1LtCap) hm2
              (by dsimp [Arg.val, lift2]
                  rw [lcm_stk_off_even (hsp1p1 ▸ mul16_lt_pow64 hscrFit (Nat.le_of_lt hsp1p1LtCap)),
                    hsp1p1]) fun m3 hm3 => ?_
            dsimp only [Arg.val] at hm3; c0fg
            refine wp_st_u64 pS (2 * (spBv.toNat - 1 + 1) + 1)
              (by simp only [List.length_set, hsL]; exact two_mul_add1_lt hsp1p1LtCap) hm3
              (by dsimp [Arg.val, lift2]
                  rw [lcm_stk_off_odd (hsp1p1 ▸ mul16_add8_lt_pow64 hscrFit hsp1p1LtCap), hsp1p1])
              fun m4 hm4 => ?_
            dsimp only [Arg.val] at hm4; c0fg
            refine hJ2 ((spBv - 1#64) + 2#64, ()) m4
              ⟨by dsimp only; rw [hsp1p2]; exact hsp2Le, hlcm1, hlcmHi, _,
               by simp only [List.length_set, hsL], lcm_mem_of_stk hm4, ?_⟩
            dsimp only; rw [hsp1p2]
            exact lcm_stk_push2 (sp := spBv.toNat - 1) hsp2Le hsL hstkInv1
              (by rw [ha0Eq, zext32_toNat, UInt32.toNat_toBitVec]; exact hchLt.1)
              (by rw [ha1Eq, zext32_toNat, UInt32.toNat_toBitVec]; exact hchLt.2)
              hmden1 hmdenHi
          · c0_hsplit_nobound
            · c0fg; exact hJop2 () (lcm_ne_dt_of_and16 hopEq hc (by decide))
            · c0_hsplit_nobound
              · c0fg; exact hJop2 () (lcm_ne_dt_of_and16 hopEq hc (by decide))
              · c0_hsplit_nobound
                · c0fg; exact hJop2 () (lcm_ne_dt_of_and16 hopEq hc (by decide))
                · c0_hsplit_nobound
                  · c0fg; exact hJop2 () (lcm_ne_dt_of_and16 hopEq hc (by decide))
                  · c0fg; exact hJe2 () trivial
      · rw [← hkLcmUn1]; c0_hsplit_nobound
        rotate_left; · c0fg; exact hJe1 () trivial
        have har1 : nr.ar = .inline1 := cpc_arity_eq_of_bv32 (harEq.symm.trans hc)
        refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJop1 => ?_)
        · frecipe lfk_ret0_ hret0_L
          have ha0Lt : nr.a0.toNat < d.nNodes :=
            Nat.lt_trans (hbNr.2.2.2.2.2.2.2.2.2.2.2.1 har1).1 htid32Lt
          c0fg; refine wp_load_nr_a0 hdag hmDagL (nid := tid32.toNat)
            (by rw [hnbEq]; exact htid32Lt) rfl ?_; c0fg
          refine wp_st_u64 pS (2 * (spBv.toNat - 1)) (hsL ▸ two_mul_lt hsp1LtCap) hmStkL
            (by dsimp [Arg.val, lift2]; rw [hoffEv1, hsp1N]) fun m1 hm1 => ?_
          dsimp only [Arg.val] at hm1; c0fg
          refine wp_st_u64 pS (2 * (spBv.toNat - 1) + 1)
            (by rw [List.length_set, hsL]; exact two_mul_add1_lt hsp1LtCap) hm1
            (by dsimp [Arg.val, lift2]; rw [hoffOd1, hsp1N]) fun m2 hm2 => ?_
          dsimp only [Arg.val] at hm2; c0fg
          exact hJ1 ((spBv - 1#64) + 1#64, ()) m2
            (lcm_push1_cont hspPos hspLe hspBack hlcm1 hlcmHi hsL hstkInv1
              (by rw [ha0Eq, zext32_toNat, UInt32.toNat_toBitVec]; exact ha0Lt)
              hmden1 hmdenHi hm2)
        · c0_hsplit_nobound
          · c0fg; exact hJop1 () trivial
          · c0_hsplit_nobound
            · c0fg; exact hJop1 () trivial
            · c0_hsplit_nobound
              · c0fg; exact hJop1 () trivial
              · c0fg; exact hJe1 () trivial

public theorem lfk_gcd_step {g mag av : BitVec 64} {acc : List (BitVec 64)} {v : Nat}
    (hg1 : 1 ≤ g.toNat) (hgHi : g.toNat < 0x04000000)
    (hmag : mag.toNat = av.toInt.natAbs)
    (hdvd : ∀ i < v, g.toNat ∣ (acc.getD i 0#64).toInt.natAbs) :
    let g' := BitVec.ofNat 64 (Nat.gcd g.toNat mag.toNat)
    1 ≤ g'.toNat ∧ g'.toNat < 0x04000000 ∧
    g'.toNat ∣ av.toInt.natAbs ∧
    (∀ i < v, g'.toNat ∣ (acc.getD i 0#64).toInt.natAbs) := by
  have hgPos : 0 < Nat.gcd g.toNat mag.toNat := Nat.gcd_pos_of_pos_left _ hg1
  have hgLe : Nat.gcd g.toNat mag.toNat ≤ g.toNat := Nat.gcd_le_left _ hg1
  have hgLt : Nat.gcd g.toNat mag.toNat < 0x04000000 := Nat.lt_of_le_of_lt hgLe hgHi
  have hg'N : (BitVec.ofNat 64 (Nat.gcd g.toNat mag.toNat)).toNat = Nat.gcd g.toNat mag.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hgLt (by decide))]
  refine ⟨by rw [hg'N]; exact hgPos, by rw [hg'N]; exact hgLt, ?_, fun i hi => ?_⟩
  · rw [hg'N, ← hmag]; exact Nat.gcd_dvd_right _ _
  · rw [hg'N]; exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (hdvd i hi)

public theorem lfk_div_elem_exact {g av : BitVec 64}
    (hlo : -0x10000000000000 < av.toInt) (hhi : av.toInt < 0x10000000000000)
    (hdvd : g.toNat ∣ av.toInt.natAbs) :
    (av.toInt < 0 →
      let q := -((-av) / g);
      -0x10000000000000 < q.toInt ∧ q.toInt < 0x10000000000000 ∧
      av.toInt = (g.toNat : Int) * q.toInt) ∧
    (0 ≤ av.toInt →
      let q := av / g;
      -0x10000000000000 < q.toInt ∧ q.toInt < 0x10000000000000 ∧
      av.toInt = (g.toNat : Int) * q.toInt) := by
  have habs := bv64_abs_i64 hlo hhi
  have hmulN : g.toNat * (av.toInt.natAbs / g.toNat) = av.toInt.natAbs :=
    Nat.mul_div_cancel' hdvd
  have hdivLt : av.toInt.natAbs / g.toNat < 0x10000000000000 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (int_natAbs_lt hlo hhi)
  constructor
  · intro hlt
    have hqN : ((-av) / g).toNat = av.toInt.natAbs / g.toNat := by
      rw [BitVec.toNat_udiv, habs.1 hlt]
    have hqLt : ((-av) / g).toNat < 0x10000000000000 := hqN ▸ hdivLt
    have hqI := (bv64_toInt_of_toNat_lt52 (x := (-av) / g) hqLt).2
    refine ⟨by rw [hqI]; exact Int.neg_lt_neg (Int.ofNat_lt.mpr hqLt),
      by
        rw [hqI]
        exact Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (by decide),
      ?_⟩
    rw [hqI, hqN, Int.mul_neg, ← Int.natCast_mul, hmulN,
      Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt), Int.neg_neg]
  · intro hnn
    have hqN : (av / g).toNat = av.toInt.natAbs / g.toNat := by
      rw [BitVec.toNat_udiv, habs.2 hnn]
    have hqLt : (av / g).toNat < 0x10000000000000 := hqN ▸ hdivLt
    have hqI := (bv64_toInt_of_toNat_lt52 (x := av / g) hqLt).1
    refine ⟨by rw [hqI]; exact Int.lt_of_lt_of_le (by decide) (Int.natCast_nonneg _),
      by rw [hqI]; exact Int.ofNat_lt.mpr hqLt, ?_⟩
    rw [hqI, hqN, ← Int.natCast_mul, hmulN, Int.natAbs_of_nonneg hnn]

private theorem wp_call_lin_expr_lcm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLcm : Γ.Has "cpc_lin_expr_lcm" cpcLinExprLcmSpec)
    {wfMode : WfMode} {p0 in0Len pC certLen workLen pW vmapPtr pS : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {st : CpcState} {vmapOff scrLen : Nat} {R_hyp F : Mem 64 → Prop}
    {aWork : Arg Val i64} {aRoot : Arg Val i32} {aVmap aNv aScr : Arg Val i64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hwFit : pW.toNat + workLen.toNat < 2 ^ 64)
    (hstEq : st = mkExpectedCpcState p0 in0Len pC certLen pW workLen p c st.cur_depth)
    (haW : aWork.val = pW) (haVm : aVmap.val = vmapPtr) (haS : aScr.val = pS)
    (hnvPos : 0 < aNv.val.toNat) (hnvLe : aNv.val.toNat ≤ 0x04000001)
    (hrootLt : aRoot.val.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hvmPtr : vmapPtr = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (hvmBnd : c.header.layout.auxOff + vmapOff + 4 * (1 + aNv.val.toNat) ≤ cert.length)
    (hscrGe : pS.toNat ≥ pW.toNat)
    (hscrEnd : pS.toNat + scrLen = pW.toNat + workLen.toNat)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) m)
    (hk : ∀ (r : BitVec 64) (m' : Mem 64),
      (r = 0#64 ∨ (1 ≤ r.toNat ∧ r.toNat < 0x04000000)) →
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i64, i64, i64]) "cpc_lin_expr_lcm"
      (aWork, aRoot, aVmap, aNv, aScr, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haW, haVm, haS]
  apply hLcm
  refine ⟨wfMode, p0, in0Len, pC, certLen, workLen, in0, cert, p, rom, c,
    aSr, aSy, aNd, st, vmapOff, scrLen, R_hyp ⋆ F,
    hctx, hwFit, hstEq, hnvPos, hnvLe, hrootLt, hvmPtr, hvmBnd, hscrGe, hscrEnd,
    by fperm hm, fun r m' hr hm' => hk r m' hr (by fperm hm')⟩

public theorem lfkDirtyCovers_zero {accWs : List (BitVec 64)} {dirtyWs : List (BitVec 32)}
    (hz : ∀ v < accWs.length, accWs.getD v 0#64 = 0#64) :
    LfkDirtyCovers accWs dirtyWs 0 0 :=
  fun _ v _ hv hne => absurd (hz v hv) hne

public theorem lfkDirtyCovers_div_all {accWs accWs' : List (BitVec 64)}
    {dirtyWs : List (BitVec 32)} {nDirty ovf g : Nat}
    (hlen : accWs'.length = accWs.length) (hg : 1 ≤ g)
    (hmul : ∀ i < accWs.length, (accWs.getD i 0#64).toInt = (g : Int) * (accWs'.getD i 0#64).toInt)
    (h : LfkDirtyCovers accWs dirtyWs nDirty ovf) :
    LfkDirtyCovers accWs' dirtyWs nDirty ovf := by
  intro hovf v hv1 hvLt hne
  have hvLt' : v < accWs.length := hlen ▸ hvLt
  have hne' : accWs.getD v 0#64 ≠ 0#64 := by
    intro hz; apply hne
    have hm := hmul v hvLt'
    rw [hz, show (0#64 : BitVec 64).toInt = 0 from rfl] at hm
    have h0 : (accWs'.getD v 0#64).toInt = 0 :=
      (Int.mul_eq_zero.mp hm.symm).resolve_left (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hg))
    have hcond := BitVec.toInt_eq_toNat_cond (accWs'.getD v 0#64)
    have hlt64 := (accWs'.getD v 0#64).isLt
    apply BitVec.eq_of_toNat_eq; change (accWs'.getD v 0#64).toNat = 0
    split at hcond
    · rw [h0] at hcond; exact Int.ofNat.inj hcond.symm
    · have hneg : (accWs'.getD v 0#64).toInt < 0 := by
        rw [hcond]; exact Int.sub_neg_of_lt (Int.ofNat_lt.mpr hlt64)
      rw [h0] at hneg; exact absurd hneg (by decide)
  exact h hovf v hv1 hvLt' hne'

public theorem wp_match_lfk_scale {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLcm : Γ.Has "cpc_lin_expr_lcm" cpcLinExprLcmSpec)
    (hGcd64 : Γ.Has "cpc_gcd64" cpcGcd64Spec)
    {wfMode : WfMode}
    {p0 in0Len pC certLen workLen pW vmapPtr nvBv fscr accB fmBv pS asBv : Val i64}
    {iiBv aBv bBv : Val i32} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {st : CpcState} {vmapOff scrLen : Nat} {R_hyp F : Mem 64 → Prop}
    {h1 h2 h3 h4 h5 h6 h7 : _} {Jsc : Cont [i64]}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hwFit : pW.toNat + workLen.toNat < 2 ^ 64)
    (hstEq : st = mkExpectedCpcState p0 in0Len pC certLen pW workLen p c st.cur_depth)
    (hnvPos : 0 < nvBv.toNat) (hnvLe : nvBv.toNat ≤ 0x04000001)
    (haLt : aBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hbLt : bBv.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hvmPtr : vmapPtr = pC + BitVec.ofNat 64 (c.header.layout.auxOff + vmapOff))
    (hvmBnd : c.header.layout.auxOff + vmapOff + 4 * (1 + nvBv.toNat) ≤ cert.length)
    (hLcmScr : (if fmBv ≠ 0#64 then accB + (nvBv <<< (3 : Nat)) else fscr) = pS)
    (hscrGe : pS.toNat ≥ pW.toNat)
    (hscrEnd : pS.toNat + scrLen = pW.toNat + workLen.toNat)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) m)
    (hret0 : ∀ m', (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆
      region pS scrLen ⋆ F) m' → Q (0#64, ()) m')
    (hJsc : ∀ (scaleBv : Val i64) (mS : Mem 64),
      1 ≤ scaleBv.toNat ∧ scaleBv.toNat < 0x04000000 ∧
      ((iiBv == 1#32) = true → scaleBv = 1#64) ∧ (asBv.toNat = 0 → scaleBv = 1#64) ∧
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) mS →
      Jsc (scaleBv, ()) mS) :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .eq i32 .bool h1) (Arg.var iiBv, Arg.imm 0, ())) fun c0 =>
       .jnz (Arg.var c0.1)
         (.let_ (Op.mk (.cmp .ne i64 .bool h2) (Arg.var asBv, Arg.imm 0, ())) fun c1 =>
          .jnz (Arg.var c1.1)
            (.group (sig := [[i64]]) (fun _ => .cons (fun qLcm =>
               .call (as := [i64, i32, i64, i64, i64]) (bs := [i64]) "cpc_lin_expr_lcm"
                 (Arg.var pW, Arg.var aBv, Arg.var vmapPtr, Arg.var nvBv, Arg.var qLcm.1, ())
                 fun sa =>
               .let_ (Op.mk (.cmp .eq i64 .bool h3) (Arg.var sa.1, Arg.imm 0, ())) fun c2 =>
               .jnz (Arg.var c2.1) (.ret (Arg.imm 0, ()))
                 (.call (as := [i64, i32, i64, i64, i64]) (bs := [i64]) "cpc_lin_expr_lcm"
                   (Arg.var pW, Arg.var bBv, Arg.var vmapPtr, Arg.var nvBv, Arg.var qLcm.1, ())
                   fun sb =>
                  .let_ (Op.mk (.cmp .eq i64 .bool h4) (Arg.var sb.1, Arg.imm 0, ())) fun c3 =>
                  .jnz (Arg.var c3.1) (.ret (Arg.imm 0, ()))
                    (.call (as := [i64, i64]) (bs := [i64]) "cpc_gcd64"
                      (Arg.var sa.1, Arg.var sb.1, ()) fun g =>
                     .let_ (Op.mk (.udiv 64) (Arg.var sb.1, Arg.var g.1, ())) fun qb =>
                     .let_ (Op.mk (.cmp .uge i64 .bool h5) (Arg.var qb.1, Arg.imm 0x04000000, ()))
                       fun c4 =>
                     .jnz (Arg.var c4.1) (.ret (Arg.imm 0, ()))
                       (.let_ (Op.mk (.mul i64) (Arg.var sa.1, Arg.var qb.1, ())) fun sc0 =>
                        .let_ (Op.mk (.cmp .uge i64 .bool h6)
                          (Arg.var sc0.1, Arg.imm 0x04000000, ())) fun c5 =>
                        .jnz (Arg.var c5.1) (.ret (Arg.imm 0, ()))
                          (.let_ (Op.mk (.mul i64) (Arg.var sa.1, Arg.var qb.1, ())) fun sc1 =>
                           .jump Jsc (Arg.var sc1.1, ())))))) .nil)
             fun Jls =>
               .let_ (Op.mk (.cmp .ne i64 .bool h7) (Arg.var fmBv, Arg.imm 0, ())) fun cfm =>
               .jnz (Arg.var cfm.1)
                 (.let_ (Op.mk (.shl i64) (Arg.var nvBv, Arg.imm 3, ())) fun nv8 =>
                  .let_ (Op.mk (.add i64) (Arg.var accB, Arg.var nv8.1, ())) fun ab8 =>
                  .jump Jls.1 (Arg.var ab8.1, ()))
                 (.jump Jls.1 (Arg.var fscr, ())))
            (.jump Jsc (Arg.imm 1, ())))
         (.jump Jsc (Arg.imm 1, ()))) m := by
  c0_hsplit_nobound
  rotate_left; · c0fg; exact hJsc 1#64 m ⟨by decide, by decide, fun _ => rfl, fun _ => rfl, hm⟩
  have hnotInt : (iiBv == 1#32) = false := by simp [hc]
  c0_hsplit_nobound
  rotate_left; · c0fg; exact hJsc 1#64 m ⟨by decide, by decide, fun _ => rfl, fun _ => rfl, hm⟩
  have hasNe0 : asBv.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
  refine wp_join_grp_mem (ts := [i64]) (fun (lsBv, ()) => lsBv = pS) (fun ⟨lsBv, ⟨⟩⟩ hlsEq => ?_)
    (fun _ hJls => ?_)
  · subst hlsEq
    refine wp_call_lin_expr_lcm hLcm hctx hwFit hstEq rfl rfl rfl
      hnvPos hnvLe haLt hvmPtr hvmBnd hscrGe hscrEnd hm fun sa mA hsa hmA => ?_
    frecipe lfk_ret0 (hret0 mA hmA) hsaNzB
    rcases hsa.resolve_left hsaNzB with ⟨hsa1, hsaHi⟩
    refine wp_call_lin_expr_lcm hLcm hctx hwFit hstEq rfl rfl rfl
      hnvPos hnvLe hbLt hvmPtr hvmBnd hscrGe hscrEnd hmA fun sb mB hsb hmB => ?_
    frecipe lfk_ret0 (hret0 mB hmB) hsbNzB
    rcases hsb.resolve_left hsbNzB with ⟨hsb1, hsbHi⟩
    c0_hcall hGcd64; dsimp only [cpcGcd64Spec]
    c0_hstep_nobound; · exact bv64_gcd_ne0 hsa1 hsaHi
    frecipe lfk_ret0 (hret0 mB hmB) hqbLtB; frecipe lfk_ret0 (hret0 mB hmB) hscLtB
    have hlb := lcm_step_of_not_le hsa1 hsaHi hsb1 hsbHi hqbLtB hscLtB
    c0fg; apply hJsc
    exact ⟨hlb.1, hlb.2, (fun h => by rw [hnotInt] at h; cases h),
      (fun h => absurd h hasNe0), hmB⟩
  · c0_hsplit_nobound
    · have hfmNe : fmBv ≠ 0#64 := hc
      c0fg; apply hJls
      rw [ite_eq_left_of_eq_true _ _ (eq_true hfmNe)] at hLcmScr; exact hLcmScr
    · have hfm0 : fmBv = 0#64 := hc
      c0fg; apply hJls
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h hfm0)] at hLcmScr; exact hLcmScr

private theorem lp_pos_sc {mag : UInt64} (hLt : mag.toNat < 0x10000000000000) :
    let r := 1#64 ||| ((mag.toBitVec + 0x10000000000000#64) <<< 1#64)
    (r >>> 1#64).toNat < 0x20000000000000 ∧
    ((r >>> 1#64).toNat : Int) - 0x10000000000000 = (mag.toNat : Int) ∧
    -0x10000000000000 < (mag.toNat : Int) ∧ (mag.toNat : Int) < 0x10000000000000 := by
  dsimp only
  have haddLt : mag.toNat + 0x10000000000000 < 0x20000000000000 := Nat.add_lt_add_right hLt _
  have hadd : (mag.toBitVec + 0x10000000000000#64).toNat = mag.toNat + 0x10000000000000 := by
    rw [BitVec.toNat_add]; change (mag.toNat + 0x10000000000000) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (Nat.lt_trans haddLt (by decide))
  rw [cpc_lin_const_unpack (hadd ▸ haddLt), hadd]
  refine ⟨haddLt, ?_, Int.lt_of_lt_of_le (by decide) (Int.natCast_nonneg _), Int.ofNat_lt.mpr hLt⟩
  rw [Int.natCast_add]; exact Int.add_sub_cancel _ _

private theorem lp_neg_sc {mag : UInt64} (hPos : 0 < mag.toNat)
    (hLt : mag.toNat < 0x10000000000000) :
    let r := 1#64 ||| ((0x10000000000000#64 - mag.toBitVec) <<< 1#64)
    (r >>> 1#64).toNat < 0x20000000000000 ∧
    ((r >>> 1#64).toNat : Int) - 0x10000000000000 = -(mag.toNat : Int) ∧
    -0x10000000000000 < -(mag.toNat : Int) ∧ -(mag.toNat : Int) < 0x10000000000000 := by
  dsimp only
  have hsub : (0x10000000000000#64 - mag.toBitVec).toNat = 0x10000000000000 - mag.toNat := by
    rw [BitVec.toNat_sub_of_le
      (BitVec.le_def.mpr (show mag.toBitVec.toNat ≤ (0x10000000000000#64).toNat from
        Nat.le_of_lt hLt))]
    rfl
  have hsubLt : 0x10000000000000 - mag.toNat < 0x20000000000000 :=
    Nat.lt_trans (Nat.sub_lt (by decide) hPos) (by decide)
  rw [cpc_lin_const_unpack (hsub ▸ hsubLt), hsub]
  refine ⟨hsubLt, ?_, Int.neg_lt_neg (Int.ofNat_lt.mpr hLt),
    Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (by decide)⟩
  rw [Int.ofNat_sub (Nat.le_of_lt hLt)]
  change (0x10000000000000 : Int) - (mag.toNat : Int) - 0x10000000000000 = -(mag.toNat : Int)
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_right_comm,
    show (0x10000000000000 : Int) + -0x10000000000000 = 0 from rfl, Int.zero_add]

private theorem limbsToRat?_three_ofInt_sc {R : Type} [RealField R] {hdr mag den : UInt64}
    (hhdr : hdr = 2 ∨ hdr = 3) (hmP : 0 < mag.toNat) (hden : den = 1) :
    ∃ q : Rat, limbsToRat? [hdr, mag, den] = some q ∧
      RealField.ofRat (R := R) q = RealField.ofInt (if hdr = 2 then (mag.toNat : Int) else
        -(mag.toNat : Int)) := by
  subst hden; have hmagNe0 : (mag != 0) = true := bne_iff_ne.mpr
    (fun hz => by rw [hz] at hmP; exact Nat.lt_irrefl 0 hmP)
  have hne : mag.toNat ≠ 0 := Nat.ne_of_gt hmP
  refine ⟨mkRat (if hdr = 2 then (mag.toNat : Int) else -(mag.toNat : Int)) 1, ?_, ?_⟩
  · rcases hhdr with rfl | rfl <;> (
      unfold limbsToRat?
      change (if ([1].isEmpty || !nonZeroTopLimbB [mag] || !nonZeroTopLimbB [1]) = true then none
        else _) = _
      simp [nonZeroTopLimbB, hmagNe0, limbsToNat, hne, Nat.gcd_one_right,
        show ((3 : UInt64) = 2) ↔ False by decide])
  · rw [RealField.ofRat_mkRat _ (by decide), RealField.fromNat_one,
      Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one, Lean.Grind.Semiring.mul_one]

private c0_subexpr_slice! readConstSlice from cpc_lin_read_const_body at []
  cut [kRcUnwrap at [after_call "cpc_node_addr", to_group, entry],
       kRcInt1 at [after_call "cpc_node_addr", to_group, body 0, to_jnz, jnzF,
         after_call "cpc_node_lit_base", after_call "cpc_node_lit_bound", to_group, body 0,
         to_group, entry],
       kRcReal3 at [after_call "cpc_node_addr", to_group, body 0, to_jnz, jnzF,
         after_call "cpc_node_lit_base", after_call "cpc_node_lit_bound", to_group, body 0,
         to_group, body 0, to_jnz, jnzF, to_group, body 0]]

public theorem cpc_lin_read_const_wp (Γ : Env) (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hLitBase : Γ.Has "cpc_node_lit_base" cpcNodeLitBaseSpec)
    (hLitBnd : Γ.Has "cpc_node_lit_bound" cpcNodeLitBoundSpec)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec) : ∀ xs m Q X,
    cpcLinReadConstSpec xs m Q X → Func.wp Γ cpc_lin_read_const_body xs m Q X := by
  rintro ⟨p0, pC, tid, aS, ⟨⟩⟩ m Q X ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, _,
    hm, hQ⟩
  let d : DagView := ⟨p, c⟩; have hret0 : Q (0#64, ()) m := hQ 0#64 (fun h => absurd h (by decide))
  rcases rawDagCtx_bounds hctx with ⟨_, _, hnbEq, _, _⟩
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1; have htidD : tid.toNat < d.nNodes := htL
  obtain ⟨nr0, hnr0⟩ := dagView_nodeRec?_of_lt htidD
  have hb0 := nodeRec_bounds_of_rawDagCtx hctx htidD hnr0
  have ht0 := dag_arith_typ hctx htidD hnr0
  fsplit_wp readConstSlice_eq
  refine wp_let_tail3 fun kRcUnwrap kRcInt1 kRcReal3 hkRcUnwrap hkRcInt1 hkRcReal3 => ?_
  unfold readConstSlice
  refine wp_call_node_addr hAddr hdag hm rfl rfl (by dsimp [Arg.val]; rwa [hnbEq]) ?_
  refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0fg
  refine wp_load_nr_op_ar hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0fg
  refine wp_join_grp_mem (ts := [i32, i64, i32, i32])
    (fun (curBv, nrAddr, opBv, arBv, ()) => ∃ (cur : Nat) (nr : NodeRec),
    curBv.toNat = cur ∧ cur < d.nNodes ∧ d.nodeRec? cur = some nr ∧ nrAddr = rawNodeAddr p0 pC in0
    cert cur ∧ opBv.toNat = nr.op.toNat ∧ arBv.toNat = nr.ar.toUInt16.toNat ∧ ((cur = tid.toNat) ∨
    (aS ≠ 0#64 ∧ d.nodeSortExt tid.toNat = .real ∧ nr0.ar = .inline1 ∧ nr0.op =
    NodeOp.toReal.toUInt16 ∧ cur = nr0.a0.toNat))) (fun ⟨curBv, nrAddr, opBv, arBv, ⟨⟩⟩ ⟨cur, nr,
    hcurBv, hcL, hnr, haddrEq, hopBv, harBv, hcC⟩ => ?_) (fun Jtr hJtr => ?_)
  · have hb := nodeRec_bounds_of_rawDagCtx hctx hcL hnr; have ht := dag_arith_typ hctx hcL hnr
    frecipe lfk_ret0 hret0 har4B
    have harLit : nr.ar = .literal := (arityCode_of_toUInt16_toNat
      (by rw [← harBv, har4B]; rfl)).2.2.2.2.1 rfl
    refine wp_lit_base_sc hLitBase hdag hm ?_
    refine wp_lit_bnd_sc hLitBnd hdag hm ?_
    refine wp_load_nr_a0 hdag hm (nid := cur) (by rw [hnbEq]; exact hcL) haddrEq ?_
    c0fg; refine wp_load_nr_a1 hdag hm (nid := cur) (by rw [hnbEq]; exact hcL)
      (by dsimp only [Arg.val]; rw [haddrEq]; rfl) ?_
    c0fg; let rawC := rawNodeRec in0 cert cur
    have hlitBnd : nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode cur).size :=
      hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harLit
    have ha0C : rawC.a0 = nr.a0.toBitVec := hb.2.2.2.2.1
    have ha1C : rawC.a1 = nr.a1.toBitVec := hb.2.2.2.2.2.1
    have ha0W : (BitVec.setWidth 64 rawC.a0).toNat = nr.a0.toNat := by rw [ha0C, zext32_toNat]; rfl
    have hlbE : (if curBv.toNat < (probHdrAt in0).toWire.nNodes.toNat then
          p0 + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.litOff
        else pC + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff) =
        (if cur < (probHdrAt in0).toWire.nNodes.toNat then p0 + BitVec.ofNat 64 (probHdrAt
          in0).toWire.layout.litOff
        else pC + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.litXOff) := by rw [hcurBv]
    have hfinI : ∀ (r : BitVec 64) (cv : Int), (r >>> 1#64).toNat < 0x20000000000000 → ((r >>>
      1#64).toNat : Int) - 0x10000000000000 = cv → -0x10000000000000 < cv → cv < 0x10000000000000 →
      d.nodeSortExt cur = .int → (∀ ival, IsIntHom d ival → ival cur = cv) → Q (r, ()) m := by
      intro r cv hsh hcvEq hlo hhi hsortI hvalI
      have hsh1 : (r >>> 1).toNat = (r >>> 1#64).toNat := rfl
      apply hQ r; intro _; dsimp; rw [hsh1, hcvEq]; refine ⟨hlo, hhi, hsh, ?_⟩
      rcases hcC with rfl | ⟨hasNe, htidR, har0, hop0, hcurA0⟩
      · by_cases has0 : aS = 0#64 <;> simp only [has0, ↓reduceIte]
        · exact ⟨hsortI, hvalI⟩
        · exact Or.inl ⟨hsortI, hvalI⟩
      · simp only [hasNe, ↓reduceIte]; refine Or.inr ⟨htidR, fun R _ ival rval hrh => ?_⟩
        rw [(hrh.2.2 tid.toNat htidD nr0 hnr0).1 har0 hop0, ← hcurA0, hvalI ival hrh.1]
    have hfinR : ∀ (r : BitVec 64) (cv : Int), aS ≠ 0#64 → (r >>> 1#64).toNat < 0x20000000000000 →
      ((r >>> 1#64).toNat : Int) - 0x10000000000000 = cv → -0x10000000000000 < cv → cv <
      0x10000000000000 → d.nodeSortExt cur = .real → (∀ (R : Type) [RealField R] (ival : Nat → Int)
      (rval : Nat → R), IsRealHom d ival rval → rval cur = RealField.ofInt cv) → Q (r, ()) m := by
      intro r cv hasNe hsh hcvEq hlo hhi hsortR hvalR
      have hsh1 : (r >>> 1).toNat = (r >>> 1#64).toNat := rfl; apply hQ r; intro _; dsimp; rw
        [hsh1, hcvEq]; refine ⟨hlo, hhi, hsh, ?_⟩; simp only [hasNe, ↓reduceIte]
      rcases hcC with rfl | ⟨_, _, har0, hop0, hcurA0⟩
      · exact Or.inr ⟨hsortR, hvalR⟩
      · have hcurI : d.nodeSortExt cur = .int := by rw [hcurA0]; exact ((ht0.2.1 har0).1 hop0).2
        rw [hcurI] at hsortR; cases hsortR
    refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJ1 => ?_)
    · refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJ2 => ?_)
      · frecipe lfk_ret0 hret0 hasNe
        refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJ3 => ?_)
        · rw [← hkRcReal3]; frecipe lfk_ret0_r hret0 hopRB; frecipe lfk_ret0_r hret0 ha1_3B
          frecipe lfk_ret0_r_ hret0
          have hopR : nr.op = NodeOp.realLit.toUInt16 := UInt16.toNat_inj.mp
            (by rw [← hopBv, hopRB]; rfl)
          have ha1_3 : nr.a1.toNat = 3 := u32_toNat_of_bv_eq ha1C ha1_3B
          have hlit3 : nr.a0.toNat + 3 ≤ (d.litsForNode cur).size := ha1_3 ▸ hlitBnd
          rcases lt_of_add3_le hlit3 with ⟨h0Lt, h1Lt, h2Lt⟩
          have ha0W1 : (BitVec.setWidth 64 rawC.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 := by
            rw [ha0C]; exact u32_zext64_add_toNat (k := 1) (by decide)
          have ha0W2 : (BitVec.setWidth 64 rawC.a0 + (2 : Val i64)).toNat = nr.a0.toNat + 2 := by
            rw [ha0C]; exact u32_zext64_add_toNat (k := 2) (by decide)
          c0fg; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; rw [ha0W]; exact h0Lt) ?_
          c0fg; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; rw [ha0W1]; exact h1Lt) ?_
          c0fg; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; rw [ha0W2]; exact h2Lt) ?_
          c0fg; let lits := d.litsForNode cur
          let hdrU := lits.getD nr.a0.toNat 0; let magU := lits.getD (nr.a0.toNat + 1) 0
          let denU := lits.getD (nr.a0.toNat + 2) 0
          have hex3 : extractLitLimbs? lits nr.a0.toNat nr.a1.toNat = some [hdrU, magU, denU] := by
            rw [ha1_3]; exact extractLitLimbs?_three_sc (by rw [← ha1_3]; exact hlitBnd)
          refine wp_join_grp_mem (fun _ => hdrU.toBitVec = 2#64 ∨ hdrU.toBitVec = 3#64) (fun _
            hhdr23 => ?_) (fun _ hJh => ?_)
          · frecipe lfk_ret0 hret0 hmagNe0B; frecipe lfk_ret0 hret0 hmagLtB
            frecipe lfk_ret0 hret0 hden1B
            have hmP : 0 < magU.toNat := by
              dsimp only [Arg.val] at hmagNe0B; rw [ha0W1] at hmagNe0B
              exact Nat.pos_of_ne_zero fun hz => hmagNe0B (BitVec.eq_of_toNat_eq hz)
            have hmLt : magU.toNat < 0x10000000000000 := by
              dsimp only [Arg.val] at hmagLtB; rw [ha0W1] at hmagLtB; exact Nat.lt_of_not_ge hmagLtB
            have hden1 : denU = 1 := by
              dsimp only [Arg.val] at hden1B; rw [ha0W2] at hden1B
              exact UInt64.eq_of_toBitVec_eq hden1B
            have hhdrU : hdrU = 2 ∨ hdrU = 3 := hhdr23.elim (Or.inl ∘ UInt64.eq_of_toBitVec_eq)
              (Or.inr ∘ UInt64.eq_of_toBitVec_eq)
            c0fg; refine wp_join_grp_mem (ts := [i64])
              (fun (retBv, ()) =>
                let cv : Int := if hdrU = 2 then (magU.toNat : Int) else -(magU.toNat : Int)
                (retBv >>> 1#64).toNat < 0x20000000000000 ∧
                ((retBv >>> 1#64).toNat : Int) - 0x10000000000000 = cv ∧
                -0x10000000000000 < cv ∧ cv < 0x10000000000000)
              (fun ⟨retBv, ⟨⟩⟩ ⟨hsh, hcvEq, hlo, hhi⟩ => ?_) (fun _ hJr => ?_)
            · c0_hfast_nobound
              refine hfinR retBv _ hasNe hsh hcvEq hlo hhi ((ht.1 harLit).2 hopR) fun R _ ival rval
                hrh => ?_
              rcases limbsToRat?_three_ofInt_sc (R := R) hhdrU hmP hden1 with ⟨q, hqDec, hqVal⟩
              rw [hrh.2.1 cur hcL nr [hdrU, magU, denU] q hnr harLit hopR hex3 hqDec, hqVal]
            · c0_hsplit_nobound
              · dsimp only [Arg.val] at hc; rw [ha0W] at hc
                have hh2 : hdrU = 2 := UInt64.eq_of_toBitVec_eq hc
                c0fg; apply hJr; simp only [hh2, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W1]; exact lp_pos_sc hmLt
              · dsimp only [Arg.val] at hc; rw [ha0W] at hc
                have hhNe2 : hdrU ≠ 2 := fun h2 => hc (congrArg UInt64.toBitVec h2)
                c0fg; apply hJr; simp only [hhNe2, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W1]; exact lp_neg_sc hmP hmLt
          · c0_hsplit_nobound
            · frecipe lfk_ret0 hret0 heq3B; dsimp only [Arg.val] at heq3B; rw [ha0W] at heq3B
              c0fg; exact hJh () (Or.inr heq3B)
            · dsimp only [Arg.val] at hc; rw [ha0W] at hc; c0fg; exact hJh () (Or.inl hc)
        · frecipe lfk_ret0_r (hJ3 () trivial) hopRB
          frecipe lfk_ret0_r (hJ3 () trivial) ha1ZB
          frecipe lfk_ret0_r_ (hJ3 () trivial)
          c0_hfast_nobound
          have hopR : nr.op = NodeOp.realLit.toUInt16 := UInt16.toNat_inj.mp
            (by rw [← hopBv, hopRB]; rfl)
          have ha1Z : nr.a1.toNat = 0 := u32_toNat_of_bv_eq ha1C ha1ZB
          have hex0 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat = some [] := by
            rw [ha1Z]; rfl
          refine hfinR (1#64 ||| (0x10000000000000#64 <<< 1#64)) 0 hasNe (by decide) (by decide)
            (by decide) (by decide) ((ht.1 harLit).2 hopR) fun R _ ival rval hrh => ?_
          rw [hrh.2.1 cur hcL nr [] 0 hnr harLit hopR hex0 rfl, RealField.ofRat_zero,
            RealField.ofInt_zero]
      · rw [← hkRcInt1]
        refine wp_join_grp_mem (fun _ => opBv = 0x0004#32 ∨ opBv = 0x0005#32) (fun _ hop45 => ?_)
          (fun _ hJop => ?_)
        · frecipe lfk_ret0_r (hJ2 () trivial) ha1_1B
          frecipe lfk_ret0_r_ (hJ2 () trivial)
          have ha1_1 : nr.a1.toNat = 1 := u32_toNat_of_bv_eq ha1C ha1_1B
          have ha0Lt : nr.a0.toNat < (d.litsForNode cur).size := by rwa [ha1_1] at hlitBnd
          c0fg; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; rw [ha0W]; exact ha0Lt) ?_
          let magU := (d.litsForNode cur).getD nr.a0.toNat 0
          have hex1 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat =
              some [magU] := by rw [ha1_1]; exact extractLitLimbs?_one_sc ha0Lt
          refine wp_join_grp_mem (fun _ => opBv = 0x0005#32 → 0 < magU.toNat) (fun _ hnegPos => ?_)
            (fun _ hJnz => ?_)
          · frecipe lfk_ret0 hret0 hmagLtB
            have hmLt : magU.toNat < 0x10000000000000 := by
              dsimp only [Arg.val] at hmagLtB; rw [ha0W] at hmagLtB; exact Nat.lt_of_not_ge hmagLtB
            c0fg; refine wp_join_grp_mem (ts := [i64])
              (fun (retBv, ()) =>
                let cv : Int := if opBv = 0x0004#32 then (magU.toNat : Int) else -(magU.toNat : Int)
                (retBv >>> 1#64).toNat < 0x20000000000000 ∧
                ((retBv >>> 1#64).toNat : Int) - 0x10000000000000 = cv ∧
                -0x10000000000000 < cv ∧ cv < 0x10000000000000)
              (fun ⟨retBv, ⟨⟩⟩ ⟨hsh, hcvEq, hlo, hhi⟩ => ?_) (fun _ hJr => ?_)
            · c0_hfast_nobound
              have hopIN : nr.op = NodeOp.intPos.toUInt16 ∨ nr.op = NodeOp.intNeg.toUInt16 :=
                hop45.elim (fun h4 => Or.inl (UInt16.toNat_inj.mp (by rw [← hopBv, h4]; rfl))) (fun
                h5 => Or.inr (UInt16.toNat_inj.mp (by rw [← hopBv, h5]; rfl)))
              refine hfinI retBv _ hsh hcvEq hlo hhi ((ht.1 harLit).1 hopIN) fun ival hih => ?_
              have hlitHom := hih.1 cur hcL nr [magU] hnr harLit hex1
              have hlimbs : limbsToNat [magU] = magU.toNat := by simp [limbsToNat]
              rcases hop45 with h4 | h5
              · simp only [h4, ↓reduceIte]
                rw [hlitHom.1 (UInt16.toNat_inj.mp (by rw [← hopBv, h4]; rfl)), hlimbs]
              · simp only [show opBv ≠ 0x0004#32 by rw [h5]; decide, ↓reduceIte]
                rw [hlitHom.2 (UInt16.toNat_inj.mp (by rw [← hopBv, h5]; rfl)), hlimbs]
            · c0_hsplit_nobound
              · have h4 : opBv = 0x0004#32 := hc; c0fg; apply hJr; simp only [h4, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W]; exact lp_pos_sc hmLt
              · have hne4 : opBv ≠ 0x0004#32 := hc; c0fg; apply hJr; simp only [hne4, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W]
                exact lp_neg_sc (hnegPos (hop45.resolve_left hne4)) hmLt
          · c0_hsplit_nobound
            · frecipe lfk_ret0 hret0 hnzB; dsimp only [Arg.val] at hnzB; rw [ha0W] at hnzB; c0fg
              exact hJnz () fun _ => Nat.pos_of_ne_zero fun hz => hnzB (BitVec.eq_of_toNat_eq hz)
            · c0fg; exact hJnz () fun h5 => absurd h5 hc
        · c0_hsplit_nobound
          · c0fg; exact hJop () (Or.inl hc)
          · frecipe lfk_ret0_r (hJ2 () trivial) h5B; c0fg; exact hJop () (Or.inr h5B)
    · frecipe lfk_ret0_r (hJ1 () trivial) hop4B
      frecipe lfk_ret0_r (hJ1 () trivial) ha1ZB
      frecipe lfk_ret0_r_ (hJ1 () trivial)
      c0_hfast_nobound
      have hop4 : nr.op = NodeOp.intPos.toUInt16 := UInt16.toNat_inj.mp
        (by rw [← hopBv, hop4B]; rfl)
      have ha1Z : nr.a1.toNat = 0 := u32_toNat_of_bv_eq ha1C ha1ZB
      have hex0 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat = some [] := by
        rw [ha1Z]; rfl
      refine hfinI (1#64 ||| (0x10000000000000#64 <<< 1#64)) 0 (by decide) (by decide) (by decide)
        (by decide) ((ht.1 harLit).1 (Or.inl hop4)) fun ival hih => ?_
      rw [(hih.1 cur hcL nr [] hnr harLit hex0).1 hop4]; rfl
  · rw [← hkRcUnwrap]
    let raw0 := rawNodeRec in0 cert tid.toNat; have hf0 := raw_opar_nat hctx htidD hnr0
    have hnoUnwrap : Jtr (tid, rawNodeAddr p0 pC in0 cert tid.toNat,
        raw0.op_ar &&& 0xFFFF#32, raw0.op_ar >>> (OfNat.ofNat 16 : Val i32), ()) m :=
      hJtr _ ⟨tid.toNat, nr0, rfl, htidD, hnr0, rfl, hf0.2.2.1, hf0.2.2.2, Or.inl rfl⟩
    frecipe lfk_ret0_r hnoUnwrap hasNeB; frecipe lfk_ret0_r hnoUnwrap har1B
    frecipe lfk_ret0_r hnoUnwrap hopTRB
    have har1 : nr0.ar = .inline1 := cpc_arity_eq_of_bv32 (hb0.2.2.2.2.2.2.2.2.1.symm.trans har1B)
    have hopTR : nr0.op = NodeOp.toReal.toUInt16 :=
      cpc_u16_eq_of_bv32 (hb0.2.2.2.2.2.2.2.1.symm.trans hopTRB)
    have ha0Lt : nr0.a0.toNat < d.nNodes := Nat.lt_trans ((hb0.2.2.2.2.2.2.2.2.2.2.2.1 har1).1)
      htidD
    obtain ⟨nr1, hnr1⟩ := dagView_nodeRec?_of_lt ha0Lt
    have hf1 := raw_opar_nat hctx ha0Lt hnr1
    refine wp_load_nr_a0 hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
    have ha0Eq : raw0.a0.toNat = nr0.a0.toNat := by rw [hf0.1]; rfl
    refine wp_call_node_addr hAddr hdag hm rfl rfl
      (by dsimp only [Arg.val]; rw [ha0Eq, hnbEq]; exact ha0Lt) ?_
    refine wp_load_nr_op_ar hdag hm (nid := raw0.a0.toNat) (by rw [ha0Eq, hnbEq]; exact ha0Lt)
      (congrArg (_ + ·) rfl) ?_
    c0fg
    refine wp_load_nr_op_ar hdag hm (nid := raw0.a0.toNat) (by rw [ha0Eq, hnbEq]; exact ha0Lt)
      (congrArg (_ + ·) rfl) ?_
    c0fg
    exact hJtr _ ⟨nr0.a0.toNat, nr1, ha0Eq, ha0Lt, hnr1, by dsimp only [Arg.val]; rw [ha0Eq],
      by change ((rawNodeRec in0 cert raw0.a0.toNat).op_ar &&& 0xFFFF#32).toNat = _
         rw [ha0Eq]; exact hf1.2.2.1,
      by change ((rawNodeRec in0 cert raw0.a0.toNat).op_ar >>> 16).toNat = _
         rw [ha0Eq]; exact hf1.2.2.2,
      Or.inr ⟨hasNeB, ((ht0.2.1 har1).1 hopTR).1, har1, hopTR, rfl⟩⟩

#assert_std3 cpc_lin_read_const_wp
#assert_std3 cpc_lin_scale_const_wp
#assert_std3 cpc_lin_const_den_wp
#assert_std3 cpc_lin_expr_lcm_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
