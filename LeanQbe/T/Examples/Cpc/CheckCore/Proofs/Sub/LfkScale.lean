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
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit

/-!
# Fractional `REAL_LIT` Scaling & Bounded LCM Pre-Pass WP Proofs (`Sub.LfkScale`)

FrameCalc `<= std3` WP proofs for `cpc_lin_scale_const` and `cpc_lin_expr_lcm`, plus pure
`RealField` scaling / GCD-normalization soundness lemmas used by `Sub.Lfk2`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Pure `RealField` Scaling & Rational Literal Lemmas -/

private theorem limbsToRat?_three_ofFrac_mul {R : Type} [RealField R]
    {hdr mag den : UInt64} {q : Rat} {sc qSc cv : Int}
    (hhdr : hdr = 2 ∨ hdr = 3) (hdP : 1 < den.toNat)
    (hqDec : limbsToRat? [hdr, mag, den] = some q)
    (hsc : sc = qSc * (den.toNat : Int))
    (hcv : cv = if hdr = 2 then (mag.toNat : Int) else -(mag.toNat : Int)) :
    RealField.ofInt (R := R) sc * RealField.ofRat (R := R) q =
      RealField.ofInt (R := R) (qSc * cv) := by
  have hdenNe0 : den.toNat ≠ 0 := by omega
  have hqEq : q = mkRat cv den.toNat := by
    rcases hhdr with rfl | rfl
    · unfold limbsToRat? at hqDec
      have hsp : splitAtExact ((2 : UInt64) >>> 1).toNat [mag, den] = some ([mag], [den]) := rfl
      have hchk : (((2 : UInt64) >>> 1).toNat == 0 ||
          decide (((2 : UInt64) >>> 1).toNat ≥ 1 <<< 62) ||
          ((((2 : UInt64) &&& (1 : UInt64)) |||
            (UInt64.ofNat ((2 : UInt64) >>> 1).toNat <<< 1)) != (2 : UInt64))) = false := by decide
      dsimp only at hqDec; rw [hchk] at hqDec; simp only [Bool.false_eq_true, ↓reduceIte] at hqDec
      rw [hsp] at hqDec; dsimp only at hqDec
      split at hqDec
      · cases hqDec
      · split at hqDec
        · cases hqDec
        · simp only [Option.some.injEq] at hqDec
          rw [← hqDec, hcv]; simp [limbsToNat]
    · unfold limbsToRat? at hqDec
      have hsp : splitAtExact ((3 : UInt64) >>> 1).toNat [mag, den] = some ([mag], [den]) := rfl
      have hchk : (((3 : UInt64) >>> 1).toNat == 0 ||
          decide (((3 : UInt64) >>> 1).toNat ≥ 1 <<< 62) ||
          ((((3 : UInt64) &&& (1 : UInt64)) |||
            (UInt64.ofNat ((3 : UInt64) >>> 1).toNat <<< 1)) != (3 : UInt64))) = false := by decide
      dsimp only at hqDec; rw [hchk] at hqDec; simp only [Bool.false_eq_true, ↓reduceIte] at hqDec
      rw [hsp] at hqDec; dsimp only at hqDec
      split at hqDec
      · cases hqDec
      · split at hqDec
        · cases hqDec
        · simp only [Option.some.injEq] at hqDec
          rw [← hqDec, hcv]; simp [limbsToNat]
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
      rw [ih (by omega), hmul (k + 1) (by omega), RealField.ofInt_mul,
        Lean.Grind.Semiring.mul_assoc, ← Lean.Grind.Semiring.left_distrib]
  unfold linAccEvalReal; rw [← hlen]; exact hfold (xs.length - 1) (by omega)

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
    RealField.ofInt_ne_zero_iff.mpr (by omega)
  have hle_of_mul : ∀ {x : R}, RealField.ofInt (R := R) g * x ≤ 0 → x ≤ 0 := by
    intro x hx
    by_cases h : x ≤ 0
    · exact h
    · have hlt : (0 : R) < x := Std.not_le.mp h
      have hpos : (0 : R) < RealField.ofInt (R := R) g * x := by
        have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hlt hgR
        rwa [Lean.Grind.Semiring.mul_zero] at h1
      exact absurd hx (Std.not_le.mpr hpos)
  have hlt_of_mul : ∀ {x : R}, RealField.ofInt (R := R) g * x < 0 → x < 0 := by
    intro x hx
    by_cases h : x < 0
    · exact h
    · have hle : (0 : R) ≤ x := Std.not_lt.mp h
      have hnn : (0 : R) ≤ RealField.ofInt (R := R) g * x := by
        have h1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hle (Std.le_of_lt hgR)
        rwa [Lean.Grind.Semiring.mul_zero] at h1
      exact absurd hx (Std.not_lt.mpr hnn)
  have heq_of_mul : ∀ {x : R}, RealField.ofInt (R := R) g * x = 0 → x = 0 := by
    intro x hx
    have h1 := congrArg (fun y => (RealField.ofInt (R := R) g)⁻¹ * y) hx
    rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel hgNe0,
      Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.mul_zero] at h1
    exact h1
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
  rcases hmatch with ⟨rfl, hr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hrel with ⟨_, hle⟩ | ⟨_, hlt⟩ | ⟨_, heq⟩
    · exact hle_of_mul (hab_le hle)
    · exact hle_of_mul (Std.le_of_lt (hab_lt hlt))
    · rw [heq_of_mul (hab_eq heq)]; exact Std.IsPreorder.le_refl 0
  · rcases hrel with ⟨h0, _⟩ | ⟨_, hlt⟩ | ⟨h2, _⟩
    · omega
    · exact hlt_of_mul (hab_lt hlt)
    · omega
  · rcases hrel with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, heq⟩
    · omega
    · omega
    · exact heq_of_mul (hab_eq heq)

/-! ## 2. Local Helpers for `cpc_lin_scale_const_wp` & `cpc_lin_expr_lcm_wp` -/

private theorem bv64_not_sle_neg52 {x : BitVec 64}
    (h : BitVec.sle x (-4503599627370496#64) = false) :
    -0x10000000000000 < x.toInt := by
  rw [BitVec.sle, decide_eq_false_iff_not] at h
  have h1 : (-4503599627370496#64 : BitVec 64).toInt = -0x10000000000000 := by decide
  rw [h1] at h; omega

private theorem bv64_not_sle_pos52 {x : BitVec 64}
    (h : BitVec.sle 4503599627370496#64 x = false) :
    x.toInt < 0x10000000000000 := by
  rw [BitVec.sle, decide_eq_false_iff_not] at h
  have h1 : (4503599627370496#64 : BitVec 64).toInt = 0x10000000000000 := by decide
  rw [h1] at h; omega

public theorem bv64_abs_i64 {sc : BitVec 64}
    (hlo : -0x10000000000000 < sc.toInt) (hhi : sc.toInt < 0x10000000000000) :
    (sc.toInt < 0 → (-sc).toNat = sc.toInt.natAbs) ∧
    (0 ≤ sc.toInt → sc.toNat = sc.toInt.natAbs) := by
  have toNat_of_nonneg : ∀ (x : BitVec 64), 0 ≤ x.toInt → x.toInt < 2 ^ 63 →
      x.toNat = x.toInt.natAbs := by
    intro x hnn hlt
    have h2 := BitVec.toInt_eq_toNat_cond x
    have hlt64 := x.isLt
    split at h2 <;> omega
  constructor
  · intro hlt
    have hneg : (-sc).toInt = -sc.toInt := by
      rw [BitVec.toInt_neg_of_ne_intMin]; intro hm
      have h1 : (BitVec.intMin 64).toInt = -(2 ^ 63 : Int) := by decide
      rw [hm, h1] at hlo; omega
    have h1 := toNat_of_nonneg (-sc) (by omega) (by omega)
    rw [hneg, Int.natAbs_neg] at h1; exact h1
  · intro hnn
    exact toNat_of_nonneg sc hnn (by omega)

public theorem bv64_toInt_of_toNat_lt52 {x : BitVec 64} (hx : x.toNat < 0x10000000000000) :
    x.toInt = (x.toNat : Int) ∧ (-x).toInt = -(x.toNat : Int) := by
  have h1 : x.toInt = (x.toNat : Int) := by
    have h2 := BitVec.toInt_eq_toNat_cond x
    split at h2 <;> omega
  refine ⟨h1, ?_⟩
  rw [BitVec.toInt_neg_of_ne_intMin, h1]
  intro hm; have hi : (BitVec.intMin 64).toInt = -(2 ^ 63 : Int) := by decide
  rw [hm, hi] at h1; omega

private theorem bv64_sub_off52_toInt {x : BitVec 64} (hx : (x >>> 1).toNat < 0x20000000000000) :
    ((x >>> (OfNat.ofNat 1 : Nat)) - (4503599627370496 : Val i64)).toInt =
      ((x >>> 1).toNat : Int) - 0x10000000000000 := by
  change ((x >>> (1 : Nat)) - 0x10000000000000#64).toInt = _
  have hcond := BitVec.toInt_eq_toNat_cond ((x >>> (1 : Nat)) - 0x10000000000000#64)
  by_cases hge : 0x10000000000000 ≤ (x >>> (1 : Nat)).toNat
  · have hsubN : ((x >>> (1 : Nat)) - 0x10000000000000#64).toNat =
        (x >>> (1 : Nat)).toNat - 0x10000000000000 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hge)]; rfl
    rw [hsubN] at hcond; split at hcond <;> omega
  · have hsubN : ((x >>> (1 : Nat)) - 0x10000000000000#64).toNat =
        2 ^ 64 - (0x10000000000000 - (x >>> (1 : Nat)).toNat) := by
      rw [BitVec.toNat_sub]
      change (2 ^ 64 - 0x10000000000000 + (x >>> (1 : Nat)).toNat) % 2 ^ 64 = _
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsubN] at hcond; split at hcond <;> omega

private theorem wp_join_grp {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop) (hbody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m')
    (hentry : ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc; exact hentry J fun xs m' hp => hc.1 xs m' (hbody xs m' hp)

private theorem wp_join_grp_mem {ts rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (P : Tup Val ts → Prop) {body : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ x, P x → wp Γ Q X (body x) m)
    (hentry : ∀ J : Cont ts, (∀ x, P x → J x m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m :=
  wp_join_grp (fun x m' => m' = m ∧ P x) (fun x _m' ⟨hm', hp⟩ => hm' ▸ hbody x hp)
    (fun J hJ => hentry J (fun x hp => hJ x m ⟨rfl, hp⟩))

private theorem sep_rot12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by
  rw [← sep_assoc]; exact h

private theorem sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m :=
  sep_cast h (by ac_rfl)

private theorem wp_naddr_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs} {in0 cert : List UInt8} {R : Mem 64 → Prop}
    {p0 pC : BitVec 64} (hdag : RawDagFramed true p0 in0 pC cert)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m) (h0 : aIn0.val = p0) (hC : aCert.val = pC)
    (hnid : aNid.val.toNat < rawNodeBound true in0 cert)
    (hk : wp Γ Q X (k (rawNodeAddr p0 pC in0 cert aNid.val.toNat, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_node_addr" (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [h0, hC]
  exact hAddr _ m _ X ⟨true, in0, cert, R, hdag, hnid, hm, hk⟩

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
      by rw [hbase]; simp only [hltH, ↓reduceIte, hpHdr], hctx.1.2.1, by omega, sep_rot12 hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hlitEq]
      at hk
  · have hltH : ¬ nid < (probHdrAt in0).toWire.nNodes.toNat := by rwa [← hpHdr, ← hnP]
    simp only [DagView.litsForNode, hlt, ↓reduceIte] at hidx hk
    rcases cert_litX_eq_u64AtByteOff hctx.2.2.1 hidx with ⟨hbnd, hlitEq⟩
    have hcertFit : pC.toNat + cert.length < 2 ^ 64 := by
      have h1 := hctx.1.2.2; simp only [↓reduceIte] at h1; exact h1.2.1
    refine hRd64 _ m _ X ⟨pC, cert, c.header.layout.litXOff, bytes p0 in0 ⋆ R,
      by rw [hbase]; simp only [hltH, ↓reduceIte, hcHdr],
      hcertFit, by omega, sep_swap12 hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hlitEq]
      at hk

private theorem wp_load_nr_a0_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert) (ha : a.val = rawNodeAddr p0 pC in0 cert nid)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a0) m) :
    wp Γ Q X (.load i32 a k) m := by
  obtain ⟨Rn, hmn⟩ := focus_rawNodeRec hdag hnid (show (cpcBufs true p0 in0 pC cert ⋆ R) m from hm)
  let raw := rawNodeRec in0 cert nid
  change (bytes (rawNodeAddr p0 pC in0 cert nid) raw.toBytes ⋆ Rn) m at hmn
  exact wp_load_bytes_zero rfl (by decide) hmn ha
    (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a0 hk

private theorem wp_load_nr_a1_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert)
    (ha : a.val = rawNodeAddr p0 pC in0 cert nid + 4#64)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).a1) m) :
    wp Γ Q X (.load i32 a k) m := by
  obtain ⟨Rn, hmn⟩ := focus_rawNodeRec hdag hnid (show (cpcBufs true p0 in0 pC cert ⋆ R) m from hm)
  let raw := rawNodeRec in0 cert nid
  change (bytes (rawNodeAddr p0 pC in0 cert nid) raw.toBytes ⋆ Rn) m at hmn
  exact wp_load_bytes_off 4 rfl (by decide) hmn ha
    (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 hk

private theorem wp_load_nr_op_ar_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p0 pC : BitVec 64} {in0 cert : List UInt8} {R : Mem 64 → Prop} {nid : Nat}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hdag : RawDagFramed true p0 in0 pC cert) (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hnid : nid < rawNodeBound true in0 cert)
    (ha : a.val = rawNodeAddr p0 pC in0 cert nid + 8#64)
    (hk : wp Γ Q X (k (rawNodeRec in0 cert nid).op_ar) m) :
    wp Γ Q X (.load i32 a k) m := by
  obtain ⟨Rn, hmn⟩ := focus_rawNodeRec hdag hnid (show (cpcBufs true p0 in0 pC cert ⋆ R) m from hm)
  let raw := rawNodeRec in0 cert nid
  change (bytes (rawNodeAddr p0 pC in0 cert nid) raw.toBytes ⋆ Rn) m at hmn
  exact wp_load_bytes_off 8 rfl (by decide) hmn ha
    (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar hk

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
    · rw [hex] at hvalEq; dsimp only at hvalEq
      split at hvalEq
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hcond
        simp only [Option.some.injEq] at hvalEq
        subst hvalEq
        exact ⟨hsortEq.symm, hcond.2⟩
      · cases hvalEq
  · cases hvalEq

/-! ## 3. `cpc_lin_scale_const_wp` -/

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
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have htidD : tid.toNat < d.nNodes := htL
  unfold Func.wp cpc_lin_scale_const_body
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReadC
  refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, hasLe, hm,
    fun cenc hcencOk => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun hc1B => ?_) (fun _ => ?_)
  · rcases hcencOk (of_decide_eq_true hc1B) with ⟨_, _, hshLt, hcvVal⟩
    have hcvBv := bv64_sub_off52_toInt hshLt
    c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMul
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
  · c0_hstraight
    refine wp_jnz_split' (fun _ => hret0) (fun hasNeB => ?_)
    have hasNe : aS ≠ 0#64 := of_decide_eq_false hasNeB
    obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htidD
    have hbNr := nodeRec_bounds_of_rawDagCtx hctx htidD hnr
    refine wp_naddr_sc hAddr hdag hm rfl rfl (by dsimp only [Arg.val]; rw [hnbEq]; exact htidD) ?_
    refine wp_load_nr_op_ar_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
      (congrArg (_ + ·) rfl) ?_
    c0_hstraight
    refine wp_load_nr_op_ar_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
      (congrArg (_ + ·) rfl) ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => hret0) (fun har4B => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun _ => hret0) (fun hopRB => ?_)
    c0_hstraight
    refine wp_load_nr_a1_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
      (congrArg (_ + ·) rfl) ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => hret0) (fun ha13B => ?_)
    have harLit : nr.ar = .literal := by
      have h1 : ((rawNodeRec in0 cert tid.toNat).op_ar >>> 16) = 4#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at har4B; exact har4B)
      rw [hbNr.2.2.2.2.2.2.2.2.1] at h1
      have h2 := congrArg BitVec.toNat h1
      cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
    have hopR : nr.op = NodeOp.realLit.toUInt16 := by
      have h1 : ((rawNodeRec in0 cert tid.toNat).op_ar &&& 0xFFFF#32) = 0x003E#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopRB; exact hopRB)
      rw [hbNr.2.2.2.2.2.2.2.1] at h1
      exact UInt16.toNat_inj.mp
        (by have := congrArg BitVec.toNat h1; simpa [NodeOp.toUInt16] using this)
    have ha1_3 : nr.a1.toNat = 3 := by
      have h1 : (rawNodeRec in0 cert tid.toNat).a1 = 3#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha13B; exact ha13B)
      rw [hbNr.2.2.2.2.2.1] at h1; exact congrArg BitVec.toNat h1
    have hlitBnd : nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).litsForNode tid.toNat).size :=
      hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harLit
    c0_hstraight
    refine wp_lit_base_sc hLitBase hdag hm ?_
    refine wp_lit_bnd_sc hLitBnd hdag hm ?_
    refine wp_load_nr_a0_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => hret0) (fun _ => ?_)
    have ha0Eq : (rawNodeRec in0 cert tid.toNat).a0 = nr.a0.toBitVec := hbNr.2.2.2.2.1
    have ha0W : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0).toNat = nr.a0.toNat := by
      rw [ha0Eq, bv32_setWidth64_toNat]; rfl
    have ha0Lt32 : nr.a0.toNat < 2 ^ 32 := nr.a0.toBitVec.isLt
    have ha0W1 : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (1 : Val i64)).toNat =
        nr.a0.toNat + 1 := by
      change (BitVec.setWidth 64 _ + 1#64).toNat = _
      rw [BitVec.toNat_add, ha0W, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    have ha0W2 : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (2 : Val i64)).toNat =
        nr.a0.toNat + 2 := by
      change (BitVec.setWidth 64 _ + 2#64).toNat = _
      rw [BitVec.toNat_add, ha0W, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
    c0_hstraight
    refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
      (by dsimp only [Arg.val]; rw [ha0W]; omega) ?_
    c0_hstraight
    refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
      (by dsimp only [Arg.val]; rw [ha0W1]; omega) ?_
    c0_hstraight
    refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
      (by dsimp only [Arg.val]; rw [ha0W2]; omega) ?_
    let lits := d.litsForNode tid.toNat
    let hdrU := lits.getD nr.a0.toNat 0
    let magU := lits.getD (nr.a0.toNat + 1) 0
    let denU := lits.getD (nr.a0.toNat + 2) 0
    have hex3 : extractLitLimbs? lits nr.a0.toNat nr.a1.toNat = some [hdrU, magU, denU] := by
      rw [ha1_3]
      have h0 : nr.a0.toNat < lits.size := by dsimp only [lits, d]; omega
      have h1 : nr.a0.toNat + 1 < lits.size := by dsimp only [lits, d]; omega
      have h2 : nr.a0.toNat + 2 < lits.size := by dsimp only [lits, d]; omega
      simp [extractLitLimbs?, h0, h1, h2, hdrU, magU, denU]
    rcases realLit_isSome_of_rawDagCtx hctx htidD hnr harLit hopR hex3 with ⟨hsortR, qRat, hqDec⟩
    refine wp_join_grp_mem (fun _ => hdrU = 2 ∨ hdrU = 3) (fun _ hhdrU => ?_) (fun _ hJh => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun _ => ?_)
      c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hmagLtB => ?_)
      c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hdenGt1B => ?_)
      c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hscLoB => ?_)
      c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hscHiB => ?_)
      have hmLt : magU.toNat < 0x10000000000000 := by
        dsimp only [Arg.val] at hmagLtB; rw [ha0W1] at hmagLtB
        have h1 : ¬ (0x10000000000000 ≤ magU.toNat) := by
          simpa [BitVec.ule, magU, lits, d, Array.getD_eq_getD_getElem?] using hmagLtB
        omega
      have hdGt1 : 1 < denU.toNat := by
        dsimp only [Arg.val] at hdenGt1B; rw [ha0W2] at hdenGt1B
        have h1 : ¬ (denU.toNat ≤ 1) := by
          simpa [BitVec.ule, denU, lits, d, Array.getD_eq_getD_getElem?] using hdenGt1B
        omega
      have hscLo : -0x10000000000000 < sc.toInt :=
        bv64_not_sle_neg52 (by dsimp [Arg.val] at hscLoB; exact hscLoB)
      have hscHi : sc.toInt < 0x10000000000000 :=
        bv64_not_sle_pos52 (by dsimp [Arg.val] at hscHiB; exact hscHiB)
      have habs := bv64_abs_i64 hscLo hscHi
      refine wp_join_grp_mem (ts := [i64]) (fun (absSc, ()) => absSc.toNat = sc.toInt.natAbs)
        (fun ⟨absSc, ⟨⟩⟩ habsEq => ?_) (fun _ hJabs => ?_)
      · have hdenNe0 : denU.toBitVec ≠ 0#64 := by
          intro hz; have h2 := congrArg BitVec.toNat hz
          change denU.toNat = 0 at h2; omega
        c0_hstraight
        · dsimp only [Arg.val]; rw [ha0W2]; exact hdenNe0
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hmod0B => ?_)
        have hmod0 : sc.toInt.natAbs % denU.toNat = 0 := by
          have h1 : (absSc % denU.toBitVec) = 0#64 := by
            dsimp only [Arg.val] at hmod0B
            have h2 := bne_eq_false_iff_eq.mp hmod0B
            rwa [ha0W2] at h2
          have h2 := congrArg BitVec.toNat h1
          rw [BitVec.toNat_umod, habsEq] at h2; exact h2
        have hqNat : (absSc / denU.toBitVec).toNat = sc.toInt.natAbs / denU.toNat := by
          rw [BitVec.toNat_udiv, habsEq]; rfl
        have hqLt : (absSc / denU.toBitVec).toNat < 0x10000000000000 := by
          rw [hqNat]; have : sc.toInt.natAbs / denU.toNat ≤ sc.toInt.natAbs := Nat.div_le_self _ _
          omega
        c0_hstraight
        · dsimp only [Arg.val]; rw [ha0W2]; exact hdenNe0
        refine wp_join_grp_mem (ts := [i64])
          (fun (qScBv, ()) => sc.toInt = qScBv.toInt * (denU.toNat : Int))
          (fun ⟨qScBv, ⟨⟩⟩ hqScEq => ?_) (fun _ hJqSc => ?_)
        · refine wp_join_grp_mem (ts := [i64])
            (fun (cvBv, ()) => cvBv.toInt =
              if hdrU = 2 then (magU.toNat : Int) else -(magU.toNat : Int))
            (fun ⟨cvBv, ⟨⟩⟩ hcvEq => ?_) (fun _ hJcv => ?_)
          · c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMul
            intro r hrOk; apply hQ r; intro hr1
            rcases hrOk hr1 with ⟨hpLo, hpHi, hpSh, hpMul⟩
            refine ⟨hpLo, hpHi, hpSh, ?_⟩
            simp only [hasNe, ↓reduceIte]
            refine Or.inr ⟨hsortR, fun R _ ival rval hrh => ?_⟩
            rw [hrh.2.1 tid.toNat htidD nr [hdrU, magU, denU] qRat hnr harLit hopR hex3 hqDec,
              limbsToRat?_three_ofFrac_mul (R := R) hhdrU hdGt1 hqDec hqScEq hcvEq, hpMul]
          · c0_hstraight; refine wp_jnz_split' (fun hh2B => ?_) (fun hh3B => ?_)
            · have hh2 : hdrU = 2 := UInt64.eq_of_toBitVec_eq
                (of_decide_eq_true (by dsimp [Arg.val] at hh2B; rw [ha0W] at hh2B; exact hh2B))
              c0_hstraight; apply hJcv; simp only [hh2, ↓reduceIte]
              dsimp only [Arg.val]; rw [ha0W1]; exact (bv64_toInt_of_toNat_lt52 hmLt).1
            · have hhNe2 : hdrU ≠ 2 := fun h2 =>
                (of_decide_eq_false (by dsimp [Arg.val] at hh3B; rw [ha0W] at hh3B; exact hh3B))
                  (congrArg UInt64.toBitVec h2)
              c0_hstraight; apply hJcv; simp only [hhNe2, ↓reduceIte]
              dsimp only [Arg.val]; rw [ha0W1]; exact (bv64_toInt_of_toNat_lt52 hmLt).2
        · c0_hstraight; refine wp_jnz_split' (fun hlt0B => ?_) (fun hge0B => ?_)
          · have hlt0 : sc.toInt < 0 := by simpa [Arg.val, BitVec.slt] using hlt0B
            c0_hstraight; apply hJqSc
            dsimp only [Arg.val]; rw [ha0W2, (bv64_toInt_of_toNat_lt52 hqLt).2, hqNat]
            have hmul : (((sc.toInt.natAbs / denU.toNat : Nat) : Int)) * (denU.toNat : Int) =
                (sc.toInt.natAbs : Int) := by
              rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)]
            have hscAbs : (sc.toInt.natAbs : Int) = -sc.toInt := by omega
            rw [Int.neg_mul, hmul, hscAbs, Int.neg_neg]
          · have hge0 : 0 ≤ sc.toInt := by
              have h1 : ¬ (sc.toInt < 0) := by simpa [Arg.val, BitVec.slt] using hge0B
              omega
            c0_hstraight; apply hJqSc
            dsimp only [Arg.val]; rw [ha0W2, (bv64_toInt_of_toNat_lt52 hqLt).1, hqNat]
            have hmul : (((sc.toInt.natAbs / denU.toNat : Nat) : Int)) * (denU.toNat : Int) =
                (sc.toInt.natAbs : Int) := by
              rw [← Int.natCast_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)]
            have hscAbs : (sc.toInt.natAbs : Int) = sc.toInt := by omega
            rw [hmul, hscAbs]
      · c0_hstraight; refine wp_jnz_split' (fun hlt0B => ?_) (fun hge0B => ?_)
        · have hlt0 : sc.toInt < 0 := by simpa [Arg.val, BitVec.slt] using hlt0B
          c0_hstraight; exact hJabs _ (habs.1 hlt0)
        · have hge0 : 0 ≤ sc.toInt := by
            have h1 : ¬ (sc.toInt < 0) := by simpa [Arg.val, BitVec.slt] using hge0B
            omega
          c0_hstraight; exact hJabs _ (habs.2 hge0)
    · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun heq2B => ?_)
      · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun heq3B => ?_)
        have hh3 : hdrU = 3 := UInt64.eq_of_toBitVec_eq
          (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heq3B; rw [ha0W] at heq3B; exact heq3B))
        c0_hstraight; exact hJh () (Or.inr hh3)
      · have hh2 : hdrU = 2 := UInt64.eq_of_toBitVec_eq
          (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heq2B; rw [ha0W] at heq2B; exact heq2B))
        c0_hstraight; exact hJh () (Or.inl hh2)

/-! ## 4. `cpc_lin_expr_lcm_wp` -/

private abbrev LcmStkInv (nNodes : Nat) (sW : List (BitVec 64)) (sp : Nat) : Prop :=
  ∀ i < sp, (sW.getD (2 * i) 0#64).toNat < nNodes ∧
    1 ≤ (sW.getD (2 * i + 1) 0#64).toNat ∧ (sW.getD (2 * i + 1) 0#64).toNat < 0x04000000

private abbrev LcmMem (p0 pC pW pS : BitVec 64) (in0 cert : List UInt8) (st : CpcState)
    (scrLen : Nat) (sW : List (BitVec 64)) (F : Mem 64 → Prop) : Mem 64 → Prop :=
  let sCp := scrLen / 16
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
    array (t := i64) pS sW ⋆ region (pS + BitVec.ofNat 64 (16 * sCp)) (scrLen - 16 * sCp) ⋆ F

private theorem lcm_carve_stk {pS : BitVec 64} {scrLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : pS.toNat + scrLen < 2 ^ 64) (hm : (region pS scrLen ⋆ R) m) :
    let sCp := scrLen / 16
    ∃ sW : List (BitVec 64), sW.length = 2 * sCp ∧
      (array (t := i64) pS sW ⋆
        region (pS + BitVec.ofNat 64 (16 * sCp)) (scrLen - 16 * sCp) ⋆ R) m := by
  obtain ⟨sW, hlen, hm1⟩ := region_carve_array64_frame (cnt := 2 * (scrLen / 16))
    (by omega) (by omega) hm
  rw [show 8 * (2 * (scrLen / 16)) = 16 * (scrLen / 16) by omega, array64_eq_array] at hm1
  exact ⟨sW, hlen, sep_cast hm1 (by ac_rfl)⟩

private theorem lcm_uncarve_stk {pS : BitVec 64} {scrLen : Nat} {sW : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : pS.toNat + scrLen < 2 ^ 64)
    (hsL : sW.length = 2 * (scrLen / 16))
    (hm : (array (t := i64) pS sW ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ R) m) :
    (region pS scrLen ⋆ R) m := by
  let cap16 := 16 * (scrLen / 16)
  have hmA : (array64 pS sW ⋆ (region (pS + BitVec.ofNat 64 cap16) (scrLen - cap16) ⋆ R)) m := by
    rw [array64_eq_array]; exact sep_rot12 hm
  have hr1 : (region pS cap16 ⋆
      (region (pS + BitVec.ofNat 64 cap16) (scrLen - cap16) ⋆ R)) m :=
    sep_mono (P := array64 pS sW) (P' := region pS cap16) (fun _ h => by
      have h1 := array64_to_region_len hsL (by omega) h
      rwa [show 8 * (2 * (scrLen / 16)) = cap16 by omega] at h1) hmA
  have hr2 : ((region pS cap16 ⋆
      region (pS + BitVec.ofNat 64 cap16) (scrLen - cap16)) ⋆ R) m := by
    rw [sep_assoc]; exact hr1
  rwa [region_merge_of_sum rfl (by omega : cap16 + (scrLen - cap16) = scrLen) (by omega)] at hr2

private theorem wp_ld_u64_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hk : wp Γ Q X (k (xs.getD i 0#64)) m) :
    wp Γ Q X (.load i64 a k) m := by
  refine FC.C0Stepper.wp_load_of Γ Q X i64 a k m (xs[i]'hi)
    (by rw [ha]; exact loadVal_array (t := i64) (by decide) hi hm) ?_
  have hgd : xs.getD i 0#64 = xs[i]'hi := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rwa [← hgd]

private theorem wp_st_u64_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i64) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (8 * i))
    (hcont : ∀ m', (array (t := i64) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem lcm_stk_off_even {pS idx : BitVec 64} (h : 16 * idx.toNat < 2 ^ 64) :
    pS + (idx <<< (OfNat.ofNat 1 : Nat)) * 8#64 =
      pS + BitVec.ofNat 64 (8 * (2 * idx.toNat)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  change ((idx <<< (1 : Nat)) * 8#64).toNat = _
  have hsh : (idx <<< (1 : Nat)).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  rw [BitVec.toNat_mul, hsh, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem lcm_stk_off_odd {pS idx : BitVec 64} (h : 16 * idx.toNat + 8 < 2 ^ 64) :
    pS + ((idx <<< (OfNat.ofNat 1 : Nat)) + 1#64) * 8#64 =
      pS + BitVec.ofNat 64 (8 * (2 * idx.toNat + 1)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  change (((idx <<< (1 : Nat)) + 1#64) * 8#64).toNat = _
  have hsh : (idx <<< (1 : Nat)).toNat = 2 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have h1 : ((idx <<< (1 : Nat)) + 1#64).toNat = 2 * idx.toNat + 1 := by
    rw [BitVec.toNat_add, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, h1, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem nat_mul_pos_lt64 {a b : Nat} (ha1 : 1 ≤ a) (haHi : a < 0x04000000)
    (hb1 : 1 ≤ b) (hbHi : b < 0x04000000) : 1 ≤ a * b ∧ a * b < 2 ^ 64 := by
  have h1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
  have h2 : a * b < 0x04000000 * 0x04000000 := Nat.mul_lt_mul'' haHi hbHi
  exact ⟨h1, by omega⟩

private theorem wp_pool_u32_sc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {p0 pC : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {aSr : Array SmtSort} {aSy : Array (SymKind × FunSig)} {aNd : Array ValidNodeInfo}
    {R : Mem 64 → Prop} {nid : Nat} {aBase aIdx : Arg Val i64}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode p0 pC in0 cert p rom c aSr aSy aNd)
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ R) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      p0 pC in0 cert)
    (hidx : aIdx.val.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid).getD aIdx.val.toNat 0).toBitVec, ()))
      m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _⟩
  have hcertFit : pC.toNat + cert.length < 2 ^ 64 := by
    have h1 := hctx.1.2.2; simp only [↓reduceIte] at h1; exact h1.2.1
  apply wp_call_of_spec; dsimp only [vals]
  by_cases hlt : nid < p.nodes.size
  · have hge : ¬ (probHdrAt in0).toWire.nNodes.toNat ≤ nid := by rw [← hpHdr, ← hnP]; omega
    simp only [DagView.poolForNode, hlt, ↓reduceIte] at hidx hk
    rcases prob_pool_eq_u32AtBytes hctx.2.1 hidx with ⟨hmod, hbnd, hpEq⟩
    refine hRd32 _ m _ X ⟨p0, in0, p.header.layout.poolOff / 4, bytes pC cert ⋆ R,
      by rw [hbase]; unfold rawLocalPoolBase
         rw [decide_eq_false hge, ← hpHdr,
           show 4 * (p.header.layout.poolOff / 4) = p.header.layout.poolOff by omega]; rfl,
      hctx.1.2.1, by omega, sep_rot12 hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hpEq] at hk
  · have hge : (probHdrAt in0).toWire.nNodes.toNat ≤ nid := by rw [← hpHdr, ← hnP]; omega
    simp only [DagView.poolForNode, hlt, ↓reduceIte] at hidx hk
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 hidx with ⟨hmod, hbnd, hpEq⟩
    refine hRd32 _ m _ X ⟨pC, cert, c.header.layout.poolXOff / 4, bytes p0 in0 ⋆ R,
      by rw [hbase]; simp only [rawLocalPoolBase, hge, decide_true, ↓reduceIte, ← hcHdr]
         rw [show 4 * (c.header.layout.poolXOff / 4) = c.header.layout.poolXOff by omega],
      hcertFit, by omega, sep_swap12 hm, ?_⟩
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx, Option.getD_some, hpEq] at hk

private theorem bv64_gcd_ne0 {a b : BitVec 64} (ha1 : 1 ≤ a.toNat) (haHi : a.toNat < 0x04000000) :
    BitVec.ofNat 64 (Nat.gcd a.toNat b.toNat) ≠ 0#64 := by
  have h1 : 0 < Nat.gcd a.toNat b.toNat := Nat.gcd_pos_of_pos_left b.toNat (by omega)
  have h2 : Nat.gcd a.toNat b.toNat ≤ a.toNat := Nat.gcd_le_left b.toNat (by omega)
  intro hz; have h3 := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3
  change Nat.gcd a.toNat b.toNat = 0 at h3; omega

private theorem lcm_stk_push1 {nNodes sp sCp : Nat} {sW : List (BitVec 64)}
    {t0 m0 : BitVec 64} (hsp : sp < sCp) (hsL : sW.length = 2 * sCp)
    (hinv : LcmStkInv nNodes sW sp) (ht0 : t0.toNat < nNodes)
    (hm1 : 1 ≤ m0.toNat) (hmHi : m0.toNat < 0x04000000) :
    LcmStkInv nNodes ((sW.set (2 * sp) t0).set (2 * sp + 1) m0) (sp + 1) := by
  intro i hi
  by_cases his : i < sp
  · have h1 : 2 * sp + 1 ≠ 2 * i := by omega
    have h2 : 2 * sp ≠ 2 * i := by omega
    have h3 : 2 * sp + 1 ≠ 2 * i + 1 := by omega
    have h4 : 2 * sp ≠ 2 * i + 1 := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h1, List.getElem?_set_ne h2,
      List.getElem?_set_ne h3, List.getElem?_set_ne h4]
    simpa [List.getD_eq_getElem?_getD] using hinv i his
  · have hiE : i = sp := by omega
    subst i
    have h1 : 2 * sp + 1 ≠ 2 * sp := by omega
    have h2 : 2 * sp < sW.length := by omega
    have h3 : 2 * sp + 1 < (sW.set (2 * sp) t0).length := by rw [List.length_set]; omega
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
  have h1 := lcm_stk_push1 (sp := sp) (sCp := sCp) (by omega) hsL hinv ht0 hm1 hmHi
  exact lcm_stk_push1 (sp := sp + 1) (sCp := sCp) (by omega)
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
  exact ⟨sep_cast hm (by ac_rfl), sep_cast hm (by ac_rfl), sep_cast hm (by ac_rfl)⟩

private theorem lcm_mem_of_stk {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) pS sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m) :
    LcmMem p0 pC pW pS in0 cert st scrLen sW F m := by
  unfold LcmMem; exact sep_cast hm (by ac_rfl)

private theorem lcm_stk_to_dag {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) pS sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ (bytes pW st.toBytes ⋆ array (t := i64) pS sW ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem lcm_to_st {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m) :
    (bytes pW st.toBytes ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ region pS scrLen ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem lcm_to_reg {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m) :
    (region pS scrLen ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem lcm_from_carved {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) pS sW ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆
      (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)) m) :
    (array (t := i64) pS sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem lcm_stk_to_st {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) pS sW ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m) :
    (bytes pW st.toBytes ⋆ (bytes p0 in0 ⋆ bytes pC cert ⋆ array (t := i64) pS sW ⋆
      region (pS + BitVec.ofNat 64 (16 * (scrLen / 16))) (scrLen - 16 * (scrLen / 16)) ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem lcm_mem_uncarve_out {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8}
    {st : CpcState} {scrLen : Nat} {sW : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : pS.toNat + scrLen < 2 ^ 64) (hsL : sW.length = 2 * (scrLen / 16))
    (hm : LcmMem p0 pC pW pS in0 cert st scrLen sW F m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ F) m := by
  unfold LcmMem at hm
  have hr := lcm_uncarve_stk (R := bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ F)
    (m := m) hfit hsL (sep_cast hm (by ac_rfl))
  exact sep_cast hr (by ac_rfl)

/-! ## 4. `cpc_lin_const_den_wp` -/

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
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have htidD : tid.toNat < d.nNodes := htL
  unfold Func.wp cpc_lin_const_den_body
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hReadC
  refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, R, hctx, htL, by decide, hm, fun _ _ => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by
    c0_hfast_nogrp_nobound; exact hQ 1#64 (Or.inr ⟨by decide, by decide⟩)) (fun _ => ?_)
  obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htidD
  have hbNr := nodeRec_bounds_of_rawDagCtx hctx htidD hnr
  refine wp_naddr_sc hAddr hdag hm rfl rfl (by dsimp only [Arg.val]; rw [hnbEq]; exact htidD) ?_
  refine wp_load_nr_op_ar_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0_hstraight
  refine wp_load_nr_op_ar_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => hret0) (fun har4B => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => hret0) (fun _ => ?_)
  c0_hstraight
  refine wp_load_nr_a1_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => hret0) (fun ha13B => ?_)
  have harLit : nr.ar = .literal := by
    have h1 : ((rawNodeRec in0 cert tid.toNat).op_ar >>> 16) = 4#32 :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at har4B; exact har4B)
    rw [hbNr.2.2.2.2.2.2.2.2.1] at h1
    have h2 := congrArg BitVec.toNat h1
    cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h2 ⊢
  have ha1_3 : nr.a1.toNat = 3 := by
    have h1 : (rawNodeRec in0 cert tid.toNat).a1 = 3#32 :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha13B; exact ha13B)
    rw [hbNr.2.2.2.2.2.1] at h1; exact congrArg BitVec.toNat h1
  have hlitBnd : nr.a0.toNat + nr.a1.toNat ≤ ((⟨p, c⟩ : DagView).litsForNode tid.toNat).size :=
    hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 harLit
  c0_hstraight
  refine wp_lit_base_sc hLitBase hdag hm ?_
  refine wp_lit_bnd_sc hLitBnd hdag hm ?_
  refine wp_load_nr_a0_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => hret0) (fun _ => ?_)
  have ha0Eq : (rawNodeRec in0 cert tid.toNat).a0 = nr.a0.toBitVec := hbNr.2.2.2.2.1
  have ha0W : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0).toNat = nr.a0.toNat := by
    rw [ha0Eq, bv32_setWidth64_toNat]; rfl
  have ha0Lt32 : nr.a0.toNat < 2 ^ 32 := nr.a0.toBitVec.isLt
  have ha0W2 : (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (2 : Val i64)).toNat =
      nr.a0.toNat + 2 := by
    change (BitVec.setWidth 64 _ + 2#64).toNat = _
    rw [BitVec.toNat_add, ha0W, show (2#64 : BitVec 64).toNat = 2 from rfl]; omega
  refine wp_load_nr_a0_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
  c0_hstraight
  refine wp_lit_u64_sc (nid := tid.toNat) hRd64 hctx hm rfl
    (by dsimp only [Arg.val]; rw [ha0W2]; omega) ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => hret0) (fun hdenNzB => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => hret0) (fun hdenLtB => ?_)
  let denBv := (((⟨p, c⟩ : DagView).litsForNode tid.toNat).getD
    (BitVec.setWidth 64 (rawNodeRec in0 cert tid.toNat).a0 + (2 : Val i64)).toNat 0).toBitVec
  have hd1 : 1 ≤ denBv.toNat := by
    have hne : denBv ≠ 0#64 := of_decide_eq_false (by dsimp [Arg.val] at hdenNzB; exact hdenNzB)
    have hnz : denBv.toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
    omega
  have hdHi : denBv.toNat < 0x04000000 := by
    have h1 : ¬ (0x04000000 ≤ denBv.toNat) := by
      simpa [Arg.val, BitVec.ule, denBv, Array.getD_eq_getD_getElem?] using hdenLtB
    omega
  c0_hfast_nogrp_nobound
  exact hQ denBv (Or.inr ⟨hd1, hdHi⟩)

/-! ## 5. `cpc_lin_expr_lcm_wp` -/

private theorem lcm_step_bound {l d : BitVec 64}
    (hl1 : 1 ≤ l.toNat) (hlHi : l.toNat < 0x04000000)
    (hd1 : 1 ≤ d.toNat) (hdHi : d.toNat < 0x04000000)
    (hqHi : (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)).toNat < 0x04000000)
    (hmHi : (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat < 0x04000000) :
    1 ≤ (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat ∧
    (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat < 0x04000000 := by
  refine ⟨?_, hmHi⟩
  have hgPos : 0 < Nat.gcd l.toNat d.toNat := Nat.gcd_pos_of_pos_left d.toNat (by omega)
  have hgLe : Nat.gcd l.toNat d.toNat ≤ d.toNat := Nat.gcd_le_right l.toNat (by omega)
  have hgBv : (BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)).toNat = Nat.gcd l.toNat d.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hqPos : 1 ≤ (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)).toNat := by
    rw [BitVec.toNat_udiv, hgBv]; exact Nat.div_pos hgLe hgPos
  have hm := nat_mul_pos_lt64 hl1 hlHi hqPos hqHi
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hm.2]; exact hm.1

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
  subst mlV; (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun _ => hk mvBv vBv hmv01)
  have hvLt : vBv.toNat < nvBv.toNat := by simpa [Arg.val, BitVec.ult] using hvLtB
  have hv1 : (1#64 + vBv).toNat = 1 + vBv.toNat := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hvmOff : (((1 : Val i64) + vBv) <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * (1 + vBv.toNat) := by
    change ((1#64 + vBv) <<< (2 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, hv1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_join_grp (fun (mv1, v1, ()) m1 => m1 = m ∧ (mv1 = 0#32 ∨ mv1 = 1#32) ∧
      v1.toNat ≤ nvBv.toNat ∧ vBv.toNat < v1.toNat)
    (fun ⟨mv1, v1, ⟨⟩⟩ m1 ⟨hm1, hmv1, hv1Le, hvInc⟩ => by
      subst m1; c0_hfast_nogrp_nobound
      exact ihV (mv1, v1, ()) m (by dsimp only; omega) ⟨rfl, hmv1, hv1Le⟩)
    (fun _ hJv1 => by
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAux32
      refine ⟨pC, cert, auxOff + vmO, R, hvmPtr, hcertFit, by rw [hvmOff]; omega, hmCert, ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by
        c0_hfast_nogrp_nobound
        exact hJv1 (1#32, nvBv, ()) m ⟨rfl, Or.inr rfl, Nat.le_refl _, hvLt⟩)
        (fun _ => by
          have hvInc : (vBv + (1 : Val i64)).toNat = vBv.toNat + 1 := by
            change (vBv + 1#64).toNat = _
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          c0_hfast_nogrp_nobound
          exact hJv1 (mvBv, vBv + (1 : Val i64), ()) m
            ⟨rfl, hmv01, by rw [hvInc]; omega, by rw [hvInc]; omega⟩))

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
      exact hJk (sp1Bv, 0#32, ()) ml ⟨Nat.zero_le _, by change sp1Bv.toNat = sp1Bv.toNat + 0; omega,
        sW, hsL, hmL, hstk1⟩)
    (fun _ ⟨spC, kC, ⟨⟩⟩ mlK ⟨hkLe, hspCEq, stkC, hsCL, hmK, hstkCK⟩ ihK => ?_)
  (try dsimp only [Blocks.get])
  obtain ⟨hmStkK, hmDagK, _⟩ := lcm_mem_views hmK
  c0_hstraight
  refine wp_load_nr_a1_sc hdag hmDagK (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
    (congrArg (_ + ·) rfl) ?_
  c0_hstraight
  refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by
    c0_hfast_nogrp_nobound
    exact hJout spC mlK (by omega) ⟨stkC, hsCL, hmK, hstkCK⟩)
  have hkLt : kC.toNat < nr.a1.toNat := by
    have h1 : kC.toNat < (rawNodeRec in0 cert tid32.toNat).a1.toNat := by
      simpa [Arg.val, BitVec.ult] using hkLtB
    rw [ha1Eq, UInt32.toNat_toBitVec] at h1; exact h1
  c0_hstraight
  refine wp_load_nr_a0_sc hdag hmDagK (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt) rfl ?_
  have ha0kEq : (BitVec.setWidth 64 (rawNodeRec in0 cert tid32.toNat).a0 +
      BitVec.setWidth 64 kC).toNat = nr.a0.toNat + kC.toNat := by
    have := nr.a0.toNat_lt; have := kC.isLt
    rw [BitVec.toNat_add, ha0Eq, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
      UInt32.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
  have hidxLt : nr.a0.toNat + kC.toNat < (d.poolForNode tid32.toNat).size := by
    dsimp only [d]; omega
  c0_hstraight
  refine wp_pool_u32_sc (nid := tid32.toNat) hRd32 hctx hmDagK hpbase
    (by dsimp only [Arg.val]; rw [ha0kEq]; exact hidxLt) ?_
  have hckEq : (d.poolForNode tid32.toNat).getD
      (BitVec.setWidth 64 (rawNodeRec in0 cert tid32.toNat).a0 + BitVec.setWidth 64 kC).toNat 0 =
      (d.poolForNode tid32.toNat)[nr.a0.toNat + kC.toNat]'hidxLt := by
    rw [ha0kEq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidxLt]; rfl
  have hckLt : ((d.poolForNode tid32.toNat)[nr.a0.toNat + kC.toNat]'hidxLt).toNat < d.nNodes :=
    Nat.lt_trans (hpoolCh kC.toNat hkLt hidxLt) htid32Lt
  c0_hstraight
  refine wp_st_u64_sc pS (2 * spC.toNat) (by omega) hmStkK
    (by dsimp [Arg.val]; exact lcm_stk_off_even (by omega)) fun mK1 hmK1 => ?_
  dsimp only [Arg.val] at hmK1; c0_hstraight
  refine wp_st_u64_sc pS (2 * spC.toNat + 1) (by rw [List.length_set]; omega) hmK1
    (by dsimp [Arg.val]; exact lcm_stk_off_odd (by omega)) fun mK2 hmK2 => ?_
  dsimp only [Arg.val] at hmK2; c0_hfast_nogrp_nobound
  have hspCN : (spC + (1 : Val i64)).toNat = spC.toNat + 1 := by
    change (spC + 1#64).toNat = _
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hkCN : (kC + (1 : Val i32)).toNat = kC.toNat + 1 := by
    have := nr.a1.toNat_lt; change (kC + 1#32).toNat = _
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ihK (spC + (1 : Val i64), kC + (1 : Val i32), ()) mK2 (by dsimp only; rw [hkCN]; omega)
    ⟨by rw [hkCN]; omega, by rw [hspCN, hkCN]; omega, _,
     by rw [List.length_set, List.length_set, hsCL], lcm_mem_of_stk hmK2, ?_⟩
  rw [hspCN]
  exact lcm_stk_push1 (sp := spC.toNat) (by omega) hsCL hstkCK
    (by rw [bv32_setWidth64_toNat, UInt32.toNat_toBitVec, hckEq]; exact hckLt) hmden1 hmdenHi

private theorem lcm_arity_of_shr16 {op_ar : BitVec 32} {ar : ArityCode} {k : BitVec 32}
    (harEq : (op_ar >>> 16) = BitVec.ofNat 32 ar.toUInt16.toNat)
    (hk : ((op_ar >>> 16) == k) = true) : ar.toUInt16.toNat = k.toNat := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true hk)
  rw [harEq, BitVec.toNat_ofNat] at h1
  have hlt : ar.toUInt16.toNat < 2 ^ 32 := Nat.lt_trans ar.toUInt16.toNat_lt (by decide)
  rwa [Nat.mod_eq_of_lt hlt] at h1

private theorem lcm_op_of_and16 {op_ar : BitVec 32} {op : UInt16} {k : BitVec 32}
    (hopEq : (op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 op.toNat)
    (hk : ((op_ar &&& 0xFFFF#32) == k) = true) : op.toNat = k.toNat := by
  have h1 := congrArg BitVec.toNat (of_decide_eq_true hk)
  rw [hopEq, BitVec.toNat_ofNat] at h1
  have hlt : op.toNat < 2 ^ 32 := Nat.lt_trans op.toNat_lt (by decide)
  rwa [Nat.mod_eq_of_lt hlt] at h1

private theorem lcm_op_eq {op_ar : BitVec 32} {op op' : UInt16}
    (hopEq : (op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 op.toNat) (k : BitVec 32)
    (hk : ((op_ar &&& 0xFFFF#32) == k) = true) (hko : k.toNat = op'.toNat) : op = op' :=
  UInt16.toNat_inj.mp ((lcm_op_of_and16 hopEq hk).trans hko)

private theorem lcm_ne_dt_of_and16 {op_ar : BitVec 32} {op : UInt16} {k : BitVec 32}
    (hopEq : (op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 op.toNat)
    (hk : ((op_ar &&& 0xFFFF#32) == k) = true)
    (hne : k.toNat ≠ NodeOp.dtTester.toUInt16.toNat) : op ≠ NodeOp.dtTester.toUInt16 := by
  intro hdt; exact hne ((lcm_op_of_and16 hopEq hk).symm.trans (by rw [hdt]))

private theorem lcm_step_of_ule {l d : BitVec 64}
    (hl1 : 1 ≤ l.toNat) (hlHi : l.toNat < 0x04000000)
    (hd1 : 1 ≤ d.toNat) (hdHi : d.toNat < 0x04000000)
    (hqB : BitVec.ule 0x04000000#64 (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat)) = false)
    (hmB : BitVec.ule 0x04000000#64
      (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))) = false) :
    1 ≤ (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat ∧
    (l * (d / BitVec.ofNat 64 (Nat.gcd l.toNat d.toNat))).toNat < 0x04000000 := by
  rw [BitVec.ule, decide_eq_false_iff_not] at hqB hmB
  change ¬ 0x04000000 ≤ _ at hqB hmB
  exact lcm_step_bound hl1 hlHi hd1 hdHi (by omega) (by omega)

private theorem lcm_nodes_lt32 {p0 pC : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c : Cert}
    (hdag : RawDagFramed true p0 in0 pC cert) (hpHdr : p.header = (probHdrAt in0).toWire)
    (hcHdr : c.header = (certHdrAt cert).toWire) (hnP : p.nodes.size = p.header.nNodes.toNat)
    (hnC : c.nodesX.size = c.header.nNodesX.toNat) : (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 := by
  have h2 := hdag.2.2; simp only [↓reduceIte] at h2
  have h3 := h2.2.2.2.2
  dsimp only [DagView.nNodes]; rw [← hpHdr, ← hcHdr] at h3; rw [hnP, hnC]
  have hnone : noneId.toNat < 2 ^ 32 := by decide
  omega

private theorem lcm_sp1_add_eq {spBv : BitVec 64} {k : Nat}
    (hsp1N : (spBv - 1#64).toNat = spBv.toNat - 1)
    (hk : spBv.toNat - 1 + k < 2 ^ 64) :
    ((spBv - 1#64) + BitVec.ofNat 64 k).toNat = spBv.toNat - 1 + k := by
  rw [BitVec.toNat_add, hsp1N, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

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
  let d : DagView := ⟨p, c⟩; let nVars := nvBv.toNat
  let auxOff := c.header.layout.auxOff; let sCp := scrLen / 16
  have hscrFit : pS.toNat + scrLen < 2 ^ 64 := by rw [hscrEnd]; exact hwFit
  have hret0_init : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm
  have hdag : RawDagFramed true p0 in0 pC cert := hctx.1
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _⟩
  have hcertFit : pC.toNat + cert.length < 2 ^ 64 := by
    have h1 := hdag.2.2; simp only [↓reduceIte] at h1; exact h1.2.1
  have hnbEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have hstIn0 : st.in0_ptr = p0 := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = pC := by rw [hstEq]; rfl
  have hstWlen : st.work_len = workLen := by rw [hstEq]; rfl
  have hmSt := lcm_to_st hm
  unfold Func.wp cpc_lin_expr_lcm_body
  refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0_hstraight
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_work_len ?_
  c0_hstraight; rw [hstIn0, hstCert, hstWlen]
  refine wp_jnz_split' (fun _ => hret0_init) (fun _ => ?_); c0_hstraight
  refine wp_jnz_split' (fun _ => hret0_init) (fun hcapGe4B => ?_)
  have hweEq : (pW + workLen - pS).toNat = scrLen := by
    have h1 : (pW + workLen).toNat = pW.toNat + workLen.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hwFit]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; omega), h1]; omega
  have hcapEq : ((pW + workLen - pS) >>> (OfNat.ofNat 4 : Nat)).toNat = sCp := by
    rw [BitVec.toNat_ushiftRight, hweEq, Nat.shiftRight_eq_div_pow]
  have hcapGe4 : 4 ≤ sCp := by
    have h1 : ¬ (((pW + workLen - pS) >>> (OfNat.ofNat 4 : Nat)).toNat < 4) := by
      simpa [Arg.val, BitVec.ult] using hcapGe4B
    rw [hcapEq] at h1; omega
  obtain ⟨stkWs0, hs0L, hmCarved⟩ := lcm_carve_stk (m := m) hscrFit (lcm_to_reg hm)
  have hret0_mem : ∀ {sW : List (BitVec 64)} {mS : Mem 64}, sW.length = 2 * sCp →
      LcmMem p0 pC pW pS in0 cert st scrLen sW F mS → Q (0#64, ()) mS :=
    fun hsL hmS => hQ 0#64 _ (Or.inl rfl) (lcm_mem_uncarve_out hscrFit hsL hmS)
  have hmStk0 := lcm_from_carved hmCarved
  c0_hstraight
  refine wp_st_u64_sc pS 0 (by omega) hmStk0 (by dsimp [Arg.val]; simp) fun m1 hmStk1 => ?_
  dsimp only [Arg.val] at hmStk1; c0_hstraight
  refine wp_st_u64_sc pS 1 (by rw [List.length_set]; omega) hmStk1 (by dsimp [Arg.val]; rfl)
    fun m2 hmStk2 => ?_
  dsimp only [Arg.val] at hmStk2
  have hmSt2 := lcm_stk_to_st hmStk2
  refine wp_load_state_u32 108 hmSt2 (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes ?_
  c0_hstraight
  let LcmLoopInv (stL : Tup Val [i64, i64, i64]) (ml : Mem 64) : Prop :=
    let (spBv, lcmBv, _budBv, ()) := stL
    spBv.toNat ≤ sCp ∧ 1 ≤ lcmBv.toNat ∧ lcmBv.toNat < 0x04000000 ∧
    ∃ sW : List (BitVec 64), sW.length = 2 * sCp ∧
      LcmMem p0 pC pW pS in0 cert st scrLen sW F ml ∧ LcmStkInv d.nNodes sW spBv.toNat
  refine wp_loop_inv (ts := [i64, i64, i64]) LcmLoopInv (fun (_, _, budBv, ()) _ => budBv.toNat)
    (fun _ hJ0 => by
      c0_hfast_nogrp_nobound
      refine hJ0 (1#64, 1#64, _, ()) m2 ⟨by change 1 ≤ sCp; omega, by decide, by decide,
        (stkWs0.set 0 (BitVec.setWidth 64 rT)).set 1 1#64, by simp [hs0L, sCp],
        lcm_mem_of_stk hmStk2, fun i hi => ?_⟩
      have hi0 : i = 0 := by change i < 1 at hi; omega
      subst hi0
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (by decide), List.getElem?_set_self (by rw [hs0L]; omega),
        List.getElem?_set_self (by rw [List.length_set, hs0L]; omega)]
      simp only [Option.getD_some, bv32_setWidth64_toNat]
      exact ⟨hrootLt, by decide, by decide⟩)
    (fun _ ⟨spBv, lcmBv, budBv, ⟨⟩⟩ ml ⟨hspLe, hlcm1, hlcmHi, sW, hsL, hmL, hstkInv⟩ ihL => ?_)
  (try dsimp only [Blocks.get]); c0_hstraight
  have hret0_L : Q (0#64, ()) ml := hret0_mem hsL hmL
  have hexit_L : wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun r => .ret (Arg.var r.1, ()))
      .nil) (fun Jr => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var spBv, Arg.imm 0, ()))
      fun c0 => .jnz (Arg.var c0.1) (.jump Jr.1 (Arg.var lcmBv, ())) (.jump Jr.1 (Arg.imm 0, ()))))
      ml := by
    refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
      (fun r m' => m' = ml ∧ (r = 0#64 ∨ (1 ≤ r.toNat ∧ r.toNat < 0x04000000)))
      (fun _ r m' ⟨hm', hr⟩ => by
        subst m'; c0_hfast_nogrp_nobound
        exact hQ r ml hr (lcm_mem_uncarve_out hscrFit hsL hmL))
      (fun _ hJr => by
        c0_hstraight; refine wp_jnz_split'
          (fun _ => by c0_hfast_nogrp_nobound; exact hJr lcmBv ml ⟨rfl, Or.inr ⟨hlcm1, hlcmHi⟩⟩)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJr 0#64 ml ⟨rfl, Or.inl rfl⟩))
  refine wp_join_grp_mem (fun _ => True) (fun _ _ => hexit_L) (fun _ hJex => ?_)
  refine wp_jnz_split' (fun hspPosB => ?_)
    (fun _ => by c0_hfast_nogrp_nobound; exact hJex () trivial)
  c0_hstraight
  refine wp_jnz_split' (fun hbudPosB => ?_)
    (fun _ => by c0_hfast_nogrp_nobound; exact hJex () trivial)
  have hspPos : 0 < spBv.toNat := by
    simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hspPosB
  have hbudPos : 0 < budBv.toNat := by
    simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hbudPosB
  have hsp1N : (spBv - 1#64).toNat = spBv.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ spBv.toNat; omega)]; rfl
  have hbud1N : (budBv - 1#64).toNat = budBv.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ budBv.toNat; omega)]; rfl
  have hpopInv := hstkInv (spBv.toNat - 1) (by omega)
  obtain ⟨hmStkL, hmDagL, hmCertL⟩ := lcm_mem_views hmL
  c0_hstraight
  refine wp_ld_u64_sc pS (2 * (spBv.toNat - 1)) (by omega) hmStkL
    (by dsimp [Arg.val]; rw [lcm_stk_off_even (by rw [hsp1N]; omega), hsp1N]) ?_; c0_hstraight
  refine wp_ld_u64_sc pS (2 * (spBv.toNat - 1) + 1) (by omega) hmStkL
    (by dsimp [Arg.val]; rw [lcm_stk_off_odd (by rw [hsp1N]; omega), hsp1N]) ?_
  let tid64 := sW.getD (2 * (spBv.toNat - 1)) 0#64
  let mden := sW.getD (2 * (spBv.toNat - 1) + 1) 0#64
  have htid32Lt : (BitVec.setWidth 32 tid64).toNat < d.nNodes := by
    have h1 : d.nNodes < 2 ^ 32 := lcm_nodes_lt32 hdag hpHdr hcHdr hnP hnC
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
      c0_hfast_nogrp_nobound
      exact ihL (spN, lcmN, budBv - 1#64, ()) mN (by dsimp only; rw [hbud1N]; omega) hN)
    (fun _ hJcont => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => ?_) (fun _ => ?_)
  · (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
    dsimp only [cpcGcd64Spec]; c0_hstraight
    · exact bv64_gcd_ne0 hlcm1 hlcmHi
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0_L) (fun hqLtB => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0_L) (fun hmLtB => ?_)
    have hlb := lcm_step_of_ule hlcm1 hlcmHi hmden1 hmdenHi
      (by simpa [Arg.val, mden, List.getD_eq_getElem?_getD] using hqLtB)
      (by simpa [Arg.val, mden, List.getD_eq_getElem?_getD] using hmLtB)
    c0_hfast_nogrp_nobound
    exact hJcont (spBv - 1#64, _, ()) ml ⟨by dsimp only; rw [hsp1N]; omega, hlb.1, hlb.2, sW, hsL,
      hmL, fun i hi => hstkInv i (by dsimp only at hi; rw [hsp1N] at hi; omega)⟩
  · let tid32 : BitVec 32 := BitVec.setWidth 32 tid64
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hConstDen
    refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, _, hctx, htid32Lt, hmDagL,
      fun cden0 hcden0 => ?_⟩
    c0_hstraight
    refine wp_join_grp LcmCont
      (fun stN mN hN => by c0_hfast_nogrp_nobound; exact hJcont stN mN hN) (fun _ hJcont => ?_)
    refine wp_jnz_split' (fun hc0NzB => ?_) (fun _ => ?_)
    · have hc0Ne0 : cden0 ≠ 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hc0NzB; exact hc0NzB)
      rcases hcden0.resolve_left hc0Ne0 with ⟨hc0_1, hc0_Hi⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0_L) (fun hmdLtB => ?_)
      have hmdHi : (mden * cden0).toNat < 0x04000000 := by
        have h1 : ¬ (0x04000000 ≤ (mden * cden0).toNat) := by
          simpa [Arg.val, BitVec.ule, mden, List.getD_eq_getElem?_getD] using hmdLtB
        omega
      have hmd1 : 1 ≤ (mden * cden0).toNat := by
        have hm := nat_mul_pos_lt64 hmden1 hmdenHi hc0_1 hc0_Hi
        rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hm.2]; exact hm.1
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
      dsimp only [cpcGcd64Spec]; c0_hstraight
      · exact bv64_gcd_ne0 hlcm1 hlcmHi
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0_L) (fun hqLtB => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0_L) (fun hmLtB => ?_)
      have hlb := lcm_step_of_ule hlcm1 hlcmHi hmd1 hmdHi
        (by simpa [Arg.val, mden, List.getD_eq_getElem?_getD] using hqLtB)
        (by simpa [Arg.val, mden, List.getD_eq_getElem?_getD] using hmLtB)
      c0_hfast_nogrp_nobound
      exact hJcont (spBv - 1#64, _, ()) ml ⟨by dsimp only; rw [hsp1N]; omega, hlb.1, hlb.2, sW, hsL,
        hmL, fun i hi => hstkInv i (by dsimp only at hi; rw [hsp1N] at hi; omega)⟩
    · obtain ⟨nr, hnr⟩ := dagView_nodeRec?_of_lt htid32Lt
      have hbNr := nodeRec_bounds_of_rawDagCtx hctx htid32Lt hnr
      have ha0Eq : (rawNodeRec in0 cert tid32.toNat).a0 = nr.a0.toBitVec := hbNr.2.2.2.2.1
      have ha1Eq : (rawNodeRec in0 cert tid32.toNat).a1 = nr.a1.toBitVec := hbNr.2.2.2.2.2.1
      have hopEq : ((rawNodeRec in0 cert tid32.toNat).op_ar &&& 0xFFFF#32) =
          BitVec.ofNat 32 nr.op.toNat := hbNr.2.2.2.2.2.2.2.1
      have harEq : ((rawNodeRec in0 cert tid32.toNat).op_ar >>> 16) =
          BitVec.ofNat 32 nr.ar.toUInt16.toNat := hbNr.2.2.2.2.2.2.2.2.1
      refine wp_naddr_sc hAddr hdag hmDagL rfl rfl
        (by dsimp [Arg.val]; rw [hnbEq]; exact htid32Lt) ?_
      refine wp_load_nr_op_ar_sc hdag hmDagL (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
        (congrArg (_ + ·) rfl) ?_; c0_hstraight
      refine wp_load_nr_op_ar_sc hdag hmDagL (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
        (congrArg (_ + ·) rfl) ?_; c0_hstraight
      let LcmSpCont (spN : Tup Val [i64]) (mN : Mem 64) : Prop := LcmCont (spN.1, lcmBv, ()) mN
      refine wp_join_grp LcmSpCont
        (fun spN mN hN => by c0_hfast_nogrp_nobound; exact hJcont (spN.1, lcmBv, ()) mN hN)
        (fun _ hJ1 => ?_)
      refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJe1 => ?_)
      · refine wp_join_grp LcmSpCont
          (fun spN mN hN => by c0_hfast_nogrp_nobound; exact hJ1 spN mN hN) (fun _ hJ2 => ?_)
        refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJe2 => ?_)
        · refine wp_join_grp LcmSpCont
            (fun spN mN hN => by c0_hfast_nogrp_nobound; exact hJ2 spN mN hN) (fun _ hJ3 => ?_)
          refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJe3 => ?_)
          · c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => hret0_L)
            have har2 : nr.ar = .inline2 := by
              have h := lcm_arity_of_shr16 harEq (by dsimp [Arg.val] at har2B; exact har2B)
              cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h ⊢
            refine wp_join_grp_mem (fun _ => nr.op = NodeOp.realMul.toUInt16 ∨
                nr.op = NodeOp.intMul.toUInt16)
              (fun _ hopMul => ?_) (fun _ hJopM => ?_)
            · c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun _ => ?_)
              have hchLt : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
                rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
                · rcases hopMul with ho | ho <;> rw [ho] at hdt <;> exact absurd hdt (by decide)
                · exact ⟨Nat.lt_trans h0 htid32Lt, Nat.lt_trans h1 htid32Lt⟩
              refine wp_load_nr_a0_sc hdag hmDagL (nid := tid32.toNat)
                (by rw [hnbEq]; exact htid32Lt) rfl ?_
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hConstDen
              refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, _, hctx,
                by rw [ha0Eq]; exact hchLt.1, hmDagL, fun cden0 hcden0 => ?_⟩; c0_hstraight
              refine wp_load_nr_a1_sc hdag hmDagL (nid := tid32.toNat)
                (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_; c0_hstraight
              refine wp_join_grp_mem (ts := [i64, i32])
                (fun (cdenBv, xBv, ()) => xBv.toNat < d.nNodes ∧
                  1 ≤ cdenBv.toNat ∧ cdenBv.toNat < 0x04000000)
                (fun ⟨cdenBv, xBv, ⟨⟩⟩ ⟨hxLt, hcd1, hcdHi⟩ => ?_) (fun _ hJmul => ?_)
              · c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hmcLtB => ?_)
                have hmcHi : (mden * cdenBv).toNat < 0x04000000 := by
                  have h1 : ¬ (0x04000000 ≤ (mden * cdenBv).toNat) := by
                    simpa [Arg.val, BitVec.ule, mden, List.getD_eq_getElem?_getD] using hmcLtB
                  omega
                have hmc1 : 1 ≤ (mden * cdenBv).toNat := by
                  have hm := nat_mul_pos_lt64 hmden1 hmdenHi hcd1 hcdHi
                  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hm.2]; exact hm.1
                c0_hstraight
                refine wp_st_u64_sc pS (2 * (spBv.toNat - 1)) (by omega) hmStkL
                  (by dsimp [Arg.val]; rw [lcm_stk_off_even (by rw [hsp1N]; omega), hsp1N])
                  fun m1 hm1 => ?_
                dsimp only [Arg.val] at hm1; c0_hstraight
                refine wp_st_u64_sc pS (2 * (spBv.toNat - 1) + 1) (by rw [List.length_set]; omega)
                  hm1 (by dsimp [Arg.val]; rw [lcm_stk_off_odd (by rw [hsp1N]; omega), hsp1N])
                  fun m2 hm2 => ?_
                dsimp only [Arg.val] at hm2; c0_hfast_nogrp_nobound
                have hspBack := lcm_sp1_add_eq (k := 1) hsp1N (by omega)
                refine hJ3 ((spBv - 1#64) + 1#64, ()) m2
                  ⟨by dsimp only; rw [hspBack]; omega, hlcm1, hlcmHi, _,
                   by rw [List.length_set, List.length_set]; exact hsL, lcm_mem_of_stk hm2, ?_⟩
                dsimp only; rw [hspBack]
                exact lcm_stk_push1 (sp := spBv.toNat - 1) (by omega) hsL
                  (fun i hi => hstkInv i (by omega))
                  (by rw [bv32_setWidth64_toNat]; exact hxLt) hmc1 hmcHi
              · refine wp_jnz_split' (fun _ => ?_) (fun hcd0NzB => ?_)
                · refine wp_load_nr_a1_sc hdag hmDagL (nid := tid32.toNat)
                    (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hConstDen
                  refine ⟨wfMode, in0, cert, p, rom, c, aSr, aSy, aNd, _, hctx,
                    by rw [ha1Eq]; exact hchLt.2, hmDagL, fun cden1 hcden1 => ?_⟩
                  c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hcd1NzB => ?_)
                  rcases hcden1.resolve_left
                    (of_decide_eq_false (by dsimp [Arg.val] at hcd1NzB; exact hcd1NzB)) with
                    ⟨hc1_1, hc1_Hi⟩
                  refine wp_load_nr_a0_sc hdag hmDagL (nid := tid32.toNat)
                    (by rw [hnbEq]; exact htid32Lt) rfl ?_; c0_hfast_nogrp_nobound
                  exact hJmul (cden1, _, ()) ⟨by rw [ha0Eq]; exact hchLt.1, hc1_1, hc1_Hi⟩
                · rcases hcden0.resolve_left
                    (of_decide_eq_false (by dsimp [Arg.val] at hcd0NzB; exact hcd0NzB)) with
                    ⟨hc0_1, hc0_Hi⟩
                  c0_hfast_nogrp_nobound
                  exact hJmul (cden0, _, ()) ⟨by rw [ha1Eq]; exact hchLt.2, hc0_1, hc0_Hi⟩
            · c0_hstraight
              refine wp_jnz_split' (fun hoRB => ?_) (fun _ => ?_)
              · c0_hfast_nogrp_nobound
                exact hJopM () (Or.inl (lcm_op_eq hopEq 0x0037#32
                  (by dsimp [Arg.val] at hoRB; exact hoRB) (by decide)))
              · c0_hstraight; refine wp_jnz_split' (fun hoIB => ?_) (fun _ => hret0_L)
                c0_hfast_nogrp_nobound
                exact hJopM () (Or.inr (lcm_op_eq hopEq 0x0024#32
                  (by dsimp [Arg.val] at hoIB; exact hoIB) (by decide)))
          · c0_hstraight
            refine wp_jnz_split' (fun har3B => ?_)
              (fun _ => by c0_hfast_nogrp_nobound; exact hJe3 () trivial)
            have har3 : nr.ar = .pooled := by
              have h := lcm_arity_of_shr16 harEq (by dsimp [Arg.val] at har3B; exact har3B)
              cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h ⊢
            refine wp_join_grp_mem (fun _ => nr.op = NodeOp.realAdd.toUInt16 ∨
                nr.op = NodeOp.intAdd.toUInt16)
              (fun _ hopP => ?_) (fun _ hJopP => ?_)
            · c0_hstraight
              refine wp_load_nr_a1_sc hdag hmDagL (nid := tid32.toNat)
                (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_; c0_hstraight
              refine wp_jnz_split' (fun _ => hret0_L) (fun hspPB => ?_)
              have hspPLe : (spBv - 1#64).toNat + nr.a1.toNat ≤ sCp := by
                have h1 : ¬ (sCp < ((spBv - 1#64) +
                    BitVec.setWidth 64 (rawNodeRec in0 cert tid32.toNat).a1).toNat) := by
                  simpa [Arg.val, BitVec.ult, hcapEq] using hspPB
                have hadd : ((spBv - 1#64) +
                    BitVec.setWidth 64 (rawNodeRec in0 cert tid32.toNat).a1).toNat =
                    (spBv - 1#64).toNat + nr.a1.toNat := by
                  have ha1Lt32 := nr.a1.toNat_lt
                  have hsp1Lt64 : (spBv - 1#64).toNat < 2 ^ 60 := by
                    dsimp only [sCp] at hspLe; rw [hsp1N]; omega
                  rw [BitVec.toNat_add, ha1Eq, bv32_setWidth64_toNat,
                    UInt32.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
                rw [hadd] at h1; omega
              rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 har3 with ⟨hpoolFit, hpoolCases⟩
              change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tid32.toNat).size at hpoolFit
              have hpoolCh : ∀ j < nr.a1.toNat,
                  ∀ h : nr.a0.toNat + j < (d.poolForNode tid32.toNat).size,
                  ((d.poolForNode tid32.toNat)[nr.a0.toNat + j]'h).toNat < tid32.toNat := by
                rcases hpoolCases with ⟨hdt, _⟩ | ⟨_, _, hall⟩
                · rcases hopP with ho | ho <;> rw [ho] at hdt <;> exact absurd hdt (by decide)
                · exact hall
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
              refine ⟨in0, cert, _, hdag, hmDagL, ?_⟩
              exact wp_lcm_ploop hRd32 hctx htid32Lt hnbEq hscrFit ha0Eq ha1Eq rfl hpoolFit
                hpoolCh hspPLe hsL hmL
                (fun i hi => hstkInv i (by change i < (spBv - 1#64).toNat at hi; omega))
                hmden1 hmdenHi
                (fun spC mK hspCLe hstk => hJ3 (spC, ()) mK ⟨hspCLe, hlcm1, hlcmHi, hstk⟩)
            · c0_hstraight; refine wp_jnz_split' (fun hoRB => ?_) (fun _ => ?_)
              · c0_hfast_nogrp_nobound
                exact hJopP () (Or.inl (lcm_op_eq hopEq 0x0035#32
                  (by dsimp [Arg.val] at hoRB; exact hoRB) (by decide)))
              · c0_hstraight; refine wp_jnz_split' (fun hoIB => ?_)
                  (fun _ => by c0_hfast_nogrp_nobound; exact hJe3 () trivial)
                c0_hfast_nogrp_nobound
                exact hJopP () (Or.inr (lcm_op_eq hopEq 0x0022#32
                  (by dsimp [Arg.val] at hoIB; exact hoIB) (by decide)))
        · c0_hstraight
          refine wp_jnz_split' (fun har2B => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJe2 () trivial)
          have har2 : nr.ar = .inline2 := by
            have h := lcm_arity_of_shr16 harEq (by dsimp [Arg.val] at har2B; exact har2B)
            cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h ⊢
          refine wp_join_grp_mem (fun _ => nr.op ≠ NodeOp.dtTester.toUInt16)
            (fun _ hneDt => ?_) (fun _ hJop2 => ?_)
          · c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun hsp2B => ?_)
            have hsp1p1 := lcm_sp1_add_eq (k := 1) hsp1N (by omega)
            have hsp1p2 := lcm_sp1_add_eq (k := 2) hsp1N (by omega)
            have hsp2Le : (spBv.toNat - 1) + 2 ≤ sCp := by
              have h1 : ¬ (sCp < ((spBv - (1 : Val i64)) + (2 : Val i64)).toNat) := by
                simpa [Arg.val, BitVec.ult, hcapEq] using hsp2B
              change ¬ (sCp < ((spBv - 1#64) + 2#64).toNat) at h1; rw [hsp1p2] at h1; omega
            have hchLt : nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes := by
              rcases hbNr.2.2.2.2.2.2.2.2.2.2.2.2.1 har2 with ⟨hdt, _⟩ | ⟨_, h0, h1⟩
              · exact absurd hdt hneDt
              · exact ⟨Nat.lt_trans h0 htid32Lt, Nat.lt_trans h1 htid32Lt⟩
            c0_hstraight
            refine wp_load_nr_a0_sc hdag hmDagL (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
              rfl ?_; c0_hstraight
            refine wp_st_u64_sc pS (2 * (spBv.toNat - 1)) (by omega) hmStkL
              (by dsimp [Arg.val, lift2]; rw [lcm_stk_off_even (by rw [hsp1N]; omega), hsp1N])
              fun m1 hm1 => ?_
            dsimp only [Arg.val] at hm1; c0_hstraight
            refine wp_st_u64_sc pS (2 * (spBv.toNat - 1) + 1) (by rw [List.length_set]; omega)
              hm1 (by dsimp [Arg.val, lift2]; rw [lcm_stk_off_odd (by rw [hsp1N]; omega), hsp1N])
              fun m2 hm2 => ?_
            dsimp only [Arg.val] at hm2; c0_hstraight
            refine wp_load_nr_a1_sc hdag (lcm_stk_to_dag hm2) (nid := tid32.toNat)
              (by rw [hnbEq]; exact htid32Lt) (congrArg (_ + ·) rfl) ?_; c0_hstraight
            refine wp_st_u64_sc pS (2 * (spBv.toNat - 1 + 1))
              (by simp only [List.length_set, hsL]; omega) hm2
              (by dsimp [Arg.val, lift2]; rw [lcm_stk_off_even (by rw [hsp1p1]; omega), hsp1p1])
              fun m3 hm3 => ?_
            dsimp only [Arg.val] at hm3; c0_hstraight
            refine wp_st_u64_sc pS (2 * (spBv.toNat - 1 + 1) + 1)
              (by simp only [List.length_set, hsL]; omega)
              hm3 (by dsimp [Arg.val, lift2]; rw [lcm_stk_off_odd (by rw [hsp1p1]; omega), hsp1p1])
              fun m4 hm4 => ?_
            dsimp only [Arg.val] at hm4; c0_hfast_nogrp_nobound
            refine hJ2 ((spBv - 1#64) + 2#64, ()) m4
              ⟨by dsimp only; rw [hsp1p2]; omega, hlcm1, hlcmHi, _,
               by simp only [List.length_set, hsL], lcm_mem_of_stk hm4, ?_⟩
            dsimp only; rw [hsp1p2]
            exact lcm_stk_push2 (sp := spBv.toNat - 1) (by omega) hsL
              (fun i hi => hstkInv i (by omega))
              (by rw [ha0Eq, bv32_setWidth64_toNat, UInt32.toNat_toBitVec]; exact hchLt.1)
              (by rw [ha1Eq, bv32_setWidth64_toNat, UInt32.toNat_toBitVec]; exact hchLt.2)
              hmden1 hmdenHi
          · c0_hstraight; refine wp_jnz_split' (fun ho1 => ?_) (fun _ => ?_)
            · c0_hfast_nogrp_nobound
              exact hJop2 () (lcm_ne_dt_of_and16 hopEq
                (by dsimp [Arg.val] at ho1; exact ho1) (by decide))
            · c0_hstraight; refine wp_jnz_split' (fun ho2 => ?_) (fun _ => ?_)
              · c0_hfast_nogrp_nobound
                exact hJop2 () (lcm_ne_dt_of_and16 hopEq
                  (by dsimp [Arg.val] at ho2; exact ho2) (by decide))
              · c0_hstraight; refine wp_jnz_split' (fun ho3 => ?_) (fun _ => ?_)
                · c0_hfast_nogrp_nobound
                  exact hJop2 () (lcm_ne_dt_of_and16 hopEq
                    (by dsimp [Arg.val] at ho3; exact ho3) (by decide))
                · c0_hstraight
                  refine wp_jnz_split' (fun ho4 => ?_)
                    (fun _ => by c0_hfast_nogrp_nobound; exact hJe2 () trivial)
                  c0_hfast_nogrp_nobound
                  exact hJop2 () (lcm_ne_dt_of_and16 hopEq
                    (by dsimp [Arg.val] at ho4; exact ho4) (by decide))
      · c0_hstraight
        refine wp_jnz_split' (fun har1B => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hJe1 () trivial)
        have har1 : nr.ar = .inline1 := by
          have h := lcm_arity_of_shr16 harEq (by dsimp [Arg.val] at har1B; exact har1B)
          cases hca : nr.ar <;> simp [hca, ArityCode.toUInt16] at h ⊢
        refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJop1 => ?_)
        · c0_hstraight; refine wp_jnz_split' (fun _ => hret0_L) (fun _ => ?_)
          have ha0Lt : nr.a0.toNat < d.nNodes :=
            Nat.lt_trans (hbNr.2.2.2.2.2.2.2.2.2.2.2.1 har1).1 htid32Lt
          have hspBack := lcm_sp1_add_eq (k := 1) hsp1N (by omega)
          c0_hstraight
          refine wp_load_nr_a0_sc hdag hmDagL (nid := tid32.toNat) (by rw [hnbEq]; exact htid32Lt)
            rfl ?_; c0_hstraight
          refine wp_st_u64_sc pS (2 * (spBv.toNat - 1)) (by omega) hmStkL
            (by dsimp [Arg.val, lift2]; rw [lcm_stk_off_even (by rw [hsp1N]; omega), hsp1N])
            fun m1 hm1 => ?_
          dsimp only [Arg.val] at hm1; c0_hstraight
          refine wp_st_u64_sc pS (2 * (spBv.toNat - 1) + 1) (by rw [List.length_set]; omega)
            hm1 (by dsimp [Arg.val, lift2]; rw [lcm_stk_off_odd (by rw [hsp1N]; omega), hsp1N])
            fun m2 hm2 => ?_
          dsimp only [Arg.val] at hm2; c0_hfast_nogrp_nobound
          refine hJ1 ((spBv - 1#64) + 1#64, ()) m2
            ⟨by dsimp only; rw [hspBack]; omega, hlcm1, hlcmHi, _,
             by rw [List.length_set, List.length_set]; exact hsL, lcm_mem_of_stk hm2, ?_⟩
          dsimp only; rw [hspBack]
          exact lcm_stk_push1 (sp := spBv.toNat - 1) (by omega) hsL
            (fun i hi => hstkInv i (by omega))
            (by rw [ha0Eq, bv32_setWidth64_toNat, UInt32.toNat_toBitVec]; exact ha0Lt)
            hmden1 hmdenHi
        · c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJop1 () trivial)
            (fun _ => by
              c0_hstraight
              refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJop1 () trivial)
                (fun _ => by
                  c0_hstraight
                  exact wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hJop1 () trivial)
                    (fun _ => by c0_hfast_nogrp_nobound; exact hJe1 () trivial)))

public theorem lfk_gcd_step {g mag av : BitVec 64} {acc : List (BitVec 64)} {v : Nat}
    (hg1 : 1 ≤ g.toNat) (hgHi : g.toNat < 0x04000000)
    (hmag : mag.toNat = av.toInt.natAbs)
    (hdvd : ∀ i < v, g.toNat ∣ (acc.getD i 0#64).toInt.natAbs) :
    let g' := BitVec.ofNat 64 (Nat.gcd g.toNat mag.toNat)
    1 ≤ g'.toNat ∧ g'.toNat < 0x04000000 ∧
    g'.toNat ∣ av.toInt.natAbs ∧
    (∀ i < v, g'.toNat ∣ (acc.getD i 0#64).toInt.natAbs) := by
  have hgPos : 0 < Nat.gcd g.toNat mag.toNat := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgLe : Nat.gcd g.toNat mag.toNat ≤ g.toNat := Nat.gcd_le_left _ (by omega)
  have hg'N : (BitVec.ofNat 64 (Nat.gcd g.toNat mag.toNat)).toNat = Nat.gcd g.toNat mag.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [hg'N]; omega, by rw [hg'N]; omega, ?_, fun i hi => ?_⟩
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
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  constructor
  · intro hlt
    have hqN : ((-av) / g).toNat = av.toInt.natAbs / g.toNat := by
      rw [BitVec.toNat_udiv, habs.1 hlt]
    have hqI := (bv64_toInt_of_toNat_lt52 (x := (-av) / g) (by omega)).2
    refine ⟨by omega, by omega, ?_⟩
    rw [hqI, hqN, Int.mul_neg, ← Int.natCast_mul, hmulN]; omega
  · intro hnn
    have hqN : (av / g).toNat = av.toInt.natAbs / g.toNat := by
      rw [BitVec.toNat_udiv, habs.2 hnn]
    have hqI := (bv64_toInt_of_toNat_lt52 (x := av / g) (by omega)).1
    refine ⟨by omega, by omega, ?_⟩
    rw [hqI, hqN, ← Int.natCast_mul, hmulN]; omega

private theorem lcm_call_rot {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {R_hyp F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ (R_hyp ⋆ F)) m :=
  sep_cast hm (by ac_rfl)

private theorem lcm_call_unrot {p0 pC pW pS : BitVec 64} {in0 cert : List UInt8} {st : CpcState}
    {scrLen : Nat} {R_hyp F : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ region pS scrLen ⋆ (R_hyp ⋆ F)) m) :
    (bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW st.toBytes ⋆ R_hyp ⋆ region pS scrLen ⋆ F) m :=
  sep_cast hm (by ac_rfl)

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
    lcm_call_rot hm, fun r m' hr hm' => hk r m' hr (lcm_call_unrot hm')⟩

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
      (Int.mul_eq_zero.mp hm.symm).resolve_left (by omega)
    have hcond := BitVec.toInt_eq_toNat_cond (accWs'.getD v 0#64)
    have hlt64 := (accWs'.getD v 0#64).isLt
    apply BitVec.eq_of_toNat_eq; change (accWs'.getD v 0#64).toNat = 0
    split at hcond <;> omega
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
  c0_hstraight
  refine wp_jnz_split' (fun hii0B => ?_) (fun _ => by
    c0_hfast_nogrp_nobound
    exact hJsc 1#64 m ⟨by decide, by decide, fun _ => rfl, fun _ => rfl, hm⟩)
  have hnotInt : (iiBv == 1#32) = false := by
    have h0 : iiBv = 0#32 := of_decide_eq_true (by dsimp [Arg.val] at hii0B; exact hii0B)
    simp [h0]
  c0_hstraight
  refine wp_jnz_split' (fun hasNe0B => ?_) (fun _ => by
    c0_hfast_nogrp_nobound
    exact hJsc 1#64 m ⟨by decide, by decide, fun _ => rfl, fun _ => rfl, hm⟩)
  have hasNe0 : asBv.toNat ≠ 0 :=
    fun hz => (bne_iff_ne.mp (by dsimp [Arg.val] at hasNe0B; exact hasNe0B))
      (BitVec.eq_of_toNat_eq hz)
  refine wp_join_grp_mem (ts := [i64]) (fun (lsBv, ()) => lsBv = pS) (fun ⟨lsBv, ⟨⟩⟩ hlsEq => ?_)
    (fun _ hJls => ?_)
  · subst hlsEq
    refine wp_call_lin_expr_lcm hLcm hctx hwFit hstEq rfl rfl rfl
      hnvPos hnvLe haLt hvmPtr hvmBnd hscrGe hscrEnd hm fun sa mA hsa hmA => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0 mA hmA) fun hsaNzB => ?_
    rcases hsa.resolve_left
      (of_decide_eq_false (by dsimp [Arg.val] at hsaNzB; exact hsaNzB)) with ⟨hsa1, hsaHi⟩
    refine wp_call_lin_expr_lcm hLcm hctx hwFit hstEq rfl rfl rfl
      hnvPos hnvLe hbLt hvmPtr hvmBnd hscrGe hscrEnd hmA fun sb mB hsb hmB => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0 mB hmB) fun hsbNzB => ?_
    rcases hsb.resolve_left
      (of_decide_eq_false (by dsimp [Arg.val] at hsbNzB; exact hsbNzB)) with ⟨hsb1, hsbHi⟩
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
    dsimp only [cpcGcd64Spec]; c0_hstraight
    · exact bv64_gcd_ne0 hsa1 hsaHi
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0 mB hmB) fun hqbLtB => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0 mB hmB) fun hscLtB => ?_
    have hlb := lcm_step_of_ule hsa1 hsaHi hsb1 hsbHi
      (by simpa [Arg.val] using hqbLtB) (by simpa [Arg.val] using hscLtB)
    c0_hfast_nogrp_nobound
    apply hJsc
    exact ⟨hlb.1, hlb.2, (fun h => by rw [hnotInt] at h; cases h),
      (fun h => absurd h hasNe0), hmB⟩
  · c0_hstraight; refine wp_jnz_split' (fun hfmNeB => ?_) (fun hfm0B => ?_)
    · have hfmNe : fmBv ≠ 0#64 := bne_iff_ne.mp (by dsimp [Arg.val] at hfmNeB; exact hfmNeB)
      c0_hfast_nogrp_nobound; apply hJls
      rw [ite_eq_left_of_eq_true _ _ (eq_true hfmNe)] at hLcmScr; exact hLcmScr
    · have hfm0 : fmBv = 0#64 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hfm0B; exact hfm0B)
      c0_hfast_nogrp_nobound; apply hJls
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => h hfm0)] at hLcmScr; exact hLcmScr

private theorem lc_unp_sc {x : BitVec 64} (hx : x.toNat < 0x20000000000000) :
    ((1#64 ||| (x <<< 1#64)) >>> 1#64).toNat = x.toNat := by
  change ((1#64 ||| (x <<< (1 : Nat))) >>> (1 : Nat)).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : x.toNat * 2 < 2 ^ 64)]
  have hor : 1 ||| x.toNat * 2 = x.toNat * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      have h1 : (1 : Nat).testBit (j + 1) = false := by
        rw [Nat.testBit_lt_two_pow]; exact Nat.one_lt_two_pow (by omega)
      rw [h1, Bool.false_or, show x.toNat * 2 + 1 = 2 * x.toNat + 1 by omega,
        show x.toNat * 2 = 2 * x.toNat by omega]
      simp [Nat.testBit_succ, show (2 * x.toNat + 1) / 2 = x.toNat by omega]
  change (1 ||| x.toNat * 2) / 2 = x.toNat; rw [hor]; omega

private theorem lp_pos_sc {mag : UInt64} (hLt : mag.toNat < 0x10000000000000) :
    let r := 1#64 ||| ((mag.toBitVec + 0x10000000000000#64) <<< 1#64)
    (r >>> 1#64).toNat < 0x20000000000000 ∧
    ((r >>> 1#64).toNat : Int) - 0x10000000000000 = (mag.toNat : Int) ∧
    -0x10000000000000 < (mag.toNat : Int) ∧ (mag.toNat : Int) < 0x10000000000000 := by
  dsimp only
  have hadd : (mag.toBitVec + 0x10000000000000#64).toNat = mag.toNat + 0x10000000000000 := by
    rw [BitVec.toNat_add]; change (mag.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
  rw [lc_unp_sc (by omega), hadd]; omega

private theorem lp_neg_sc {mag : UInt64} (hPos : 0 < mag.toNat)
    (hLt : mag.toNat < 0x10000000000000) :
    let r := 1#64 ||| ((0x10000000000000#64 - mag.toBitVec) <<< 1#64)
    (r >>> 1#64).toNat < 0x20000000000000 ∧
    ((r >>> 1#64).toNat : Int) - 0x10000000000000 = -(mag.toNat : Int) ∧
    -0x10000000000000 < -(mag.toNat : Int) ∧ -(mag.toNat : Int) < 0x10000000000000 := by
  dsimp only
  have hsub : (0x10000000000000#64 - mag.toBitVec).toNat = 0x10000000000000 - mag.toNat := by
    rw [BitVec.toNat_sub]; change (2 ^ 64 - mag.toNat + 0x10000000000000) % 2 ^ 64 = _; omega
  rw [lc_unp_sc (by omega), hsub]; omega

private theorem extractLitLimbs?_one_sc {lits : Array UInt64} {a0 : Nat} (h : a0 < lits.size) :
    extractLitLimbs? lits a0 1 = some [lits.getD a0 0] := by simp [extractLitLimbs?, h, Array.getD]

private theorem extractLitLimbs?_three_sc {lits : Array UInt64} {a0 : Nat} (h : a0 + 3 ≤
    lits.size) : extractLitLimbs? lits a0 3 = some [lits.getD a0 0, lits.getD (a0 + 1) 0, lits.getD
    (a0 + 2) 0] := by
  have h0 : a0 < lits.size := by omega
  have h1 : a0 + 1 < lits.size := by omega
  have h2 : a0 + 2 < lits.size := by omega
  simp [extractLitLimbs?, Array.getD, h0, h1, h2]

private theorem limbsToRat?_three_ofInt_sc {R : Type} [RealField R] {hdr mag den : UInt64}
    (hhdr : hdr = 2 ∨ hdr = 3) (hmP : 0 < mag.toNat) (hden : den = 1) :
    ∃ q : Rat, limbsToRat? [hdr, mag, den] = some q ∧
      RealField.ofRat (R := R) q = RealField.ofInt (if hdr = 2 then (mag.toNat : Int) else
        -(mag.toNat : Int)) := by
  subst hden; have hmagNe0 : (mag != 0) = true := bne_iff_ne.mpr
    (fun hz => by rw [hz] at hmP; exact Nat.lt_irrefl 0 hmP)
  have hne : mag.toNat ≠ 0 := by omega
  refine ⟨mkRat (if hdr = 2 then (mag.toNat : Int) else -(mag.toNat : Int)) 1, ?_, ?_⟩
  · rcases hhdr with rfl | rfl <;> (
      unfold limbsToRat?
      change (if ([1].isEmpty || !nonZeroTopLimbB [mag] || !nonZeroTopLimbB [1]) = true then none
        else _) = _
      simp [nonZeroTopLimbB, hmagNe0, limbsToNat, hne, Nat.gcd_one_right,
        show ((3 : UInt64) = 2) ↔ False by decide])
  · rw [RealField.ofRat_mkRat _ (by decide), RealField.fromNat_one,
      Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_one, Lean.Grind.Semiring.mul_one]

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
  have ht0 := dag_arith_typ hctx htidD hnr0; unfold Func.wp cpc_lin_read_const_body
  refine wp_naddr_sc hAddr hdag hm rfl rfl (by dsimp only [Arg.val]; rw [hnbEq]; exact htidD) ?_
  refine wp_load_nr_op_ar_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0_hstraight
  refine wp_load_nr_op_ar_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD)
    (congrArg (_ + ·) rfl) ?_
  c0_hstraight
  refine wp_join_grp_mem (ts := [i32, i64, i32, i32])
    (fun (curBv, nrAddr, opBv, arBv, ()) => ∃ (cur : Nat) (nr : NodeRec),
    curBv.toNat = cur ∧ cur < d.nNodes ∧ d.nodeRec? cur = some nr ∧ nrAddr = rawNodeAddr p0 pC in0
    cert cur ∧ opBv.toNat = nr.op.toNat ∧ arBv.toNat = nr.ar.toUInt16.toNat ∧ ((cur = tid.toNat) ∨
    (aS ≠ 0#64 ∧ d.nodeSortExt tid.toNat = .real ∧ nr0.ar = .inline1 ∧ nr0.op =
    NodeOp.toReal.toUInt16 ∧ cur = nr0.a0.toNat))) (fun ⟨curBv, nrAddr, opBv, arBv, ⟨⟩⟩ ⟨cur, nr,
    hcurBv, hcL, hnr, haddrEq, hopBv, harBv, hcC⟩ => ?_) (fun Jtr hJtr => ?_)
  · have hb := nodeRec_bounds_of_rawDagCtx hctx hcL hnr; have ht := dag_arith_typ hctx hcL hnr
    c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun har4B => ?_)
    have harLit : nr.ar = .literal := (arityCode_of_toUInt16_toNat
      (by rw [← harBv, bne_eq_false_iff_eq.mp har4B]; rfl)).2.2.2.2.1 rfl
    c0_hstraight; refine wp_lit_base_sc hLitBase hdag hm ?_
    refine wp_lit_bnd_sc hLitBnd hdag hm ?_
    refine wp_load_nr_a0_sc hdag hm (nid := cur) (by rw [hnbEq]; exact hcL) haddrEq ?_
    c0_hstraight; refine wp_load_nr_a1_sc hdag hm (nid := cur) (by rw [hnbEq]; exact hcL)
      (by dsimp only [Arg.val]; rw [haddrEq]; rfl) ?_
    c0_hstraight; let rawC := rawNodeRec in0 cert cur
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
      · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hasNeB => ?_)
        have hasNe : aS ≠ 0#64 := of_decide_eq_false hasNeB
        refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJ3 => ?_)
        · c0_hstraight; refine wp_jnz_split' (fun hopRB => ?_) (fun _ => hret0)
          c0_hstraight; refine wp_jnz_split' (fun ha1_3B => ?_) (fun _ => hret0)
          c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hret0)
          have hopR : nr.op = NodeOp.realLit.toUInt16 := UInt16.toNat_inj.mp
            (by rw [← hopBv, of_decide_eq_true hopRB]; rfl)
          have ha1_3 : nr.a1.toNat = 3 := by
            have h1 : rawC.a1 = 3#32 := of_decide_eq_true ha1_3B
            rw [ha1C] at h1; exact congrArg BitVec.toNat h1
          have ha0Lt32 : nr.a0.toNat < 2 ^ 32 := nr.a0.toBitVec.isLt
          have ha0W1 : (BitVec.setWidth 64 rawC.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 := by
            change (BitVec.setWidth 64 rawC.a0 + 1#64).toNat = _
            rw [BitVec.toNat_add, ha0W, show (1#64).toNat = 1 from rfl]; omega
          have ha0W2 : (BitVec.setWidth 64 rawC.a0 + (2 : Val i64)).toNat = nr.a0.toNat + 2 := by
            change (BitVec.setWidth 64 rawC.a0 + 2#64).toNat = _
            rw [BitVec.toNat_add, ha0W, show (2#64).toNat = 2 from rfl]; omega
          c0_hstraight; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; change _ < (d.litsForNode cur).size; rw [ha0W]; omega) ?_
          c0_hstraight; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; change _ < (d.litsForNode cur).size; rw [ha0W1]; omega) ?_
          c0_hstraight; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; change _ < (d.litsForNode cur).size; rw [ha0W2]; omega) ?_
          c0_hstraight; let lits := d.litsForNode cur
          let hdrU := lits.getD nr.a0.toNat 0; let magU := lits.getD (nr.a0.toNat + 1) 0
          let denU := lits.getD (nr.a0.toNat + 2) 0
          have hex3 : extractLitLimbs? lits nr.a0.toNat nr.a1.toNat = some [hdrU, magU, denU] := by
            rw [ha1_3]; exact extractLitLimbs?_three_sc (by rw [← ha1_3]; exact hlitBnd)
          refine wp_join_grp_mem (fun _ => hdrU.toBitVec = 2#64 ∨ hdrU.toBitVec = 3#64) (fun _
            hhdr23 => ?_) (fun _ hJh => ?_)
          · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hmagNe0B => ?_)
            c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hmagLtB => ?_)
            c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hden1B => ?_)
            have hmP : 0 < magU.toNat := by
              dsimp only [Arg.val] at hmagNe0B; change (_ == 0#64) = false at hmagNe0B
              rw [ha0W1] at hmagNe0B
              exact Nat.pos_of_ne_zero fun hz => (of_decide_eq_false hmagNe0B)
                (BitVec.eq_of_toNat_eq hz)
            have hmLt : magU.toNat < 0x10000000000000 := by
              dsimp only [Arg.val] at hmagLtB
              change BitVec.ule 0x10000000000000#64 _ = false at hmagLtB
              rw [ha0W1, BitVec.ule, decide_eq_false_iff_not] at hmagLtB
              exact Nat.lt_of_not_le hmagLtB
            have hden1 : denU = 1 := by
              dsimp only [Arg.val] at hden1B; change (_ != 1#64) = false at hden1B
              rw [ha0W2] at hden1B; exact UInt64.eq_of_toBitVec_eq (bne_eq_false_iff_eq.mp hden1B)
            have hhdrU : hdrU = 2 ∨ hdrU = 3 := hhdr23.elim (Or.inl ∘ UInt64.eq_of_toBitVec_eq)
              (Or.inr ∘ UInt64.eq_of_toBitVec_eq)
            c0_hstraight; refine wp_join_grp_mem (ts := [i64])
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
            · refine wp_jnz_split' (fun hh2B => ?_) (fun hh3B => ?_)
              · dsimp only [Arg.val] at hh2B; change (_ == 2#64) = true at hh2B; rw [ha0W] at hh2B
                have hh2 : hdrU = 2 := UInt64.eq_of_toBitVec_eq (of_decide_eq_true hh2B)
                c0_hstraight; apply hJr; simp only [hh2, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W1]; exact lp_pos_sc hmLt
              · dsimp only [Arg.val] at hh3B; change (_ == 2#64) = false at hh3B; rw [ha0W] at hh3B
                have hhNe2 : hdrU ≠ 2 := fun h2 => (of_decide_eq_false hh3B) (congrArg
                  UInt64.toBitVec h2)
                c0_hstraight; apply hJr; simp only [hhNe2, ↓reduceIte]
                dsimp only [Arg.val]; rw [ha0W1]; exact lp_neg_sc hmP hmLt
          · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun heq2B => ?_)
            · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun heq3B => ?_)
              dsimp only [Arg.val] at heq3B; change (_ != 3#64) = false at heq3B; rw [ha0W] at heq3B
              c0_hstraight; exact hJh () (Or.inr (bne_eq_false_iff_eq.mp heq3B))
            · dsimp only [Arg.val] at heq2B; change (_ != 2#64) = false at heq2B; rw [ha0W] at heq2B
              c0_hstraight; exact hJh () (Or.inl (bne_eq_false_iff_eq.mp heq2B))
        · c0_hstraight; refine wp_jnz_split' (fun hopRB => ?_) (fun _ => hJ3 () trivial)
          c0_hstraight; refine wp_jnz_split' (fun ha1ZB => ?_) (fun _ => hJ3 () trivial)
          c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hJ3 () trivial)
          c0_hfast_nobound
          have hopR : nr.op = NodeOp.realLit.toUInt16 := UInt16.toNat_inj.mp
            (by rw [← hopBv, of_decide_eq_true hopRB]; rfl)
          have ha1Z : nr.a1.toNat = 0 := by
            have h1 : rawC.a1 = 0#32 := of_decide_eq_true ha1ZB
            rw [ha1C] at h1; exact congrArg BitVec.toNat h1
          have hex0 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat = some [] := by
            rw [ha1Z]; rfl
          refine hfinR (1#64 ||| (0x10000000000000#64 <<< 1#64)) 0 hasNe (by decide) (by decide)
            (by decide) (by decide) ((ht.1 harLit).2 hopR) fun R _ ival rval hrh => ?_
          rw [hrh.2.1 cur hcL nr [] 0 hnr harLit hopR hex0 rfl, RealField.ofRat_zero,
            RealField.ofInt_zero]
      · refine wp_join_grp_mem (fun _ => opBv = 0x0004#32 ∨ opBv = 0x0005#32) (fun _ hop45 => ?_)
          (fun _ hJop => ?_)
        · c0_hstraight; refine wp_jnz_split' (fun ha1_1B => ?_) (fun _ => hJ2 () trivial)
          c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hJ2 () trivial)
          have ha1_1 : nr.a1.toNat = 1 := by
            have h1 : rawC.a1 = 1#32 := of_decide_eq_true ha1_1B
            rw [ha1C] at h1; exact congrArg BitVec.toNat h1
          have ha0Lt : nr.a0.toNat < (d.litsForNode cur).size := by omega
          c0_hstraight; refine wp_lit_u64_sc (nid := cur) hRd64 hctx hm hlbE
            (by dsimp only [Arg.val]; rw [ha0W]; exact ha0Lt) ?_
          let magU := (d.litsForNode cur).getD nr.a0.toNat 0
          have hex1 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat =
              some [magU] := by rw [ha1_1]; exact extractLitLimbs?_one_sc ha0Lt
          refine wp_join_grp_mem (fun _ => opBv = 0x0005#32 → 0 < magU.toNat) (fun _ hnegPos => ?_)
            (fun _ hJnz => ?_)
          · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hmagLtB => ?_)
            have hmLt : magU.toNat < 0x10000000000000 := by
              dsimp only [Arg.val] at hmagLtB
              change BitVec.ule 0x10000000000000#64 _ = false at hmagLtB
              rw [ha0W, BitVec.ule, decide_eq_false_iff_not] at hmagLtB
              exact Nat.lt_of_not_le hmagLtB
            c0_hstraight; refine wp_join_grp_mem (ts := [i64])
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
            · refine wp_jnz_split' (fun h4B => ?_) (fun h5B => ?_)
              · have h4 : opBv = 0x0004#32 := of_decide_eq_true h4B; c0_hstraight; apply hJr; simp
                  only [h4, ↓reduceIte]; dsimp only [Arg.val]; rw [ha0W]; exact lp_pos_sc hmLt
              · have hne4 : opBv ≠ 0x0004#32 := of_decide_eq_false h5B; c0_hstraight; apply hJr;
                  simp only [hne4, ↓reduceIte]; dsimp only [Arg.val]; rw [ha0W]
                exact lp_neg_sc (hnegPos (hop45.resolve_left hne4)) hmLt
          · c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hne5B => ?_)
            · c0_hstraight; refine wp_jnz_split' (fun _ => hret0) (fun hnzB => ?_)
              dsimp only [Arg.val] at hnzB; change (_ == 0#64) = false at hnzB; rw [ha0W] at hnzB
              c0_hstraight
              exact hJnz () fun _ => Nat.pos_of_ne_zero fun hz => (of_decide_eq_false hnzB)
                (BitVec.eq_of_toNat_eq hz)
            · c0_hstraight; exact hJnz () fun h5 => absurd h5 (of_decide_eq_false hne5B)
        · c0_hstraight; refine wp_jnz_split' (fun h4B => ?_) (fun _ => ?_)
          · c0_hstraight; exact hJop () (Or.inl (of_decide_eq_true h4B))
          · c0_hstraight; refine wp_jnz_split' (fun h5B => ?_) (fun _ => hJ2 () trivial)
            c0_hstraight; exact hJop () (Or.inr (of_decide_eq_true h5B))
    · c0_hstraight; refine wp_jnz_split' (fun hop4B => ?_) (fun _ => hJ1 () trivial)
      c0_hstraight; refine wp_jnz_split' (fun ha1ZB => ?_) (fun _ => hJ1 () trivial)
      c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun _ => hJ1 () trivial)
      c0_hfast_nobound
      have hop4 : nr.op = NodeOp.intPos.toUInt16 := UInt16.toNat_inj.mp
        (by rw [← hopBv, of_decide_eq_true hop4B]; rfl)
      have ha1Z : nr.a1.toNat = 0 := by
        have h1 : rawC.a1 = 0#32 := of_decide_eq_true ha1ZB
        rw [ha1C] at h1; exact congrArg BitVec.toNat h1
      have hex0 : extractLitLimbs? (d.litsForNode cur) nr.a0.toNat nr.a1.toNat = some [] := by
        rw [ha1Z]; rfl
      refine hfinI (1#64 ||| (0x10000000000000#64 <<< 1#64)) 0 (by decide) (by decide) (by decide)
        (by decide) ((ht.1 harLit).1 (Or.inl hop4)) fun ival hih => ?_
      rw [(hih.1 cur hcL nr [] hnr harLit hex0).1 hop4]; rfl
  · let raw0 := rawNodeRec in0 cert tid.toNat; have hf0 := raw_opar_nat hctx htidD hnr0
    have hnoUnwrap : Jtr (tid, rawNodeAddr p0 pC in0 cert tid.toNat,
        raw0.op_ar &&& 0xFFFF#32, raw0.op_ar >>> (OfNat.ofNat 16 : Val i32), ()) m :=
      hJtr _ ⟨tid.toNat, nr0, rfl, htidD, hnr0, rfl, hf0.2.2.1, hf0.2.2.2, Or.inl rfl⟩
    c0_hstraight; refine wp_jnz_split' (fun hasNeB => ?_) (fun _ => hnoUnwrap)
    c0_hstraight; refine wp_jnz_split' (fun har1B => ?_) (fun _ => hnoUnwrap)
    c0_hstraight; refine wp_jnz_split' (fun hopTRB => ?_) (fun _ => hnoUnwrap)
    have har1 : nr0.ar = .inline1 := by
      have h2 := congrArg BitVec.toNat (of_decide_eq_true har1B : (raw0.op_ar >>> 16) = 1#32)
      dsimp only [raw0] at h2; rw [hf0.2.2.2] at h2; exact (arityCode_of_toUInt16_toNat h2).2.1 rfl
    have hopTR : nr0.op = NodeOp.toReal.toUInt16 := by
      have h2 := congrArg BitVec.toNat (of_decide_eq_true hopTRB : (raw0.op_ar &&& 0xFFFF#32) =
        0x0030#32)
      dsimp only [raw0] at h2; rw [hf0.2.2.1] at h2; exact UInt16.toNat_inj.mp h2
    have ha0Lt : nr0.a0.toNat < d.nNodes := Nat.lt_trans ((hb0.2.2.2.2.2.2.2.2.2.2.2.1 har1).1)
      htidD
    obtain ⟨nr1, hnr1⟩ := dagView_nodeRec?_of_lt ha0Lt
    have hf1 := raw_opar_nat hctx ha0Lt hnr1
    refine wp_load_nr_a0_sc hdag hm (nid := tid.toNat) (by rw [hnbEq]; exact htidD) rfl ?_
    have ha0Eq : raw0.a0.toNat = nr0.a0.toNat := by rw [hf0.1]; rfl
    refine wp_naddr_sc hAddr hdag hm rfl rfl
      (by dsimp only [Arg.val]; rw [ha0Eq, hnbEq]; exact ha0Lt) ?_
    refine wp_load_nr_op_ar_sc hdag hm (nid := raw0.a0.toNat) (by rw [ha0Eq, hnbEq]; exact ha0Lt)
      (congrArg (_ + ·) rfl) ?_
    c0_hstraight
    refine wp_load_nr_op_ar_sc hdag hm (nid := raw0.a0.toNat) (by rw [ha0Eq, hnbEq]; exact ha0Lt)
      (congrArg (_ + ·) rfl) ?_
    c0_hstraight
    exact hJtr _ ⟨nr0.a0.toNat, nr1, ha0Eq, ha0Lt, hnr1, by dsimp only [Arg.val]; rw [ha0Eq],
      by change ((rawNodeRec in0 cert raw0.a0.toNat).op_ar &&& 0xFFFF#32).toNat = _
         rw [ha0Eq]; exact hf1.2.2.1,
      by change ((rawNodeRec in0 cert raw0.a0.toNat).op_ar >>> 16).toNat = _
         rw [ha0Eq]; exact hf1.2.2.2,
      Or.inr ⟨of_decide_eq_true hasNeB, ((ht0.2.1 har1).1 hopTR).1, har1, hopTR, rfl⟩⟩

#assert_std3 cpc_lin_read_const_wp
#assert_std3 cpc_lin_scale_const_wp
#assert_std3 cpc_lin_const_den_wp
#assert_std3 cpc_lin_expr_lcm_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
