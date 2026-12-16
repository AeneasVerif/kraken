/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfCore
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.Mag
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
/-! # FrameCalc WP Helpers & Ops `28`–`30` for FLINT / Arb `arf` (`ArfOpsBase.lean`)
Shared arithmetic/WP helpers, `arf_get_mag_lower_wp`, `arf_get_si_floor_wp`,
`arf_sub_err_wp`, `arf_mul_err_wp`, and `arf_div_err` helper lemmas supporting
`LeanQbe.T.Examples.Flint.Proofs.ArfOps`. -/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Flint.Proofs
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat LeanQbe.T.Std.BigNum.Proofs LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag LeanQbe.T.Examples.Flint.Src.Arf LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext
public section
namespace ArfOpsBase
theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
end ArfOpsBase
open ArfOpsBase
theorem ArfOpsBase.wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
theorem ArfOpsBase.nat_le_sub_step {L s0 s1 c d : Nat}
    (hfree : c + d ≤ L - s0) (hlen : s1 ≤ s0 + d) : c ≤ L - s1 := by
  by_cases hc : c = 0; · subst hc; exact Nat.zero_le _
  have hpos : 0 < L - s0 := Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.pos_of_ne_zero hc) d) hfree
  have hL : c + d + s0 ≤ L := Nat.add_le_of_le_sub (Nat.le_of_lt (Nat.lt_of_sub_pos hpos)) hfree
  exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left hlen c)
    (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hL))
theorem ArfOpsBase.bv64_toNat_of_toInt_nn {x : BitVec 64} (h : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  have hc := x.toInt_eq_toNat_cond
  by_cases hlt : 2 * x.toNat < 2 ^ 64; · simp only [hlt, ↓reduceIte] at hc; exact hc.symm
  simp only [hlt, ↓reduceIte] at hc
  have h1 : (x.toNat : Int) < (2 ^ 64 : Int) := Int.ofNat_lt.mpr x.isLt
  have hneg := Int.sub_lt_sub_right h1 (2 ^ 64 : Int); rw [Int.sub_self] at hneg
  exact absurd h (Int.not_le.mpr (hc ▸ hneg))
theorem ArfOpsBase.nat_lin_add (a b c d M : Nat) :
    a * M + c + (b * M + d) = (a + b) * M + (c + d) := by rw [Nat.add_mul]; ac_rfl
theorem ArfOpsBase.nat_lin_le {a b c d M : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    a * M + b ≤ c * M + d := Nat.add_le_add (Nat.mul_le_mul_right M h1) h2
theorem ArfOpsBase.pool_free_mono {st st' : PoolState} {c d : Nat} (hExt : st.Extends st')
    (hfree : c + d ≤ st.freeLimbs) (hlen : st'.len ≤ st.len + d) : c ≤ st'.freeLimbs := by
  unfold PoolState.freeLimbs at hfree ⊢; rw [hExt.2.2.1]; exact nat_le_sub_step hfree hlen
theorem ArfOpsBase.nat_div_6m4 {a b M : Nat} (ha : a ≤ M) (hb : b ≤ M) :
    3 * a + 3 * b + 1 ≤ 6 * M + 4 := by
  have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ha) (Nat.mul_le_mul_left 3 hb))
    (d_true rfl : 1 ≤ 4); rwa [← Nat.add_mul] at h
theorem ArfOpsBase.int_natAbs_of_neg {z : Int} (h : z < 0) : (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr h))]
theorem ArfOpsBase.int_pos_of_ne_not_lt {z : Int} (hne : z ≠ 0) (hn : ¬ z < 0) : 0 < z :=
  Decidable.byContradiction fun h => hne (Int.le_antisymm (Int.not_lt.mp h) (Int.not_lt.mp hn))
theorem ArfOpsBase.bv64_add_k_fit {s : BitVec 64} {c k : Nat} (hk : k ≤ c) (hc : c < 2 ^ 58)
    (hs : 0 < s.toNat) (hfit : s.toNat + c < 2 ^ 64) :
    0 < (s + BitVec.ofNat 64 k).toNat ∧ (s + BitVec.ofNat 64 k).toNat + (c - k) < 2 ^ 64 ∧
    c - k < 2 ^ 58 := by
  have hk64 : k < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hk hc) (d_true rfl)
  have hadd : (s + BitVec.ofNat 64 k).toNat = s.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk s.toNat) hfit)]
  exact ⟨hadd ▸ Nat.lt_of_lt_of_le hs (Nat.le_add_right _ k),
    by rw [hadd, Nat.add_assoc, Nat.add_sub_of_le hk]; exact hfit,
    Nat.lt_of_le_of_lt (Nat.sub_le c k) hc⟩
private theorem arfShlLimbs_le (na sh : Nat) : arfShlLimbs na sh ≤ na + sh / 64 + 1 := by
  unfold arfShlLimbs; by_cases h : sh % 64 ≠ 0 <;> simp [h]
private theorem arf_op_bitlen_lt {st : PoolState} {h : BitVec 64} {z : Int}
    (hden : BigInt.Denotes st h z) : natBitLen z.natAbs < 2 ^ 34 :=
  Nat.lt_of_le_of_lt (natBitLen_le_64_mul_biLimbs z) (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (BigInt.Denotes.biLimbs_lt_max hden) (d_true rfl)) (d_true rfl))
private theorem arf_op_exp_add_bl {e : BitVec 64} {n : Nat}
    (hlo : -arfExpBound ≤ e.toInt) (hhi : e.toInt ≤ arfExpBound) (hn : n < 2 ^ 34) :
    (e + BitVec.ofNat 64 n).toInt = e.toInt + (n : Int) := by
  have hnI := bv64_toInt_ofNat_small (n := n) (Nat.lt_trans hn (d_true rfl))
  rw [bv64_toInt_add_small (a := e) (c := BitVec.ofNat 64 n)
    (by rw [hnI]; exact Int.le_trans (d_true rfl) (Int.add_le_add hlo (Int.natCast_nonneg n)))
    (by rw [hnI]; exact Int.lt_of_lt_of_le
          (Int.add_lt_add_of_le_of_lt hhi (Int.ofNat_lt.mpr hn)) (d_true rfl)), hnI]
private theorem nat_mul_div64_le (a b : Nat) (h : a ≤ 64 * b) : a / 64 ≤ b :=
  Nat.le_trans (Nat.div_le_div_right h)
    (by rw [Nat.mul_div_right _ (d_true rfl)]; exact Nat.le_refl _)
private theorem nat_div_add_le (a b : Nat) : (a + b) / 64 ≤ a / 64 + b / 64 + 1 := by
  have h1 : a + b < 64 * (a / 64 + b / 64 + 2) := by
    rw [Nat.mul_add, Nat.mul_add]
    have hm : a % 64 + b % 64 < 64 * 2 :=
      Nat.add_lt_add (Nat.mod_lt a (d_true rfl)) (Nat.mod_lt b (d_true rfl))
    calc a + b = (64 * (a / 64) + a % 64) + (64 * (b / 64) + b % 64) := by
          rw [Nat.div_add_mod a 64, Nat.div_add_mod b 64]
      _ = (64 * (a / 64) + 64 * (b / 64)) + (a % 64 + b % 64) := by ac_rfl
      _ < _ := Nat.add_lt_add_left hm _
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (d_true rfl)).mpr (Nat.mul_comm 64 _ ▸ h1))
private theorem nat_div64_lt30 {n M : Nat} (h : n / 64 ≤ M) (hm : M ≤ biOpLimbLimit / 2) :
    n < 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.div_add_mod n 64).symm)
  (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 64 (Nat.le_trans h hm))
    (Nat.mod_lt _ (d_true rfl))) (d_true rfl))
theorem ArfOpsBase.nat_m1_2m3 (M : Nat) : M + 1 + 1 + (2 * M + 3) = 3 * M + 5 := by
  rw [show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul,
    show (5 : Nat) = 1 + 1 + (1 + 2) from rfl]; ac_rfl
theorem ArfOpsBase.nat_newton_budget_dec {a b c d s rhs : Nat} (hlt : a < b)
    (hstep : c ≤ d + s) (hinv : d + (b + 1) * s ≤ rhs) : c + (a + 1) * s ≤ rhs := by
  have h1 : (a + 1) * s + s ≤ (b + 1) * s := Nat.succ_mul (a + 1) s ▸
    Nat.mul_le_mul_right s (Nat.succ_le_of_lt (Nat.add_lt_add_right hlt 1))
  have h2 := Nat.add_le_add_right hstep ((a + 1) * s); rw [Nat.add_assoc, Nat.add_comm s] at h2
  exact Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_left h1 d) hinv)
theorem ArfOpsBase.arf_div_len12 {s0 s1 s2 bx by_ M : Nat} (h1 : s1 ≤ s0 + bx + 1)
    (h2 : s2 ≤ s1 + by_ + 1) (hM : bx + by_ + 4 ≤ M) : s2 ≤ s0 + M := by
  have h := Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right h1 by_) 1)
  have hle : bx + 1 + by_ + 1 ≤ M :=
    (by rw [show (2 : Nat) = 1 + 1 from rfl]; ac_rfl : bx + 1 + by_ + 1 = bx + by_ + 2) ▸
      Nat.le_trans (Nat.add_le_add_left (d_true rfl) _) hM
  rw [Nat.add_assoc s0 bx, Nat.add_assoc s0 (bx + 1), Nat.add_assoc s0 (bx + 1 + by_)] at h
  exact Nat.le_trans h (Nat.add_le_add_left hle s0)
theorem ArfOpsBase.arf_sqrt_need_bounds {prec prec' : BitVec 64} {bx : Nat} {z : Int}
    (hprecEq : prec'.toNat = max 1 prec.toNat)
    (hMlim : arfSqrtWorkLimbs bx prec.toNat ≤ biOpLimbLimit / 2) (hbxLe : biLimbs z ≤ bx) :
    prec'.toNat / 64 = prec.toNat / 64 ∧
    ((2 : BitVec 64) * (prec' + 2)).toInt = (2 * (prec'.toNat + 2) : Int) ∧
    (BitVec.ofNat 64 (natBitLen z.natAbs)).toInt = (natBitLen z.natAbs : Int) ∧
    (2 * (prec'.toNat + 2 : Int)) < (2 ^ 32 : Int) := by
  have hpDivEq : prec'.toNat / 64 = prec.toNat / 64 := by
    rw [hprecEq]; by_cases hp : prec.toNat = 0; · rw [hp]; rfl
    · rw [Nat.max_eq_right (Nat.pos_of_ne_zero hp)]
  have h2pLeM : 2 * (prec'.toNat / 64) ≤ arfSqrtWorkLimbs bx prec.toNat := by
    rw [hpDivEq]; exact Nat.le_trans (Nat.le_add_left _ bx) (Nat.le_add_right _ 5)
  have hprecLt : prec'.toNat < 2 ^ 30 :=
    nat_div64_lt30 (Nat.le_trans (Nat.le_mul_of_pos_left _ (d_true rfl)) h2pLeM) hMlim
  have hblz30 : natBitLen z.natAbs < 2 ^ 30 := Nat.lt_of_le_of_lt
    (Nat.le_trans (natBitLen_le_64_mul_biLimbs z) (Nat.mul_le_mul_left 64 hbxLe))
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 64 (Nat.le_trans
      (Nat.le_trans (Nat.le_add_right bx _) (Nat.le_add_right _ 5)) hMlim)) (d_true rfl))
  have hneedLt32 : 2 * (prec'.toNat + 2) < 2 ^ 32 := Nat.lt_trans
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hprecLt 2) (d_true rfl)) (d_true rfl)
  have hN : ((2 : BitVec 64) * (prec' + 2)).toNat = 2 * (prec'.toNat + 2) := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hprecLt 2) (d_true rfl)),
      Nat.mod_eq_of_lt (Nat.lt_trans hneedLt32 (d_true rfl))]
  exact ⟨hpDivEq, by rw [bv64_toInt_eq_toNat_of_lt (hN.symm ▸ Nat.lt_trans hneedLt32 (d_true rfl)),
      hN, Int.natCast_mul, Int.natCast_add]; rfl,
    bv64_toInt_ofNat_small (Nat.lt_trans hblz30 (d_true rfl)),
    by have h := Int.ofNat_lt.mpr hneedLt32; rwa [Int.natCast_mul, Int.natCast_add] at h⟩
theorem ArfOpsBase.arf_sqrt_u_k_bounds {precN prec'N bx shN M : Nat} {z : Int}
    (hMdef : M = arfSqrtWorkLimbs bx precN) (hM5 : 5 ≤ M) (hMlim : M ≤ biOpLimbLimit / 2)
    (hpDivEq : prec'N / 64 = precN / 64) (hbxLe : biLimbs z ≤ bx)
    (hshLeN : shN ≤ 2 * (prec'N + 2) + 1) : arfShlLimbs (biLimbs z) shN ≤ M - 2 ∧
    ∀ zu : Nat, biLimbs (zu : Int) ≤ M - 2 → natBitLen zu < 2 ^ 30 ∧
      (natBitLen zu + 1) / 2 ≤ 32 * M ∧ arfShlLimbs (biLimbs 1) ((natBitLen zu + 1) / 2) ≤ M := by
  have hnoutU : arfShlLimbs (biLimbs z) shN ≤ M - 2 := by
    have hdiv : shN / 64 ≤ 2 * (prec'N / 64) + 2 := by
      rw [Nat.mul_add, Nat.two_mul, Nat.add_assoc] at hshLeN
      have h2 := Nat.le_trans (Nat.div_le_div_right hshLeN) (nat_div_add_le (prec'N + prec'N) 5)
      rw [show 5 / 64 = 0 from rfl, Nat.add_zero] at h2
      have h3 := Nat.le_trans h2 (Nat.add_le_add_right (nat_div_add_le prec'N prec'N) 1)
      rwa [← Nat.two_mul, Nat.add_assoc] at h3
    have h4 := Nat.le_trans (arfShlLimbs_le _ _)
      (Nat.add_le_add_right (Nat.add_le_add hbxLe hdiv) 1)
    rw [Nat.add_assoc bx, Nat.add_assoc, show 2 + 1 = 3 from rfl, ← Nat.add_assoc] at h4
    refine Nat.le_sub_of_add_le ?_; have h5 := Nat.add_le_add_right h4 2
    rw [Nat.add_assoc, show 3 + 2 = 5 from rfl, hpDivEq] at h5; exact hMdef ▸ h5
  refine ⟨hnoutU, fun zu hlimU2 => ?_⟩
  have hbuLe : natBitLen zu ≤ 64 * (M - 2) := Nat.le_trans
    (by simpa using natBitLen_le_64_mul_biLimbs (zu : Int)) (Nat.mul_le_mul_left 64 hlimU2)
  have hbuLt64 : natBitLen zu < 2 ^ 30 := Nat.lt_of_le_of_lt hbuLe (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 64 (Nat.le_trans (Nat.sub_le M 2) hMlim)) (d_true rfl))
  let k := (natBitLen zu + 1) / 2; have hM2 : 2 ≤ M := Nat.le_trans (d_true rfl) hM5
  have hkLe : k ≤ 32 * (M - 2) + 1 := by
    have h1 : k ≤ (64 * (M - 2) + 1) / 2 := Nat.div_le_div_right (Nat.add_le_add_right hbuLe 1)
    have h2 : (64 * (M - 2) + 1) / 2 = 32 * (M - 2) := by
      rw [show 64 * (M - 2) = 2 * (32 * (M - 2)) from by rw [← Nat.mul_assoc],
        Nat.mul_add_div (d_true rfl)]; rfl
    exact Nat.le_succ_of_le (h2 ▸ h1)
  have hkLe32M : k ≤ 32 * M := by
    have heq : 32 * (M - 2) + 64 = 32 * M := by
      rw [show (64 : Nat) = 32 * 2 from rfl, ← Nat.mul_add, Nat.sub_add_cancel hM2]
    exact Nat.le_trans hkLe (Nat.le_trans (Nat.add_le_add_left (d_true rfl) _) (Nat.le_of_eq heq))
  have hnoutS : arfShlLimbs (biLimbs 1) k ≤ M := by
    rw [biLimbs_one]
    have hdiv : k / 64 ≤ M - 2 := nat_mul_div64_le _ _ (Nat.le_trans hkLe (by
      have hM3 : 1 ≤ M - 2 := Nat.le_sub_of_add_le (Nat.le_trans (d_true rfl) hM5)
      have h := Nat.add_le_add_left
        (Nat.le_trans (d_true rfl : 1 ≤ 32 * 1) (Nat.mul_le_mul_left 32 hM3)) (32 * (M - 2))
      rwa [← Nat.add_mul] at h))
    have h2 := Nat.le_trans (arfShlLimbs_le 1 k)
      (Nat.add_le_add_right (Nat.add_le_add_left hdiv 1) 1)
    exact (by rw [Nat.add_comm 1, Nat.add_assoc, show 1 + 1 = 2 from rfl,
      Nat.sub_add_cancel hM2] : 1 + (M - 2) + 1 = M) ▸ h2
  exact ⟨hbuLt64, hkLe32M, hnoutS⟩
theorem ArfOpsBase.region_merge_k {scrPtr : BitVec 64} {scrCap k : Nat} {P : Mem 64 → Prop}
    {m : Mem 64} (hk : k ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (region scrPtr k ⋆ region (scrPtr + BitVec.ofNat 64 k) (scrCap - k) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  have heq : k + (scrCap - k) = scrCap := Nat.add_sub_of_le hk
  have h := region_merge_step (a := k) (b := scrCap - k)
    (heq.symm ▸ Nat.le_of_lt (Nat.lt_trans hcap (d_true rfl))) hm
  rwa [heq] at h
@[expose] def ArfOpsBase.ctxStoreRetExpr (ctx scrPtr : BitVec 64) (scrCap : Nat)
    (rc : Arg Val i64) : Expr Val Cont [i64] :=
  .let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p =>
  .store (Arg.var (t := i64) scrPtr) (Arg.var p.1)
  (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p =>
   .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p.1) (.ret (rc, ())))
@[expose] def ArfOpsBase.roundAddErrExpr
    (ctx poolPtr scrPtr res err pErnd pEprev h re prec' : BitVec 64)
    (scrCap : Nat) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "arf_set_round_fmpz_err"
    (Arg.var poolPtr, Arg.var res, Arg.var pErnd, Arg.var h, Arg.var re, Arg.var prec', ()) fun r =>
  .group (sig := [[]]) (fun _ => .cons (fun _ => ctxStoreRetExpr ctx scrPtr scrCap (Arg.var r.1))
    .nil) fun Js =>
  .let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0)) fun p =>
  .jnz (Arg.var p.1) (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
    (Arg.var err, Arg.var pErnd, Arg.var pEprev, ()) fun _ => .jump Js.1 ()) (.jump Js.1 ())
theorem ArfOpsBase.wp_ld {Γ : Env} {t : Ty} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩
theorem ArfOpsBase.wp_store2_ret_and {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ctx v1 v2 : BitVec 64} {a : Arg Val i64}
    (h : storeOk m i64 (ctx + 8#64) ∧
      storeOk (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) ∧
      Q (a.val, ()) (storeMem (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) v2)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p1 =>
      .store (t := i64) (Arg.var v1) (Arg.var p1.1)
        (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p2 =>
        .store (t := i64) (Arg.var v2) (Arg.var p2.1) (.ret (a, ())))) m := by
  fsteps_straight; exact ⟨h.1, by fsteps_straight; exact ⟨h.2.1, by fsteps_straight; exact h.2.2⟩⟩
theorem ArfOpsBase.wp_mag_zero_k {Γ} {rs : List Ty} {Q : Post rs} {X m p R}
    {k : Tup Val [] → Expr Val Cont rs} (h : Γ.Has "mag_zero" magZeroSpec)
    (hm : (MagSlot p ⋆ R) m) (hk : ∀ m', (MagAt p (some 0) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "mag_zero" (.var p, ()) k) m :=
  wp_call_spec h ⟨R, hm, hk⟩
theorem ArfOpsBase.wp_mag_inf_k {Γ} {rs : List Ty} {Q : Post rs} {X m p R}
    {k : Tup Val [] → Expr Val Cont rs} (h : Γ.Has "mag_inf" magInfSpec)
    (hm : (MagSlot p ⋆ R) m) (hk : ∀ m', (MagAt p none ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "mag_inf" (.var p, ()) k) m :=
  wp_call_spec h ⟨R, hm, hk⟩
theorem ArfOpsBase.wp_mag_ui2exp_k {Γ} {rs : List Ty} {Q : Post rs} {X m p} {e : BitVec 64} {R}
    {k : Tup Val [] → Expr Val Cont rs} (h : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hm : (MagSlot p ⋆ R) m)
    (hk : ∀ v m', magLe (some (dyadicVal 1 e.toInt)) v → (MagAt p v ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "mag_set_ui_2exp_si"
      (.var p, .imm 1, .var e, ()) k) m := wp_call_spec h ⟨R, hm, fun v m' hle _ => hk v m' hle⟩
theorem ArfOpsBase.wp_arf_const_mag_inf {Γ} {Q : Post [i64]} {X m fn v res err} {st : PoolState} {R}
    (hArf : Γ.Has fn (arfConstSetSpec v)) (hMag : Γ.Has "mag_inf" magInfSpec) (hwf : st.Wf)
    (hm : (ArfSlot res ⋆ MagSlot err ⋆ R) m)
    (hQ : ∀ m', (ArfAt st res v ⋆ MagAt err none ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) fn (.var res, ()) fun _ =>
      .call (as := [i64]) (bs := []) "mag_inf" (.var err, ()) fun _ => .ret (.imm 1, ())) m :=
  wp_call_spec hArf ⟨st, MagSlot err ⋆ R, hwf, fperm% hm, fun _ hm1 =>
    wp_call_spec hMag ⟨ArfAt st res v ⋆ R, fperm% hm1, fun m2 hm2 => hQ m2 (fperm% hm2)⟩⟩
theorem ArfOpsBase.wp_arf_zero_mag_zero {Γ} {Q : Post [i64]} {X m res err} {st : PoolState} {R}
    (hZero : Γ.Has "arf_zero" arfZeroSpec) (hMag : Γ.Has "mag_zero" magZeroSpec) (hwf : st.Wf)
    (hm : (ArfSlot res ⋆ MagSlot err ⋆ R) m)
    (hQ : ∀ m', (ArfAt st res (.finite 0) ⋆ MagAt err (some 0) ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "arf_zero" (.var res, ()) fun _ =>
      .call (as := [i64]) (bs := []) "mag_zero" (.var err, ()) fun _ => .ret (.imm 1, ())) m :=
  wp_call_spec hZero ⟨st, MagSlot err ⋆ R, hwf, fperm% hm, fun _ hm1 =>
    wp_call_spec hMag ⟨ArfAt st res (.finite 0) ⋆ R, fperm% hm1, fun m2 hm2 => hQ m2 (fperm% hm2)⟩⟩
theorem ArfOpsBase.wp_bi_bitlen_k {Γ} {rs : List Ty} {Q : Post rs} {X m pool a} {st : PoolState}
    {z : Int} {R} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec) (hwf : st.Wf) (hd : BigInt.Denotes st a z)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (natBitLen z.natAbs), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "arf_bi_bitlen" (.var pool, .var a, ()) k) m :=
  wp_call_spec h ⟨st, z, R, hwf, hd, hm, hk⟩
theorem ArfOpsBase.wp_bi_is_neg_k {Γ} {rs : List Ty} {Q : Post rs} {X m pool a} {st : PoolState}
    {z : Int} {R} {k : Tup Val [i64] → Expr Val Cont rs} (h : Γ.Has "bi_is_neg" biIsNegSpec)
    (hwf : st.Wf) (hd : BigInt.Denotes st a z) (hm : (BiPool.At pool st ⋆ R) m)
    (hk : wp Γ Q X (k (if z < 0 then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "bi_is_neg" (.var pool, .var a, ()) k) m :=
  wp_call_spec h ⟨st, z, R, hwf, hd, hm, hk⟩
theorem ArfOpsBase.wp_arf_sgn_k {Γ} {rs : List Ty} {Q : Post rs} {X m pool x} {st : PoolState}
    {vx : ArfVal} {R} {k : Tup Val [i64] → Expr Val Cont rs} (h : Γ.Has "arf_sgn" arfSgnSpec)
    (hwf : st.Wf) (hm : (BiPool.At pool st ⋆ ArfAt st x vx ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (arfSgnVal vx), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "arf_sgn" (.var pool, .var x, ()) k) m :=
  wp_call_spec h ⟨st, vx, R, hwf, hm, hk⟩
theorem ArfOpsBase.alloc2_ok_true {p1 p2 : BitVec 64} {ok1 ok2 : Bool}
    (hp1Nz : p1 ≠ 0#64) (hp2Nz : p2 ≠ 0#64)
    (h1F : ok1 = false → true = false ∨ p1 = 0#64) (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64) :
    ok2 = true := by
  cases h2 : ok2; rotate_left; · rfl
  rcases h2F h2 with h1 | h0; rotate_left; · exact absurd h0 hp2Nz
  rcases h1F h1 with h0 | h0; cases h0; exact absurd h0 hp1Nz
theorem ArfOpsBase.arf_sqrt_restore_repack {ctx poolPtr scrPtr x xm xe xsp : BitVec 64}
    {scrCap : Nat} {st stF : PoolState} {vx : ArfVal} {P : Mem 64 → Prop} {m : Mem 64}
    (h32 : 32 ≤ scrCap) (hcap : scrCap < 2 ^ 58) (hExt : st.Extends stF)
    (hwfX : ArfWord.Wf st xm xe xsp vx)
    (hm : (BiPool.At poolPtr stF ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
      cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
      region (scrPtr + 32#64) (scrCap - 32) ⋆
      cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (ArbCtxAt ctx stF scrPtr scrCap ⋆ ArfAt stF x vx ⋆ P)
      (storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
  have hsp32 : region scrPtr 32 = (region scrPtr 16 ⋆ region (scrPtr + 16#64) 16) :=
    (show (32 : Nat) = 16 + 16 by decide) ▸ region_split (d_true rfl)
  have h1 := magSlot_to_region16_sep (fperm% hm : (MagSlot scrPtr ⋆ _) m)
  have h2 := magSlot_to_region16_sep (fperm% h1 : (MagSlot (scrPtr + 16#64) ⋆ _) m)
  have h3 : ((region scrPtr 16 ⋆ region (scrPtr + 16#64) 16) ⋆ _) m := fperm% h2; rw [← hsp32] at h3
  have h4 := region_merge_k (k := 32) h32 hcap (fperm% h3)
  obtain ⟨hok1, hok2, hctxF⟩ := arbCtx_restore_hdr (m := m) hcap (fperm% h4)
  exact ⟨hok1, hok2, fperm% (arfAt_pack (m := storeMem (storeMem m i64 (ctx + 8#64) scrPtr)
    i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExt hwfX) (fperm% hctxF))⟩
theorem arf_get_mag_lower_wp (Γ : Env) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec) (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec) :
    ∀ xs m Q X, arfGetMagLowerSpec xs m Q X → Func.wp Γ arf_get_mag_lower.body xs m Q X := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_get_mag_lower, arf_get_mag_lower_body]
  obtain ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2, hdrop⟩ := arfAt_load_triple
    (fperm% hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ MagSlot res ⋆ R)) m)
  clear hdrop; fsteps_straight; refine wp_ld hld2 ?_; fbranch hnan hnnan
  · have hvn := (arfWord_wf_nan_iff hwfX).mp hnan; subst hvn
    exact wp_mag_zero_k hMagZero (fperm% hm) fun _ hm' => hQ (some 0) _ (magLe_none _) (fperm% hm')
  fsteps_straight; refine wp_ld hld2 ?_; fbranch hnf hf
  · have hopt : vx.absMagOpt = none := by
      cases vx with | finite _ => exact absurd hwfX.1 hnf | _ => rfl
    exact wp_mag_inf_k hMagInf (fperm% hm) fun _ hm' =>
      hQ none _ (by rw [hopt]; trivial) (fperm% hm')
  obtain ⟨q, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hf
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  fsteps_straight; refine wp_ld hld0 ?_; fbranch hm1 hmNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hm1
    exact wp_mag_zero_k hMagZero (fperm% hm) fun _ hm' =>
      hQ (some 0) _ (by rw [hz0, dyadicVal_zero_mant]; exact Rat.le_refl) (fperm% hm')
  have hzNe : z ≠ 0 := fun h0 => hmNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hblLt := arf_op_bitlen_lt hden; fsteps_straight; refine wp_ld hld0 ?_
  refine wp_bi_bitlen_k hBitlen hwf hden (fperm% hm) ?_
  fsteps_straight; refine wp_ld hld0 ?_; refine wp_call_spec hTop64 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, _, hwf, hden, fperm% hm, fun top sticky _ htopNz => ?_⟩; dsimp only
  obtain ⟨h63, _, hsm, hbg⟩ := htopNz hzNe
  obtain ⟨hmLo, hmHi, hleAbs, _, _⟩ := arf_top30_mag_bounds hzNe xe.toInt h63 hsm hbg
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight
  have hmBvN : (top >>> (34 : Nat)).toNat = top.toNat / 2 ^ 34 := bv64_shr_toNat_eq top 34
  have heI := arf_op_exp_add_bl helo hehi hblLt
  fbranch heLt heGeMin
  · exact wp_mag_zero_k hMagZero (fperm% hm) fun _ hm' =>
      hQ (some 0) _ Rat.abs_nonneg (fperm% hm')
  have heLo : -magExpBound ≤ (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt := by
    rw [bv64_val_neg_bound_toInt] at heGeMin; exact heGeMin
  fbranch heGt heLeMax
  · rw [heI] at heGt
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit (1073741823 : BitVec 64)
      (288230376151711744 : BitVec 64) magLimbMax_wf_overflow (fperm% hm : (MagSlot res ⋆ _) m)
    fsteps_straight; rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok0, ?_⟩
    fsteps_straight; rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok1, ?_⟩; fsteps_straight
    refine hQ _ _ ?_ (fperm% hm')
    rw [magLimbMax_val_overflow]; simp only [ArfVal.absMagOpt, magLe]
    exact Rat.le_trans (Rat.le_of_lt (magVal_lt_of_exp_lt (xm := magLimbTop - 1)
      (ym := top.toNat / 2 ^ 34) (xe := magExpBound)
      (ye := xe.toInt + (natBitLen z.natAbs : Int)) (d_true rfl) hmLo heGt)) hleAbs
  · have heHi' : (xe + BitVec.ofNat 64 (natBitLen z.natAbs)).toInt ≤ magExpBound := heLeMax
    obtain ⟨hwfM, hvalM⟩ := magWord_wf_val_of_norm (man := top >>> (34 : Nat))
      (exp := xe + BitVec.ofNat 64 (natBitLen z.natAbs))
      (by rw [hmBvN]; exact hmLo) (by rw [hmBvN]; exact hmHi) heLo heHi'
    obtain ⟨hok0, hok1, hm'⟩ := magSlot_store_pair_kit (top >>> (34 : Nat))
      (xe + BitVec.ofNat 64 (natBitLen z.natAbs)) hwfM (fperm% hm : (MagSlot res ⋆ _) m)
    fsteps_straight; rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok0, ?_⟩
    fsteps_straight; rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok1, ?_⟩; fsteps_straight
    refine hQ _ _ (by rw [hvalM, hmBvN, heI]; exact hleAbs) (fperm% hm')

theorem arf_get_si_floor_wp (Γ : Env) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec) :
    ∀ xs m Q X, arfGetSiFloorSpec xs m Q X → Func.wp Γ arf_get_si_floor.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, bx, R, hwf, hbx, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, arf_get_si_floor, arf_get_si_floor_body]
  obtain ⟨xm, xe, xsp, hwfX, hld0, hld1, hld2, hdrop⟩ := arfAt_load_triple
    (fperm% hm : (ArfAt st x vx ⋆ (BiPool.At pool st ⋆ R)) m); clear hdrop
  have hlen0 : st.len ≤ st.len + bx + 1 := Nat.le_trans (Nat.le_add_right st.len bx) (Nat.le_succ _)
  fsteps_straight; refine wp_ld hld2 ?_; fbranch hnan _h
  · fsteps_straight; have hvn := (arfWord_wf_nan_iff hwfX).mp hnan; subst hvn
    exact hQ _ st m hwf (PoolState.Extends.refl st) hlen0 (fun _ h => nomatch h) hm
  fsteps_straight; refine wp_ld hld2 ?_; fbranch hpi _h
  · fsteps_straight; cases vx with
    | posInf => exact hQ _ st m hwf (PoolState.Extends.refl st) hlen0 (fun _ h => nomatch h) hm
    | _ => exact absurd (hpi.symm.trans hwfX.1) (d_true rfl)
  fsteps_straight; refine wp_ld hld2 ?_; fbranch hni _h
  · fsteps_straight; cases vx with
    | negInf => exact hQ _ st m hwf (PoolState.Extends.refl st) hlen0 (fun _ h => nomatch h) hm
    | _ => exact absurd (hni.symm.trans hwfX.1) (d_true rfl)
  obtain ⟨q, rfl⟩ : ∃ q, vx = .finite q := by
    cases vx with | finite q => exact ⟨q, rfl⟩ | _ => exact absurd hwfX.1 ‹_›
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  fsteps_straight; refine wp_ld hld0 ?_; fbranch hx0 hxNz
  · fsteps_straight; have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    exact hQ _ st m hwf (PoolState.Extends.refl st) hlen0
      (fun q' hq _ _ => by cases hq; rw [hz0, dyadicVal_zero_mant]; decide) hm
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hblz : biLimbs z ≤ bx := arfLimbsLe_extract hbx hld0 hden
  have hmeI := arf_op_exp_add_bl helo hehi (arf_op_bitlen_lt hden)
  fsteps_straight; refine wp_ld hld0 ?_; refine wp_bi_is_neg_k hIsNeg hwf hden (fperm% hm) ?_
  fsteps_straight; refine wp_ld hld0 ?_; refine wp_bi_bitlen_k hBitlen hwf hden (fperm% hm) ?_
  fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight; fbranch hmeGt60 hmeLe60
  · rw [hmeI] at hmeGt60
    fjoin_vars (inv := fun rc ml => m = ml ∧
      (∀ q' : Rat, ArfVal.finite (dyadicVal z xe.toInt) = .finite q' →
        -(2 ^ 60 : Int) ≤ q'.floor → q'.floor ≤ (2 ^ 60 : Int) → rc.toInt = q'.floor))
    · rintro ⟨rfl, hrc⟩; fsteps_straight
      exact hQ rc st m hwf (PoolState.Extends.refl st) hlen0 hrc hm
    · fbranch hneg hnn
      · have hzLt : z < 0 := Decidable.byContradiction fun h => by simp [h] at hneg
        fsteps_straight; exact hJ _ m ⟨rfl, fun q' hq hlo hhi => by
          cases hq; rw [arf_get_si_floor_large_clamp hzNe hmeGt60 hlo hhi]; simp [hzLt]⟩
      · have hzNlt : ¬ z < 0 := fun h => by simp [h] at hnn
        fsteps_straight; exact hJ _ m ⟨rfl, fun q' hq hlo hhi => by
          cases hq; rw [arf_get_si_floor_large_clamp hzNe hmeGt60 hlo hhi]; simp [hzNlt]⟩
  rw [hmeI] at hmeLe60; fbranch hmeLe0 hmeGt0
  · rw [hmeI] at hmeLe0
    fjoin_vars (inv := fun rc32 ml => m = ml ∧
      (∀ q' : Rat, ArfVal.finite (dyadicVal z xe.toInt) = .finite q' →
        -(2 ^ 60 : Int) ≤ q'.floor → q'.floor ≤ (2 ^ 60 : Int) →
          (BitVec.signExtend 64 rc32).toInt = q'.floor))
    · rintro ⟨rfl, hrc⟩; fsteps_straight
      exact hQ (BitVec.signExtend 64 rc32) st m hwf (PoolState.Extends.refl st) hlen0 hrc hm
    · fbranch hneg hnn
      · have hzLt : z < 0 := Decidable.byContradiction fun h => by simp [h] at hneg
        fsteps_straight; exact hJ _ m ⟨rfl, fun q' hq _ _ => by
          cases hq; rw [arf_get_si_floor_small_eq hzNe hmeLe0]; simp [hzLt]⟩
      · have hzNlt : ¬ z < 0 := fun h => by simp [h] at hnn
        fsteps_straight; exact hJ _ m ⟨rfl, fun q' hq _ _ => by
          cases hq; rw [arf_get_si_floor_small_eq hzNe hmeLe0]; simp [hzNlt]⟩
  rw [hmeI] at hmeGt0; fsteps_straight; refine wp_ld hld1 ?_; fbranch heGe0 heLt0
  · have hxeEq : (xe.toNat : Int) = xe.toInt := bv64_toNat_of_toInt_nn heGe0
    have hsum60 : xe.toNat + natBitLen z.natAbs ≤ 60 :=
      Int.ofNat_le.mp (by rw [Int.natCast_add, hxeEq]; exact hmeLe60)
    have hxe60 : xe.toNat ≤ 60 := Nat.le_trans (Nat.le_add_right _ _) hsum60
    have hzLt60 := natBitLen_le_iff.mp (Nat.le_trans (Nat.le_add_left _ _) hsum60)
    have hi : isInlineInt z := by
      unfold isInlineInt
      have habs : (z.natAbs : Int) < 2 ^ 62 := Int.ofNat_lt.mpr (Nat.lt_trans hzLt60 (d_true rfl))
      by_cases hz : 0 ≤ z
      · rw [Int.natAbs_of_nonneg hz] at habs; exact ⟨Int.le_trans (d_true rfl) hz, habs⟩
      · rw [int_natAbs_of_neg (Int.not_le.mp hz)] at habs
        have h1 := Int.neg_le_neg (Int.le_of_lt habs); rw [Int.neg_neg] at h1
        exact ⟨h1, Int.lt_trans (Int.not_le.mp hz) (d_true rfl)⟩
    have hxmEq : xm = encodeInline z := hden.elim (fun h => h.2) (fun h => absurd hi h.1)
    have hmag := encodeInline_mag hi; dsimp only at hmag; unfold biSignBit at hmag
    have hfit60 : z.natAbs * 2 ^ xe.toNat < 2 ^ 60 := by
      have hm := Nat.mul_lt_mul_of_pos_right (natBitLen_lt_pow z.natAbs) (Nat.two_pow_pos xe.toNat)
      rw [← Nat.pow_add] at hm
      exact Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (d_true rfl) (Nat.add_comm _ _ ▸ hsum60))
    have hdyEq : dyadicVal z xe.toInt = ((z * ((2 ^ xe.toNat : Nat) : Int) : Int) : Rat) := by
      rw [dyadicVal_eq_mul_zpow, Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow,
        ← hxeEq, Rat.zpow_natCast]; rfl
    have hflEq : (dyadicVal z xe.toInt).floor = z * ((2 ^ xe.toNat : Nat) : Int) := by
      rw [hdyEq]; exact (rat_floor_eq_iff _ _).mpr
        ⟨Rat.le_refl, Rat.intCast_lt_intCast.mpr (Int.lt_add_one_iff.mpr (Int.le_refl _))⟩
    fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight; refine wp_ld hld0 ?_
    fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
    fjoin_vars (inv := fun mag ml => m = ml ∧ mag = BitVec.ofNat 64 z.natAbs)
    · rintro ⟨rfl, rfl⟩; have hzLt64 : z.natAbs < 2 ^ 64 := Nat.lt_trans hzLt60 (d_true rfl)
      have hvN : (BitVec.ofNat 64 z.natAbs <<< (xe.toNat % 64)).toNat =
          z.natAbs * 2 ^ xe.toNat := by
        rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hxe60 (d_true rfl)),
          bv64_shl_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzLt64]
                                exact Nat.lt_trans hfit60 (d_true rfl)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzLt64]
      have hvLt63 : (BitVec.ofNat 64 z.natAbs <<< (xe.toNat % 64)).toNat < 2 ^ 63 :=
        hvN ▸ Nat.lt_trans hfit60 (d_true rfl)
      fsteps_straight
      fjoin_vars (inv := fun rc ml => m = ml ∧ rc.toInt = z * ((2 ^ xe.toNat : Nat) : Int))
      · rintro ⟨rfl, hrcI⟩; fsteps_straight
        exact hQ rc st m hwf (PoolState.Extends.refl st) hlen0
          (fun q' hq _ _ => by cases hq; rw [hflEq, hrcI]) hm
      · fbranch hneg hnn
        · have hzLt : z < 0 := Decidable.byContradiction fun h => by simp [h] at hneg
          fsteps_straight; refine hJ _ m ⟨rfl, ?_⟩; have h0I : (0 : BitVec 64).toInt = 0 := rfl
          have hshI : (BitVec.ofNat 64 z.natAbs <<< (xe.toNat % 64)).toInt =
              ((z.natAbs * 2 ^ xe.toNat : Nat) : Int) :=
            (bv64_toInt_eq_toNat_of_lt hvLt63).trans (congrArg _ hvN)
          rw [bv64_toInt_sub_small
            (by rw [h0I, hshI, Int.zero_sub]; exact Int.neg_le_neg (Int.le_of_lt
                  (Int.ofNat_lt.mpr (Nat.lt_trans hfit60 (d_true rfl)))))
            (by rw [h0I, hshI, Int.zero_sub]; exact Int.lt_of_le_of_lt
                  (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (d_true rfl)),
            h0I, hshI, Int.zero_sub, Int.natCast_mul, ← Int.neg_mul, int_natAbs_of_neg hzLt,
            Int.neg_neg]
        · have hzNn : 0 ≤ z := Int.not_lt.mp fun h => by simp [h] at hnn
          fsteps_straight; refine hJ _ m ⟨rfl, ?_⟩
          rw [bv64_toInt_eq_toNat_of_lt hvLt63, hvN, Int.natCast_mul, Int.natAbs_of_nonneg hzNn]
    · fbranch hneg hnn
      · have hzLt : z < 0 := Decidable.byContradiction fun h => by simp [h] at hneg
        fsteps_straight; exact hJ _ m ⟨rfl, by rw [hxmEq]; simpa [hzLt] using hmag⟩
      · have hzNn : ¬ z < 0 := fun h => by simp [h] at hnn
        fsteps_straight; exact hJ _ m ⟨rfl, by rw [hxmEq]; simpa [hzNn] using hmag⟩
  · have h0subI : (0#64 - xe).toInt = -xe.toInt := by
      rw [bv64_toInt_sub_small (by rw [bv64_zero_toInt, Int.zero_sub]
                                   exact Int.le_trans (d_true rfl) (Int.neg_le_neg hehi))
        (by rw [bv64_zero_toInt, Int.zero_sub]; have h := Int.neg_le_neg helo
            rw [Int.neg_neg] at h; exact Int.lt_of_le_of_lt h (d_true rfl)),
        bv64_zero_toInt, Int.zero_sub]
    have hshN : ((0#64 - xe).toNat : Int) = -xe.toInt :=
      (bv64_toNat_of_toInt_nn (h0subI ▸ Int.le_of_lt (Int.neg_pos.mpr heLt0))).trans h0subI
    have hshNz : 0#64 - xe ≠ 0#64 := fun h => by
      have h0 := congrArg (fun b : BitVec 64 => (b.toNat : Int)) h
      rw [hshN] at h0; exact Int.ne_of_gt (Int.neg_pos.mpr heLt0) h0
    fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight; refine wp_ld hld0 ?_; fsteps_straight
    refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
    refine ⟨st, z, ArfAt st x _ ⋆ R, hwf, hden,
      fun _ _ _ => Nat.le_trans (Nat.add_le_add_right hblz 1) hfree, fperm% hm,
      fun q _ st1 m1 hwf1 hExt1 hlen1 hnonOom hqSpec hm1 => ?_⟩; dsimp only
    have hqNz : q ≠ 0#64 := hnonOom hzNe hshNz
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hblz) 1) hscr)
    obtain ⟨zq, hdenQ, _, _, _, _, hqFloor, _⟩ := hqSpec.resolve_left hqNz
    have hflEq : (dyadicVal z xe.toInt).floor = zq := by
      have hfl := dyadicVal_floor_neg_exp z (0#64 - xe).toNat
      have heEq : -((0#64 - xe).toNat : Int) = xe.toInt := by rw [hshN, Int.neg_neg]
      rw [heEq] at hfl; exact hfl.trans (hqFloor rfl).symm
    have hqBound : -(2 ^ 60 : Int) ≤ zq ∧ zq ≤ (2 ^ 60 : Int) :=
      hflEq ▸ arf_get_si_floor_bound60 hmeLe60
    have hqInl : isInlineInt zq :=
      ⟨Int.le_trans (d_true rfl) hqBound.1, Int.lt_of_le_of_lt hqBound.2 (d_true rfl)⟩
    have hqAnd1 : (q &&& 1#64) = 1#64 := BigInt.Denotes.and1_eq_one_of_inline hdenQ hqInl
    refine wp_join0_same (q = 0#64 ∨ (q &&& 1#64) = 0#64) (fun _ hbad => by
      rcases hbad with h | h; exact absurd h hqNz; rw [hqAnd1] at h; exact absurd h (d_true rfl))
      fun Jb hJb => ?_
    fbranch h0 _h; · fsteps_straight; exact hJb (Or.inl h0)
    fbranch hev _h; · fsteps_straight; exact hJb (Or.inr hev)
    have hqEnc : q = encodeInline zq := hdenQ.elim (fun h => h.2) (fun h => absurd hqInl h.1)
    have hsx := encodeInline_sx hqInl; unfold biSignBit at hsx
    have hqNeOom : q ≠ biOom := hqNz; simp only [hqNeOom, ↓reduceIte] at hlen1
    have hm1' := hm1; fsep_apply [ArfAt.mono (p := x) hExt1] at hm1'; fsteps_straight
    refine hQ _ st1 m1 hwf1 hExt1
      (Nat.le_trans hlen1 (Nat.add_le_add_right (Nat.add_le_add_left hblz st.len) 1))
      (fun q' hq _ _ => ?_) (fperm% hm1')
    cases hq; rw [hflEq, hqEnc, show (encodeInline zq >>> (1 : Nat)) = encodeInline zq >>> 1#64
      from rfl, show (9223372036854775808 : BitVec 64) = 9223372036854775808#64 from rfl,
      hsx, BitVec.toInt_ofInt, Int.bmod_eq_of_le (Int.le_trans (d_true rfl) hqBound.1)
        (Int.lt_of_le_of_lt hqBound.2 (d_true rfl))]

/-! ## 5. `arf_sub_err_wp`, `arf_mul_err_wp`, `arf_div_err_wp`,
`arf_set_fmpq_err_wp`, `arf_sqrt_err_wp` -/

theorem arf_sub_err_wp (Γ : Env) (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNeg : Γ.Has "arf_neg" arfNegSpec) (hAdd : Γ.Has "arf_add_err" arfAddErrSpec) :
    ∀ xs m Q X, arfSubErrSpec xs m Q X → Func.wp Γ arf_sub_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, hscrPos, hscrFit, hbx, hby,
      ⟨hprecMax, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_sub_err, arf_sub_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (fperm% hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hmXYu⟩ := arfAt_unpack (fperm% hmXu : (ArfAt st y vy ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (fperm% hmXYu)
  have hldy0 : loadVal m i64 y = some ym := loadVal_cell64 (fperm% hmXYu)
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  let yCells := cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_; fsteps_straight
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap,
    BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ yCells ⋆ R,
    hcap58, hscrPos, hscrFit, by dsimp only [xCells, yCells]; fperm hmXYu, fun ny m1 hny => ?_⟩
  dsimp only; rcases hny with ⟨rfl, hm1⟩ | ⟨hnyEq, hnyNz, h24Le, hm1⟩
  · fguard; fsteps_straight
    have h2 := arfAt_pack (m := m1) hwfY (fperm% (arfAt_pack (m := m1) hwfX
      (by dsimp only [xCells] at hm1; fperm hm1)))
    exact (hQ 0#64 st .nan none m1 (Or.inl rfl) hwf (PoolState.Extends.refl st)
      (Nat.le_add_right _ _)).2 rfl (fperm% (arbCtx_pack (m := m1) hcap58 (fperm% h2)))
  rcases hnyEq.symm with rfl
  have hal24 : (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
      24 := d_true rfl
  rw [hal24] at h24Le hm1; fbranch h0 _h; · exact absurd h0 hnyNz
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm1)) ?_; fsteps_straight
  have hby1 : ArfLimbsLe st m1 y by_ := arfLimbsLe_mono_ext (PoolState.Extends.refl st) hldy0
    (loadVal_cell64 (by dsimp only [yCells] at hm1; fperm hm1)) ⟨ye, ysp, hwfY⟩ hby
  have hm1Slot : (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆ ArfAt st y vy ⋆
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
       cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆
       region (scrPtr + 24#64) (scrCap - 24) ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ R)) m1 := by
    have hslot := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
      (fperm% hm1 : (region scrPtr 24 ⋆ _) m1)
    have hyP := arfAt_pack (m := m1) hwfY (fperm% hslot); dsimp only [xCells]; fperm hyP
  refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, by_, _, hwf, hby1,
    Nat.le_trans (Nat.le_add_right (by_ + 1) (arfAddCost bx by_)) hfree, hm1Slot,
    fun rc1 st1 m2 _ hwf1 hExt1 hlen1 => ?_⟩
  constructor
  · intro h1 hnyLimbs hm2; subst h1; dsimp only; fbranch h0' _h; · exact absurd h0' (d_true rfl)
    have hbx2 : ArfLimbsLe st1 m2 x bx := arfLimbsLe_mono_ext hExt1 hldx0
      (loadVal_cell64 (by dsimp only [xCells] at hm2; fperm hm2)) ⟨xe, xsp, hwfX⟩ hbx
    obtain ⟨hscrPos2, hscrFit2, hcapSub2⟩ := bv64_add_k_fit h24Le hcap58 hscrPos hscrFit
    have hxP := arfAt_pack (m := m2) (ArfWord.Wf.mono hExt1 hwfX)
      (by dsimp only [xCells] at hm2; fperm hm2)
    have hctx2 := arbCtx_pack (m := m2) (cap := scrCap - 24) hcapSub2 (fperm% hxP :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆
        BiPool.At poolPtr st1 ⋆ region (scrPtr + 24#64) (scrCap - 24) ⋆ _) m2)
    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, scrPtr + 24#64, scrCap - 24, bx, by_, vx, vy.neg, ArfAt st1 y vy ⋆ R,
      hwf1, hscrPos2, hscrFit2, hbx2, hnyLimbs,
      ⟨hprecMax, pool_free_mono hExt1 (Nat.add_comm _ _ ▸ hfree) (Nat.add_assoc _ _ _ ▸ hlen1),
        by rw [hExt1.2.2.2.1]; exact hscr⟩, fperm% hctx2,
      fun rc2 st2 vr er m3 _ hwf2 hExt2 hlen2 => ?_⟩
    have hrest : ∀ {P mX},
        (ArbCtxAt ctx st2 (scrPtr + 24#64) (scrCap - 24) ⋆ ArfAt st2 scrPtr vy.neg ⋆ P) mX →
        storeOk mX i64 (ctx + 8#64) ∧
        storeOk (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
        (ArbCtxAt ctx st2 scrPtr scrCap ⋆ P)
          (storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
            (BitVec.ofNat 64 scrCap)) := fun {P} {mX} hmX => by
      obtain ⟨pp, _, hmXu⟩ := arbCtx_unpack (fperm% hmX :
        (ArbCtxAt ctx st2 (scrPtr + 24#64) (scrCap - 24) ⋆ _) mX)
      have h1 := arfAt_to_region24_sep (fperm% hmXu : (ArfAt st2 scrPtr _ ⋆ _) mX)
      have h2 := region_merge_k (k := 24) h24Le hcap58
        (fperm% h1 : (region scrPtr 24 ⋆ region (scrPtr + 24#64) (scrCap - 24) ⋆ _) mX)
      obtain ⟨hok1, hok2, hctx⟩ := arbCtx_restore_hdr (m := mX) hcap58 (fperm% h2)
      exact ⟨hok1, hok2, fperm% hctx⟩
    have hlen12 : st2.len ≤ st.len + arfSubCost bx by_ := by
      dsimp only at hlen2 ⊢; unfold arfSubCost
      exact Nat.le_trans hlen2
        (Nat.le_trans (Nat.add_le_add_right hlen1 _) (Nat.le_of_eq (by ac_rfl)))
    constructor
    · intro h1 hcov hm3; subst h1; dsimp only
      have hm3y := hm3; fsep_apply [ArfAt.mono (p := y) hExt2] at hm3y
      obtain ⟨hok1, hok2, hctxF⟩ := hrest (mX := m3)
        (P := ArfAt st2 res vr ⋆ MagAt err er ⋆ ArfAt st2 x vx ⋆ ArfAt st2 y vy ⋆ R) (fperm% hm3y)
      exact wp_store2_ret_and ⟨hok1, hok2, (hQ 1#64 st2 vr er _ (Or.inr rfl) hwf2
        (PoolState.Extends.trans hExt1 hExt2) hlen12).1 rfl
        (fun qx qy hqx hqy _ => by
          have h1 := hcov qx (-qy) hqx (by rw [hqy]; rfl) trivial
          dsimp only at h1 ⊢; rwa [← Rat.sub_eq_add_neg] at h1) (fperm% hctxF)⟩
    · intro h0 hm3; subst h0; dsimp only
      have hm3y := hm3; fsep_apply [ArfAt.mono (p := y) hExt2] at hm3y
      obtain ⟨hok1, hok2, hctxF⟩ := hrest (mX := m3)
        (P := ArfSlot res ⋆ MagSlot err ⋆ ArfAt st2 x vx ⋆ ArfAt st2 y vy ⋆ R) (fperm% hm3y)
      exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st2 vr er _ (Or.inl rfl) hwf2
        (PoolState.Extends.trans hExt1 hExt2) hlen12).2 rfl (fperm% hctxF)⟩
  · intro h0 hm2; subst h0; dsimp only; fguard
    have h1 := arfAt_pack (m := m2) (ArfWord.Wf.mono hExt1 hwfX)
      (by dsimp only [xCells] at hm2; fperm hm2)
    have h2 := arfSlot_to_region24_sep (fperm% h1 : (ArfSlot scrPtr ⋆ _) m2)
    have h3 := region_merge_k (k := 24) h24Le hcap58
      (fperm% h2 : (region scrPtr 24 ⋆ region (scrPtr + 24#64) (scrCap - 24) ⋆ _) m2)
    obtain ⟨hok1, hok2, hctx⟩ := arbCtx_restore_hdr (m := m2) hcap58 (fperm% h3)
    exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st1 .nan none _ (Or.inl rfl) hwf1 hExt1
      (by unfold arfSubCost; rw [← Nat.add_assoc]
          exact Nat.le_trans hlen1 (Nat.le_add_right _ _))).2 rfl (fperm% hctx)⟩

theorem arf_mul_err_wp (Γ : Env) (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec) (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec) (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hBiMul : Γ.Has "bi_mul" biMulSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfMulErrSpec xs m Q X → Func.wp Γ arf_mul_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, _, _, hbx, hby,
      ⟨hbxLim, hbyLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_mul_err, arf_mul_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2, hdrop1⟩ :=
    arfAt_load_triple (fperm% hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2, hdrop2⟩ :=
    arfAt_load_triple (fperm% hmU : (ArfAt st y vy ⋆ _) m)
  clear hdrop1 hdrop2; fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmU)) ?_
  refine wp_join0_same (vx = .nan ∨ vy = .nan) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; clear hmU
    exact wp_arf_const_mag_inf hNan hMagInf hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
        (Nat.le_add_right _ _)).1 rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm')
  · intro Jnan hJnan; fsteps_straight; refine wp_ld hldx2 ?_
    fbranch hxN _h; · fsteps_straight; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
    fsteps_straight; refine wp_ld hldy2 ?_
    fbranch hyN _h; · fsteps_straight; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
    refine wp_join0_same (xsp ≠ 0#64 ∨ ysp ≠ 0#64) ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]; clear hm
      refine wp_arf_sgn_k hSgn hwf (fperm% hmU) (wp_arf_sgn_k hSgn hwf (fperm% hmU) ?_)
      refine wp_join0 (fun m1 => ∃ vr : ArfVal, (ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆
          MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
      · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]
        exact wp_mag_inf_k hMagInf (fperm% hm1) fun _ hm2 =>
          (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
            (Nat.le_add_right _ _)).1 rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm2)
      · intro Jinf hJinf; refine wp_join0_same True ?_ ?_
        · intro _ _; dsimp only [Blocks.get_here]
          refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
          refine ⟨st, _, hwf, fperm% hmU, fun m1 hm1 => by
            dsimp only; fsteps_straight
            exact hJinf m1 ⟨.nan, fperm% (arbCtx_pack (m := m1) hcap58 (fperm% hm1))⟩⟩
        · intro Jz hJz
          fbranch _h1 _h2; · fsteps_straight; exact hJz trivial
          fbranch _h1 _h2; · fsteps_straight; exact hJz trivial
          refine wp_join0 (fun m1 => ∃ vr : ArfVal, (ArbCtxAt ctx st scrPtr scrCap ⋆
              ArfAt st res vr ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
          · intro _ m1 h1; dsimp only [Blocks.get_here]; fsteps_straight; exact hJinf m1 h1
          · intro Jpn hJpn; fbranch _h1 _h2
            · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
              refine ⟨st, _, hwf, fperm% hmU, fun m1 hm1 => by
                dsimp only; fsteps_straight
                exact hJpn m1 ⟨.posInf, fperm% (arbCtx_pack (m := m1) hcap58 (fperm% hm1))⟩⟩
            · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
              refine ⟨st, _, hwf, fperm% hmU, fun m1 hm1 => by
                dsimp only; fsteps_straight
                exact hJpn m1 ⟨.negInf, fperm% (arbCtx_pack (m := m1) hcap58 (fperm% hm1))⟩⟩
    · intro Ji hJi; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxNF hxF
      · fsteps_straight; exact hJi (Or.inl hxNF)
      fsteps_straight; refine wp_ld hldy2 ?_; fbranch hyNF hyF
      · fsteps_straight; exact hJi (Or.inr hyNF)
      obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
      obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
      obtain ⟨_, zx, hdx, _, hxlo, hxhi, rfl⟩ := hwfX
      obtain ⟨_, zy, hdy, _, hylo, hyhi, rfl⟩ := hwfY
      refine wp_join0_same (zx = 0 ∨ zy = 0) ?_ ?_
      · intro _ hz; dsimp only [Blocks.get_here]; clear hmU
        refine wp_arf_zero_mag_zero hZero hMagZero hwf (fperm% hm) fun _ hm' =>
          (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
            (Nat.le_add_right _ _)).1 rfl (fun qx' qy' hqx hqy _ => ?_) (fperm% hm')
        cases hqx; cases hqy; dsimp only; rcases hz with rfl | rfl
        · rw [dyadicVal_zero_mant, Rat.zero_mul]; exact arfRatErrCovers_refl 0
        · rw [dyadicVal_zero_mant, Rat.mul_zero]; exact arfRatErrCovers_refl 0
      · intro Jz hJz; fsteps_straight; refine wp_ld hldx0 ?_; fbranch hx0 _h
        · fsteps_straight; exact hJz (Or.inl ((BigInt.Denotes.eq_one_iff hdx).mp hx0))
        fsteps_straight; refine wp_ld hldy0 ?_; fbranch hy0 _h
        · fsteps_straight; exact hJz (Or.inr ((BigInt.Denotes.eq_one_iff hdy).mp hy0))
        have hbxLe : biLimbs zx ≤ bx := arfLimbsLe_extract hbx hldx0 hdx
        have hbyLe : biLimbs zy ≤ by_ := arfLimbsLe_extract hby hldy0 hdy
        have hsumLe : biLimbs zx + biLimbs zy ≤ bx + by_ := Nat.add_le_add hbxLe hbyLe
        have h3mul : 2 * (bx + by_ + 1) + (bx + by_ + 1) = arfMulCost bx by_ := by
          unfold arfMulCost; rw [Nat.mul_add, Nat.mul_one]
          have h := nat_lin_add 2 1 2 1 (bx + by_); rwa [Nat.one_mul] at h
        fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight; refine wp_ld hldx1 ?_
        fsteps_straight; refine wp_ld hldy0 ?_; fsteps_straight; refine wp_ld hldy1 ?_
        fsteps_straight; refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
        refine ⟨st, zx, zy, _, hwf, hdx, hdy, Nat.le_trans hbxLe hbxLim, Nat.le_trans hbyLe hbyLim,
          Nat.le_trans (Nat.add_le_add_right hsumLe 1)
            (Nat.le_trans (Nat.le_add_left _ _) (h3mul.symm ▸ hfree)),
          Nat.le_trans (Nat.mul_le_mul_left 2 hsumLe) hscr, fperm% hmU,
          fun prod st1 m1 hwf1 hExt1 hlen1 hprodNz hdenP hm1 => ?_⟩
        dsimp only; fbranch h0 _h; · exact absurd h0 hprodNz
        have hprodLim : biLimbs (zx * zy) ≤ bx + by_ := Nat.le_trans (biLimbs_mul_le zx zy) hsumLe
        have hlen1' : st1.len ≤ st.len + (bx + by_ + 1) := by
          rw [Nat.add_assoc st.len (biLimbs zx)] at hlen1
          exact Nat.le_trans hlen1 (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_right
            (Nat.add_le_add_left hsumLe st.len) 1)
        have haddE : (xe + ye).toInt = xe.toInt + ye.toInt := bv64_toInt_add_small
          (Int.le_trans (d_true rfl) (Int.add_le_add hxlo hylo))
          (Int.lt_of_le_of_lt (Int.add_le_add hxhi hyhi) (d_true rfl))
        have hm1xy := hm1
        fsep_apply [ArfAt.mono (p := x) hExt1, ArfAt.mono (p := y) hExt1] at hm1xy
        fsteps_straight; refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, zx * zy, _, hwf1, hdenP,
          Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hprodLim 1))
            (pool_free_mono hExt1 (h3mul.symm ▸ hfree) hlen1'),
          fperm% hm1xy, fun rc st2 vr er m2 _ hwf2 hExt2 hlen2 => ?_⟩
        have hlen12 : st2.len ≤ st.len + arfMulCost bx by_ := by
          rw [← h3mul, Nat.add_comm (2 * _), ← Nat.add_assoc]
          exact Nat.le_trans hlen2 (Nat.add_le_add hlen1'
            (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hprodLim 1)))
        constructor
        · intro h1 hcov _ hm2; subst h1; dsimp only; fsteps_straight
          have hy := arbCtx_pack (m := m2) hcap58 (fperm% hm2)
          fsep_apply [ArfAt.mono (p := x) hExt2, ArfAt.mono (p := y) hExt2] at hy
          refine (hQ 1#64 st2 vr er m2 (Or.inr rfl) hwf2 (PoolState.Extends.trans hExt1 hExt2)
            hlen12).1 rfl (fun qx' qy' hqx hqy _ => ?_) (fperm% hy)
          cases hqx; cases hqy; dsimp only [lift2] at hcov ⊢; rwa [haddE, ← dyadicVal_mul] at hcov
        · intro h0 hm2; subst h0; dsimp only; fsteps_straight
          have hy := arbCtx_pack (m := m2) hcap58 (fperm% hm2)
          fsep_apply [ArfAt.mono (p := x) hExt2, ArfAt.mono (p := y) hExt2] at hy
          exact (hQ 0#64 st2 vr er m2 (Or.inl rfl) hwf2 (PoolState.Extends.trans hExt1 hExt2)
            hlen12).2 rfl (fperm% hy)

private theorem arf_div_split_40 (scrPtr : BitVec 64) : region scrPtr 40 =
    (region scrPtr 8 ⋆ region (scrPtr + 8#64) 16 ⋆ region (scrPtr + 24#64) 16) := by
  have h1 := region_split (a := scrPtr) (n1 := 8) (n2 := 32) (d_true rfl)
  have h2 := region_split (a := scrPtr + 8#64) (n1 := 16) (n2 := 16) (d_true rfl)
  change region scrPtr (8 + 32) = _; rw [h1]
  change region scrPtr 8 ⋆ region (scrPtr + 8#64) (16 + 16) = _
  rw [h2, BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 by decide]; ac_rfl
private theorem arf_div_collapse3 {scrPtr wR scrCap P m} (h40 : 40 ≤ scrCap)
    (hcap : scrCap < 2 ^ 58)
    (hm : (cell64 scrPtr wR ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
      region (scrPtr + 40#64) (scrCap - 40) ⋆ P) m) : (region scrPtr scrCap ⋆ P) m := by
  have h1 := sep_mono (P' := region scrPtr 8) (fun _ h => cell64_to_region8 h) (fperm% hm)
  have h2 := magSlot_to_region16_sep (fperm% h1 : (MagSlot (scrPtr + 8#64) ⋆ _) m)
  have h3 := magSlot_to_region16_sep (fperm% h2 : (MagSlot (scrPtr + 24#64) ⋆ _) m)
  have h4 : ((region scrPtr 8 ⋆ region (scrPtr + 8#64) 16 ⋆ region (scrPtr + 24#64) 16) ⋆
      (region (scrPtr + 40#64) (scrCap - 40) ⋆ P)) m := fperm% h3
  rw [← arf_div_split_40 scrPtr] at h4; exact region_merge_k (k := 40) h40 hcap (fperm% h4)
private theorem arf_div_carve3 {scrPtr P m} (hm : (region scrPtr 40 ⋆ P) m) :
    ∃ wRem : BitVec 64, (cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆
      MagSlot (scrPtr + 24#64) ⋆ P) m := by
  rw [arf_div_split_40 scrPtr] at hm
  have h1 := sep_mono (fun _ h => region8_to_cell64 h) (fperm% hm : (region scrPtr 8 ⋆ _) m)
  rw [sep_ex_l] at h1; obtain ⟨wRem, h1⟩ := h1
  have h2 := sep_mono (P' := MagSlot (scrPtr + 8#64)) (fun _ h => region16_to_magSlot h)
    (fperm% h1 : (region (scrPtr + 8#64) 16 ⋆ _) m)
  have h3 := sep_mono (P' := MagSlot (scrPtr + 24#64)) (fun _ h => region16_to_magSlot h)
    (fperm% h2 : (region (scrPtr + 24#64) 16 ⋆ _) m)
  exact ⟨wRem, fperm% h3⟩
theorem ArfOpsBase.arf_div_exact_rem0 {znum zden re : Int} (hdenPos : 0 < zden)
    (hrem0 : znum.emod zden = 0) :
    (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re = dyadicVal (znum.ediv zden) re := by
  have hdm : zden * znum.ediv zden + znum.emod zden = znum := Int.mul_ediv_add_emod znum zden
  rw [hrem0, Int.add_zero] at hdm
  have h1 : (znum : Rat) = (zden : Rat) * (znum.ediv zden : Rat) := by
    have := congrArg (fun u : Int => (u : Rat)) hdm.symm; simpa [Rat.intCast_mul] using this
  rw [h1, Rat.div_def, dyadicVal_eq_mul_zpow, Rat.mul_comm (zden : Rat),
    Rat.mul_assoc (znum.ediv zden : Rat), Rat.mul_assoc (znum.ediv zden : Rat),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.intCast_pos.mpr hdenPos)), Rat.one_mul]
private theorem arf_div_shift_pos_eq (a b : Nat) (e : Int) (k : Nat) :
    (((a : Int) * ((2 ^ k : Nat) : Int) : Int) : Rat) / ((b : Int) : Rat) *
        (2 : Rat) ^ (e - (k : Int)) = ((a : Int) : Rat) / ((b : Int) : Rat) * (2 : Rat) ^ e := by
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.div_def]
  rw [show ((2 : Nat) : Rat) = (2 : Rat) from rfl, ← Rat.zpow_natCast, Rat.mul_assoc (a : Rat),
    Rat.mul_comm ((2 : Rat) ^ (k : Int)), ← Rat.mul_assoc (a : Rat),
    Rat.mul_assoc ((a : Rat) * (b : Rat)⁻¹), ← Rat.zpow_add (d_true rfl), Int.add_comm,
    Int.sub_add_cancel]
private theorem arf_div_shift_neg_eq (a b : Nat) (e : Int) (k : Nat) :
    ((a : Int) : Rat) / (((b : Int) * ((2 ^ k : Nat) : Int) : Int) : Rat) *
        (2 : Rat) ^ (e + (k : Int)) = ((a : Int) : Rat) / ((b : Int) : Rat) * (2 : Rat) ^ e := by
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.div_def, Rat.inv_mul_rev]
  rw [show ((2 : Nat) : Rat) = (2 : Rat) from rfl, ← Rat.zpow_natCast,
    Rat.mul_comm ((2 : Rat) ^ (k : Int))⁻¹, ← Rat.mul_assoc (a : Rat),
    Rat.mul_assoc ((a : Rat) * (b : Rat)⁻¹), ← Rat.zpow_neg, ← Rat.zpow_add (d_true rfl),
    Int.add_comm, Int.add_assoc, Int.add_right_neg, Int.add_zero]
private theorem arf_div_ok3_true {p1 p2 p3 : BitVec 64} {ok1 ok2 ok3 : Bool} (hp1Nz : p1 ≠ 0#64)
    (hp2Nz : p2 ≠ 0#64) (hp3Nz : p3 ≠ 0#64) (h1F : ok1 = false → true = false ∨ p1 = 0#64)
    (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64) (h3F : ok3 = false → ok2 = false ∨ p3 = 0#64) :
    ok3 = true := by
  cases h3 : ok3; rotate_left; · rfl
  rcases h3F h3 with h2 | h0; rotate_left; · exact absurd h0 hp3Nz
  rcases h2F h2 with h1 | h0; rotate_left; · exact absurd h0 hp2Nz
  rcases h1F h1 with h0 | h0; cases h0; exact absurd h0 hp1Nz
theorem ArfOpsBase.arf_div_shs_toInt {prec' : BitVec 64} {bx by_ : Nat} {zx zy : Int}
    (hblx : natBitLen zx.natAbs ≤ 64 * bx) (hbly : natBitLen zy.natAbs ≤ 64 * by_)
    (hmLim : bx + by_ + prec'.toNat / 64 + 4 ≤ biOpLimbLimit / 2) :
    ((prec' + 2#64) + BitVec.ofNat 64 (natBitLen zy.natAbs) -
      BitVec.ofNat 64 (natBitLen zx.natAbs)).toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int) := by
  have hprecLt : prec'.toNat < 2 ^ 30 :=
    nat_div64_lt30 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 4)) hmLim
  have hblxLt : natBitLen zx.natAbs < 2 ^ 30 := Nat.lt_of_le_of_lt hblx (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 64 (Nat.le_trans (Nat.le_trans (Nat.le_add_right bx by_)
      (Nat.le_add_right _ _)) (Nat.le_trans (Nat.le_add_right _ 4) hmLim))) (d_true rfl))
  have hblyLt : natBitLen zy.natAbs < 2 ^ 30 := Nat.lt_of_le_of_lt hbly (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 64 (Nat.le_trans (Nat.le_trans (Nat.le_add_left by_ bx)
      (Nat.le_add_right _ _)) (Nat.le_trans (Nat.le_add_right _ 4) hmLim))) (d_true rfl))
  have hp2N : (prec' + 2#64).toNat = prec'.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hprecLt 2) (d_true rfl))]
  have hp2I := bv64_toInt_eq_toNat_of_lt
    (hp2N.symm ▸ Nat.lt_trans (Nat.add_lt_add_right hprecLt 2) (d_true rfl))
  have hyI := bv64_toInt_ofNat_small (n := natBitLen zy.natAbs) (Nat.lt_trans hblyLt (d_true rfl))
  have hxI := bv64_toInt_ofNat_small (n := natBitLen zx.natAbs) (Nat.lt_trans hblxLt (d_true rfl))
  have ha := bv64_toInt_add_small (a := prec' + 2#64) (c := BitVec.ofNat 64 (natBitLen zy.natAbs))
    (by rw [hp2I, hp2N, hyI]; exact Int.le_trans (d_true rfl)
          (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
    (by rw [hp2I, hp2N, hyI]; exact Int.lt_trans (Int.add_lt_add
          (Int.ofNat_lt.mpr (Nat.add_lt_add_right hprecLt 2))
          (Int.ofNat_lt.mpr hblyLt)) (d_true rfl))
  rw [bv64_toInt_sub_small
    (by rw [ha, hp2I, hp2N, hyI, hxI]; exact Int.le_trans (d_true rfl) (Int.sub_le_sub
          (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
          (Int.le_of_lt (Int.ofNat_lt.mpr hblxLt))))
    (by rw [ha, hp2I, hp2N, hyI, hxI]; exact Int.lt_of_le_of_lt
          (Int.sub_le_self _ (Int.natCast_nonneg _)) (Int.lt_trans (Int.add_lt_add
            (Int.ofNat_lt.mpr (Nat.add_lt_add_right hprecLt 2)) (Int.ofNat_lt.mpr hblyLt))
            (d_true rfl))), ha, hp2I, hp2N, hyI, hxI, Int.natCast_add]; rfl
private theorem arf_div_ok3_nz {p1 p2 p3 s0 : BitVec 64} {ok1 ok2 ok3 : Bool}
    (h1T : ok1 = true → true = true ∧ p1 = s0 + BitVec.ofNat 64 0 ∧ p1 ≠ 0#64)
    (h2T : ok2 = true → ok1 = true ∧ p2 = s0 + BitVec.ofNat 64 8 ∧ p2 ≠ 0#64)
    (h3T : ok3 = true → ok2 = true ∧ p3 = s0 + BitVec.ofNat 64 24 ∧ p3 ≠ 0#64) :
    (p1 = 0#64 → ok3 = false) ∧ (p2 = 0#64 → ok3 = false) ∧ (p3 = 0#64 → ok3 = false) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> cases h : ok3 <;> try rfl
  · exact absurd h0 (h1T (h2T (h3T h).1).1).2.2
  · exact absurd h0 (h2T (h3T h).1).2.2
  · exact absurd h0 (h3T h).2.2
theorem ArfOpsBase.arf_div_restore_repack {ctx poolPtr scrPtr sCur cCur x y xm xe xsp ym ye ysp
      scrCap} {st stF : PoolState} {vx vy P m} (hcap58 : scrCap < 2 ^ 58) (hExt : st.Extends stF)
    (hwfX : ArfWord.Wf st xm xe xsp vx) (hwfY : ArfWord.Wf st ym ye ysp vy)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆ cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆
      cell64 (x + 16#64) xsp ⋆ cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆
      cell64 (y + 16#64) ysp ⋆ P) m) :
    storeOk m i64 (ctx + 8#64) ∧ storeOk (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    (ArbCtxAt ctx stF scrPtr scrCap ⋆ ArfAt stF x vx ⋆ ArfAt stF y vy ⋆ P) (storeMem
      (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap)) := by
  obtain ⟨h1, h2, hctx⟩ := arbCtx_restore_hdr (m := m) hcap58 (fperm% hm)
  have hx := arfAt_pack (m := storeMem (storeMem m i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExt hwfX) (fperm% hctx)
  exact ⟨h1, h2, fperm% (arfAt_pack (m := storeMem (storeMem m i64 (ctx + 8#64) scrPtr)
    i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap)) (ArfWord.Wf.mono hExt hwfY) (fperm% hx))⟩
private theorem arf_div_shift_pos_bounds {xe ye prec' shBv : BitVec 64} {bx by_ M} {zx zy : Int}
    (hM : M = arfDivWorkLimbs bx by_ prec'.toNat) (hmLim : M ≤ biOpLimbLimit / 2)
    (hbxLe : biLimbs zx ≤ bx) (hbyLe : biLimbs zy ≤ by_) (hzxNe : zx ≠ 0)
    (hxlo : -arfExpBound ≤ xe.toInt) (hxhi : xe.toInt ≤ arfExpBound)
    (hylo : -arfExpBound ≤ ye.toInt) (hyhi : ye.toInt ≤ arfExpBound)
    (hre0I : (xe - ye).toInt = xe.toInt - ye.toInt)
    (hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int))
    (hshPos : 0 < shBv.toInt) :
    shBv.toNat = prec'.toNat + 2 + natBitLen zy.natAbs - natBitLen zx.natAbs ∧
    arfShlLimbs (biLimbs (zx.natAbs : Int)) shBv.toNat ≤ M ∧
    ((xe - ye) - shBv).toInt = (xe.toInt - ye.toInt) - (shBv.toNat : Int) ∧
    -(2 ^ 60 : Int) ≤ ((xe - ye) - shBv).toInt ∧ ((xe - ye) - shBv).toInt ≤ 2 ^ 60 := by
  have hblyLt := Nat.le_trans (natBitLen_le_64_mul_biLimbs zy) (Nat.mul_le_mul_left 64 hbyLe)
  have hshToI : (shBv.toNat : Int) = shBv.toInt := bv64_toNat_of_toInt_nn (Int.le_of_lt hshPos)
  have hltSub : natBitLen zx.natAbs < prec'.toNat + 2 + natBitLen zy.natAbs := Int.ofNat_lt.mp
    (Int.sub_pos.mp (by rw [Int.natCast_add, Int.natCast_add]; exact hshsI ▸ hshPos))
  have hshN : shBv.toNat = prec'.toNat + 2 + natBitLen zy.natAbs - natBitLen zx.natAbs := by
    apply Int.ofNat.inj; change (shBv.toNat : Int) =
      ((prec'.toNat + 2 + natBitLen zy.natAbs - natBitLen zx.natAbs : Nat) : Int)
    rw [hshToI, hshsI, Int.ofNat_sub (Nat.le_of_lt hltSub), Int.natCast_add, Int.natCast_add]; rfl
  have hnoutLe : arfShlLimbs (biLimbs (zx.natAbs : Int)) shBv.toNat ≤ M := by
    rw [hshN, hM, show biLimbs (zx.natAbs : Int) = biLimbs zx by simp [biLimbs]]
    unfold arfDivWorkLimbs
    have hdiv : (prec'.toNat + 2 + natBitLen zy.natAbs - natBitLen zx.natAbs) / 64 ≤
        prec'.toNat / 64 + by_ + 2 := by
      have h1 : prec'.toNat + 2 + natBitLen zy.natAbs - natBitLen zx.natAbs ≤
          prec'.toNat + 1 + natBitLen zy.natAbs := by
        rw [(by rw [show (2 : Nat) = 1 + 1 from rfl]; ac_rfl :
          prec'.toNat + 2 + natBitLen zy.natAbs = (prec'.toNat + 1 + natBitLen zy.natAbs) + 1)]
        exact Nat.sub_le_of_le_add (Nat.add_le_add_left
          (natBitLen_pos (Int.natAbs_pos.mpr hzxNe)) _)
      have h2 := Nat.le_trans (Nat.div_le_div_right h1) (nat_div_add_le (prec'.toNat + 1) _)
      have h3 : (prec'.toNat + 1) / 64 ≤ prec'.toNat / 64 + 1 :=
        (by rw [show 1 / 64 = 0 from rfl]; exact Nat.le_refl _) |> Nat.le_trans (nat_div_add_le _ 1)
      have h := Nat.add_le_add_right (Nat.add_le_add h3 (nat_mul_div64_le _ _ hblyLt)) 1
      rw [Nat.add_right_comm (prec'.toNat / 64) 1 by_, Nat.add_assoc] at h; exact Nat.le_trans h2 h
    have h5 := Nat.le_trans (arfShlLimbs_le _ _)
      (Nat.add_le_add_right (Nat.add_le_add hbxLe hdiv) 1)
    exact Nat.le_trans ((by rw [show (3 : Nat) = 2 + 1 from rfl]; ac_rfl :
      bx + (prec'.toNat / 64 + by_ + 2) + 1 = bx + by_ + prec'.toNat / 64 + 3) ▸ h5) (Nat.le_succ _)
  have hshLt : shBv.toNat < 2 ^ 30 := nat_div64_lt30 (by
    have h := hnoutLe; unfold arfShlLimbs at h
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) h)) hmLim
  have hloR : -(2 ^ 60 : Int) ≤ (xe.toInt - ye.toInt) - (shBv.toNat : Int) := Int.le_trans
    (d_true rfl) (Int.sub_le_sub (Int.sub_le_sub hxlo hyhi) (Int.le_of_lt (Int.ofNat_lt.mpr hshLt)))
  have hhiR : (xe.toInt - ye.toInt) - (shBv.toNat : Int) ≤ 2 ^ 60 := Int.le_trans
    (Int.sub_le_self _ (Int.natCast_nonneg _))
    (Int.le_trans (Int.sub_le_sub hxhi hylo) (d_true rfl))
  have hreI : ((xe - ye) - shBv).toInt = (xe.toInt - ye.toInt) - (shBv.toNat : Int) := by
    rw [bv64_toInt_sub_small (by rw [hre0I, ← hshToI]; exact Int.le_trans (d_true rfl) hloR)
      (by rw [hre0I, ← hshToI]; exact Int.lt_of_le_of_lt hhiR (d_true rfl)), hre0I, ← hshToI]
  exact ⟨hshN, hnoutLe, hreI, hreI ▸ hloR, hreI ▸ hhiR⟩
private theorem arf_div_shift_neg_bounds {xe ye prec' shBv : BitVec 64} {bx by_ M} {zx zy : Int}
    (hM : M = arfDivWorkLimbs bx by_ prec'.toNat) (hmLim : M ≤ biOpLimbLimit / 2)
    (hbxLe : biLimbs zx ≤ bx) (hbyLe : biLimbs zy ≤ by_)
    (hxlo : -arfExpBound ≤ xe.toInt) (hxhi : xe.toInt ≤ arfExpBound)
    (hylo : -arfExpBound ≤ ye.toInt) (hyhi : ye.toInt ≤ arfExpBound)
    (hre0I : (xe - ye).toInt = xe.toInt - ye.toInt)
    (hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int))
    (hshNeg : shBv.toInt < 0) :
    (0#64 - shBv).toNat = natBitLen zx.natAbs - natBitLen zy.natAbs - (prec'.toNat + 2) ∧
    (0#64 - shBv) ≠ 0#64 ∧ arfShlLimbs (biLimbs (zy.natAbs : Int)) (0#64 - shBv).toNat ≤ M ∧
    ((xe - ye) + (0#64 - shBv)).toInt = (xe.toInt - ye.toInt) + ((0#64 - shBv).toNat : Int) ∧
    -(2 ^ 60 : Int) ≤ ((xe - ye) + (0#64 - shBv)).toInt ∧
    ((xe - ye) + (0#64 - shBv)).toInt ≤ 2 ^ 60 := by
  have hblxLt := Nat.le_trans (natBitLen_le_64_mul_biLimbs zx) (Nat.mul_le_mul_left 64 hbxLe)
  have hbxM : bx ≤ M := by
    rw [hM]; unfold arfDivWorkLimbs; exact Nat.le_trans (Nat.le_add_right bx by_)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 4))
  have hblx30 : natBitLen zx.natAbs < 2 ^ 30 := Nat.lt_of_le_of_lt hblxLt
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 64 (Nat.le_trans hbxM hmLim)) (d_true rfl))
  have hnegPos : 0 < -shBv.toInt := Int.neg_pos.mpr hshNeg
  have hltX : prec'.toNat + 2 + natBitLen zy.natAbs < natBitLen zx.natAbs := by
    have h2 := Int.add_lt_add_right
      (by rw [Int.natCast_add, Int.natCast_add]; exact hshsI ▸ hshNeg :
        ((prec'.toNat + 2 + natBitLen zy.natAbs : Nat) : Int) - (natBitLen zx.natAbs : Int) < 0)
      (natBitLen zx.natAbs : Int)
    rw [Int.sub_add_cancel, Int.zero_add] at h2; exact Int.ofNat_lt.mp h2
  have hnegEq : -shBv.toInt =
      ((natBitLen zx.natAbs - natBitLen zy.natAbs - (prec'.toNat + 2) : Nat) : Int) := by
    rw [Nat.sub_sub, Nat.add_comm (natBitLen zy.natAbs), Int.ofNat_sub (Nat.le_of_lt hltX),
      hshsI, Int.natCast_add, Int.natCast_add, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_neg, Int.add_comm]; rfl
  have hlI : (0#64 - shBv).toInt = -shBv.toInt := by
    rw [bv64_toInt_sub_small
      (by rw [bv64_zero_toInt, Int.zero_sub]
          exact Int.le_trans (d_true rfl) (Int.le_of_lt hnegPos))
      (by rw [bv64_zero_toInt, Int.zero_sub, hnegEq]; exact Int.lt_trans (Int.ofNat_lt.mpr
            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hblx30))
            (d_true rfl)), bv64_zero_toInt, Int.zero_sub]
  have hlToI := bv64_toNat_of_toInt_nn (hlI ▸ Int.le_of_lt hnegPos)
  have hlshN : (0#64 - shBv).toNat =
      natBitLen zx.natAbs - natBitLen zy.natAbs - (prec'.toNat + 2) :=
    Int.ofNat.inj (hlToI.trans (hlI.trans hnegEq))
  have hlNz : 0#64 - shBv ≠ 0#64 := fun h => by
    have h0 := congrArg BitVec.toNat h
    rw [hlshN, Nat.sub_sub, Nat.add_comm (natBitLen zy.natAbs)] at h0
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt hltX) h0
  have hlLt30 : (0#64 - shBv).toNat < 2 ^ 30 :=
    hlshN ▸ Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hblx30
  have hnoutLe : arfShlLimbs (biLimbs (zy.natAbs : Int)) (0#64 - shBv).toNat ≤ M := by
    rw [hlshN, hM, show biLimbs (zy.natAbs : Int) = biLimbs zy by simp [biLimbs]]
    unfold arfDivWorkLimbs
    have hdiv : (natBitLen zx.natAbs - natBitLen zy.natAbs - (prec'.toNat + 2)) / 64 ≤ bx :=
      nat_mul_div64_le _ _ (Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hblxLt)
    have h1 := Nat.add_le_add_right (Nat.add_le_add hbyLe hdiv) 1; rw [Nat.add_comm by_ bx] at h1
    exact Nat.le_trans (arfShlLimbs_le _ _) (Nat.le_trans h1
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
        (Nat.add_le_add_left (d_true rfl) _)))
  have hloR : -(2 ^ 60 : Int) ≤ (xe.toInt - ye.toInt) + ((0#64 - shBv).toNat : Int) := Int.le_trans
    (d_true rfl) (Int.le_trans (Int.sub_le_sub hxlo hyhi) (Int.le_add_of_nonneg_right
      (Int.natCast_nonneg _)))
  have hhiR : (xe.toInt - ye.toInt) + ((0#64 - shBv).toNat : Int) ≤ 2 ^ 60 := Int.le_trans
    (Int.add_le_add (Int.sub_le_sub hxhi hylo) (Int.le_of_lt (Int.ofNat_lt.mpr hlLt30)))
    (d_true rfl)
  have hreI : ((xe - ye) + (0#64 - shBv)).toInt =
      (xe.toInt - ye.toInt) + ((0#64 - shBv).toNat : Int) := by
    rw [bv64_toInt_add_small (by rw [hre0I, ← hlToI]; exact Int.le_trans (d_true rfl) hloR)
      (by rw [hre0I, ← hlToI]; exact Int.lt_of_le_of_lt hhiR (d_true rfl)), hre0I, ← hlToI]
  exact ⟨hlshN, hlNz, hnoutLe, hreI, hreI ▸ hloR, hreI ▸ hhiR⟩
theorem ArfOpsBase.arf_div_alloc3_wp {Γ} {rs : List Ty} {Q : Post rs} {X ctx poolPtr}
    {scrPtr : BitVec 64} {scrCap R m}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec) (hcap58 : scrCap < 2 ^ 58)
    (hscrPos : 0 < scrPtr.toNat) (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hm : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆ R) m)
    {kFail : Expr Val Cont rs}
    (hFail : ∀ sCur cCur m3, (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆
      cell64 (ctx + 16#64) cCur ⋆ region scrPtr scrCap ⋆ R) m3 → wp Γ Q X kFail m3)
    {kOk : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (hOk : ∀ wRem m3, 40 ≤ scrCap → scrPtr ≠ 0#64 →
      (cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
        cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
        region (scrPtr + 40#64) (scrCap - 40) ⋆ R) m3 →
      wp Γ Q X (kOk (scrPtr, ()) (scrPtr + 8#64, ()) (scrPtr + 24#64, ())) m3) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (.var ctx, .imm 8, ())
      fun p1 =>
      .call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (.var ctx, .imm 16, ()) fun p2 =>
      .call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (.var ctx, .imm 16, ()) fun p3 =>
      .group (sig := [[]]) (fun _ => .cons (fun _ => kFail) .nil) fun Js =>
        .let_ (op2 (.cmp .eq i64 .bool rfl) (.var p1.1) (.imm 0)) fun c1 =>
          .jnz (.var c1.1) (.jump Js.1 ())
            (.let_ (op2 (.cmp .eq i64 .bool rfl) (.var p2.1) (.imm 0)) fun c2 =>
              .jnz (.var c2.1) (.jump Js.1 ())
                (.let_ (op2 (.cmp .eq i64 .bool rfl) (.var p3.1) (.imm 0)) fun c3 =>
                  .jnz (.var c3.1) (.jump Js.1 ()) (kOk p1 p2 p3)))) m := by
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := R) hm
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 8) (d_true rfl) (d_true rfl)
    (d_true rfl) ht0 fun p1 ok1 m1 h1T h1F ht1 =>
    allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (d_true rfl) (d_true rfl)
      (d_true rfl) ht1 fun p2 ok2 m2 h2T h2F ht2 =>
    allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (d_true rfl) (d_true rfl)
      (d_true rfl) ht2 fun p3 ok3 m3 h3T h3F ht3 => ?_
  refine wp_join0_same (ok3 = false) (fun _ _ => by
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht3; exact hFail sCur cCur m3 hmF)
    fun _ hJaf => ?_
  obtain ⟨hn1, hn2, hn3⟩ := arf_div_ok3_nz h1T h2T h3T
  fbranch hp10 hp1Nz; · fsteps_straight; exact hJaf (hn1 hp10)
  fbranch hp20 hp2Nz; · fsteps_straight; exact hJaf (hn2 hp20)
  fbranch hp30 hp3Nz; · fsteps_straight; exact hJaf (hn3 hp30)
  have hok3T : ok3 = true := arf_div_ok3_true hp1Nz hp2Nz hp3Nz h1F h2F h3F
  obtain ⟨hok2T, hp3Eq, _⟩ := h3T hok3T; obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T
  obtain ⟨_, hp1Eq, hp1Ne0⟩ := h1T hok1T; obtain ⟨u3, h40Le, hu3Eq, hm3⟩ := ht3
  have hu3 : u3 = 40 := hu3Eq hok3T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add, Nat.reduceAdd] at hp2Eq hp3Eq
  subst hu3; rcases hp1Eq.symm with rfl; subst hp2Eq; subst hp3Eq
  obtain ⟨wRem, hslots⟩ := arf_div_carve3 (fperm% hm3 : (region scrPtr 40 ⋆ _) m3)
  exact hOk wRem m3 h40Le hp1Ne0 (fperm% hslots)
theorem ArfOpsBase.loadVal_cell3 {a b c va vb vc P m}
    (hm : ((cell64 a va ⋆ cell64 b vb ⋆ cell64 c vc) ⋆ P) m) :
    loadVal m i64 a = some va ∧ loadVal m i64 b = some vb ∧ loadVal m i64 c = some vc :=
  ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm)⟩
theorem ArfOpsBase.arf_div_finish_wp {Γ Q X ctx poolPtr scrPtr res err x y xm xe xsp ym ye ysp rh qS
      re prec' scrCap bx by_ precN M} {st st6 : PoolState} {zx zy zqS : Int} {vediv R m9}
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (h40Le : 40 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwf6 : st6.Wf) (hExt6 : st.Extends st6) (hdenQS : BigInt.Denotes st6 qS zqS)
    (hMdef : M = arfDivWorkLimbs bx by_ precN) (hlimQS : biLimbs zqS ≤ M + 1)
    (hlen6 : st6.len ≤ st.len + 7 * M + 12) (hfreeM : 10 * M + 16 ≤ st.freeLimbs)
    (hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal zx xe.toInt)))
    (hwfY : ArfWord.Wf st ym ye ysp (.finite (dyadicVal zy ye.toInt)))
    (hcovSign : ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt)
      (.finite (dyadicVal zqS re.toInt)) vediv)
    (hm9 : (BiPool.At poolPtr st6 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆ cell64 ctx poolPtr ⋆
      cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
      region (scrPtr + 40#64) (scrCap - 40) ⋆ cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆
      cell64 (x + 16#64) xsp ⋆ cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp ⋆ R) m9)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' → st'.len ≤ st.len + arfDivCost bx by_ precN →
      (rc = 1#64 → (∀ qx qy, ArfVal.finite (dyadicVal zx xe.toInt) = ArfVal.finite qx →
          ArfVal.finite (dyadicVal zy ye.toInt) = ArfVal.finite qy →
          qy ≠ 0 → ArfRatErrCovers (qx / qy) vr er) →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfAt st' res vr ⋆ MagAt err er ⋆
          ArfAt st' x (.finite (dyadicVal zx xe.toInt)) ⋆
          ArfAt st' y (.finite (dyadicVal zy ye.toInt)) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
          ArfAt st' x (.finite (dyadicVal zx xe.toInt)) ⋆
          ArfAt st' y (.finite (dyadicVal zy ye.toInt)) ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (roundAddErrExpr ctx poolPtr scrPtr res err (scrPtr + 24#64) (scrPtr + 8#64)
      qS re prec' scrCap) m9 := by
  dsimp only [roundAddErrExpr]; refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  obtain ⟨FT, hFT⟩ : ∃ FT : Mem 64 → Prop, FT =
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
        region (scrPtr + 40#64) (scrCap - 40) ⋆
        cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆
        cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp ⋆ R) := ⟨_, rfl⟩
  have hm9' : (BiPool.At poolPtr st6 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆ FT) m9 := by rw [hFT]; fperm hm9
  have h2q : 2 * (biLimbs zqS + 1) ≤ 2 * M + 4 := by
    have h1 := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hlimQS 1)
    rwa [Nat.mul_add, Nat.mul_add] at h1
  have hsumM : 2 * M + 4 + (7 * M + 12) ≤ 10 * M + 16 :=
    nat_lin_add 2 7 4 12 M ▸ nat_lin_le (d_true rfl) (Nat.le_refl 16)
  refine ⟨st6, zqS, _, hwf6, hdenQS, Nat.le_trans h2q
      (pool_free_mono hExt6 (Nat.le_trans hsumM hfreeM) (by rw [← Nat.add_assoc]; exact hlen6)),
    fperm% hm9', fun ok st7 vr vernd m10 _ hwf7 hExt7 hlen7 => ?_⟩
  have hExtAll := PoolState.Extends.trans hExt6 hExt7
  have hlenAll : st7.len ≤ st.len + arfDivCost bx by_ precN := by
    unfold arfDivCost; rw [← hMdef]; have h1 := Nat.le_trans hlen7 (Nat.add_le_add hlen6 h2q)
    rw [Nat.add_assoc st.len (7 * M), Nat.add_assoc st.len (7 * M + 12)] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.add_comm _ _ ▸ hsumM) st.len)
  constructor
  · intro h1 hcovRnd _ hm10; subst h1; dsimp only
    refine wp_join0 (fun m11 => ∃ veSum : Option Rat, magLe (magAddOpt vernd vediv) veSum ∧
      (BiPool.At poolPtr st7 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
        MagAt (scrPtr + 24#64) vernd ⋆ ArfAt st7 res vr ⋆ MagAt err veSum ⋆ FT) m11) ?_ ?_
    rotate_left
    · intro _ hJ; fguard
      refine wp_mag_add_at hMagAdd (fperm% hm10 :
          (MagSlot err ⋆ MagAt (scrPtr + 24#64) vernd ⋆ MagAt (scrPtr + 8#64) vediv ⋆ _) m10)
        fun veSum m11 hleSum hm11 => by fsteps_straight; exact hJ m11 ⟨veSum, hleSum, fperm% hm11⟩
    intro _ m11 ⟨veSum, hleSum, hm11⟩; dsimp only [Blocks.get_here] at hm11 ⊢; have h2 := hm11
    fsep_apply [magAt_to_slot (p := scrPtr + 8#64), magAt_to_slot (p := scrPtr + 24#64)] at h2
    rw [hFT] at h2
    obtain ⟨hok1, hok2, hctxF⟩ := arf_div_restore_repack (m := m11) hcap58 hExtAll hwfX hwfY
      (fperm% (arf_div_collapse3 (m := m11) h40Le hcap58 (fperm% h2)))
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 1#64 st7 vr veSum _ (Or.inr rfl) hwf7 hExtAll hlenAll).1 rfl (fun qx' qy' hqx hqy _ => by
        cases hqx; cases hqy; exact arfRatErrCovers_chain2 hcovSign hcovRnd hleSum) (fperm% hctxF)⟩
  · intro h0 hm10; subst h0; dsimp only
    refine wp_join0 (fun m11 => m11 = m10) ?_ ?_; rotate_left
    · intro _ hJ; fguard; fsteps_straight; exact hJ m10 rfl
    intro _ m11 rfl; dsimp only [Blocks.get_here]
    have h1 := hm10; fsep_apply [magAt_to_slot (p := scrPtr + 8#64)] at h1; rw [hFT] at h1
    obtain ⟨hok1, hok2, hctxF⟩ := arf_div_restore_repack (m := m11) hcap58 hExtAll hwfX hwfY
      (fperm% (arf_div_collapse3 (m := m11) h40Le hcap58 (fperm% h1)))
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 0#64 st7 vr vernd _ (Or.inl rfl) hwf7 hExtAll hlenAll).2 rfl (fperm% hctxF)⟩
theorem ArfOpsBase.arf_div_shift_wp {Γ} {rs : List Ty} {Q : Post rs} {X poolPtr ax ay}
    {xe ye prec' shBv re0 : BitVec 64} {bx by_ M} {st st1 st2 : PoolState} {zx zy : Int} {RF m5}
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec)
    (hwf2 : st2.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2)
    (hlen1 : st1.len ≤ st.len + bx + 1) (hlen2 : st2.len ≤ st1.len + by_ + 1)
    (hdenAx : BigInt.Denotes st1 ax (zx.natAbs : Int))
    (hdenAy : BigInt.Denotes st2 ay (zy.natAbs : Int))
    (hM' : M = arfDivWorkLimbs bx by_ prec'.toNat) (hMlim : M ≤ biOpLimbLimit / 2)
    (hMge : bx + by_ + 4 ≤ M) (hfreeM : 10 * M + 16 ≤ st.freeLimbs)
    (hscrM : 6 * M + 4 ≤ st.scratch.length) (hbxLe : biLimbs zx ≤ bx) (hbyLe : biLimbs zy ≤ by_)
    (hzxNe : zx ≠ 0) (hzyNe : zy ≠ 0) (hxlo : -arfExpBound ≤ xe.toInt)
    (hxhi : xe.toInt ≤ arfExpBound) (hylo : -arfExpBound ≤ ye.toInt)
    (hyhi : ye.toInt ≤ arfExpBound) (hre0Eq : re0 = xe - ye)
    (hre0I : (xe - ye).toInt = xe.toInt - ye.toInt) (hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int))
    (habsDiv : ((zx.natAbs : Int) : Rat) / ((zy.natAbs : Int) : Rat) *
      (2 : Rat) ^ (xe.toInt - ye.toInt) = (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs)
    (hm5 : (BiPool.At poolPtr st2 ⋆ RF) m5) {kOk : Tup Val [i64, i64, i64] → Expr Val Cont rs}
    (hOk : ∀ num den re m6, (∃ (st3 : PoolState) (znum zden : Int), st3.Wf ∧ st2.Extends st3 ∧
      st3.len ≤ st2.len + M + 1 ∧ BigInt.Denotes st3 num znum ∧ BigInt.Denotes st3 den zden ∧
      0 < znum ∧ 0 < zden ∧ biLimbs znum ≤ M ∧ biLimbs zden ≤ M ∧ -(2 ^ 60 : Int) ≤ re.toInt ∧
      re.toInt ≤ 2 ^ 60 ∧ (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re.toInt =
        (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs ∧
      (BiPool.At poolPtr st3 ⋆ RF) m6) → wp Γ Q X (kOk (num, den, re, ())) m6) :
    wp Γ Q X (.group (sig := [[i64, i64, i64]]) (fun _ => .cons (fun p => kOk p) .nil) fun Js =>
      .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p =>
      .let_ (op2 (.cmp .sgt i64 .bool rfl) (.var shBv) (.var p.1)) fun p =>
      .jnz (.var p.1) (.call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
        (.var poolPtr, .var ax, .var shBv, ()) fun p =>
        .let_ (op2 (.sub i64) (.var re0) (.var shBv)) fun p1 =>
        .jump Js.1 (.var p.1, .var ay, .var p1.1, ()))
      (.group (sig := [[i64, i64]]) (fun _ => .cons (fun p =>
        .jump Js.1 (.var ax, .var p.1, .var p.2.1, ())) .nil) fun Js2 =>
        .let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p =>
        .let_ (op2 (.cmp .slt i64 .bool rfl) (.var shBv) (.var p.1)) fun p =>
        .jnz (.var p.1)
          (.let_ { sig := [i32], code := .sext 32 64, args := (.imm 0, ()) } fun p =>
           .let_ (op2 (.sub i64) (.var p.1) (.var shBv)) fun p =>
           .call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
             (.var poolPtr, .var ay, .var p.1, ()) fun p1 =>
           .let_ (op2 (.add i64) (.var re0) (.var p.1)) fun p2 =>
           .jump Js2.1 (.var p1.1, .var p2.1, ()))
          (.jump Js2.1 (.var ay, .var re0, ())))) m5 := by
  subst hre0Eq; have hzxLimEq : biLimbs (zx.natAbs : Int) = biLimbs zx := by simp [biLimbs]
  have hzyLimEq : biLimbs (zy.natAbs : Int) = biLimbs zy := by simp [biLimbs]
  have hzxPos : (0 : Int) < (zx.natAbs : Int) := Int.ofNat_lt.mpr (Int.natAbs_pos.mpr hzxNe)
  have hzyPos : (0 : Int) < (zy.natAbs : Int) := Int.ofNat_lt.mpr (Int.natAbs_pos.mpr hzyNe)
  have hMltMax : M < biMaxLimbs := Nat.lt_of_le_of_lt hMlim (d_true rfl)
  have hbxM := Nat.le_trans (Nat.le_trans (Nat.le_add_right bx by_) (Nat.le_add_right _ 4)) hMge
  have hbyM := Nat.le_trans (Nat.le_trans (Nat.le_add_left by_ bx) (Nat.le_add_right _ 4)) hMge
  have hfree2 : M + 1 ≤ st2.freeLimbs := pool_free_mono (PoolState.Extends.trans hExt1 hExt2)
    (Nat.le_trans ((by rw [Nat.two_mul]; ac_rfl : M + 1 + M = 2 * M + 1) ▸
      nat_lin_le (d_true rfl) (d_true rfl)) hfreeM) (arf_div_len12 hlen1 hlen2 hMge)
  have hscr2 : M + M ≤ st2.scratch.length := by
    rw [hExt2.2.2.2.1, hExt1.2.2.2.1, ← Nat.two_mul]
    exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right M (d_true rfl))
      (Nat.le_add_right _ 4)) hscrM
  fjoin_vars (inv := fun num den re m6 => ∃ (st3 : PoolState) (znum zden : Int),
    st3.Wf ∧ st2.Extends st3 ∧ st3.len ≤ st2.len + M + 1 ∧
    BigInt.Denotes st3 num znum ∧ BigInt.Denotes st3 den zden ∧
    0 < znum ∧ 0 < zden ∧ biLimbs znum ≤ M ∧ biLimbs zden ≤ M ∧
    -(2 ^ 60 : Int) ≤ re.toInt ∧ re.toInt ≤ 2 ^ 60 ∧
    (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re.toInt =
      (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs ∧ (BiPool.At poolPtr st3 ⋆ RF) m6)
  · intro h; exact hOk _ _ _ _ h
  fbranch hshPos hshLe0
  · obtain ⟨hshN, hnoutLe, hreI, hreLo, hreHi⟩ :=
      arf_div_shift_pos_bounds hM' hMlim hbxLe hbyLe hzxNe hxlo hxhi hylo hyhi hre0I hshsI hshPos
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, (zx.natAbs : Int), RF, hwf2, BigInt.Denotes.mono hExt2 hdenAx,
      fun _ _ _ _ => ⟨Nat.lt_of_le_of_lt hnoutLe hMltMax,
        Nat.le_trans (Nat.add_le_add_right hnoutLe 1) hfree2⟩,
      hm5, fun num st3 m6 hwf3 hExt3 hlen3 hnonOom _ hnumSpec hm6 => ?_⟩; dsimp only
    have hnumNz : num ≠ 0#64 := hnonOom (Int.ne_of_gt hzxPos) (fun h => by
        have h0 : (shBv.toNat : Int) = 0 := congrArg (fun b : BitVec 64 => (b.toNat : Int)) h
        rw [bv64_toNat_of_toInt_nn (Int.le_of_lt hshPos)] at h0; exact Int.ne_of_gt hshPos h0)
      (Nat.lt_of_le_of_lt hnoutLe hMltMax)
      (Nat.le_trans (Nat.add_le_add (hzxLimEq ▸ Nat.le_trans hbxLe hbxM) hnoutLe) hscr2)
    have hnumNeOom : num ≠ biOom := hnumNz; simp only [hnumNeOom, ↓reduceIte] at hlen3
    fsteps_straight; exact hJ num ay _ m6 ⟨st3, (zx.natAbs : Int) * ((2 ^ shBv.toNat : Nat) : Int),
      (zy.natAbs : Int), hwf3, hExt3, Nat.le_trans hlen3 (Nat.add_assoc st2.len M 1 ▸
        Nat.add_le_add_left (Nat.add_le_add_right hnoutLe 1) _),
      hnumSpec.resolve_left hnumNz, BigInt.Denotes.mono hExt3 hdenAy,
      Int.mul_pos hzxPos (Int.natCast_pos.mpr (Nat.two_pow_pos _)), hzyPos,
      Nat.le_trans (biLimbs_mul_two_pow_le _ _) hnoutLe,
      hzyLimEq.symm ▸ Nat.le_trans hbyLe hbyM, hreLo, hreHi,
      by rw [hreI, arf_div_shift_pos_eq, habsDiv], hm6⟩
  refine wp_join_vars2 (fun den re m' => J (ax, den, re, ()) m')
    (fun _ _ _ _ hp => by dsimp only [Blocks.get_here]; fsteps_straight; exact hp) fun J2 hJ2 => ?_
  fbranch hshNeg hshZero
  · obtain ⟨hlshN, hlNz, hnoutLe, hreI, hreLo, hreHi⟩ :=
      arf_div_shift_neg_bounds hM' hMlim hbxLe hbyLe hxlo hxhi hylo hyhi hre0I hshsI hshNeg
    dsimp only [op2]; rw [wp_let_sext_eq, wp_let_sub_eq]; dsimp only [lift2, Arg.val]
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, (zy.natAbs : Int), RF, hwf2, hdenAy,
      fun _ _ _ _ => ⟨Nat.lt_of_le_of_lt hnoutLe hMltMax,
        Nat.le_trans (Nat.add_le_add_right hnoutLe 1) hfree2⟩,
      hm5, fun den st3 m6 hwf3 hExt3 hlen3 hnonOom _ hdenSpec hm6 => ?_⟩; dsimp only
    have hdenNz : den ≠ 0#64 := hnonOom (Int.ne_of_gt hzyPos) hlNz
      (Nat.lt_of_le_of_lt hnoutLe hMltMax)
      (Nat.le_trans (Nat.add_le_add (hzyLimEq ▸ Nat.le_trans hbyLe hbyM) hnoutLe) hscr2)
    have hdenNeOom : den ≠ biOom := hdenNz; simp only [hdenNeOom, ↓reduceIte] at hlen3
    fsteps_straight; exact hJ2 den _ m6 (hJ ax den _ m6 ⟨st3, (zx.natAbs : Int),
      (zy.natAbs : Int) * ((2 ^ (0#64 - shBv).toNat : Nat) : Int), hwf3, hExt3,
      Nat.le_trans hlen3 (Nat.add_assoc st2.len M 1 ▸
        Nat.add_le_add_left (Nat.add_le_add_right hnoutLe 1) _),
      BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExt3) hdenAx,
      hdenSpec.resolve_left hdenNz, hzxPos,
      Int.mul_pos hzyPos (Int.natCast_pos.mpr (Nat.two_pow_pos _)),
      hzxLimEq ▸ Nat.le_trans hbxLe hbxM, Nat.le_trans (biLimbs_mul_two_pow_le _ _) hnoutLe,
      hreLo, hreHi, by rw [hreI, arf_div_shift_neg_eq, habsDiv], hm6⟩)
  · fsteps_straight; exact hJ2 ay (xe - ye) m5 (hJ ax ay (xe - ye) m5 ⟨st2, (zx.natAbs : Int),
      (zy.natAbs : Int), hwf2, PoolState.Extends.refl st2,
      Nat.le_trans (Nat.le_add_right _ M) (Nat.le_succ _),
      BigInt.Denotes.mono hExt2 hdenAx, hdenAy, hzxPos, hzyPos,
      hzxLimEq ▸ Nat.le_trans hbxLe hbxM, hzyLimEq ▸ Nat.le_trans hbyLe hbyM,
      hre0I ▸ Int.le_trans (d_true rfl) (Int.sub_le_sub hxlo hyhi),
      hre0I ▸ Int.le_trans (Int.sub_le_sub hxhi hylo) (d_true rfl),
      by rw [hre0I]; exact habsDiv, hm5⟩)

end
end LeanQbe.T.Examples.Flint.Proofs
