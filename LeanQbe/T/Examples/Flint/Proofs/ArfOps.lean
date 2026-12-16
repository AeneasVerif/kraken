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
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
/-! # FrameCalc WP Proofs for FLINT / Arb `arf` Ops (`28`–`32`) & `flintArfMod_ok` (`ArfOps.lean`)
`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `28`–`32` of `Flint/Src/Arf.lean` and closed `106`-fn `flintArfMod_ok`. -/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Flint.Proofs
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat LeanQbe.T.Std.BigNum.Proofs LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag LeanQbe.T.Examples.Flint.Src.Arf LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext
private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem wp_let_tail {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α} (h : ∀ k, a = k → wp Γ Q X (f k) m) :
    wp Γ Q X (f a) m := h a rfl
private theorem nat_le_sub_step {L s0 s1 c d : Nat}
    (hfree : c + d ≤ L - s0) (hlen : s1 ≤ s0 + d) : c ≤ L - s1 := by
  by_cases hc : c = 0; · subst hc; exact Nat.zero_le _
  have hpos : 0 < L - s0 := Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.pos_of_ne_zero hc) d) hfree
  have hL : c + d + s0 ≤ L := Nat.add_le_of_le_sub (Nat.le_of_lt (Nat.lt_of_sub_pos hpos)) hfree
  exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left hlen c)
    (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact hL))
private theorem bv64_toNat_of_toInt_nn {x : BitVec 64} (h : 0 ≤ x.toInt) :
    (x.toNat : Int) = x.toInt := by
  have hc := x.toInt_eq_toNat_cond
  by_cases hlt : 2 * x.toNat < 2 ^ 64; · simp only [hlt, ↓reduceIte] at hc; exact hc.symm
  simp only [hlt, ↓reduceIte] at hc
  have h1 : (x.toNat : Int) < (2 ^ 64 : Int) := Int.ofNat_lt.mpr x.isLt
  have hneg := Int.sub_lt_sub_right h1 (2 ^ 64 : Int); rw [Int.sub_self] at hneg
  exact absurd h (Int.not_le.mpr (hc ▸ hneg))
private theorem nat_lin_add (a b c d M : Nat) :
    a * M + c + (b * M + d) = (a + b) * M + (c + d) := by rw [Nat.add_mul]; ac_rfl
private theorem nat_lin_le {a b c d M : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    a * M + b ≤ c * M + d := Nat.add_le_add (Nat.mul_le_mul_right M h1) h2
private theorem pool_free_mono {st st' : PoolState} {c d : Nat} (hExt : st.Extends st')
    (hfree : c + d ≤ st.freeLimbs) (hlen : st'.len ≤ st.len + d) : c ≤ st'.freeLimbs := by
  unfold PoolState.freeLimbs at hfree ⊢; rw [hExt.2.2.1]; exact nat_le_sub_step hfree hlen
private theorem nat_div_6m4 {a b M : Nat} (ha : a ≤ M) (hb : b ≤ M) :
    3 * a + 3 * b + 1 ≤ 6 * M + 4 := by
  have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 ha) (Nat.mul_le_mul_left 3 hb))
    (d_true rfl : 1 ≤ 4); rwa [← Nat.add_mul] at h
private theorem int_natAbs_of_neg {z : Int} (h : z < 0) : (z.natAbs : Int) = -z := by
  rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (Int.le_of_lt (Int.neg_pos.mpr h))]
private theorem int_pos_of_ne_not_lt {z : Int} (hne : z ≠ 0) (hn : ¬ z < 0) : 0 < z :=
  Decidable.byContradiction fun h => hne (Int.le_antisymm (Int.not_lt.mp h) (Int.not_lt.mp hn))
private theorem bv64_add_k_fit {s : BitVec 64} {c k : Nat} (hk : k ≤ c) (hc : c < 2 ^ 58)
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
private theorem nat_m1_2m3 (M : Nat) : M + 1 + 1 + (2 * M + 3) = 3 * M + 5 := by
  rw [show (3 : Nat) = 1 + 2 from rfl, Nat.add_mul, Nat.one_mul,
    show (5 : Nat) = 1 + 1 + (1 + 2) from rfl]; ac_rfl
private theorem nat_newton_budget_dec {a b c d s rhs : Nat} (hlt : a < b)
    (hstep : c ≤ d + s) (hinv : d + (b + 1) * s ≤ rhs) : c + (a + 1) * s ≤ rhs := by
  have h1 : (a + 1) * s + s ≤ (b + 1) * s := Nat.succ_mul (a + 1) s ▸
    Nat.mul_le_mul_right s (Nat.succ_le_of_lt (Nat.add_lt_add_right hlt 1))
  have h2 := Nat.add_le_add_right hstep ((a + 1) * s); rw [Nat.add_assoc, Nat.add_comm s] at h2
  exact Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_left h1 d) hinv)
private theorem arf_div_len12 {s0 s1 s2 bx by_ M : Nat} (h1 : s1 ≤ s0 + bx + 1)
    (h2 : s2 ≤ s1 + by_ + 1) (hM : bx + by_ + 4 ≤ M) : s2 ≤ s0 + M := by
  have h := Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right h1 by_) 1)
  have hle : bx + 1 + by_ + 1 ≤ M :=
    (by rw [show (2 : Nat) = 1 + 1 from rfl]; ac_rfl : bx + 1 + by_ + 1 = bx + by_ + 2) ▸
      Nat.le_trans (Nat.add_le_add_left (d_true rfl) _) hM
  rw [Nat.add_assoc s0 bx, Nat.add_assoc s0 (bx + 1), Nat.add_assoc s0 (bx + 1 + by_)] at h
  exact Nat.le_trans h (Nat.add_le_add_left hle s0)
private theorem arf_sqrt_need_bounds {prec prec' : BitVec 64} {bx : Nat} {z : Int}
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
private theorem arf_sqrt_u_k_bounds {precN prec'N bx shN M : Nat} {z : Int}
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
private theorem region_merge_k {scrPtr : BitVec 64} {scrCap k : Nat} {P : Mem 64 → Prop}
    {m : Mem 64} (hk : k ≤ scrCap) (hcap : scrCap < 2 ^ 58)
    (hm : (region scrPtr k ⋆ region (scrPtr + BitVec.ofNat 64 k) (scrCap - k) ⋆ P) m) :
    (region scrPtr scrCap ⋆ P) m := by
  have heq : k + (scrCap - k) = scrCap := Nat.add_sub_of_le hk
  have h := region_merge_step (a := k) (b := scrCap - k)
    (heq.symm ▸ Nat.le_of_lt (Nat.lt_trans hcap (d_true rfl))) hm
  rwa [heq] at h
private def ctxStoreRetExpr (ctx scrPtr : BitVec 64) (scrCap : Nat) (rc : Arg Val i64) :
    Expr Val Cont [i64] :=
  .let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p =>
  .store (Arg.var (t := i64) scrPtr) (Arg.var p.1)
  (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p =>
   .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p.1) (.ret (rc, ())))
private def roundAddErrExpr (ctx poolPtr scrPtr res err pErnd pEprev h re prec' : BitVec 64)
    (scrCap : Nat) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "arf_set_round_fmpz_err"
    (Arg.var poolPtr, Arg.var res, Arg.var pErnd, Arg.var h, Arg.var re, Arg.var prec', ()) fun r =>
  .group (sig := [[]]) (fun _ => .cons (fun _ => ctxStoreRetExpr ctx scrPtr scrCap (Arg.var r.1))
    .nil) fun Js =>
  .let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var r.1) (Arg.imm 0)) fun p =>
  .jnz (Arg.var p.1) (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
    (Arg.var err, Arg.var pErnd, Arg.var pEprev, ()) fun _ => .jump Js.1 ()) (.jump Js.1 ())
private theorem wp_ld {Γ : Env} {t : Ty} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩
private theorem wp_store2_ret_and {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ctx v1 v2 : BitVec 64} {a : Arg Val i64}
    (h : storeOk m i64 (ctx + 8#64) ∧
      storeOk (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) ∧
      Q (a.val, ()) (storeMem (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) v2)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p1 =>
      .store (t := i64) (Arg.var v1) (Arg.var p1.1)
        (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p2 =>
        .store (t := i64) (Arg.var v2) (Arg.var p2.1) (.ret (a, ())))) m := by
  fsteps_straight; exact ⟨h.1, by fsteps_straight; exact ⟨h.2.1, by fsteps_straight; exact h.2.2⟩⟩
private theorem wp_mag_zero_k {Γ} {rs : List Ty} {Q : Post rs} {X m p R}
    {k : Tup Val [] → Expr Val Cont rs} (h : Γ.Has "mag_zero" magZeroSpec)
    (hm : (MagSlot p ⋆ R) m) (hk : ∀ m', (MagAt p (some 0) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "mag_zero" (.var p, ()) k) m :=
  wp_call_spec h ⟨R, hm, hk⟩
private theorem wp_mag_inf_k {Γ} {rs : List Ty} {Q : Post rs} {X m p R}
    {k : Tup Val [] → Expr Val Cont rs} (h : Γ.Has "mag_inf" magInfSpec)
    (hm : (MagSlot p ⋆ R) m) (hk : ∀ m', (MagAt p none ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "mag_inf" (.var p, ()) k) m :=
  wp_call_spec h ⟨R, hm, hk⟩
private theorem wp_mag_ui2exp_k {Γ} {rs : List Ty} {Q : Post rs} {X m p} {e : BitVec 64} {R}
    {k : Tup Val [] → Expr Val Cont rs} (h : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hm : (MagSlot p ⋆ R) m)
    (hk : ∀ v m', magLe (some (dyadicVal 1 e.toInt)) v → (MagAt p v ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "mag_set_ui_2exp_si"
      (.var p, .imm 1, .var e, ()) k) m := wp_call_spec h ⟨R, hm, fun v m' hle _ => hk v m' hle⟩
private theorem wp_arf_const_mag_inf {Γ} {Q : Post [i64]} {X m fn v res err} {st : PoolState} {R}
    (hArf : Γ.Has fn (arfConstSetSpec v)) (hMag : Γ.Has "mag_inf" magInfSpec) (hwf : st.Wf)
    (hm : (ArfSlot res ⋆ MagSlot err ⋆ R) m)
    (hQ : ∀ m', (ArfAt st res v ⋆ MagAt err none ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) fn (.var res, ()) fun _ =>
      .call (as := [i64]) (bs := []) "mag_inf" (.var err, ()) fun _ => .ret (.imm 1, ())) m :=
  wp_call_spec hArf ⟨st, MagSlot err ⋆ R, hwf, fperm% hm, fun _ hm1 =>
    wp_call_spec hMag ⟨ArfAt st res v ⋆ R, fperm% hm1, fun m2 hm2 => hQ m2 (fperm% hm2)⟩⟩
private theorem wp_arf_zero_mag_zero {Γ} {Q : Post [i64]} {X m res err} {st : PoolState} {R}
    (hZero : Γ.Has "arf_zero" arfZeroSpec) (hMag : Γ.Has "mag_zero" magZeroSpec) (hwf : st.Wf)
    (hm : (ArfSlot res ⋆ MagSlot err ⋆ R) m)
    (hQ : ∀ m', (ArfAt st res (.finite 0) ⋆ MagAt err (some 0) ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "arf_zero" (.var res, ()) fun _ =>
      .call (as := [i64]) (bs := []) "mag_zero" (.var err, ()) fun _ => .ret (.imm 1, ())) m :=
  wp_call_spec hZero ⟨st, MagSlot err ⋆ R, hwf, fperm% hm, fun _ hm1 =>
    wp_call_spec hMag ⟨ArfAt st res (.finite 0) ⋆ R, fperm% hm1, fun m2 hm2 => hQ m2 (fperm% hm2)⟩⟩
private theorem wp_bi_bitlen_k {Γ} {rs : List Ty} {Q : Post rs} {X m pool a} {st : PoolState}
    {z : Int} {R} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec) (hwf : st.Wf) (hd : BigInt.Denotes st a z)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (natBitLen z.natAbs), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "arf_bi_bitlen" (.var pool, .var a, ()) k) m :=
  wp_call_spec h ⟨st, z, R, hwf, hd, hm, hk⟩
private theorem wp_bi_is_neg_k {Γ} {rs : List Ty} {Q : Post rs} {X m pool a} {st : PoolState}
    {z : Int} {R} {k : Tup Val [i64] → Expr Val Cont rs} (h : Γ.Has "bi_is_neg" biIsNegSpec)
    (hwf : st.Wf) (hd : BigInt.Denotes st a z) (hm : (BiPool.At pool st ⋆ R) m)
    (hk : wp Γ Q X (k (if z < 0 then 1#64 else 0#64, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "bi_is_neg" (.var pool, .var a, ()) k) m :=
  wp_call_spec h ⟨st, z, R, hwf, hd, hm, hk⟩
private theorem wp_arf_sgn_k {Γ} {rs : List Ty} {Q : Post rs} {X m pool x} {st : PoolState}
    {vx : ArfVal} {R} {k : Tup Val [i64] → Expr Val Cont rs} (h : Γ.Has "arf_sgn" arfSgnSpec)
    (hwf : st.Wf) (hm : (BiPool.At pool st ⋆ ArfAt st x vx ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 (arfSgnVal vx), ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "arf_sgn" (.var pool, .var x, ()) k) m :=
  wp_call_spec h ⟨st, vx, R, hwf, hm, hk⟩
private theorem alloc2_ok_true {p1 p2 : BitVec 64} {ok1 ok2 : Bool}
    (hp1Nz : p1 ≠ 0#64) (hp2Nz : p2 ≠ 0#64)
    (h1F : ok1 = false → true = false ∨ p1 = 0#64) (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64) :
    ok2 = true := by
  cases h2 : ok2; rotate_left; · rfl
  rcases h2F h2 with h1 | h0; rotate_left; · exact absurd h0 hp2Nz
  rcases h1F h1 with h0 | h0; cases h0; exact absurd h0 hp1Nz
private theorem arf_sqrt_restore_repack {ctx poolPtr scrPtr x xm xe xsp : BitVec 64}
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
public section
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
private theorem arf_div_exact_rem0 {znum zden re : Int} (hdenPos : 0 < zden)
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
private theorem arf_div_shs_toInt {prec' : BitVec 64} {bx by_ : Nat} {zx zy : Int}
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
private theorem arf_div_restore_repack {ctx poolPtr scrPtr sCur cCur x y xm xe xsp ym ye ysp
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
private theorem arf_div_alloc3_wp {Γ} {rs : List Ty} {Q : Post rs} {X ctx poolPtr}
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
private theorem loadVal_cell3 {a b c va vb vc P m}
    (hm : ((cell64 a va ⋆ cell64 b vb ⋆ cell64 c vc) ⋆ P) m) :
    loadVal m i64 a = some va ∧ loadVal m i64 b = some vb ∧ loadVal m i64 c = some vc :=
  ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm)⟩
private theorem arf_div_finish_wp {Γ Q X ctx poolPtr scrPtr res err x y xm xe xsp ym ye ysp rh qS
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
private theorem arf_div_shift_wp {Γ} {rs : List Ty} {Q : Post rs} {X poolPtr ax ay}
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

private c0_subexpr_slice! divMidSlice from arf_div_err_body at [] cut [kDiv at [to_group, entry,
  to_jnz, jnzF, to_jnz, jnzF, after_call "arf_is_zero", to_jnz, jnzF, to_group, body 0, to_jnz,
  jnzF, to_jnz, jnzF, to_jnz, jnzF, body 0, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz,
  jnzF, after_call "bi_is_neg", after_call "bi_is_neg", to_group, body 0, to_group, body 0,
  to_group, entry, to_jnz, jnzF, to_jnz, jnzF, after_call "arf_bi_bitlen",
  after_call "arf_bi_bitlen", to_group, body 0]]

theorem arf_div_err_wp (Γ : Env) (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec) (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec) (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hIsZero : Γ.Has "arf_is_zero" arfIsZeroSpec) (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegSpec) (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec) (hDivMod : Γ.Has "bi_divmod" biDivModSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiAdd : Γ.Has "bi_add" biAddSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfDivErrSpec xs m Q X → Func.wp Γ arf_div_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, hscrPos, hscrFit, hbx, hby,
      ⟨hmLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_div_err]
  fsplit_wp divMidSlice_eq; refine wp_let_tail fun kDiv hkDiv => ?_; unfold divMidSlice
  let M := arfDivWorkLimbs bx by_ prec.toNat
  have hMlim : M ≤ biOpLimbLimit / 2 := hmLim
  have hMlimFull : M ≤ biOpLimbLimit := Nat.le_trans hMlim (Nat.div_le_self _ 2)
  have hMltMax : M < biMaxLimbs := Nat.lt_of_le_of_lt hMlim (d_true rfl)
  have hfreeM : 10 * M + 16 ≤ st.freeLimbs := hfree
  have hscrM : 6 * M + 4 ≤ st.scratch.length := hscr
  have hMge : bx + by_ + 4 ≤ M := by
    unfold M arfDivWorkLimbs; rw [Nat.add_right_comm (bx + by_)]; exact Nat.le_add_right _ _
  have hbxM := Nat.le_trans (Nat.le_trans (Nat.le_add_right bx by_) (Nat.le_add_right _ 4)) hMge
  have hbyM := Nat.le_trans (Nat.le_trans (Nat.le_add_left by_ bx) (Nat.le_add_right _ 4)) hMge
  have hM4 : 4 ≤ M := Nat.le_trans (Nat.le_add_left 4 _) hMge
  have hlen0 : st.len ≤ st.len + arfDivCost bx by_ prec.toNat := Nat.le_add_right _ _
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (fperm% hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hmXYu⟩ := arfAt_unpack (fperm% hmXu : (ArfAt st y vy ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (fperm% hmXYu)
  have hldx2 : loadVal m i64 (x + 16#64) = some xsp := loadVal_cell64 (fperm% hmXYu)
  have hldy0 : loadVal m i64 y = some ym := loadVal_cell64 (fperm% hmXYu)
  have hldy2 : loadVal m i64 (y + 16#64) = some ysp := loadVal_cell64 (fperm% hmXYu)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_
  have hNanRet := wp_arf_const_mag_inf (Q := Q) (X := X) hNan hMagInf hwf (fperm% hm) fun _ hm' =>
    (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
      (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm')
  -- 1. Special cases: NaN, y = 0, inf/inf, x/inf, inf/y, 0/y
  refine wp_join0_same (vx = .nan ∨ vy = .nan)
    (fun _ _ => by dsimp only [Blocks.get_here]; exact hNanRet) ?_
  intro Jnan hJnan; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxN _h
  · fsteps_straight; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  fsteps_straight; refine wp_ld hldy2 ?_; fbranch hyN _h
  · fsteps_straight; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, ArbCtxAt ctx st scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ R,
    hwf, fperm% hm, ?_⟩; dsimp only; fbranch hyZ hyNZ; · exact hNanRet
  have hvyNe0 : vy ≠ .finite 0 := fun h0 => by
    rw [h0] at hyNZ; simp only [↓reduceIte] at hyNZ; exact absurd hyNZ (d_true rfl)
  refine wp_join0_same (xsp = 0#64 ∨ ysp = 0#64) ?_ ?_; rotate_left
  · intro Jfin hJfin; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxNF hxF
    · fsteps_straight; refine wp_ld hldy2 ?_; fbranch _h hyF; · exact hNanRet
      fsteps_straight; exact hJfin (Or.inr hyF)
    · fsteps_straight; exact hJfin (Or.inl hxF)
  intro _ _; dsimp only [Blocks.get_here]; fsteps_straight; refine wp_ld hldy2 ?_; fbranch hyNF hyF
  · clear hmU hmXu hmXYu
    exact wp_arf_zero_mag_zero hZero hMagZero hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
        hlen0).1 rfl (fun _ _ _ hqy _ => by subst hqy; exact absurd hwfY.1 hyNF) (fperm% hm')
  fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxNF hxF
  · clear hm hmXu hmXYu
    refine wp_arf_sgn_k hSgn hwf (fperm% hmU) (wp_arf_sgn_k hSgn hwf (fperm% hmU) ?_)
    refine wp_join0 (fun m1 => ∃ vr : ArfVal, (ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆
        MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
    · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]
      exact wp_mag_inf_k hMagInf (fperm% hm1) fun _ hm2 =>
        (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
          (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm2)
    intro Ji hJi; fbranch _h1 _h2
    · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwf, fperm% hmU, fun m1 hm1 => by
        dsimp only; fsteps_straight
        exact hJi m1 ⟨.posInf, fperm% (arbCtx_pack (m := m1) hcap58 (fperm% hm1))⟩⟩
    · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwf, fperm% hmU, fun m1 hm1 => by
        dsimp only; fsteps_straight
        exact hJi m1 ⟨.negInf, fperm% (arbCtx_pack (m := m1) hcap58 (fperm% hm1))⟩⟩
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩ := hwfY
  have hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal zx xe.toInt)) :=
    ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩
  have hwfY : ArfWord.Wf st ym ye ysp (.finite (dyadicVal zy ye.toInt)) :=
    ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩
  have hzyNe : zy ≠ 0 := by intro h0; apply hvyNe0; rw [h0, dyadicVal_zero_mant]
  fsteps_straight; refine wp_ld hldx0 ?_; fbranch hx0 hxNz
  · clear hmU hmXu hmXYu; have hzx0 : zx = 0 := (BigInt.Denotes.eq_one_iff hdx).mp hx0
    refine wp_arf_zero_mag_zero hZero hMagZero hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
        hlen0).1 rfl (fun _ _ hqx hqy _ => ?_) (fperm% hm')
    cases hqx; cases hqy; dsimp only; rw [hzx0, dyadicVal_zero_mant, Rat.div_def, Rat.zero_mul]
    exact arfRatErrCovers_refl 0
  have hzxNe : zx ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hdx).mpr h0)
  have hbxLe : biLimbs zx ≤ bx := arfLimbsLe_extract hbx hldx0 hdx
  have hbyLe : biLimbs zy ≤ by_ := arfLimbsLe_extract hby hldy0 hdy
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  let yCells := cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp
  -- 2. Clamp `prec'`, allocate 3 scratch slots (`rem`, `ediv`, `ernd`)
  fjoin_vars (inv := fun prec' m1 => m = m1 ∧ prec'.toNat = max 1 prec.toNat); rotate_left
  · fbranch hp0 hpNz
    · fsteps_straight; exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide⟩
    · fsteps_straight; exact hJ prec m ⟨rfl, (Nat.max_eq_right (bv64_ne_zero_toNat_pos hpNz)).symm⟩
  rintro ⟨rfl, hprecEq⟩; fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_; fsteps_straight
  refine arf_div_alloc3_wp hAlloc hcap58 hscrPos hscrFit
    (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ yCells ⋆ R)
    (by dsimp only [xCells, yCells]; fperm hmXYu)
    (fun sCur cCur m3 hmF => by
      obtain ⟨h1, h2, hctx⟩ := arf_div_restore_repack (m := m3)
        (P := ArfSlot res ⋆ MagSlot err ⋆ R) hcap58 (PoolState.Extends.refl st) hwfX hwfY
        (by dsimp only [xCells, yCells] at hmF; fperm hmF)
      exact wp_store2_ret_and ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf
        (PoolState.Extends.refl st) hlen0).2 rfl (fperm% hctx)⟩)
    fun wRem m3 h40Le hp1Ne0 hmSlots0 => ?_
  let remP := scrPtr; let edivP := scrPtr + 8#64; let erndP := scrPtr + 24#64
  have ⟨hx3_0, hx3_1, _⟩ := loadVal_cell3 (fperm% hmSlots0 : (xCells ⋆ _) m3)
  have ⟨hy3_0, hy3_1, _⟩ := loadVal_cell3 (fperm% hmSlots0 : (yCells ⋆ _) m3)
  obtain ⟨DT, hDT⟩ : ∃ DT : Mem 64 → Prop, DT = (cell64 ctx poolPtr ⋆
    cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
    region (scrPtr + 40#64) (scrCap - 40) ⋆ xCells ⋆ yCells ⋆ R) := ⟨_, rfl⟩
  have hmSlots : (BiPool.At poolPtr st ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m3 := by
    rw [hDT]; dsimp only [remP, edivP, erndP]; fperm hmSlots0
  clear hm hmU hmXu hmXYu hmSlots0
  refine wp_ld hx3_0 ?_; fsteps_straight; refine wp_ld hx3_1 ?_
  refine wp_ld hy3_0 ?_; fsteps_straight; refine wp_ld hy3_1 ?_
  refine wp_bi_is_neg_k hIsNeg hwf hdx (fperm% hmSlots)
    (wp_bi_is_neg_k hIsNeg hwf hdy (fperm% hmSlots) ?_)
  rw [wp_let_xor_eq]; dsimp only [lift2, Arg.val]
  -- 3. `ax = |zx|`, `ay = |zy|`
  fjoin_vars (inv := fun ax m4 => ∃ st1 : PoolState, st1.Wf ∧ st.Extends st1 ∧
    st1.len ≤ st.len + bx + 1 ∧ BigInt.Denotes st1 ax (zx.natAbs : Int) ∧
    (BiPool.At poolPtr st1 ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m4); rotate_left
  · fbranch hxneg hxnn
    · have hzxN : zx < 0 := Decidable.byContradiction fun h => by simp [h] at hxneg
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zx, _, hwf, hdx, Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hbxLe hbxM) 1)
          (Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left M (d_true rfl)) (d_true rfl))
            hfreeM),
        fperm% hmSlots, fun ax st1 m4 hwf1 hExt1 hlen1 _ hdenAx hm4 => ?_⟩
      dsimp only; fsteps_straight
      exact hJ ax m4 ⟨st1, hwf1, hExt1,
        Nat.le_trans hlen1 (Nat.add_le_add_right (Nat.add_le_add_left hbxLe st.len) 1),
        by rw [int_natAbs_of_neg hzxN]; exact hdenAx, fperm% hm4⟩
    · have hzxNn : 0 ≤ zx := Int.not_lt.mp fun h => by simp [h] at hxnn
      fsteps_straight; exact hJ xm m3 ⟨st, hwf, PoolState.Extends.refl st,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _),
        by rw [Int.natAbs_of_nonneg hzxNn]; exact hdx, hmSlots⟩
  rintro ⟨st1, hwf1, hExt1, hlen1, hdenAx, hm4⟩
  fjoin_vars (inv := fun ay m5 => ∃ st2 : PoolState, st2.Wf ∧ st1.Extends st2 ∧
    st2.len ≤ st1.len + by_ + 1 ∧ BigInt.Denotes st2 ay (zy.natAbs : Int) ∧
    (BiPool.At poolPtr st2 ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m5); rotate_left
  · fbranch hyneg hynn
    · have hzyN : zy < 0 := Decidable.byContradiction fun h => by simp [h] at hyneg
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zy, _, hwf1, BigInt.Denotes.mono hExt1 hdy,
        Nat.le_trans (Nat.add_le_add_right hbyLe 1) (pool_free_mono hExt1 (Nat.le_trans
          ((by rw [show (2 : Nat) = 1 + 1 from rfl]; ac_rfl :
            by_ + 1 + (bx + 1) = bx + by_ + 2) ▸ Nat.le_trans (Nat.le_trans
            (Nat.add_le_add_left (d_true rfl) _) hMge) (Nat.le_trans
            (Nat.le_mul_of_pos_left M (d_true rfl)) (Nat.le_add_right _ 16))) hfreeM)
          (by rw [← Nat.add_assoc]; exact hlen1)),
        fperm% hm4, fun ay st2 m5 hwf2 hExt2 hlen2 _ hdenAy hm5 => ?_⟩
      dsimp only; fsteps_straight
      exact hJ ay m5 ⟨st2, hwf2, hExt2,
        Nat.le_trans hlen2 (Nat.add_le_add_right (Nat.add_le_add_left hbyLe st1.len) 1),
        by rw [int_natAbs_of_neg hzyN]; exact hdenAy, fperm% hm5⟩
    · have hzyNn : 0 ≤ zy := Int.not_lt.mp fun h => by simp [h] at hynn
      fsteps_straight; exact hJ ym m4 ⟨st1, hwf1, PoolState.Extends.refl st1,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _),
        by rw [Int.natAbs_of_nonneg hzyNn]; exact BigInt.Denotes.mono hExt1 hdy, hm4⟩
  rintro ⟨st2, hwf2, hExt2, hlen2, hdenAy, hm5⟩
  refine wp_join0_same False (fun _ hf => hf.elim) fun _ _ => ?_
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenAx)
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenAy)
  refine wp_bi_bitlen_k hBitlen hwf2 (BigInt.Denotes.mono hExt2 hdenAx) (fperm% hm5)
    (wp_bi_bitlen_k hBitlen hwf2 hdenAy (fperm% hm5) ?_)
  rw [wp_let_add_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_sub_eq]; dsimp only [lift2, Arg.val]
  have hblxLt := Nat.le_trans (natBitLen_le_64_mul_biLimbs zx) (Nat.mul_le_mul_left 64 hbxLe)
  have hblyLt := Nat.le_trans (natBitLen_le_64_mul_biLimbs zy) (Nat.mul_le_mul_left 64 hbyLe)
  have hpDivEq : prec'.toNat / 64 = prec.toNat / 64 := by
    rw [hprecEq]; by_cases hp : prec.toNat = 0; · rw [hp]; rfl
    · rw [Nat.max_eq_right (Nat.pos_of_ne_zero hp)]
  have hM' : M = arfDivWorkLimbs bx by_ prec'.toNat := by unfold M arfDivWorkLimbs; rw [hpDivEq]
  let shBv : BitVec 64 := (prec' + 2) + BitVec.ofNat 64 (natBitLen (zy.natAbs : Int).natAbs) -
    BitVec.ofNat 64 (natBitLen (zx.natAbs : Int).natAbs)
  have hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int) :=
    arf_div_shs_toInt (prec' := prec') (bx := bx) (by_ := by_) hblxLt hblyLt
      (by have h := hMlim; rw [hM'] at h; exact h)
  have hre0I : (xe - ye).toInt = xe.toInt - ye.toInt := bv64_toInt_sub_small
    (Int.le_trans (d_true rfl) (Int.sub_le_sub hxlo hyhi))
    (Int.lt_of_le_of_lt (Int.sub_le_sub hxhi hylo) (d_true rfl))
  have habsDiv := dyadicVal_div_abs (zx := zx) (xe := xe.toInt) (ye := ye.toInt) hzyNe
  -- 4. Shift `ax` or `ay` by `sh_s = prec' + 2 + bl(y) - bl(x)`
  refine arf_div_shift_wp hShl hwf2 hExt1 hExt2 hlen1 hlen2 hdenAx hdenAy hM' hMlim hMge
    hfreeM hscrM hbxLe hbyLe hzxNe hzyNe hxlo hxhi hylo hyhi rfl hre0I hshsI habsDiv
    (fperm% hm5 : (BiPool.At poolPtr st2 ⋆ (cell64 remP wRem ⋆ MagSlot edivP ⋆
      MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ DT)) m5)
    fun num den re m6 h6 => ?_
  rcases h6 with ⟨st3, znum, zden, hwf3, hExt3, hlen3, hdenNum, hdenDen, hnumPos, hdenPos,
    hlimNum, hlimDen, hreLo, hreHi, hdivAbsEq, hm6⟩
  have hlen3S : st3.len ≤ st.len + (2 * M + 1) := by
    have h := Nat.le_trans hlen3
      (Nat.add_le_add_right (Nat.add_le_add_right (arf_div_len12 hlen1 hlen2 hMge) M) 1)
    rwa [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc M, ← Nat.two_mul] at h
  clear hM' hblxLt hblyLt hpDivEq hshsI hre0I habsDiv hbxLe hbyLe hxlo hxhi hylo hyhi
    hxF hyF hxsp hysp hdx hdy hzx0' hzy0' hldx0 hldx2 hldy0 hldy2 hJnan hvyNe0
    hdenAx hdenAy hm5 hprecEq hscrPos hscrFit hbx hby hmLim hfree hscr hlen1 hlen2
    hx3_0 hx3_1 hy3_0 hy3_1
  rw [← hkDiv]
  refine wp_join0_same False (fun _ hf => hf.elim) fun _ _ => ?_
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenNum)
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenDen)
  obtain ⟨hokRem, hm6r⟩ := store_cell64 1#64 (fperm% hm6 : (cell64 remP wRem ⋆ _) m6)
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨hokRem, ?_⟩
  -- 5. `bi_divmod`, round quotient to nearest, apply sign, final `arf_set_round_fmpz_err`
  have hfree3 : 8 * M + 15 ≤ st3.freeLimbs := pool_free_mono
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3))
    (nat_lin_add 8 2 15 1 M ▸ hfreeM) hlen3S
  have hscr3 : 6 * M + 4 ≤ st3.scratch.length := by
    rw [hExt3.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; exact hscrM
  refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, znum, zden, 1#64, _, hwf3, hdenNum, hdenDen,
    Nat.le_trans hlimNum hMlimFull, Nat.le_trans hlimDen hMlimFull,
    Nat.le_trans (Nat.le_trans
      (Nat.add_le_add_right (Nat.two_mul M ▸ Nat.add_le_add hlimNum hlimDen) 2)
      (nat_lin_le (d_true rfl) (d_true rfl))) hfree3,
    Nat.le_trans (nat_div_6m4 hlimNum hlimDen) hscr3,
    by unfold optCell64; simp only [hp1Ne0, ↓reduceIte]; fperm hm6r,
    fun h0 => absurd h0 (Int.ne_of_gt hdenPos),
    fun _ qh rh st4 m7 hwf4 hExt4 hlen4 hqNz hdenQ hremD hm7 => ?_⟩
  dsimp only; simp only [optCell64, hp1Ne0, ↓reduceIte] at hlen4 hm7
  obtain ⟨hrNz, hdenR⟩ := hremD hp1Ne0; fbranch h0 _h; · exact absurd h0 hqNz
  refine wp_ld (loadVal_cell64 (fperm% hm7)) ?_
  have hqLim : biLimbs (znum.ediv zden) ≤ M :=
    Nat.le_trans (biLimbs_ediv_le _ _ (Int.ne_of_gt hdenPos)) hlimNum
  have hrLim : biLimbs (znum.emod zden) ≤ M :=
    Nat.le_trans (biLimbs_emod_le _ _ (Int.ne_of_gt hdenPos)) hlimDen
  have hlen4M : st4.len ≤ st3.len + (2 * M + 2) := Nat.le_trans hlen4 (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.two_mul M ▸ Nat.add_le_add hlimNum hlimDen) 2) _)
  have hfree4 : 6 * M + 13 ≤ st4.freeLimbs :=
    pool_free_mono hExt4 (nat_lin_add 6 2 13 2 M ▸ hfree3) hlen4M
  have hscr4 : 6 * M + 4 ≤ st4.scratch.length := by rw [hExt4.2.2.2.1]; exact hscr3
  fjoin_vars (inv := fun qF m8 => ∃ (st5 : PoolState) (zqF : Int) (vediv : Option Rat),
    st5.Wf ∧ st4.Extends st5 ∧ st5.len ≤ st4.len + 2 * M + 5 ∧
    BigInt.Denotes st5 qF zqF ∧ biLimbs zqF ≤ M + 1 ∧
    ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs
      (.finite (dyadicVal zqF re.toInt)) vediv ∧
    (BiPool.At poolPtr st5 ⋆ cell64 remP rh ⋆ MagAt edivP vediv ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m8); rotate_left
  · fbranch hr0 hrNz'
    · have hremEq0 : znum.emod zden = 0 := (BigInt.Denotes.eq_one_iff hdenR).mp hr0
      refine wp_mag_zero_k hMagZero (fperm% hm7) fun m7z hm7z => ?_; fsteps_straight
      refine hJ qh m7z ⟨st4, znum.ediv zden, some 0, hwf4, PoolState.Extends.refl st4,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 5), hdenQ,
        Nat.le_succ_of_le hqLim, ?_, fperm% hm7z⟩
      rw [← hdivAbsEq, arf_div_exact_rem0 hdenPos hremEq0]; exact arfRatErrCovers_refl _
    have hremNe0 : znum.emod zden ≠ 0 := fun h0 => hrNz' ((BigInt.Denotes.eq_one_iff hdenR).mpr h0)
    have hrShl : arfShlLimbs (biLimbs (znum.emod zden)) (1 : BitVec 64).toNat =
        biLimbs (znum.emod zden) + 1 := by
      unfold arfShlLimbs
      simp only [show (1 : BitVec 64).toNat = 1 from rfl, Nat.reduceDiv, Nat.reduceMod,
        ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, Nat.add_zero]
    have hM1Max : M + 1 < biMaxLimbs :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hMlim 1) (d_true rfl)
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, znum.emod zden, _, hwf4, hdenR, fun _ _ _ _ =>
        ⟨hrShl ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hrLim 1) hM1Max,
          hrShl ▸ Nat.le_trans (Nat.add_le_add_right hrLim 2)
            (Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left M (d_true rfl)) (d_true rfl))
              hfree4)⟩,
      fperm% hm7, fun r2 st4a m7a hwf4a hExt4a hlen4a hnonOom _ hr2Spec hm7a => ?_⟩
    dsimp only
    have hr2Nz : r2 ≠ 0#64 := hnonOom hremNe0 (d_true rfl)
      (hrShl ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hrLim 1) hM1Max)
      (hrShl ▸ Nat.le_trans (Nat.add_le_add hrLim (Nat.add_le_add_right hrLim 1))
        (by rw [← Nat.add_assoc, ← Nat.two_mul]
            exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right M (d_true rfl)) (d_true rfl))
              hscr4))
    have hr2NeOom : r2 ≠ biOom := hr2Nz; simp only [hr2NeOom, ↓reduceIte, hrShl] at hlen4a
    have hlen4aM : st4a.len ≤ st4.len + (M + 2) :=
      Nat.le_trans hlen4a (Nat.add_le_add_left (Nat.add_le_add_right hrLim 2) _)
    fbranch h0 _h; · exact absurd h0 hr2Nz
    have hdenR2 := hr2Spec.resolve_left hr2Nz
    fjoin_vars (inv := fun q' m7b => ∃ st5 : PoolState, st5.Wf ∧ st4a.Extends st5 ∧
      st5.len ≤ st4a.len + M + 2 ∧ BigInt.Denotes st5 q'
        (if zden ≤ 2 * znum.emod zden then znum.ediv zden + 1 else znum.ediv zden) ∧
      (BiPool.At poolPtr st5 ⋆ cell64 remP rh ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
        ArfSlot res ⋆ MagSlot err ⋆ DT) m7b); rotate_left
    · refine wp_call_spec hBiCmp ⟨st4a, _, zden, _, hwf4a, hdenR2,
        BigInt.Denotes.mono (PoolState.Extends.trans hExt4 hExt4a) hdenDen, fperm% hm7a, ?_⟩
      dsimp only; fbranch hge hlt
      · rw [show (1 : BitVec 64).toNat = 1 from rfl] at hge
        have h2rGe : zden ≤ 2 * znum.emod zden := Decidable.byContradiction fun h => by
          have h1 : znum.emod zden * ((2 ^ 1 : Nat) : Int) < zden := by
            rw [show ((2 ^ 1 : Nat) : Int) = 2 from rfl, Int.mul_comm]; exact Int.not_le.mp h
          have h2 := (bv_slt_true_iff _ _).mp ((cmpInt64_lt_zero_iff_kit _ _).mpr h1)
          rw [bv64_zero_toInt] at h2; exact Int.not_lt.mpr hge h2
        have hqMax : max (biLimbs (znum.ediv zden)) (biLimbs 1) ≤ M :=
          Nat.max_le.mpr ⟨hqLim, by rw [biLimbs_one]; exact Nat.le_trans (d_true rfl) hM4⟩
        refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨st4a, znum.ediv zden, 1, _, hwf4a, BigInt.Denotes.mono hExt4a hdenQ,
          BigInt.Denotes.one st4a, Nat.le_trans hqLim hMlimFull,
          by rw [biLimbs_one]; exact d_true rfl,
          Nat.le_trans (Nat.add_le_add_right hqMax 2) (pool_free_mono hExt4a (Nat.le_trans
            ((by rw [Nat.two_mul, show (4 : Nat) = 2 + 2 from rfl]; ac_rfl :
              M + 2 + (M + 2) = 2 * M + 4) ▸ nat_lin_le (d_true rfl) (d_true rfl)) hfree4) hlen4aM),
          by rw [hExt4a.2.2.2.1, biLimbs_one]
             have hmax : max (biLimbs (znum.ediv zden)) 1 ≤ M := by rw [← biLimbs_one]; exact hqMax
             have h2 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hqLim 1) hmax) 1
             exact Nat.le_trans ((by rw [Nat.two_mul]; ac_rfl : M + 1 + M + 1 = 2 * M + 2) ▸ h2)
               (Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl)) hscr4),
          fperm% hm7a, fun q' st5 m7b hwf5 hExt5 hlen5 hq'Nz hdenQ' hm7b => ?_⟩
        dsimp only; fbranch h0 _h; · exact absurd h0 hq'Nz
        fsteps_straight; exact hJ q' m7b ⟨st5, hwf5, hExt5,
          Nat.le_trans hlen5 (Nat.add_le_add_right (Nat.add_le_add_left hqMax st4a.len) 2),
          by simp [h2rGe]; exact hdenQ', fperm% hm7b⟩
      · have h2rLt : ¬ zden ≤ 2 * znum.emod zden := by
          have h1 := cmpInt64_toInt_lt_zero hlt
          rw [show (1 : BitVec 64).toNat = 1 from rfl, show ((2 ^ 1 : Nat) : Int) = 2 from rfl,
            Int.mul_comm] at h1; exact Int.not_le.mpr h1
        fsteps_straight; exact hJ qh m7a ⟨st4a, hwf4a, PoolState.Extends.refl st4a,
          Nat.le_trans (Nat.le_add_right _ M) (Nat.le_add_right _ 2),
          by simp [h2rLt]; exact BigInt.Denotes.mono hExt4a hdenQ, fperm% hm7a⟩
    rintro ⟨st5, hwf5, hExt5, hlen5, hdenQ', hm7b⟩
    have hre1I : (re - BitVec.signExtend 64 (1 : BitVec 32)).toInt = re.toInt - 1 := by
      rw [bv64_toInt_sub_small
        (by rw [bv64_sext32_1_toInt]
            exact Int.le_trans (d_true rfl) (Int.sub_le_sub_right hreLo 1))
        (by rw [bv64_sext32_1_toInt]; exact Int.lt_of_le_of_lt (Int.sub_le_self _ (d_true rfl))
              (Int.lt_of_le_of_lt hreHi (d_true rfl))), bv64_sext32_1_toInt]
    dsimp only [op2]; rw [wp_let_sext_eq, wp_let_sub_eq]; dsimp only [lift2, Arg.val]
    refine wp_mag_ui2exp_k hMagUi2Exp (fperm% hm7b) fun veD m7c hleD hm7c => ?_; fsteps_straight
    have hq'Lim : biLimbs
        (if zden ≤ 2 * znum.emod zden then znum.ediv zden + 1 else znum.ediv zden) ≤ M + 1 := by
      by_cases h : zden ≤ 2 * znum.emod zden <;> simp only [h, ↓reduceIte]
      · exact Nat.le_trans (biLimbs_add_le _ _) (Nat.add_le_add_right
          (Nat.max_le.mpr ⟨hqLim, by rw [biLimbs_one]; exact Nat.le_trans (d_true rfl) hM4⟩) 1)
      · exact Nat.le_succ_of_le hqLim
    refine hJ q' m7c ⟨st5, _, veD, hwf5, PoolState.Extends.trans hExt4a hExt5, ?_,
      hdenQ', hq'Lim, ?_, fperm% hm7c⟩
    · have h := Nat.le_trans hlen5 (Nat.add_le_add_right (Nat.add_le_add_right hlen4aM M) 2)
      have heq : st4.len + (M + 2) + M + 2 = st4.len + 2 * M + 4 := by
        rw [Nat.two_mul, show (4 : Nat) = 2 + 2 from rfl]; ac_rfl
      exact Nat.le_trans (heq ▸ h) (Nat.le_succ _)
    · rw [← hdivAbsEq]
      refine arf_div_round_half hdenPos (Int.mul_ediv_add_emod znum zden).symm
        (Int.emod_nonneg _ (Int.ne_of_gt hdenPos))
        (by have := Int.emod_lt znum (Int.ne_of_gt hdenPos)
            simpa [Int.natAbs_of_nonneg (Int.le_of_lt hdenPos)] using this)
        _ rfl re.toInt (by rw [hre1I] at hleD; exact hleD)
  rintro ⟨st5, zqF, vediv, hwf5, hExt5, hlen5, hdenQF, hlimQF, hcovAbs, hm8⟩
  have hlen5S : st5.len ≤ st.len + (6 * M + 8) := by
    have h34 : st4.len ≤ st.len + (4 * M + 3) := by
      have h := Nat.le_trans hlen4M (Nat.add_le_add_right hlen3S _)
      rwa [Nat.add_assoc, nat_lin_add 2 2 1 2 M] at h
    have h := Nat.le_trans hlen5 (Nat.add_le_add_right (Nat.add_le_add_right h34 (2 * M)) 5)
    rwa [Nat.add_assoc st.len (4 * M + 3), Nat.add_assoc st.len,
      Nat.add_assoc (4 * M + 3), nat_lin_add 4 2 3 5 M] at h
  have hrnegIff : (((if zx < 0 then 1#64 else 0#64) ^^^ (if zy < 0 then 1#64 else 0#64)) ≠
      0#64) ↔ ((zx < 0) ≠ (zy < 0)) := by
    by_cases hx : zx < 0 <;> by_cases hy : zy < 0 <;> simp [hx, hy]
  fjoin_vars (inv := fun qS m9 => ∃ (st6 : PoolState) (zqS : Int),
    st6.Wf ∧ st5.Extends st6 ∧ st6.len ≤ st5.len + M + 2 ∧
    BigInt.Denotes st6 qS zqS ∧ biLimbs zqS ≤ M + 1 ∧
    ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt)
      (.finite (dyadicVal zqS re.toInt)) vediv ∧
    (BiPool.At poolPtr st6 ⋆ cell64 remP rh ⋆ MagAt edivP vediv ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m9); rotate_left
  · obtain ⟨hdivNeg, hdivPos⟩ :=
      dyadicVal_div_sign_eq (xe := xe.toInt) (ye := ye.toInt) hzxNe hzyNe
    fbranch hrnegNz hrneg0
    · refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st5, zqF, _, hwf5, hdenQF, Nat.le_trans (Nat.add_le_add_right hlimQF 1)
          (pool_free_mono (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
            (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5))))
            (Nat.le_trans ((by rw [show (7 : Nat) = 1 + 6 from rfl, Nat.add_mul, Nat.one_mul,
              show (10 : Nat) = 1 + 1 + 8 from rfl]; ac_rfl :
              M + 1 + 1 + (6 * M + 8) = 7 * M + 10) ▸ nat_lin_le (d_true rfl) (d_true rfl)) hfreeM)
            hlen5S),
        fperm% hm8, fun qs st6 m9 hwf6 hExt6 hlen6 _ hdenNeg hm9 => ?_⟩
      dsimp only; fsteps_straight
      exact hJ qs m9 ⟨st6, -zqF, hwf6, hExt6,
        Nat.le_trans hlen6 (Nat.add_assoc st5.len M 2 ▸ Nat.add_le_add_left
          (Nat.add_le_add_right hlimQF 1) _), hdenNeg, by rw [biLimbs_neg]; exact hlimQF,
        by rw [hdivNeg (hrnegIff.mp hrnegNz), dyadicVal_neg]; exact arfRatErrCovers_neg hcovAbs,
        fperm% hm9⟩
    · have hsame : (zx < 0) ↔ (zy < 0) := by
        by_cases hx : zx < 0 <;> by_cases hy : zy < 0 <;> simp [hx, hy] at hrneg0 ⊢
      fsteps_straight; exact hJ qF m8 ⟨st5, zqF, hwf5, PoolState.Extends.refl st5,
        Nat.le_trans (Nat.le_add_right _ M) (Nat.le_add_right _ 2),
        hdenQF, hlimQF, by rwa [← hdivPos hsame] at hcovAbs, hm8⟩
  rintro ⟨st6, zqS, hwf6, hExt6, hlen6, hdenQS, hlimQS, hcovSign, hm9⟩
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenQS)
  have hlen6S : st6.len ≤ st.len + 7 * M + 12 := by
    have h := Nat.le_trans hlen6 (Nat.add_le_add_right (Nat.add_le_add_right hlen5S M) 2)
    have heq : st.len + (6 * M + 8) + M + 2 = st.len + 7 * M + 10 := by
      rw [show (7 : Nat) = 6 + 1 from rfl, Nat.add_mul, Nat.one_mul,
        show (10 : Nat) = 8 + 2 from rfl]; ac_rfl
    exact Nat.le_trans (heq ▸ h) (Nat.add_le_add_left (d_true rfl : 10 ≤ 12) _)
  exact arf_div_finish_wp hRound hMagAdd h40Le hcap58 hwf6
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
      (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4
        (PoolState.Extends.trans hExt5 hExt6)))))
    hdenQS rfl hlimQS hlen6S hfreeM hwfX hwfY hcovSign
    (by rw [hDT] at hm9; dsimp only [remP, edivP, erndP, xCells, yCells] at hm9; fperm hm9) hQ

theorem arf_set_fmpq_err_wp (Γ : Env) (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec) (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hSetFmpz : Γ.Has "arf_set_fmpz" arfSetFmpzSpec) (hDiv : Γ.Has "arf_div_err" arfDivErrSpec) :
    ∀ xs m Q X, arfSetFmpqErrSpec xs m Q X → Func.wp Γ arf_set_fmpq_err.body xs m Q X := by
  rintro ⟨ctx, res, err, qPtr, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, q, R, hwf, hscrPos, hscrFit, hbud, hm, hQ⟩
  let _ := And.intro hNan hMagInf; dsimp only [Func.wp, arf_set_fmpq_err, arf_set_fmpq_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdv, hqCells, hdn, hdd⟩, hrest⟩ :=
    sep_iff.mp (fperm% hmU : (BigRat.AtRat st qPtr q ⋆ _) m)
  let qPair := cell64 qPtr hn ⋆ cell64 (qPtr + 8#64) hdv
  have hflat : (qPair ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
      region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) m := by
    have h0 : (qPair ⋆ _) m := sep_iff.mpr ⟨m1, m2, hu, hd, hqCells, hrest⟩; fperm h0
  have hrepackQ : ∀ {stF : PoolState} {P : Mem 64 → Prop} {mF : Mem 64}, st.Extends stF →
      (qPair ⋆ P) mF → (BigRat.AtRat stF qPtr q ⋆ P) mF := fun hExtF hmF => by
    obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hmF
    exact sep_iff.mpr ⟨ma, mb, hua, hda,
      ⟨hn, hdv, hma, BigInt.Denotes.mono hExtF hdn, BigInt.Denotes.mono hExtF hdd⟩, hmb⟩
  have hdenNe : hdv ≠ 1#64 := fun h1 =>
    Nat.ne_of_gt q.den_pos (Int.ofNat.inj ((BigInt.Denotes.eq_one_iff hdd).mp h1))
  fsteps_straight; refine wp_ld (loadVal_cell64 (by dsimp only [qPair] at hflat; fperm hflat)) ?_
  fbranch hd0 _h; · exact absurd hd0 hdenNe
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_; fsteps_straight
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ qPair ⋆ R)
    (fperm% hflat)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (d_true rfl) (d_true rfl)
    (d_true rfl) ht0 fun aP ok1 mA h1T h1F ht1 =>
    allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (d_true rfl) (d_true rfl)
      (d_true rfl) ht1 fun bP ok2 mB h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) (fun _ _ => by
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨hok1, hok2, hctx⟩ := arbCtx_restore_hdr (m := mB) hcap58 (fperm% hmF)
    exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st) (Nat.le_add_right _ _)).2 rfl (fperm% (hrepackQ (mF := storeMem
        (storeMem mB i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap))
        (PoolState.Extends.refl st) (by dsimp only [qPair]; fperm hctx)))⟩) fun Jf hJf => ?_
  fbranch ha0 haNz
  · fsteps_straight; exact hJf (by cases ok2; rfl; exact absurd ha0 (h1T (h2T rfl).1).2.2)
  fbranch hb0 hbNz
  · fsteps_straight; exact hJf (by cases ok2; rfl; exact absurd hb0 (h2T rfl).2.2)
  have hok2T : ok2 = true := alloc2_ok_true haNz hbNz h1F h2F
  obtain ⟨hok1T, hbEq, _⟩ := h2T hok2T; obtain ⟨_, haEq, _⟩ := h1T hok1T
  obtain ⟨u2, h48Le, hu2Eq, hmB⟩ := ht2; have hu2 : u2 = 48 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at haEq
  simp only [Nat.zero_add] at hbEq; subst hu2; rcases haEq.symm with rfl; subst hbEq
  have hmSlotAB : (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ cell64 ctx poolPtr ⋆
      cell64 (ctx + 8#64) (scrPtr + 48#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 48)) ⋆
      region (scrPtr + 48#64) (scrCap - 48) ⋆ BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆
      qPair ⋆ R) mB := by
    rw [region_split (a := scrPtr) (n1 := 24) (n2 := 24) (d_true rfl)] at hmB
    have h1 := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
      (fperm% hmB : (region scrPtr 24 ⋆ _) mB)
    have h2 := sep_mono (P' := ArfSlot (scrPtr + 24#64)) (fun _ h => region24_to_arfSlot h)
      (fperm% h1 : (region (scrPtr + 24#64) 24 ⋆ _) mB)
    dsimp only [qPair]; fperm h2
  refine wp_join0_same False (fun _ hf => hf.elim) fun _ _ => ?_
  fsteps_straight
  refine wp_ld (loadVal_cell64 (by dsimp only [qPair] at hmSlotAB; fperm hmSlotAB)) ?_
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, q.num, _, hwf, hdn, fperm% hmSlotAB, fun mC hlimA hmC => ?_⟩; dsimp only
  obtain ⟨am0, ae0, asp0, hwa0, hmCu⟩ := arfAt_unpack (fperm% hmC : (ArfAt st scrPtr _ ⋆ _) mC)
  have hlda0 : loadVal mC i64 scrPtr = some am0 := loadVal_cell64 (fperm% hmCu)
  fguard; fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmCu)) ?_
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (q.den : Int), _, hwf, hdd, fperm% hmCu, fun mD hlimB hmD => ?_⟩; dsimp only; fguard
  have hlimA' := arfLimbsLe_mono_ext (PoolState.Extends.refl st) hlda0
    (loadVal_cell64 (fperm% hmD)) ⟨ae0, asp0, hwa0⟩ hlimA
  have hmDp := arfAt_pack (m := mD) hwa0 (fperm% hmD)
  obtain ⟨hscrPos2, hscrFit2, hcapSub2⟩ := bv64_add_k_fit h48Le hcap58 hscrPos hscrFit
  have hctxD := arbCtx_pack (m := mD) (cap := scrCap - 48) hcapSub2 (fperm% hmDp :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 48#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 48)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 48#64) (scrCap - 48) ⋆ _) mD)
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨st, scrPtr + 48#64, scrCap - 48, biLimbs q.num, biLimbs (q.den : Int),
    .finite (q.num : Rat), .finite ((q.den : Int) : Rat), qPair ⋆ R,
    hwf, hscrPos2, hscrFit2, hlimA', hlimB, hbud, by dsimp only [qPair]; fperm hctxD,
    fun rc stF vr er mE _ hwfF hExtF hlenF => ?_⟩
  have hrestore : ∀ {P : Mem 64 → Prop} {mX : Mem 64},
      (ArbCtxAt ctx stF (scrPtr + 48#64) (scrCap - 48) ⋆ ArfAt stF scrPtr (.finite (q.num : Rat)) ⋆
        ArfAt stF (scrPtr + 24#64) (.finite ((q.den : Int) : Rat)) ⋆ qPair ⋆ P) mX →
      storeOk mX i64 (ctx + 8#64) ∧
      storeOk (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      (ArbCtxAt ctx stF scrPtr scrCap ⋆ BigRat.AtRat stF qPtr q ⋆ P)
        (storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)) := fun {P} {mX} hmX => by
    obtain ⟨pp, _, hmXu⟩ := arbCtx_unpack (fperm% hmX :
      (ArbCtxAt ctx stF (scrPtr + 48#64) (scrCap - 48) ⋆ _) mX)
    have h1 := arfAt_to_region24_sep (fperm% hmXu : (ArfAt stF scrPtr _ ⋆ _) mX)
    have h2 := arfAt_to_region24_sep (fperm% h1 : (ArfAt stF (scrPtr + 24#64) _ ⋆ _) mX)
    have h3 := region_merge_step (a := 24) (b := 24) (d_true rfl)
      (fperm% h2 : (region scrPtr 24 ⋆ region (scrPtr + 24#64) 24 ⋆ _) mX)
    have h4 := region_merge_k (k := 48) h48Le hcap58
      (fperm% h3 : (region scrPtr 48 ⋆ region (scrPtr + 48#64) (scrCap - 48) ⋆ _) mX)
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtx_restore_hdr (m := mX) hcap58 (fperm% h4)
    exact ⟨hok1, hok2, fperm% (hrepackQ (mF := storeMem (storeMem mX i64 (ctx + 8#64) scrPtr)
      i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap)) hExtF (by dsimp only [qPair]; fperm hctxF))⟩
  constructor
  · intro h1 hcov hmE; subst h1; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrestore (mX := mE) (P := ArfAt stF res vr ⋆ MagAt err er ⋆ R)
      (fperm% hmE)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 1#64 stF vr er _ (Or.inr rfl) hwfF hExtF hlenF).1 rfl (by
        have hdNe : ((q.den : Int) : Rat) ≠ 0 := by
          rw [Rat.intCast_natCast]; exact Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
        have h1 := hcov (q.num : Rat) ((q.den : Int) : Rat) rfl rfl hdNe
        dsimp only at h1; rwa [Rat.intCast_natCast, rat_num_div_den] at h1) (fperm% hmFin)⟩
  · intro h0 hmE; subst h0; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrestore (mX := mE) (P := ArfSlot res ⋆ MagSlot err ⋆ R)
      (fperm% hmE)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 0#64 stF vr er _ (Or.inl rfl) hwfF hExtF hlenF).2 rfl (fperm% hmFin)⟩
private theorem arf_sqrt_finish_wp {Γ Q X ctx poolPtr scrPtr res err x xm xe xsp sH u}
    {reBv prec' : BitVec 64} {scrCap bx precN M} {zu : Nat} {k} {st st1 st2 stB : PoolState}
    {z : Int} {R mB}
    (hBiMul : Γ.Has "bi_mul" biMulSpec) (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (h32Le : 32 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwfB : stB.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExtB : st2.Extends stB)
    (hdenU : BigInt.Denotes st1 u (zu : Int)) (hdenR : BigInt.Denotes stB sH (Nat.sqrt zu : Int))
    (hMdef : M = arfSqrtWorkLimbs bx precN) (hMlim : M ≤ biOpLimbLimit / 2)
    (hfreeM : (32 * M + 2) * (3 * M + 5) + 6 * M + 8 ≤ st.freeLimbs)
    (hscrM : 6 * M + 4 ≤ st.scratch.length) (hrLim : biLimbs (Nat.sqrt zu : Int) ≤ M)
    (hkLe : k ≤ 32 * M) (hlen2B : st2.len ≤ st.len + 2 * M + 2)
    (hlenB : stB.len ≤ st2.len + (k + 1) * (3 * M + 5))
    (hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal z xe.toInt)))
    (hqEqZu : dyadicVal z xe.toInt = dyadicVal (zu : Int) (2 * reBv.toInt))
    (hmB : (BiPool.At poolPtr stB ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆
      MagSlot err ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆ region (scrPtr + 32#64) (scrCap - 32) ⋆
      cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R) mB)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' → st'.len ≤ st.len + arfSqrtCost bx precN →
      (rc = 1#64 → (∀ q, ArfVal.finite (dyadicVal z xe.toInt) = ArfVal.finite q → 0 ≤ q →
          ArfRealErrCovers (cSqrt (CReal.ofRat q)) vr er) →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfAt st' res vr ⋆ MagAt err er ⋆
          ArfAt st' x (.finite (dyadicVal z xe.toInt)) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
          ArfAt st' x (.finite (dyadicVal z xe.toInt)) ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var poolPtr, Arg.var sH, Arg.var sH, ()) fun p_2 =>
      .let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_2.1) (Arg.imm 0)) fun p_3 =>
        .jnz (Arg.var p_3.1) (ctxStoreRetExpr ctx scrPtr scrCap (Arg.imm 0))
          (.group (sig := [[]]) (fun _ => .cons (fun _ =>
            roundAddErrExpr ctx poolPtr scrPtr res err (scrPtr + 16#64) scrPtr
              sH reBv prec' scrCap) .nil) fun Js =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
              (Arg.var poolPtr, Arg.var p_2.1, Arg.var u, ()) fun p =>
              .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_4 =>
                .let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.1) (Arg.var p_4.1))
                  fun p => .jnz (Arg.var p.1)
                    (Expr.call (as := [i64]) (bs := []) "mag_zero"
                      (Arg.var scrPtr, ()) fun _ => .jump Js.1 ())
                    (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_set_ui_2exp_si"
                      (Arg.var scrPtr, Arg.imm 1, Arg.var reBv, ()) fun _ =>
                      .jump Js.1 ()))) mB := by
  let r := Nat.sqrt zu; have hrLim' : biLimbs (r : Int) ≤ M := hrLim
  obtain ⟨ST, hST⟩ : ∃ ST : Mem 64 → Prop, ST =
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
        region (scrPtr + 32#64) (scrCap - 32) ⋆
        cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R) := ⟨_, rfl⟩
  have hmB' : (BiPool.At poolPtr stB ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆
      MagSlot err ⋆ ST) mB := by rw [hST]; fperm hmB
  have hMlimFull : M ≤ biOpLimbLimit := Nat.le_trans hMlim (Nat.div_le_self _ 2)
  have hmulLe : (k + 1) * (3 * M + 5) ≤ (32 * M + 2) * (3 * M + 5) :=
    Nat.mul_le_mul_right (3 * M + 5) (Nat.le_trans (Nat.add_le_add_right hkLe 1) (Nat.le_succ _))
  have hlenBS : stB.len ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) := by
    have h1 := Nat.le_trans hlenB (Nat.add_le_add hlen2B hmulLe)
    rwa [(by ac_rfl : st.len + 2 * M + 2 + (32 * M + 2) * (3 * M + 5) =
      st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2))] at h1
  have hfreeB : 4 * M + 6 ≤ stB.freeLimbs := pool_free_mono
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExtB))
    ((by rw [Nat.add_assoc ((32 * M + 2) * (3 * M + 5)), Nat.add_left_comm (4 * M + 6),
        nat_lin_add 4 2 6 2 M, ← Nat.add_assoc] :
      4 * M + 6 + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) =
        (32 * M + 2) * (3 * M + 5) + 6 * M + 8) ▸ hfreeM) hlenBS
  have h2r : biLimbs (r : Int) + biLimbs (r : Int) ≤ 2 * M :=
    Nat.two_mul M ▸ Nat.add_le_add hrLim' hrLim'
  refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
  refine ⟨stB, (r : Int), (r : Int), _, hwfB, hdenR, hdenR,
    Nat.le_trans hrLim' hMlimFull, Nat.le_trans hrLim' hMlimFull,
    Nat.le_trans (Nat.add_le_add_right h2r 1)
      (Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl)) hfreeB),
    by rw [hExtB.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]
       exact Nat.le_trans (Nat.mul_le_mul_left 2 h2r) (by
         rw [← Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_right M (d_true rfl))
           (Nat.le_trans (Nat.le_add_right _ 4) hscrM)),
    fperm% hmB', fun sq stC mC hwfC hExtC hlenC hsqNz hdenSq hmC => ?_⟩
  dsimp only; fbranch h0 _h; · exact absurd h0 hsqNz
  have hdenU' : BigInt.Denotes stC u (zu : Int) :=
    BigInt.Denotes.mono (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExtB hExtC)) hdenU
  refine wp_join0 (fun mD => ∃ vesq : Option Rat,
      (if r * r = zu then vesq = some 0 else magLe (some (dyadicVal 1 reBv.toInt)) vesq) ∧
      (BiPool.At poolPtr stC ⋆ MagAt scrPtr vesq ⋆ MagSlot (scrPtr + 16#64) ⋆
        ArfSlot res ⋆ MagSlot err ⋆ ST) mD) ?_ ?_; rotate_left
  · intro J hJ; refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stC, (r : Int) * (r : Int), (zu : Int), _, hwfC, hdenSq, hdenU', fperm% hmC, ?_⟩
    dsimp only; fbranch hsqEq hsqNe
    · have heqN : r * r = zu := by
        have h := (cmpInt64_eq_zero_iff_kit _ _).mp hsqEq; rw [← Int.natCast_mul] at h
        exact Int.ofNat.inj h
      exact wp_mag_zero_k hMagZero (fperm% hmC) fun mD hmD =>
        hJ mD ⟨some 0, by simp [heqN], fperm% hmD⟩
    · have hneN : r * r ≠ zu := fun h =>
        hsqNe ((cmpInt64_eq_zero_iff_kit _ _).mpr (by rw [← Int.natCast_mul, h]))
      exact wp_mag_ui2exp_k hMagUi2Exp (fperm% hmC) fun v mD hle hmD =>
        hJ mD ⟨v, by simp [hneN]; exact hle, fperm% hmD⟩
  intro _ mD ⟨vesq, hesqSpec, hmD⟩; dsimp only [Blocks.get_here] at hmD ⊢
  have hlenCM : stC.len ≤ stB.len + (2 * M + 1) := by
    rw [Nat.add_assoc stB.len (biLimbs (r : Int)), Nat.add_assoc stB.len] at hlenC
    exact Nat.le_trans hlenC (Nat.add_le_add_left (Nat.add_le_add_right h2r 1) stB.len)
  have h2r2 : 2 * (biLimbs (r : Int) + 1) ≤ 2 * M + 2 := by
    have h := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hrLim' 1); rwa [Nat.mul_add] at h
  dsimp only [roundAddErrExpr]; refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨stC, (r : Int), _, hwfC, BigInt.Denotes.mono hExtC hdenR, Nat.le_trans h2r2
      (pool_free_mono hExtC
        (nat_lin_add 2 2 2 1 M ▸ Nat.le_trans (Nat.add_le_add_left (d_true rfl) _) hfreeB) hlenCM),
    fperm% hmD, fun ok stD vr vernd mE _ hwfD hExtD hlenD => ?_⟩
  have hExtAll := PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
    (PoolState.Extends.trans hExtB (PoolState.Extends.trans hExtC hExtD)))
  have hlenAll : stD.len ≤ st.len + arfSqrtCost bx precN := by
    unfold arfSqrtCost; dsimp only; rw [← hMdef]
    have h1 := Nat.le_trans hlenD (Nat.add_le_add (Nat.le_trans hlenCM
      (Nat.add_le_add_right hlenBS _)) h2r2)
    have h2 : 2 * M + 2 + (2 * M + 1) + (2 * M + 2) = 6 * M + 5 := by
      rw [nat_lin_add 2 2 2 1 M, nat_lin_add 4 2 3 2 M]
    rw [Nat.add_assoc st.len ((32 * M + 2) * (3 * M + 5) + 2 * M + 2), Nat.add_assoc st.len,
      Nat.add_assoc ((32 * M + 2) * (3 * M + 5)) (2 * M) 2,
      Nat.add_assoc ((32 * M + 2) * (3 * M + 5)), Nat.add_assoc ((32 * M + 2) * (3 * M + 5)),
      h2, ← Nat.add_assoc ((32 * M + 2) * (3 * M + 5))] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.add_le_add_left (d_true rfl) _) _)
  constructor
  · intro h1 hcovRnd _ hmE; subst h1; dsimp only
    refine wp_join0 (fun mF => ∃ veSum : Option Rat, magLe (magAddOpt vernd vesq) veSum ∧
      (BiPool.At poolPtr stD ⋆ MagAt scrPtr vesq ⋆ MagAt (scrPtr + 16#64) vernd ⋆
        ArfAt stD res vr ⋆ MagAt err veSum ⋆ ST) mF) ?_ ?_; rotate_left
    · intro _ hJ; fguard
      refine wp_mag_add_at hMagAdd (fperm% hmE :
          (MagSlot err ⋆ MagAt (scrPtr + 16#64) vernd ⋆ MagAt scrPtr vesq ⋆ _) mE)
        fun veSum mF hleSum hmF => by fsteps_straight; exact hJ mF ⟨veSum, hleSum, fperm% hmF⟩
    intro _ mF ⟨veSum, hleSum, hmF⟩; dsimp only [Blocks.get_here] at hmF ⊢; have h2 := hmF
    fsep_apply [magAt_to_slot (p := scrPtr), magAt_to_slot (p := scrPtr + 16#64)] at h2
    rw [hST] at h2
    obtain ⟨hok1, hok2, hxP⟩ :=
      arf_sqrt_restore_repack (m := mF) h32Le hcap58 hExtAll hwfX (fperm% h2)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 1#64 stD vr veSum _ (Or.inr rfl) hwfD hExtAll hlenAll).1 rfl (fun q' hq _ => by
        cases hq; rw [hqEqZu]
        exact arf_sqrt_real_covers (Nat.sqrt_le zu) (Nat.lt_succ_sqrt zu) hcovRnd hesqSpec hleSum)
      (fperm% hxP)⟩
  · intro h0 hmE; subst h0; dsimp only
    refine wp_join0 (fun mF => mF = mE) ?_ ?_; rotate_left
    · intro _ hJ; fguard; fsteps_straight; exact hJ mE rfl
    intro _ mF rfl; dsimp only [Blocks.get_here]
    have h1 := hmE; fsep_apply [magAt_to_slot (p := scrPtr)] at h1; rw [hST] at h1
    obtain ⟨hok1, hok2, hxP⟩ :=
      arf_sqrt_restore_repack (m := mF) h32Le hcap58 hExtAll hwfX (fperm% h1)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 0#64 stD vr vernd _ (Or.inl rfl) hwfD hExtAll hlenAll).2 rfl (fperm% hxP)⟩

private c0_subexpr_slice! sqrtMidSlice from arf_sqrt_err_body at [] cut [kLoop at [to_group,
  entry, to_jnz, jnzF, after_call "arf_sgn", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, body 0,
  to_group, entry, to_jnz, jnzF, to_jnz, jnzF, after_call "arf_bi_bitlen", to_group, body 0,
  to_group, body 0, after_call "arf_bi_shl", to_jnz, jnzF, after_call "arf_bi_bitlen",
  after_call "arf_bi_shl", to_jnz, jnzF]]

theorem arf_sqrt_err_wp (Γ : Env) (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec) (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec) (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec) (hDivMod : Γ.Has "bi_divmod" biDivModSpec)
    (hBiAdd : Γ.Has "bi_add" biAddSpec) (hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiMul : Γ.Has "bi_mul" biMulSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfSqrtErrSpec xs m Q X → Func.wp Γ arf_sqrt_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, vx, R, hwf, hscrPos, hscrFit, hbx, ⟨hmLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_sqrt_err]
  fsplit_wp sqrtMidSlice_eq; refine wp_let_tail fun kLoop hkLoop => ?_; unfold sqrtMidSlice
  let M := arfSqrtWorkLimbs bx prec.toNat
  have hMlim : M ≤ biOpLimbLimit / 2 := hmLim
  have hMlimFull : M ≤ biOpLimbLimit := Nat.le_trans hMlim (Nat.div_le_self _ 2)
  have hMltMax : M < biMaxLimbs := Nat.lt_of_le_of_lt hMlim (d_true rfl)
  have hfreeM : (32 * M + 2) * (3 * M + 5) + 6 * M + 8 ≤ st.freeLimbs := hfree
  have hscrM : 6 * M + 4 ≤ st.scratch.length := hscr
  have hMge : bx + 5 ≤ M := by
    unfold M arfSqrtWorkLimbs; rw [Nat.add_right_comm bx]; exact Nat.le_add_right _ _
  have hM5 : 5 ≤ M := Nat.le_trans (Nat.le_add_left 5 bx) hMge
  have hlen0 : st.len ≤ st.len + arfSqrtCost bx prec.toNat := Nat.le_add_right _ _
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (fperm% hmU : (ArfAt st x vx ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (fperm% hmXu)
  have hldx2 : loadVal m i64 (x + 16#64) = some xsp := loadVal_cell64 (fperm% hmXu)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXu)) ?_
  -- 1. Special cases: NaN, x < 0, +inf, 0
  refine wp_join0_same (vx = .nan ∨ arfSgnVal vx < 0) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; clear hmU hmXu
    exact wp_arf_const_mag_inf hNan hMagInf hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
        (fun _ _ _ => trivial) (fperm% hm')
  intro Jnan hJnan; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxN hxNN
  · fsteps_straight; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, _, hwf, fperm% hmU, ?_⟩; dsimp only
  have hsxI : (BitVec.ofInt 64 (arfSgnVal vx)).toInt = arfSgnVal vx := by
    cases vx with
    | finite q =>
      dsimp only [arfSgnVal]; by_cases h1 : q < 0; · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < q <;> simp only [h2, ↓reduceIte] <;> decide
    | posInf | negInf | nan => decide
  fbranch hsLt hsGe; · rw [hsxI] at hsLt; fsteps_straight; exact hJnan (Or.inr hsLt)
  rw [hsxI] at hsGe; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxPI hxNPI
  · cases vx with
    | posInf =>
      clear hmU hmXu
      exact wp_arf_const_mag_inf hPosInf hMagInf hwf (fperm% hm) fun _ hm' =>
        (hQ 1#64 st .posInf none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
          (fun _ h => nomatch h) (fperm% hm')
    | _ => exact absurd (hxPI.symm.trans hwfX.1) (d_true rfl)
  obtain ⟨q, rfl⟩ : ∃ q, vx = .finite q := by
    cases vx with
    | finite q => exact ⟨q, rfl⟩ | posInf => exact absurd hwfX.1 hxNPI
    | negInf => simp [arfSgnVal] at hsGe | nan => exact absurd hwfX.1 hxNN
  obtain ⟨hxsp, z, hden, hz0', helo, hehi, rfl⟩ := hwfX
  have hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal z xe.toInt)) :=
    ⟨hxsp, z, hden, hz0', helo, hehi, rfl⟩
  fsteps_straight; refine wp_ld hldx0 ?_; fbranch hx0 hxNz
  · clear hmU hmXu; have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    refine wp_arf_zero_mag_zero hZero hMagZero hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
        hlen0).1 rfl (fun q' hq _ => ?_) (fperm% hm')
    cases hq; rw [hz0, dyadicVal_zero_mant, cSqrt_zero_eq]
    exact ⟨Rat.le_refl,
      by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]; exact CReal.le_refl _,
      by rw [Rat.add_zero]; exact CReal.le_refl _⟩
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hzPos : 0 < z := int_pos_of_ne_not_lt hzNe fun h => by
    have := (dyadicVal_lt_zero_iff z xe.toInt).mpr h; simp [arfSgnVal, this] at hsGe
  have hbxLe : biLimbs z ≤ bx := arfLimbsLe_extract hbx hldx0 hden
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  -- 2. Clamp `prec'`, allocate 2 scratch `mag` slots (`esq`, `ernd`)
  fjoin_vars (inv := fun prec' m1 => m = m1 ∧ prec'.toNat = max 1 prec.toNat); rotate_left
  · fbranch hp0 hpNz
    · fsteps_straight; exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide⟩
    · fsteps_straight; exact hJ prec m ⟨rfl, (Nat.max_eq_right (bv64_ne_zero_toNat_pos hpNz)).symm⟩
  rintro ⟨rfl, hprecEq⟩; fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXu)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXu)) ?_; fsteps_straight
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ R)
    (by dsimp only [xCells]; fperm hmXu)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (d_true rfl) (d_true rfl)
    (d_true rfl) ht0 fun p1 ok1 m1 h1T h1F ht1 =>
    allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (d_true rfl) (d_true rfl)
      (d_true rfl) ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) (fun _ _ => by
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨h1, h2, hctx⟩ := arbCtx_restore_hdr (m := m2) hcap58 (fperm% hmF)
    exact wp_store2_ret_and ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st) hlen0).2 rfl (fperm% (arfAt_pack (m := storeMem (storeMem m2
        i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap))
        (ArfWord.Wf.mono (PoolState.Extends.refl st) hwfX)
        (by dsimp only [xCells] at hctx; fperm hctx)))⟩) fun _ hJaf => ?_
  fbranch hp10 hp1Nz
  · fsteps_straight; exact hJaf (by cases ok2; rfl; exact absurd hp10 (h1T (h2T rfl).1).2.2)
  fbranch hp20 hp2Nz
  · fsteps_straight; exact hJaf (by cases ok2; rfl; exact absurd hp20 (h2T rfl).2.2)
  have hok2T : ok2 = true := alloc2_ok_true hp1Nz hp2Nz h1F h2F
  obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T; obtain ⟨_, hp1Eq, _⟩ := h1T hok1T
  obtain ⟨u2, h32Le, hu2Eq, hm2⟩ := ht2; have hu2 : u2 = 32 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add] at hp2Eq; subst hu2; rcases hp1Eq.symm with rfl; subst hp2Eq
  let esqP := scrPtr; let erndP := scrPtr + 16#64
  have ⟨hx2_0, hx2_1, _⟩ := loadVal_cell3 (fperm% hm2 : (xCells ⋆ _) m2)
  obtain ⟨ST, hST⟩ : ∃ ST : Mem 64 → Prop, ST = (cell64 ctx poolPtr ⋆
    cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
    region (scrPtr + 32#64) (scrCap - 32) ⋆ xCells ⋆ R) := ⟨_, rfl⟩
  have hmSlots : (BiPool.At poolPtr st ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ ST) m2 := by
    rw [region_split (a := scrPtr) (n1 := 16) (n2 := 16) (d_true rfl)] at hm2
    have h1 := sep_mono (P' := MagSlot esqP) (fun _ h => region16_to_magSlot h)
      (fperm% hm2 : (region esqP 16 ⋆ _) m2)
    have h2 := sep_mono (P' := MagSlot erndP) (fun _ h => region16_to_magSlot h)
      (fperm% h1 : (region erndP 16 ⋆ _) m2)
    rw [hST]; dsimp only [esqP, erndP]; fperm h2
  clear hm hmU hmXu hm2
  refine wp_ld hx2_0 ?_; fsteps_straight; refine wp_ld hx2_1 ?_; clear hx2_0 hx2_1
  -- 3. Scale `u = z * 2^sh` with `xe - sh` even, `re = (xe - sh) / 2`, `s0 = 2^((bl(u)+1)/2)`
  refine wp_bi_bitlen_k hBitlen hwf hden (fperm% hmSlots) ?_
  rw [wp_let_add_eq, wp_let_mul_eq]; dsimp only [lift2, Arg.val]
  obtain ⟨hpDivEq, hneedI, hbxI, hneedLtI⟩ := arf_sqrt_need_bounds hprecEq hMlim hbxLe
  fjoin_vars (inv := fun sh0 ml =>
    m2 = ml ∧ 0 ≤ sh0.toInt ∧ sh0.toInt ≤ 2 * (prec'.toNat + 2 : Int)); rotate_left
  · fbranch hgt hle
    · rw [hneedI, hbxI] at hgt
      have hsubI : ((2 : BitVec 64) * (prec' + 2) - BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
          2 * (prec'.toNat + 2 : Int) - (natBitLen z.natAbs : Int) := by
        rw [bv64_toInt_sub_small
          (by rw [hneedI, hbxI]
              exact Int.le_trans (d_true rfl) (Int.le_of_lt (Int.sub_pos.mpr hgt)))
          (by rw [hneedI, hbxI]
              exact Int.lt_of_le_of_lt (Int.sub_le_self _ (Int.natCast_nonneg _))
                (Int.lt_trans hneedLtI (d_true rfl))), hneedI, hbxI]
      fsteps_straight; exact hJ _ m2 ⟨rfl, hsubI ▸ Int.le_of_lt (Int.sub_pos.mpr hgt),
        hsubI ▸ Int.sub_le_self _ (Int.natCast_nonneg _)⟩
    · fsteps_straight; exact hJ 0#64 m2 ⟨rfl, by rw [bv64_zero_toInt]; exact Int.le_refl 0,
        by rw [bv64_zero_toInt]
           exact Int.mul_nonneg (d_true rfl) (Int.add_nonneg (Int.natCast_nonneg _) (d_true rfl))⟩
  rintro ⟨rfl, hsh0Ge, hsh0Le⟩
  have hsh0Lt32 : sh0.toInt < 2 ^ 32 := Int.lt_of_le_of_lt hsh0Le hneedLtI
  fjoin_vars (inv := fun sh ml => m2 = ml ∧ 0 ≤ sh.toInt ∧
    sh.toInt ≤ 2 * (prec'.toNat + 2 : Int) + 1 ∧ (xe - sh) &&& 1#64 = 0#64); rotate_left
  · fbranch hodd hev
    · have h1I : (1#64 : BitVec 64).toInt = 1 := d_true rfl
      have hsh1I : (sh0 + 1#64).toInt = sh0.toInt + 1 := by
        rw [bv64_toInt_add_small
          (Int.le_trans (d_true rfl) (Int.add_nonneg hsh0Ge (h1I ▸ d_true rfl)))
          (Int.lt_trans (Int.add_lt_add_of_lt_of_le hsh0Lt32 (h1I ▸ Int.le_refl 1)) (d_true rfl)),
          h1I]
      fsteps_straight; exact hJ _ m2 ⟨rfl, hsh1I ▸ Int.add_nonneg hsh0Ge (d_true rfl),
        hsh1I ▸ Int.add_le_add_right hsh0Le 1, bv64_sub_add1_even hodd⟩
    · fsteps_straight; exact hJ sh0 m2 ⟨rfl, hsh0Ge,
        Int.le_trans hsh0Le (Int.le_add_of_nonneg_right (d_true rfl)), hev⟩
  rintro ⟨rfl, hshGe, hshLe, heven⟩
  have hshToI : (sh.toNat : Int) = sh.toInt := bv64_toNat_of_toInt_nn hshGe
  have hshLeN : sh.toNat ≤ 2 * (prec'.toNat + 2) + 1 := Int.ofNat_le.mp (by
    rw [hshToI, Int.natCast_add, Int.natCast_mul, Int.natCast_add]; exact hshLe)
  have hshLt33 : sh.toInt < 2 ^ 33 :=
    Int.lt_of_le_of_lt hshLe (Int.lt_trans (Int.add_lt_add_right hneedLtI 1) (d_true rfl))
  have hxeSubI : (xe - sh).toInt = xe.toInt - sh.toInt := bv64_toInt_sub_small
    (Int.le_trans (d_true rfl) (Int.sub_le_sub helo (Int.le_of_lt hshLt33)))
    (Int.lt_of_le_of_lt (Int.sub_le_self _ hshGe) (Int.lt_of_le_of_lt hehi (d_true rfl)))
  have hre2 : 2 * ((xe - sh).sdiv (BitVec.signExtend 64 (2 : BitVec 32))).toInt =
      xe.toInt - (sh.toNat : Int) := by
    rw [bv64_sext32_2, hshToI, ← hxeSubI]; exact bv64_sdiv2_even (a := xe - sh)
      ⟨hxeSubI ▸ Int.le_trans (d_true rfl) (Int.sub_le_sub helo (Int.le_of_lt hshLt33)),
       hxeSubI ▸ Int.le_trans (Int.sub_le_self _ hshGe) (Int.le_trans hehi (d_true rfl))⟩ heven
  let reBv := (xe - sh).sdiv (BitVec.signExtend 64 (2 : BitVec 32))
  rw [wp_let_sub_eq, wp_let_sext_eq]; dsimp only [lift2, Arg.val]
  rw [wp_let_sdiv_eq]; refine ⟨bv64_sdivDefined_two (xe - sh), ?_⟩; dsimp only [Arg.val]
  obtain ⟨hnoutU, hukBounds⟩ := arf_sqrt_u_k_bounds rfl hM5 hMlim hpDivEq hbxLe hshLeN
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, _, hwf, hden, fun _ _ _ _ =>
      ⟨Nat.lt_of_le_of_lt (Nat.le_trans hnoutU (Nat.sub_le M 2)) hMltMax,
        Nat.le_trans (Nat.add_le_add_right hnoutU 1)
          (Nat.le_trans (Nat.add_le_add_right (Nat.sub_le M 2) 1)
            (Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_mul_of_pos_left M (d_true rfl))
              (Nat.le_add_left _ _)) (d_true rfl)) hfreeM))⟩,
    fperm% hmSlots, fun u st1 m3 hwf1 hExt1 hlen1 _ _ huSpec hm3 => ?_⟩
  dsimp only; fbranch hu0 huNz'
  · obtain ⟨hok1, hok2, hxP⟩ := arf_sqrt_restore_repack (m := m3)
      (P := ArfSlot res ⋆ MagSlot err ⋆ R) h32Le hcap58 hExt1 hwfX
      (by rw [hST] at hm3; dsimp only [esqP, erndP, xCells] at hm3; fperm hm3)
    have huEqOom : u = biOom := hu0; simp only [huEqOom, ↓reduceIte, Nat.add_zero] at hlen1
    exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st1 .nan none _ (Or.inl rfl) hwf1 hExt1
      (Nat.le_trans hlen1 hlen0)).2 rfl (fperm% hxP)⟩
  have huNeOom : u ≠ biOom := huNz'; simp only [huNeOom, ↓reduceIte] at hlen1
  have hdenU := huSpec.resolve_left huNz'; let zu : Nat := z.natAbs * 2 ^ sh.toNat
  have hzuEq : (zu : Int) = z * ((2 ^ sh.toNat : Nat) : Int) := by
    dsimp only [zu]; rw [Int.natCast_mul, Int.natAbs_of_nonneg (Int.le_of_lt hzPos)]
  have hzuPos : 1 ≤ zu := Nat.mul_pos (Int.natAbs_pos.mpr hzNe) (Nat.two_pow_pos _)
  have hlimU2 : biLimbs (zu : Int) ≤ M - 2 := by
    rw [hzuEq]; exact Nat.le_trans (biLimbs_mul_two_pow_le z sh.toNat) hnoutU
  have hlimU : biLimbs (zu : Int) ≤ M := Nat.le_trans hlimU2 (Nat.sub_le M 2)
  have hqEqZu : dyadicVal z xe.toInt = dyadicVal (zu : Int) (2 * reBv.toInt) := by
    rw [hzuEq, hre2]; exact (dyadicVal_shift_int z sh.toNat xe.toInt).symm
  refine wp_bi_bitlen_k hBitlen hwf1 hdenU (fperm% hm3) ?_
  rw [wp_let_add_eq, wp_let_lshr_eq]; dsimp only [lift2, Arg.val]
  obtain ⟨hbuLt64, hkLe32M, hnoutS⟩ := hukBounds zu hlimU2
  have hkN : ((BitVec.ofNat 64 (natBitLen (z * ((2 ^ sh.toNat : Nat) : Int)).natAbs) +
      (1 : BitVec 64)) >>> ((1 : BitVec 64).toNat % 64)).toNat = (natBitLen zu + 1) / 2 := by
    have habs : (z * ((2 ^ sh.toNat : Nat) : Int)).natAbs = zu := by rw [← hzuEq]; rfl
    rw [habs, show ((1 : BitVec 64).toNat % 64) = 1 from rfl, bv64_shr_toNat_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hbuLt64 (d_true rfl)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hbuLt64 1) (d_true rfl))]
  let k := (natBitLen zu + 1) / 2
  have hlen1M : st1.len ≤ st.len + (M + 1) := Nat.le_trans hlen1
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_trans hnoutU (Nat.sub_le M 2)) 1) _)
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, 1, _, hwf1, BigInt.Denotes.one st1, fun _ _ _ _ =>
      ⟨hkN.symm ▸ Nat.lt_of_le_of_lt hnoutS hMltMax, hkN.symm ▸ Nat.le_trans
        (Nat.add_le_add_right hnoutS 1) (pool_free_mono hExt1 (Nat.le_trans
          ((by rw [Nat.two_mul]; ac_rfl : M + 1 + (M + 1) = 2 * M + 2) ▸
            Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl))
              (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)) hfreeM) hlen1M)⟩,
    fperm% hm3, fun s0H st2 m4 hwf2 hExt2 hlen2 _ _ hs0Spec hm4 => ?_⟩
  dsimp only; fbranch hs00 hs0Nz
  · obtain ⟨hok1, hok2, hxP⟩ := arf_sqrt_restore_repack (m := m4)
      (P := ArfSlot res ⋆ MagSlot err ⋆ R) h32Le hcap58
      (PoolState.Extends.trans hExt1 hExt2) hwfX
      (by rw [hST] at hm4; dsimp only [esqP, erndP, xCells] at hm4; fperm hm4)
    have hs0EqOom : s0H = biOom := hs00; simp only [hs0EqOom, ↓reduceIte, Nat.add_zero] at hlen2
    exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st2 .nan none _ (Or.inl rfl) hwf2
      (PoolState.Extends.trans hExt1 hExt2) (by
        change st2.len ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 6 * M + 8)
        exact Nat.le_trans hlen2 (Nat.le_trans hlen1M (Nat.add_le_add_left
          (Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left M (d_true rfl)) (d_true rfl))
            (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)) _)))).2 rfl (fperm% hxP)⟩
  have hs0NeOom : s0H ≠ biOom := hs0Nz; simp only [hs0NeOom, ↓reduceIte] at hlen2
  have hdenS0 := hs0Spec.resolve_left hs0Nz; rw [hkN, Int.one_mul] at hdenS0
  have hlen2B : st2.len ≤ st.len + 2 * M + 2 := by
    rw [hkN] at hlen2
    have h1 := Nat.le_trans hlen2 (Nat.add_le_add hlen1M (Nat.add_le_add_right hnoutS 1))
    have heq : st.len + (M + 1) + (M + 1) = st.len + 2 * M + 2 := by rw [Nat.two_mul]; ac_rfl
    rwa [heq] at h1
  obtain ⟨hs0Pos, hrLeS0, hblDiff0⟩ := newton_sqrt_init_bounds hzuPos; let r := Nat.sqrt zu
  -- 4. Newton iteration loop -> `s = Nat.sqrt zu`, then residual check + final round
  rw [← hkLoop]
  let LpSt := PoolState × BitVec 64 × Nat; let BrkSt := PoolState × BitVec 64
  let lpInv : LpSt → Mem 64 → Prop := fun a ml =>
    a.1.Wf ∧ st2.Extends a.1 ∧ BigInt.Denotes a.1 a.2.1 (a.2.2 : Int) ∧ 1 ≤ a.2.2 ∧ r ≤ a.2.2 ∧
    a.2.2 ≤ 2 ^ k ∧
    a.1.len + (natBitLen (a.2.2 - r) + 1) * (3 * M + 5) ≤ st2.len + (k + 1) * (3 * M + 5) ∧
    (BiPool.At poolPtr a.1 ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ ST) ml
  let brkInv : BrkSt → Mem 64 → Prop := fun b ml =>
    b.1.Wf ∧ st2.Extends b.1 ∧ BigInt.Denotes b.1 b.2 (r : Int) ∧
    b.1.len ≤ st2.len + (k + 1) * (3 * M + 5) ∧
    (BiPool.At poolPtr b.1 ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ ST) ml
  refine wp_while_break_state (projBrk := fun b : BrkSt => (b.2, ())) (BrkPost := brkInv)
    (projLp := fun a : LpSt => (a.2.1, ())) (μ := fun a : LpSt => natBitLen (a.2.2 - r))
    (Inv := lpInv) ?_ ?_ ?_
  · rintro _ ⟨stB, sH⟩ mB ⟨hwfB, hExtB, hdenR, hlenB, hmB⟩; dsimp only [Blocks.get_here]
    have hrLim : biLimbs (r : Int) ≤ M :=
      Nat.le_trans (biLimbs_le_of_natAbs_le (b := ((2 ^ k : Nat) : Int)) (by simpa using hrLeS0))
        (by simpa [k] using Nat.le_trans (biLimbs_mul_two_pow_le 1 k) hnoutS)
    exact arf_sqrt_finish_wp hBiMul hBiCmp hMagZero hMagUi2Exp hRound hMagAdd
      h32Le hcap58 hwfB hExt1 hExt2 hExtB (by rwa [hzuEq]) hdenR rfl hMlim hfreeM hscrM
      hrLim hkLe32M hlen2B hlenB hwfX hqEqZu
      (by rw [hST] at hmB; dsimp only [esqP, erndP, xCells] at hmB; fperm hmB) hQ
  · rintro _ _ ⟨stL, sH, zs⟩ ml hBrk hBack ⟨hwfL, hExtL, hdenS, hzsPos, hrLeZs, hzsLe, hlenL, hml⟩
    dsimp only [Blocks.get_here]
    rw [wp_jnz]; simp only [Arg.val]; refine ⟨fun _ => ?_, fun hf => by cases hf⟩
    have hsLim : biLimbs (zs : Int) ≤ M :=
      Nat.le_trans (biLimbs_le_of_natAbs_le (b := ((2 ^ k : Nat) : Int)) (by simpa using hzsLe))
        (by simpa [k] using Nat.le_trans (biLimbs_mul_two_pow_le 1 k) hnoutS)
    have hstepMul : 3 * M + 5 ≤ (natBitLen (zs - r) + 1) * (3 * M + 5) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hlenLS : stL.len + (3 * M + 5) ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) := by
      have h2 := Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hstepMul stL.len) hlenL)
        (Nat.add_le_add hlen2B (Nat.mul_le_mul_right (3 * M + 5)
          (Nat.le_trans (Nat.add_le_add_right hkLe32M 1) (Nat.le_succ _))))
      have heq : st.len + 2 * M + 2 + (32 * M + 2) * (3 * M + 5) =
          st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) := by ac_rfl
      rwa [heq] at h2
    have hfreeL : 3 * M + 5 ≤ stL.freeLimbs := by
      unfold PoolState.freeLimbs at hfreeM ⊢; rw [hExtL.2.2.1, hExt2.2.2.1, hExt1.2.2.1]
      have hstep : 3 * M + 5 ≤ (32 * M + 2) * (3 * M + 5) + 2 * M + 2 :=
        Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left (3 * M + 5) (Nat.succ_pos (32 * M + 1)))
          (Nat.le_add_right _ _)) (Nat.le_add_right _ 2)
      have h1 : stL.len ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2 - (3 * M + 5)) := by
        rw [← Nat.add_sub_assoc hstep]; exact Nat.le_sub_of_add_le hlenLS
      have h2 : (3 * M + 5) + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2 - (3 * M + 5)) ≤
          (32 * M + 2) * (3 * M + 5) + 6 * M + 8 := by
        rw [Nat.add_sub_of_le hstep]
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right M (d_true rfl)) _)
          (d_true rfl)
      exact nat_le_sub_step (Nat.le_trans h2 hfreeM) h1
    have hscrL : 6 * M + 4 ≤ stL.scratch.length := by
      rw [hExtL.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; exact hscrM
    have hdenUL : BigInt.Denotes stL u (zu : Int) := by
      rw [hzuEq]; exact BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExtL) hdenU
    have h0eq : (0 : BitVec 64) = 0#64 := rfl
    refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
    refine ⟨stL, (zu : Int), (zs : Int), 0#64, _, hwfL, hdenUL, hdenS,
      Nat.le_trans hlimU hMlimFull, Nat.le_trans hsLim hMlimFull,
      Nat.le_trans (by
          have h1 := Nat.add_le_add_right (Nat.add_le_add hlimU hsLim) 2; rw [← Nat.two_mul] at h1
          exact Nat.le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right M (d_true rfl))
            (d_true rfl : 2 ≤ 5))) hfreeL,
      Nat.le_trans (nat_div_6m4 hlimU hsLim) hscrL,
      by unfold optCell64; simp only [h0eq, ↓reduceIte]; fperm hml,
      fun h0 => False.elim (Nat.ne_of_gt hzsPos (Int.ofNat.inj h0)),
      fun _ qH _ stL1 mL1 hwfL1 hExtL1 hlenL1 hqNz hdenQ _ hmL1 => ?_⟩
    dsimp only; simp only [optCell64, h0eq, ↓reduceIte] at hlenL1 hmL1
    fbranch h0 _h; · exact absurd h0 hqNz
    have hqLim : biLimbs ((zu / zs : Nat) : Int) ≤ M :=
      Nat.le_trans (biLimbs_ediv_le (zu : Int) (zs : Int)
        (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hzsPos))) hlimU
    have hlenL1M : stL1.len ≤ stL.len + (M + 1) := Nat.le_trans hlenL1
      (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_right (Nat.add_le_add_left hlimU _) 1)
    have hmaxSQ : max (biLimbs (zs : Int)) (biLimbs ((zu / zs : Nat) : Int)) ≤ M :=
      Nat.max_le.mpr ⟨hsLim, hqLim⟩
    refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨stL1, (zs : Int), ((zu / zs : Nat) : Int), _, hwfL1,
      BigInt.Denotes.mono hExtL1 hdenS, hdenQ,
      Nat.le_trans hsLim hMlimFull, Nat.le_trans hqLim hMlimFull,
      Nat.le_trans (Nat.add_le_add_right hmaxSQ 2) (pool_free_mono hExtL1 (Nat.le_trans
        ((by rw [Nat.two_mul, show (3 : Nat) = 2 + 1 from rfl]; ac_rfl :
          M + 2 + (M + 1) = 2 * M + 3) ▸ nat_lin_le (d_true rfl) (d_true rfl)) hfreeL) hlenL1M),
      by rw [hExtL1.2.2.2.1]
         have h1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hsLim hqLim) hmaxSQ) 1
         exact Nat.le_trans ((by rw [← Nat.two_mul, ← Nat.succ_mul] : M + M + M + 1 = 3 * M + 1) ▸
           h1) (Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl)) hscrL),
      fperm% hmL1, fun sumH stL2 mL2 hwfL2 hExtL2 hlenL2 hsumNz hdenSum hmL2 => ?_⟩
    dsimp only; fbranch h0 _h; · exact absurd h0 hsumNz
    have hsumLim : biLimbs ((zs : Int) + ((zu / zs : Nat) : Int)) ≤ M + 1 :=
      Nat.le_trans (biLimbs_add_le _ _) (Nat.add_le_add_right hmaxSQ 1)
    have hlenL2M : stL2.len ≤ stL.len + (2 * M + 3) :=
      (by rw [Nat.two_mul, show (3 : Nat) = 1 + 2 from rfl]; ac_rfl :
        stL.len + (M + 1) + M + 2 = stL.len + (2 * M + 3)) ▸
      Nat.le_trans hlenL2 (Nat.add_le_add_right (Nat.add_le_add hlenL1M hmaxSQ) 2)
    refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
    refine ⟨stL2, (zs : Int) + ((zu / zs : Nat) : Int), _, hwfL2, hdenSum,
      fun _ _ _ => Nat.le_trans (Nat.add_le_add_right hsumLim 1) (pool_free_mono
        (PoolState.Extends.trans hExtL1 hExtL2) (nat_m1_2m3 M ▸ hfreeL) hlenL2M),
      fperm% hmL2, fun nxtH _ stL3 mL3 hwfL3 hExtL3 hlenL3 hnonOomN hnxtSpec hmL3 => ?_⟩
    dsimp only
    have hsumPos : (0 : Int) < (zs : Int) + ((zu / zs : Nat) : Int) :=
      Int.add_pos_of_pos_of_nonneg (Int.ofNat_lt.mpr hzsPos) (Int.natCast_nonneg _)
    have hnxtNz : nxtH ≠ 0#64 := hnonOomN (Int.ne_of_gt hsumPos) (d_true rfl)
      (by rw [hExtL2.2.2.2.1, hExtL1.2.2.2.1]
          have h1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsumLim) 1
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc] at h1
          exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right M (d_true rfl))
            (d_true rfl)) hscrL))
    fbranch h0 _h; · exact absurd h0 hnxtNz
    obtain ⟨znxt, hdenNxt, _, _, _, htdEq, _, _⟩ := hnxtSpec.resolve_left hnxtNz
    have hznxtEq : znxt = (((zs + zu / zs) / 2 : Nat) : Int) := by
      have h1 := htdEq rfl
      rwa [show ((2 ^ (1 : BitVec 64).toNat : Nat) : Int) = 2 by decide,
        Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hsumPos), ← Int.natCast_add] at h1
    rw [hznxtEq] at hdenNxt
    have hstepLen : stL3.len ≤ stL.len + (3 * M + 5) := by
      have hnxtNeOom : nxtH ≠ biOom := hnxtNz; simp only [hnxtNeOom, ↓reduceIte] at hlenL3
      have h1 := Nat.le_trans hlenL3 (Nat.add_le_add hlenL2M (Nat.add_le_add_right hsumLim 1))
      rwa [Nat.add_assoc stL.len, Nat.add_comm (2 * M + 3), nat_m1_2m3] at h1
    have hExtStep := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExtL1
      (PoolState.Extends.trans hExtL2 hExtL3))
    have hExtS := PoolState.Extends.trans hExtL1 (PoolState.Extends.trans hExtL2 hExtL3)
    refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stL3, (((zs + zu / zs) / 2 : Nat) : Int), (zs : Int), _, hwfL3, hdenNxt,
      BigInt.Denotes.mono hExtS hdenS, fperm% hmL3, ?_⟩; dsimp only
    obtain ⟨hrLeNxt, hltStep, hgeStep⟩ := newton_sqrt_step hzuPos hzsPos
    fbranch hge hlt
    · have hgeN : zs ≤ (zs + zu / zs) / 2 := Decidable.byContradiction fun h => by
        have h1 := (bv_slt_true_iff _ _).mp
          ((cmpInt64_lt_zero_iff_kit (((zs + zu / zs) / 2 : Nat) : Int) (zs : Int)).mpr
            (Int.ofNat_lt.mpr (Nat.not_le.mp h)))
        rw [bv64_zero_toInt] at h1; exact Int.not_lt.mpr hge h1
      fsteps_straight; refine hBrk ⟨stL3, sH⟩ mL3 ⟨hwfL3, hExtStep, by
        dsimp only [r]; rw [← hgeStep hgeN hrLeZs]; exact BigInt.Denotes.mono hExtS hdenS,
        Nat.le_trans hstepLen (Nat.le_trans (Nat.add_le_add_left hstepMul stL.len) hlenL),
        fperm% hmL3⟩
    · have hltN : (zs + zu / zs) / 2 < zs := Int.ofNat_lt.mp (cmpInt64_toInt_lt_zero hlt)
      obtain ⟨_, _, hblDec⟩ := hltStep hltN
      have hrPos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by
        have h := Nat.lt_succ_sqrt zu; rw [show zu.sqrt = 0 from h0] at h
        exact Nat.not_le.mpr h hzuPos
      fsteps_straight; refine hBack ⟨stL3, nxtH, (zs + zu / zs) / 2⟩ mL3 hblDec
        ⟨hwfL3, hExtStep, hdenNxt, Nat.le_trans hrPos hrLeNxt, hrLeNxt,
          Nat.le_trans (Nat.le_of_lt hltN) hzsLe, nat_newton_budget_dec hblDec hstepLen hlenL,
         fperm% hmL3⟩
  · intro _ _ _ hL; fsteps_straight
    exact hL ⟨st2, s0H, 2 ^ k⟩ m4 ⟨hwf2, PoolState.Extends.refl st2, hdenS0, hs0Pos,
      hrLeS0, Nat.le_refl _, by
        dsimp only [r, k]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right (3 * M + 5)
          (Nat.add_le_add_right hblDiff0 1)) st2.len,
      fperm% hm4⟩

/-! ## 6. Closed Whole-Module Soundness (`flintArfMod_ok`, `106` Fns, `#assert_std3`) -/

private theorem flintMag_allFns_wf_arf : AllFns Fn.Wf flintMag_fns :=
  ⟨mag_zero_wf, mag_one_wf, mag_inf_wf, mag_is_zero_wf, mag_is_inf_wf, mag_is_finite_wf,
    mag_set_wf, mag_norm_u64_up_wf, mag_norm_u64_down_wf, mag_set_ui_wf, mag_set_ui_2exp_si_wf,
    mag_set_ui_lower_wf, mag_cmp_wf, mag_max_wf, mag_min_wf, mag_mul_2exp_si_wf, mag_add_raw_wf,
    mag_add_wf, mag_add_ui_2exp_si_wf, mag_sub_lower_raw_wf, mag_sub_lower_wf, mag_mul_raw_wf,
    mag_mul_wf, mag_div_raw_wf, mag_div_wf, mag_isqrt_ceil_wf, mag_sqrt_wf, mag_pow_ui_raw_wf,
    mag_pow_ui_wf, mag_geom_series_wf, trivial⟩
private theorem flintArf_local_wf : AllFns Fn.Wf flintArf_fns :=
  ⟨arb_ctx_alloc_wf, arf_bi_bitlen_wf, arf_bi_top64_wf, arf_bi_shl_wf, arf_bi_shr_rnd_wf,
    arf_zero_wf, arf_one_wf, arf_pos_inf_wf, arf_neg_inf_wf, arf_nan_wf, arf_is_zero_wf,
    arf_is_finite_wf, arf_is_nan_wf, arf_sgn_wf, arf_set_wf, arf_neg_wf, arf_abs_wf,
    arf_set_si_wf, arf_set_fmpz_wf, arf_set_fmpz_2exp_wf, arf_set_round_fmpz_err_wf, arf_cmp_wf,
    arf_get_mag_wf, arf_get_mag_lower_wf, arf_cmp_abs_mag_wf, arf_get_si_floor_wf,
    arf_add_err_wf, arf_sub_err_wf, arf_mul_err_wf, arf_div_err_wf, arf_set_fmpq_err_wf,
    arf_sqrt_err_wf, trivial⟩
private theorem flintArfMod_allFns_wf : AllFns Fn.Wf flintArfMod.fns :=
  AllFns.append (AllFns.append bigNumMod_allFns_wf flintMag_allFns_wf_arf) flintArf_local_wf
private theorem flintArfMod_checkAcyclicTrie : flintArfMod.checkAcyclicTrie = true := by
  t_kernel_rfl
private theorem flintArfSpecs_names :
    (bigNumSpecs ++ flintMagSpecs ++ flintArfSpecs).map SpecEntry.name =
      flintArfMod.fns.map Fn.name := rfl
private theorem has_mag_at {Γ : Env} (hSat : Γ.Sat flintMagSpecs) (i : Nat) {n : String}
    {as bs : List Ty} {S : Spec as bs} (hg : flintMagSpecs[i]? = some ⟨n, as, bs, S, true⟩)
    (hx : Spec.XFree S) : Γ.Has n S :=
  hSat.has (e := ⟨n, as, bs, S, true⟩) (List.mem_of_getElem? hg) hx
private theorem has_arf_at {Γ : Env} (hSat : Γ.Sat flintArfSpecs) (i : Nat) {n : String}
    {as bs : List Ty} {S : Spec as bs} (hg : flintArfSpecs[i]? = some ⟨n, as, bs, S, false⟩) :
    Γ.Has n S :=
  hSat.has_of_noExit_false (e := ⟨n, as, bs, S, false⟩) (List.mem_of_getElem? hg) rfl
private theorem flintMagSegCert : SegCert [] flintMag_fns flintMagSpecs := by
  intro Γ _ hSat
  have hZero : Γ.Has "mag_zero" magZeroSpec := has_mag_at hSat 0 rfl (by xfree)
  have hOne : Γ.Has "mag_one" magOneSpec := has_mag_at hSat 1 rfl (by xfree)
  have hInf : Γ.Has "mag_inf" magInfSpec := has_mag_at hSat 2 rfl (by xfree)
  have hNormUp : Γ.Has "mag_norm_u64_up" magNormU64UpSpec := has_mag_at hSat 7 rfl (by xfree)
  have hNormDown : Γ.Has "mag_norm_u64_down" magNormU64DownSpec := has_mag_at hSat 8 rfl (by xfree)
  have hAddRaw : Γ.Has "mag_add_raw" magAddRawSpec := has_mag_at hSat 16 rfl (by xfree)
  have hSubRaw : Γ.Has "mag_sub_lower_raw" magSubLowerRawSpec := has_mag_at hSat 19 rfl (by xfree)
  have hMulRaw : Γ.Has "mag_mul_raw" magMulRawSpec := has_mag_at hSat 21 rfl (by xfree)
  have hDivRaw : Γ.Has "mag_div_raw" magDivRawSpec := has_mag_at hSat 23 rfl (by xfree)
  have hPowRaw : Γ.Has "mag_pow_ui_raw" magPowUiRawSpec := has_mag_at hSat 27 rfl (by xfree)
  exact ⟨.of (mag_zero_wp Γ), .of (mag_one_wp Γ), .of (mag_inf_wp Γ), .of (mag_is_zero_wp Γ),
    .of (mag_is_inf_wp Γ), .of (mag_is_finite_wp Γ), .of (mag_set_wp Γ),
    .of (mag_norm_u64_up_wp Γ hZero hInf), .of (mag_norm_u64_down_wp Γ hZero),
    .of (mag_set_ui_wp Γ hNormUp), .of (mag_set_ui_2exp_si_wp Γ hZero hInf hNormUp),
    .of (mag_set_ui_lower_wp Γ hNormDown), .of (mag_cmp_wp Γ),
    .of (mag_max_wp Γ (has_mag_at hSat 12 rfl (by xfree)) (has_mag_at hSat 6 rfl (by xfree))),
    .of (mag_min_wp Γ (has_mag_at hSat 12 rfl (by xfree)) (has_mag_at hSat 6 rfl (by xfree))),
    .of (mag_mul_2exp_si_wp Γ hZero hInf),
    .of (mag_add_raw_wp Γ hInf hNormUp), .of (mag_add_wp Γ hAddRaw),
    .of (mag_add_ui_2exp_si_wp Γ (has_mag_at hSat 10 rfl (by xfree)) hAddRaw),
    .of (mag_sub_lower_raw_wp Γ hZero hInf hNormDown), .of (mag_sub_lower_wp Γ hSubRaw),
    .of (mag_mul_raw_wp Γ hZero hInf hNormUp), .of (mag_mul_wp Γ hMulRaw),
    .of (mag_div_raw_wp Γ hZero hInf hNormUp), .of (mag_div_wp Γ hDivRaw),
    .of (mag_isqrt_ceil_wp Γ),
    .of (mag_sqrt_wp Γ hZero hInf (has_mag_at hSat 25 rfl (by xfree)) hNormUp),
    .of (mag_pow_ui_raw_wp Γ hZero hOne hInf hMulRaw), .of (mag_pow_ui_wp Γ hPowRaw),
    .of (mag_geom_series_wp Γ hZero hOne hInf hSubRaw hPowRaw hDivRaw), trivial⟩

/-- Closed whole-module FrameCalc soundness for all `106` functions in `flintArfMod`
(`44` `Std.BigNum` + `30` `Mag` + `32` `Arf`, `<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintArfMod_ok : ModuleOk flintArfEnv flintArfMod := by
  refine ModuleOk.ofCanonicalTrie flintArfMod_checkAcyclicTrie flintArfMod_allFns_wf
    flintArfSpecs_names (fun Γ hSat => ?_)
  have hBnSat : Γ.Sat bigNumSpecs := (hSat.left).left
  have hMagSat : Γ.Sat flintMagSpecs := (hSat.left).right
  have hArfSat : Γ.Sat flintArfSpecs := hSat.right; have hBiSat := sat_biSpecs_of_bigNumSpecs hBnSat
  have hIsNeg := has_bi_is_neg hBiSat; have hLimbLen := has_bi_limb_len hBiSat
  have hUnpack := has_bi_unpack_mag hBiSat; have hPack := has_bi_pack_limbs hBiSat
  have hFromI64 := has_bi_from_i64 hBiSat; have hBiCmp := has_bi_cmp hBiSat
  have hBiNeg := has_bi_neg hBiSat; have hBiAdd := has_bi_add hBiSat
  have hBiMul := has_bi_mul hBiSat; have hDivMod := has_bi_divmod hBiSat
  have hMagZero : Γ.Has "mag_zero" magZeroSpec := has_mag_at hMagSat 0 rfl (by xfree)
  have hMagInf : Γ.Has "mag_inf" magInfSpec := has_mag_at hMagSat 2 rfl (by xfree)
  have hMagAdd : Γ.Has "mag_add" magAddSpec := has_mag_at hMagSat 17 rfl (by xfree)
  have hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec := has_arf_at hArfSat 0 rfl
  have hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec := has_arf_at hArfSat 1 rfl
  have hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec := has_arf_at hArfSat 2 rfl
  have hShl : Γ.Has "arf_bi_shl" arfBiShlSpec := has_arf_at hArfSat 3 rfl
  have hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec := has_arf_at hArfSat 4 rfl
  have hZero : Γ.Has "arf_zero" arfZeroSpec := has_arf_at hArfSat 5 rfl
  have hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec := has_arf_at hArfSat 7 rfl
  have hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec := has_arf_at hArfSat 8 rfl
  have hNan : Γ.Has "arf_nan" arfNanSpec := has_arf_at hArfSat 9 rfl
  have hSgn : Γ.Has "arf_sgn" arfSgnSpec := has_arf_at hArfSat 13 rfl
  have hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec := has_arf_at hArfSat 20 rfl
  have hArfImpl : TableImpl Γ flintArf_fns flintArfSpecs :=
    ⟨.of (arb_ctx_alloc_wp Γ), .of (arf_bi_bitlen_wp Γ), .of (arf_bi_top64_wp Γ),
      .of (arf_bi_shl_wp Γ hLimbLen hUnpack hPack),
      .of (arf_bi_shr_rnd_wp Γ hLimbLen hUnpack hPack),
      .of (arf_zero_wp Γ), .of (arf_one_wp Γ), .of (arf_pos_inf_wp Γ), .of (arf_neg_inf_wp Γ),
      .of (arf_nan_wp Γ), .of (arf_is_zero_wp Γ), .of (arf_is_finite_wp Γ), .of (arf_is_nan_wp Γ),
      .of (arf_sgn_wp Γ hIsNeg), .of (arf_set_wp Γ),
      .of (arf_neg_wp Γ hNegInf hPosInf hNan hZero hBiNeg),
      .of (arf_abs_wp Γ hPosInf hNan hZero hIsNeg hBiNeg),
      .of (arf_set_si_wp Γ hZero hFromI64), .of (arf_set_fmpz_wp Γ hZero),
      .of (arf_set_fmpz_2exp_wp Γ hZero hIsNeg hNegInf hPosInf),
      .of (arf_set_round_fmpz_err_wp Γ hZero hNegInf hPosInf hMagZero hMagInf
        (has_mag_at hMagSat 10 rfl (by xfree)) hIsNeg hBitlen hShr),
      .of (arf_cmp_wp Γ hSgn hBitlen hShl hBiCmp),
      .of (arf_get_mag_wp Γ hMagInf hMagZero hBitlen hTop64),
      .of (arf_get_mag_lower_wp Γ hMagZero hMagInf hBitlen hTop64),
      .of (arf_cmp_abs_mag_wp Γ hBitlen hTop64), .of (arf_get_si_floor_wp Γ hIsNeg hBitlen hShr),
      .of (arf_add_err_wp Γ hAlloc hNan (has_arf_at hArfSat 14 rfl) hMagInf hMagAdd hRound hBitlen
        (has_arf_at hArfSat 22 rfl) hShl hBiAdd),
      .of (arf_sub_err_wp Γ hAlloc (has_arf_at hArfSat 15 rfl) (has_arf_at hArfSat 26 rfl)),
      .of (arf_mul_err_wp Γ hNan hPosInf hNegInf hZero hMagInf hMagZero hSgn hBiMul hRound),
      .of (arf_div_err_wp Γ hAlloc hNan hPosInf hNegInf hZero (has_arf_at hArfSat 10 rfl) hSgn
        hMagInf hMagZero (has_mag_at hMagSat 10 rfl (by xfree)) hMagAdd hIsNeg hBiNeg hBitlen hShl
        hDivMod hBiCmp hBiAdd hRound),
      .of (arf_set_fmpq_err_wp Γ hAlloc hNan hMagInf (has_arf_at hArfSat 18 rfl)
        (has_arf_at hArfSat 29 rfl)),
      .of (arf_sqrt_err_wp Γ hAlloc hNan hPosInf hZero hSgn hMagInf hMagZero
        (has_mag_at hMagSat 10 rfl (by xfree)) hMagAdd hBitlen hShl hDivMod hBiAdd hShr hBiCmp
        hBiMul hRound), trivial⟩
  change TableImpl Γ ((bigNumMod.fns ++ flintMag_fns) ++ flintArf_fns)
    ((bigNumSpecs ++ flintMagSpecs) ++ flintArfSpecs)
  exact TableImpl.append (TableImpl.append (bigNumSegCert Γ (Env.Sat.nil Γ) hBnSat) rfl
    (flintMagSegCert Γ (Env.Sat.nil Γ) hMagSat)) rfl hArfImpl
#assert_std3 flintArfMod_ok
end
end LeanQbe.T.Examples.Flint.Proofs
