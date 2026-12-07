/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_R
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RHelpers
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RPass2Loop
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# ARiSCA `ar_build_R` Pass 4 Deduplicate/Combine WP (`Arisca.Proofs.Poly.RCombine`)

Pass 4 AST extractor (`buildRPass4Expr`), `tailRWords` word-accounting helpers, Pass 4 loop
invariants (`CombineRAllInv`, `CombineRJInv`), and FrameCalc WP soundness theorem
`buildR_combine_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Lib

/-! ## 1. Pass 4 AST Extractor & Pure Word/Combine Helpers -/

/-- Extract Pass 4 (`k2 = 0, i = 0; while (i < n) ...`) expression from `buildRPass2AfterExpr`. -/
@[expose] public def buildRPass4Expr (cx aPtr bPtr : Val i64) (v off cnt : Val i32)
    (fv_b any : Val .bool) (bt bw : Val i64) (nFinal : Val i32) : Expr Val Cont [.bool] :=
  match buildRPass2AfterExpr cx 0#64 0#64 v off cnt fv_b any bt bw nFinal with
  | @Expr.group _ _ _ [[.bits 32]] bs1 _ =>
    match bs1 (fun _ _ => False, ()) with
    | .cons b1 _ => match b1 (0#32, ()) with
      | @Expr.let_ _ _ _ [.bool] _ c1 => match c1 (false, ()) with
        | .jnz _ _ eW => match eW with
          | @Expr.group _ _ _ [[.bits 64, .bits 64, .bits 64]] bsW _ =>
            match bsW (fun _ _ => False, ()) with
            | .cons bW _ => match bW (aPtr, bPtr, 0#64, ()) with
              | @Expr.let_ _ _ _ [.bits 64] _ _ =>
                match (bW (aPtr, bPtr, 0#64, ())) with
                | @Expr.let_ _ _ _ [.bits 64] _ w0 => match w0 (0#64, ()) with
                  | @Expr.let_ _ _ _ [.bool] _ cW => match cW (false, ()) with
                    | .jnz _ _ eP4 => eP4
                    | _ => .ret (Arg.imm false, ())
                  | _ => .ret (Arg.imm false, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

public theorem bv64_zext32 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

public theorem wp_load_arr32_idx0 {Γ : T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    {base : BitVec 64} {xs : List (BitVec 32)} {i : BitVec 32} {R : Mem 64 → Prop}
    (ha : a.val = base + BitVec.setWidth 64 i * 4)
    (hi : i.toNat < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[i.toNat])) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_arr32_idx (off := 0) (by simpa using ha) (by simpa using hi) hm (by simpa using hk)

public theorem merge_w_bounds_r {n : BitVec 32} {w : BitVec 64}
    (hw_lo : 1 ≤ w.toNat) (hw_lt : w.toNat < n.toNat) (hn32 : n.toNat + 16 < 2 ^ 32) :
    2 * w.toNat < 2 ^ 64 ∧ (w * 2#64).toNat = 2 * w.toNat ∧
      (w * 2#64).toNat ≤ 2 * max 1 n.toNat := by
  have hlt : 2 * w.toNat < 2 ^ 64 := by omega
  have h1 : (w * 2#64).toNat = 2 * w.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt hlt]
  exact ⟨hlt, h1, by omega⟩

public theorem merge_lo2w_r {lo w : BitVec 64} (h64b : lo.toNat + 2 * w.toNat < 2 ^ 64) :
    (lo + 2#64 * w).toNat = lo.toNat + 2 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (by omega : 2 * w.toNat < 2 ^ 64), Nat.mod_eq_of_lt h64b]

/-- Word sum of monomial slices `aArr[lo .. lo + len - 1]` inside `rpool` via `rm`. -/
@[expose] public def tailRWords (rpool rm aArr : List (BitVec 32)) (lo len : Nat) : Nat :=
  (List.range len).foldl (fun acc t =>
    acc + ((rpool.getD (rm.getD (aArr.getD (lo + t) 0#32).toNat 0#32).toNat 0#32).toNat + 1)) 0

private theorem tailRWords_zero (rpool rm aArr : List (BitVec 32)) (lo : Nat) :
    tailRWords rpool rm aArr lo 0 = 0 := rfl

private theorem tailRWords_succ (rpool rm aArr : List (BitVec 32)) (lo len : Nat) :
    tailRWords rpool rm aArr lo (len + 1) =
      tailRWords rpool rm aArr lo len +
        ((rpool.getD (rm.getD (aArr.getD (lo + len) 0#32).toNat 0#32).toNat 0#32).toNat + 1) := by
  simp [tailRWords, List.range_succ, List.foldl_append]

private theorem tailRWords_add (rpool rm aArr : List (BitVec 32)) (lo a b : Nat) :
    tailRWords rpool rm aArr lo (a + b) =
      tailRWords rpool rm aArr lo a + tailRWords rpool rm aArr (lo + a) b := by
  induction b with
  | zero => simp [tailRWords_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, tailRWords_succ, tailRWords_succ, ih, Nat.add_assoc,
      show lo + (a + b) = lo + a + b by omega]

private theorem tailRWords_split_one (rpool rm aArr : List (BitVec 32)) (lo len : Nat) :
    tailRWords rpool rm aArr lo (len + 1) =
      ((rpool.getD (rm.getD (aArr.getD lo 0#32).toNat 0#32).toNat 0#32).toNat + 1) +
        tailRWords rpool rm aArr (lo + 1) len := by
  have h := tailRWords_add rpool rm aArr lo 1 len
  rw [Nat.add_comm 1 len] at h
  rw [h, tailRWords_succ, tailRWords_zero, Nat.zero_add]
  simp only [Nat.add_zero]

private theorem foldl_add_nat_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat_init f xs (init + f x), foldl_add_nat_init f xs (f x), Nat.add_assoc]

private theorem foldl_add_nat_perm {α : Type} (f : α → Nat) {l1 l2 : List α} (hp : l1.Perm l2) :
    l1.foldl (fun acc x => acc + f x) 0 = l2.foldl (fun acc x => acc + f x) 0 := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat_init, foldl_add_nat_init f _ (f x), ih]
  | swap x y l =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat_init, foldl_add_nat_init f l (f x + f y), Nat.add_comm (f x) (f y)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem tailRWords_init_perm {rpool rm aArr : List (BitVec 32)} {n : Nat}
    (hp : PermN aArr n) : tailRWords rpool rm aArr 0 n = monoTotalWords rpool rm n := by
  have h1 : tailRWords rpool rm aArr 0 n =
      ((List.range n).map (fun k => (aArr.getD k 0#32).toNat)).foldl (fun acc idx =>
        acc + ((rpool.getD (rm.getD idx 0#32).toNat 0#32).toNat + 1)) 0 := by
    simp [tailRWords, List.foldl_map]
  have h2 : monoTotalWords rpool rm n =
      (List.range n).foldl (fun acc idx =>
        acc + ((rpool.getD (rm.getD idx 0#32).toNat 0#32).toNat + 1)) 0 := rfl
  rw [h1, h2]
  exact foldl_add_nat_perm _ hp

private def CombineRAllInv (nOut : Nat) (Valid : (Nat → Bool) → Prop)
    (rpool rm : List (BitVec 32)) (rl rh : List (BitVec 64)) (aArr : List (BitVec 32))
    (n rcap : Nat) (rm2Ptr rl2Ptr rh2Ptr : BitVec 64)
    (rm20 : List (BitVec 32)) (rl20 rh20 : List (BitVec 64))
    (Rcmb : Mem 64 → Prop) (irem : Nat) (xs : Tup Val [i32, i32]) (mC : Mem 64) : Prop :=
  let (i, k2, _) := xs
  ∃ (rm2C : List (BitVec 32)) (rl2C rh2C : List (BitVec 64)),
    rm2C.length = rm20.length ∧ rl2C.length = rl20.length ∧ rh2C.length = rh20.length ∧
    rcap ≤ rm2C.length ∧ rcap ≤ rl2C.length ∧ rcap ≤ rh2C.length ∧
    k2.toNat ≤ i.toNat ∧ i.toNat ≤ n ∧ irem = n - i.toNat ∧
    (∀ p < k2.toNat, ∃ idx < n, rm2C.getD p 0#32 = rm.getD idx 0#32) ∧
    monoTotalWords rpool rm2C k2.toNat + tailRWords rpool rm aArr i.toNat (n - i.toNat) ≤
      monoTotalWords rpool rm n ∧
    (∀ σ, Valid σ →
      polyEval nOut σ rpool rm2C rl2C rh2C k2.toNat +
        polyEvalIdxOf nOut σ rpool rm rl rh aArr i.toNat (n - i.toNat) =
        polyEval nOut σ rpool rm rl rh n) ∧
    (array (t := i32) rm2Ptr rm2C ⋆ array64 rl2Ptr rl2C ⋆ array64 rh2Ptr rh2C ⋆ Rcmb) mC

private def CombineRJInv (nOut n i : Nat) (Valid : (Nat → Bool) → Prop)
    (rpool rm : List (BitVec 32)) (rl rh : List (BitVec 64)) (aArr : List (BitVec 32))
    (h0 : BitVec 32) (mC : Mem 64) (jrem : Nat) (xs : Tup Val [i64, i64, i32])
    (mJ : Mem 64) : Prop :=
  let (l, h, j, _) := xs
  mJ = mC ∧ i + 1 ≤ j.toNat ∧ j.toNat ≤ n ∧ jrem = n - j.toNat ∧
  ((rpool.getD (rm.getD h0.toNat 0#32).toNat 0#32).toNat + 1) +
    tailRWords rpool rm aArr j.toNat (n - j.toNat) ≤
    tailRWords rpool rm aArr i (n - i) ∧
  (∀ σ, Valid σ →
    (if monoValL σ (symListAt rpool (rm.getD h0.toNat 0#32).toNat)
      then coeff128 nOut l h else 0#nOut) +
      polyEvalIdxOf nOut σ rpool rm rl rh aArr j.toNat (n - j.toNat) =
      polyEvalIdxOf nOut σ rpool rm rl rh aArr i (n - i))

private theorem combineR_cadd_step {nOut n i : Nat} {Valid : (Nat → Bool) → Prop}
    {rpool rm : List (BitVec 32)} {rl rh : List (BitVec 64)} {aArr : List (BitVec 32)}
    {h0 j : BitVec 32} {l h nl nh : BitVec 64} {mC : Mem 64}
    (hj_lt : j.toNat < n) (hj_lo : i + 1 ≤ j.toNat) (hjp1 : (j + 1#32).toNat = j.toNat + 1)
    (hsym : symListAt rpool (rm.getD (aArr.getD j.toNat 0#32).toNat 0#32).toNat =
      symListAt rpool (rm.getD h0.toNat 0#32).toNat)
    (hcadd : coeff128 nOut nl nh = coeff128 nOut l h +
      coeff128 nOut (rl.getD (aArr.getD j.toNat 0#32).toNat 0#64)
        (rh.getD (aArr.getD j.toNat 0#32).toNat 0#64))
    (hwJ : ((rpool.getD (rm.getD h0.toNat 0#32).toNat 0#32).toNat + 1) +
      tailRWords rpool rm aArr j.toNat (n - j.toNat) ≤ tailRWords rpool rm aArr i (n - i))
    (hsumJ : ∀ σ, Valid σ →
      (if monoValL σ (symListAt rpool (rm.getD h0.toNat 0#32).toNat)
        then coeff128 nOut l h else 0#nOut) +
        polyEvalIdxOf nOut σ rpool rm rl rh aArr j.toNat (n - j.toNat) =
        polyEvalIdxOf nOut σ rpool rm rl rh aArr i (n - i)) :
    CombineRJInv nOut n i Valid rpool rm rl rh aArr h0 mC (n - (j + 1#32).toNat)
      (nl, nh, j + 1#32, ⟨⟩) mC := by
  refine ⟨rfl, by omega, by omega, rfl, ?_, fun σ hσ => ?_⟩
  · rw [hjp1]
    have hsp : n - j.toNat = (n - (j.toNat + 1)) + 1 := by omega
    rw [hsp, tailRWords_split_one] at hwJ
    omega
  · rw [hjp1]
    have hsp : n - j.toNat = (n - (j.toNat + 1)) + 1 := by omega
    have hcur := hsumJ σ hσ
    rw [hsp, polyEvalIdxOf_split_one] at hcur
    rw [← hcur]; clear hcur
    simp only [termEval, hsym]
    cases monoValL σ (symListAt rpool (rm.getD h0.toNat 0#32).toNat)
    · simp [BitVec.zero_add]
    · simp only [↓reduceIte, hcadd]; rw [BitVec.add_assoc]

private theorem combineR_emit_step {nOut n rcap i : Nat} {Valid : (Nat → Bool) → Prop}
    {rpool rm rm20 rm2C : List (BitVec 32)} {rl rh rl20 rh20 rl2C rh2C : List (BitVec 64)}
    {aArr : List (BitVec 32)} {rm2Ptr rl2Ptr rh2Ptr : BitVec 64} {Rcmb : Mem 64 → Prop}
    {m' : Mem 64} {k2 j h0 : BitVec 32} {l h : BitVec 64}
    (hrm2C_len : rm2C.length = rm20.length) (hrl2C_len : rl2C.length = rl20.length)
    (hrh2C_len : rh2C.length = rh20.length)
    (hrm2C_rc : rcap ≤ rm2C.length) (hrl2C_rc : rcap ≤ rl2C.length)
    (hrh2C_rc : rcap ≤ rh2C.length)
    (hn_rcap : n ≤ rcap) (hk2_le_i : k2.toNat ≤ i) (hj_lo : i + 1 ≤ j.toNat)
    (hj_le : j.toNat ≤ n) (hkp1 : (k2 + 1#32).toNat = k2.toNat + 1) (hh0_lt : h0.toNat < n)
    (hSl : ∀ r < n, MonoSliceOk rpool (rm.getD r 0#32).toNat rpool.length ∧
      (rpool.getD (rm.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hpref : ∀ p < k2.toNat, ∃ idx < n, rm2C.getD p 0#32 = rm.getD idx 0#32)
    (hwJ : ((rpool.getD (rm.getD h0.toNat 0#32).toNat 0#32).toNat + 1) +
      tailRWords rpool rm aArr j.toNat (n - j.toNat) ≤ tailRWords rpool rm aArr i (n - i))
    (hwC : monoTotalWords rpool rm2C k2.toNat + tailRWords rpool rm aArr i (n - i) ≤
      monoTotalWords rpool rm n)
    (hsumJ : ∀ σ, Valid σ →
      (if monoValL σ (symListAt rpool (rm.getD h0.toNat 0#32).toNat)
        then coeff128 nOut l h else 0#nOut) +
        polyEvalIdxOf nOut σ rpool rm rl rh aArr j.toNat (n - j.toNat) =
        polyEvalIdxOf nOut σ rpool rm rl rh aArr i (n - i))
    (hevC : ∀ σ, Valid σ →
      polyEval nOut σ rpool rm2C rl2C rh2C k2.toNat +
        polyEvalIdxOf nOut σ rpool rm rl rh aArr i (n - i) =
        polyEval nOut σ rpool rm rl rh n)
    (hmK_new : (array (t := i32) rm2Ptr (rm2C.set k2.toNat (rm.getD h0.toNat 0#32)) ⋆
      array64 rl2Ptr (rl2C.set k2.toNat l) ⋆ array64 rh2Ptr (rh2C.set k2.toNat h) ⋆ Rcmb) m') :
    (k2 + 1#32).toNat ≤ n ∧
    CombineRAllInv nOut Valid rpool rm rl rh aArr n rcap rm2Ptr rl2Ptr rh2Ptr rm20 rl20 rh20 Rcmb
      (n - j.toNat) (j, k2 + 1#32, ⟨⟩) m' := by
  have hk2_lt_rm : k2.toNat < rm2C.length := by omega
  have hk2_lt_rl : k2.toNat < rl2C.length := by omega
  have hk2_lt_rh : k2.toNat < rh2C.length := by omega
  let rm2' := rm2C.set k2.toNat (rm.getD h0.toNat 0#32)
  let rl2' := rl2C.set k2.toNat l
  let rh2' := rh2C.set k2.toNat h
  have hkeepE : ∀ σ t, t ≤ k2.toNat →
      polyEval nOut σ rpool rm2' rl2' rh2' t = polyEval nOut σ rpool rm2C rl2C rh2C t := by
    intro σ t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hne : t ≠ k2.toNat := by omega
      rw [polyEval_succ, polyEval_succ, ih (by omega)]
      congr 1
      simp only [termEval, rm2', rl2', rh2', getD_set_eq _ 0#32 _ hk2_lt_rm,
        getD_set_eq _ 0#64 _ hk2_lt_rl, getD_set_eq _ 0#64 _ hk2_lt_rh, ite_eq_right hne]
  have htermE : ∀ σ, termEval nOut σ rpool rm2' rl2' rh2' k2.toNat =
      (if monoValL σ (symListAt rpool (rm.getD h0.toNat 0#32).toNat)
        then coeff128 nOut l h else 0#nOut) := by
    intro σ
    simp only [termEval, rm2', rl2', rh2', getD_set_eq _ 0#32 _ hk2_lt_rm,
      getD_set_eq _ 0#64 _ hk2_lt_rl, getD_set_eq _ 0#64 _ hk2_lt_rh, ↓reduceIte]
  refine ⟨by omega, rm2', rl2', rh2',
    by simp [rm2', hrm2C_len], by simp [rl2', hrl2C_len], by simp [rh2', hrh2C_len],
    by simp [rm2']; omega, by simp [rl2']; omega, by simp [rh2']; omega,
    by rw [hkp1]; omega, hj_le, rfl, fun p hp => ?_, ?_, fun σ hσ => ?_, hmK_new⟩
  · rw [hkp1] at hp
    by_cases hpk : p = k2.toNat
    · subst hpk; exact ⟨h0.toNat, hh0_lt, by
        dsimp only [rm2']; rw [getD_set_eq _ 0#32 _ hk2_lt_rm, ite_eq_left rfl]⟩
    · obtain ⟨idx, hidx, heq⟩ := hpref p (by omega)
      exact ⟨idx, hidx, by
        dsimp only [rm2']; rw [getD_set_eq _ 0#32 _ hk2_lt_rm, ite_eq_right hpk, heq]⟩
  · rw [hkp1, monoTotalWords_succ]
    have hwm : monoTotalWords rpool rm2' k2.toNat = monoTotalWords rpool rm2C k2.toNat := by
      apply monoTotalWords_congr_prefix (bd := rpool.length) (fun r hr => by
        obtain ⟨idx, hidx, heq⟩ := hpref r hr; rw [heq]; exact (hSl idx hidx).1) (fun _ _ => rfl)
      intro p hp; dsimp only [rm2']
      rw [getD_set_eq _ 0#32 _ hk2_lt_rm, ite_eq_right (by omega)]
    have hrmk : rm2'.getD k2.toNat 0#32 = rm.getD h0.toNat 0#32 := by
      dsimp only [rm2']; rw [getD_set_eq _ 0#32 _ hk2_lt_rm, ite_eq_left rfl]
    rw [hwm, hrmk]; omega
  · rw [hkp1, polyEval_succ, hkeepE σ k2.toNat (le_refl _), htermE σ,
      BitVec.add_assoc, hsumJ σ hσ, hevC σ hσ]

private theorem array32_sep_ne {p q : BitVec 64} {xs ys : List (BitVec 32)} {R : Mem 64 → Prop}
    {m : Mem 64} (hx : 0 < xs.length) (hy : 0 < ys.length)
    (hm : (array (t := i32) p xs ⋆ array (t := i32) q ys ⋆ R) m) : p ≠ q := by
  intro hpq; subst hpq
  rcases xs with _ | ⟨x, xs'⟩; · simp at hx
  rcases ys with _ | ⟨y, ys'⟩; · simp at hy
  rw [array_cons, array_cons] at hm
  let Rrest := array (t := i32) (p + BitVec.ofNat 64 i32.bytes) xs' ⋆
    array (t := i32) (p + BitVec.ofNat 64 i32.bytes) ys' ⋆ R
  have hm' : (cell (t := i32) p x ⋆ (cell (t := i32) p y ⋆ Rrest)) m :=
    by dsimp only [Rrest]; framecalc using hm
  obtain ⟨_, hst⟩ := store_cell (t := i32) (a := p) (v0 := x) (R := cell (t := i32) p y ⋆ Rrest)
    (y + 1#32) (by decide) hm'
  have h1 := loadVal_cell (t := i32) (a := p) (v := y + 1#32)
    (R := cell (t := i32) p y ⋆ Rrest) (by decide) hst
  have hst' : (cell (t := i32) p y ⋆ (cell (t := i32) p (y + 1#32) ⋆ Rrest))
      (storeMem m i32 p (y + 1#32)) := by framecalc using hst
  have h2 := loadVal_cell (t := i32) (a := p) (v := y)
    (R := cell (t := i32) p (y + 1#32) ⋆ Rrest) (by decide) hst'
  rw [h1] at h2; injection h2 with heq; bv_omega

/-! ## 2. Pass 4 WP (`buildR_combine_wp`) -/

public theorem buildR_combine_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X)
    {cx aPtr bPtr : BitVec 64} {v off cnt : BitVec 32} {fv_b any : Bool}
    {bt bw : BitVec 64} {n : BitVec 32}
    {s : ArCtxState} {ruleOff ruleN rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {rsPool : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {rm : List (BitVec 32)} {rl rh : List (BitVec 64)}
    {rm2 : List (BitVec 32)} {rl2 rh2 : List (BitVec 64)}
    {rpool aArr bArr ix ix2 : List (BitVec 32)}
    {Valid : (Nat → Bool) → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hn_rcap : n.toNat ≤ s.rcap.toNat) (hn_qcap : n.toNat ≤ s.qcap.toNat)
    (hqcap_lo : 1 ≤ s.qcap.toNat) (hqcap_hi : s.qcap.toNat + 16 < 2 ^ 32)
    (_hrpcap_32 : s.rpcap.toNat < 2 ^ 32)
    (hrm_len : s.rcap.toNat ≤ rm.length) (hrl_len : s.rcap.toNat ≤ rl.length)
    (hrh_len : s.rcap.toNat ≤ rh.length) (hrm2_len : s.rcap.toNat ≤ rm2.length)
    (hrl2_len : s.rcap.toNat ≤ rl2.length) (hrh2_len : s.rcap.toNat ≤ rh2.length)
    (_hrpool_len : s.rpcap.toNat ≤ rpool.length)
    (hix_eq : ix.length = ix2.length)
    (hptrs : (aPtr = s.ix ∧ bPtr = s.ix2 ∧ aArr.length = ix.length ∧ bArr.length = ix2.length) ∨
      (aPtr = s.ix2 ∧ bPtr = s.ix ∧ aArr.length = ix2.length ∧ bArr.length = ix.length))
    (hqcap_a : s.qcap.toNat ≤ aArr.length)
    (hMasks : MasksOk s.modW s.mlo s.mhi) (hPerm : PermN aArr n.toNat)
    (hSl : ∀ r < n.toNat, MonoSliceOk rpool (rm.getD r 0#32).toNat rpool.length ∧
      (rpool.getD (rm.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ r < n.toNat, MonoSorted rpool (rm.getD r 0#32).toNat)
    (hWords : monoTotalWords rpool rm n.toNat ≤ s.rpcap.toNat)
    (hSyms : SymsBound rpool rm n.toNat s.n_nets.toNat)
    (hEval : ∀ σ, Valid σ →
      polyEval s.modW σ rpool rm rl rh n.toNat =
        bv s.modW
          (σ (if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)))
    (hm : (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
      array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
      array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆ array64 s.rh2 rh2 ⋆
      array (t := i32) s.rpool rpool ⋆ array (t := i32) aPtr aArr ⋆
      array (t := i32) bPtr bArr ⋆ u32PadTail s.rm rm.length ⋆
      u32PadTail s.rm2 rm2.length ⋆ u32PadTail s.rpool rpool.length ⋆ R) m)
    (hQ : ∀ (k2 : BitVec 32) (s' : ArCtxState)
        (rm2' : List (BitVec 32)) (rl2' rh2' : List (BitVec 64)) (m' : Mem 64),
      s' = { s with
        cur_rm := s.rm2, cur_rl := s.rl2, cur_rh := s.rh2, cur_rp := s.rpool, cur_nr := k2 } →
      k2.toNat ≤ s.rcap.toNat → rm2'.length = rm2.length → rl2'.length = rl2.length →
      rh2'.length = rh2.length →
      (∀ σ, Valid σ → CurRRep s.modW σ k2.toNat
        (if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)
        rm2' rl2' rh2' rpool) →
      (∀ r < k2.toNat, MonoSliceOk rpool (rm2'.getD r 0#32).toNat rpool.length ∧
        (rpool.getD (rm2'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
      (∀ r < k2.toNat, MonoSorted rpool (rm2'.getD r 0#32).toNat) →
      monoTotalWords rpool rm2' k2.toNat ≤ s.rpcap.toNat →
      SymsBound rpool rm2' k2.toNat s.n_nets.toNat →
      (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
        array (t := i8) s'.flipped flippedArr ⋆ rsMem s' rsM rsL rsH rsPool ⋆
        rMem s' rm rl rh rm2' rl2' rh2' rpool ⋆ array (t := i32) s'.ix
          (if aPtr = s.ix then aArr else bArr) ⋆
        array (t := i32) s'.ix2 (if aPtr = s.ix then bArr else aArr) ⋆ R) m' →
      Q (true, ⟨⟩) m') :
    wp Γ Q X (buildRPass4Expr cx aPtr bPtr v off cnt fv_b any bt bw n) m := by
  let Rro : Mem 64 → Prop :=
    array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
    array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
    u32PadTail s.rm rm.length ⋆ u32PadTail s.rm2 rm2.length ⋆
    u32PadTail s.rpool rpool.length ⋆ R
  let Rcmb : Mem 64 → Prop :=
    arCtxMem cx s ⋆ array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
    array (t := i32) s.rpool rpool ⋆ array (t := i32) aPtr aArr ⋆
    array (t := i32) bPtr bArr ⋆ Rro
  have hm0 : (array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆
      array64 s.rh2 rh2 ⋆ Rcmb) m := by dsimp only [Rcmb, Rro]; framecalc using hm
  clear hm; dsimp only [buildRPass4Expr]
  refine wp_loop_group (CombineRAllInv s.modW Valid rpool rm rl rh aArr n.toNat
      s.rcap.toNat s.rm2 s.rl2 s.rh2 rm2 rl2 rh2 Rcmb) ?_ ?_
  · rintro JI irem ⟨i, k2, ⟨⟩⟩ mC hrecI
      ⟨rm2C, rl2C, rh2C, hrm2C_len, hrl2C_len, hrh2C_len, hrm2C_rc, hrl2C_rc, hrh2C_rc,
       hk2_le_i, hi_le_n, hirem, hpref, hwC, hevC, hmC⟩
    ar_hsteps_nogrp
    · have hi_lt : i.toNat < n.toNat := hc
      have hi_a : i.toNat < aArr.length := by omega
      have hip1 : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 32)]
      let h0 := aArr[i.toNat]'hi_a
      have hh0_eq : h0 = aArr.getD i.toNat 0#32 := (getD_eq_getElem aArr 0#32 hi_a).symm
      have hh0_lt : h0.toNat < n.toNat := by rw [hh0_eq]; exact hPerm.mem_lt hi_lt
      have hh0_rl : h0.toNat < rl.length := by omega
      have hh0_rh : h0.toNat < rh.length := by omega
      have hmC0 : (arCtxMem cx s ⋆ array (t := i32) aPtr aArr ⋆ array64 s.rl rl ⋆
          array64 s.rh rh ⋆ array (t := i32) s.rm rm ⋆ array (t := i32) s.rpool rpool ⋆
          array (t := i32) s.rm2 rm2C ⋆ array64 s.rl2 rl2C ⋆ array64 s.rh2 rh2C ⋆
          array (t := i32) bPtr bArr ⋆ Rro) mC := by dsimp only [Rcmb] at hmC; framecalc using hmC
      refine wp_load_arr32_idx (off := 0) (i := i) (base := aPtr) (xs := aArr)
        (R := arCtxMem cx s ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
          array (t := i32) s.rm rm ⋆ array (t := i32) s.rpool rpool ⋆
          array (t := i32) s.rm2 rm2C ⋆ array64 s.rl2 rl2C ⋆ array64 s.rh2 rh2C ⋆
          array (t := i32) bPtr bArr ⋆ Rro)
        (by simp) (by simpa using hi_a) (by framecalc using hmC0) ?_
      ar_hsteps_nogrp
      have hh0_idx : (aArr[0 + i.toNat]'(by simpa using hi_a)) = h0 := by simp [h0]
      rw [hh0_idx]
      refine wp_load_arr64_idx (i := h0) (base := s.rl) (xs := rl)
        (R := arCtxMem cx s ⋆ array (t := i32) aPtr aArr ⋆ array64 s.rh rh ⋆
          array (t := i32) s.rm rm ⋆ array (t := i32) s.rpool rpool ⋆
          array (t := i32) s.rm2 rm2C ⋆ array64 s.rl2 rl2C ⋆ array64 s.rh2 rh2C ⋆
          array (t := i32) bPtr bArr ⋆ Rro)
        rfl hh0_rl (by framecalc using hmC0) ?_
      ar_hsteps_nogrp
      let l0 := rl[h0.toNat]'hh0_rl
      let h_init := rh[h0.toNat]'hh0_rh
      refine wp_loop_group (CombineRJInv s.modW n.toNat i.toNat Valid
          rpool rm rl rh aArr h0 mC) ?_ ?_
      · rintro JJ jrem ⟨l, h, j, ⟨⟩⟩ mJ hrecJ ⟨hmJ, hj_lo, hj_le, hjrem, hwJ, hsumJ⟩
        subst mJ
        refine wp_join_group (fun (_ : Tup Val []) mE => mE = mC) ?_ ?_
        · rintro JE ⟨⟩ mE hmE; subst mE; ar_hsteps_nogrp
          refine wp_join_group (fun vK mK =>
              vK.1.toNat ≤ n.toNat ∧
              CombineRAllInv s.modW Valid rpool rm rl rh aArr n.toNat s.rcap.toNat
                s.rm2 s.rl2 s.rh2 rm2 rl2 rh2 Rcmb (n.toNat - j.toNat) (j, vK.1, ⟨⟩) mK) ?_ ?_
          · rintro JK ⟨k2', ⟨⟩⟩ mK ⟨_, hinvK⟩; ar_hsteps_nogrp
            exact hrecI (n.toNat - j.toNat) (j, k2', ⟨⟩) mK (by omega) hinvK
          · intro JK hJK
            refine wp_join_group (fun (_ : Tup Val []) mD => mD = mC) ?_ ?_
            · rintro JD ⟨⟩ mD hmD; subst mD
              have hh0_rm : h0.toNat < rm.length := by omega
              have hkp1 : (k2 + 1#32).toNat = k2.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : k2.toNat + 1 < 2 ^ 32)]
              ar_hsteps_nogrp
              have hh0_64 : (BitVec.setWidth 64 h0).toNat = h0.toNat := bv64_zext32 h0
              have hm_elem : rm[(BitVec.setWidth 64 h0).toNat]'(by rw [hh0_64]; exact hh0_rm) =
                  rm.getD h0.toNat 0#32 := by
                rw [← getD_eq_getElem rm 0#32 (by rw [hh0_64]; exact hh0_rm), hh0_64]
              have hk2_64 : (BitVec.setWidth 64 k2).toNat = k2.toNat := bv64_zext32 k2
              have hmK_new : (array (t := i32) s.rm2 (rm2C.set k2.toNat (rm.getD h0.toNat 0#32)) ⋆
                  array64 s.rl2 (rl2C.set k2.toNat l) ⋆ array64 s.rh2 (rh2C.set k2.toNat h) ⋆
                  Rcmb) m := by
                rw [hk2_64, hm_elem] at hm; dsimp only [Rcmb]; framecalc using hm
              exact hJK (k2 + 1#32, ⟨⟩) _ (combineR_emit_step hrm2C_len hrl2C_len hrh2C_len
                hrm2C_rc hrl2C_rc hrh2C_rc hn_rcap hk2_le_i hj_lo hj_le hkp1 hh0_lt hSl hpref
                hwJ hwC hsumJ hevC hmK_new)
            · intro JD hJD
              ar_hsplit
              · exact hJD ⟨⟩ mC rfl
              · ar_hsplit
                · exact hJD ⟨⟩ mC rfl
                · have hl0 : l = 0#64 := by c0_bv_omega
                  have hh0_0 : h = 0#64 := by c0_bv_omega
                  ar_hfast_nogrp
                  have hk2_j : k2.toNat ≤ j.toNat :=
                    Nat.le_trans hk2_le_i (Nat.le_trans (Nat.le_succ _) hj_lo)
                  refine hJK (k2, ⟨⟩) mC ⟨Nat.le_trans hk2_j hj_le, rm2C, rl2C, rh2C, hrm2C_len,
                    hrl2C_len, hrh2C_len, hrm2C_rc, hrl2C_rc, hrh2C_rc, hk2_j, hj_le, rfl, hpref,
                    (Nat.le_trans (Nat.add_le_add_left
                      (Nat.le_trans (Nat.le_add_left _ _) hwJ) _) hwC),
                    (fun σ hσ => by
                      have h0c :
                          (if monoValL σ (symListAt rpool (rm.getD h0.toNat 0#32).toNat)
                            then coeff128 s.modW l h else 0#(s.modW)) = 0#(s.modW) := by
                        subst hl0 hh0_0; simp [coeff128]
                      have hjS := hsumJ σ hσ
                      rw [h0c, BitVec.zero_add] at hjS; rw [hjS]; exact hevC σ hσ),
                    hmC⟩
        · intro JE hJE; ar_hsteps_nogrp
          · have hj_lt : j.toNat < n.toNat := hc
            have hj_a : j.toNat < aArr.length := by omega
            have haj_eq : aArr[j.toNat]'hj_a = aArr.getD j.toNat 0#32 :=
              (getD_eq_getElem aArr 0#32 hj_a).symm
            have haj_lt : (aArr[j.toNat]'hj_a).toNat < n.toNat := by
              rw [haj_eq]; exact hPerm.mem_lt hj_lt
            have haj_rm : (aArr[j.toNat]'hj_a).toNat < rm.length := by omega
            have hh0_rm : h0.toNat < rm.length := by omega
            have hj_a64 : (BitVec.setWidth 64 j).toNat < aArr.length := by
              rw [bv64_zext32]; exact hj_a
            have haj_rm64 : (aArr[(BitVec.setWidth 64 j).toNat]'hj_a64).toNat < rm.length := by
              simpa only [bv64_zext32] using haj_rm
            refine wp_load_arr32_idx0 (i := aArr[(BitVec.setWidth 64 j).toNat]'hj_a64)
              (base := s.rm) (xs := rm)
              (R := arCtxMem cx s ⋆ array (t := i32) aPtr aArr ⋆ array64 s.rl rl ⋆
                array64 s.rh rh ⋆ array (t := i32) s.rpool rpool ⋆
                array (t := i32) s.rm2 rm2C ⋆ array64 s.rl2 rl2C ⋆ array64 s.rh2 rh2C ⋆
                array (t := i32) bPtr bArr ⋆ Rro)
              rfl haj_rm64 (by framecalc using hmC0) ?_
            ar_hsteps_nogrp
            let aj := aArr[j.toNat]'hj_a
            have haj_eq' : aj = aArr.getD j.toNat 0#32 := haj_eq
            have haj_eq64 : aArr[(BitVec.setWidth 64 j).toNat]'hj_a64 = aj := by
              simp only [bv64_zext32, aj]
            have hh0_64 : (BitVec.setWidth 64 h0).toNat = h0.toNat := bv64_zext32 h0
            have hh0_rm64 : (BitVec.setWidth 64 h0).toNat < rm.length := by
              rw [hh0_64]; exact hh0_rm
            let rm_aj := rm[(aArr[(BitVec.setWidth 64 j).toNat]'hj_a64).toNat]'haj_rm64
            let rm_h0 := rm[(BitVec.setWidth 64 h0).toNat]'hh0_rm64
            have hrm_aj_eq : rm_aj = rm.getD (aArr.getD j.toNat 0#32).toNat 0#32 := by
              dsimp only [rm_aj]; rw [← getD_eq_getElem rm 0#32 haj_rm64, haj_eq64, haj_eq']
            have hrm_h0_eq : rm_h0 = rm.getD h0.toNat 0#32 := by
              dsimp only [rm_h0]; rw [← getD_eq_getElem rm 0#32 hh0_rm64, hh0_64]
            let Rmc : Mem 64 → Prop :=
              arCtxMem cx s ⋆ array (t := i32) aPtr aArr ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
              array (t := i32) s.rm rm ⋆ array (t := i32) s.rm2 rm2C ⋆ array64 s.rl2 rl2C ⋆
              array64 s.rh2 rh2C ⋆ array (t := i32) bPtr bArr ⋆ Rro
            refine FC.Head.head_wp_call rfl (hMcmp _ _ _ _
              ⟨s.rpool, rpool, rm_aj.toNat, rm_h0.toNat, Rmc,
                (by apply BitVec.eq_of_toNat_eq; dsimp only [rm_aj]; simp [Nat.mul_comm]),
                (by apply BitVec.eq_of_toNat_eq; dsimp only [rm_h0]; simp [hh0_64, Nat.mul_comm]),
                (by rw [hrm_aj_eq, ← haj_eq]; exact (hSl _ haj_lt).1),
                (by rw [hrm_h0_eq]; exact (hSl _ hh0_lt).1),
                (by rw [hrm_aj_eq, ← haj_eq]; exact (hSl _ haj_lt).2),
                (by dsimp only [Rmc]; framecalc using hmC0), fun cmp hcmp => ?_⟩)
            ar_hsteps_nogrp
            · have hcmp0 : cmp = 0#32 := by assumption
              have hsym : symListAt rpool (rm.getD (aArr.getD j.toNat 0#32).toNat 0#32).toNat =
                  symListAt rpool (rm.getD h0.toNat 0#32).toNat := by
                rw [← hrm_aj_eq, ← hrm_h0_eq]; exact hcmp hcmp0
              have haj_rl64 : (aArr[(BitVec.setWidth 64 j).toNat]'hj_a64).toNat < rl.length := by
                rw [haj_eq64]; dsimp only [aj] at *
                exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le haj_lt hn_rcap) hrl_len
              have haj_rh64 : (aArr[(BitVec.setWidth 64 j).toNat]'hj_a64).toNat < rh.length := by
                rw [haj_eq64]; dsimp only [aj] at *
                exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le haj_lt hn_rcap) hrh_len
              let rlj := rl[(aArr[(BitVec.setWidth 64 j).toNat]'hj_a64).toNat]'haj_rl64
              let rhj := rh[(aArr[(BitVec.setWidth 64 j).toNat]'hj_a64).toNat]'haj_rh64
              have hrlj_eq : rlj = rl.getD (aArr.getD j.toNat 0#32).toNat 0#64 := by
                dsimp only [rlj]; rw [← getD_eq_getElem rl 0#64 haj_rl64, haj_eq64, haj_eq']
              have hrhj_eq : rhj = rh.getD (aArr.getD j.toNat 0#32).toNat 0#64 := by
                dsimp only [rhj]; rw [← getD_eq_getElem rh 0#64 haj_rh64, haj_eq64, haj_eq']
              let Rcadd : Mem 64 → Prop :=
                array (t := i32) aPtr aArr ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
                array (t := i32) s.rm rm ⋆ array (t := i32) s.rpool rpool ⋆
                array (t := i32) s.rm2 rm2C ⋆ array64 s.rl2 rl2C ⋆ array64 s.rh2 rh2C ⋆
                array (t := i32) bPtr bArr ⋆ Rro
              refine FC.Head.head_wp_call rfl (hCadd _ _ _ _
                ⟨s, Rcadd, hMasks, (by dsimp only [Arg.val, Rcadd]; framecalc using hmC0),
                  fun nl nh hcadd => ?_⟩)
              have hjp1 : (j + 1#32).toNat = j.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega : j.toNat + 1 < 2 ^ 32)]
              ar_hsteps_nogrp
              exact hrecJ (n.toNat - (j + 1#32).toNat) (nl, nh, j + 1#32, ⟨⟩) mC
                (by omega) (combineR_cadd_step hj_lt hj_lo hjp1 hsym
                  (by rw [← hrlj_eq, ← hrhj_eq]; exact hcadd) hwJ hsumJ)
            · exact hJE ⟨⟩ mC rfl
          · exact hJE ⟨⟩ mC rfl
      · intro JJ hJJ
        sym =>
          fsteps_nogrp
          ftactic =>
            have hsp : n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 := by omega
            refine hJJ (n.toNat - (i + 1#32).toNat) (l0, h_init, i + 1#32, ⟨⟩) mC
              ⟨rfl, by omega, by omega, rfl, ?_, fun σ _ => ?_⟩
            · rw [hip1, hsp, tailRWords_split_one, hh0_eq]; exact le_refl _
            · rw [hip1, hsp, polyEvalIdxOf_split_one]; dsimp only [l0, h_init]
              rw [← getD_eq_getElem rl 0#64 hh0_rl, ← getD_eq_getElem rh 0#64 hh0_rh, hh0_eq]; rfl
    · have hi_eq : i.toNat = n.toNat := by have := BitVec.not_lt.mp hc; omega
      have hcur_eq : ∀ σ, Valid σ →
          polyEval s.modW σ rpool rm2C rl2C rh2C k2.toNat =
            polyEval s.modW σ rpool rm rl rh n.toNat := fun σ hσ => by
        have he := hevC σ hσ; simpa [hi_eq, Nat.sub_self, polyEvalIdxOf_nil] using he
      have hw_done : monoTotalWords rpool rm2C k2.toNat ≤ s.rpcap.toNat := by
        have ht0 : tailRWords rpool rm aArr i.toNat (n.toNat - i.toNat) = 0 := by
          simp [hi_eq, tailRWords_zero]
        omega
      dsimp only [Rcmb] at hmC
      ar_hsteps_nogrp
      let s' : ArCtxState := { s with
        cur_rm := s.rm2, cur_rl := s.rl2, cur_rh := s.rh2, cur_rp := s.rpool, cur_nr := k2 }
      have hm_ret : (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆
          array (t := i32) s'.rule_n ruleN ⋆ array (t := i8) s'.flipped flippedArr ⋆
          rsMem s' rsM rsL rsH rsPool ⋆ rMem s' rm rl rh rm2C rl2C rh2C rpool ⋆
          array (t := i32) s'.ix (if aPtr = s.ix then aArr else bArr) ⋆
          array (t := i32) s'.ix2 (if aPtr = s.ix then bArr else aArr) ⋆ R) m := by
        rw [rMem_unfold, rsMem_unfold]
        dsimp only [s']
        rcases hptrs with ⟨ha, hb, hal, hbl⟩ | ⟨ha, hb, hal, hbl⟩
        · simp only [ha, ↓reduceIte]; dsimp only [Rcmb, Rro] at hm
          rw [ha, hb, rsMem_unfold] at hm; rw [hrm2C_len]; framecalc using hm
        · have hne : s.ix2 ≠ s.ix := by
            have ha_pos : 0 < aArr.length := by omega
            have hb_pos : 0 < bArr.length := by omega
            have hsep : (array (t := i32) s.ix2 aArr ⋆ array (t := i32) s.ix bArr ⋆
                (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆
                array (t := i32) s'.rule_n ruleN ⋆ array (t := i8) s'.flipped flippedArr ⋆
                rsMem s' rsM rsL rsH rsPool ⋆ array (t := i32) s.rm rm ⋆
                array64 s.rl rl ⋆ array64 s.rh rh ⋆ array (t := i32) s.rm2 rm2C ⋆
                array64 s.rl2 rl2C ⋆ array64 s.rh2 rh2C ⋆ array (t := i32) s.rpool rpool ⋆
                u32PadTail s.rm rm.length ⋆ u32PadTail s.rm2 rm2.length ⋆
                u32PadTail s.rpool rpool.length ⋆ R)) m := by
              rw [rsMem_unfold]; dsimp only [s']
              dsimp only [Rcmb, Rro] at hm; rw [ha, hb, rsMem_unfold] at hm
              framecalc using hm
            exact array32_sep_ne ha_pos hb_pos hsep
          simp only [ha, hne, ↓reduceIte]; dsimp only [Rcmb, Rro] at hm
          rw [ha, hb, rsMem_unfold] at hm; rw [hrm2C_len]; framecalc using hm
      refine hQ k2 s' rm2C rl2C rh2C m rfl (by omega) hrm2C_len hrl2C_len hrh2C_len
        (fun σ hσ => ?_) (fun r hr => ?_) (fun r hr => ?_) hw_done (fun r hr x hx => ?_) hm_ret
      · refine ⟨by omega, by omega, by omega, fun r hr => ?_, ?_⟩
        · obtain ⟨idx, hidx, heq⟩ := hpref r hr; rw [heq]; exact (hSl idx hidx).1
        · rw [hcur_eq σ hσ]; exact (hEval σ hσ).symm
      · obtain ⟨idx, hidx, heq⟩ := hpref r hr; rw [heq]; exact hSl idx hidx
      · obtain ⟨idx, hidx, heq⟩ := hpref r hr; rw [heq]; exact hSorted idx hidx
      · obtain ⟨idx, hidx, heq⟩ := hpref r hr; rw [heq] at hx; exact hSyms idx hidx x hx
  · intro JI hJI
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hJI n.toNat (0#32, 0#32, ⟨⟩) m ⟨rm2, rl2, rh2, rfl, rfl, rfl, hrm2_len, hrl2_len,
          hrh2_len, Nat.zero_le _, Nat.zero_le _, rfl, fun _ hp => by simp at hp, ?_, ?_, hm0⟩
        · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, monoTotalWords_zero,
            Nat.zero_add]
          rw [tailRWords_init_perm hPerm]; exact le_refl _
        · intro σ _
          have h1 : polyEvalIdxOf s.modW σ rpool rm rl rh aArr 0 n.toNat =
              ((List.range n.toNat).map (fun k => (aArr.getD k 0#32).toNat)).foldl
                (fun acc idx => acc + termEval s.modW σ rpool rm rl rh idx) 0#(s.modW) := by
            simp [polyEvalIdxOf, List.foldl_map]
          have h2 : polyEval s.modW σ rpool rm rl rh n.toNat =
              (List.range n.toNat).foldl
                (fun acc idx => acc + termEval s.modW σ rpool rm rl rh idx) 0#(s.modW) := by
            simp [polyEval, polyEvalRange]
          simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.sub_zero, polyEval_zero, BitVec.zero_add]
          rw [h1, h2]; exact foldl_add_perm _ hPerm

end LeanQbe.T.Examples.Arisca.Proofs.Poly
