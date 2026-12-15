/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Nmod
public import LeanQbe.T.Examples.Flint.Src.NmodVec
public import LeanQbe.T.Examples.Flint.Spec.Nmod
public import LeanQbe.T.Examples.Flint.Proofs.UlongExtras
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for FLINT `nmod` & `nmod_vec` (`Flint/Proofs/Nmod.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for all `7` functions in `Flint.Src.Nmod` and `7` vector kernels in `Flint.Src.NmodVec`:
* `nmod_init_wp`, `nmod_add_wp`, `nmod_sub_wp`, `nmod_neg_wp`, `nmod_mul_wp`, `nmod_pow_ui_wp`,
  `nmod_inv_checked_wp`
* `nmod_vec_add_wp`, `nmod_vec_sub_wp`, `nmod_vec_neg_wp`, `nmod_vec_scalar_mul_nmod_wp`,
  `nmod_vec_scalar_mul_nmod_shoup_wp`, `nmod_vec_dot_wp`, `flint_vec_lt_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Nmod
open LeanQbe.T.Examples.Flint.Src.NmodVec
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

/-! ## Private Array, List, & Address Helpers -/

private theorem ptr_add_mul8_fl (p i : BitVec 64) :
    p + i * 8 = p + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem nmodCtx_unpack {modPtr n : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (NmodCtxAt modPtr n ⋆ R) m) :
    ∃ ninv norm : BitVec 64, NmodParamsOk n ninv norm ∧
      (array64 modPtr [n, ninv, norm] ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨ninv, norm, hP, hm1⟩, hm2⟩ := sep_iff.mp h
  exact ⟨ninv, norm, hP, sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩⟩

private theorem array64_load_0 {p : BitVec 64} {n ninv norm : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [n, ninv, norm] ⋆ R) m) :
    loadVal m i64 p = some n := by
  have h := loadVal_array64 (a := p) (xs := [n, ninv, norm]) (i := 0) (by simp) hm
  simpa using h

private theorem array64_load_1 {p : BitVec 64} {n ninv norm : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [n, ninv, norm] ⋆ R) m) :
    loadVal m i64 (p + 8#64) = some ninv :=
  loadVal_array64 (a := p) (xs := [n, ninv, norm]) (i := 1) (by simp) hm

private theorem array64_load_2 {p : BitVec 64} {n ninv norm : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (array64 p [n, ninv, norm] ⋆ R) m) :
    loadVal m i64 (p + 16#64) = some norm :=
  loadVal_array64 (a := p) (xs := [n, ninv, norm]) (i := 2) (by simp) hm

private theorem list_len3_set012 {xs : List (BitVec 64)} (h : xs.length = 3)
    (v0 v1 v2 : BitVec 64) :
    ((xs.set 0 v0).set 1 v1).set 2 v2 = [v0, v1, v2] := by
  cases xs with
  | nil => simp at h
  | cons _ r1 => cases r1 with
    | nil => simp at h
    | cons _ r2 => cases r2 with
      | nil => simp at h
      | cons _ r3 => cases r3 with
        | nil => rfl
        | cons _ _ => simp at h

private theorem list_set_append_step {α : Type} {xs ys : List α} {v : α}
    (h1 : xs.length < ys.length) :
    (xs ++ ys.drop xs.length).set xs.length v = (xs ++ [v]) ++ ys.drop (xs.length + 1) := by
  have hd : ys.drop xs.length = ys[xs.length]'h1 :: ys.drop (xs.length + 1) :=
    List.drop_eq_getElem_cons h1
  rw [List.set_append, ite_eq_right (fun h => absurd h (Nat.lt_irrefl _)), Nat.sub_self, hd,
    List.set_cons_zero, List.append_assoc, List.singleton_append]

private theorem nmodVecAddRef_append_one (n : Nat) (xs ys : List Nat) (a b : Nat)
    (hlen : xs.length = ys.length) :
    nmodVecAddRef n (xs ++ [a]) (ys ++ [b]) = nmodVecAddRef n xs ys ++ [(a + b) % n] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yt =>
      simp only [List.cons_append, nmodVecAddRef, ih yt (by simpa using hlen)]

private theorem nmodVecSubRef_append_one (n : Nat) (xs ys : List Nat) (a b : Nat)
    (hlen : xs.length = ys.length) :
    nmodVecSubRef n (xs ++ [a]) (ys ++ [b]) = nmodVecSubRef n xs ys ++ [(a + n - b) % n] := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yt =>
      simp only [List.cons_append, nmodVecSubRef, ih yt (by simpa using hlen)]

private theorem nmodVecNegRef_append_one (n : Nat) (xs : List Nat) (a : Nat) :
    nmodVecNegRef n (xs ++ [a]) = nmodVecNegRef n xs ++ [nmodNegRef a n] := by
  induction xs with
  | nil => rfl
  | cons x xt ih => simp only [List.cons_append, nmodVecNegRef, ih]

private theorem nmodVecScalarMulRef_append_one (n c : Nat) (xs : List Nat) (a : Nat) :
    nmodVecScalarMulRef n c (xs ++ [a]) = nmodVecScalarMulRef n c xs ++ [(a * c) % n] := by
  induction xs with
  | nil => rfl
  | cons x xt ih => simp only [List.cons_append, nmodVecScalarMulRef, ih]

private theorem rawVecDot_append_one (xs ys : List Nat) (a b : Nat) (hlen : xs.length = ys.length) :
    rawVecDot (xs ++ [a]) (ys ++ [b]) = rawVecDot xs ys + a * b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [rawVecDot]
    | cons _ _ => simp at hlen
  | cons x xt ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yt =>
      simp only [List.cons_append, rawVecDot, ih yt (by simpa using hlen), Nat.add_assoc]

private theorem wordsToNat_take_succ {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    wordsToNat (xs.take (i + 1)) = wordsToNat (xs.take i) ++ [(xs[i]'hi).toNat] := by
  unfold wordsToNat
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]

public theorem nmodVecAddRef_length (n : Nat) (xs ys : List Nat) (h : xs.length = ys.length) :
    (nmodVecAddRef n xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [nmodVecAddRef] at h ⊢
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt => simp [nmodVecAddRef, ih yt (by simpa using h)]

private theorem nmodVecSubRef_length (n : Nat) (xs ys : List Nat) (h : xs.length = ys.length) :
    (nmodVecSubRef n xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [nmodVecSubRef] at h ⊢
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt => simp [nmodVecSubRef, ih yt (by simpa using h)]

private theorem nmodVecNegRef_length (n : Nat) (xs : List Nat) :
    (nmodVecNegRef n xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xt ih => simp [nmodVecNegRef, ih]

public theorem nmodVecScalarMulRef_length (n c : Nat) (xs : List Nat) :
    (nmodVecScalarMulRef n c xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xt ih => simp [nmodVecScalarMulRef, ih]

private theorem bv64_shl_mod64_n {x k : BitVec 64} (hk : k.toNat < 64) :
    x <<< (k.toNat % 64) = x <<< k := by
  rw [Nat.mod_eq_of_lt hk]; rfl

private theorem bv64_add1_lt {i len : BitVec 64} (h : i.toNat < len.toNat) :
    (i + 1#64).toNat = i.toNat + 1 := by
  have hl := len.isLt
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem mem_take_of_lt {α : Type} {xs : List α} {i len : Nat}
    (hi : i < len) (hle : len ≤ xs.length) :
    xs[i]'(by omega) ∈ xs.take len := by
  have hiT : i < (xs.take len).length := by simp [List.length_take]; omega
  have heq : (xs.take len)[i]'hiT = xs[i]'(by omega) := List.getElem_take
  rw [← heq]; exact List.getElem_mem hiT

private theorem rawVecDot_le_bound (xs ys : List Nat) (h : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < 2 ^ 64) (hy : ∀ y ∈ ys, y < 2 ^ 64) :
    rawVecDot xs ys ≤ xs.length * (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
  induction xs generalizing ys with
  | nil => simp [rawVecDot]
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [rawVecDot, List.length_cons]
      have hx0 : x ≤ 2 ^ 64 - 1 := by have := hx x List.mem_cons_self; omega
      have hy0 : y ≤ 2 ^ 64 - 1 := by have := hy y List.mem_cons_self; omega
      have hxy : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul hx0 hy0
      have hrec := ih yt (by simpa using h) (fun a ha => hx a (.tail _ ha))
        (fun b hb => hy b (.tail _ hb))
      have hmul : (xt.length + 1) * (2 ^ 64 - 1) * (2 ^ 64 - 1) =
          xt.length * (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      omega

private theorem rawVecDot_lt_pow192 {xs ys : List (BitVec 64)} {i : Nat}
    (hi : i ≤ xs.length) (h2 : i ≤ ys.length) (hi64 : i < 2 ^ 64) :
    rawVecDot (wordsToNat (xs.take i)) (wordsToNat (ys.take i)) < 2 ^ 192 := by
  have hl1 : (wordsToNat (xs.take i)).length = i := by
    simp [wordsToNat, List.length_take]; omega
  have hl2 : (wordsToNat (ys.take i)).length = i := by
    simp [wordsToNat, List.length_take]; omega
  have hb := rawVecDot_le_bound (wordsToNat (xs.take i)) (wordsToNat (ys.take i)) (by omega)
    (fun x hx => by
      simp only [wordsToNat, List.mem_map] at hx
      rcases hx with ⟨w, _, rfl⟩; exact w.isLt)
    (fun y hy => by
      simp only [wordsToNat, List.mem_map] at hy
      rcases hy with ⟨w, _, rfl⟩; exact w.isLt)
  rw [hl1] at hb
  have h1 : i * (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by
    have ha : i * (2 ^ 64 - 1) ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul_right _ (by omega)
    have hlt1 : (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have hlt2 : i * (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := Nat.lt_of_le_of_lt ha hlt1
    exact Nat.mul_lt_mul_of_lt_of_lt hlt2 (by omega)
  have hpow : 2 ^ 64 * 2 ^ 64 * 2 ^ 64 = 2 ^ 192 := by rw [← Nat.pow_add, ← Nat.pow_add]
  omega

/-! ## 1. `src/nmod/` WP Proofs (`7` Functions) -/

public section

theorem nmod_init_wp (Γ : Env)
    (hInv : Γ.Has "n_preinvert_limb_prenorm" nPreinvertLimbPrenormSpec) :
    ∀ xs m Q X, nmodInitSpec xs m Q X → Func.wp Γ nmod_init.body xs m Q X := by
  rintro ⟨modPtr, n, ⟨⟩⟩ m Q X ⟨old, R, hnPos, holdLen, hm, hQ⟩
  have hc := clz64_eq_nmodNorm hnPos
  have hdEq : (n <<< n.clz).toNat = n.toNat * 2 ^ n.clz.toNat := bv64_shl_toNat hc.2.2.2
  dsimp only [Func.wp, nmod_init, nmod_init_body]
  fsteps_straight
  have hst0 := store_array64 (a := modPtr) (xs := old) (i := 0) (v := n) (by omega) hm
  refine wp_st (by simpa using hst0.1) ?_; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  rw [bv64_shl_mod64_n hc.2.1]
  refine hInv _ _ _ X ⟨by rw [hdEq]; exact hc.2.2.1, ?_⟩
  dsimp only; fsteps_straight
  have hmb := mollerInv_bounds hc.2.2.1 hc.2.2.2
  let ninv := BitVec.ofNat 64 (mollerInv (n <<< n.clz).toNat)
  have hst0m : (array64 modPtr (old.set 0 n) ⋆ R) (storeMem m i64 modPtr n) := by
    have h := hst0.2; rwa [show modPtr + BitVec.ofNat 64 (8 * 0) = modPtr by simp] at h
  have hst1 := store_array64 (a := modPtr) (xs := old.set 0 n) (i := 1) (v := ninv)
    (by simp [holdLen]) hst0m
  have hst1o : storeOk (storeMem m i64 modPtr n) i64 (modPtr + 8#64) := hst1.1
  have hst1m : (array64 modPtr ((old.set 0 n).set 1 ninv) ⋆ R)
      (storeMem (storeMem m i64 modPtr n) i64 (modPtr + 8#64) ninv) := hst1.2
  refine wp_st hst1o ?_; fsteps_straight
  have hst2 := store_array64 (a := modPtr) (xs := (old.set 0 n).set 1 ninv) (i := 2) (v := n.clz)
    (by simp [holdLen]) hst1m
  refine wp_st hst2.1 ?_; fsteps_straight
  have hlist : ((old.set 0 n).set 1 ninv).set 2 n.clz = [n, ninv, n.clz] :=
    list_len3_set012 holdLen n ninv n.clz
  have hinvEq : ninv.toNat = mollerInv (n.toNat * 2 ^ nmodNorm n.toNat) := by
    dsimp only [ninv]
    rw [hdEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmb.1, hc.1]
  have hP := nmodParamsOk_of_clz hnPos hinvEq
  have hmFinal : (NmodCtxAt modPtr n ⋆ R)
      (storeMem (storeMem (storeMem m i64 modPtr n) i64 (modPtr + 8#64) ninv) i64
        (modPtr + 16#64) n.clz) := by
    have hm2 := hst2.2; rw [hlist] at hm2
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm2
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨ninv, n.clz, hP, h1⟩, h2⟩
  exact hQ _ hmFinal

theorem nmod_add_wp (Γ : Env) :
    ∀ xs m Q X, nmodAddSpec xs m Q X → Func.wp Γ nmod_add.body xs m Q X := by
  rintro ⟨a, b, modPtr, ⟨⟩⟩ m Q X ⟨n, R, ha, hb, hm, hQ⟩
  obtain ⟨ninv, norm, _, hmArr⟩ := nmodCtx_unpack hm
  dsimp only [Func.wp, nmod_add, nmod_add_body]
  refine wp_ld (array64_load_0 hmArr) ?_; fsteps_straight
  refine wp_join_group (fun st m' =>
    m = m' ∧ st.1 = BitVec.ofNat 64 (nmodAddRef a.toNat b.toNat n.toNat)) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
    dsimp only [Blocks.get_here] at hr ⊢; fsteps_straight; rwa [hr]
  · intro J hJ
    have hAdd := nmod_add_bv64 ha hb
    fguard => hge hlt
    · have hle : n - b ≤ a := BitVec.le_def.mpr hge
      simp only [hle, ↓reduceIte] at hAdd; fsteps_straight; exact hJ _ m ⟨rfl, hAdd⟩
    · have hnle : ¬ n - b ≤ a := fun h => by have := BitVec.le_def.mp h; omega
      simp only [hnle, ↓reduceIte] at hAdd; fsteps_straight; exact hJ _ m ⟨rfl, hAdd⟩

theorem nmod_sub_wp (Γ : Env) :
    ∀ xs m Q X, nmodSubSpec xs m Q X → Func.wp Γ nmod_sub.body xs m Q X := by
  rintro ⟨a, b, modPtr, ⟨⟩⟩ m Q X ⟨n, R, ha, hb, hm, hQ⟩
  obtain ⟨ninv, norm, _, hmArr⟩ := nmodCtx_unpack hm
  dsimp only [Func.wp, nmod_sub, nmod_sub_body]
  refine wp_ld (array64_load_0 hmArr) ?_; fsteps_straight
  refine wp_join_group (fun st m' =>
    m = m' ∧ st.1 = BitVec.ofNat 64 (nmodSubRef a.toNat b.toNat n.toNat)) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
    dsimp only [Blocks.get_here] at hr ⊢; fsteps_straight; rwa [hr]
  · intro J hJ
    have hSub := nmod_sub_bv64 ha hb
    fguard => hge hlt
    · have hle : b ≤ a := BitVec.le_def.mpr hge
      simp only [hle, ↓reduceIte] at hSub; fsteps_straight; exact hJ _ m ⟨rfl, hSub⟩
    · have hnle : ¬ b ≤ a := fun h => by have := BitVec.le_def.mp h; omega
      simp only [hnle, ↓reduceIte] at hSub; fsteps_straight; exact hJ _ m ⟨rfl, hSub⟩

theorem nmod_neg_wp (Γ : Env) :
    ∀ xs m Q X, nmodNegSpec xs m Q X → Func.wp Γ nmod_neg.body xs m Q X := by
  rintro ⟨a, modPtr, ⟨⟩⟩ m Q X ⟨n, R, ha, hm, hQ⟩
  obtain ⟨ninv, norm, _, hmArr⟩ := nmodCtx_unpack hm
  dsimp only [Func.wp, nmod_neg, nmod_neg_body]
  refine wp_join_group (fun st m' =>
    m = m' ∧ st.1 = BitVec.ofNat 64 (nmodNegRef a.toNat n.toNat)) ?_ ?_
  · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
    dsimp only [Blocks.get_here] at hr ⊢; fsteps_straight; rwa [hr]
  · intro J hJ
    have hNeg := nmod_neg_bv64 ha
    fguard => hz hnz
    · subst hz; simp only [↓reduceIte] at hNeg; fsteps_straight; exact hJ _ m ⟨rfl, hNeg⟩
    · refine wp_ld (array64_load_0 hmArr) ?_; fsteps_straight
      simp only [hnz, ↓reduceIte] at hNeg; exact hJ _ m ⟨rfl, hNeg⟩

theorem nmod_mul_wp (Γ : Env)
    (hMul : Γ.Has "n_mulmod2_preinv_norm" nMulmod2PreinvNormSpec) :
    ∀ xs m Q X, nmodMulSpec xs m Q X → Func.wp Γ nmod_mul.body xs m Q X := by
  rintro ⟨a, b, modPtr, ⟨⟩⟩ m Q X ⟨n, R, ha, hb, hm, hQ⟩
  obtain ⟨ninv, norm, hP, hmArr⟩ := nmodCtx_unpack hm
  dsimp only [Func.wp, nmod_mul, nmod_mul_body]
  refine wp_ld (array64_load_0 hmArr) ?_; fsteps_straight
  refine wp_ld (array64_load_1 hmArr) ?_; fsteps_straight
  refine wp_ld (array64_load_2 hmArr) ?_; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hMul _ m _ X ⟨hP, ha, hb, ?_⟩
  dsimp only; fsteps_straight; exact hQ

theorem nmod_pow_ui_wp (Γ : Env)
    (hPow : Γ.Has "n_powmod2_ui_preinv_norm" nPowmod2UiPreinvNormSpec) :
    ∀ xs m Q X, nmodPowUiSpec xs m Q X → Func.wp Γ nmod_pow_ui.body xs m Q X := by
  rintro ⟨a, exp, modPtr, ⟨⟩⟩ m Q X ⟨n, R, ha, hm, hQ⟩
  obtain ⟨ninv, norm, hP, hmArr⟩ := nmodCtx_unpack hm
  dsimp only [Func.wp, nmod_pow_ui, nmod_pow_ui_body]
  refine wp_ld (array64_load_0 hmArr) ?_; fsteps_straight
  refine wp_ld (array64_load_1 hmArr) ?_; fsteps_straight
  refine wp_ld (array64_load_2 hmArr) ?_; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hPow _ m _ X ⟨hP, ha, ?_⟩
  dsimp only; fsteps_straight; exact hQ

theorem nmod_inv_checked_wp (Γ : Env)
    (hGcd : Γ.Has "n_gcdinv" nGcdinvSpec) :
    ∀ xs m Q X, nmodInvCheckedSpec xs m Q X → Func.wp Γ nmod_inv_checked.body xs m Q X := by
  rintro ⟨invPtr, a, modPtr, ⟨⟩⟩ m Q X ⟨oldInv, n, R, ha, hm, hQ⟩
  obtain ⟨ninv, norm, hP, hmLoad⟩ := nmodCtx_unpack (m := m)
    (R := cell (t := i64) invPtr oldInv ⋆ R) (fperm% hm)
  dsimp only [Func.wp, nmod_inv_checked, nmod_inv_checked_body]
  refine wp_ld (array64_load_0 hmLoad) ?_; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hGcd _ m _ X ⟨oldInv, NmodCtxAt modPtr n ⋆ R, hP.1, ha, fperm% hm, ?_⟩
  intro s m' hsLt hsBez hm'
  dsimp only
  have hgcdLt : Nat.gcd a.toNat n.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.gcd_le_right a.toNat hP.1) n.isLt
  fguard => hne1 heq1
  · have hgcdNe1 : Nat.gcd a.toNat n.toNat ≠ 1 := fun h1 => hne1 (by rw [h1])
    obtain ⟨hok, hm''⟩ := store_cell 0#64 (by decide) hm'
    refine wp_st_imm hok ?_; fsteps_straight
    exact hQ 0#64 0#64 _ (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun h => absurd h hgcdNe1⟩
      (fun h => absurd h (by decide)) (fun _ => rfl) (fperm% hm'')
  · have hgcdEq1 : Nat.gcd a.toNat n.toNat = 1 := by
      have h1 := congrArg BitVec.toNat heq1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgcdLt] at h1
    rw [hgcdEq1] at hsBez; fsteps_straight
    exact hQ 1#64 s m' (Or.inr rfl) ⟨fun _ => hgcdEq1, fun _ => rfl⟩
      (fun _ => ⟨hsLt, hsBez⟩) (fun h => absurd h (by decide)) (fperm% hm')

/-! ## 2. `src/nmod_vec/` WP Proofs (`7` Functions) -/

theorem nmod_vec_add_wp (Γ : Env) :
    ∀ xs m Q X, nmodVecAddSpec xs m Q X → Func.wp Γ _nmod_vec_add.body xs m Q X := by
  rintro ⟨resPtr, v1Ptr, v2Ptr, len, modPtr, ⟨⟩⟩ m Q X
    ⟨dst, v1, v2, n, R, hlenD, hlen1, hlen2, hv1Lt, hv2Lt, hm, hQ⟩
  obtain ⟨ninv, norm, _, hmLoad⟩ := nmodCtx_unpack (m := m)
    (R := array64 resPtr dst ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ R) (fperm% hm)
  dsimp only [Func.wp, _nmod_vec_add, _nmod_vec_add_body]
  refine wp_ld (array64_load_0 hmLoad) ?_; fsteps_straight
  refine wp_loop_group (fun k st ml =>
    let i := st.1
    i.toNat ≤ len.toNat ∧ k = len.toNat - i.toNat ∧
    let cur := natToWords (nmodVecAddRef n.toNat (wordsToNat (v1.take i.toNat))
      (wordsToNat (v2.take i.toNat))) ++ dst.drop i.toNat
    (array64 resPtr cur ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆
      NmodCtxAt modPtr n ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨i, ⟨⟩⟩ ml hBack ⟨hiLe, rfl, hml⟩
    dsimp only [Blocks.get_here] at hiLe hml ⊢
    fguard => hiLt hge
    · have hi1 : i.toNat < v1.length := by omega
      have hi2 : i.toNat < v2.length := by omega
      have hLd1 : loadVal ml i64 (v1Ptr + i * 8) = some (v1[i.toNat]'hi1) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hi1 (fperm% hml)
      have hLd2 : loadVal ml i64 (v2Ptr + i * 8) = some (v2[i.toNat]'hi2) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hi2 (fperm% hml)
      fsteps_straight; refine wp_ld hLd1 ?_; fsteps_straight; refine wp_ld hLd2 ?_; fsteps_straight
      have haLt : (v1[i.toNat]'hi1).toNat < n.toNat := hv1Lt _ (mem_take_of_lt hiLt hlen1)
      have hbLt : (v2[i.toNat]'hi2).toNat < n.toNat := hv2Lt _ (mem_take_of_lt hiLt hlen2)
      let resVal := BitVec.ofNat 64 (((v1[i.toNat]'hi1).toNat + (v2[i.toNat]'hi2).toNat) % n.toNat)
      refine wp_join_group (fun st m' => ml = m' ∧ st.1 = resVal) ?_ ?_
      · rintro _ ⟨rv, ⟨⟩⟩ m' ⟨rfl, hrv⟩
        dsimp only [Blocks.get_here] at hrv ⊢
        fsteps_straight
        let pfx := natToWords (nmodVecAddRef n.toNat (wordsToNat (v1.take i.toNat))
          (wordsToNat (v2.take i.toNat)))
        have hpfxLen : pfx.length = i.toNat := by
          dsimp only [pfx, natToWords]
          rw [List.length_map, nmodVecAddRef_length _ _ _ (by
            simp [wordsToNat, List.length_take]; omega)]
          simp [wordsToNat, List.length_take]; omega
        have hcurLen : (pfx ++ dst.drop i.toNat).length = dst.length := by
          rw [List.length_append, hpfxLen, List.length_drop]; omega
        have hst := store_array64 (m := ml) (a := resPtr) (xs := pfx ++ dst.drop i.toNat)
          (i := i.toNat) (v := rv)
          (R := array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ NmodCtxAt modPtr n ⋆ R)
          (by omega) (fperm% hml)
        rw [← ptr_add_mul8_fl] at hst
        refine wp_st hst.1 ?_; fsteps_straight
        have hsetEq : (pfx ++ dst.drop i.toNat).set i.toNat rv =
            natToWords (nmodVecAddRef n.toNat (wordsToNat (v1.take (i.toNat + 1)))
              (wordsToNat (v2.take (i.toNat + 1)))) ++ dst.drop (i.toNat + 1) := by
          have h1 := list_set_append_step (xs := pfx) (ys := dst) (v := rv) (by omega)
          rw [hpfxLen] at h1
          rw [h1, hrv, wordsToNat_take_succ hi1, wordsToNat_take_succ hi2,
            nmodVecAddRef_append_one _ _ _ _ _ (by simp [wordsToNat, List.length_take]; omega)]
          dsimp only [pfx, natToWords, resVal]
          rw [List.map_append, List.map_singleton]
        have hi1To : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt hiLt
        refine hBack (len.toNat - (i + 1#64).toNat) (i + 1#64, ()) _
          (by dsimp only; omega) ⟨by dsimp only; omega, rfl, ?_⟩
        dsimp only; rw [hi1To, ← hsetEq]; have hm' := hst.2; fperm hm'
      · intro Jr hJr
        have hAdd := nmod_add_bv64 haLt hbLt
        fguard => hge' hlt'
        · have hle : n - v2[i.toNat]'hi2 ≤ v1[i.toNat]'hi1 := BitVec.le_def.mpr hge'
          simp only [hle, ↓reduceIte] at hAdd; fsteps_straight; exact hJr _ ml ⟨rfl, hAdd⟩
        · have hnle : ¬ n - v2[i.toNat]'hi2 ≤ v1[i.toNat]'hi1 := fun h => by
            have := BitVec.le_def.mp h; omega
          simp only [hnle, ↓reduceIte] at hAdd; fsteps_straight; exact hJr _ ml ⟨rfl, hAdd⟩
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq] at hml; fsteps_straight; exact hQ ml hml
  · intro J hJ; fsteps_straight
    refine hJ len.toNat (0#64, ()) m ⟨by simp, by simp, ?_⟩
    simpa [wordsToNat, nmodVecAddRef, natToWords] using hm

theorem nmod_vec_sub_wp (Γ : Env) :
    ∀ xs m Q X, nmodVecSubSpec xs m Q X → Func.wp Γ _nmod_vec_sub.body xs m Q X := by
  rintro ⟨resPtr, v1Ptr, v2Ptr, len, modPtr, ⟨⟩⟩ m Q X
    ⟨dst, v1, v2, n, R, hlenD, hlen1, hlen2, hv1Lt, hv2Lt, hm, hQ⟩
  obtain ⟨ninv, norm, _, hmLoad⟩ := nmodCtx_unpack (m := m)
    (R := array64 resPtr dst ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ R) (fperm% hm)
  dsimp only [Func.wp, _nmod_vec_sub, _nmod_vec_sub_body]
  refine wp_ld (array64_load_0 hmLoad) ?_; fsteps_straight
  refine wp_loop_group (fun k st ml =>
    let i := st.1
    i.toNat ≤ len.toNat ∧ k = len.toNat - i.toNat ∧
    let cur := natToWords (nmodVecSubRef n.toNat (wordsToNat (v1.take i.toNat))
      (wordsToNat (v2.take i.toNat))) ++ dst.drop i.toNat
    (array64 resPtr cur ⋆ array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆
      NmodCtxAt modPtr n ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨i, ⟨⟩⟩ ml hBack ⟨hiLe, rfl, hml⟩
    dsimp only [Blocks.get_here] at hiLe hml ⊢
    fguard => hiLt hge
    · have hi1 : i.toNat < v1.length := by omega
      have hi2 : i.toNat < v2.length := by omega
      have hLd1 : loadVal ml i64 (v1Ptr + i * 8) = some (v1[i.toNat]'hi1) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hi1 (fperm% hml)
      have hLd2 : loadVal ml i64 (v2Ptr + i * 8) = some (v2[i.toNat]'hi2) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hi2 (fperm% hml)
      fsteps_straight; refine wp_ld hLd1 ?_; fsteps_straight; refine wp_ld hLd2 ?_; fsteps_straight
      have haLt : (v1[i.toNat]'hi1).toNat < n.toNat := hv1Lt _ (mem_take_of_lt hiLt hlen1)
      have hbLt : (v2[i.toNat]'hi2).toNat < n.toNat := hv2Lt _ (mem_take_of_lt hiLt hlen2)
      let resVal := BitVec.ofNat 64
        (((v1[i.toNat]'hi1).toNat + n.toNat - (v2[i.toNat]'hi2).toNat) % n.toNat)
      refine wp_join_group (fun st m' => ml = m' ∧ st.1 = resVal) ?_ ?_
      · rintro _ ⟨rv, ⟨⟩⟩ m' ⟨rfl, hrv⟩
        dsimp only [Blocks.get_here] at hrv ⊢
        fsteps_straight
        let pfx := natToWords (nmodVecSubRef n.toNat (wordsToNat (v1.take i.toNat))
          (wordsToNat (v2.take i.toNat)))
        have hpfxLen : pfx.length = i.toNat := by
          dsimp only [pfx, natToWords]
          rw [List.length_map, nmodVecSubRef_length _ _ _ (by
            simp [wordsToNat, List.length_take]; omega)]
          simp [wordsToNat, List.length_take]; omega
        have hcurLen : (pfx ++ dst.drop i.toNat).length = dst.length := by
          rw [List.length_append, hpfxLen, List.length_drop]; omega
        have hst := store_array64 (m := ml) (a := resPtr) (xs := pfx ++ dst.drop i.toNat)
          (i := i.toNat) (v := rv)
          (R := array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ NmodCtxAt modPtr n ⋆ R)
          (by omega) (fperm% hml)
        rw [← ptr_add_mul8_fl] at hst
        refine wp_st hst.1 ?_; fsteps_straight
        have hsetEq : (pfx ++ dst.drop i.toNat).set i.toNat rv =
            natToWords (nmodVecSubRef n.toNat (wordsToNat (v1.take (i.toNat + 1)))
              (wordsToNat (v2.take (i.toNat + 1)))) ++ dst.drop (i.toNat + 1) := by
          have h1 := list_set_append_step (xs := pfx) (ys := dst) (v := rv) (by omega)
          rw [hpfxLen] at h1
          rw [h1, hrv, wordsToNat_take_succ hi1, wordsToNat_take_succ hi2,
            nmodVecSubRef_append_one _ _ _ _ _ (by simp [wordsToNat, List.length_take]; omega)]
          dsimp only [pfx, natToWords, resVal]
          rw [List.map_append, List.map_singleton]
        have hi1To : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt hiLt
        refine hBack (len.toNat - (i + 1#64).toNat) (i + 1#64, ()) _
          (by dsimp only; omega) ⟨by dsimp only; omega, rfl, ?_⟩
        dsimp only; rw [hi1To, ← hsetEq]; have hm' := hst.2; fperm hm'
      · intro Jr hJr
        have hSub := nmod_sub_bv64 haLt hbLt
        fguard => hge' hlt'
        · have hle : v2[i.toNat]'hi2 ≤ v1[i.toNat]'hi1 := BitVec.le_def.mpr hge'
          simp only [hle, ↓reduceIte] at hSub; fsteps_straight; exact hJr _ ml ⟨rfl, hSub⟩
        · have hnle : ¬ v2[i.toNat]'hi2 ≤ v1[i.toNat]'hi1 := fun h => by
            have := BitVec.le_def.mp h; omega
          simp only [hnle, ↓reduceIte] at hSub; fsteps_straight; exact hJr _ ml ⟨rfl, hSub⟩
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq] at hml; fsteps_straight; exact hQ ml hml
  · intro J hJ; fsteps_straight
    refine hJ len.toNat (0#64, ()) m ⟨by simp, by simp, ?_⟩
    simpa [wordsToNat, nmodVecSubRef, natToWords] using hm

theorem nmod_vec_neg_wp (Γ : Env) :
    ∀ xs m Q X, nmodVecNegSpec xs m Q X → Func.wp Γ _nmod_vec_neg.body xs m Q X := by
  rintro ⟨resPtr, vPtr, len, modPtr, ⟨⟩⟩ m Q X ⟨dst, v, n, R, hlenD, hlenV, hvLt, hm, hQ⟩
  obtain ⟨ninv, norm, _, hmLoad⟩ := nmodCtx_unpack (m := m)
    (R := array64 resPtr dst ⋆ array64 vPtr v ⋆ R) (fperm% hm)
  dsimp only [Func.wp, _nmod_vec_neg, _nmod_vec_neg_body]
  refine wp_ld (array64_load_0 hmLoad) ?_; fsteps_straight
  refine wp_loop_group (fun k st ml =>
    let i := st.1
    i.toNat ≤ len.toNat ∧ k = len.toNat - i.toNat ∧
    let cur := natToWords (nmodVecNegRef n.toNat (wordsToNat (v.take i.toNat))) ++ dst.drop i.toNat
    (array64 resPtr cur ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨i, ⟨⟩⟩ ml hBack ⟨hiLe, rfl, hml⟩
    dsimp only [Blocks.get_here] at hiLe hml ⊢
    fguard => hiLt hge
    · have hiV : i.toNat < v.length := by omega
      have hLd : loadVal ml i64 (vPtr + i * 8) = some (v[i.toNat]'hiV) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hiV (fperm% hml)
      fsteps_straight; refine wp_ld hLd ?_; fsteps_straight
      have haLt : (v[i.toNat]'hiV).toNat < n.toNat := hvLt _ (mem_take_of_lt hiLt hlenV)
      let resVal := BitVec.ofNat 64 (nmodNegRef (v[i.toNat]'hiV).toNat n.toNat)
      refine wp_join_group (fun st m' => ml = m' ∧ st.1 = resVal) ?_ ?_
      · rintro _ ⟨rv, ⟨⟩⟩ m' ⟨rfl, hrv⟩
        dsimp only [Blocks.get_here] at hrv ⊢
        fsteps_straight
        let pfx := natToWords (nmodVecNegRef n.toNat (wordsToNat (v.take i.toNat)))
        have hpfxLen : pfx.length = i.toNat := by
          dsimp only [pfx, natToWords]
          rw [List.length_map, nmodVecNegRef_length]; simp [wordsToNat, List.length_take]; omega
        have hcurLen : (pfx ++ dst.drop i.toNat).length = dst.length := by
          rw [List.length_append, hpfxLen, List.length_drop]; omega
        have hst := store_array64 (m := ml) (a := resPtr) (xs := pfx ++ dst.drop i.toNat)
          (i := i.toNat) (v := rv) (R := array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R)
          (by omega) (fperm% hml)
        rw [← ptr_add_mul8_fl] at hst
        refine wp_st hst.1 ?_; fsteps_straight
        have hsetEq : (pfx ++ dst.drop i.toNat).set i.toNat rv =
            natToWords (nmodVecNegRef n.toNat (wordsToNat (v.take (i.toNat + 1)))) ++
              dst.drop (i.toNat + 1) := by
          have h1 := list_set_append_step (xs := pfx) (ys := dst) (v := rv) (by omega)
          rw [hpfxLen] at h1
          rw [h1, hrv, wordsToNat_take_succ hiV, nmodVecNegRef_append_one]
          dsimp only [pfx, natToWords, resVal]; rw [List.map_append, List.map_singleton]
        have hi1To : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt hiLt
        refine hBack (len.toNat - (i + 1#64).toNat) (i + 1#64, ()) _
          (by dsimp only; omega) ⟨by dsimp only; omega, rfl, ?_⟩
        dsimp only; rw [hi1To, ← hsetEq]; have hm' := hst.2; fperm hm'
      · intro Jr hJr
        have hNeg := nmod_neg_bv64 haLt
        fguard => hz hnz
        · have h0 : BitVec.ofNat 64 (nmodNegRef (v[i.toNat]'hiV).toNat n.toNat) = 0#64 := by
            rw [← hNeg]; simp only [hz, ↓reduceIte]
          fsteps_straight; exact hJr _ ml ⟨rfl, h0.symm⟩
        · simp only [hnz, ↓reduceIte] at hNeg; fsteps_straight; exact hJr _ ml ⟨rfl, hNeg⟩
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq] at hml; fsteps_straight; exact hQ ml hml
  · intro J hJ; fsteps_straight
    refine hJ len.toNat (0#64, ()) m ⟨by simp, by simp, ?_⟩
    simpa [wordsToNat, nmodVecNegRef, natToWords] using hm

theorem nmod_vec_scalar_mul_nmod_wp (Γ : Env)
    (hMul : Γ.Has "n_mulmod2_preinv_norm" nMulmod2PreinvNormSpec) :
    ∀ xs m Q X, nmodVecScalarMulSpec xs m Q X →
      Func.wp Γ _nmod_vec_scalar_mul_nmod.body xs m Q X := by
  rintro ⟨resPtr, vPtr, len, c, modPtr, ⟨⟩⟩ m Q X ⟨dst, v, n, R, hlenD, hlenV, hcLt, hvLt, hm, hQ⟩
  obtain ⟨ninv, norm, hP, hmLoad⟩ := nmodCtx_unpack (m := m)
    (R := array64 resPtr dst ⋆ array64 vPtr v ⋆ R) (fperm% hm)
  dsimp only [Func.wp, _nmod_vec_scalar_mul_nmod, _nmod_vec_scalar_mul_nmod_body]
  refine wp_ld (array64_load_0 hmLoad) ?_; fsteps_straight
  refine wp_ld (array64_load_1 hmLoad) ?_; fsteps_straight
  refine wp_ld (array64_load_2 hmLoad) ?_; fsteps_straight
  refine wp_loop_group (fun k st ml =>
    let i := st.1
    i.toNat ≤ len.toNat ∧ k = len.toNat - i.toNat ∧
    let cur := natToWords (nmodVecScalarMulRef n.toNat c.toNat (wordsToNat (v.take i.toNat))) ++
      dst.drop i.toNat
    (array64 resPtr cur ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨i, ⟨⟩⟩ ml hBack ⟨hiLe, rfl, hml⟩
    dsimp only [Blocks.get_here] at hiLe hml ⊢
    fguard => hiLt hge
    · have hiV : i.toNat < v.length := by omega
      have hLd : loadVal ml i64 (vPtr + i * 8) = some (v[i.toNat]'hiV) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hiV (fperm% hml)
      fsteps_straight; refine wp_ld hLd ?_; fsteps_straight
      have haLt : (v[i.toNat]'hiV).toNat < n.toNat := hvLt _ (mem_take_of_lt hiLt hlenV)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hMul _ ml _ X ⟨hP, haLt, hcLt, ?_⟩
      dsimp only; fsteps_straight
      let rv := BitVec.ofNat 64 (((v[i.toNat]'hiV).toNat * c.toNat) % n.toNat)
      let pfx := natToWords (nmodVecScalarMulRef n.toNat c.toNat (wordsToNat (v.take i.toNat)))
      have hpfxLen : pfx.length = i.toNat := by
        dsimp only [pfx, natToWords]
        rw [List.length_map, nmodVecScalarMulRef_length]; simp [wordsToNat, List.length_take]; omega
      have hcurLen : (pfx ++ dst.drop i.toNat).length = dst.length := by
        rw [List.length_append, hpfxLen, List.length_drop]; omega
      have hst := store_array64 (m := ml) (a := resPtr) (xs := pfx ++ dst.drop i.toNat)
        (i := i.toNat) (v := rv) (R := array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R)
        (by omega) (fperm% hml)
      rw [← ptr_add_mul8_fl] at hst
      refine wp_st hst.1 ?_; fsteps_straight
      have hsetEq : (pfx ++ dst.drop i.toNat).set i.toNat rv =
          natToWords (nmodVecScalarMulRef n.toNat c.toNat (wordsToNat (v.take (i.toNat + 1)))) ++
            dst.drop (i.toNat + 1) := by
        have h1 := list_set_append_step (xs := pfx) (ys := dst) (v := rv) (by omega)
        rw [hpfxLen] at h1
        rw [h1, wordsToNat_take_succ hiV, nmodVecScalarMulRef_append_one]
        dsimp only [pfx, natToWords, rv]; rw [List.map_append, List.map_singleton]
      have hi1To : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt hiLt
      refine hBack (len.toNat - (i + 1#64).toNat) (i + 1#64, ()) _
        (by dsimp only; omega) ⟨by dsimp only; omega, rfl, ?_⟩
      dsimp only; rw [hi1To, ← hsetEq]; have hm' := hst.2; fperm hm'
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq] at hml; fsteps_straight; exact hQ ml hml
  · intro J hJ; fsteps_straight
    refine hJ len.toNat (0#64, ()) m ⟨by simp, by simp, ?_⟩
    simpa [wordsToNat, nmodVecScalarMulRef, natToWords] using hm

theorem nmod_vec_scalar_mul_nmod_shoup_wp (Γ : Env)
    (hPre : Γ.Has "n_mulmod_precomp_shoup_preinv" nMulmodPrecompShoupPreinvSpec)
    (hShoup : Γ.Has "n_mulmod_shoup" nMulmodShoupSpec) :
    ∀ xs m Q X, nmodVecScalarMulShoupSpec xs m Q X →
      Func.wp Γ _nmod_vec_scalar_mul_nmod_shoup.body xs m Q X := by
  rintro ⟨resPtr, vPtr, len, c, modPtr, ⟨⟩⟩ m Q X
    ⟨dst, v, n, R, hlenD, hlenV, hnLe, hcLt, hm, hQ⟩
  obtain ⟨ninv, norm, hP, hmLoad⟩ := nmodCtx_unpack (m := m)
    (R := array64 resPtr dst ⋆ array64 vPtr v ⋆ R) (fperm% hm)
  dsimp only [Func.wp, _nmod_vec_scalar_mul_nmod_shoup, _nmod_vec_scalar_mul_nmod_shoup_body]
  refine wp_ld (array64_load_0 hmLoad) ?_; fsteps_straight
  refine wp_ld (array64_load_1 hmLoad) ?_; fsteps_straight
  refine wp_ld (array64_load_2 hmLoad) ?_; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hPre _ m _ X ⟨hP, hcLt, ?_⟩
  dsimp only
  let cPre := BitVec.ofNat 64 (shoupPrecomp c.toNat n.toNat)
  have hcPreLt : shoupPrecomp c.toNat n.toNat < 2 ^ 64 := by
    unfold shoupPrecomp
    rw [Nat.div_lt_iff_lt_mul hP.1]
    rw [Nat.mul_comm (2 ^ 64)]
    exact Nat.mul_lt_mul_of_pos_right hcLt (Nat.two_pow_pos 64)
  have hcPreTo : cPre.toNat = shoupPrecomp c.toNat n.toNat := by
    dsimp only [cPre]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcPreLt]
  refine wp_loop_group (fun k st ml =>
    let i := st.1
    i.toNat ≤ len.toNat ∧ k = len.toNat - i.toNat ∧
    let cur := natToWords (nmodVecScalarMulRef n.toNat c.toNat (wordsToNat (v.take i.toNat))) ++
      dst.drop i.toNat
    (array64 resPtr cur ⋆ array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R) ml) ?_ ?_
  · rintro J _ ⟨i, ⟨⟩⟩ ml hBack ⟨hiLe, rfl, hml⟩
    dsimp only [Blocks.get_here] at hiLe hml ⊢
    fguard => hiLt hge
    · have hiV : i.toNat < v.length := by omega
      have hLd : loadVal ml i64 (vPtr + i * 8) = some (v[i.toNat]'hiV) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hiV (fperm% hml)
      fsteps_straight; refine wp_ld hLd ?_; fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hShoup _ ml _ X ⟨hP.1, hnLe, hcLt, hcPreTo, ?_⟩
      dsimp only; fsteps_straight
      let rv := BitVec.ofNat 64 ((c.toNat * (v[i.toNat]'hiV).toNat) % n.toNat)
      let pfx := natToWords (nmodVecScalarMulRef n.toNat c.toNat (wordsToNat (v.take i.toNat)))
      have hpfxLen : pfx.length = i.toNat := by
        dsimp only [pfx, natToWords]
        rw [List.length_map, nmodVecScalarMulRef_length]; simp [wordsToNat, List.length_take]; omega
      have hcurLen : (pfx ++ dst.drop i.toNat).length = dst.length := by
        rw [List.length_append, hpfxLen, List.length_drop]; omega
      have hst := store_array64 (m := ml) (a := resPtr) (xs := pfx ++ dst.drop i.toNat)
        (i := i.toNat) (v := rv) (R := array64 vPtr v ⋆ NmodCtxAt modPtr n ⋆ R)
        (by omega) (fperm% hml)
      rw [← ptr_add_mul8_fl] at hst
      refine wp_st hst.1 ?_; fsteps_straight
      have hsetEq : (pfx ++ dst.drop i.toNat).set i.toNat rv =
          natToWords (nmodVecScalarMulRef n.toNat c.toNat (wordsToNat (v.take (i.toNat + 1)))) ++
            dst.drop (i.toNat + 1) := by
        have h1 := list_set_append_step (xs := pfx) (ys := dst) (v := rv) (by omega)
        rw [hpfxLen] at h1
        rw [h1, wordsToNat_take_succ hiV, nmodVecScalarMulRef_append_one]
        dsimp only [pfx, natToWords, rv]
        rw [List.map_append, List.map_singleton, Nat.mul_comm c.toNat]
      have hi1To : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt hiLt
      refine hBack (len.toNat - (i + 1#64).toNat) (i + 1#64, ()) _
        (by dsimp only; omega) ⟨by dsimp only; omega, rfl, ?_⟩
      dsimp only; rw [hi1To, ← hsetEq]; have hm' := hst.2; fperm hm'
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq] at hml; fsteps_straight; exact hQ ml hml
  · intro J hJ; fsteps_straight
    refine hJ len.toNat (0#64, ()) m ⟨by simp, by simp, ?_⟩
    simpa [wordsToNat, nmodVecScalarMulRef, natToWords] using hm

theorem nmod_vec_dot_wp (Γ : Env)
    (hMod : Γ.Has "n_mod2_preinv_norm" nMod2PreinvNormSpec)
    (hLl : Γ.Has "n_ll_mod_preinv_norm" nLlModPreinvNormSpec) :
    ∀ xs m Q X, nmodVecDotSpec xs m Q X → Func.wp Γ _nmod_vec_dot.body xs m Q X := by
  rintro ⟨v1Ptr, v2Ptr, len, modPtr, ⟨⟩⟩ m Q X ⟨v1, v2, n, R, hlen1, hlen2, hm, hQ⟩
  obtain ⟨ninv, norm, hP, hmLoad⟩ := nmodCtx_unpack (m := m)
    (R := array64 v1Ptr v1 ⋆ array64 v2Ptr v2 ⋆ R) (fperm% hm)
  dsimp only [Func.wp, _nmod_vec_dot, _nmod_vec_dot_body]
  refine wp_loop_group (fun k st ml =>
    let s0 := st.1; let s1 := st.2.1; let s2 := st.2.2.1; let i := st.2.2.2.1
    m = ml ∧ i.toNat ≤ len.toNat ∧ k = len.toNat - i.toNat ∧
    s2.toNat * 2 ^ 128 + s1.toNat * 2 ^ 64 + s0.toNat =
      rawVecDot (wordsToNat (v1.take i.toNat)) (wordsToNat (v2.take i.toNat))) ?_ ?_
  · rintro J _ ⟨s0, s1, s2, i, ⟨⟩⟩ ml hBack ⟨rfl, hiLe, rfl, hsum⟩
    dsimp only [Blocks.get_here] at hiLe hsum ⊢
    fguard => hiLt hge
    · have hi1 : i.toNat < v1.length := by omega
      have hi2 : i.toNat < v2.length := by omega
      have hLd1 : loadVal m i64 (v1Ptr + i * 8) = some (v1[i.toNat]'hi1) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hi1 (fperm% hm)
      have hLd2 : loadVal m i64 (v2Ptr + i * 8) = some (v2[i.toNat]'hi2) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hi2 (fperm% hm)
      fsteps_straight; refine wp_ld hLd1 ?_; fsteps_straight; refine wp_ld hLd2 ?_
      refine wp_umulw_mk _ _ _ fun plo phi hmul => ?_
      dsimp only [Arg.val] at hmul
      refine wp_addc_mk _ _ _ _ fun t0 c0 ha0 => ?_
      dsimp only [Arg.val, Bool.toNat_false] at ha0
      refine wp_addc_mk _ _ _ _ fun t1 c1 ha1 => ?_
      dsimp only [Arg.val] at ha1
      refine wp_join_group (fun st m' =>
        m = m' ∧ st.1 = if c1 then 1#64 else 0#64) ?_ ?_
      · rintro _ ⟨c1v, ⟨⟩⟩ m' ⟨rfl, hc1v⟩
        dsimp only [Blocks.get_here] at hc1v ⊢
        fsteps_straight
        have hi1To : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt hiLt
        have hdotNext : rawVecDot (wordsToNat (v1.take (i.toNat + 1)))
            (wordsToNat (v2.take (i.toNat + 1))) =
            rawVecDot (wordsToNat (v1.take i.toNat)) (wordsToNat (v2.take i.toNat)) +
              (v1[i.toNat]'hi1).toNat * (v2[i.toNat]'hi2).toNat := by
          rw [wordsToNat_take_succ hi1, wordsToNat_take_succ hi2,
            rawVecDot_append_one _ _ _ _ (by simp [wordsToNat, List.length_take]; omega)]
        have hlt192 : rawVecDot (wordsToNat (v1.take (i.toNat + 1)))
            (wordsToNat (v2.take (i.toNat + 1))) < 2 ^ 192 :=
          rawVecDot_lt_pow192 (by omega) (by omega) (by have := len.isLt; omega)
        have hpow128 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
        have h192sum : (s2.toNat + c1.toNat) * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat =
            rawVecDot (wordsToNat (v1.take (i.toNat + 1)))
              (wordsToNat (v2.take (i.toNat + 1))) := by
          rw [hdotNext, ← hsum, ← hmul]
          have hc1mul := congrArg (· * 2 ^ 64) ha1
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc c1.toNat, hpow128] at hc1mul
          have ha0' : c0.toNat * 2 ^ 64 + t0.toNat = s0.toNat + plo.toNat := by
            simpa [Nat.add_zero] using ha0
          calc (s2.toNat + c1.toNat) * 2 ^ 128 + t1.toNat * 2 ^ 64 + t0.toNat
              = s2.toNat * 2 ^ 128 + (c1.toNat * 2 ^ 128 + t1.toNat * 2 ^ 64) + t0.toNat := by
                rw [Nat.add_mul, Nat.add_assoc (s2.toNat * 2 ^ 128)]
            _ = s2.toNat * 2 ^ 128 + (s1.toNat * 2 ^ 64 + phi.toNat * 2 ^ 64 +
                  c0.toNat * 2 ^ 64) + t0.toNat := by rw [hc1mul]
            _ = s2.toNat * 2 ^ 128 + s1.toNat * 2 ^ 64 + phi.toNat * 2 ^ 64 +
                  (c0.toNat * 2 ^ 64 + t0.toNat) := by ac_rfl
            _ = s2.toNat * 2 ^ 128 + s1.toNat * 2 ^ 64 + phi.toNat * 2 ^ 64 +
                  (s0.toNat + plo.toNat) := by rw [ha0']
            _ = s2.toNat * 2 ^ 128 + s1.toNat * 2 ^ 64 + s0.toNat +
                  (phi.toNat * 2 ^ 64 + plo.toNat) := by ac_rfl
        have hs2NextLt : s2.toNat + c1.toNat < 2 ^ 64 := by
          apply Nat.lt_of_not_le; intro hge64
          have hpow192 : 2 ^ 64 * 2 ^ 128 = 2 ^ 192 := by rw [← Nat.pow_add]
          have : 2 ^ 192 ≤ (s2.toNat + c1.toNat) * 2 ^ 128 := by
            rw [← hpow192]; exact Nat.mul_le_mul_right _ hge64
          omega
        have hc1vTo : c1v.toNat = c1.toNat := by rw [hc1v]; cases c1 <;> rfl
        have hs2To : (s2 + c1v).toNat = s2.toNat + c1.toNat := by
          rw [BitVec.toNat_add, hc1vTo, Nat.mod_eq_of_lt hs2NextLt]
        refine hBack (len.toNat - (i + 1#64).toNat) (t0, t1, s2 + c1v, i + 1#64, ()) m
          (by dsimp only; omega) ⟨rfl, by dsimp only; omega, rfl, ?_⟩
        dsimp only; rw [hs2To, hi1To]; exact h192sum
      · intro Jc hJc; fguard => hT hF
        · fsteps_straight; exact hJc _ m ⟨rfl, by simp [hT]⟩
        · fsteps_straight; exact hJc _ m ⟨rfl, by simp [hF]⟩
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq] at hsum
      refine wp_ld (array64_load_0 hmLoad) ?_; fsteps_straight
      refine wp_ld (array64_load_1 hmLoad) ?_; fsteps_straight
      refine wp_ld (array64_load_2 hmLoad) ?_; fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hMod _ m _ X ⟨hP, ?_⟩
      dsimp only
      have hr2Lt : (BitVec.ofNat 64 (s2.toNat % n.toNat)).toNat < n.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hP.1) n.isLt)]
        exact Nat.mod_lt _ hP.1
      have hr2To : (BitVec.ofNat 64 (s2.toNat % n.toNat)).toNat = s2.toNat % n.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hP.1) n.isLt)]
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hLl _ m _ X ⟨hP, hr2Lt, ?_⟩
      dsimp only
      have hr1Lt : (BitVec.ofNat 64 (((BitVec.ofNat 64 (s2.toNat % n.toNat)).toNat * 2 ^ 64 +
          s1.toNat) % n.toNat)).toNat < n.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hP.1) n.isLt)]
        exact Nat.mod_lt _ hP.1
      have hr1To : (BitVec.ofNat 64 (((BitVec.ofNat 64 (s2.toNat % n.toNat)).toNat * 2 ^ 64 +
          s1.toNat) % n.toNat)).toNat = ((s2.toNat % n.toNat) * 2 ^ 64 + s1.toNat) % n.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hP.1) n.isLt), hr2To]
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hLl _ m _ X ⟨hP, hr1Lt, ?_⟩
      dsimp only; fsteps_straight
      rw [hr1To, mod_3limb_chain, hsum]
      exact hQ
  · intro J hJ; fsteps_straight
    refine hJ len.toNat (0#64, 0#64, 0#64, 0#64, ()) m
      ⟨rfl, by simp, by simp, by simp [wordsToNat, rawVecDot]⟩

theorem flint_vec_lt_wp (Γ : Env) :
    ∀ xs m Q X, flintVecLtSpec xs m Q X → Func.wp Γ flint_vec_lt.body xs m Q X := by
  rintro ⟨vPtr, len, n, ⟨⟩⟩ m Q X ⟨v, R, hlen, hm, hQ⟩
  dsimp only [Func.wp, flint_vec_lt, flint_vec_lt_body]
  refine wp_loop_group (fun k st ml =>
    let i := st.1
    m = ml ∧ i.toNat ≤ len.toNat ∧ k = len.toNat - i.toNat ∧
    ∀ x ∈ v.take i.toNat, x.toNat < n.toNat) ?_ ?_
  · rintro J _ ⟨i, ⟨⟩⟩ ml hBack ⟨rfl, hiLe, rfl, hpre⟩
    dsimp only [Blocks.get_here] at hiLe hpre ⊢
    fguard => hiLt hge
    · have hiV : i.toNat < v.length := by omega
      have hLd : loadVal m i64 (vPtr + i * 8) = some (v[i.toNat]'hiV) := by
        rw [ptr_add_mul8_fl]; exact loadVal_array64 hiV hm
      fsteps_straight; refine wp_ld hLd ?_
      fguard => hgeN hok
      · have hfail : ¬ (∀ x ∈ v.take len.toNat, x.toNat < n.toNat) := by
          intro hall; have h1 := hall _ (mem_take_of_lt hiLt hlen); omega
        fsteps_straight
        exact hQ 0#64 (Or.inl rfl) ⟨fun h => absurd h (by decide), fun h => absurd h hfail⟩
      · have hi1To : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_lt hiLt
        fsteps_straight
        refine hBack (len.toNat - (i + 1#64).toNat) (i + 1#64, ()) m
          (by dsimp only; omega) ⟨rfl, by dsimp only; omega, rfl, ?_⟩
        dsimp only; rw [hi1To, List.take_succ_eq_append_getElem hiV]
        intro x hx
        rcases List.mem_append.mp hx with hp | hs
        · exact hpre x hp
        · simp only [List.mem_singleton] at hs; subst hs; exact hok
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq] at hpre; fsteps_straight
      exact hQ 1#64 (Or.inr rfl) ⟨fun _ => hpre, fun _ => rfl⟩
  · intro J hJ; fsteps_straight
    exact hJ len.toNat (0#64, ()) m ⟨rfl, by simp, by simp, by intro _ hx; simp at hx⟩

end

end LeanQbe.T.Examples.Flint.Proofs
