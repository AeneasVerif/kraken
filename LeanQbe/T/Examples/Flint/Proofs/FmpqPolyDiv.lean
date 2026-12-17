/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# FrameCalc WP Proofs for FLINT `fmpq_poly` Division (`divrem`, `rem`)

Verifies `fmpq_poly_divrem` and `fmpq_poly_rem` (`16`–`17` in `Flint/Src/FmpqPoly.lean`)
with modular continuation-passing WP helpers (`<= 350` LOC/decl, `<= std3`, `0` `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs} (h : loadVal m i64 p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩
private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs} (h : storeOk m i64 p)
    (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs} (h : storeOk m i64 p)
    (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem wp_store_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {k : Expr Val Cont rs} (h : storeOk m i64 (p + off))
    (hk : wp Γ Q X k (storeMem m i64 (p + off) v)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm off)) fun p1 =>
      .store (t := i64) (Arg.var v) (Arg.var p1.1) k) m := by fsteps_straight; exact ⟨h, hk⟩
private theorem wp_ret_store_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {rv : Arg Val i64} (h : storeOk m i64 (p + off))
    (hk : Q (rv.val, ()) (storeMem m i64 (p + off) v)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm off)) fun p1 =>
      .store (t := i64) (Arg.var v) (Arg.var p1.1) (.ret (rv, ()))) m :=
  wp_store_off h (by fsteps_straight; exact hk)

/-! ## 1. Pure Polynomial, List, & Heap Helpers -/

private theorem qp_bv_succ_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem qp_bv_pred_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ x.toNat from h))]
  rfl
private theorem qd_lt64 {n : Nat} (h : n < 2 ^ 58) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem qd_ofNat {n : Nat} (h : n < 2 ^ 58) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (qd_lt64 h)]
private theorem qd_mul8_le {n : Nat} (h : n < 2 ^ 58) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 8)) (by decide))
private theorem qd_mul8_add_le {a b : Nat} (ha : a < 2 ^ 58) (hb : b < 2 ^ 58) :
    8 * a + 8 * b ≤ 2 ^ 64 := by
  rw [← Nat.mul_add]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add ha hb) (by decide : 0 < 8)) (by decide))
private theorem qd_sub_dec {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem qd_bv_add_sub1 {k : BitVec 64} {b a : Nat} (hb : 1 ≤ b) (hkb : k.toNat + b ≤ a)
    (ha : a < 2 ^ 58) : (k + BitVec.ofNat 64 b - 1).toNat = k.toNat + b - 1 := by
  have hbn := qd_ofNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left b _) hkb) ha)
  have hsum : k.toNat + b < 2 ^ 64 := Nat.lt_of_le_of_lt hkb (qd_lt64 ha)
  rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_add, hbn, Nat.mod_eq_of_lt hsum]
      exact Nat.le_trans hb (Nat.le_add_left b _)),
    BitVec.toNat_add, hbn, Nat.mod_eq_of_lt hsum]; rfl
private theorem qd_align8_mul8 {n : Nat} (hp : 0 < n) (hlt : n < 2 ^ 58) :
    (((if (BitVec.ofNat 64 n * 8).toNat = 0 then 8
      else (BitVec.ofNat 64 n * 8).toNat) + 7) / 8) * 8 = 8 * n := by
  have hm : (BitVec.ofNat 64 n * 8).toNat = 8 * n := by
    rw [BitVec.toNat_mul, qd_ofNat hlt, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mul_comm n 8, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 8)) (by decide))]
  rw [hm, ite_eq_right_iff.mpr (fun h => absurd h (Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hp))),
    Nat.mul_add_div (by decide), show 7 / 8 = 0 by decide, Nat.add_zero, Nat.mul_comm]
private theorem qd_lt_succ_iff {t i : Nat} (h : t ≠ i) : (t < i + 1) ↔ (t < i) :=
  ⟨fun h1 => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h, Nat.lt_succ_of_lt⟩
private theorem qd_and_lt_succ_iff {a t i : Nat} (h : t ≠ i) :
    (a ≤ t ∧ t < i + 1) ↔ (a ≤ t ∧ t < i) := and_congr_right fun _ => qd_lt_succ_iff h
private theorem qd_optDom_ne {p : BitVec 64} (hp : p ≠ 0#64) (d : BitVec 64 → Prop)
    (k : BitVec 64) : optDom p d k ↔ d k := by simp [optDom, hp]
private theorem qd_optDom_zero (d : BitVec 64 → Prop) (k : BitVec 64) :
    optDom (0 : BitVec 64) d k ↔ False := by simp [optDom]
private theorem qd_lenQ_le {a b : Nat} (hb : 1 ≤ b) (hle : b ≤ a) : a - b + 1 ≤ a := by
  have h1 := Nat.add_le_add_left hb (a - b); rwa [Nat.sub_add_cancel hle] at h1
private theorem qd_k_add_b_le {k b a q : Nat} (_hb : 1 ≤ b) (hle : b ≤ a)
    (hq : q = a - b + 1) (hk : k < q) : k + b ≤ a := by
  have h1 := Nat.add_le_add_right (Nat.le_of_lt_succ (by rw [hq] at hk; exact hk)) b
  rwa [Nat.sub_add_cancel hle] at h1
private theorem qd_sub1_lt {a b : Nat} (h1 : 1 ≤ a) (h2 : a ≤ b) : a - 1 < b :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.zero_lt_one) h2
private theorem qd_le_of_sub1_ne {a t : Nat} (h1 : 1 ≤ a) (h2 : a - 1 ≤ t) (hne : t ≠ a - 1) :
    a ≤ t := by
  have hlt := Nat.lt_of_le_of_ne h2 (Ne.symm hne); rwa [← Nat.sub_add_cancel h1]
private theorem qd_add_sub1_succ {k b : Nat} (_hb : 1 ≤ b) : k + 1 + b - 1 = k + b := by
  rw [Nat.add_right_comm, Nat.add_sub_cancel]

private theorem qp_divrem_lt_spec {A B : FmpqPoly}
    (hBne : B ≠ []) (hnA : qPolyIsNormal A) (hnB : qPolyIsNormal B) (hlt : A.length < B.length) :
    qPolyDivremSpec [] A A B := by
  refine ⟨by rw [← hnB]; exact hBne, qPolyIsNormal_nil, hnA, Or.inr (by rw [← hnB]; exact hlt), ?_⟩
  rw [← hnA, ← hnB]
  apply qPoly_eq_of_normal_evalC hnA (qPolyIsNormal_add _ _)
  intro z
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_nil]
  simp only [cMul_eq, cAdd_eq]
  change _ = CComplex.cAdd (CComplex.cMul CComplex.zero _) _
  rw [CComplex.zero_cMul, CComplex.zero_cAdd]

private theorem qp_divrem_atCap_load_coeff {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {cs : FmpzPoly} {den : Nat} {i : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i.toNat < cs.length) (hdp : 0 < den) (hn : zPolyIsNormal cs)
    (hz : cs = [] → den = 1) (hg : cs ≠ [] → Nat.gcd (zPolyContent cs) den = 1)
    (hP : P = qPolyOfZPoly cs den)
    (hm : (WithDom (FmpqPolyAtCap st p P alloc) dP ⋆ R) m) :
    ∃ cP hPi : BitVec 64,
      loadVal m i64 p = some cP ∧
      loadVal m i64 (cP + i * 8#64) = some hPi ∧
      BigInt.Denotes st hPi (cs.getD i.toNat 0) := by
  obtain ⟨cs', den', cP', _, hs', tail', hdp', hn', hz', hg', hP', _, hlen', _, _,
    hden', _, _, hflat⟩ := fmpqPolyAtCap_withDom_unpack hm
  have hU := fmpq_poly_canon_unique hdp hdp' hn hn' hz hz' hg hg' (hP.symm.trans hP')
  have hi' : i.toNat < cs'.length := by rw [← hU.1]; exact hi
  have hiHs : i.toNat < hs'.length := hlen'.symm ▸ hi'
  have hltArr : i.toNat < (hs' ++ tail').length :=
    List.length_append ▸ Nat.lt_of_lt_of_le hiHs (Nat.le_add_right _ _)
  refine ⟨cP', (hs' ++ tail')[i.toNat]'hltArr, loadVal_cell64 (fperm% hflat),
    qp_array64_load_idx hltArr (fperm% hflat), ?_⟩
  rw [List.getElem_append_left hiHs, list_getD_lt hi]
  have hd := BigIntListDenotes.getElem hden' i.toNat hiHs hi'
  simpa [hU.1] using hd

private theorem qp_divrem_denotes_take_step {st : PoolState} {ws : List (BitVec 64)}
    {cs : FmpzPoly} {i : Nat} {vH : BitVec 64}
    (hi1 : i < ws.length) (hi2 : i < cs.length)
    (hden : BigIntListDenotes st (ws.take i) (cs.take i))
    (hv : BigInt.Denotes st vH (cs.getD i 0)) :
    BigIntListDenotes st ((ws.set i vH).take (i + 1)) (cs.take (i + 1)) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hi1), List.getElem_set_self,
      List.take_succ_eq_append_getElem hi2, List.take_set_of_le (Nat.le_refl _)]
  rw [list_getD_lt hi2] at hv
  exact BigIntListDenotes.append hden ⟨hv, trivial⟩

private theorem qp_divrem_init_inv {csA csB : FmpzPoly} {lenQ : Nat}
    (hBne : csB ≠ []) (hle : csB.length ≤ csA.length)
    (hQ : lenQ = csA.length - csB.length + 1) :
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) 0) csA =
      zPolyAdd (zPolyMul (List.replicate lenQ (0 : Int)) csB) csA ∧
    (∀ t, lenQ + csB.length - 1 ≤ t → csA.getD t 0 = 0) ∧
    (∀ t, t < lenQ → (List.replicate lenQ (0 : Int)).getD t 0 = 0) := by
  have hBpos : 1 ≤ csB.length := by
    cases csB with | nil => exact absurd rfl hBne | cons _ _ => simp
  have h0 : zPolyNormalise (List.replicate lenQ 0) = [] := by
    apply zPoly_eq_of_normal_getD (zPolyIsNormal_normalise _) (by rfl : zPolyIsNormal [])
    intro t; rw [zPolyNormalise_getD]; by_cases ht : t < lenQ
    · rw [list_getD_lt (by simp; exact ht), List.getElem_replicate]; rfl
    · rw [list_getD_eq_zero_of_le (by rw [List.length_replicate]; exact Nat.le_of_not_lt ht)]; rfl
  have hsumA : lenQ + csB.length - 1 = csA.length := by
    rw [hQ, qd_add_sub1_succ hBpos, Nat.sub_add_cancel hle]
  refine ⟨?_, fun t ht => list_getD_eq_zero_of_le (hsumA ▸ ht), fun t ht => by
    rw [list_getD_lt (by simp; exact ht), List.getElem_replicate]⟩
  apply zPoly_eq_of_normal_evalC (zPolyIsNormal_scale _ _) (zPolyIsNormal_add _ _)
  intro z
  rw [evalZPolyComplex_scale, evalZPolyComplex_add, evalZPolyComplex_mul,
      ← evalZPolyComplex_normalise (List.replicate lenQ 0), h0]
  change CComplex.cMul CComplex.one _ = CComplex.cAdd (CComplex.cMul CComplex.zero _) _
  rw [CComplex.one_cMul, CComplex.zero_cMul, CComplex.zero_cAdd]

private theorem qp_divrem_c0_inv {csA csB wZ qZ : FmpzPoly} {k steps : Nat}
    (hk : k < qZ.length) (hBpos : 1 ≤ csB.length)
    (hc0 : wZ.getD (k + csB.length - 1) 0 = 0)
    (hInv : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul qZ csB) wZ)
    (hwDeg : ∀ t, (k + 1) + csB.length - 1 ≤ t → wZ.getD t 0 = 0)
    (hqLow : ∀ t, t < k + 1 → qZ.getD t 0 = 0) :
    qZ.set k 0 = qZ ∧
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul (qZ.set k 0) csB) wZ ∧
    (∀ t, k + csB.length - 1 ≤ t → wZ.getD t 0 = 0) ∧
    (∀ t, t < k → (qZ.set k 0).getD t 0 = 0) := by
  have hset : qZ.set k 0 = qZ := by
    apply List.ext_getElem (by simp)
    intro t ht1 ht2
    by_cases hteq : t = k
    · subst hteq; simp only [List.getElem_set_self]
      have h0 := hqLow t (Nat.lt_succ_self _); rw [list_getD_lt ht2] at h0; exact h0.symm
    · simp [List.getElem_set_ne (Ne.symm hteq)]
  refine ⟨hset, by rw [hset]; exact hInv, fun t ht => ?_, fun t ht => by
    rw [hset]; exact hqLow t (Nat.lt_succ_of_lt ht)⟩
  by_cases hteq : t = k + csB.length - 1
  · subst hteq; exact hc0
  · exact hwDeg t (by
      rw [qd_add_sub1_succ hBpos]
      exact qd_le_of_sub1_ne (Nat.le_trans hBpos (Nat.le_add_left _ k)) ht hteq)

private theorem qp_divrem_set_denotes {st st' : PoolState} {hs : List (BitVec 64)} {zs : FmpzPoly}
    {idx : Nat} {vH : BitVec 64} {vZ : Int}
    (hExt : st.Extends st') (hden : BigIntListDenotes st hs zs)
    (hv : BigInt.Denotes st' vH vZ) (hlen : hs.length = zs.length) :
    BigIntListDenotes st' (hs.set idx vH) (zs.set idx vZ) := by
  apply BigIntListDenotes.of_getElem (by simp [hlen])
  intro t ht1 ht2
  by_cases hteq : t = idx
  · subst hteq; simp only [List.getElem_set_self]; exact hv
  · simp only [List.getElem_set_ne (Ne.symm hteq)]
    exact BigIntListDenotes.getElem (BigIntListDenotes.mono hExt hden) t
      (by simp at ht1; exact ht1) (by simp at ht2; exact ht2)

private theorem qp_divrem_take_set_step {ws src : List (BitVec 64)} {k : Nat}
    (hk1 : k < ws.length) (hk2 : k < src.length) (htk : ws.take k = src.take k) :
    (ws.set k (src[k]'hk2)).take (k + 1) = src.take (k + 1) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hk1),
      List.take_succ_eq_append_getElem hk2, List.getElem_set_self,
      List.take_set_of_le (Nat.le_refl _), htk]

private theorem qp_divrem_zero_take_step {st : PoolState} {ws : List (BitVec 64)} {k : Nat}
    (hk : k < ws.length) (hden : BigIntListDenotes st (ws.take k) (List.replicate k 0)) :
    BigIntListDenotes st ((ws.set k 1#64).take (k + 1)) (List.replicate (k + 1) 0) := by
  rw [List.take_succ_eq_append_getElem (by simp; exact hk), List.getElem_set_self,
      List.replicate_succ', List.take_set_of_le (Nat.le_refl _)]
  exact BigIntListDenotes.append hden ⟨BigInt.Denotes.zero st, trivial⟩

private theorem qp_divrem_trim_norm {zs : FmpzPoly} {n : Nat} {sd : Int}
    (hzeros : ∀ t, n ≤ t → zs.getD t 0 = 0) :
    qPolyNormalise ((zs.take n).map fun c : Int => (c : Rat) / (sd : Rat)) =
      qPolyNormalise (zs.map fun c : Int => (c : Rat) / (sd : Rat)) := by
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) (qPolyIsNormal_normalise _)
  intro t
  rw [qPolyNormalise_getD, qPolyNormalise_getD, qPolyDivMap_getD, qPolyDivMap_getD]
  by_cases ht : t < n
  · congr 1
    by_cases hlt : t < zs.length
    · rw [list_getD_lt (by rw [List.length_take]; exact Nat.lt_min.mpr ⟨ht, hlt⟩),
        List.getElem_take, list_getD_lt hlt]
    · have hge := Nat.le_of_not_lt hlt
      rw [list_getD_eq_zero_of_le
        (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) hge),
        list_getD_eq_zero_of_le hge]
  · have hge := Nat.le_of_not_lt ht
    rw [list_getD_eq_zero_of_le
      (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) hge), hzeros t hge]

private theorem qp_divrem_trim_scale_norm {zs : FmpzPoly} {n db : Nat} {sd : Int}
    (hzeros : ∀ t, n ≤ t → zs.getD t 0 = 0) :
    qPolyNormalise (((zs.take n).map (· * (db : Int))).map fun c : Int =>
        (c : Rat) / (sd : Rat)) =
      qPolyNormalise ((zs.map (· * (db : Int))).map fun c : Int => (c : Rat) / (sd : Rat)) := by
  have hmt : (zs.take n).map (· * (db : Int)) = (zs.map (· * (db : Int))).take n := List.map_take
  rw [hmt]
  apply qp_divrem_trim_norm
  intro t ht
  by_cases hlt : t < zs.length
  · rw [list_getD_lt (by simp; exact hlt), List.getElem_map]
    have h0 := hzeros t ht; rw [list_getD_lt hlt] at h0; rw [h0, Int.zero_mul]
  · rw [list_getD_eq_zero_of_le (by rw [List.length_map]; exact Nat.le_of_not_lt hlt)]

private theorem qp_divrem_trim_zero {zs : FmpzPoly} {sd : Int}
    (hzeros : ∀ t, zs.getD t 0 = 0) :
    qPolyNormalise (zs.map fun c : Int => (c : Rat) / (sd : Rat)) = [] := by
  apply qPoly_eq_of_normal_getD (qPolyIsNormal_normalise _) qPolyIsNormal_nil
  intro t; rw [qPolyNormalise_getD, qPolyDivMap_getD, hzeros t]
  change (0 : Rat) / (sd : Rat) = 0; rw [Rat.div_def, Rat.zero_mul]

private theorem qp_divrem_trim_scale_zero {zs : FmpzPoly} {db : Nat} {sd : Int}
    (hzeros : ∀ t, zs.getD t 0 = 0) :
    qPolyNormalise ((zs.map (· * (db : Int))).map fun c : Int => (c : Rat) / (sd : Rat)) = [] := by
  apply qp_divrem_trim_zero
  intro t
  by_cases hlt : t < zs.length
  · rw [list_getD_lt (by simp; exact hlt), List.getElem_map]
    have h0 := hzeros t; rw [list_getD_lt hlt] at h0; rw [h0, Int.zero_mul]
  · rw [list_getD_eq_zero_of_le (by rw [List.length_map]; exact Nat.le_of_not_lt hlt)]

private theorem qp_divrem_list_set_getD {zs : FmpzPoly} {i : Nat} {v : Int} {t : Nat}
    (hi : i < zs.length) :
    (zs.set i v).getD t 0 = if t = i then v else zs.getD t 0 := by
  by_cases hteq : t = i
  · subst hteq; simp only [↓reduceIte]
    rw [list_getD_lt (by simp; exact hi), List.getElem_set_self]
  · simp only [hteq, ↓reduceIte]
    by_cases hlt : t < zs.length
    · rw [list_getD_lt (by simp; exact hlt), List.getElem_set_ne (Ne.symm hteq),
          list_getD_lt hlt]
    · have hge := Nat.le_of_not_lt hlt
      rw [list_getD_eq_zero_of_le (by rw [List.length_set]; exact hge), list_getD_eq_zero_of_le hge]

private theorem qp_divrem_cnz_step_inv {csA csB wZ wZ2 qZ qZ2 : FmpzPoly}
    {k steps lenA lenQ : Nat}
    (hBpos : 1 ≤ csB.length) (hAle : csB.length ≤ lenA) (hQdef : lenQ = lenA - csB.length + 1)
    (hkLt : k < lenQ) (_hwLen : wZ.length = lenA) (hw2Len : wZ2.length = lenA)
    (hqLen : qZ.length = lenQ) (hq2Len : qZ2.length = lenQ)
    (hInv : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps) csA =
      zPolyAdd (zPolyMul qZ csB) wZ)
    (hwDeg : ∀ t, (k + 1) + csB.length - 1 ≤ t → wZ.getD t 0 = 0)
    (hqLow : ∀ t, t < k + 1 → qZ.getD t 0 = 0)
    (hq2Get : ∀ t, t < lenQ →
      qZ2.getD t 0 =
        if k < t then qZ.getD t 0 * csB.getD (csB.length - 1) 0
        else if t = k then wZ.getD (k + csB.length - 1) 0 else 0)
    (hw2Get : ∀ t, t < lenA →
      wZ2.getD t 0 =
        if t < k then wZ.getD t 0 * csB.getD (csB.length - 1) 0
        else if t < k + csB.length - 1 then
          wZ.getD t 0 * csB.getD (csB.length - 1) 0 -
            wZ.getD (k + csB.length - 1) 0 * csB.getD (t - k) 0
        else 0) :
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) (steps + 1)) csA =
      zPolyAdd (zPolyMul qZ2 csB) wZ2 ∧
    (∀ t, k + csB.length - 1 ≤ t → wZ2.getD t 0 = 0) ∧
    (∀ t, t < k → qZ2.getD t 0 = 0) := by
  have hkbLeA : k + csB.length ≤ lenA := qd_k_add_b_le hBpos hAle hQdef hkLt
  have hkLeA : k ≤ lenA := Nat.le_trans (Nat.le_add_right k _) hkbLeA
  have hqNew : ∀ i, qZ2.getD i 0 =
      if i = k then wZ.getD (k + csB.length - 1) 0
      else if k < i then qZ.getD i 0 * csB.getD (csB.length - 1) 0 else 0 := by
    intro i; by_cases hi : i < lenQ
    · rw [hq2Get i hi]; by_cases h1 : i = k
      · subst h1; simp [Nat.lt_irrefl]
      · by_cases h2 : k < i <;> simp [h1, h2]
    · have hge := Nat.le_of_not_lt hi
      rw [list_getD_eq_zero_of_le (l := qZ2) (by rw [hq2Len]; exact hge),
        list_getD_eq_zero_of_le (l := qZ) (by rw [hqLen]; exact hge)]
      have hne : i ≠ k := Nat.ne_of_gt (Nat.lt_of_lt_of_le hkLt hge)
      simp only [hne, Int.zero_mul, ite_self, ↓reduceIte]
  have hwNew : ∀ i, wZ2.getD i 0 =
      if i < k then wZ.getD i 0 * csB.getD (csB.length - 1) 0
      else if i < k + csB.length - 1 then
        wZ.getD i 0 * csB.getD (csB.length - 1) 0 -
          wZ.getD (k + csB.length - 1) 0 * csB.getD (i - k) 0
      else 0 := by
    intro i; by_cases hi : i < lenA
    · exact hw2Get i hi
    · have hge := Nat.le_of_not_lt hi
      rw [list_getD_eq_zero_of_le (hw2Len.symm ▸ hge)]
      have h1 : ¬ i < k := Nat.not_lt.mpr (Nat.le_trans hkLeA hge)
      have h2 : ¬ i < k + csB.length - 1 :=
        Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.sub_le _ 1) hkbLeA) hge)
      simp only [h1, h2, ↓reduceIte]
  have hcsBNe : csB ≠ [] := by intro h; rw [h] at hBpos; simp at hBpos
  refine ⟨qPolyDivrem_step (k := k) hcsBNe rfl hInv
    (fun i hi => hwDeg i (by rw [qd_add_sub1_succ hBpos]; exact hi))
    (fun i hi => hqLow i (Nat.lt_succ_of_le hi)) hqNew hwNew, ?_, ?_⟩
  · intro t ht
    by_cases hlt : t < lenA
    · rw [hw2Get t hlt]
      have h1 : ¬ t < k :=
        Nat.not_lt.mpr (Nat.le_trans (Nat.le_sub_of_add_le (Nat.add_le_add_left hBpos k)) ht)
      have h2 : ¬ t < k + csB.length - 1 := Nat.not_lt.mpr ht
      simp only [h1, h2, ↓reduceIte]
    · exact list_getD_eq_zero_of_le (hw2Len.symm ▸ Nat.le_of_not_lt hlt)
  · intro t ht
    rw [hq2Get t (Nat.lt_trans ht hkLt)]
    simp only [Nat.not_lt.mpr (Nat.le_of_lt ht), Nat.ne_of_lt ht, ↓reduceIte]

private theorem qp_divrem_opt_slot_some {p : BitVec 64} (hne : p ≠ 0#64) (alloc : Nat)
    (d : BitVec 64 → Prop) :
    FmpqPolyOptSlotCap p alloc d = WithDom (FmpqPolySlotCap p alloc) d := by
  unfold FmpqPolyOptSlotCap; simp only [hne, ↓reduceIte]
private theorem qp_divrem_opt_at_some {st : PoolState} {p : BitVec 64} (hne : p ≠ 0#64)
    (P : FmpqPoly) (alloc : Nat) (d : BitVec 64 → Prop) :
    FmpqPolyOptAtCap st p P alloc d = WithDom (FmpqPolyAtCap st p P alloc) d := by
  unfold FmpqPolyOptAtCap; simp only [hne, ↓reduceIte]
private theorem qp_divrem_array_to_memDom {a : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : ws.length = n) (hfit : 8 * n ≤ 2 ^ 64)
    (hm : (array64 a ws ⋆ R) m) : (MemDom (inRange a (8 * n)) ⋆ R) m := by
  have h1 : (region a (8 * n) ⋆ R) m := sep_mono (P' := region a (8 * n))
    (fun _ ha => by rw [← hlen]; exact array64_to_region (by rw [hlen]; exact hfit) ha) hm
  rwa [region_eq_memDom hfit] at h1

private theorem qp_divrem_release_memdoms {arena w qbuf : BitVec 64} {ar : ArenaState}
    {lenA lenQ : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf2 : (ar.clearRetired.bump (8 * lenA + 8 * lenQ)).Wf)
    (hwEq : w = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hqEq : qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA))
    (hfit : 8 * lenA + 8 * lenQ ≤ 2 ^ 64)
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
      MemDom (inRange w (8 * lenA)) ⋆ MemDom (inRange qbuf (8 * lenQ)) ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h5 := memDom_merge (fperm% hm :
    (MemDom (inRange w (8 * lenA)) ⋆ MemDom (inRange qbuf (8 * lenQ)) ⋆
      (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆ MemDom ar.retired ⋆ R)) m)
  exact arena_release_frame (ar0 := ar) (arF := ar.clearRetired.bump (8 * lenA + 8 * lenQ))
    (dDead := fun k => inRange w (8 * lenA) k ∨ inRange qbuf (8 * lenQ) k)
    hwf2 rfl rfl (Nat.le_add_right _ _)
    (fun k => by
      simp only [ArenaState.clearRetired, ArenaState.bump, or_false, Nat.add_sub_cancel_left]
      rw [hwEq, hqEq]
      have hptr : ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA) =
          ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (8 * lenA) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hptr, ← inRange_add_iff hfit])
    (fperm% h5)

private theorem qp_divrem_release_both {arena w qbuf : BitVec 64} {ar : ArenaState}
    {lenA lenQ : Nat} {wWs qWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf2 : (ar.clearRetired.bump (8 * lenA + 8 * lenQ)).Wf)
    (hwEq : w = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hqEq : qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA))
    (hfit : 8 * lenA + 8 * lenQ ≤ 2 ^ 64)
    (hwL : wWs.length = lenA) (hqL : qWs.length = lenQ)
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
      array64 w wWs ⋆ array64 qbuf qWs ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := qp_divrem_array_to_memDom hwL (Nat.le_trans (Nat.le_add_right _ _) hfit)
    (fperm% hm : (array64 w wWs ⋆ _) m)
  have h2 := qp_divrem_array_to_memDom hqL (Nat.le_trans (Nat.le_add_left _ _) hfit)
    (fperm% h1 : (array64 qbuf qWs ⋆ _) m)
  exact qp_divrem_release_memdoms hwf2 hwEq hqEq hfit (fperm% h2)

private theorem qp_divrem_retire_memdoms {arena w qbuf q r : BitVec 64} {ar : ArenaState}
    {lenA lenQ : Nat} {dQ dR dQ' dR' dQLeft dRLeft : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (harWf : ar.Wf) (hle : 8 * lenA + 8 * lenQ ≤ ar.cap - ar.top)
    (hwEq : w = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hqEq : qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA))
    (hQCons : ∀ k, (optDom q dQ' k ∨ dQLeft k) ↔ (optDom q dQ k ∨ inRange qbuf (8 * lenQ) k))
    (hRCons : ∀ k, (optDom r dR' k ∨ dRLeft k) ↔ (optDom r dR k ∨ inRange w (8 * lenA) k))
    (hm : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
      MemDom dRLeft ⋆ MemDom dQLeft ⋆ R) m) :
    let ar' := (ar.bump (8 * lenA + 8 * lenQ)).retire (fun k => dRLeft k ∨ dQLeft k)
    ar'.Wf ∧ ar.Extends ar' ∧
    ar.Conserves ar' (fun k => optDom q dQ k ∨ optDom r dR k)
                     (fun k => optDom q dQ' k ∨ optDom r dR' k) ∧
    (FlintArenaAt arena ar' ⋆ R) m := by
  intro ar'
  have hmAr : (FlintArenaAt arena (ar.bump (8 * lenA + 8 * lenQ)) ⋆
      MemDom (fun k => dRLeft k ∨ dQLeft k) ⋆ R) m := by
    have hm1 := memDom_merge (fperm% hm :
      (MemDom dRLeft ⋆ MemDom dQLeft ⋆
        (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
          MemDom ar.retired ⋆ R)) m)
    have h1 : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
        (MemDom (fun k => dRLeft k ∨ dQLeft k) ⋆ R)) m := fperm% hm1
    unfold FlintArenaAt at h1 ⊢; dsimp [ArenaState.clearRetired, ArenaState.bump] at h1 ⊢
    rw [memDom_empty] at h1; fperm h1
  have hmod8 : (8 * lenA + 8 * lenQ) % 8 = 0 := by rw [← Nat.mul_add]; exact Nat.mul_mod_right 8 _
  refine ⟨ArenaState.Wf.retire (ArenaState.Wf.bump harWf hle hmod8),
    ArenaState.Extends.trans (ArenaState.Extends.bump ar _) (ArenaState.Extends.retire _ _), ?_,
    arena_absorb_memDom hmAr⟩
  intro k
  have hQ := hQCons k
  have hR := hRCons k
  have hfit : 8 * lenA + 8 * lenQ ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hle (Nat.sub_le ar.cap ar.top))
      (Nat.lt_trans harWf.2.1 (by decide)))
  have hdlt : ar.Delta ar' k ↔ inRange w (8 * lenA) k ∨ inRange qbuf (8 * lenQ) k := by
    dsimp only [ar', ArenaState.Delta, ArenaState.retire, ArenaState.bump]
    rw [Nat.add_sub_cancel_left, hwEq, hqEq]
    have hptr : ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA) =
        ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (8 * lenA) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hptr, ← inRange_add_iff hfit]
  dsimp only [ar', ArenaState.retire, ArenaState.bump] at hdlt ⊢
  constructor
  · rintro ((hq' | hr') | (hret | hrl | hql))
    · exact (hQ.mp (Or.inl hq')).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr ∘ hdlt.mpr ∘ Or.inr)
    · exact (hR.mp (Or.inl hr')).elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr ∘ hdlt.mpr ∘ Or.inl)
    · exact Or.inr (Or.inl hret)
    · exact (hR.mp (Or.inr hrl)).elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr ∘ hdlt.mpr ∘ Or.inl)
    · exact (hQ.mp (Or.inr hql)).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr ∘ hdlt.mpr ∘ Or.inr)
  · rintro ((hq | hr) | hret | hd)
    · exact (hQ.mpr (Or.inl hq)).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
    · exact (hR.mpr (Or.inl hr)).elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inl hret)
    · exact (hdlt.mp hd).elim
        (fun hw => (hR.mpr (Or.inr hw)).elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inl))
        (fun hqb => (hQ.mpr (Or.inr hqb)).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))

private theorem qp_divrem_ctx_dispatch {ctx pool arena a b : BitVec 64}
    {st stF : PoolState} {ar' : ArenaState} {A B : FmpqPoly}
    {allocA allocB : Nat} {dA dB : BitVec 64 → Prop} {P R : Mem 64 → Prop} {mF : Mem 64}
    (hExt0F : st.Extends stF)
    (hmF : (BiPool.At pool stF ⋆ FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ P ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF) :
    (FlintPolyCtxPtrs ctx pool arena stF ar' ⋆ P ⋆ WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R) mF := by
  have hmFA := sep_mono (P' := WithDom (FmpqPolyAtCap stF a A allocA) dA)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt0F h.1, h.2⟩)
    (fperm% hmF : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) mF)
  have hmFB := sep_mono (P' := WithDom (FmpqPolyAtCap stF b B allocB) dB)
    (fun _ h => ⟨FmpqPolyAtCap.mono hExt0F h.1, h.2⟩)
    (fperm% hmFA : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) mF)
  have hctxF := qp_ctxPtrs_pack (fperm% hmFB :
    (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
     FlintArenaAt arena ar' ⋆ _) mF)
  fperm hctxF

private theorem qp_divrem_can_dispatch {ctx pool arena q r a b : BitVec 64}
    {st stF : PoolState} {ar' : ArenaState} {Qp Rp A B : FmpqPoly}
    {allocQ' allocR' allocA allocB : Nat} {dQ' dR' dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mF : Mem 64} (hExt0F : st.Extends stF)
    (hmF : (BiPool.At pool stF ⋆ FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptAtCap stF q Qp allocQ' dQ' ⋆
      FmpqPolyOptAtCap stF r Rp allocR' dR' ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF) :
    (FlintPolyCtxPtrs ctx pool arena stF ar' ⋆ FmpqPolyOptAtCap stF q Qp allocQ' dQ' ⋆
     FmpqPolyOptAtCap stF r Rp allocR' dR' ⋆ WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R) mF := by
  have h := qp_divrem_ctx_dispatch (P := FmpqPolyOptAtCap stF q Qp allocQ' dQ' ⋆
    FmpqPolyOptAtCap stF r Rp allocR' dR') hExt0F (fperm% hmF :
      (BiPool.At pool stF ⋆ FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ (FmpqPolyOptAtCap stF q Qp allocQ' dQ' ⋆
       FmpqPolyOptAtCap stF r Rp allocR' dR') ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF)
  fperm h

private theorem qp_divrem_fail_dispatch {ctx pool arena q r a b : BitVec 64}
    {st stF : PoolState} {ar' : ArenaState} {A B : FmpqPoly}
    {allocQ' allocR' allocA allocB : Nat} {dQ' dR' dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mF : Mem 64} (hExt0F : st.Extends stF)
    (hmF : (BiPool.At pool stF ⋆ FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptSlotCap q allocQ' dQ' ⋆
      FmpqPolyOptSlotCap r allocR' dR' ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF) :
    (FlintPolyCtxPtrs ctx pool arena stF ar' ⋆ FmpqPolyOptSlotCap q allocQ' dQ' ⋆
     FmpqPolyOptSlotCap r allocR' dR' ⋆ WithDom (FmpqPolyAtCap stF a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap stF b B allocB) dB ⋆ R) mF := by
  have h := qp_divrem_ctx_dispatch (P := FmpqPolyOptSlotCap q allocQ' dQ' ⋆
    FmpqPolyOptSlotCap r allocR' dR') hExt0F (fperm% hmF :
      (BiPool.At pool stF ⋆ FlintArenaAt arena ar' ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ (FmpqPolyOptSlotCap q allocQ' dQ' ⋆
       FmpqPolyOptSlotCap r allocR' dR') ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF)
  fperm h

private theorem qp_divrem_optAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqPolyOptAtCap st p P alloc dP ⋆ R) m) : (FmpqPolyOptSlotCap p alloc dP ⋆ R) m := by
  by_cases hp : p = 0#64
  · subst hp; unfold FmpqPolyOptAtCap at hm; unfold FmpqPolyOptSlotCap; simpa using hm
  · rw [qp_divrem_opt_at_some hp] at hm; rw [qp_divrem_opt_slot_some hp]
    exact withDom_mono_pred (fun _ h => fmpqPolyAtCap_to_slotCap h) hm
private theorem qp_divrem_optAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (hm : (FmpqPolyOptAtCap st p P alloc dP ⋆ R) m) :
    (FmpqPolyOptAtCap st' p P alloc dP ⋆ R) m := by
  by_cases hp : p = 0#64
  · subst hp; unfold FmpqPolyOptAtCap at hm ⊢; simpa using hm
  · rw [qp_divrem_opt_at_some hp] at hm ⊢
    exact withDom_mono_pred (fun _ h => FmpqPolyAtCap.mono hExt h) hm

private theorem qp_divrem_steal_slot {st : PoolState} {p buf c0 hd0 sdH : BitVec 64}
    {zs : FmpzPoly} {sd : Int} {n0 plen bufLen alloc : Nat}
    {srcH ws0 : List (BitVec 64)} {dOld : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hpNe : p ≠ 0#64) (hsd : sd ≠ 0) (hplen : plen ≤ bufLen) (hbufLt : bufLen < 2 ^ 58)
    (hsrcLen : srcH.length = bufLen) (hzsLen : zs.length = plen)
    (hws0Len : ws0.length = alloc) (halLt : alloc < 2 ^ 58)
    (hden : BigIntListDenotes st (srcH.take plen) zs) (hdd : BigInt.Denotes st sdH sd)
    (hdOld : ∀ k, dOld k ↔ inRange p 32 k ∨ inRange c0 (8 * alloc) k)
    (hm : (cell64 p c0 ⋆ cell64 (p + 8#64) hd0 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 c0 ws0 ⋆ array64 buf srcH ⋆ R) m) :
    let dNew : BitVec 64 → Prop := fun k => inRange p 32 k ∨ inRange buf (8 * bufLen) k
    let dLeft : BitVec 64 → Prop := inRange c0 (8 * alloc)
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p buf) i64 (p + 24#64) ∧
    storeOk (storeMem (storeMem m i64 p buf) i64 (p + 24#64) (BitVec.ofNat 64 bufLen))
      i64 (p + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m i64 p buf) i64 (p + 24#64) (BitVec.ofNat 64 bufLen))
      i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) ∧
    (∀ k, (optDom p dNew k ∨ dLeft k) ↔ (optDom p dOld k ∨ inRange buf (8 * bufLen) k)) ∧
    (WithDom (FmpqPolyRawAtCap st p zs sd bufLen) dNew ⋆ MemDom dLeft ⋆ R)
      (storeMem (storeMem (storeMem (storeMem m i64 p buf) i64 (p + 24#64)
        (BitVec.ofNat 64 bufLen)) i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) sdH) := by
  intro dNew dLeft
  obtain ⟨hstC, hm1⟩ := store_cell64 buf (fperm% hm : (cell64 p c0 ⋆ _) m)
  obtain ⟨hstA, hm2⟩ := store_cell64 (BitVec.ofNat 64 bufLen)
    (fperm% hm1 : (cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ _) (storeMem m i64 p buf))
  obtain ⟨hstL, hm3⟩ := store_cell64 (BitVec.ofNat 64 plen)
    (fperm% hm2 : (cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆ _)
      (storeMem (storeMem m i64 p buf) i64 (p + 24#64) (BitVec.ofNat 64 bufLen)))
  obtain ⟨hstD, hm4⟩ := store_cell64 sdH (fperm% hm3 : (cell64 (p + 8#64) hd0 ⋆ _)
    (storeMem (storeMem (storeMem m i64 p buf) i64 (p + 24#64) (BitVec.ofNat 64 bufLen))
      i64 (p + 16#64) (BitVec.ofNat 64 plen)))
  have hLeft := qp_divrem_array_to_memDom hws0Len (qd_mul8_le halLt)
    (fperm% hm4 : (array64 c0 ws0 ⋆ _)
      (storeMem (storeMem (storeMem (storeMem m i64 p buf) i64 (p + 24#64)
        (BitVec.ofNat 64 bufLen)) i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) sdH))
  have hsplit : srcH = srcH.take plen ++ srcH.drop plen := (List.take_append_drop plen srcH).symm
  have hplSrc : plen ≤ srcH.length := hsrcLen.symm ▸ hplen
  have hpack := fmpqPolyRawAtCap_withDom_pack (st := st) (p := p) (cPtr := buf) (hd := sdH)
    (cs := zs) (den := sd) (hs := srcH.take plen) (tail := srcH.drop plen)
    (alloc := bufLen) (D := dNew) (R := MemDom dLeft ⋆ R)
    (m := storeMem (storeMem (storeMem (storeMem m i64 p buf) i64 (p + 24#64)
      (BitVec.ofNat 64 bufLen)) i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) sdH)
    hsd (by rw [List.length_take_of_le hplSrc, hzsLen])
    (by rw [List.length_take_of_le hplSrc, List.length_drop, Nat.add_sub_of_le hplSrc, hsrcLen])
    hbufLt hden hdd (fun _ => Iff.rfl)
    (by rw [← hsplit, hzsLen]; fperm hLeft)
  refine ⟨hstC, hstA, hstL, hstD, fun k => ?_, fperm% hpack⟩
  rw [qd_optDom_ne hpNe, qd_optDom_ne hpNe, hdOld k]
  dsimp only [dNew, dLeft]; rw [or_assoc, @or_comm (inRange buf (8 * bufLen) k), ← or_assoc]

private theorem qp_divrem_copy_slot {st : PoolState} {p buf c0 hd0 sdH : BitVec 64}
    {zs : FmpzPoly} {sd : Int} {n0 plen bufLen alloc : Nat}
    {srcH wsK : List (BitVec 64)} {dOld : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hsd : sd ≠ 0) (hplen : plen ≤ bufLen) (hbufLt : bufLen < 2 ^ 58)
    (hsrcLen : srcH.length = bufLen) (hzsLen : zs.length = plen)
    (hwsLen : wsK.length = alloc) (halGe : plen ≤ alloc) (halLt : alloc < 2 ^ 58)
    (htk : wsK.take plen = srcH.take plen)
    (hden : BigIntListDenotes st (srcH.take plen) zs) (hdd : BigInt.Denotes st sdH sd)
    (hdOld : ∀ k, dOld k ↔ inRange p 32 k ∨ inRange c0 (8 * alloc) k)
    (hm : (cell64 p c0 ⋆ cell64 (p + 8#64) hd0 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 c0 wsK ⋆ array64 buf srcH ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    storeOk (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) ∧
    (WithDom (FmpqPolyRawAtCap st p zs sd alloc) dOld ⋆ MemDom (inRange buf (8 * bufLen)) ⋆ R)
      (storeMem (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) sdH) := by
  obtain ⟨hstL, hm1⟩ := store_cell64 (BitVec.ofNat 64 plen)
    (fperm% hm : (cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆ _) m)
  obtain ⟨hstD, hm2⟩ := store_cell64 sdH
    (fperm% hm1 : (cell64 (p + 8#64) hd0 ⋆ _) (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 plen)))
  have hLeft := qp_divrem_array_to_memDom hsrcLen (qd_mul8_le hbufLt)
    (fperm% hm2 : (array64 buf srcH ⋆ _)
      (storeMem (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) sdH))
  have hsplit : wsK = wsK.take plen ++ wsK.drop plen := (List.take_append_drop plen wsK).symm
  have hplWs : plen ≤ wsK.length := hwsLen.symm ▸ halGe
  have hpack := fmpqPolyRawAtCap_withDom_pack (st := st) (p := p) (cPtr := c0) (hd := sdH)
    (cs := zs) (den := sd) (hs := wsK.take plen) (tail := wsK.drop plen)
    (alloc := alloc) (D := dOld) (R := MemDom (inRange buf (8 * bufLen)) ⋆ R)
    (m := storeMem (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 plen)) i64 (p + 8#64) sdH)
    hsd (by rw [htk, List.length_take_of_le (hsrcLen.symm ▸ hplen), hzsLen])
    (by rw [List.length_take_of_le hplWs, List.length_drop, Nat.add_sub_of_le hplWs, hwsLen])
    halLt (by rw [htk]; exact hden) hdd hdOld
    (by rw [← hsplit, hzsLen]; fperm hLeft)
  exact ⟨hstL, hstD, fperm% hpack⟩

private theorem qp_divrem_alloc1 {arena w : BitVec 64} {ar : ArenaState} {lenA : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    (harWf : ar.Wf) (_hlenA : 1 ≤ lenA) (hltA : lenA < 2 ^ 58)
    (hwRes : (w = 0#64 ∧ (FlintArenaAt arena ar.clearRetired ⋆ R) m1) ∨
      (w = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top ∧ w ≠ 0#64 ∧
       8 * lenA ≤ ar.clearRetired.cap - ar.clearRetired.top ∧
       (ar.clearRetired.bump (8 * lenA)).Wf ∧
       ar.clearRetired.Extends (ar.clearRetired.bump (8 * lenA)) ∧
       (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA)) ⋆ region w (8 * lenA) ⋆ R) m1)) :
    ∃ (ar1 : ArenaState) (dW : BitVec 64 → Prop),
      ar1.Wf ∧ ar1.bufPtr = ar.bufPtr ∧ ar1.cap = ar.cap ∧ ar.top ≤ ar1.top ∧
      ar1.retired = (fun _ => False) ∧
      (∀ k, dW k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) ∧
      (w ≠ 0#64 → w = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
        ar1 = ar.clearRetired.bump (8 * lenA) ∧ 8 * lenA ≤ ar.cap - ar.top) ∧
      (FlintArenaAt arena ar1 ⋆ MemDom dW ⋆ R) m1 := by
  rcases hwRes with ⟨rfl, hm1⟩ | ⟨hwEq, _, hleW, hwfW, _, hm1⟩
  · refine ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired harWf, rfl, rfl,
      Nat.le_refl _, rfl, fun k => by simp [inRange, ArenaState.clearRetired],
      fun h => absurd rfl h, ?_⟩
    rw [memDom_empty]; fperm hm1
  · refine ⟨ar.clearRetired.bump (8 * lenA), inRange w (8 * lenA), hwfW, rfl, rfl,
      Nat.le_add_right _ _, rfl,
      fun k => by rw [hwEq]; simp [ArenaState.clearRetired, ArenaState.bump],
      fun _ => ⟨hwEq, rfl, hleW⟩, ?_⟩
    rw [← region_eq_memDom (qd_mul8_le hltA)]; fperm hm1

private theorem qp_divrem_alloc2 {arena w qbuf : BitVec 64} {ar ar1 : ArenaState}
    {lenA lenQ : Nat} {dW : BitVec 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    (harWf : ar.Wf) (har1Wf : ar1.Wf) (hltQ : lenQ < 2 ^ 58)
    (hbuf1 : ar1.bufPtr = ar.bufPtr) (hcap1 : ar1.cap = ar.cap)
    (htop1 : ar.top ≤ ar1.top) (hret1 : ar1.retired = (fun _ => False))
    (hdW : ∀ k, dW k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hwOk : w ≠ 0#64 → w = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
      ar1 = ar.clearRetired.bump (8 * lenA) ∧ 8 * lenA ≤ ar.cap - ar.top)
    (hqRes : (qbuf = 0#64 ∧ (FlintArenaAt arena ar1 ⋆ (MemDom dW ⋆ R)) m2) ∨
      (qbuf = ar1.bufPtr + BitVec.ofNat 64 ar1.top ∧ qbuf ≠ 0#64 ∧
       8 * lenQ ≤ ar1.cap - ar1.top ∧ (ar1.bump (8 * lenQ)).Wf ∧
       ar1.Extends (ar1.bump (8 * lenQ)) ∧
       (FlintArenaAt arena (ar1.bump (8 * lenQ)) ⋆ region qbuf (8 * lenQ) ⋆ (MemDom dW ⋆ R)) m2)) :
    ∃ (ar2 : ArenaState) (dQbuf : BitVec 64 → Prop),
      ar2.Wf ∧ ar2.bufPtr = ar.bufPtr ∧ ar2.cap = ar.cap ∧ ar.top ≤ ar2.top ∧
      ar2.retired = (fun _ => False) ∧
      (∀ k, (dW k ∨ dQbuf k) ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) k) ∧
      (w ≠ 0#64 → qbuf ≠ 0#64 →
        w = ar.bufPtr + BitVec.ofNat 64 ar.top ∧
        qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA) ∧
        ar2 = ar.clearRetired.bump (8 * lenA + 8 * lenQ) ∧
        8 * lenA + 8 * lenQ ≤ ar.cap - ar.top ∧
        (∀ k, dW k ↔ inRange w (8 * lenA) k) ∧
        (∀ k, dQbuf k ↔ inRange qbuf (8 * lenQ) k)) ∧
      (FlintArenaAt arena ar2 ⋆ MemDom dW ⋆ MemDom dQbuf ⋆ R) m2 := by
  rcases hqRes with ⟨rfl, hm2⟩ | ⟨hqEq, _, hleQ, hwfQ, _, hm2⟩
  · refine ⟨ar1, fun _ => False, har1Wf, hbuf1, hcap1, htop1, hret1,
      fun k => by simp [hdW k], fun _ h => absurd rfl h, ?_⟩
    rw [memDom_empty]; fperm hm2
  · refine ⟨ar1.bump (8 * lenQ), inRange qbuf (8 * lenQ), hwfQ, hbuf1, hcap1,
      Nat.le_trans htop1 (Nat.le_add_right _ _), hret1, fun k => ?_, fun hwNe _ => ?_, ?_⟩
    · have htopLeCap : ar1.top ≤ ar.cap := hcap1 ▸ har1Wf.1
      have hfit : (ar1.top - ar.top) + 8 * lenQ ≤ 2 ^ 64 :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt
          (Nat.add_le_add (Nat.le_trans (Nat.sub_le ar1.top ar.top) htopLeCap) (Nat.le_refl _))
          (Nat.lt_trans (Nat.add_lt_add harWf.2.1
            (Nat.mul_lt_mul_of_pos_left hltQ (by decide : 0 < 8))) (by decide)))
      rw [hdW k, hqEq, hbuf1]
      have hptr : ar.bufPtr + BitVec.ofNat 64 ar1.top =
          ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (ar1.top - ar.top) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le htop1]
      rw [hptr, ← inRange_add_iff hfit]
      dsimp only [ArenaState.bump]
      rw [← Nat.sub_add_comm htop1]
    · obtain ⟨hwEq, rfl, hleW⟩ := hwOk hwNe
      have hbEq : (ar.clearRetired.bump (8 * lenA)).bump (8 * lenQ) =
          ar.clearRetired.bump (8 * lenA + 8 * lenQ) := by
        simp [ArenaState.bump, Nat.add_assoc]
      have hleBoth : 8 * lenA + 8 * lenQ ≤ ar.cap - ar.top := by
        dsimp only [ArenaState.bump, ArenaState.clearRetired] at hleQ
        rw [← Nat.sub_sub] at hleQ
        have h1 := Nat.add_le_add_left hleQ (8 * lenA); rwa [Nat.add_sub_of_le hleW] at h1
      refine ⟨hwEq, by rw [hqEq]; rfl, hbEq, hleBoth,
        fun k => by rw [hdW k, hwEq]; simp [ArenaState.bump, ArenaState.clearRetired],
        fun _ => Iff.rfl⟩
    · rw [← region_eq_memDom (qd_mul8_le hltQ)]; fperm hm2

/-! ## 2. Modular Continuation-Passing Sub-Block WP Lemmas -/

private abbrev qdBin (op : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i64]) := Expr.let_ (Op.mk op (a, b, ())) k
private abbrev qdCmp (op : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i64]) :=
  Expr.let_ (Op.mk (OpCode.cmp op i64 Ty.bool rfl) (a, b, ())) k
private abbrev qdIdxLd (buf idx : Val i64) (k : Val i64 → Expr Val Cont [i64]) :=
  qdBin (OpCode.mul i64) (Arg.var idx) (Arg.imm 8) fun po =>
  qdBin (OpCode.add i64) (Arg.var buf) (Arg.var po.fst) fun pa => Expr.load i64 (Arg.var pa.fst) k
private abbrev qdIdxSt (buf idx : Val i64) (v : Arg Val i64) (k : Expr Val Cont [i64]) :=
  qdBin (OpCode.mul i64) (Arg.var idx) (Arg.imm 8) fun po =>
  qdBin (OpCode.add i64) (Arg.var buf) (Arg.var po.fst) fun pa =>
  Expr.store (t := i64) v (Arg.var pa.fst) k
private abbrev qdOffSt (p : Val i64) (off : BitVec 64) (v : Arg Val i64)
    (k : Expr Val Cont [i64]) :=
  qdBin (OpCode.add i64) (Arg.var p) (Arg.imm off) fun pa =>
    Expr.store (t := i64) v (Arg.var pa.fst) k
private abbrev qdOomRet (arena savedTop : Val i64) :=
  qdOffSt arena 8 (Arg.var savedTop) (Expr.ret (Arg.imm 0, ()))
private abbrev qdGrp0 (body : Expr Val Cont [i64]) (k : Cont [] → Expr Val Cont [i64]) :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => body) Blocks.nil) fun J => k J.fst
private abbrev qdGrp1 (body : Val i64 × Unit → Expr Val Cont [i64])
    (k : Cont [i64] → Expr Val Cont [i64]) :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons body Blocks.nil) fun J => k J.fst
private abbrev qdGrp2 (body : Tup Val [i64, i64] → Expr Val Cont [i64])
    (k : Cont [i64, i64] → Expr Val Cont [i64]) :=
  Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons body Blocks.nil) fun J => k J.fst

private noncomputable def divremScaleArrExpr (pool arena savedTop buf lim fac : Val i64)
    (kNext : Val i64 → Expr Val Cont [i64]) (idx0Arg : Arg Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p =>
      qdCmp CmpOp.ult (Arg.var p.fst) (Arg.var lim) fun pc =>
      Expr.jnz (Arg.var pc.fst)
        (qdGrp0 (qdBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1) fun p1 =>
            Expr.jump Js.fst (Arg.var p1.fst, ())) fun Jn =>
          qdIdxLd buf p.fst fun ld =>
          qdCmp CmpOp.ne (Arg.var ld) (Arg.imm 1) fun pnz =>
          Expr.jnz (Arg.var pnz.fst)
            (qdIdxLd buf p.fst fun ld2 =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
               (Arg.var pool, Arg.var ld2, Arg.var fac, ()) fun pr =>
             qdCmp CmpOp.eq (Arg.var pr.fst) (Arg.imm 0) fun poom =>
             Expr.jnz (Arg.var poom.fst) (qdOomRet arena savedTop)
               (qdIdxSt buf p.fst (Arg.var pr.fst) (Expr.jump Jn ())))
            (Expr.jump Jn ()))
        (kNext p.fst)) Blocks.nil)
    fun Js => Expr.jump Js.fst (idx0Arg, ())

private theorem divrem_scale_arr_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    {pool arena savedTop buf lim fac : Val i64} {idx0Arg : Arg Val i64}
    {st0 : PoolState} {facZ : Int} {bufLen : Nat}
    {arrH0 : List (BitVec 64)} {arrZ0 : FmpzPoly} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kNext : Val i64 → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hfac : BigInt.Denotes st0 fac facZ)
    (hlo : idx0Arg.val.toNat ≤ lim.toNat) (hhi : lim.toNat ≤ bufLen) (hlt : bufLen < 2 ^ 58)
    (hHlen : arrH0.length = bufLen) (hZlen : arrZ0.length = bufLen)
    (hden0 : BigIntListDenotes st0 arrH0 arrZ0)
    (hm0 : (BiPool.At pool st0 ⋆ array64 buf arrH0 ⋆ R) m0)
    (hFail : ∀ {stF : PoolState} {arrHF : List (BitVec 64)} {mF : Mem 64},
      stF.Wf → st0.Extends stF → arrHF.length = bufLen →
      (BiPool.At pool stF ⋆ array64 buf arrHF ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hNext : ∀ (stE : PoolState) (arrHE : List (BitVec 64)) (arrZE : FmpzPoly) (idxE : Val i64)
      (mE : Mem 64),
      stE.Wf → st0.Extends stE → idxE.toNat = lim.toNat →
      arrHE.length = bufLen → arrZE.length = bufLen → BigIntListDenotes stE arrHE arrZE →
      (∀ t, t < bufLen → arrZE.getD t 0 =
        if idx0Arg.val.toNat ≤ t ∧ t < lim.toNat then arrZ0.getD t 0 * facZ else arrZ0.getD t 0) →
      (BiPool.At pool stE ⋆ array64 buf arrHE ⋆ R) mE →
      wp Γ Q X (kNext idxE) mE) :
    wp Γ Q X (divremScaleArrExpr pool arena savedTop buf lim fac kNext idx0Arg) m0 := by
  let idx0 := idx0Arg.val
  dsimp only [divremScaleArrExpr, qdBin, qdCmp, qdIdxLd, qdIdxSt, qdOffSt, qdOomRet, qdGrp0]
  fwhile_vars (μ := fun idx => lim.toNat - idx.toNat)
    (inv := fun idx mi =>
      ∃ (sti : PoolState) (arrHi : List (BitVec 64)) (arrZi : FmpzPoly),
        sti.Wf ∧ st0.Extends sti ∧ idx0.toNat ≤ idx.toNat ∧ idx.toNat ≤ lim.toNat ∧
        arrHi.length = bufLen ∧ arrZi.length = bufLen ∧ BigIntListDenotes sti arrHi arrZi ∧
        (∀ t, t < bufLen → arrZi.getD t 0 =
          if idx0.toNat ≤ t ∧ t < idx.toNat then arrZ0.getD t 0 * facZ else arrZ0.getD t 0) ∧
        (BiPool.At pool sti ⋆ array64 buf arrHi ⋆ R) mi)
  · rintro ⟨sti, arrHi, arrZi, hwfI, hExt0I, hilo, hihi, hHL, hZL, hdenI, hgetI, hmi⟩
    fbranch hilt hige
    · have hiB : idx.toNat < bufLen := Nat.lt_of_lt_of_le hilt hhi
      have hiLt : idx.toNat < arrHi.length := hHL.symm ▸ hiB
      have hiZ : idx.toNat < arrZi.length := hZL.symm ▸ hiB
      have hcurDen : BigInt.Denotes sti (arrHi[idx.toNat]'hiLt) (arrZ0.getD idx.toNat 0) := by
        have h1 := BigIntListDenotes.getElem hdenI idx.toNat hiLt hiZ
        have h2 := hgetI idx.toNat hiB
        have hnot : ¬ (idx0.toNat ≤ idx.toNat ∧ idx.toNat < idx.toNat) :=
          fun h => Nat.lt_irrefl _ h.2
        simp only [hnot, ↓reduceIte] at h2
        rw [← list_getD_lt hiZ, h2] at h1; exact h1
      have hi1 := qp_bv_succ_toNat (x := idx) (Nat.lt_of_le_of_lt hiB (qd_lt64 hlt))
      refine wp_join_state0 (α := Unit) (fun _ mN =>
        ∃ (stN : PoolState) (arrHN : List (BitVec 64)) (arrZN : FmpzPoly),
          stN.Wf ∧ st0.Extends stN ∧ arrHN.length = bufLen ∧ arrZN.length = bufLen ∧
          BigIntListDenotes stN arrHN arrZN ∧
          (∀ t, t < bufLen → arrZN.getD t 0 =
            if idx0.toNat ≤ t ∧ t < idx.toNat + 1 then arrZ0.getD t 0 * facZ else arrZ0.getD t 0) ∧
          (BiPool.At pool stN ⋆ array64 buf arrHN ⋆ R) mN)
        (fun _ _ mN ⟨stN, arrHN, arrZN, hwfN, hExt0N, hHNL, hZNL, hdenN, hgetN, hmN⟩ => by
          fsteps_straight; exact hBack (idx + 1#64) mN (by rw [hi1]; exact qd_sub_dec hilt)
            ⟨stN, arrHN, arrZN, hwfN, hExt0N, by rw [hi1]; exact Nat.le_succ_of_le hilo,
              by rw [hi1]; exact hilt, hHNL, hZNL, hdenN, by simpa [hi1] using hgetN, hmN⟩)
        (fun Jn hJn => ?_)
      fsteps_straight; refine wp_ld (qp_array64_load_idx hiLt (fperm% hmi)) ?_; fsteps_straight
      fbranch hnz hz
      · fsteps_straight; refine wp_ld (qp_array64_load_idx hiLt (fperm% hmi)) ?_
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨sti, arrZ0.getD idx.toNat 0, facZ, _, hwfI, hcurDen,
          BigInt.Denotes.mono hExt0I hfac, fperm% hmi, ?_⟩
        dsimp only; intro scH st1 m1 hwf1 hExtI1 hscRes hm1
        have hExt01 := PoolState.Extends.trans hExt0I hExtI1
        fbranch hoom hok
        · obtain ⟨hstT, hret⟩ := hFail (mF := m1) hwf1 hExt01 hHL (fperm% hm1)
          exact wp_ret_store_off hstT hret
        have hscDen := hscRes.resolve_left hok
        obtain ⟨hstA, hm2⟩ := qp_array64_store_idx (i := idx) (v := scH) hiLt
          (fperm% hm1 : (array64 buf arrHi ⋆ _) m1)
        fsteps_straight; refine wp_st hstA ?_; fsteps_straight
        refine hJn () _ ⟨st1, arrHi.set idx.toNat scH,
          arrZi.set idx.toNat (arrZ0.getD idx.toNat 0 * facZ), hwf1, hExt01, by simp [hHL],
          by simp [hZL], qp_divrem_set_denotes hExtI1 hdenI hscDen (hHL.trans hZL.symm),
          fun t ht => ?_, fperm% hm2⟩
        rw [qp_divrem_list_set_getD hiZ]; by_cases hteq : t = idx.toNat
        · subst hteq; simp only [hilo, Nat.lt_succ_self, and_self, ↓reduceIte]
        · simp only [hteq, ↓reduceIte, hgetI t ht, qd_and_lt_succ_iff hteq]
      · have h0 : arrZ0.getD idx.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hcurDen).mp hz
        fsteps_straight; refine hJn () mi ⟨sti, arrHi, arrZi, hwfI, hExt0I, hHL, hZL, hdenI,
          fun t ht => ?_, hmi⟩
        rw [hgetI t ht]; by_cases hteq : t = idx.toNat
        · subst hteq; simp only [hilo, Nat.lt_irrefl, Nat.lt_succ_self, and_false, and_self,
            h0, Int.zero_mul, ↓reduceIte]
        · simp only [qd_and_lt_succ_iff hteq]
    · have hiEq : idx.toNat = lim.toNat := Nat.le_antisymm hihi hige
      exact hNext sti arrHi arrZi idx mi hwfI hExt0I hiEq hHL hZL hdenI
        (by simpa [hiEq] using hgetI) hmi
  · fsteps_straight; exact hJ idx0 m0 ⟨st0, arrH0, arrZ0, hwf0, PoolState.Extends.refl st0,
      Nat.le_refl _, hlo, hHlen, hZlen, hden0, fun t _ => by
        have hnot : ¬ (idx0.toNat ≤ t ∧ t < idx0.toNat) := fun h => Nat.not_lt.mpr h.1 h.2
        simp only [hnot, ↓reduceIte], hm0⟩

private noncomputable def divremWLoop2Expr
    (pool arena savedTop w b lenB lb k' c steps : Val i64)
    (Jstep : Cont [i64, i64]) (i0 : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun p =>
      qdBin (OpCode.add i64) (Arg.var k') (Arg.var lenB) fun p1 =>
      qdBin (OpCode.sub i64) (Arg.var p1.fst) (Arg.imm 1) fun p2 =>
      qdCmp CmpOp.ult (Arg.var p.fst) (Arg.var p2.fst) fun pc =>
      Expr.jnz (Arg.var pc.fst)
        (qdGrp1 (fun pt1 =>
            qdCmp CmpOp.eq (Arg.var pt1.fst) (Arg.imm 0) fun po1 =>
            Expr.jnz (Arg.var po1.fst) (qdOomRet arena savedTop)
              (Expr.load i64 (Arg.var b) fun cB =>
               qdBin (OpCode.sub i64) (Arg.var p.fst) (Arg.var k') fun pd =>
               qdIdxLd cB pd.fst fun bi =>
               qdGrp1 (fun pt2 =>
                   qdCmp CmpOp.eq (Arg.var pt2.fst) (Arg.imm 0) fun po2 =>
                   Expr.jnz (Arg.var po2.fst) (qdOomRet arena savedTop)
                     (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_sub"
                       (Arg.var pool, Arg.var pt1.fst, Arg.var pt2.fst, ()) fun pdiff =>
                      qdCmp CmpOp.eq (Arg.var pdiff.fst) (Arg.imm 0) fun po3 =>
                      Expr.jnz (Arg.var po3.fst) (qdOomRet arena savedTop)
                        (qdIdxSt w p.fst (Arg.var pdiff.fst)
                          (qdBin (OpCode.add i64) (Arg.var p.fst) (Arg.imm 1) fun pn =>
                           Expr.jump Js.fst (Arg.var pn.fst, ()))))) fun Jt2 =>
                   qdCmp CmpOp.eq (Arg.var bi) (Arg.imm 1) fun pb0 =>
                   Expr.jnz (Arg.var pb0.fst) (Expr.jump Jt2 (Arg.imm 1, ()))
                     (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                       (Arg.var pool, Arg.var c, Arg.var bi, ()) fun pm2 =>
                      Expr.jump Jt2 (Arg.var pm2.fst, ())))) fun Jt1 =>
            qdIdxLd w p.fst fun wi =>
            qdCmp CmpOp.eq (Arg.var wi) (Arg.imm 1) fun pw0 =>
            Expr.jnz (Arg.var pw0.fst) (Expr.jump Jt1 (Arg.imm 1, ()))
              (qdIdxLd w p.fst fun wi2 =>
               Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                 (Arg.var pool, Arg.var wi2, Arg.var lb, ()) fun pm1 =>
               Expr.jump Jt1 (Arg.var pm1.fst, ())))
        (qdBin (OpCode.add i64) (Arg.var k') (Arg.var lenB) fun pe1 =>
         qdBin (OpCode.sub i64) (Arg.var pe1.fst) (Arg.imm 1) fun pe2 =>
         qdIdxSt w pe2.fst (Arg.imm 1)
           (qdBin (OpCode.add i64) (Arg.var steps) (Arg.imm 1) fun pst =>
            Expr.jump Jstep (Arg.var p.fst, Arg.var pst.fst, ())))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var i0, ())

private theorem divrem_wloop2_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hSub : Γ.Has "bi_sub" biSubOomSpec)
    {pool arena savedTop w b lb k' c steps i0 : Val i64} {Jstep : Cont [i64, i64]}
    {st st0 : PoolState} {csB wZ wZ0 : FmpzPoly} {B : FmpqPoly}
    {db lenA allocB : Nat} {dB : BitVec 64 → Prop} {wH0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hwf0 : st0.Wf) (hExtInit : st.Extends st0)
    (hdb : 0 < db) (hnB : zPolyIsNormal csB) (hzB : csB = [] → db = 1)
    (hgB : csB ≠ [] → Nat.gcd (zPolyContent csB) db = 1) (hPB : B = qPolyOfZPoly csB db)
    (hBpos : 1 ≤ csB.length) (hltA : lenA < 2 ^ 58) (hkb : k'.toNat + csB.length ≤ lenA)
    (hi0Eq : i0.toNat = k'.toNat)
    (hlbDen : BigInt.Denotes st0 lb (csB.getD (csB.length - 1) 0))
    (hcDen : BigInt.Denotes st0 c (wZ.getD (k'.toNat + csB.length - 1) 0))
    (hwHL : wH0.length = lenA) (hwZL : wZ0.length = lenA) (_hwZLen : wZ.length = lenA)
    (hwDen0 : BigIntListDenotes st0 wH0 wZ0)
    (hwGet0 : ∀ t, t < lenA → wZ0.getD t 0 =
      if t < k'.toNat then wZ.getD t 0 * csB.getD (csB.length - 1) 0 else wZ.getD t 0)
    (hwDegL : ∀ t, k'.toNat + csB.length ≤ t → wZ.getD t 0 = 0)
    (hm0 : (BiPool.At pool st0 ⋆ array64 w wH0 ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m0)
    (hFail : ∀ {stF : PoolState} {wHF : List (BitVec 64)} {mF : Mem 64},
      stF.Wf → st0.Extends stF → wHF.length = lenA →
      (BiPool.At pool stF ⋆ array64 w wHF ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hDone : ∀ (stE : PoolState) (wHE : List (BitVec 64)) (wZE : FmpzPoly) (iEnd : Val i64)
      (mE : Mem 64),
      stE.Wf → st0.Extends stE → wHE.length = lenA → wZE.length = lenA →
      BigIntListDenotes stE wHE wZE →
      (∀ t, t < lenA → wZE.getD t 0 =
        if t < k'.toNat then wZ.getD t 0 * csB.getD (csB.length - 1) 0
        else if t < k'.toNat + csB.length - 1 then
          wZ.getD t 0 * csB.getD (csB.length - 1) 0 -
            wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (t - k'.toNat) 0
        else 0) →
      (BiPool.At pool stE ⋆ array64 w wHE ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mE →
      Jstep (iEnd, steps + 1#64, ()) mE) :
    wp Γ Q X (divremWLoop2Expr pool arena savedTop w b (BitVec.ofNat 64 csB.length) lb k' c steps
      Jstep i0) m0 := by
  have hidxN : (k' + BitVec.ofNat 64 csB.length - 1).toNat = k'.toNat + csB.length - 1 :=
    qd_bv_add_sub1 hBpos hkb hltA
  have hkbGe1 : 1 ≤ k'.toNat + csB.length := Nat.le_trans hBpos (Nat.le_add_left _ _)
  have hkbSubA : k'.toNat + csB.length - 1 < lenA := qd_sub1_lt hkbGe1 hkb
  dsimp only [divremWLoop2Expr, qdBin, qdCmp, qdIdxLd, qdIdxSt, qdOffSt, qdOomRet, qdGrp1]
  fwhile_vars (μ := fun ii => k'.toNat + csB.length - 1 - ii.toNat)
    (inv := fun ii mii =>
      ∃ (st2 : PoolState) (wH2 : List (BitVec 64)) (wZ2 : FmpzPoly),
        st2.Wf ∧ st0.Extends st2 ∧ k'.toNat ≤ ii.toNat ∧ ii.toNat ≤ k'.toNat + csB.length - 1 ∧
        wH2.length = lenA ∧ wZ2.length = lenA ∧ BigIntListDenotes st2 wH2 wZ2 ∧
        (∀ t, t < lenA → wZ2.getD t 0 =
          if t < k'.toNat then wZ.getD t 0 * csB.getD (csB.length - 1) 0
          else if t < ii.toNat then
            wZ.getD t 0 * csB.getD (csB.length - 1) 0 -
              wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (t - k'.toNat) 0
          else wZ.getD t 0) ∧
        (BiPool.At pool st2 ⋆ array64 w wH2 ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mii)
  · rintro ⟨st2, wH2, wZ2, hwf2, hExt02, hiilo, hiihi, hwH2L, hwZ2L, hwDen2, hwGet2, hmii⟩
    fbranch hiilt hiige
    · rw [hidxN] at hiilt
      have hiiA : ii.toNat < lenA := Nat.lt_trans hiilt hkbSubA
      have hiiLt : ii.toNat < wH2.length := hwH2L.symm ▸ hiiA
      have hiiZ : ii.toNat < wZ2.length := hwZ2L.symm ▸ hiiA
      have hwiiDen : BigInt.Denotes st2 (wH2[ii.toNat]'hiiLt) (wZ.getD ii.toNat 0) := by
        have h1 := BigIntListDenotes.getElem hwDen2 ii.toNat hiiLt hiiZ
        have h2 := hwGet2 ii.toNat hiiA
        simp only [Nat.not_lt.mpr hiilo, Nat.lt_irrefl, ↓reduceIte] at h2
        rw [← list_getD_lt hiiZ, h2] at h1; exact h1
      refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun t1H mt1 =>
        ∃ stT1 : PoolState, stT1.Wf ∧ st2.Extends stT1 ∧
          (t1H = 0#64 ∨ BigInt.Denotes stT1 t1H
            (wZ.getD ii.toNat 0 * csB.getD (csB.length - 1) 0)) ∧
          (BiPool.At pool stT1 ⋆ array64 w wH2 ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mt1)
        (fun _ t1H mt1 ⟨stT1, hwfT1, hExt2T1, ht1Res, hmt1⟩ => ?_)
        (fun Jt1 hJt1 => ?_)
      · have hExt0T1 := PoolState.Extends.trans hExt02 hExt2T1
        fsteps_straight; fbranch ht1Oom ht1Ok
        · obtain ⟨hstT, hret⟩ := hFail (mF := mt1) hwfT1 hExt0T1 hwH2L (fperm% hmt1)
          exact wp_ret_store_off hstT hret
        have ht1Den := ht1Res.resolve_left ht1Ok
        have hsubN : (ii - k').toNat = ii.toNat - k'.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hiilo)
        have hsubB : ii.toNat - k'.toNat < csB.length :=
          Nat.sub_lt_left_of_lt_add hiilo
            (Nat.lt_of_lt_of_le hiilt (Nat.sub_le _ 1))
        obtain ⟨cB', hBi, hldCB, hldBi, hBiDen⟩ :=
          qp_divrem_atCap_load_coeff (m := mt1) (i := ii - k') (hsubN.symm ▸ hsubB)
            hdb hnB hzB hgB hPB (fperm% hmt1)
        rw [hsubN] at hBiDen
        fsteps_straight; refine wp_ld hldCB ?_; fsteps_straight; refine wp_ld hldBi ?_
        refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun t2H mt2 =>
          ∃ stT2 : PoolState, stT2.Wf ∧ stT1.Extends stT2 ∧
            (t2H = 0#64 ∨ BigInt.Denotes stT2 t2H
              (wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (ii.toNat - k'.toNat) 0)) ∧
            (BiPool.At pool stT2 ⋆ array64 w wH2 ⋆
              WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mt2)
          (fun _ t2H mt2 ⟨stT2, hwfT2, hExtT12, ht2Res, hmt2⟩ => ?_)
          (fun Jt2 hJt2 => ?_)
        · have hExt0T2 := PoolState.Extends.trans hExt0T1 hExtT12
          fsteps_straight; fbranch ht2Oom ht2Ok
          · obtain ⟨hstT, hret⟩ := hFail (mF := mt2) hwfT2 hExt0T2 hwH2L (fperm% hmt2)
            exact wp_ret_store_off hstT hret
          have ht2Den := ht2Res.resolve_left ht2Ok
          refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
          refine ⟨stT2, wZ.getD ii.toNat 0 * csB.getD (csB.length - 1) 0,
            wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (ii.toNat - k'.toNat) 0, _,
            hwfT2, BigInt.Denotes.mono hExtT12 ht1Den, ht2Den, fperm% hmt2, ?_⟩
          dsimp only; intro diffH st3 m3 hwf3 hExtT23 hdiffRes hm3
          have hExt03 := PoolState.Extends.trans hExt0T2 hExtT23
          fbranch hdOom hdOk
          · obtain ⟨hstT, hret⟩ := hFail (mF := m3) hwf3 hExt03 hwH2L (fperm% hm3)
            exact wp_ret_store_off hstT hret
          have hdiffDen := hdiffRes.resolve_left hdOk
          obtain ⟨hstW, hm4⟩ := qp_array64_store_idx (i := ii) (v := diffH) hiiLt
            (fperm% hm3 : (array64 w wH2 ⋆ _) m3)
          have hii1 := qp_bv_succ_toNat (x := ii) (Nat.lt_of_le_of_lt hiiA (qd_lt64 hltA))
          have hExt23 := PoolState.Extends.trans hExt2T1 (PoolState.Extends.trans hExtT12 hExtT23)
          fsteps_straight; refine wp_st hstW ?_; fsteps_straight
          refine hBack (ii + 1#64) _ (by rw [hii1]; exact qd_sub_dec hiilt)
            ⟨st3, wH2.set ii.toNat diffH,
            wZ2.set ii.toNat (wZ.getD ii.toNat 0 * csB.getD (csB.length - 1) 0 -
              wZ.getD (k'.toNat + csB.length - 1) 0 * csB.getD (ii.toNat - k'.toNat) 0),
            hwf3, hExt03, by rw [hii1]; exact Nat.le_succ_of_le hiilo, by rw [hii1]; exact hiilt,
            by simp [hwH2L], by simp [hwZ2L],
            qp_divrem_set_denotes hExt23 hwDen2 hdiffDen (hwH2L.trans hwZ2L.symm), fun t ht => ?_,
            fperm% hm4⟩
          rw [qp_divrem_list_set_getD hiiZ, hii1]; by_cases hteq : t = ii.toNat
          · subst hteq; simp only [Nat.not_lt.mpr hiilo, Nat.lt_succ_self, ↓reduceIte]
          · simp only [hteq, ↓reduceIte, hwGet2 t ht, qd_lt_succ_iff hteq]
        · fsteps_straight; fbranch hbi0 hbiNz
          · have hbiZ0 : csB.getD (ii.toNat - k'.toNat) 0 = 0 :=
              (BigInt.Denotes.eq_one_iff hBiDen).mp hbi0
            fsteps_straight; exact hJt2 1#64 mt1 ⟨stT1, hwfT1, PoolState.Extends.refl stT1,
              Or.inr (by rw [hbiZ0, Int.mul_zero]; exact BigInt.Denotes.zero stT1), hmt1⟩
          · refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨stT1, wZ.getD (k'.toNat + csB.length - 1) 0, csB.getD (ii.toNat - k'.toNat) 0,
              _, hwfT1, BigInt.Denotes.mono hExt0T1 hcDen,
              BigInt.Denotes.mono (PoolState.Extends.trans hExtInit hExt0T1) hBiDen,
              fperm% hmt1, ?_⟩
            dsimp only; intro t2H stT2 mT2 hwfT2 hExtT12 ht2Res hmT2; fsteps_straight
            exact hJt2 t2H mT2 ⟨stT2, hwfT2, hExtT12, ht2Res, fperm% hmT2⟩
      · fsteps_straight; refine wp_ld (qp_array64_load_idx hiiLt (fperm% hmii)) ?_; fsteps_straight
        fbranch hwi0 hwiNz
        · have hwiZ0 : wZ.getD ii.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hwiiDen).mp hwi0
          fsteps_straight; exact hJt1 1#64 mii ⟨st2, hwf2, PoolState.Extends.refl st2,
            Or.inr (by rw [hwiZ0, Int.zero_mul]; exact BigInt.Denotes.zero st2), hmii⟩
        · fsteps_straight; refine wp_ld (qp_array64_load_idx hiiLt (fperm% hmii)) ?_
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, wZ.getD ii.toNat 0, csB.getD (csB.length - 1) 0, _, hwf2, hwiiDen,
            BigInt.Denotes.mono hExt02 hlbDen, fperm% hmii, ?_⟩
          dsimp only; intro t1H stT1 mT1 hwfT1 hExt2T1 ht1Res hmT1; fsteps_straight
          exact hJt1 t1H mT1 ⟨stT1, hwfT1, hExt2T1, ht1Res, fperm% hmT1⟩
    · rw [hidxN] at hiige
      have hiiEq : ii.toNat = k'.toNat + csB.length - 1 := Nat.le_antisymm hiihi hiige
      have hidxLt2 : (k' + BitVec.ofNat 64 csB.length - 1).toNat < wH2.length :=
        hidxN.symm ▸ hwH2L.symm ▸ hkbSubA
      obtain ⟨hstZ, hmEnd⟩ := qp_array64_store_idx
        (i := k' + BitVec.ofNat 64 csB.length - 1) (v := 1#64) hidxLt2
        (fperm% hmii : (array64 w wH2 ⋆ _) mii)
      let wZ3 := wZ2.set (k'.toNat + csB.length - 1) 0
      fsteps_straight; refine wp_st_imm hstZ ?_; fsteps_straight
      refine hDone st2 (wH2.set (k' + BitVec.ofNat 64 csB.length - 1).toNat 1#64)
        wZ3 ii _ hwf2 hExt02 (by simp [hwH2L]) (by simp [wZ3, hwZ2L])
        (by rw [hidxN]
            exact qp_divrem_set_denotes (PoolState.Extends.refl st2) hwDen2
              (BigInt.Denotes.zero st2) (hwH2L.trans hwZ2L.symm)) (fun t ht => ?_) (fperm% hmEnd)
      dsimp only [wZ3]; rw [qp_divrem_list_set_getD (hwZ2L.symm ▸ hkbSubA)]
      by_cases hteq : t = k'.toNat + csB.length - 1
      · subst hteq
        have h1 : ¬ (k'.toNat + csB.length - 1 < k'.toNat) :=
          Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_le_add_left hBpos _))
        simp only [h1, Nat.lt_irrefl, ↓reduceIte]
      · simp only [hteq, ↓reduceIte, hwGet2 t ht, hiiEq]
        by_cases h1 : t < k'.toNat
        · simp only [h1, ↓reduceIte]
        · by_cases h2 : t < k'.toNat + csB.length - 1
          · simp only [h1, h2, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte]
            exact hwDegL t (qd_le_of_sub1_ne hkbGe1 (Nat.le_of_not_lt h2) hteq)
  · fsteps_straight; exact hJ i0 m0 ⟨st0, wH0, wZ0, hwf0, PoolState.Extends.refl st0,
      Nat.le_of_eq hi0Eq.symm,
      hi0Eq.symm ▸ Nat.le_sub_of_add_le (Nat.add_le_add_left hBpos _),
      hwHL, hwZL, hwDen0, fun t ht => by
        rw [hwGet0 t ht, hi0Eq]; by_cases h : t < k'.toNat <;> simp [h], hm0⟩

private noncomputable def divremTrimExpr (buf : Val i64)
    (kNext : Val i64 → Expr Val Cont [i64]) (len0 : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun pl =>
      qdGrp0 (kNext pl.fst) fun Jt =>
        qdCmp CmpOp.ugt (Arg.var pl.fst) (Arg.imm 0) fun pg =>
        Expr.jnz (Arg.var pg.fst)
          (qdBin (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1) fun pm1 =>
           qdIdxLd buf pm1.fst fun ld =>
           qdCmp CmpOp.eq (Arg.var ld) (Arg.imm 1) fun pz =>
           Expr.jnz (Arg.var pz.fst)
             (qdBin (OpCode.sub i64) (Arg.var pl.fst) (Arg.imm 1) fun pm2 =>
              Expr.jump Js.fst (Arg.var pm2.fst, ()))
             (Expr.jump Jt ()))
          (Expr.jump Jt ())) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.var len0, ())

private theorem divrem_trim_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {buf len0 : Val i64} {st : PoolState} {bufH : List (BitVec 64)} {bufZ : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} {kNext : Val i64 → Expr Val Cont [i64]}
    (hHlen : bufH.length = bufZ.length) (hle0 : len0.toNat ≤ bufZ.length)
    (hden : BigIntListDenotes st bufH bufZ)
    (hzero0 : ∀ t, len0.toNat ≤ t → bufZ.getD t 0 = 0)
    (hm : (array64 buf bufH ⋆ R) m)
    (hNext : ∀ l : Val i64, l.toNat ≤ len0.toNat → (∀ t, l.toNat ≤ t → bufZ.getD t 0 = 0) →
      wp Γ Q X (kNext l) m) :
    wp Γ Q X (divremTrimExpr buf kNext len0) m := by
  dsimp only [divremTrimExpr, qdBin, qdCmp, qdIdxLd, qdGrp0]
  fwhile_vars (μ := fun l => l.toNat)
    (inv := fun l ml => ml = m ∧ l.toNat ≤ len0.toNat ∧ ∀ t, l.toNat ≤ t → bufZ.getD t 0 = 0)
  · rintro ⟨hml, hle, hz⟩; subst hml
    refine wp_join_state0 (α := Unit) (fun _ ml' => ml' = ml)
      (fun _ _ _ h => h ▸ hNext l hle hz) (fun Jt hJt => ?_)
    fsteps_straight; fbranch hpos h0
    · have hlGt : 0 < l.toNat := hpos
      have hm1 := qp_bv_pred_toNat hlGt
      have hsubZ : l.toNat - 1 < bufZ.length := qd_sub1_lt hlGt (Nat.le_trans hle hle0)
      have hsubH : l.toNat - 1 < bufH.length := hHlen.symm ▸ hsubZ
      have hlt : (l - 1#64).toNat < bufH.length := hm1.symm ▸ hsubH
      fsteps_straight; refine wp_ld (qp_array64_load_idx hlt hm) ?_; fsteps_straight
      fbranch hcz hcnz
      · have hz1 : bufZ.getD (l.toNat - 1) 0 = 0 := by
          have hd := BigIntListDenotes.getElem hden (l.toNat - 1) hsubH hsubZ
          rw [← list_getD_lt hsubZ] at hd
          have h2 : bufH[(l - 1#64).toNat]'hlt = bufH[l.toNat - 1]'hsubH := by congr 1
          rw [h2] at hcz; exact (BigInt.Denotes.eq_one_iff hd).mp hcz
        fsteps_straight
        exact hBack (l - 1#64) ml (by rw [hm1]; exact Nat.sub_lt hlGt Nat.zero_lt_one)
          ⟨rfl, by rw [hm1]; exact Nat.le_trans (Nat.sub_le _ 1) hle, fun t ht =>
            if h : t = l.toNat - 1 then h ▸ hz1
            else hz t (qd_le_of_sub1_ne hlGt (hm1 ▸ ht) h)⟩
      · fsteps_straight; exact hJt () ml rfl
    · fsteps_straight; exact hJt () ml rfl
  · fsteps_straight; exact hJ len0 m ⟨rfl, Nat.le_refl _, hzero0⟩

private noncomputable def divremScaleQDbExpr (pool arena savedTop qbuf db qlen : Val i64)
    (kNext : Val i64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun Js => Blocks.cons (fun pi =>
      qdCmp CmpOp.ult (Arg.var pi.fst) (Arg.var qlen) fun pc =>
      Expr.jnz (Arg.var pc.fst)
        (qdGrp0 (qdBin (OpCode.add i64) (Arg.var pi.fst) (Arg.imm 1) fun p1 =>
            Expr.jump Js.fst (Arg.var p1.fst, ())) fun Jn =>
          qdIdxLd qbuf pi.fst fun ld =>
          qdCmp CmpOp.ne (Arg.var ld) (Arg.imm 1) fun pnz =>
          Expr.jnz (Arg.var pnz.fst)
            (qdCmp CmpOp.ne (Arg.var db) (Arg.imm 3) fun pd1 =>
             Expr.jnz (Arg.var pd1.fst)
               (qdIdxLd qbuf pi.fst fun ld2 =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
                  (Arg.var pool, Arg.var ld2, Arg.var db, ()) fun pr =>
                qdCmp CmpOp.eq (Arg.var pr.fst) (Arg.imm 0) fun poom =>
                Expr.jnz (Arg.var poom.fst) (qdOomRet arena savedTop)
                  (qdIdxSt qbuf pi.fst (Arg.var pr.fst) (Expr.jump Jn ())))
               (Expr.jump Jn ()))
            (Expr.jump Jn ()))
        (kNext pi.fst)) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem divrem_scale_q_db_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    {pool arena savedTop qbuf dbH qlen : Val i64} {st0 : PoolState}
    {db lenQ : Nat} {qH0 : List (BitVec 64)} {qZ0 : FmpzPoly} {R : Mem 64 → Prop} {m0 : Mem 64}
    {kNext : Val i64 → Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hddB : BigInt.Denotes st0 dbH (db : Int))
    (hqlLe : qlen.toNat ≤ lenQ) (hltQ : lenQ < 2 ^ 58)
    (hqHL : qH0.length = lenQ) (hqZL : qZ0.length = lenQ) (hqDen0 : BigIntListDenotes st0 qH0 qZ0)
    (hm0 : (BiPool.At pool st0 ⋆ array64 qbuf qH0 ⋆ R) m0)
    (hFail : ∀ {stF : PoolState} {qHF : List (BitVec 64)} {mF : Mem 64},
      stF.Wf → st0.Extends stF → qHF.length = lenQ →
      (BiPool.At pool stF ⋆ array64 qbuf qHF ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hNext : ∀ (stE : PoolState) (qHE : List (BitVec 64)) (iEnd : Val i64) (mE : Mem 64),
      stE.Wf → st0.Extends stE → qHE.length = lenQ →
      BigIntListDenotes stE (qHE.take qlen.toNat) ((qZ0.take qlen.toNat).map (· * (db : Int))) →
      (BiPool.At pool stE ⋆ array64 qbuf qHE ⋆ R) mE → wp Γ Q X (kNext iEnd) mE) :
    wp Γ Q X (divremScaleQDbExpr pool arena savedTop qbuf dbH qlen kNext) m0 := by
  dsimp only [divremScaleQDbExpr, qdBin, qdCmp, qdIdxLd, qdIdxSt, qdOffSt, qdOomRet, qdGrp0]
  fwhile_vars (μ := fun i => qlen.toNat - i.toNat)
    (inv := fun i mi =>
      ∃ (sti : PoolState) (qHi : List (BitVec 64)) (qZi : FmpzPoly),
        sti.Wf ∧ st0.Extends sti ∧ i.toNat ≤ qlen.toNat ∧
        qHi.length = lenQ ∧ qZi.length = lenQ ∧ BigIntListDenotes sti qHi qZi ∧
        (∀ t, t < lenQ → qZi.getD t 0 =
          if t < i.toNat then qZ0.getD t 0 * (db : Int) else qZ0.getD t 0) ∧
        (BiPool.At pool sti ⋆ array64 qbuf qHi ⋆ R) mi)
  · rintro ⟨sti, qHi, qZi, hwfI, hExt0I, hile, hqHiL, hqZiL, hqDenI, hqGetI, hmi⟩
    fbranch hilt hige
    · have hiQ : i.toNat < lenQ := Nat.lt_of_lt_of_le hilt hqlLe
      have hiLt : i.toNat < qHi.length := hqHiL.symm ▸ hiQ
      have hiZ : i.toNat < qZi.length := hqZiL.symm ▸ hiQ
      have hqiDen : BigInt.Denotes sti (qHi[i.toNat]'hiLt) (qZ0.getD i.toNat 0) := by
        have h1 := BigIntListDenotes.getElem hqDenI i.toNat hiLt hiZ
        have h2 := hqGetI i.toNat hiQ; simp only [Nat.lt_irrefl, ↓reduceIte] at h2
        rw [← list_getD_lt hiZ, h2] at h1; exact h1
      have hi1 := qp_bv_succ_toNat (x := i) (Nat.lt_of_le_of_lt hiQ (qd_lt64 hltQ))
      refine wp_join_state0 (α := Unit) (fun _ mN =>
        ∃ (stN : PoolState) (qHN : List (BitVec 64)) (qZN : FmpzPoly),
          stN.Wf ∧ st0.Extends stN ∧ qHN.length = lenQ ∧ qZN.length = lenQ ∧
          BigIntListDenotes stN qHN qZN ∧
          (∀ t, t < lenQ → qZN.getD t 0 =
            if t < i.toNat + 1 then qZ0.getD t 0 * (db : Int) else qZ0.getD t 0) ∧
          (BiPool.At pool stN ⋆ array64 qbuf qHN ⋆ R) mN)
        (fun _ _ mN ⟨stN, qHN, qZN, hwfN, hExt0N, hqHNL, hqZNL, hqDenN, hqGetN, hmN⟩ => by
          fsteps_straight; exact hBack (i + 1#64) mN (by rw [hi1]; exact qd_sub_dec hilt)
            ⟨stN, qHN, qZN, hwfN, hExt0N, by rw [hi1]; exact hilt, hqHNL, hqZNL, hqDenN,
              by simpa [hi1] using hqGetN, hmN⟩)
        (fun Jn hJn => ?_)
      fsteps_straight; refine wp_ld (qp_array64_load_idx hiLt (fperm% hmi)) ?_; fsteps_straight
      fbranch hqiNz hqi0
      · fsteps_straight; fbranch hdbNe1 hdbEq1
        · fsteps_straight; refine wp_ld (qp_array64_load_idx hiLt (fperm% hmi)) ?_
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨sti, qZ0.getD i.toNat 0, (db : Int), _, hwfI, hqiDen,
            BigInt.Denotes.mono hExt0I hddB, fperm% hmi, ?_⟩
          dsimp only; intro scH st1 m1 hwf1 hExtI1 hscRes hm1
          have hExt01 := PoolState.Extends.trans hExt0I hExtI1
          fbranch hoom hok
          · obtain ⟨hstT, hret⟩ := hFail (mF := m1) hwf1 hExt01 hqHiL (fperm% hm1)
            exact wp_ret_store_off hstT hret
          have hscDen := hscRes.resolve_left hok
          obtain ⟨hstQ, hm2⟩ := qp_array64_store_idx (i := i) (v := scH) hiLt
            (fperm% hm1 : (array64 qbuf qHi ⋆ _) m1)
          fsteps_straight; refine wp_st hstQ ?_; fsteps_straight
          refine hJn () _ ⟨st1, qHi.set i.toNat scH,
            qZi.set i.toNat (qZ0.getD i.toNat 0 * (db : Int)), hwf1, hExt01, by simp [hqHiL],
            by simp [hqZiL], qp_divrem_set_denotes hExtI1 hqDenI hscDen (hqHiL.trans hqZiL.symm),
            fun t ht => ?_, fperm% hm2⟩
          rw [qp_divrem_list_set_getD hiZ]; by_cases hteq : t = i.toNat
          · subst hteq; simp only [Nat.lt_succ_self, ↓reduceIte]
          · simp only [hteq, ↓reduceIte, hqGetI t ht, qd_lt_succ_iff hteq]
        · have hdb1 : (db : Int) = 1 := (BigInt.Denotes.eq_three_iff hddB).mp hdbEq1
          fsteps_straight; refine hJn () mi ⟨sti, qHi, qZi, hwfI, hExt0I, hqHiL, hqZiL, hqDenI,
            fun t ht => ?_, hmi⟩
          rw [hqGetI t ht]; by_cases hteq : t = i.toNat
          · subst hteq; simp only [Nat.lt_irrefl, Nat.lt_succ_self, hdb1, Int.mul_one, ↓reduceIte]
          · simp only [qd_lt_succ_iff hteq]
      · have hqi0Z : qZ0.getD i.toNat 0 = 0 := (BigInt.Denotes.eq_one_iff hqiDen).mp hqi0
        fsteps_straight; refine hJn () mi ⟨sti, qHi, qZi, hwfI, hExt0I, hqHiL, hqZiL, hqDenI,
          fun t ht => ?_, hmi⟩
        rw [hqGetI t ht]; by_cases hteq : t = i.toNat
        · subst hteq; simp only [Nat.lt_irrefl, Nat.lt_succ_self, hqi0Z, Int.zero_mul, ↓reduceIte]
        · simp only [qd_lt_succ_iff hteq]
    · have hiEq : i.toNat = qlen.toNat := Nat.le_antisymm hile hige
      have hqTkEq : qZi.take qlen.toNat = (qZ0.take qlen.toNat).map (· * (db : Int)) := by
        apply List.ext_getElem (by simp [hqZiL, hqZL])
        intro t ht1 _
        rw [List.length_take, hqZiL, Nat.min_eq_left hqlLe] at ht1
        have htQ : t < lenQ := Nat.lt_of_lt_of_le ht1 hqlLe
        simp only [List.getElem_take, List.getElem_map]
        have h1 := hqGetI t htQ
        rw [hiEq] at h1; simp only [ht1, ↓reduceIte] at h1
        rw [← list_getD_lt (hqZiL.symm ▸ htQ), h1, list_getD_lt (hqZL.symm ▸ htQ)]
      exact hNext sti qHi i mi hwfI hExt0I hqHiL
        (by rw [← hqTkEq]; exact BigIntListDenotes.take _ hqDenI) hmi
  · fsteps_straight; exact hJ 0#64 m0 ⟨st0, qH0, qZ0, hwf0, PoolState.Extends.refl st0,
      Nat.zero_le _, hqHL, hqZL, hqDen0, fun _ _ => by simp, hm0⟩

private noncomputable def divremCopyStealCanExpr
    (pool arena savedTop p buf bufLen plen sdH deadI : Val i64)
    (kept0Arg : Arg Val i64) (Jout : Cont [i64, i64]) : Expr Val Cont [i64] :=
  qdGrp2 (fun pk =>
      Expr.call (as := [i64, i64]) (bs := [i64]) "fmpq_poly_canonicalise"
        (Arg.var pool, Arg.var p, ()) fun prc =>
      qdCmp CmpOp.eq (Arg.var prc.fst) (Arg.imm 0) fun pz =>
      Expr.jnz (Arg.var pz.fst)
        (qdGrp0 (Expr.ret (Arg.imm 0, ())) fun Jf =>
          qdCmp CmpOp.eq (Arg.var pk.snd.fst) (Arg.imm 0) fun pk0 =>
          Expr.jnz (Arg.var pk0.fst) (qdOffSt arena 8 (Arg.var savedTop) (Expr.jump Jf ()))
            (Expr.jump Jf ()))
        (Expr.jump Jout (Arg.var pk.fst, Arg.var pk.snd.fst, ()))) fun Jc =>
    qdBin (OpCode.add i64) (Arg.var p) (Arg.imm 24) fun pa =>
    Expr.load i64 (Arg.var pa.fst) fun al =>
    qdCmp CmpOp.uge (Arg.var al) (Arg.var plen) fun pge =>
    Expr.jnz (Arg.var pge.fst)
      (Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun pi =>
          qdCmp CmpOp.ult (Arg.var pi.fst) (Arg.var plen) fun plt =>
          Expr.jnz (Arg.var plt.fst)
            (Expr.load i64 (Arg.var p) fun cP =>
             qdBin (OpCode.mul i64) (Arg.var pi.fst) (Arg.imm 8) fun po1 =>
             qdBin (OpCode.add i64) (Arg.var cP) (Arg.var po1.fst) fun pd =>
             qdIdxLd buf pi.fst fun v =>
             Expr.store (Arg.var v) (Arg.var pd.fst)
               (qdBin (OpCode.add i64) (Arg.var pi.fst) (Arg.imm 1) fun p1 =>
                Expr.jump Js.fst (Arg.var p1.fst, ())))
            (qdOffSt p 16 (Arg.var plen) (qdOffSt p 8 (Arg.var sdH)
               (Expr.jump Jc (Arg.var pi.fst, kept0Arg, ()))))) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))
      (Expr.store (Arg.var buf) (Arg.var p)
        (qdOffSt p 24 (Arg.var bufLen) (qdOffSt p 16 (Arg.var plen)
           (qdOffSt p 8 (Arg.var sdH) (Expr.jump Jc (Arg.var deadI, Arg.imm 1, ()))))))

private theorem divrem_copy_steal_can_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    {pool arena savedTop p buf plen sdH deadI : Val i64} {kept0Arg : Arg Val i64}
    {Jout : Cont [i64, i64]}
    {st0 : PoolState} {zs : FmpzPoly} {sd : Int} {bufLen alloc : Nat}
    {srcH : List (BitVec 64)} {dOld : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hwf0 : st0.Wf) (hpNe : p ≠ 0#64) (hsd : sd ≠ 0)
    (hplen : plen.toNat ≤ bufLen) (hbufLt : bufLen < 2 ^ 58)
    (hsrcLen : srcH.length = bufLen) (hzsLen : zs.length = plen.toNat)
    (hden : BigIntListDenotes st0 (srcH.take plen.toNat) zs) (hdd : BigInt.Denotes st0 sdH sd)
    (hkept0 : kept0Arg.val = 0#64 ∨ kept0Arg.val = 1#64)
    (hm0 : (BiPool.At pool st0 ⋆ WithDom (FmpqPolySlotCap p alloc) dOld ⋆ array64 buf srcH ⋆ R) m0)
    (hOk : ∀ (stF : PoolState) (alloc' : Nat) (dNew dLeft : BitVec 64 → Prop)
      (deadI' kept' : Val i64) (mF : Mem 64),
      stF.Wf → st0.Extends stF → (kept' = 0#64 ∨ kept' = 1#64) →
      (∀ k, (optDom p dNew k ∨ dLeft k) ↔ (optDom p dOld k ∨ inRange buf (8 * bufLen) k)) →
      (kept' = 0#64 → kept0Arg.val = 0#64 ∧ alloc' = alloc ∧ dNew = dOld ∧
        dLeft = inRange buf (8 * bufLen)) →
      (plen.toNat ≤ alloc → kept' = kept0Arg.val ∧ alloc' = alloc ∧ dNew = dOld ∧
        dLeft = inRange buf (8 * bufLen)) →
      (BiPool.At pool stF ⋆
       WithDom (FmpqPolyAtCap stF p (qPolyNormalise (zs.map fun c : Int => (c : Rat) / (sd : Rat)))
         alloc') dNew ⋆ MemDom dLeft ⋆ R) mF →
      Jout (deadI', kept', ()) mF)
    (hFail : ∀ (stF : PoolState) (alloc' : Nat) (dNew dLeft : BitVec 64 → Prop)
      (kept' : Val i64) (mF : Mem 64),
      stF.Wf → st0.Extends stF → (kept' = 0#64 ∨ kept' = 1#64) →
      (∀ k, (optDom p dNew k ∨ dLeft k) ↔ (optDom p dOld k ∨ inRange buf (8 * bufLen) k)) →
      (kept' = 0#64 → kept0Arg.val = 0#64 ∧ alloc' = alloc ∧ dNew = dOld ∧
        dLeft = inRange buf (8 * bufLen)) →
      (plen.toNat ≤ alloc → kept' = kept0Arg.val ∧ alloc' = alloc ∧ dNew = dOld ∧
        dLeft = inRange buf (8 * bufLen)) →
      (BiPool.At pool stF ⋆ WithDom (FmpqPolySlotCap p alloc') dNew ⋆ MemDom dLeft ⋆ R) mF →
      (kept' = 0#64 →
        storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop)) ∧
      (kept' ≠ 0#64 → Q (0#64, ()) mF)) :
    wp Γ Q X (divremCopyStealCanExpr pool arena savedTop p buf (BitVec.ofNat 64 bufLen) plen sdH
      deadI kept0Arg Jout) m0 := by
  obtain ⟨c0, hd0, n0, ws0, hn0, hws0L, hlt0, hd0', hflat⟩ := fmpqPolySlotCap_withDom_unpack
    (fperm% hm0 : (WithDom (FmpqPolySlotCap p alloc) dOld ⋆ _) m0)
  have halN : (BitVec.ofNat 64 alloc).toNat = alloc := qd_ofNat hlt0
  have hplenBv : plen = BitVec.ofNat 64 plen.toNat := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt plen)])
  dsimp only [divremCopyStealCanExpr, qdBin, qdCmp, qdIdxLd, qdOffSt, qdGrp0, qdGrp2]
  refine wp_join_state (ts := [i64, i64]) (fun pr : BitVec 64 × BitVec 64 => (pr.1, pr.2, ()))
    (fun pr m1 => ∃ (alloc' : Nat) (dNew dLeft : BitVec 64 → Prop),
      (pr.2 = 0#64 ∨ pr.2 = 1#64) ∧
      (∀ k, (optDom p dNew k ∨ dLeft k) ↔ (optDom p dOld k ∨ inRange buf (8 * bufLen) k)) ∧
      (pr.2 = 0#64 → kept0Arg.val = 0#64 ∧ alloc' = alloc ∧ dNew = dOld ∧
        dLeft = inRange buf (8 * bufLen)) ∧
      (plen.toNat ≤ alloc → pr.2 = kept0Arg.val ∧ alloc' = alloc ∧ dNew = dOld ∧
        dLeft = inRange buf (8 * bufLen)) ∧
      (BiPool.At pool st0 ⋆ WithDom (FmpqPolyRawAtCap st0 p zs sd alloc') dNew ⋆
       MemDom dLeft ⋆ R) m1)
    (fun _ pr m1 ⟨alloc', dNew, dLeft, hkept', hCons, hk0, hle, hm1⟩ => ?_)
    (fun Jc hJc => ?_)
  · fsteps_straight; refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, zs, sd, alloc', dNew, _, hwf0, fperm% hm1, ?_⟩
    dsimp only; intro rc stF mF hrc hwfF hExt0F
    constructor
    · intro _ hmF; fguard; fsteps_straight
      exact hOk stF alloc' dNew dLeft pr.1 pr.2 mF hwfF hExt0F hkept' hCons hk0 hle (fperm% hmF)
    · intro _ hmF; fguard
      have hF := hFail stF alloc' dNew dLeft pr.2 mF hwfF hExt0F hkept' hCons hk0 hle (fperm% hmF)
      refine wp_join_state0 (α := Unit) (fun _ mf => Q (0#64, ()) mf)
        (fun _ _ _ hq => by fsteps_straight; exact hq) (fun Jf hJf => ?_)
      fsteps_straight; fbranch hpk0 hpkNz
      · obtain ⟨hstT, hret⟩ := hF.1 hpk0
        exact wp_store_off hstT (by fsteps_straight; exact hJf () _ hret)
      · fsteps_straight; exact hJf () mF (hF.2 hpkNz)
  · fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_; fsteps_straight
    fbranch hge hlt
    · rw [halN] at hge
      fwhile_vars (μ := fun i => plen.toNat - i.toNat)
        (inv := fun i mi => ∃ wsK : List (BitVec 64),
          i.toNat ≤ plen.toNat ∧ wsK.length = alloc ∧ wsK.take i.toNat = srcH.take i.toNat ∧
          (BiPool.At pool st0 ⋆ cell64 p c0 ⋆ cell64 (p + 8#64) hd0 ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 n0) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆
           array64 c0 wsK ⋆ array64 buf srcH ⋆ R) mi)
      · rintro ⟨wsK, hile, hwsKL, htk, hmi⟩
        fbranch hilt hige
        · have hiLt : i.toNat < srcH.length := hsrcLen.symm ▸ Nat.lt_of_lt_of_le hilt hplen
          have hiWs : i.toNat < wsK.length := hwsKL.symm ▸ Nat.lt_of_lt_of_le hilt hge
          obtain ⟨hstC, hmi1⟩ := qp_array64_store_idx (i := i) (v := srcH[i.toNat]'hiLt) hiWs
            (fperm% hmi : (array64 c0 wsK ⋆ _) mi)
          have hi1 := qp_bv_succ_toNat (x := i)
            (Nat.lt_of_le_of_lt (Nat.lt_of_lt_of_le hilt hplen) (qd_lt64 hbufLt))
          fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmi)) ?_; fsteps_straight
          refine wp_ld (qp_array64_load_idx hiLt (fperm% hmi)) ?_; fsteps_straight
          refine wp_st hstC ?_; fsteps_straight
          exact hBack (i + 1#64) _ (by rw [hi1]; exact qd_sub_dec hilt)
            ⟨wsK.set i.toNat (srcH[i.toNat]'hiLt), by rw [hi1]; exact hilt,
            by simp [hwsKL], by rw [hi1]; exact qp_divrem_take_set_step hiWs hiLt htk,
            fperm% hmi1⟩
        · have hiEq : i.toNat = plen.toNat := Nat.le_antisymm hile hige
          rw [hiEq] at htk
          obtain ⟨hstL, hstD, hmRaw⟩ :=
            qp_divrem_copy_slot (m := mi) hsd hplen hbufLt hsrcLen hzsLen
            hwsKL hge hlt0 htk hden hdd hd0' (fperm% hmi)
          rw [← hplenBv] at hstD hmRaw
          exact wp_store_off hstL (wp_store_off hstD (by
            fsteps_straight; exact hJc (i, kept0Arg.val) _ ⟨alloc, dOld, inRange buf (8 * bufLen),
              hkept0, fun _ => Iff.rfl, fun h => ⟨h, rfl, rfl, rfl⟩,
              fun _ => ⟨rfl, rfl, rfl, rfl⟩, fperm% hmRaw⟩))
      · fsteps_straight; exact hJ 0#64 m0 ⟨ws0, Nat.zero_le _, hws0L, by simp, fperm% hflat⟩
    · rw [halN] at hlt
      obtain ⟨hstC, hstA, hstL, hstD, hConsS, hmRaw⟩ := qp_divrem_steal_slot (m := m0) hpNe hsd
        hplen hbufLt hsrcLen hzsLen hws0L hlt0 hden hdd hd0' (fperm% hflat)
      rw [← hplenBv] at hstD hmRaw
      exact wp_st hstC (wp_store_off hstA (wp_store_off hstL (wp_store_off hstD (by
        fsteps_straight; exact hJc (deadI, 1#64) _ ⟨bufLen, _, _, Or.inr rfl, hConsS,
          fun h => absurd h (by dsimp only; decide), fun h => absurd hlt (Nat.not_lt.mpr h),
          fperm% hmRaw⟩))))

private noncomputable def divremCnzStepExpr
    (pool arena savedTop w qbuf b lenB lenQ lb k' c steps : Val i64)
    (Jstep : Cont [i64, i64]) : Expr Val Cont [i64] :=
  divremScaleArrExpr pool arena savedTop qbuf lenQ lb (fun _ =>
    qdIdxSt qbuf k' (Arg.var c)
      (divremScaleArrExpr pool arena savedTop w k' lb
        (fun iEnd => divremWLoop2Expr pool arena savedTop w b lenB lb k' c steps Jstep iEnd)
        (Arg.imm 0))) (Arg.var (k' + 1#64))

private theorem divrem_cnz_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bi_mul" biMulOomSpec) (hSub : Γ.Has "bi_sub" biSubOomSpec)
    {pool arena savedTop w qbuf b lb k' c steps : Val i64} {Jstep : Cont [i64, i64]}
    {st stl : PoolState} {csA csB wZ qZ : FmpzPoly} {B : FmpqPoly}
    {db lenA lenQ allocB : Nat} {dB : BitVec 64 → Prop} {wH qH : List (BitVec 64)}
    {Rbg : Mem 64 → Prop} {ml : Mem 64}
    (hwfL : stl.Wf) (hExt0L : st.Extends stl)
    (hdb : 0 < db) (hnB : zPolyIsNormal csB) (hzB : csB = [] → db = 1)
    (hgB : csB ≠ [] → Nat.gcd (zPolyContent csB) db = 1) (hPB : B = qPolyOfZPoly csB db)
    (hBpos : 1 ≤ csB.length) (hAle : csB.length ≤ lenA) (hQdef : lenQ = lenA - csB.length + 1)
    (hltA : lenA < 2 ^ 58) (hk'Lt : k'.toNat < lenQ) (hstK : steps.toNat + (k'.toNat + 1) ≤ lenQ)
    (hwHL : wH.length = lenA) (hqHL : qH.length = lenQ)
    (hwZL : wZ.length = lenA) (hqZL : qZ.length = lenQ)
    (hwDenL : BigIntListDenotes stl wH wZ) (hqDenL : BigIntListDenotes stl qH qZ)
    (hlbDen : BigInt.Denotes st lb (csB.getD (csB.length - 1) 0))
    (hcDen : BigInt.Denotes stl c (wZ.getD (k'.toNat + csB.length - 1) 0))
    (hInvL : zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps.toNat) csA =
      zPolyAdd (zPolyMul qZ csB) wZ)
    (hwDegL : ∀ t, (k'.toNat + 1) + csB.length - 1 ≤ t → wZ.getD t 0 = 0)
    (hqLowL : ∀ t, t < k'.toNat + 1 → qZ.getD t 0 = 0)
    (hml : (BiPool.At pool stl ⋆ array64 w wH ⋆ array64 qbuf qH ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg) ml)
    (hFailBg : ∀ {stF : PoolState} {wWs qWs : List (BitVec 64)} {mF : Mem 64},
      stF.Wf → st.Extends stF → wWs.length = lenA → qWs.length = lenQ →
      (BiPool.At pool stF ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg) mF →
      storeOk mF i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mF i64 (arena + 8#64) savedTop))
    (hJstep : ∀ (p : BitVec 64 × BitVec 64) (m' : Mem 64),
      (∃ (st2 : PoolState) (wH3 qH2 : List (BitVec 64)) (wZ3 qZ2 : FmpzPoly),
        st2.Wf ∧ st.Extends st2 ∧ k'.toNat ≤ lenQ ∧ p.2.toNat + k'.toNat ≤ lenQ ∧
        wH3.length = lenA ∧ qH2.length = lenQ ∧ wZ3.length = lenA ∧ qZ2.length = lenQ ∧
        BigIntListDenotes st2 wH3 wZ3 ∧ BigIntListDenotes st2 qH2 qZ2 ∧
        zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) p.2.toNat) csA =
          zPolyAdd (zPolyMul qZ2 csB) wZ3 ∧
        (∀ t, k'.toNat + csB.length - 1 ≤ t → wZ3.getD t 0 = 0) ∧
        (∀ t, t < k'.toNat → qZ2.getD t 0 = 0) ∧
        (BiPool.At pool st2 ⋆ array64 w wH3 ⋆ array64 qbuf qH2 ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg) m') →
      Jstep (p.1, p.2, ()) m') :
    wp Γ Q X (divremCnzStepExpr pool arena savedTop w qbuf b (BitVec.ofNat 64 csB.length)
      (BitVec.ofNat 64 lenQ) lb k' c steps Jstep) ml := by
  have hqLeA : lenQ ≤ lenA := hQdef ▸ qd_lenQ_le hBpos hAle
  have hltQ : lenQ < 2 ^ 58 := Nat.lt_of_le_of_lt hqLeA hltA
  have hkbLeA : k'.toNat + csB.length ≤ lenA := qd_k_add_b_le hBpos hAle hQdef hk'Lt
  have hk1N : (k' + 1#64).toNat = k'.toNat + 1 :=
    qp_bv_succ_toNat (Nat.lt_of_le_of_lt hk'Lt (qd_lt64 hltQ))
  have hlenQNat : (BitVec.ofNat 64 lenQ).toNat = lenQ := qd_ofNat hltQ
  dsimp only [divremCnzStepExpr, qdIdxSt, qdBin]
  refine divrem_scale_arr_wp hMul (m0 := ml) hwfL (BigInt.Denotes.mono hExt0L hlbDen)
    (by dsimp only [Arg.val]; rw [hk1N, hlenQNat]; exact hk'Lt)
    (by rw [hlenQNat]; exact Nat.le_refl _) hltQ hqHL hqZL hqDenL
    (fperm% hml)
    (fun hwfF hExtLF hqFL hmF => hFailBg hwfF (PoolState.Extends.trans hExt0L hExtLF)
      hwHL hqFL (fperm% hmF))
    (fun stj qHj qZj _ mj hwfJ hExtLJ _ hqHjL hqZjL hqDenJ hqGetJ hmj => ?_)
  obtain ⟨hstQk, hmj1⟩ := qp_array64_store_idx (i := k') (v := c) (hqHjL.symm ▸ hk'Lt)
    (fperm% hmj : (array64 qbuf qHj ⋆ _) mj)
  let qH2 := qHj.set k'.toNat c
  let qZ2 := qZj.set k'.toNat (wZ.getD (k'.toNat + csB.length - 1) 0)
  have hqDen2 : BigIntListDenotes stj qH2 qZ2 :=
    qp_divrem_set_denotes (PoolState.Extends.refl stj) hqDenJ
      (BigInt.Denotes.mono hExtLJ hcDen) (hqHjL.trans hqZjL.symm)
  have hq2Get : ∀ t, t < lenQ → qZ2.getD t 0 =
      if k'.toNat < t then qZ.getD t 0 * csB.getD (csB.length - 1) 0
      else if t = k'.toNat then wZ.getD (k'.toNat + csB.length - 1) 0 else 0 := by
    intro t ht; dsimp only [qZ2]; rw [qp_divrem_list_set_getD (hqZjL.symm ▸ hk'Lt)]
    by_cases hteq : t = k'.toNat
    · subst hteq; simp only [Nat.lt_irrefl, ↓reduceIte]
    · simp only [hteq, ↓reduceIte, hqGetJ t ht, Arg.val, hk1N, hlenQNat]
      by_cases hgt : k'.toNat < t
      · simp only [hgt, show k'.toNat + 1 ≤ t from hgt, ht, and_self, ↓reduceIte]
      · have hc1 : ¬ k'.toNat + 1 ≤ t := Nat.not_le.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hgt))
        simp only [hgt, hc1, false_and, ↓reduceIte]
        exact hqLowL t (Nat.lt_succ_of_le (Nat.le_of_not_lt hgt))
  fsteps_straight; refine wp_st hstQk ?_
  have hExt0J := PoolState.Extends.trans hExt0L hExtLJ
  refine divrem_scale_arr_wp hMul (m0 := storeMem mj i64 (qbuf + k' * 8#64) c) hwfJ
    (BigInt.Denotes.mono hExt0J hlbDen)
    (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt hk'Lt) hqLeA) hltA hwHL hwZL
    (BigIntListDenotes.mono hExtLJ hwDenL) (fperm% hmj1)
    (fun hwfF hExtJF hwFL hmF => hFailBg (qWs := qHj.set k'.toNat c) hwfF
      (PoolState.Extends.trans hExt0J hExtJF) hwFL (by simp [hqHjL]) (fperm% hmF))
    (fun sti wHi wZi iEnd mi hwfI hExtJI hiEnd hwHiL hwZiL hwDenI hwGetI hmi => ?_)
  have hExt0I := PoolState.Extends.trans hExt0J hExtJI
  have hst1Le : steps.toNat + 1 + k'.toNat ≤ lenQ := by
    rwa [Nat.add_right_comm steps.toNat 1 k'.toNat, Nat.add_assoc]
  have hst1 := qp_bv_succ_toNat (x := steps)
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ k'.toNat) hst1Le) (qd_lt64 hltQ))
  refine divrem_wloop2_wp hMul hSub (m0 := mi) hwfI hExt0I hdb hnB hzB hgB hPB hBpos
    hltA hkbLeA hiEnd (BigInt.Denotes.mono hExt0I hlbDen)
    (BigInt.Denotes.mono (PoolState.Extends.trans hExtLJ hExtJI) hcDen)
    hwHiL hwZiL hwZL hwDenI (fun t ht => by simpa using hwGetI t ht)
    (fun t ht => hwDegL t (by rw [qd_add_sub1_succ hBpos]; exact ht)) (fperm% hmi)
    (fun hwfF hExtIF hwFL hmF => hFailBg (qWs := qHj.set k'.toNat c) hwfF
      (PoolState.Extends.trans hExt0I hExtIF) hwFL (by simp [hqHjL]) (fperm% hmF))
    (fun st2 wH3 wZ3 iEnd2 mEnd hwf2 hExtI2 hwH3L hwZ3L hwDen3 hw3Get hmEnd => ?_)
  obtain ⟨hInvN, hwDegN, hqLowN⟩ := qp_divrem_cnz_step_inv hBpos hAle
    hQdef hk'Lt hwZL hwZ3L hqZL (by simp [qZ2, hqZjL]) hInvL hwDegL hqLowL hq2Get hw3Get
  exact hJstep (iEnd2, steps + 1#64) mEnd ⟨st2, wH3, qH2, wZ3, qZ2, hwf2,
    PoolState.Extends.trans hExt0I hExtI2, Nat.le_of_lt hk'Lt,
    by dsimp only; rw [hst1]; exact hst1Le, hwH3L,
    by simp [qH2, hqHjL], hwZ3L, by simp [qZ2, hqZjL], hwDen3,
    BigIntListDenotes.mono (PoolState.Extends.trans hExtJI hExtI2) hqDen2,
    by dsimp only; rw [hst1]; exact hInvN, hwDegN, hqLowN, fperm% hmEnd⟩

/-! ## 3. Main `fmpq_poly_divrem` & `fmpq_poly_rem` WP Theorems -/

private def DivremMainInv (pool w qbuf b : BitVec 64) (st0 : PoolState) (csA csB : FmpzPoly)
    (B : FmpqPoly) (allocB lenA lenQ : Nat) (dB : BitVec 64 → Prop) (Rbg : Mem 64 → Prop)
    (k steps : BitVec 64) (ml : Mem 64) : Prop :=
  ∃ (stl : PoolState) (wH qH : List (BitVec 64)) (wZ qZ : FmpzPoly),
    stl.Wf ∧ st0.Extends stl ∧ k.toNat ≤ lenQ ∧ steps.toNat + k.toNat ≤ lenQ ∧
    wH.length = lenA ∧ qH.length = lenQ ∧ wZ.length = lenA ∧ qZ.length = lenQ ∧
    BigIntListDenotes stl wH wZ ∧ BigIntListDenotes stl qH qZ ∧
    zPolyScale (polyIntPow (csB.getD (csB.length - 1) 0) steps.toNat) csA =
      zPolyAdd (zPolyMul qZ csB) wZ ∧ (∀ t, k.toNat + csB.length - 1 ≤ t → wZ.getD t 0 = 0) ∧
    (∀ t, t < k.toNat → qZ.getD t 0 = 0) ∧ (BiPool.At pool stl ⋆ array64 w wH ⋆
      array64 qbuf qH ⋆ WithDom (FmpqPolyAtCap st0 b B allocB) dB ⋆ Rbg) ml
private def DivremAfterQInv (ctx pool arena q r a b w qbuf : BitVec 64) (st0 stS : PoolState)
    (ar : ArenaState) (Qp A B : FmpqPoly) (allocQ allocR allocA allocB lenA lenQ : Nat)
    (dQ dR dA dB : BitVec 64 → Prop) (wH : List (BitVec 64)) (R : Mem 64 → Prop)
    (kept : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (stQ : PoolState) (allocQ' : Nat) (dQ' dQLeft : BitVec 64 → Prop),
    (kept = 0#64 ∨ kept = 1#64) ∧ stQ.Wf ∧ stS.Extends stQ ∧
    (∀ k, (optDom q dQ' k ∨ dQLeft k) ↔ (optDom q dQ k ∨ inRange qbuf (8 * lenQ) k)) ∧
    (kept = 0#64 → allocQ' = allocQ ∧ dQ' = dQ ∧ dQLeft = inRange qbuf (8 * lenQ)) ∧
    ((q = 0#64 ∨ lenQ ≤ allocQ) → kept = 0#64) ∧
    (BiPool.At pool stQ ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
     MemDom ar.retired ⋆ MemDom dQLeft ⋆ array64 w wH ⋆ cell64 ctx pool ⋆
     cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptAtCap stQ q Qp allocQ' dQ' ⋆
     FmpqPolyOptSlotCap r allocR dR ⋆ WithDom (FmpqPolyAtCap st0 a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap st0 b B allocB) dB ⋆ R) m
private def DivremAfterRInv (ctx pool arena q r a b w qbuf : BitVec 64) (st0 : PoolState)
    (ar : ArenaState) (Qp Rp A B : FmpqPoly) (allocQ allocR allocA allocB lenA lenB lenQ : Nat)
    (dQ dR dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop) (kept : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (stR : PoolState) (allocQ' allocR' : Nat) (dQ' dR' dQLeft dRLeft : BitVec 64 → Prop),
    (kept = 0#64 ∨ kept = 1#64) ∧ stR.Wf ∧ st0.Extends stR ∧
    (∀ k, (optDom q dQ' k ∨ dQLeft k) ↔ (optDom q dQ k ∨ inRange qbuf (8 * lenQ) k)) ∧
    (∀ k, (optDom r dR' k ∨ dRLeft k) ↔ (optDom r dR k ∨ inRange w (8 * lenA) k)) ∧
    (kept = 0#64 → allocQ' = allocQ ∧ dQ' = dQ ∧ dQLeft = inRange qbuf (8 * lenQ) ∧
      allocR' = allocR ∧ dR' = dR ∧ dRLeft = inRange w (8 * lenA)) ∧
    ((q = 0#64 ∨ lenQ ≤ allocQ) → (r = 0#64 ∨ lenB - 1 ≤ allocR) → kept = 0#64) ∧
    (BiPool.At pool stR ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
     MemDom ar.retired ⋆ MemDom dQLeft ⋆ MemDom dRLeft ⋆ cell64 ctx pool ⋆
     cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptAtCap stR q Qp allocQ' dQ' ⋆
     FmpqPolyOptAtCap stR r Rp allocR' dR' ⋆ WithDom (FmpqPolyAtCap st0 a A allocA) dA ⋆
     WithDom (FmpqPolyAtCap st0 b B allocB) dB ⋆ R) m

private noncomputable def divremPostLoopExpr
    (pool arena savedTop q r w qbuf lenA lenB lenQ dbH sdH i0 : Val i64) :
    Expr Val Cont [i64] :=
  qdGrp2 (fun pQ =>
      qdGrp2 (fun pR =>
          qdGrp0 (Expr.ret (Arg.imm 1, ())) fun Jfin =>
            qdCmp CmpOp.eq (Arg.var pR.snd.fst) (Arg.imm 0) fun pk0 =>
            Expr.jnz (Arg.var pk0.fst) (qdOffSt arena 8 (Arg.var savedTop) (Expr.jump Jfin ()))
              (Expr.jump Jfin ())) fun JrOut =>
        qdCmp CmpOp.ne (Arg.var r) (Arg.imm 0) fun pr =>
        Expr.jnz (Arg.var pr.fst)
          (qdBin (OpCode.sub i64) (Arg.var lenB) (Arg.imm 1) fun pbm1 =>
           divremTrimExpr w (fun rl =>
             qdGrp2 (fun p => Expr.jump JrOut (Arg.var p.fst, Arg.var p.snd.fst, ())) fun JrIn =>
               qdCmp CmpOp.eq (Arg.var rl) (Arg.imm 0) fun pr0 =>
               Expr.jnz (Arg.var pr0.fst)
                 (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var r, ()) fun _ =>
                  Expr.jump JrIn (Arg.var pQ.fst, Arg.var pQ.snd.fst, ()))
                 (divremCopyStealCanExpr pool arena savedTop r w lenA rl sdH pQ.fst
                   (Arg.var pQ.snd.fst) JrIn)) pbm1.fst)
          (Expr.jump JrOut (Arg.var pQ.fst, Arg.var pQ.snd.fst, ()))) fun JqOut =>
    qdCmp CmpOp.ne (Arg.var q) (Arg.imm 0) fun pq =>
    Expr.jnz (Arg.var pq.fst)
      (divremTrimExpr qbuf (fun ql =>
        qdGrp2 (fun p => Expr.jump JqOut (Arg.var p.fst, Arg.var p.snd.fst, ())) fun JqIn =>
          qdCmp CmpOp.eq (Arg.var ql) (Arg.imm 0) fun pq0 =>
          Expr.jnz (Arg.var pq0.fst)
            (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var q, ()) fun _ =>
             Expr.jump JqIn (Arg.var i0, Arg.imm 0, ()))
            (divremScaleQDbExpr pool arena savedTop qbuf dbH ql fun iEnd =>
              divremCopyStealCanExpr pool arena savedTop q qbuf lenQ ql sdH iEnd
                (Arg.imm 0) JqIn)) lenQ)
      (Expr.jump JqOut (Arg.var i0, Arg.imm 0, ()))

private theorem divrem_post_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    {ctx pool arena q r a b w qbuf dbH sdH i0 : Val i64}
    {st stS : PoolState} {ar : ArenaState} {A B : FmpqPoly} {wZ qZ : FmpzPoly}
    {scaleDen : Int} {db lenA lenB lenQ allocQ allocR allocA allocB : Nat}
    {dQ dR dA dB : BitVec 64 → Prop} {wH qH : List (BitVec 64)}
    {R : Mem 64 → Prop} {mS : Mem 64}
    (hwfS : stS.Wf) (hExt0S : st.Extends stS) (harWf : ar.Wf)
    (har2Wf : (ar.clearRetired.bump (8 * lenA + 8 * lenQ)).Wf)
    (hwEq : w = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hqEq : qbuf = ar.bufPtr + BitVec.ofNat 64 (ar.top + 8 * lenA))
    (hleBoth : 8 * lenA + 8 * lenQ ≤ ar.cap - ar.top)
    (hBpos : 1 ≤ lenB) (hAle : lenB ≤ lenA) (hQdef : lenQ = lenA - lenB + 1)
    (hltA : lenA < 2 ^ 58) (hsdNz : scaleDen ≠ 0)
    (hwHL : wH.length = lenA) (hqHL : qH.length = lenQ)
    (hwZL : wZ.length = lenA) (hqZL : qZ.length = lenQ)
    (hwDen : BigIntListDenotes stS wH wZ) (hqDen : BigIntListDenotes stS qH qZ)
    (hwDeg : ∀ t, lenB - 1 ≤ t → wZ.getD t 0 = 0)
    (hddB : BigInt.Denotes stS dbH (db : Int)) (hsdDen : BigInt.Denotes stS sdH scaleDen)
    (hdivSpec : qPolyDivremSpec
      (qPolyNormalise ((qZ.map (· * (db : Int))).map fun c : Int => (c : Rat) / (scaleDen : Rat)))
      (qPolyNormalise (wZ.map fun c : Int => (c : Rat) / (scaleDen : Rat))) A B)
    (hNeedEq : (if A.length < B.length then 0 else A.length - B.length + 1) = lenQ ∧
      (if A.length < B.length then A.length else B.length - 1) = lenB - 1)
    (hmS : (BiPool.At pool stS ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
      MemDom ar.retired ⋆ array64 w wH ⋆ array64 qbuf qH ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptSlotCap q allocQ dQ ⋆ FmpqPolyOptSlotCap r allocR dR ⋆
      WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mS)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocQ' allocR' : Nat)
      (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' (fun k => optDom q dQ k ∨ optDom r dR k)
                       (fun k => optDom q dQ' k ∨ optDom r dR' k) →
      ((q = 0#64 ∨ (if A.length < B.length then 0 else A.length - B.length + 1) ≤ allocQ) →
       (r = 0#64 ∨ (if A.length < B.length then A.length else B.length - 1) ≤ allocR) →
        ar' = ar ∧ dQ' = dQ ∧ dR' = dR ∧ allocQ' = allocQ ∧ allocR' = allocR) →
      (rc = 1#64 → ∀ Qp Rp : FmpqPoly, qPolyDivremSpec Qp Rp A B →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptAtCap st' q Qp allocQ' dQ' ⋆
         FmpqPolyOptAtCap st' r Rp allocR' dR' ⋆ WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptSlotCap q allocQ' dQ' ⋆
         FmpqPolyOptSlotCap r allocR' dR' ⋆ WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (divremPostLoopExpr pool arena (BitVec.ofNat 64 ar.top) q r w qbuf
      (BitVec.ofNat 64 lenA) (BitVec.ofNat 64 lenB) (BitVec.ofNat 64 lenQ) dbH sdH i0) mS := by
  let Qp := qPolyNormalise
    ((qZ.map (· * (db : Int))).map fun c : Int => (c : Rat) / (scaleDen : Rat))
  let Rp := qPolyNormalise (wZ.map fun c : Int => (c : Rat) / (scaleDen : Rat))
  have hqLeA : lenQ ≤ lenA := hQdef ▸ qd_lenQ_le hBpos hAle
  have hltQ : lenQ < 2 ^ 58 := Nat.lt_of_le_of_lt hqLeA hltA
  have hfitBoth : 8 * lenA + 8 * lenQ ≤ 2 ^ 64 := qd_mul8_add_le hltA hltQ
  have hfitA : 8 * lenA ≤ 2 ^ 64 := qd_mul8_le hltA
  have hfitQ : 8 * lenQ ≤ 2 ^ 64 := qd_mul8_le hltQ
  have hlenQNat : (BitVec.ofNat 64 lenQ).toNat = lenQ := qd_ofNat hltQ
  have hlbNat : (BitVec.ofNat 64 lenB).toNat = lenB := qd_ofNat (Nat.lt_of_le_of_lt hAle hltA)
  have hbm1Nat : (BitVec.ofNat 64 lenB - 1).toNat = lenB - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlbNat]; exact hBpos)), hlbNat]; rfl
  have hbm1LeA : lenB - 1 ≤ lenA := Nat.le_trans (Nat.sub_le lenB 1) hAle
  dsimp only [divremPostLoopExpr, qdBin, qdCmp, qdOffSt, qdGrp0, qdGrp2]
  have hFailRel : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
      (BiPool.At pool stF ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
       MemDom ar.retired ⋆ MemDom (inRange w (8 * lenA)) ⋆ MemDom (inRange qbuf (8 * lenQ)) ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptSlotCap q allocQ dQ ⋆
       FmpqPolyOptSlotCap r allocR dR ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
    intro stF mF hwfF hExtF hmF
    obtain ⟨hstTop, hmRel⟩ := qp_divrem_release_memdoms har2Wf hwEq hqEq hfitBoth
      (fperm% hmF : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
        MemDom ar.retired ⋆ MemDom (inRange w (8 * lenA)) ⋆
        MemDom (inRange qbuf (8 * lenQ)) ⋆ _) mF)
    exact ⟨hstTop, (hQ 0#64 stF ar allocQ allocR dQ dR _ (Or.inl rfl) hwfF hExtF harWf
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).2 rfl
      (qp_divrem_fail_dispatch hExtF (fperm% hmRel))⟩
  refine wp_join_state (ts := [i64, i64])
    (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
    (fun p mQ => DivremAfterQInv ctx pool arena q r a b w qbuf st stS ar Qp A B
      allocQ allocR allocA allocB lenA lenQ dQ dR dA dB wH R p.2 mQ)
    (fun _ pQ mQ ⟨stQ, allocQ', dQ', dQLeft, hkeptQ, hwfQ, hExtSQ, hQCons,
      hQKept0, hQNoR, hmQ⟩ => ?_)
    (fun JqOut hJqOut => ?_)
  · have hExt0Q := PoolState.Extends.trans hExt0S hExtSQ
    fsteps_straight; refine wp_join_state (ts := [i64, i64])
      (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p mR => DivremAfterRInv ctx pool arena q r a b w qbuf st ar Qp Rp A B
        allocQ allocR allocA allocB lenA lenB lenQ dQ dR dA dB R p.2 mR)
      (fun _ pR mR ⟨stR, allocQ', allocR', dQ', dR', dQLeft, dRLeft, hkeptR,
        hwfR, hExt0R, hQCons, hRCons, hRKept0, hRNoR, hmR⟩ => ?_)
      (fun JrOut hJrOut => ?_)
    · fsteps_straight; refine wp_join_state0 (α := Unit) (fun _ mF => Q (1#64, ()) mF)
        (fun _ _ _ hq => by fsteps_straight; exact hq) (fun Jfin hJfin => ?_)
      fsteps_straight; fbranch hkR0 hkRNz
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRKept0 hkR0
        rw [h1, h2, h3, h4, h5, h6] at hmR
        obtain ⟨hstTop, hmRel⟩ := qp_divrem_release_memdoms har2Wf hwEq hqEq hfitBoth
          (fperm% hmR : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
            MemDom ar.retired ⋆ MemDom (inRange w (8 * lenA)) ⋆
            MemDom (inRange qbuf (8 * lenQ)) ⋆ _) mR)
        exact wp_store_off hstTop (by
          fsteps_straight; exact hJfin () _ ((hQ 1#64 stR ar allocQ allocR dQ dR _ (Or.inr rfl)
            hwfR hExt0R harWf (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)
            (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).1 rfl Qp Rp hdivSpec
            (qp_divrem_can_dispatch hExt0R (fperm% hmRel))))
      · obtain ⟨har'Wf, har'Ext, har'Cons, hmRet⟩ := qp_divrem_retire_memdoms harWf
          hleBoth hwEq hqEq hQCons hRCons
          (fperm% hmR : (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
            MemDom ar.retired ⋆ MemDom dRLeft ⋆ MemDom dQLeft ⋆ _) mR)
        fsteps_straight; exact hJfin () mR ((hQ 1#64 stR _ allocQ' allocR' dQ' dR' mR (Or.inr rfl)
          hwfR hExt0R har'Wf har'Ext har'Cons (fun hq hr => by
            rw [hNeedEq.1] at hq; rw [hNeedEq.2] at hr; exact absurd (hRNoR hq hr) hkRNz)).1
          rfl Qp Rp hdivSpec (qp_divrem_can_dispatch hExt0R (fperm% hmRet)))
    · fsteps_straight; fbranch hrNz hr0
      · rw [qp_divrem_opt_slot_some hrNz] at hmQ
        fsteps_straight; refine divrem_trim_wp (m := mQ) (hwHL.trans hwZL.symm)
          (by rw [hbm1Nat, hwZL]; exact hbm1LeA)
          (BigIntListDenotes.mono hExtSQ hwDen)
          (fun t ht => hwDeg t (by rw [hbm1Nat] at ht; exact ht))
          (fperm% hmQ) (fun rl hrlLe hwzR => ?_)
        rw [hbm1Nat] at hrlLe
        have hrlA : rl.toNat ≤ lenA := Nat.le_trans hrlLe hbm1LeA
        refine wp_join_state (ts := [i64, i64])
          (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
          (fun p mR => DivremAfterRInv ctx pool arena q r a b w qbuf st ar Qp Rp A B
            allocQ allocR allocA allocB lenA lenB lenQ dQ dR dA dB R p.2 mR)
          (fun _ pR mR h => by fsteps_straight; exact hJrOut pR mR h) (fun JrIn hJrIn => ?_)
        fsteps_straight; fbranch hrl0 hrlNz
        · have hrl0N : rl.toNat = 0 := bv64_eq_zero_toNat hrl0
          have hRp0 : Rp = [] := qp_divrem_trim_zero (fun t => hwzR t (hrl0N.symm ▸ Nat.zero_le t))
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨stQ, allocR, dR, _, hwfQ, fperm% hmQ, ?_⟩
          dsimp only; intro mZ hmZ
          change (WithDom (FmpqPolyAtCap stQ r [] allocR) dR ⋆ _) mZ at hmZ
          rw [← hRp0, ← qp_divrem_opt_at_some hrNz] at hmZ
          have hmZM := qp_divrem_array_to_memDom hwHL hfitA (fperm% hmZ : (array64 w wH ⋆ _) mZ)
          fsteps_straight; exact hJrIn pQ mZ ⟨stQ, allocQ', allocR, dQ', dR, dQLeft,
            inRange w (8 * lenA), hkeptQ, hwfQ, hExt0Q, hQCons,
            fun _ => Iff.rfl, fun h0 => let ⟨a, b, c⟩ := hQKept0 h0; ⟨a, b, c, rfl, rfl, rfl⟩,
            fun hq _ => hQNoR hq, fperm% hmZM⟩
        · refine divrem_copy_steal_can_wp hCan (m0 := mQ) (kept0Arg := Arg.var pQ.2)
            (Jout := JrIn) hwfQ hrNz hsdNz hrlA hltA hwHL
            (List.length_take_of_le (hwZL.symm ▸ hrlA))
            (BigIntListDenotes.take rl.toNat (BigIntListDenotes.mono hExtSQ hwDen))
            (BigInt.Denotes.mono hExtSQ hsdDen) hkeptQ (fperm% hmQ)
            (fun stR allocR' dR' dRLeft dI' kept' mR hwfR hExtQR hkept' hRCons hRk0 hRle hmR => ?_)
            (fun stR allocR' dR' dRLeft kept' mR hwfR hExtQR hkept' hRCons hRk0 hRle hmR => ?_)
          · rw [qp_divrem_trim_norm hwzR, ← qp_divrem_opt_at_some hrNz] at hmR
            have hmRQ := qp_divrem_optAt_mono hExtQR
              (fperm% hmR : (FmpqPolyOptAtCap stQ q Qp allocQ' dQ' ⋆ _) mR)
            exact hJrIn (dI', kept') mR ⟨stR, allocQ', allocR', dQ', dR', dQLeft, dRLeft,
              hkept', hwfR, PoolState.Extends.trans hExt0Q hExtQR, hQCons, hRCons, fun h0 =>
                let ⟨hq0, h1, h2, h3⟩ := hRk0 h0; let ⟨a, b, c⟩ := hQKept0 hq0
                ⟨a, b, c, h1, h2, h3⟩,
              fun hq hr => by
                have ⟨hk, _, _, _⟩ := hRle (Nat.le_trans hrlLe (hr.resolve_left hrNz))
                dsimp only [Arg.val] at hk; rw [hk, hQNoR hq],
              fperm% hmRQ⟩
          · have hExt0R := PoolState.Extends.trans hExt0Q hExtQR
            rw [← qp_divrem_opt_slot_some hrNz] at hmR
            have hmRQ := qp_divrem_optAt_to_slot
              (fperm% hmR : (FmpqPolyOptAtCap stQ q Qp allocQ' dQ' ⋆ _) mR)
            constructor
            · intro h0
              obtain ⟨hq0, h4, h5, h6⟩ := hRk0 h0
              obtain ⟨h1, h2, h3⟩ := hQKept0 hq0
              rw [h1, h2, h3, h4, h5, h6] at hmRQ
              exact hFailRel hwfR hExt0R (fperm% hmRQ)
            · intro hnz
              obtain ⟨har'Wf, har'Ext, har'Cons, hmRet⟩ := qp_divrem_retire_memdoms
                harWf hleBoth hwEq hqEq hQCons hRCons
                (fperm% hmRQ :
                  (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
                   MemDom ar.retired ⋆ MemDom dRLeft ⋆ MemDom dQLeft ⋆ _) mR)
              exact (hQ 0#64 stR _ allocQ' allocR' dQ' dR' mR (Or.inl rfl) hwfR hExt0R
                har'Wf har'Ext har'Cons (fun hq hr => by
                  rw [hNeedEq.1] at hq; rw [hNeedEq.2] at hr
                  have ⟨hk, _, _, _⟩ := hRle (Nat.le_trans hrlLe (hr.resolve_left hrNz))
                  dsimp only [Arg.val] at hk
                  exact absurd (by rw [hk, hQNoR hq]) hnz)).2 rfl
                (qp_divrem_fail_dispatch hExt0R (fperm% hmRet))
      · subst hr0
        have hmQM := qp_divrem_array_to_memDom hwHL hfitA (fperm% hmQ : (array64 w wH ⋆ _) mQ)
        fsteps_straight; exact hJrOut pQ mQ ⟨stQ, allocQ', allocR, dQ', dR, dQLeft,
          inRange w (8 * lenA), hkeptQ, hwfQ, hExt0Q, hQCons, fun _ => Iff.rfl,
          fun h0 => let ⟨a, b, c⟩ := hQKept0 h0; ⟨a, b, c, rfl, rfl, rfl⟩,
          fun hq _ => hQNoR hq,
          by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using (fperm% hmQM : (BiPool.At pool stQ ⋆
            FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
            MemDom ar.retired ⋆ MemDom dQLeft ⋆ MemDom (inRange w (8 * lenA)) ⋆
            cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptAtCap stQ q Qp allocQ' dQ' ⋆
            FmpqPolyOptSlotCap 0 allocR dR ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
            WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mQ)⟩
  · fsteps_straight; fbranch hqNz hq0
    · rw [qp_divrem_opt_slot_some hqNz] at hmS
      refine divrem_trim_wp (m := mS) (hqHL.trans hqZL.symm)
        (by rw [hlenQNat, hqZL]; exact Nat.le_refl _) hqDen
        (fun t ht => list_getD_eq_zero_of_le (hqZL.symm ▸ hlenQNat ▸ ht))
        (fperm% hmS) (fun ql hqlLe hqzR => ?_)
      rw [hlenQNat] at hqlLe
      refine wp_join_state (ts := [i64, i64])
        (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p mQ => DivremAfterQInv ctx pool arena q r a b w qbuf st stS ar Qp A B
          allocQ allocR allocA allocB lenA lenQ dQ dR dA dB wH R p.2 mQ)
        (fun _ pQ mQ h => by fsteps_straight; exact hJqOut pQ mQ h) (fun JqIn hJqIn => ?_)
      fsteps_straight; fbranch hql0 hqlNz
      · have hql0N : ql.toNat = 0 := bv64_eq_zero_toNat hql0
        have hQp0 : Qp = [] :=
          qp_divrem_trim_scale_zero (fun t => hqzR t (hql0N.symm ▸ Nat.zero_le t))
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨stS, allocQ, dQ, _, hwfS, fperm% hmS, ?_⟩
        dsimp only; intro mZ hmZ
        change (WithDom (FmpqPolyAtCap stS q [] allocQ) dQ ⋆ _) mZ at hmZ
        rw [← hQp0, ← qp_divrem_opt_at_some hqNz] at hmZ
        have hmZM := qp_divrem_array_to_memDom hqHL hfitQ (fperm% hmZ : (array64 qbuf qH ⋆ _) mZ)
        fsteps_straight; exact hJqIn (i0, 0#64) mZ ⟨stS, allocQ, dQ, inRange qbuf (8 * lenQ),
          Or.inl rfl, hwfS, PoolState.Extends.refl stS, fun _ => Iff.rfl,
          fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fperm% hmZM⟩
      · refine divrem_scale_q_db_wp hMul (m0 := mS) hwfS hddB hqlLe hltQ hqHL hqZL hqDen
          (fperm% hmS)
          (fun {stF} {qHF} {mF} hwfF hExtSF hqFL hmF => by
            rw [← qp_divrem_opt_slot_some hqNz] at hmF
            have h1 := qp_divrem_array_to_memDom hwHL hfitA (fperm% hmF : (array64 w wH ⋆ _) mF)
            have h2 := qp_divrem_array_to_memDom hqFL hfitQ (fperm% h1 : (array64 qbuf qHF ⋆ _) mF)
            exact hFailRel hwfF (PoolState.Extends.trans hExt0S hExtSF) (fperm% h2))
          (fun sti qHi iEnd mi hwfI hExtSI hqHiL hqTkDen hmi => ?_)
        refine divrem_copy_steal_can_wp hCan (m0 := mi) (kept0Arg := Arg.imm 0) (Jout := JqIn)
          hwfI hqNz hsdNz hqlLe hltQ hqHiL
          (by rw [List.length_map, List.length_take_of_le (hqZL.symm ▸ hqlLe)]) hqTkDen
          (BigInt.Denotes.mono hExtSI hsdDen) (Or.inl rfl) (fperm% hmi)
          (fun stQ allocQ' dQ' dQLeft dI' kept' mQ hwfQ hExtIQ hkept' hQCons hQk0 hQle hmQ => ?_)
          (fun stQ allocQ' dQ' dQLeft kept' mQ hwfQ hExtIQ hkept' hQCons hQk0 hQle hmQ => ?_)
        · rw [qp_divrem_trim_scale_norm hqzR, ← qp_divrem_opt_at_some hqNz] at hmQ
          exact hJqIn (dI', kept') mQ ⟨stQ, allocQ', dQ', dQLeft, hkept', hwfQ,
            PoolState.Extends.trans hExtSI hExtIQ, hQCons,
            fun h0 => let ⟨_, h1, h2, h3⟩ := hQk0 h0; ⟨h1, h2, h3⟩,
            fun hq => (hQle (Nat.le_trans hqlLe (hq.resolve_left hqNz))).1,
            fperm% hmQ⟩
        · have hExt0Q := PoolState.Extends.trans hExt0S (PoolState.Extends.trans hExtSI hExtIQ)
          rw [← qp_divrem_opt_slot_some hqNz] at hmQ
          have hmQM := qp_divrem_array_to_memDom hwHL hfitA (fperm% hmQ : (array64 w wH ⋆ _) mQ)
          constructor
          · intro h0
            obtain ⟨_, h1, h2, h3⟩ := hQk0 h0
            rw [h1, h2, h3] at hmQM
            exact hFailRel hwfQ hExt0Q (fperm% hmQM)
          · intro hnz
            obtain ⟨har'Wf, har'Ext, har'Cons, hmRet⟩ := qp_divrem_retire_memdoms
              harWf hleBoth hwEq hqEq hQCons (fun _ => Iff.rfl)
              (fperm% hmQM :
                (FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
                 MemDom ar.retired ⋆ MemDom (inRange w (8 * lenA)) ⋆
                 MemDom dQLeft ⋆ _) mQ)
            exact (hQ 0#64 stQ _ allocQ' allocR dQ' dR mQ (Or.inl rfl) hwfQ hExt0Q
              har'Wf har'Ext har'Cons (fun hq _ => by
                rw [hNeedEq.1] at hq
                exact absurd (hQle (Nat.le_trans hqlLe (hq.resolve_left hqNz))).1 hnz)).2 rfl
              (qp_divrem_fail_dispatch hExt0Q (fperm% hmRet))
    · subst hq0
      have hmSM := qp_divrem_array_to_memDom hqHL hfitQ (fperm% hmS : (array64 qbuf qH ⋆ _) mS)
      fsteps_straight; exact hJqOut (i0, 0#64) mS ⟨stS, allocQ, dQ, inRange qbuf (8 * lenQ),
        Or.inl rfl, hwfS, PoolState.Extends.refl stS, fun _ => Iff.rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ => rfl, by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using (fperm% hmSM :
          (BiPool.At pool stS ⋆ FlintArenaAt arena (ar.clearRetired.bump (8 * lenA + 8 * lenQ)) ⋆
           MemDom ar.retired ⋆ MemDom (inRange qbuf (8 * lenQ)) ⋆ array64 w wH ⋆ cell64 ctx pool ⋆
           cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptSlotCap 0 allocQ dQ ⋆
           FmpqPolyOptSlotCap r allocR dR ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
           WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mS)⟩

private noncomputable def divremLtBranchExpr (arena q r a : Val i64) : Expr Val Cont [i64] :=
  qdGrp0 (qdGrp0 (Expr.ret (Arg.imm 1, ())) fun Jq =>
      qdCmp CmpOp.ne (Arg.var q) (Arg.imm 0) fun pq =>
      Expr.jnz (Arg.var pq.fst)
        (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var q, ()) fun _ =>
          Expr.jump Jq ())
        (Expr.jump Jq ())) fun Jr =>
    qdCmp CmpOp.ne (Arg.var r) (Arg.imm 0) fun pr =>
    Expr.jnz (Arg.var pr.fst)
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
        (Arg.var arena, Arg.var r, Arg.var a, ()) fun pset =>
       qdCmp CmpOp.eq (Arg.var pset.fst) (Arg.imm 0) fun pz =>
       Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump Jr ()))
      (Expr.jump Jr ())

private theorem divrem_lt_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    {ctx pool arena q r a b : Val i64} {st : PoolState} {ar : ArenaState}
    {A B : FmpqPoly} {allocQ allocR allocA allocB : Nat}
    {dQ dR dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (harWf : ar.Wf) (hBne : B ≠ [])
    (hnA : qPolyIsNormal A) (hnB : qPolyIsNormal B) (hltAB : A.length < B.length)
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolyOptSlotCap q allocQ dQ ⋆
      FmpqPolyOptSlotCap r allocR dR ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocQ' allocR' : Nat)
      (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' (fun k => optDom q dQ k ∨ optDom r dR k)
                       (fun k => optDom q dQ' k ∨ optDom r dR' k) →
      ((q = 0#64 ∨ (if A.length < B.length then 0 else A.length - B.length + 1) ≤ allocQ) →
       (r = 0#64 ∨ (if A.length < B.length then A.length else B.length - 1) ≤ allocR) →
        ar' = ar ∧ dQ' = dQ ∧ dR' = dR ∧ allocQ' = allocQ ∧ allocR' = allocR) →
      (rc = 1#64 → ∀ Qp Rp : FmpqPoly, qPolyDivremSpec Qp Rp A B →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptAtCap st' q Qp allocQ' dQ' ⋆
         FmpqPolyOptAtCap st' r Rp allocR' dR' ⋆ WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyOptSlotCap q allocQ' dQ' ⋆
         FmpqPolyOptSlotCap r allocR' dR' ⋆ WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
         WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (divremLtBranchExpr arena q r a) m := by
  have hctxFlat := qp_ctxPtrs_unpack (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  dsimp only [divremLtBranchExpr, qdCmp, qdGrp0]
  refine wp_join_state0 (α := Unit) (fun _ m1 =>
    ∃ (ar1 : ArenaState) (allocR1 : Nat) (dR1 : BitVec 64 → Prop),
      ar1.Wf ∧ ar.Extends ar1 ∧
      ar.Conserves ar1 (fun k => optDom q dQ k ∨ optDom r dR k)
                       (fun k => optDom q dQ k ∨ optDom r dR1 k) ∧
      ((r = 0#64 ∨ A.length ≤ allocR) → ar1 = ar ∧ dR1 = dR ∧ allocR1 = allocR) ∧
      (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆ FmpqPolyOptSlotCap q allocQ dQ ⋆
       FmpqPolyOptAtCap st r A allocR1 dR1 ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m1)
    (fun _ _ m1 ⟨ar1, allocR1, dR1, har1, hExt1, hCons1, hNoR1, hm1⟩ => ?_) (fun Jr hJr => ?_)
  · refine wp_join_state0 (α := Unit) (fun _ m2 =>
      (FlintPolyCtxPtrs ctx pool arena st ar1 ⋆ FmpqPolyOptAtCap st q [] allocQ dQ ⋆
       FmpqPolyOptAtCap st r A allocR1 dR1 ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
       WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) m2)
      (fun _ _ m2 hm2 => by
        fsteps_straight
        refine (hQ 1#64 st ar1 allocQ allocR1 dQ dR1 m2 (Or.inr rfl) hwf
          (PoolState.Extends.refl st) har1 hExt1 hCons1 ?_).1 rfl [] A
          (qp_divrem_lt_spec hBne hnA hnB hltAB) hm2
        intro _ hr; simp only [hltAB, ↓reduceIte] at hr
        have ⟨h1, h2, h3⟩ := hNoR1 hr; exact ⟨h1, rfl, h2, rfl, h3⟩)
      (fun Jq hJq => ?_)
    fsteps_straight; fbranch hqNz hq0
    · rw [qp_divrem_opt_slot_some hqNz] at hm1
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, allocQ, dQ, _, hwf, fperm% hm1, ?_⟩
      dsimp only; intro m2 hm2
      change (WithDom (FmpqPolyAtCap st q [] allocQ) dQ ⋆ _) m2 at hm2
      rw [← qp_divrem_opt_at_some hqNz] at hm2
      fsteps_straight; exact hJq () m2 (fperm% hm2)
    · subst hq0; fsteps_straight
      exact hJq () m1 (by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm1)
  · fsteps_straight; fbranch hrNz hr0
    · rw [qp_divrem_opt_slot_some hrNz] at hctxFlat
      have hneRA : r ≠ a := by
        obtain ⟨cR0, _, _, _, _, _, _, _, hfr⟩ := fmpqPolySlotCap_withDom_unpack
          (fperm% hctxFlat : (WithDom (FmpqPolySlotCap r allocR) dR ⋆ _) m)
        obtain ⟨_, _, cA0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfa⟩ :=
          fmpqPolyAtCap_withDom_unpack
            (fperm% hfr : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
        exact cell64_sep_ne (fperm% hfa : (cell64 r cR0 ⋆ cell64 a cA0 ⋆ _) m)
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, A, allocR, allocA, dR, dA,
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FmpqPolyOptSlotCap q allocQ dQ ⋆ WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R),
        hwf, harWf, ?_, ?_⟩
      · unfold FmpqPolyUnaryCapPre; simp only [hneRA, ↓reduceIte]; fperm hctxFlat
      · dsimp only; intro rc ar1 allocR1 dR1 m1 hrc har1 hExt1 hCons1 hNoR1
        have hC1 : ar.Conserves ar1 (fun k => optDom q dQ k ∨ optDom r dR k)
            (fun k => optDom q dQ k ∨ optDom r dR1 k) :=
          ArenaState.Conserves.congr (fun k => by rw [qd_optDom_ne hrNz])
            (fun k => by rw [qd_optDom_ne hrNz])
            (ArenaState.Conserves.or_left (dE := optDom q dQ) hCons1)
        constructor
        · intro _ hm1; fguard; fsteps_straight
          unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1
          simp only [hneRA, ↓reduceIte] at hm1
          rw [← qp_divrem_opt_at_some hrNz] at hm1
          have hctx1 := qp_ctxPtrs_pack (fperm% hm1 :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena ar1 ⋆ _) m1)
          exact hJr () m1 ⟨ar1, allocR1, dR1, har1, hExt1, hC1,
            fun h => hNoR1 (h.resolve_left hrNz), fperm% hctx1⟩
        · intro _ hm1; fguard; fsteps_straight
          unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1
          simp only [hneRA, ↓reduceIte] at hm1
          rw [← qp_divrem_opt_slot_some hrNz] at hm1
          have hctx1 := qp_ctxPtrs_pack (fperm% hm1 :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena ar1 ⋆ _) m1)
          refine (hQ 0#64 st ar1 allocQ allocR1 dQ dR1 m1 (Or.inl rfl) hwf
            (PoolState.Extends.refl st) har1 hExt1 hC1 ?_).2 rfl (fperm% hctx1)
          intro _ hr; simp only [hltAB, ↓reduceIte] at hr
          have ⟨h1, h2, h3⟩ := hNoR1 (hr.resolve_left hrNz); exact ⟨h1, rfl, h2, rfl, h3⟩
    · subst hr0; fsteps_straight
      refine hJr () m ⟨ar, allocR, dR, harWf, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar _, fun _ => ⟨rfl, rfl, rfl⟩,
        by simpa [FmpqPolyOptSlotCap, FmpqPolyOptAtCap] using hm⟩

private theorem qp_divrem_unlift_ab {ctx pool arena a b : BitVec 64}
    {st' : PoolState} {ar' : ArenaState} {A B : FmpqPoly} {allocA allocB : Nat}
    {dA dB : BitVec 64 → Prop} {P R : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ P ⋆
      WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
      WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m') :
    (FlintPolyCtxAt ctx st' ar' ⋆ P ⋆ FmpqPolyAt st' a A ⋆ FmpqPolyAt st' b B ⋆ R) m' := by
  have h1 := qp_ctxPtrs_to_at (fperm% hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆ _) m')
  have h2 := qp_withDom_atCap_to_at (fperm% h1 : (WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆ _) m')
  have h3 := qp_withDom_atCap_to_at (fperm% h2 : (WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ _) m')
  fperm h3

public section

/-- `fmpq_poly_divrem(ctx, q, r, a, b) -> {0, 1}` (optional-output `Cap` mode). -/
theorem fmpq_poly_divrem_cap_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSub : Γ.Has "bi_sub" biSubOomSpec)
    (hPow : Γ.Has "fmpq_poly_pow_bi" fmpqPolyPowBiSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ xs m Q X, fmpqPolyDivremCapSpec xs m Q X → Func.wp Γ fmpq_poly_divrem.body xs m Q X := by
  rintro ⟨ctx, q, r, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocQ, allocR, allocA, allocB, dQ, dR, dA, dB, R,
     hwf, harWf, hm, hQ⟩
  obtain ⟨csA, da, cA, hdA, hsA, tailA, hda, hnA, hzA, hgA, hPA, hPlA, hlenA, halA, hltA,
    hdenA, hddA, hdA', hflatA⟩ := fmpqPolyAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ _) m)
  obtain ⟨csB, db, cB, hdB, hsB, tailB, hdb, hnB, hzB, hgB, hPB, hPlB, hlenB, halB, hltB,
    hdenB, hddB, hdB', hflatB⟩ := fmpqPolyAtCap_withDom_unpack
      (fperm% hm : (WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ _) m)
  have hctxFlat := qp_ctxPtrs_unpack (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hltAL : csA.length < 2 ^ 58 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_of_eq hlenA.symm) (halA ▸ Nat.le_add_right hsA.length tailA.length)) hltA
  have hltBL : csB.length < 2 ^ 58 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_of_eq hlenB.symm) (halB ▸ Nat.le_add_right hsB.length tailB.length)) hltB
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := qd_ofNat hltAL
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := qd_ofNat hltBL
  dsimp only [Func.wp, fmpq_poly_divrem, fmpq_poly_divrem_body]
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflatB)) ?_; fsteps_straight
  fbranch hlb0 hlbNz
  · fsteps_straight; exact (hQ 0#64 st ar allocQ allocR dQ dR m (Or.inl rfl) hwf
      (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).2 rfl hm
  have hBne : B ≠ [] := fun h => hlbNz (by rw [h] at hPlB; simp at hPlB; rw [← hPlB]; rfl)
  have hcsBNe : csB ≠ [] := fun h => hBne (by rw [hPB, h]; rfl)
  have hlbPos : 1 ≤ csB.length := by
    cases csB with | nil => exact absurd rfl hcsBNe | cons _ _ => simp
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflatA)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hctxFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hctxFlat)) ?_; fsteps_straight
  fbranch hltAB hgeAB
  · -- Case lenA < lenB
    rw [hlaNat, hlbNat] at hltAB
    exact divrem_lt_branch_wp hSet hZero (m := m) hwf harWf hBne
      (by rw [hPA]; exact qPolyOfZPoly_isNormal _ _)
      (by rw [hPB]; exact qPolyOfZPoly_isNormal _ _) (by rw [hPlA, hPlB]; exact hltAB) hm hQ
  -- Case lenA ≥ lenB
  rw [hlaNat, hlbNat] at hgeAB
  obtain ⟨lenQ, hlenQDef⟩ : ∃ x : Nat, x = csA.length - csB.length + 1 := ⟨_, rfl⟩
  have hqLeA : lenQ ≤ csA.length := hlenQDef ▸ qd_lenQ_le hlbPos hgeAB
  have hltQ : lenQ < 2 ^ 58 := Nat.lt_of_le_of_lt hqLeA hltAL
  have hlenQNat : (BitVec.ofNat 64 lenQ).toNat = lenQ := qd_ofNat hltQ
  have hlenQBv : BitVec.ofNat 64 csA.length - BitVec.ofNat 64 csB.length + 1 =
      BitVec.ofNat 64 lenQ := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlaNat, hlbNat]; exact hgeAB)),
        hlaNat, hlbNat, show (1 : BitVec 64).toNat = 1 from rfl, hlenQNat, ← hlenQDef,
        Nat.mod_eq_of_lt (qd_lt64 hltQ)])
  have hbm1Nat : (BitVec.ofNat 64 csB.length - 1).toNat = csB.length - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hlbNat]; exact hlbPos)), hlbNat]; rfl
  have hbm1B : csB.length - 1 < csB.length := Nat.sub_lt hlbPos Nat.zero_lt_one
  have hbm1HsB : csB.length - 1 < hsB.length := hlenB.symm ▸ hbm1B
  have hbm1Lt : (BitVec.ofNat 64 csB.length - 1).toNat < (hsB ++ tailB).length :=
    hbm1Nat.symm ▸ List.length_append ▸ Nat.lt_of_lt_of_le hbm1HsB (Nat.le_add_right _ _)
  let lbH := (hsB ++ tailB)[(BitVec.ofNat 64 csB.length - 1).toNat]'hbm1Lt
  have hlbDen : BigInt.Denotes st lbH (csB.getD (csB.length - 1) 0) := by
    dsimp only [lbH]; rw [List.getElem_append_left (hbm1Nat.symm ▸ hbm1HsB), list_getD_lt hbm1B]
    have h1 := BigIntListDenotes.getElem hdenB (csB.length - 1) hbm1HsB hbm1B
    have h2 : hsB[(BitVec.ofNat 64 csB.length - 1).toNat]'(hbm1Nat.symm ▸ hbm1HsB) =
        hsB[csB.length - 1]'hbm1HsB := by congr 1
    rw [h2]; exact h1
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflatA)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hflatB)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hflatB)) ?_; fsteps_straight
  refine wp_ld (qp_array64_load_idx hbm1Lt (fperm% hflatB)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (by unfold FlintArenaAt at hctxFlat; fperm hctxFlat)) ?_
  fsteps_straight; rw [hlenQBv]
  have halA8 := qd_align8_mul8 (Nat.le_trans hlbPos hgeAB) hltAL
  have halQ8 := qd_align8_mul8 (hlenQDef ▸ Nat.succ_pos _) hltQ
  have hEnter := arena_enter_frame (fperm% hctxFlat : (FlintArenaAt arena ar ⋆ _) m)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, fperm% hEnter, ?_⟩
  dsimp only; intro w m1 hwRes; rw [halA8] at hwRes
  obtain ⟨ar1, dW, har1Wf, hbuf1, hcap1, htop1, hret1, hdW, hwOk, hm1⟩ :=
    qp_divrem_alloc1 harWf (Nat.le_trans hlbPos hgeAB) hltAL hwRes
  fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1, _, har1Wf, fperm% hm1, ?_⟩
  dsimp only; intro qbuf m2 hqRes; rw [halQ8] at hqRes
  obtain ⟨ar2, dQbuf, har2Wf, hbuf2, hcap2, htop2, hret2, hcov2, hbothOk, hm2⟩ :=
    qp_divrem_alloc2 (lenA := csA.length) (lenQ := lenQ) harWf har1Wf hltQ
      hbuf1 hcap1 htop1 hret1 hdW hwOk hqRes
  refine wp_join_state0 (α := Unit) (fun _ mF => mF = m2) (fun _ _ mF hmF => ?_) (fun Jf hJf => ?_)
  · subst hmF
    have hmM := memDom_merge (fperm% hm2 : (MemDom dW ⋆ MemDom dQbuf ⋆ _) mF)
    obtain ⟨hstTop, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := ar2)
      (dDead := fun k => dW k ∨ dQbuf k) (m := mF) har2Wf hbuf2 hcap2 htop2
      (fun k => by rw [hret2]; simp only [or_false]; exact hcov2 k) (fperm% hmM)
    exact wp_ret_store_off hstTop ((hQ 0#64 st ar allocQ allocR dQ dR _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st) harWf (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar _) (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).2 rfl
      (qp_divrem_fail_dispatch (PoolState.Extends.refl st) (fperm% hmRel)))
  · fsteps_straight; fbranch hw0 hwNe
    · fsteps_straight; exact hJf () m2 rfl
    fsteps_straight; fbranch hq0 hqNe
    · fsteps_straight; exact hJf () m2 rfl
    obtain ⟨hwEq, hqEq, rfl, hleBoth, hdWEq, hdQEq⟩ := hbothOk hwNe hqNe
    have hfitA : 8 * csA.length ≤ 2 ^ 64 := qd_mul8_le hltAL
    have hfitQ : 8 * lenQ ≤ 2 ^ 64 := qd_mul8_le hltQ
    rw [memDom_congr hdWEq, ← region_eq_memDom hfitA,
        memDom_congr hdQEq, ← region_eq_memDom hfitQ] at hm2
    obtain ⟨wInit, hwInitL, hm2W⟩ := qp_region_to_array64_sep (n := csA.length) hfitA
      (fperm% hm2 : (region w (8 * csA.length) ⋆ _) m2)
    obtain ⟨qInit, hqInitL, hm2WQ⟩ := qp_region_to_array64_sep (n := lenQ) hfitQ
      (fperm% hm2W : (region qbuf (8 * lenQ) ⋆ _) m2)
    obtain ⟨Rbg, hRbg⟩ : ∃ P : Mem 64 → Prop, P =
        (FlintArenaAt arena (ar.clearRetired.bump (8 * csA.length + 8 * lenQ)) ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptSlotCap q allocQ dQ ⋆
         FmpqPolyOptSlotCap r allocR dR ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆ R) := ⟨_, rfl⟩
    have hFailBg : ∀ {stF : PoolState} {wWs qWs : List (BitVec 64)} {mF : Mem 64},
        stF.Wf → st.Extends stF → wWs.length = csA.length → qWs.length = lenQ →
        (BiPool.At pool stF ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆
         WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg) mF →
        storeOk mF i64 (arena + 8#64) ∧
        Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      intro stF wWs qWs mF hwfF hExtF hwL hqL hmF
      rw [hRbg] at hmF
      obtain ⟨hstTop, hmRel⟩ := qp_divrem_release_both har2Wf hwEq hqEq
        (qd_mul8_add_le hltAL hltQ) hwL hqL
        (fperm% hmF :
          (FlintArenaAt arena (ar.clearRetired.bump (8 * csA.length + 8 * lenQ)) ⋆
           MemDom ar.retired ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆
           (BiPool.At pool stF ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
            FmpqPolyOptSlotCap q allocQ dQ ⋆ FmpqPolyOptSlotCap r allocR dR ⋆
            WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
            WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R)) mF)
      exact ⟨hstTop, (hQ 0#64 stF ar allocQ allocR dQ dR _ (Or.inl rfl) hwfF hExtF harWf
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)
        (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)).2 rfl
        (qp_divrem_fail_dispatch hExtF (fperm% hmRel))⟩
    -- Copy loop 1: w[0..lenA-1] = a->coeffs[0..lenA-1]
    fwhile_vars (μ := fun i => csA.length - i.toNat)
      (inv := fun i mi =>
        ∃ wWs : List (BitVec 64),
          i.toNat ≤ csA.length ∧ wWs.length = csA.length ∧
          BigIntListDenotes st (wWs.take i.toNat) (csA.take i.toNat) ∧
          (BiPool.At pool st ⋆ array64 w wWs ⋆ array64 qbuf qInit ⋆
           WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg) mi)
    · rintro ⟨wWs, hile, hwWsL, hwDen, hmi⟩
      fbranch hilt hige
      · rw [hlaNat] at hilt
        have hmi' := hmi; rw [hRbg] at hmi'
        obtain ⟨cA', hAi, hldCA, hldAi, hAiDen⟩ :=
          qp_divrem_atCap_load_coeff (m := mi) hilt hda hnA hzA hgA hPA (fperm% hmi')
        obtain ⟨hstW, hmi1⟩ := qp_array64_store_idx (i := i) (v := hAi) (hwWsL.symm ▸ hilt)
          (fperm% hmi : (array64 w wWs ⋆ _) mi)
        have hi1 := qp_bv_succ_toNat (x := i) (Nat.lt_of_le_of_lt hilt (qd_lt64 hltAL))
        fsteps_straight; refine wp_ld hldCA ?_; fsteps_straight; refine wp_ld hldAi ?_
        fsteps_straight; refine wp_st hstW ?_; fsteps_straight
        exact hBack (i + 1#64) _ (by rw [hi1]; exact qd_sub_dec hilt)
          ⟨wWs.set i.toNat hAi, by rw [hi1]; exact hilt, by simp [hwWsL],
          by rw [hi1]; exact qp_divrem_denotes_take_step (hwWsL.symm ▸ hilt) hilt hwDen hAiDen,
          fperm% hmi1⟩
      · rw [hlaNat] at hige
        have hiEq : i.toNat = csA.length := Nat.le_antisymm hile hige
        rw [hiEq, List.take_of_length_le (Nat.le_of_eq hwWsL),
          List.take_of_length_le (Nat.le_refl _)] at hwDen
        -- Zero loop 2: qbuf[0..lenQ-1] = BI_ZERO
        fwhile_vars (μ := fun i => lenQ - i.toNat)
          (inv := fun i mj =>
            ∃ qWs : List (BitVec 64),
              i.toNat ≤ lenQ ∧ qWs.length = lenQ ∧
              BigIntListDenotes st (qWs.take i.toNat) (List.replicate i.toNat 0) ∧
              (BiPool.At pool st ⋆ array64 w wWs ⋆ array64 qbuf qWs ⋆
               WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ Rbg) mj)
        · rintro ⟨qWs, hjle, hqWsL, hqDen, hmj⟩
          fbranch hjlt hjge
          · rw [hlenQNat] at hjlt
            obtain ⟨hstQ, hmj1⟩ := qp_array64_store_idx (i := i) (v := 1#64) (hqWsL.symm ▸ hjlt)
              (fperm% hmj : (array64 qbuf qWs ⋆ _) mj)
            have hi1 := qp_bv_succ_toNat (x := i) (Nat.lt_of_le_of_lt hjlt (qd_lt64 hltQ))
            fsteps_straight; refine wp_st_imm hstQ ?_; fsteps_straight
            exact hBack (i + 1#64) _ (by rw [hi1]; exact qd_sub_dec hjlt)
              ⟨qWs.set i.toNat 1#64, by rw [hi1]; exact hjlt, by simp [hqWsL],
              by rw [hi1]; exact qp_divrem_zero_take_step (hqWsL.symm ▸ hjlt) hqDen,
              fperm% hmj1⟩
          · rw [hlenQNat] at hjge
            have hjEq : i.toNat = lenQ := Nat.le_antisymm hjle hjge
            rw [hjEq, List.take_of_length_le (Nat.le_of_eq hqWsL)] at hqDen
            -- Main pseudo-division loop: (i, steps, k) with k = lenQ .. 0
            fwhile_vars (μ := fun _ _ k => k.toNat)
              (inv := fun i steps k ml =>
                DivremMainInv pool w qbuf b st csA csB B allocB csA.length lenQ dB Rbg k steps ml)
            · rintro ⟨stl, wH, qH, wZ, qZ, hwfL, hExt0L, hkle, hstK, hwHL, hqHL, hwZL, hqZL,
                hwDenL, hqDenL, hInvL, hwDegL, hqLowL, hml⟩
              fbranch hkPos hkZero
              · have hkGt0 : 0 < k.toNat := hkPos
                let k' := k - 1#64
                have hk'N : k'.toNat = k.toNat - 1 := qp_bv_pred_toNat hkGt0
                have hk'LtQ : k'.toNat < lenQ := hk'N.symm ▸ qd_sub1_lt hkGt0 hkle
                have hk'bLeA : k'.toNat + csB.length ≤ csA.length :=
                  qd_k_add_b_le hlbPos hgeAB hlenQDef hk'LtQ
                have hidxA : k'.toNat + csB.length - 1 < csA.length :=
                  qd_sub1_lt (Nat.le_trans hlbPos (Nat.le_add_left _ _)) hk'bLeA
                have hidxN : (k' + BitVec.ofNat 64 csB.length - 1).toNat =
                    k'.toNat + csB.length - 1 := qd_bv_add_sub1 hlbPos hk'bLeA hltAL
                have hidxLt : (k' + BitVec.ofNat 64 csB.length - 1).toNat < wH.length :=
                  hidxN.symm ▸ hwHL.symm ▸ hidxA
                let cH := wH[(k' + BitVec.ofNat 64 csB.length - 1).toNat]'hidxLt
                have hcDen : BigInt.Denotes stl cH (wZ.getD (k'.toNat + csB.length - 1) 0) := by
                  dsimp only [cH]; rw [list_getD_lt (hwZL.symm ▸ hidxA)]
                  have h1 := BigIntListDenotes.getElem hwDenL (k'.toNat + csB.length - 1)
                    (hwHL.symm ▸ hidxA) (hwZL.symm ▸ hidxA)
                  have h2 : wH[(k' + BitVec.ofNat 64 csB.length - 1).toNat]'hidxLt =
                      wH[k'.toNat + csB.length - 1]'(hwHL.symm ▸ hidxA) := by congr 1
                  rw [h2]; exact h1
                fsteps_straight; refine wp_ld (qp_array64_load_idx hidxLt (fperm% hml)) ?_
                refine wp_join_state (ts := [i64, i64])
                  (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
                  (fun p mN => DivremMainInv pool w qbuf b st csA csB B allocB csA.length lenQ
                    dB Rbg k' p.2 mN)
                  (fun _ p mN hInvN => by
                    fsteps_straight
                    exact hBack p.1 p.2 k' mN (hk'N.symm ▸ Nat.sub_lt hkGt0 Nat.zero_lt_one) hInvN)
                  (fun Jstep hJstep => ?_)
                fsteps_straight; fbranch hc0 hcNz
                · have hcZ0 : wZ.getD (k'.toNat + csB.length - 1) 0 = 0 :=
                    (BigInt.Denotes.eq_one_iff hcDen).mp hc0
                  obtain ⟨hstQ, hml1⟩ := qp_array64_store_idx (i := k') (v := 1#64)
                    (hqHL.symm ▸ hk'LtQ) (fperm% hml : (array64 qbuf qH ⋆ _) ml)
                  obtain ⟨_, hInv1, hwDeg1, hqLow1⟩ := qp_divrem_c0_inv (k := k'.toNat)
                    (hqZL.symm ▸ hk'LtQ) hlbPos hcZ0 hInvL
                    (by simpa [hk'N, Nat.sub_add_cancel hkGt0] using hwDegL)
                    (by simpa [hk'N, Nat.sub_add_cancel hkGt0] using hqLowL)
                  fsteps_straight; refine wp_st_imm hstQ ?_; fsteps_straight
                  exact hJstep (i, steps) _ ⟨stl, wH, qH.set k'.toNat 1#64, wZ,
                    qZ.set k'.toNat 0, hwfL, hExt0L, Nat.le_of_lt hk'LtQ,
                    by dsimp only
                       exact Nat.le_trans (Nat.add_le_add_left (hk'N ▸ Nat.sub_le _ 1) _) hstK,
                    hwHL, by simp [hqHL], hwZL, by simp [hqZL], hwDenL, qp_divrem_set_denotes
                      (PoolState.Extends.refl stl) hqDenL (BigInt.Denotes.zero stl)
                      (hqHL.trans hqZL.symm), hInv1, hwDeg1, hqLow1, fperm% hml1⟩
                · -- c ≠ BI_ZERO: single call to divrem_cnz_step_wp
                  fsteps_straight
                  exact divrem_cnz_step_wp hMul hSub (k' := k') (steps := steps) (ml := ml)
                    hwfL hExt0L hdb hnB hzB hgB hPB hlbPos hgeAB hlenQDef hltAL hk'LtQ
                    (by rwa [hk'N, Nat.sub_add_cancel hkGt0])
                    hwHL hqHL hwZL hqZL hwDenL hqDenL hlbDen hcDen hInvL
                    (by simpa [hk'N, Nat.sub_add_cancel hkGt0] using hwDegL)
                    (by simpa [hk'N, Nat.sub_add_cancel hkGt0] using hqLowL) hml hFailBg hJstep
              · -- Main loop exit (k == 0): pow_bi + bi_mul + commit q + commit r + final kept check
                have hk0N : k.toNat = 0 := Nat.le_zero.mp hkZero
                rw [hk0N, Nat.zero_add] at hwDegL
                refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
                refine ⟨stl, csB.getD (csB.length - 1) 0, _, hwfL,
                  BigInt.Denotes.mono hExt0L hlbDen, fperm% hml, ?_⟩
                dsimp only; intro lbpH stP mP hwfP hExtLP hlbpRes hmP
                have hExt0P := PoolState.Extends.trans hExt0L hExtLP
                fbranch hlbpOom hlbpOk
                · obtain ⟨hstT, hret⟩ :=
                    hFailBg (mF := mP) hwfP hExt0P hwHL hqHL (fperm% hmP)
                  exact wp_ret_store_off hstT hret
                have hlbpDen := hlbpRes.resolve_left hlbpOk
                refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                refine ⟨stP, polyIntPow (csB.getD (csB.length - 1) 0) steps.toNat, (da : Int), _,
                  hwfP, hlbpDen, BigInt.Denotes.mono hExt0P hddA, fperm% hmP, ?_⟩
                dsimp only; intro sdH stS mS hwfS hExtPS hsdRes hmS
                have hExt0S := PoolState.Extends.trans hExt0P hExtPS
                have hExtLS := PoolState.Extends.trans hExtLP hExtPS
                fbranch hsdOom hsdOk
                · obtain ⟨hstT, hret⟩ :=
                    hFailBg (mF := mS) hwfS hExt0S hwHL hqHL (fperm% hmS)
                  exact wp_ret_store_off hstT hret
                have hsdDen := hsdRes.resolve_left hsdOk
                let scaleDen : Int :=
                  polyIntPow (csB.getD (csB.length - 1) 0) steps.toNat * (da : Int)
                let Qp := qPolyNormalise ((qZ.map (· * (db : Int))).map fun c : Int =>
                  (c : Rat) / (scaleDen : Rat))
                let Rp := qPolyNormalise (wZ.map fun c : Int => (c : Rat) / (scaleDen : Rat))
                have hdivMath := qPolyDivrem_of_scaled hda hdb hnA hnB hcsBNe hInvL hwDegL
                rw [← hPA, ← hPB] at hdivMath
                have hsdNz : scaleDen ≠ 0 := hdivMath.1
                have hdivSpec : qPolyDivremSpec Qp Rp A B := hdivMath.2
                have hmSFlat : (BiPool.At pool stS ⋆
                    FlintArenaAt arena (ar.clearRetired.bump (8 * csA.length + 8 * lenQ)) ⋆
                    MemDom ar.retired ⋆ array64 w wH ⋆ array64 qbuf qH ⋆ cell64 ctx pool ⋆
                    cell64 (ctx + 8#64) arena ⋆ FmpqPolyOptSlotCap q allocQ dQ ⋆
                    FmpqPolyOptSlotCap r allocR dR ⋆ WithDom (FmpqPolyAtCap st a A allocA) dA ⋆
                    WithDom (FmpqPolyAtCap st b B allocB) dB ⋆ R) mS := by
                  rw [hRbg] at hmS; fperm hmS
                have hNeedEq : (if A.length < B.length then 0 else A.length - B.length + 1) = lenQ ∧
                    (if A.length < B.length then A.length else B.length - 1) = csB.length - 1 := by
                  have hnot : ¬ A.length < B.length := by
                    rw [hPlA, hPlB]; exact Nat.not_lt.mpr hgeAB
                  simp only [hnot, ↓reduceIte]
                  exact ⟨by rw [hPlA, hPlB, hlenQDef], by rw [hPlB]⟩
                exact divrem_post_loop_wp hZero hMul hCan (mS := mS) hwfS hExt0S harWf har2Wf
                  hwEq hqEq hleBoth hlbPos hgeAB hlenQDef hltAL hsdNz hwHL hqHL hwZL hqZL
                  (BigIntListDenotes.mono hExtLS hwDenL) (BigIntListDenotes.mono hExtLS hqDenL)
                  hwDegL (BigInt.Denotes.mono hExt0S hddB) hsdDen hdivSpec hNeedEq hmSFlat hQ
            · obtain ⟨hInv0, hwDeg0, hqLow0⟩ := qp_divrem_init_inv hcsBNe hgeAB hlenQDef
              fsteps_straight; exact hJ i 0#64 (BitVec.ofNat 64 lenQ) mj ⟨st, wWs, qWs, csA,
                List.replicate lenQ 0, hwf, PoolState.Extends.refl st,
                by rw [hlenQNat]; exact Nat.le_refl _, by rw [hlenQNat]; simp, hwWsL, hqWsL, rfl,
                List.length_replicate, hwDen, hqDen, hInv0, by rw [hlenQNat]; exact hwDeg0,
                by rw [hlenQNat]; exact hqLow0, hmj⟩
        · fsteps_straight; exact hJ 0#64 mi ⟨qInit, Nat.zero_le _, hqInitL,
            by simp [BigIntListDenotes], hmi⟩
    · fsteps_straight; refine hJ 0#64 m2 ⟨wInit, Nat.zero_le _, hwInitL,
        by simp [BigIntListDenotes], ?_⟩
      rw [hRbg]; fperm hm2WQ

/-- `fmpq_poly_divrem`: non-null `Spec/Poly.lean`-shape corollary (`q ≠ 0 ∧ r ≠ 0`). -/
theorem fmpq_poly_divrem_nonnull_wp (Γ : Env)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hSub : Γ.Has "bi_sub" biSubOomSpec)
    (hPow : Γ.Has "fmpq_poly_pow_bi" fmpqPolyPowBiSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec) :
    ∀ (ctx q r a b : BitVec 64) m Q X, q ≠ 0#64 → r ≠ 0#64 →
      fmpqPolyDivremSpec (ctx, q, r, a, b, ()) m Q X →
      Func.wp Γ fmpq_poly_divrem.body (ctx, q, r, a, b, ()) m Q X := by
  intro ctx q r a b m Q X hqNe hrNe ⟨st, ar, A, B, dQ, dR, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ := qp_ctxAt_to_ptrs (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocQ, hm1⟩ := qp_slot_withDom_to_cap (fperm% hctx : (WithDom (FmpqPolySlot q) dQ ⋆ _) m)
  obtain ⟨allocR, hm2⟩ := qp_slot_withDom_to_cap (fperm% hm1 : (WithDom (FmpqPolySlot r) dR ⋆ _) m)
  obtain ⟨allocA, dA, hm3⟩ := qp_at_to_withDom_atCap (fperm% hm2 : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨allocB, dB, hm4⟩ := qp_at_to_withDom_atCap (fperm% hm3 : (FmpqPolyAt st b B ⋆ _) m)
  rw [← qp_divrem_opt_slot_some hqNe, ← qp_divrem_opt_slot_some hrNe] at hm4
  refine fmpq_poly_divrem_cap_wp Γ hSet hZero hAlloc hMul hSub hPow hCan
    (ctx, q, r, a, b, ()) m Q X ⟨pool, arena, st, ar, A, B, allocQ, allocR, allocA, allocB,
      dQ, dR, dA, dB, R, hwf, harWf, fperm% hm4, ?_⟩
  dsimp only; intro rc st' ar' allocQ' allocR' dQ' dR' m' hrc hwf' hExt har' hExtAr hCons _
  have hCons' : ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) :=
    ArenaState.Conserves.congr (fun k => by rw [qd_optDom_ne hqNe, qd_optDom_ne hrNe])
      (fun k => by rw [qd_optDom_ne hqNe, qd_optDom_ne hrNe]) hCons
  constructor
  · intro _ Qp Rp hdiv hm'
    rw [qp_divrem_opt_at_some hqNe, qp_divrem_opt_at_some hrNe] at hm'
    have h1 := qp_divrem_unlift_ab (a := a) (b := b)
      (P := WithDom (FmpqPolyAtCap st' q Qp allocQ') dQ' ⋆
        WithDom (FmpqPolyAtCap st' r Rp allocR') dR')
      (fperm% hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        (WithDom (FmpqPolyAtCap st' q Qp allocQ') dQ' ⋆
         WithDom (FmpqPolyAtCap st' r Rp allocR') dR') ⋆
        WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m')
    have h2 := qp_withDom_atCap_to_withDom_at
      (fperm% h1 : (WithDom (FmpqPolyAtCap st' q Qp allocQ') dQ' ⋆ _) m')
    have h3 := qp_withDom_atCap_to_withDom_at
      (fperm% h2 : (WithDom (FmpqPolyAtCap st' r Rp allocR') dR' ⋆ _) m')
    exact (hQ 1#64 st' ar' dQ' dR' m' (Or.inr rfl) hwf' hExt har' hExtAr hCons').1 rfl Qp Rp hdiv
      (fperm% h3)
  · intro _ hm'
    rw [qp_divrem_opt_slot_some hqNe, qp_divrem_opt_slot_some hrNe] at hm'
    have h1 := qp_divrem_unlift_ab (a := a) (b := b)
      (P := WithDom (FmpqPolySlotCap q allocQ') dQ' ⋆ WithDom (FmpqPolySlotCap r allocR') dR')
      (fperm% hm' : (FlintPolyCtxPtrs ctx pool arena st' ar' ⋆
        (WithDom (FmpqPolySlotCap q allocQ') dQ' ⋆ WithDom (FmpqPolySlotCap r allocR') dR') ⋆
        WithDom (FmpqPolyAtCap st' a A allocA) dA ⋆
        WithDom (FmpqPolyAtCap st' b B allocB) dB ⋆ R) m')
    have h2 := qp_withDom_slotCap_to_withDom_slot
      (fperm% h1 : (WithDom (FmpqPolySlotCap q allocQ') dQ' ⋆ _) m')
    have h3 := qp_withDom_slotCap_to_withDom_slot
      (fperm% h2 : (WithDom (FmpqPolySlotCap r allocR') dR' ⋆ _) m')
    exact (hQ 0#64 st' ar' dQ' dR' m' (Or.inl rfl) hwf' hExt har' hExtAr hCons').2 rfl (fperm% h3)

/-- `fmpq_poly_rem(ctx, r, a, b) -> {0, 1}` (capacity-and-`ctx`-pointer-preserving mode). -/
theorem fmpq_poly_rem_cap_wp (Γ : Env)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec) :
    ∀ xs m Q X, fmpqPolyRemCapSpec xs m Q X → Func.wp Γ fmpq_poly_rem.body xs m Q X := by
  rintro ⟨ctx, r, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocR, allocA, allocB, dR, dA, dB, R, hwf, harWf, hrNe, hm, hQ⟩
  dsimp only [Func.wp, fmpq_poly_rem, fmpq_poly_rem_body]
  fguard_split hr0 => exact absurd hr0 hrNe
  refine wp_call_spec hDivrem ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, ar, A, B, 0, allocR, allocA, allocB, fun _ => False, dR, dA, dB, R,
    hwf, harWf, ?_, ?_⟩
  · unfold FmpqPolyOptSlotCap; simp only [show (0 : BitVec 64) = 0#64 from rfl, hrNe, ↓reduceIte]
    fperm hm
  · dsimp only; intro rc st' ar' _ allocR' _ dR' m' hrc hwf' hExt har' hExtAr hCons hNoR
    have hCons' : ar.Conserves ar' dR dR' :=
      ArenaState.Conserves.congr (fun k => by rw [qd_optDom_zero, qd_optDom_ne hrNe, false_or])
        (fun k => by rw [qd_optDom_zero, qd_optDom_ne hrNe, false_or]) hCons
    have hNoR' : (if A.length < B.length then A.length else B.length - 1) ≤ allocR →
        ar' = ar ∧ dR' = dR ∧ allocR' = allocR := fun h =>
      let ⟨h1, _, h3, _, h5⟩ := hNoR (Or.inl rfl) (Or.inr h); ⟨h1, h3, h5⟩
    constructor
    · intro _ Qp Rp hdiv hm'
      simp only [FmpqPolyOptAtCap, show (0 : BitVec 64) = 0#64 from rfl, hrNe, ↓reduceIte] at hm'
      exact (hQ 1#64 st' ar' allocR' dR' m' (Or.inr rfl) hwf' hExt har' hExtAr hCons' hNoR').1
        rfl Rp ⟨Qp, hdiv⟩ (fperm% hm')
    · intro _ hm'
      simp only [FmpqPolyOptSlotCap, show (0 : BitVec 64) = 0#64 from rfl, hrNe, ↓reduceIte] at hm'
      exact (hQ 0#64 st' ar' allocR' dR' m' (Or.inl rfl) hwf' hExt har' hExtAr hCons' hNoR').2
        rfl (fperm% hm')

/-- `fmpq_poly_rem`: non-null `Spec/Poly.lean`-shape corollary (`r ≠ 0`). -/
theorem fmpq_poly_rem_nonnull_wp (Γ : Env)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec) :
    ∀ (ctx r a b : BitVec 64) m Q X, r ≠ 0#64 →
      fmpqPolyRemSpec (ctx, r, a, b, ()) m Q X →
      Func.wp Γ fmpq_poly_rem.body (ctx, r, a, b, ()) m Q X := by
  intro ctx r a b m Q X hrNe ⟨st, ar, A, B, dR, R, hwf, harWf, hm, hQ⟩
  obtain ⟨pool, arena, hctx⟩ := qp_ctxAt_to_ptrs (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨allocR, hm1⟩ := qp_slot_withDom_to_cap (fperm% hctx : (WithDom (FmpqPolySlot r) dR ⋆ _) m)
  obtain ⟨allocA, dA, hm2⟩ := qp_at_to_withDom_atCap (fperm% hm1 : (FmpqPolyAt st a A ⋆ _) m)
  obtain ⟨allocB, dB, hm3⟩ := qp_at_to_withDom_atCap (fperm% hm2 : (FmpqPolyAt st b B ⋆ _) m)
  refine fmpq_poly_rem_cap_wp Γ hDivrem (ctx, r, a, b, ()) m Q X
    ⟨pool, arena, st, ar, A, B, allocR, allocA, allocB, dR, dA, dB, R,
     hwf, harWf, hrNe, fperm% hm3, ?_⟩
  dsimp only; intro rc st' ar' allocR' dR' m' hrc hwf' hExt har' hExtAr hCons _
  constructor
  · intro _ Rp hrem hm'
    have h1 := qp_divrem_unlift_ab (a := a) (b := b)
      (P := WithDom (FmpqPolyAtCap st' r Rp allocR') dR') hm'
    have h2 := qp_withDom_atCap_to_withDom_at
      (fperm% h1 : (WithDom (FmpqPolyAtCap st' r Rp allocR') dR' ⋆ _) m')
    exact (hQ 1#64 st' ar' dR' m' (Or.inr rfl) hwf' hExt har' hExtAr hCons).1 rfl Rp hrem
      (fperm% h2)
  · intro _ hm'
    have h1 := qp_divrem_unlift_ab (a := a) (b := b)
      (P := WithDom (FmpqPolySlotCap r allocR') dR') hm'
    have h2 := qp_withDom_slotCap_to_withDom_slot
      (fperm% h1 : (WithDom (FmpqPolySlotCap r allocR') dR' ⋆ _) m')
    exact (hQ 0#64 st' ar' dR' m' (Or.inl rfl) hwf' hExt har' hExtAr hCons).2 rfl (fperm% h2)

end

end LeanQbe.T.Examples.Flint.Proofs
