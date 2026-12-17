/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyBase
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyAddSub
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import LeanQbe.T.Examples.Flint.Proofs.CaMath
import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Calcium Dependency Bridges for `fmpz_mpoly` Arithmetic (`Proofs/CaDepsBridgeMpolyMulDiv.lean`)

Discharges the binary `Reads`-mode `fmpz_mpoly_*` contracts (`<= std3`, `0` `sorry`,
`set_option framecalc.check true`):
* `fmpz_mpoly_addsub_reads_wp`, `fmpz_mpoly_add_ca_wp`, `fmpz_mpoly_sub_ca_wp`
* `fmpz_mpoly_mul_reads_wp`, `fmpz_mpoly_mul_ca_wp`
* `fmpz_mpoly_divexact_reads_wp`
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
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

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

private theorem wp_st_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v rv : BitVec 64} (h : storeOk m i64 p ∧ Q (rv, ()) (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) (.ret (Arg.imm rv, ()))) m :=
  ⟨h.1, by fsteps_straight; exact h.2⟩

private theorem cmd_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem cmd_bv64_add1 {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 56) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ hx) (Nat.lt_trans (Nat.succ_lt_succ hn)
      (by decide)))]

private theorem cmd_row_le {i m nv : Nat} (h : i < m) : i * nv + nv ≤ m * nv := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right nv h

private theorem cmd_row_ptr {e idx : BitVec 64} {m nv : Nat}
    (hnv : (BitVec.ofNat 64 nv).toNat = nv) (hi : idx.toNat < m) (hb : 4 * (m * nv) < 2 ^ 64) :
    e + idx * BitVec.ofNat 64 nv * 4#64 = e + BitVec.ofNat 64 (4 * (idx.toNat * nv)) := by
  have h4 : 4 * (idx.toNat * nv) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right nv (Nat.le_of_lt hi))) hb
  have h1 : idx.toNat * nv < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) h4
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_mul, hnv, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mul_comm _ 4, Nat.mod_eq_of_lt h4]

private theorem cmd_sub_dec {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)

private theorem cmd_mul_out_lt {i j out la lb cap : Nat} (h1 : out ≤ i * lb + j)
    (hi : i < la) (hj : j < lb) (hcap : la * lb ≤ cap) : out < cap :=
  Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (cmd_row_le hi)) hcap)

private theorem cmd_add_add_sub_cancel (x y z : Int) : (x + y) + (z - y) = x + z := by grind

public section

/-! ## 4. `fmpz_mpoly_mul` (`26`) `Reads`-Mode WP Proofs -/

private def MulReadsInv (st : PoolState) (A B : FmpzMpoly) (cap i j out : Nat)
    (rawTs : List MpolyTerm) (csL : List (BitVec 64)) (esL : List (BitVec 32)) : Prop :=
  i ≤ A.terms.length ∧ j ≤ B.terms.length ∧
  out ≤ i * B.terms.length + j ∧ rawTs.length = out ∧
  csL.length = cap ∧ esL.length = cap * A.nvars ∧
  (∀ t ∈ rawTs, t.exp.length = A.nvars) ∧ mpolyExpsU32 rawTs ∧
  BigIntListDenotes st (csL.take out) (rawTs.map (·.coeff)) ∧
  esL.take (out * A.nvars) = mpolyEncodeExps rawTs ∧
  (∀ e, mpolyTermsCoeffAt rawTs e =
    mpolyProdCoeffAt (A.terms.take i) B.terms e +
    (if hi : i < A.terms.length then mpolyProdCoeffAt [A.terms[i]'hi] (B.terms.take j) e else 0))

private theorem mulReads_inv_mono {st st' : PoolState} {A B : FmpzMpoly} {cap i j out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hExt : st.Extends st') (h : MulReadsInv st A B cap i j out rawTs csL esL) :
    MulReadsInv st' A B cap i j out rawTs csL esL := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hden, h10, h11⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, BigIntListDenotes.mono hExt hden, h10, h11⟩

private theorem mulReads_inv_init {st : PoolState} {A B : FmpzMpoly} {cap : Nat}
    {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hcs : csL.length = cap) (hes : esL.length = cap * A.nvars) :
    MulReadsInv st A B cap 0 0 0 [] csL esL := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl, hcs, hes,
    (fun _ h => by cases h), (fun _ h => by cases h), by simp [BigIntListDenotes],
    by simp [mpolyEncodeExps], fun e => ?_⟩
  simp [mpolyTermsCoeffAt_nil, mpolyProdCoeffAt_nil_left, mpolyProdCoeffAt_nil_right]

private theorem mulReads_inv_step_zero {st : PoolState} {A B : FmpzMpoly} {cap i j out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hi : i < A.terms.length) (hj : j < B.terms.length)
    (hc0 : (A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff = 0)
    (hInv : MulReadsInv st A B cap i j out rawTs csL esL) :
    MulReadsInv st A B cap i (j + 1) out rawTs csL esL := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hden, h10, hcf⟩
  refine ⟨h1, hj, Nat.le_trans h3 (Nat.le_succ _), h4, h5, h6, h7, h8, hden, h10, fun e => ?_⟩
  have hc := hcf e; simp only [hi, ↓reduceDIte] at hc ⊢
  rw [List.take_succ_eq_append_getElem hj, mpolyProdCoeffAt_append_right]
  have hz : mpolyProdCoeffAt [A.terms[i]'hi] [B.terms[j]'hj] e = 0 := by
    simp [mpolyProdCoeffAt, mpolyTermsCoeffAt, hc0]
  rw [hz, Int.add_zero]; exact hc

private theorem mulReads_inv_step_nz {st : PoolState} {A B : FmpzMpoly} {cap i j out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL esL' : List (BitVec 32)}
    {cH : BitVec 64}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hcapLe : A.terms.length * B.terms.length ≤ cap)
    (hi : i < A.terms.length) (hj : j < B.terms.length)
    (hdc : BigInt.Denotes st cH ((A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff))
    (hu32New : ∀ x ∈ mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp, x < 2 ^ 32)
    (hes'L : esL'.length = cap * A.nvars)
    (hpref' : esL'.take ((out + 1) * A.nvars) =
      mpolyEncodeExps (rawTs ++ [⟨(A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff,
        mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp⟩]))
    (hInv : MulReadsInv st A B cap i j out rawTs csL esL) :
    MulReadsInv st A B cap i (j + 1) (out + 1)
      (rawTs ++ [⟨(A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff,
        mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp⟩])
      (csL.set out cH) esL' := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hden, _, hcf⟩
  let tNew : MpolyTerm := ⟨(A.terms[i]'hi).coeff * (B.terms[j]'hj).coeff,
    mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp⟩
  have hleCap : out < cap := cmd_mul_out_lt h3 hi hj hcapLe
  have hlenNew : tNew.exp.length = A.nvars := by
    have hA := (hcanA.1 _ (List.getElem_mem hi)).2
    have hB := (hcanB.1 _ (List.getElem_mem hj)).2
    rw [mpolyExpAdd_length _ _ (hA.trans (hnvEq.trans hB.symm)), hA]
  refine ⟨h1, hj, Nat.succ_le_succ h3, by simp [h4], by simp [h5], hes'L, ?_, ?_, ?_, hpref',
    fun e => ?_⟩
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact h7 u h
    · simp only [List.mem_singleton] at h; subst h; exact hlenNew
  · intro u hu; rcases List.mem_append.mp hu with h | h
    · exact h8 u h
    · simp only [List.mem_singleton] at h; subst h; exact hu32New
  · rw [List.take_succ_eq_append_getElem (by simp [h5, hleCap]), List.getElem_set_self,
      list_take_set_of_le_a (Nat.le_refl _), List.map_append, List.map_cons, List.map_nil]
    exact BigIntListDenotes.append hden ⟨hdc, trivial⟩
  · have hc := hcf e; simp only [hi, ↓reduceDIte] at hc ⊢
    rw [mpolyTermsCoeffAt_append_singleton_a, hc, List.take_succ_eq_append_getElem hj,
      mpolyProdCoeffAt_append_right]
    have h1term : mpolyProdCoeffAt [A.terms[i]'hi] [B.terms[j]'hj] e =
        if tNew.exp = e then tNew.coeff else 0 := by
      simp [mpolyProdCoeffAt, mpolyTermsCoeffAt, tNew]
    rw [h1term]; dsimp only [tNew]
    by_cases he : mpolyExpAdd (A.terms[i]'hi).exp (B.terms[j]'hj).exp = e
    · simp only [he, ↓reduceIte, Int.add_assoc]
    · simp only [he, ↓reduceIte, Int.add_zero]

private theorem mulReads_inv_next_i {st : PoolState} {A B : FmpzMpoly} {cap i out : Nat}
    {rawTs : List MpolyTerm} {csL : List (BitVec 64)} {esL : List (BitVec 32)}
    (hi : i < A.terms.length)
    (hInv : MulReadsInv st A B cap i B.terms.length out rawTs csL esL) :
    MulReadsInv st A B cap (i + 1) 0 out rawTs csL esL := by
  rcases hInv with ⟨_, _, h3, h4, h5, h6, h7, h8, hden, h10, hcf⟩
  refine ⟨hi, Nat.zero_le _, by rw [Nat.add_zero, Nat.add_mul, Nat.one_mul]; exact h3,
    h4, h5, h6, h7, h8, hden, h10, fun e => ?_⟩
  have hc := hcf e; simp only [hi, ↓reduceDIte, List.take_length] at hc
  rw [List.take_succ_eq_append_getElem hi, mpolyProdCoeffAt_append_left]
  by_cases hi1 : i + 1 < A.terms.length
  · simp only [hi1, ↓reduceDIte, List.take_zero, mpolyProdCoeffAt_nil_right, Int.add_zero]
    exact hc
  · simp only [hi1, ↓reduceDIte, Int.add_zero]; exact hc

private theorem mulReads_canon_eq {A B : FmpzMpoly} {rawTs : List MpolyTerm}
    (hnvEq : A.nvars = B.nvars) (hcanA : mpolyIsCanonical A) (hcanB : mpolyIsCanonical B)
    (hE : ∀ t ∈ rawTs, t.exp.length = A.nvars)
    (hcf : ∀ e, mpolyTermsCoeffAt rawTs e = mpolyProdCoeffAt A.terms B.terms e) :
    mpolyCanon ⟨A.nvars, rawTs⟩ = mpolyMul A B := by
  apply mpolyIsCanonical_ext
    (mpolyCanon_isCanonical (p := ⟨A.nvars, rawTs⟩) hE)
    (mpolyMul_isCanonical (fun t ht => (hcanA.1 t ht).2) (fun t ht => (hcanB.1 t ht).2) hnvEq) rfl
  intro e; rw [mpolyCanon_coeffAt, mpolyCoeffAt_mul]; exact hcf e

private theorem mpolyExpAdd_u32_of_map_a {a b : List (BitVec 32)}
    (hab : a.length = b.length)
    (hfit : ∀ k (hk : k < a.length), (a[k]'hk).toNat + (b[k]'(hab ▸ hk)).toNat < 2 ^ 32) :
    ∀ x ∈ mpolyExpAdd (a.map BitVec.toNat) (b.map BitVec.toNat), x < 2 ^ 32 := by
  induction a generalizing b with
  | nil => intro x hx; cases b <;> simp [mpolyExpAdd] at hx
  | cons a0 ar ih =>
    cases b with
    | nil => simp at hab
    | cons b0 br =>
      simp only [List.map_cons, mpolyExpAdd, List.mem_cons]
      intro x hx; rcases hx with rfl | hrest
      · exact hfit 0 (Nat.zero_lt_succ _)
      · exact ih (by simpa using hab)
          (fun k hk => hfit (k + 1) (Nat.succ_lt_succ hk)) x hrest

private theorem mpoly_reads_expAdd_call {eT eA eB out ia ib : BitVec 64}
    {nv cap : Nat} {esL : List (BitVec 32)} {rawTs : List MpolyTerm}
    {ea eb : MpolyExp} {cNew : Int} {mStatic m : Mem 64} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost}
    (hnvLt : nv < 2 ^ 64) (hout : out.toNat < cap) (hesLen : esL.length = cap * nv)
    (hesBytesLt : 4 * (cap * nv) < 2 ^ 64) (heaLen : ea.length = nv) (hebLen : eb.length = nv)
    (hua : ∀ x ∈ ea, x < 2 ^ 32) (hub : ∀ x ∈ eb, x < 2 ^ 32)
    (hpref : esL.take (out.toNat * nv) = mpolyEncodeExps rawTs)
    (hrowA : Array32Reads mStatic (eA + ia * BitVec.ofNat 64 nv * 4#64) (ea.map (BitVec.ofNat 32)))
    (hrowB : Array32Reads mStatic (eB + ib * BitVec.ofNat 64 nv * 4#64) (eb.map (BitVec.ofNat 32)))
    (hm : (array (t := i32) eT esL ⋆ Eq mStatic ⋆ F) m)
    (hContOk : ∀ (esL' : List (BitVec 32)) (m' : Mem 64),
      esL'.length = cap * nv →
      (∀ x ∈ mpolyExpAdd ea eb, x < 2 ^ 32) →
      esL'.take ((out.toNat + 1) * nv) = mpolyEncodeExps (rawTs ++ [⟨cNew, mpolyExpAdd ea eb⟩]) →
      (array (t := i32) eT esL' ⋆ Eq mStatic ⋆ F) m' → Q (1#64, ()) m')
    (hContFail : ∀ (esL' : List (BitVec 32)) (m' : Mem 64),
      esL'.length = cap * nv →
      (array (t := i32) eT esL' ⋆ Eq mStatic ⋆ F) m' → Q (0#64, ()) m') :
    mpolyExpAddReadsSpec
      (eT + out * BitVec.ofNat 64 nv * 4#64, eA + ia * BitVec.ofNat 64 nv * 4#64,
       eB + ib * BitVec.ofNat 64 nv * 4#64, BitVec.ofNat 64 nv, ()) m Q X := by
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hsum : out.toNat * nv + nv = (out.toNat + 1) * nv := by rw [Nat.add_mul, Nat.one_mul]
  have hleEnd : out.toNat * nv + nv ≤ cap * nv := cmd_row_le hout
  have hle0 : out.toNat * nv ≤ esL.length := hesLen ▸ Nat.le_trans (Nat.le_add_right _ nv) hleEnd
  have hptrT := cmd_row_ptr (e := eT) hnvNat hout hesBytesLt
  have hFoc := array32_slice_focus (a := eT) (xs := esL)
    (off := out.toNat * nv) (len := nv) (hesLen ▸ hleEnd)
  have hmF := hm; rw [hFoc] at hmF
  let Rest : Mem 64 → Prop :=
    array (t := i32) eT (esL.take (out.toNat * nv)) ⋆
    array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * nv + nv)))
      (esL.drop (out.toNat * nv + nv)) ⋆ F
  let rowA := ea.map (BitVec.ofNat 32)
  let rowB := eb.map (BitVec.ofNat 32)
  have hdecA : rowA.map BitVec.toNat = ea := bv32_map_ofNat_toNat hua
  have hdecB : rowB.map BitVec.toNat = eb := bv32_map_ofNat_toNat hub
  have hmPre : (array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * nv)))
      ((esL.drop (out.toNat * nv)).take nv) ⋆
      (fun mR => Array32Reads mR (eA + ia * BitVec.ofNat 64 nv * 4#64) rowA ∧
        Array32Reads mR (eB + ib * BitVec.ofNat 64 nv * 4#64) rowB ∧
        (Eq mStatic ⋆ Rest) mR)) m := by
    have h0 : (array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * nv)))
        ((esL.drop (out.toNat * nv)).take nv) ⋆ (Eq mStatic ⋆ Rest)) m := by
      dsimp only [Rest]; exact fperm% hmF
    exact sep_mono_r (fun mR hmR =>
      ⟨array32Reads_of_sep_right hrowA (fperm% hmR),
       array32Reads_of_sep_right hrowB (fperm% hmR), hmR⟩) h0
  rw [hptrT]
  refine ⟨(esL.drop (out.toNat * nv)).take nv, rowA, rowB, Eq mStatic ⋆ Rest,
    by rw [List.length_take_of_le
         (by rw [List.length_drop, hesLen]; exact Nat.le_sub_of_add_le' hleEnd), hnvNat],
    by simp [rowA, heaLen, hnvNat], by simp [rowB, hebLen, hnvNat], hmPre, ?_⟩
  intro rc ds' m' _ hdsLen
  have hds'Len : ds'.length = nv := by rw [hdsLen, hnvNat]
  let esL' := esL.take (out.toNat * nv) ++ ds' ++ esL.drop (out.toNat * nv + nv)
  have hesL'Len : esL'.length = cap * nv := by
    dsimp only [esL']; rw [List.length_append, List.length_append,
      List.length_take_of_le hle0, List.length_drop, hesLen, hds'Len, Nat.add_sub_of_le hleEnd]
  have hRep := array32_slice_repack (a := eT) (xs := esL) (ys := ds')
    (off := out.toNat * nv) (len := nv) (hesLen ▸ hleEnd) hds'Len
  have hRepack : ∀ m1, (array (t := i32) (eT + BitVec.ofNat 64 (4 * (out.toNat * nv))) ds' ⋆
      (Eq mStatic ⋆ Rest)) m1 → (array (t := i32) eT esL' ⋆ Eq mStatic ⋆ F) m1 := fun m1 hm1 => by
    dsimp only [Rest] at hm1; dsimp only [esL']; rw [← hRep]; exact fperm% hm1
  refine ⟨fun h1 hfit hmap hm' => ?_, fun h0 hm' => ?_⟩
  · subst h1
    have hu32 : ∀ x ∈ mpolyExpAdd ea eb, x < 2 ^ 32 := by
      rw [← hdecA, ← hdecB]
      exact mpolyExpAdd_u32_of_map_a (by simp [rowA, rowB, heaLen, hebLen])
        (fun k hk => hfit k hk (by simp [rowA, rowB, heaLen, hebLen] at hk ⊢; exact hk))
    have hdsEq : ds' = (mpolyExpAdd ea eb).map (BitVec.ofNat 32) := by
      rw [← hdecA, ← hdecB, ← hmap]; apply List.ext_getElem (by simp)
      intro k hk _; simp [BitVec.ofNat_toNat]
    have hpref' : esL'.take ((out.toNat + 1) * nv) =
        mpolyEncodeExps (rawTs ++ [⟨cNew, mpolyExpAdd ea eb⟩]) := by
      dsimp only [esL']
      rw [← hsum,
        List.take_left' (by rw [List.length_append, List.length_take_of_le hle0, hds'Len]),
        hpref, mpolyEncodeExps_append, hdsEq]; simp [mpolyEncodeExps]
    exact hContOk esL' m' hesL'Len hu32 hpref' (hRepack m' hm')
  · subst h0; exact hContFail esL' m' hesL'Len (hRepack m' hm')

/-- Exact `Reads`-mode WP proof for `fmpz_mpoly_mul` (`A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_mul_reads_wp (Γ : Env)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAddReads : Γ.Has "mpoly_exp_add" mpolyExpAddReadsSpec)
    (hSort : Γ.Has "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, fmpzMpolyMulReadsSpec xs m Q X → Func.wp Γ fmpz_mpoly_mul.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, hQ⟩
  obtain ⟨mStatic, mR0, nvRes, alRes, hRaS, hRbS, hR0, hmStat, hUnpackSlot, hUnpackFail,
    hFinishAt⟩ := mpoly_bin_reads_setup hnvALt hm
  obtain ⟨hcanA, hu32A, hlaLt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    hldAi0, hrowA0'⟩ := fmpzMpolyReads_unpack hRaS
  obtain ⟨hcanB, hu32B, hlbLt, cB, eB, hsB, hlenB, hdenB, hldCB0, hldEB0, hldLB0, hldNvB0,
    hldBi0, hrowB0'⟩ := fmpzMpolyReads_unpack hRbS
  have hnvBLt : B.nvars < 2 ^ 64 := hnvEq ▸ hnvALt
  have hrowA0 := hrowA0' hnvALt
  have hrowB0 : ∀ i (hi : i.toNat < B.terms.length),
      Array32Reads mStatic (eB + i * BitVec.ofNat 64 A.nvars * 4#64)
        ((B.terms[i.toNat]'hi).exp.map (BitVec.ofNat 32)) := by
    rw [hnvEq]; exact hrowB0' hnvBLt
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := cmd_bv64_lt56 hlaLt
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := cmd_bv64_lt56 hlbLt
  have hUnpCtx := mpolyCtxPtrs_unpack (m := m) hmStat
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hUnpCtx)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (fperm% hUnpCtx)
  have hldNvB := loadVal_of_sep_eq_right (m := m) hldNvB0 (fperm% hUnpCtx)
  have hldLenA := loadVal_of_sep_eq_right (m := m) hldLA0 (fperm% hUnpCtx)
  have hldLenB := loadVal_of_sep_eq_right (m := m) hldLB0 (fperm% hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_mul, fmpz_mpoly_mul_body]
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldNvB ?_
  have hnvEqBv : BitVec.ofNat 64 A.nvars = BitVec.ofNat 64 B.nvars := by rw [hnvEq]
  fguard
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldLenA ?_
  fsteps_straight; refine wp_ld hldLenB ?_; fsteps_straight
  refine wp_join0_same (A.terms = [] ∨ B.terms = []) (fun _ hZero => ?_) (fun Jz hJz => ?_)
  · simp only [Blocks.get]; fsteps_straight
    have hMulZ : mpolyMul A B = mpolyZero A.nvars := by
      rcases hZero with hA0 | hB0
      · have hAz : A = mpolyZero A.nvars := by cases A; simp at hA0; subst hA0; rfl
        rw [hAz, hnvEq, mpolyZero_mul (fun t ht => (hcanB.1 t ht).2), ← hnvEq]; rfl
      · have hBz : B = mpolyZero A.nvars := by
          cases B; simp at hB0; subst hB0; simp [mpolyZero, hnvEq]
        rw [hBz, mpolyMul_zero (fun t ht => (hcanA.1 t ht).2)]
    have hmSlot0 := hUnpackSlot _ m (fperm% hUnpCtx)
    obtain ⟨hnvRLt, hldNvR, hSameNv, hDiffNv⟩ := fmpzMpolySlotCapNv_zero_reset hwfAr hnvALt
      (fperm% hmSlot0)
    have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
    refine wp_join0 (fun m1 =>
        ∃ (ar1 : ArenaState) (alloc1 : Nat) (dRes1 : BitVec 64 → Prop),
          ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dRes dRes1 ∧
          storeOk m1 i64 (resPtr + 16#64) ∧
          (FlintArenaAt arena ar1 ⋆
           WithDom (FmpzMpolyAtCap st resPtr (mpolyZero A.nvars) alloc1) dRes1 ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0)
            (storeMem m1 i64 (resPtr + 16#64) 0#64))
      (fun _ m1 ⟨ar1, alloc1, dRes1, hwf1, hExt1, hCons1, hstL, hm2⟩ => by
        simp only [Blocks.get]; fsteps_straight
        have hPost := hFinishAt st ar1 (mpolyZero A.nvars) alloc1 dRes1
          (storeMem m1 i64 (resPtr + 16#64) 0#64) hm2
        have hQ1 := (hQ 1#64 st ar1 dRes1 (storeMem m1 i64 (resPtr + 16#64) 0#64) (Or.inr rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩ hCons1).1 rfl
        rw [hMulZ] at hQ1; refine wp_st_imm hstL ?_; fsteps_straight; exact hQ1 hPost)
      (fun J0 hJ0 => ?_)
    fsteps_straight; refine wp_ld hldNvR ?_
    fbranch hnvNe hnvEqR
    · have hneNat : nvRes ≠ A.nvars := fun h => hnvNe (by rw [h])
      obtain ⟨hs0, hs1, hs2, ar1, dRes1, hwf1, hExt1, hCons1, hmZero⟩ := hDiffNv hneNat
      have hz := hmZero st
      fsteps_straight; refine wp_st hs0 ?_; fsteps_straight; refine wp_st_imm hs1 ?_
      fsteps_straight; exact hJ0 _ ⟨ar1, 0, dRes1, hwf1, hExt1, hCons1, hs2, fperm% hz⟩
    · have heqNat : nvRes = A.nvars := by
        have := congrArg BitVec.toNat hnvEqR; rw [hnvRNat, hnvANat] at this; exact this
      obtain ⟨hs2, hmZero⟩ := hSameNv heqNat
      have hz := hmZero st
      fsteps_straight
      exact hJ0 m ⟨ar, alRes, dRes, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dRes, hs2, fperm% hz⟩
  · fbranch hla0 hlaNz
    · fsteps_straight
      exact hJz (Or.inl (List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hla0; rw [hlaNat] at this; exact this)))
    · fbranch hlb0 hlbNz
      · fsteps_straight
        exact hJz (Or.inr (List.eq_nil_of_length_eq_zero (by
          have := congrArg BitVec.toNat hlb0; rw [hlbNat] at this; exact this)))
      · fsteps_straight; fbranch hovf hnoOvf
        · fsteps_straight
          exact (hQ 0#64 st ar dRes m (Or.inl rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩
            (ArenaState.Conserves.refl ar dRes)).2 rfl (hUnpackFail _ m hmStat)
        · have hprodLe : A.terms.length * B.terms.length ≤ 0x0FFFFFFF := by
            have h1 : A.terms.length ≤ 0x0FFFFFFF / B.terms.length := by
              rw [BitVec.toNat_udiv, hlaNat, hlbNat] at hnoOvf; simpa using hnoOvf
            exact Nat.le_trans (Nat.mul_le_mul_right B.terms.length h1)
              (Nat.div_mul_le_self 0x0FFFFFFF B.terms.length)
          have hprodNat : (BitVec.ofNat 64 A.terms.length * BitVec.ofNat 64 B.terms.length).toNat =
              A.terms.length * B.terms.length := by
            rw [BitVec.toNat_mul, hlaNat, hlbNat,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hprodLe (by decide))]
          have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
            loadVal_cell64 (fperm% [FlintArenaAt] hUnpCtx)
          have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar) (fperm% hUnpCtx)
          fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight; refine wp_ld hldPool ?_
          fsteps_straight; refine wp_ld hldTop ?_
          fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
          refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired hwfAr, fperm% hmFrm, ?_⟩
          dsimp only; intro tmp arF dTmp csT0 esT0 m1 hwfF hExtF
          refine ⟨fun htmp0 hCons0 hm1 => ?_, fun htmpNz hcapLe hesT0Len hConsF hm1 => ?_⟩
          · subst htmp0; fguard; fsteps_straight
            exact wp_st_ret (mpoly_reads_alloc_fail (m1 := m1) hwfF hExtF hCons0 hUnpackFail
              (fperm% hm1)
              ((hQ 0#64 st ar dRes _ (Or.inl rfl)
                ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩
                (ArenaState.Conserves.refl ar dRes)).2 rfl))
          · fguard; fsteps_straight
            rw [hprodNat] at hcapLe; rw [hnvANat] at hesT0Len hm1
            obtain ⟨cT, eT, _, hcsT0Lt, _, _, hesT0BytesLt, hDT, hflatT⟩ :=
              fmpzMpolyBufAt_withDom_unpack (fperm% hm1)
            let cap := csT0.length
            have hcsT0Len : csT0.length = cap := rfl
            have hDT' : ∀ k, dTmp k ↔ inRange tmp 40 k ∨ inRange cT (8 * cap) k ∨
                inRange eT (4 * (cap * A.nvars)) k := by
              intro k; rw [hDT k, hcsT0Len, hesT0Len]
            have hesT0BytesLt' : 4 * (cap * A.nvars) < 2 ^ 64 := by
              rw [← hcsT0Len, ← hesT0Len]; exact hesT0BytesLt
            have hFailOom : ∀ (stl : PoolState) (csL : List (BitVec 64)) (esL : List (BitVec 32))
                (ml : Mem 64), stl.Wf → st.Extends stl → csL.length = cap →
                esL.length = cap * A.nvars →
                (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
                 FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml →
                storeOk ml i64 (arena + 8#64) ∧
                Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
              fun stl csL esL ml hwfL hExtL hcsLL hesLL hml =>
                mpoly_reads_tmp_oom hwfF hExtF hConsF hnvALt hcsT0Lt hDT' hcsLL hesLL
                  hUnpackFail hml
                  ((hQ 0#64 stl ar dRes _ (Or.inl rfl)
                    ⟨hwfL, hExtL, hwfAr, ArenaState.Extends.refl ar⟩
                    (ArenaState.Conserves.refl ar dRes)).2 rfl)
            let mulLoopInv := fun (i j out : BitVec 64) (ml : Mem 64) =>
              ∃ (stl : PoolState) (rawTs : List MpolyTerm)
                (csL : List (BitVec 64)) (esL : List (BitVec 32)),
                stl.Wf ∧ st.Extends stl ∧
                MulReadsInv stl A B cap i.toNat j.toNat out.toNat rawTs csL esL ∧
                (BiPool.At pool stl ⋆ array64 cT csL ⋆ array (t := i32) eT esL ⋆
                 FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆ cell64 (tmp + 16#64) 0#64 ⋆
                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆ Eq mStatic) ml
            fwhile_vars (μ := fun _ i => A.terms.length - i.toNat)
              (inv := fun out i ml => mulLoopInv i 0#64 out ml)
            · rintro ⟨stl, rawTs, csL, esL, hwfL, hExtL, hInv, hml⟩
              have hBackOuter := hBack
              fbranch hiLt hiGe
              · rw [hlaNat] at hiLt
                have hi' : (i + 1#64).toNat = i.toNat + 1 := cmd_bv64_add1 hiLt hlaLt
                fwhile_vars (μ := fun _ j => B.terms.length - j.toNat)
                  (inv := fun out2 j ml2 => mulLoopInv i j out2 ml2)
                · rintro ⟨stl2, rawTs2, csL2, esL2, hwf2, hExt2, hInv2, hml2⟩
                  fbranch hjLt hjGe
                  · rw [hlbNat] at hjLt
                    have hj' : (j + 1#64).toNat = j.toNat + 1 := cmd_bv64_add1 hjLt hlbLt
                    have houtLtCap : out2.toNat < cap :=
                      cmd_mul_out_lt hInv2.2.2.1 hiLt hjLt hcapLe
                    have hout' : (out2 + 1#64).toNat = out2.toNat + 1 :=
                      cmd_bv64_add1 houtLtCap hcsT0Lt
                    have hiA : i.toNat < hsA.length := hlenA.symm ▸ hiLt
                    have hjB : j.toNat < hsB.length := hlenB.symm ▸ hjLt
                    have hldCA2 := loadVal_of_sep_eq_right (m := ml2) hldCA0 (fperm% hml2)
                    have hldAi2 := loadVal_of_sep_eq_right (m := ml2) (hldAi0 i hiLt) (fperm% hml2)
                    have hldCB2 := loadVal_of_sep_eq_right (m := ml2) hldCB0 (fperm% hml2)
                    have hldBi2 := loadVal_of_sep_eq_right (m := ml2) (hldBi0 j hjLt) (fperm% hml2)
                    have hdAi2 : BigInt.Denotes stl2 (hsA[i.toNat]'hiA)
                        (A.terms[i.toNat]'hiLt).coeff := by
                      have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExt2 hdenA)
                        i.toNat hiA (by simp [hiLt])
                      simpa [List.getElem_map] using h
                    have hdBi2 : BigInt.Denotes stl2 (hsB[j.toNat]'hjB)
                        (B.terms[j.toNat]'hjLt).coeff := by
                      have h := BigIntListDenotes.getElem (BigIntListDenotes.mono hExt2 hdenB)
                        j.toNat hjB (by simp [hjLt])
                      simpa [List.getElem_map] using h
                    refine ⟨cA, hldCA2, hsA[i.toNat]'hiA, hldAi2,
                      cB, hldCB2, hsB[j.toNat]'hjB, hldBi2, ?_⟩
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stl2, (A.terms[i.toNat]'hiLt).coeff, (B.terms[j.toNat]'hjLt).coeff, _,
                      hwf2, hdAi2, hdBi2, fperm% hml2, ?_⟩
                    dsimp only; intro cH stl3 ml3 hwf3 hExt23 hcRes hml3
                    have hExt03 := PoolState.Extends.trans hExt2 hExt23
                    fbranch hc0 hcNz
                    · fsteps_straight
                      exact wp_st_ret (hFailOom stl3 csL2 esL2 ml3 hwf3 hExt03
                        hInv2.2.2.2.2.1 hInv2.2.2.2.2.2.1 (fperm% hml3))
                    · have hdc : BigInt.Denotes stl3 cH
                          ((A.terms[i.toNat]'hiLt).coeff * (B.terms[j.toNat]'hjLt).coeff) :=
                        hcRes.elim (fun h => absurd h hcNz) id
                      fjoin_vars (inv := fun out3 ml4 => mulLoopInv i (j + 1#64) out3 ml4)
                      · intro hInvNext; fsteps_straight
                        exact hBack out3 (j + 1#64) ml4 (by rw [hj']; exact cmd_sub_dec hjLt)
                          hInvNext
                      · fbranch hcNe1 hcEq1
                        · have hldCT : loadVal ml3 i64 tmp = some cT :=
                            loadVal_cell64 (fperm% hml3)
                          obtain ⟨hstC, hml3a⟩ := array64_store_idx_mp (i := out2) (v := cH)
                            (hInv2.2.2.2.2.1.symm ▸ houtLtCap) (fperm% hml3)
                          let tNew : MpolyTerm :=
                            ⟨(A.terms[i.toNat]'hiLt).coeff * (B.terms[j.toNat]'hjLt).coeff,
                             mpolyExpAdd (A.terms[i.toNat]'hiLt).exp (B.terms[j.toNat]'hjLt).exp⟩
                          let m3a := storeMem ml3 i64 (cT + out2 * 8#64) cH
                          refine ⟨cT, hldCT, hstC, ?_⟩
                          refine wp_join0 (fun ml3b =>
                              ∃ esL3 : List (BitVec 32),
                                esL3.length = cap * A.nvars ∧
                                (∀ x ∈ tNew.exp, x < 2 ^ 32) ∧
                                esL3.take ((out2.toNat + 1) * A.nvars) =
                                  mpolyEncodeExps (rawTs2 ++ [tNew]) ∧
                                (BiPool.At pool stl3 ⋆ array64 cT (csL2.set out2.toNat cH) ⋆
                                 array (t := i32) eT esL3 ⋆ FlintArenaAt arena arF ⋆
                                 MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                                 cell64 tmp cT ⋆ cell64 (tmp + 8#64) eT ⋆
                                 cell64 (tmp + 16#64) 0#64 ⋆
                                 cell64 (tmp + 24#64) (BitVec.ofNat 64 cap) ⋆
                                 cell64 (tmp + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                                 Eq mStatic) ml3b)
                            (fun _ ml3b ⟨esL3, hesL3L, hu32New, hpref3, hml3b⟩ => by
                              simp only [Blocks.get]; fsteps_straight
                              have hStep := mulReads_inv_step_nz hnvEq hcanA hcanB hcapLe hiLt hjLt
                                hdc hu32New hesL3L hpref3 (mulReads_inv_mono hExt23 hInv2)
                              exact hJ (out2 + 1#64) ml3b ⟨stl3, _, _, esL3, hwf3, hExt03,
                                by rw [hj', hout']; exact hStep, hml3b⟩)
                            (fun J1 hJ1 => ?_)
                          fbranch hnvPos hnvZero
                          · have hldET : loadVal m3a i64 (tmp + 8#64) = some eT :=
                              loadVal_cell64 (by dsimp only [m3a]; exact fperm% hml3a)
                            have hldEA3 := loadVal_of_sep_eq_right (m := m3a) hldEA0
                              (by dsimp only [m3a]; exact fperm% hml3a)
                            have hldEB3 := loadVal_of_sep_eq_right (m := m3a) hldEB0
                              (by dsimp only [m3a]; exact fperm% hml3a)
                            fsteps_straight; refine wp_ld hldET ?_
                            fsteps_straight; refine wp_ld hldEA3 ?_
                            fsteps_straight; refine wp_ld hldEB3 ?_
                            fsteps_straight; refine wp_call_spec hExpAddReads ?_
                            dsimp only [vals, Arg.val, lift2]
                            exact mpoly_reads_expAdd_call (m := m3a)
                              (cNew := (A.terms[i.toNat]'hiLt).coeff *
                                (B.terms[j.toNat]'hjLt).coeff)
                              hnvALt houtLtCap hInv2.2.2.2.2.2.1 hesT0BytesLt'
                              (hcanA.1 _ (List.getElem_mem hiLt)).2
                              ((hcanB.1 _ (List.getElem_mem hjLt)).2.trans hnvEq.symm)
                              (hu32A _ (List.getElem_mem hiLt)) (hu32B _ (List.getElem_mem hjLt))
                              hInv2.2.2.2.2.2.2.2.2.2.1 (hrowA0 i hiLt) (hrowB0 j hjLt)
                              (by dsimp only [m3a]; exact fperm% hml3a)
                              (fun esL3 ml3b hl' hu' hp' hml3b => by
                                fguard; fsteps_straight
                                exact hJ1 ml3b ⟨esL3, hl', hu', hp', fperm% hml3b⟩)
                              (fun esT' ml3b hesT'L hml3b => by
                                fguard; fsteps_straight
                                exact wp_st_ret (hFailOom stl3 (csL2.set out2.toNat cH) esT' ml3b
                                  hwf3 hExt03 (by simp [hInv2.2.2.2.2.1]) hesT'L (fperm% hml3b)))
                          · have hnv0 : A.nvars = 0 := by
                              have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZero
                              rw [hnvANat] at this; exact this
                            have htExp0 : tNew.exp = [] := by
                              have hA0 : (A.terms[i.toNat]'hiLt).exp = [] :=
                                List.eq_nil_of_length_eq_zero
                                  ((hcanA.1 _ (List.getElem_mem hiLt)).2.trans hnv0)
                              have hB0 : (B.terms[j.toNat]'hjLt).exp = [] :=
                                List.eq_nil_of_length_eq_zero
                                  (((hcanB.1 _ (List.getElem_mem hjLt)).2.trans hnvEq.symm).trans
                                    hnv0)
                              simp [tNew, hA0, hB0, mpolyExpAdd]
                            have hp0 : esL2.take ((out2.toNat + 1) * A.nvars) =
                                mpolyEncodeExps (rawTs2 ++ [tNew]) := by
                              rw [hnv0, Nat.mul_zero, List.take_zero]
                              symm; apply List.eq_nil_of_length_eq_zero
                              rw [mpolyEncodeExps_length (nv := 0), Nat.mul_zero]
                              intro u hu; rcases List.mem_append.mp hu with h | h
                              · exact (hInv2.2.2.2.2.2.2.1 u h).trans hnv0
                              · simp only [List.mem_singleton] at h; subst h; simp [htExp0]
                            fsteps_straight
                            exact hJ1 m3a ⟨esL2, hInv2.2.2.2.2.2.1, by simp [htExp0], hp0,
                              by dsimp only [m3a]; exact fperm% hml3a⟩
                        · have hcZero :
                              (A.terms[i.toNat]'hiLt).coeff * (B.terms[j.toNat]'hjLt).coeff = 0 :=
                            (BigInt.Denotes.eq_one_iff hdc).mp hcEq1
                          have hStep := mulReads_inv_step_zero hiLt hjLt hcZero
                            (mulReads_inv_mono hExt23 hInv2)
                          fsteps_straight
                          exact hJ out2 ml3 ⟨stl3, rawTs2, csL2, esL2, hwf3, hExt03,
                            by rw [hj']; exact hStep, fperm% hml3⟩
                  · rw [hlbNat] at hjGe
                    have hjEq : j.toNat = B.terms.length := Nat.le_antisymm hInv2.2.1 hjGe
                    rw [hjEq] at hInv2
                    fsteps_straight
                    exact hBackOuter out2 (i + 1#64) ml2 (by rw [hi']; exact cmd_sub_dec hiLt)
                      ⟨stl2, rawTs2, csL2, esL2, hwf2, hExt2,
                       by rw [hi']; exact mulReads_inv_next_i hiLt hInv2, hml2⟩
                · fsteps_straight
                  exact hJ out 0#64 ml ⟨stl, rawTs, csL, esL, hwfL, hExtL, hInv, hml⟩
              · rw [hlaNat] at hiGe
                have hiEq : i.toNat = A.terms.length := Nat.le_antisymm hInv.1 hiGe
                rw [hiEq] at hInv
                rcases hInv with ⟨_, _, houtLe, hrawLen, hcsLL, hesLL, hrawE, hrawU, hrawDen,
                  hrawPref, hrawCf⟩
                have houtLeCap : out.toNat ≤ cap := Nat.le_trans houtLe hcapLe
                have houtBv : out = BitVec.ofNat 64 rawTs.length := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hrawLen, cmd_bv64_lt56 (Nat.lt_of_le_of_lt (hrawLen ▸ houtLeCap) hcsT0Lt)]
                have hCanonMul : mpolyCanon ⟨A.nvars, rawTs⟩ = mpolyMul A B :=
                  mulReads_canon_eq hnvEq hcanA hcanB hrawE (fun e => by
                    have h := hrawCf e; simp only [List.take_length, Nat.lt_irrefl, ↓reduceDIte,
                      Int.add_zero] at h; exact h)
                obtain ⟨hstL, hml1⟩ := store_cell64 (a := tmp + 16#64) (m := ml) out (fperm% hml)
                have hcsSp : csL = csL.take out.toNat ++ csL.drop out.toNat :=
                  (List.take_append_drop _ _).symm
                have hesSp : esL = mpolyEncodeExps rawTs ++ esL.drop (out.toNat * A.nvars) := by
                  rw [← hrawPref, List.take_append_drop]
                have hpackRaw : (MpolyCtxPtrs ctx pool arena stl arF ⋆
                    WithDom (FmpzMpolyRawAtCap stl tmp ⟨A.nvars, rawTs⟩ cap) dTmp ⋆
                    (MemDom ar.retired ⋆ Eq mStatic)) (storeMem ml i64 (tmp + 16#64) out) := by
                  have hCtxF := mpolyCtxPtrs_pack (ctxPtr := ctx)
                    (m := storeMem ml i64 (tmp + 16#64) out) (fperm% hml1)
                  have hRaw : (WithDom (FmpzMpolyRawAtCap stl tmp ⟨A.nvars, rawTs⟩ cap) dTmp ⋆
                      (MpolyCtxPtrs ctx pool arena stl arF ⋆ MemDom ar.retired ⋆ Eq mStatic))
                      (storeMem ml i64 (tmp + 16#64) out) := by
                    refine fmpzMpolyRawAtCap_withDom_pack (p := tmp) (cPtr := cT) (ePtr := eT)
                      (hs := csL.take out.toNat) (cTail := csL.drop out.toNat)
                      (eTail := esL.drop (out.toNat * A.nvars)) hrawE hrawU hnvALt
                      (by rw [List.length_take_of_le (hcsLL ▸ houtLeCap), hrawLen])
                      (by rw [List.length_take_of_le (hcsLL ▸ houtLeCap), List.length_drop, hcsLL,
                        Nat.add_sub_of_le houtLeCap])
                      hcsT0Lt
                      (by rw [List.length_drop, List.length_drop, hesLL, hcsLL, Nat.sub_mul])
                      hrawDen hDT' ?_
                    rw [← houtBv, ← hcsSp, ← hesSp]; exact fperm% hCtxF
                  exact fperm% hRaw
                fsteps_straight; refine wp_st hstL ?_
                fsteps_straight; refine wp_call_spec hSort ?_; dsimp only [vals, Arg.val, lift2]
                refine ⟨pool, arena, stl, arF, ⟨A.nvars, rawTs⟩, cap, dTmp,
                  MemDom ar.retired ⋆ Eq mStatic, hwfL, hwfF, hpackRaw, ?_⟩
                dsimp only; intro rcS stlS mS _ hwfS hExtLS
                have hExt0S := PoolState.Extends.trans hExtL hExtLS
                refine ⟨fun h1 hmS => ?_, fun h0 hmS => ?_⟩
                · subst h1; fguard; fsteps_straight
                  rw [hCanonMul] at hmS
                  have hUnpS := mpolyCtxPtrs_unpack (m := mS) (fperm% hmS)
                  have hmEnd : (WithDom (FmpzMpolyAtCap stlS tmp (mpolyMul A B) cap) dTmp ⋆
                      FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom (fun _ => False) ⋆
                      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆
                      Eq mStatic) mS := by
                    rw [memDom_empty]; exact fperm% hUnpS
                  obtain ⟨hnvRLt, halRLt, hMulLenLt, hldNvR, hldAlR, hldLenT, hSteal, hFitSet⟩ :=
                    mpoly_reads_writeback_prep hwfS hwfF hExtF (by intro k; simpa using hConsF k)
                      hUnpackSlot hFinishAt hmEnd
                  have hnvRNat : (BitVec.ofNat 64 nvRes).toNat = nvRes := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
                  have halRNat : (BitVec.ofNat 64 alRes).toNat = alRes := cmd_bv64_lt56 halRLt
                  have hMulLenNat : (BitVec.ofNat 64 (mpolyMul A B).terms.length).toNat =
                      (mpolyMul A B).terms.length := cmd_bv64_lt56 hMulLenLt
                  refine wp_join0_same (nvRes ≠ A.nvars ∨ alRes < (mpolyMul A B).terms.length)
                    (fun _ _ => ?_) (fun Jst hJst => ?_)
                  · simp only [Blocks.get]; fsteps_straight
                    rcases hSteal with ⟨cT', eT', ar', dRes', h0, h1, h2, h3, _, hs0, hs1, hs2,
                      hs3, hs4, hwf', hExt', hCons', hmPost⟩
                    have hMulNv : (mpolyMul A B).nvars = A.nvars := rfl
                    rw [hMulNv] at hmPost
                    refine wp_ld h0 ?_; fsteps_straight; refine wp_st hs0 ?_; fsteps_straight
                    refine wp_ld h1 ?_; fsteps_straight; refine wp_st hs1 ?_; fsteps_straight
                    refine wp_ld h2 ?_; fsteps_straight; refine wp_st hs2 ?_; fsteps_straight
                    refine wp_ld h3 ?_; fsteps_straight; refine wp_st hs3 ?_; fsteps_straight
                    refine wp_st hs4 ?_; fsteps_straight
                    exact (hQ 1#64 stlS ar' dRes' _ (Or.inr rfl)
                      ⟨hwfS, hExt0S, hwf', hExt'⟩ hCons').1 rfl hmPost
                  · fsteps_straight; refine wp_ld hldNvR ?_
                    fbranch hnvR_eq hnvR_ne
                    · have hnvREqNat : nvRes = A.nvars := by
                        have := congrArg BitVec.toNat hnvR_eq; rw [hnvRNat, hnvANat] at this
                        exact this
                      fsteps_straight; refine wp_ld hldAlR ?_
                      fsteps_straight; refine wp_ld hldLenT ?_
                      fbranch halGe halLt
                      · have halGeNat : (mpolyMul A B).terms.length ≤ alRes := by
                          rw [halRNat, hMulLenNat] at halGe; exact halGe
                        fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                        exact hFitSet hnvREqNat halGeNat _ _ (fun mSet hstTop hmRel => by
                          fsteps_straight; refine wp_st hstTop ?_; fsteps_straight
                          exact (hQ 1#64 stlS ar dRes _ (Or.inr rfl)
                            ⟨hwfS, hExt0S, hwfAr, ArenaState.Extends.refl ar⟩
                            (ArenaState.Conserves.refl ar dRes)).1 rfl hmRel)
                      · fsteps_straight
                        exact hJst (Or.inr (by rw [halRNat, hMulLenNat] at halLt; exact halLt))
                    · fsteps_straight; exact hJst (Or.inl (fun h => hnvR_ne (by rw [h])))
                · subst h0; fguard; fsteps_straight
                  have hUnpS := mpolyCtxPtrs_unpack (m := mS) (fperm% hmS)
                  have hEmptyS : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆
                      MemDom (fun _ => False) ⋆ WithDom (FmpzMpolySlotCapNv tmp A.nvars cap) dTmp ⋆
                      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stlS ⋆
                       Eq mStatic)) mS := by
                    rw [memDom_empty]; exact fperm% hUnpS
                  obtain ⟨hstTop, hmRel⟩ := arena_release_withDom_single (arena := arena) (ar := ar)
                    (dTmp := dTmp) (dDead := fun _ => False) (m := mS) hwfF hExtF
                    (by intro k; simpa using hConsF k) hEmptyS
                  have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx)
                    (m := storeMem mS i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
                    (fperm% hmRel)
                  refine wp_st hstTop ?_; fsteps_straight
                  exact (hQ 0#64 stlS ar dRes _ (Or.inl rfl)
                    ⟨hwfS, hExt0S, hwfAr, ArenaState.Extends.refl ar⟩
                    (ArenaState.Conserves.refl ar dRes)).2 rfl
                    (hUnpackFail (MpolyCtxPtrs ctx pool arena stlS ar)
                      (storeMem mS i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) hCtx')
            · fsteps_straight
              exact hJ 0#64 0#64 m1 ⟨st, [], csT0, esT0, hwfSt, PoolState.Extends.refl st,
                mulReads_inv_init hcsT0Len hesT0Len,
                by rw [hcsT0Len] at hflatT; exact fperm% hflatT⟩

/-- Calcium-dependency WP proof for `fmpz_mpoly_mul` (`Reads` mode, `A.nvars < 2 ^ 64`). -/
theorem fmpz_mpoly_mul_ca_wp (Γ : Env)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hExpAddReads : Γ.Has "mpoly_exp_add" mpolyExpAddReadsSpec)
    (hSort : Γ.Has "fmpz_mpoly_sort_combine" fmpzMpolySortCombineSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec) :
    ∀ xs m Q X, fmpzMpolyMulCaSpec xs m Q X → Func.wp Γ fmpz_mpoly_mul.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, hQ⟩
  obtain ⟨_, _, _, _, hRaS, hRbS, _, _, _, _, _⟩ := mpoly_bin_reads_setup hnvALt hm
  have hcanA := (fmpzMpolyReads_unpack hRaS).1
  have hcanB := (fmpzMpolyReads_unpack hRbS).1
  refine fmpz_mpoly_mul_reads_wp Γ hAllocTemp hMulOom hExpAddReads hSort hSet
    (ctx, resPtr, aPtr, bPtr, ()) m Q X
    ⟨pool, arena, st, ar, A, B, dRes, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, ?_⟩
  intro rc st' ar' dRes' m' hrc hStep hCons
  refine ⟨fun h1 hm' => (hQ rc st' ar' dRes' (mpolyMul A B) m' hrc hStep hCons).1 h1 rfl
      (evalMpolyC_mul (fun t ht => (hcanA.1 t ht).2)
        (fun t ht => (hcanB.1 t ht).2.trans hnvEq.symm)) hm',
    fun h0 hm' => (hQ rc st' ar' dRes' A m' hrc hStep hCons).2 h0 hm'⟩

/-! ## 5. `fmpz_mpoly_divexact` (`28`) `Reads`-Mode WP Proof -/

private theorem mpolyDivexact_step_a {A B Rem Qp : FmpzMpoly}
    {r0 b0 : MpolyTerm} {rRest bRest : List MpolyTerm} {qc : Int} {qexp : MpolyExp}
    (hnvEq : A.nvars = B.nvars) (hRemNv : Rem.nvars = A.nvars) (hQpNv : Qp.nvars = A.nvars)
    (hcanB : mpolyIsCanonical B) (hcanRem : mpolyIsCanonical Rem) (hcanQp : mpolyIsCanonical Qp)
    (hu32Rem : mpolyExpsU32 Rem.terms)
    (hRem : Rem.terms = r0 :: rRest) (hB : B.terms = b0 :: bRest)
    (hdiv : mpolyExpDivides r0.exp b0.exp = true) (hqexp : qexp = mpolyExpSub r0.exp b0.exp)
    (hcoef : b0.coeff * qc = r0.coeff) (hInvEq : mpolyAdd (mpolyMul Qp B) Rem = A)
    (hOrder : ∀ t ∈ Qp.terms, ∀ r ∈ Rem.terms,
      mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt) :
    let Qp' : FmpzMpoly := ⟨A.nvars, Qp.terms ++ [⟨qc, qexp⟩]⟩
    let Prod : FmpzMpoly := mpolyMulTermSpec B qc qexp
    let Rem' : FmpzMpoly := mpolySub Rem Prod
    qc ≠ 0 ∧ qexp.length = A.nvars ∧ mpolyExpU32 qexp ∧ mpolyIsCanonical Qp' ∧
    mpolyAdd (mpolyMul Qp' B) Rem' = A ∧
    (∀ t ∈ Qp'.terms, ∀ r ∈ Rem'.terms, mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt) ∧
    (mpolyExpsU32 Prod.terms → mpolyLeadMeasure Rem' < mpolyLeadMeasure Rem) := by
  have hr0Mem : r0 ∈ Rem.terms := by rw [hRem]; exact List.mem_cons_self ..
  have hb0Mem : b0 ∈ B.terms := by rw [hB]; exact List.mem_cons_self ..
  have hr0Nz : r0.coeff ≠ 0 := (hcanRem.1 r0 hr0Mem).1
  have hr0Len : r0.exp.length = A.nvars := (hcanRem.1 r0 hr0Mem).2.trans hRemNv
  have hb0Len : b0.exp.length = B.nvars := (hcanB.1 b0 hb0Mem).2
  have hqcNz : qc ≠ 0 := fun h => hr0Nz (by rw [← hcoef, h, Int.mul_zero])
  have hqeLen : qexp.length = A.nvars := by
    rw [hqexp, mpolyExpSub_length _ _ (hr0Len.trans (hnvEq.trans hb0Len.symm)), hr0Len]
  have hqeBLen : qexp.length = B.nvars := hqeLen.trans hnvEq
  have hqeU32 : mpolyExpU32 qexp := by rw [hqexp]; exact mpolyExpSub_u32 (hu32Rem r0 hr0Mem)
  have haddCancel : mpolyExpAdd qexp b0.exp = r0.exp := by
    rw [hqexp]; exact mpolyExpAdd_sub_cancel hdiv
  have haddCancel' : mpolyExpAdd b0.exp qexp = r0.exp := by
    rw [mpolyExpAdd_comm]; exact haddCancel
  let tNew : MpolyTerm := ⟨qc, qexp⟩
  let Qp' : FmpzMpoly := ⟨A.nvars, Qp.terms ++ [tNew]⟩
  have hcanQp' : mpolyIsCanonical Qp' := by
    have hQpEq : Qp = ⟨A.nvars, Qp.terms⟩ := by cases Qp; simp at hQpNv; subst hQpNv; rfl
    have hcanQp0 : mpolyIsCanonical ⟨A.nvars, Qp.terms⟩ := by rwa [← hQpEq]
    refine mpolyIsCanonical_append_term_a hcanQp0 hqcNz hqeLen (fun hne => ?_)
    have hIdx : Qp.terms.length - 1 < Qp.terms.length :=
      Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one
    have hlastMem : Qp.terms[Qp.terms.length - 1]'hIdx ∈ Qp.terms := List.getElem_mem _
    have hgt := hOrder _ hlastMem r0 hr0Mem
    rw [← haddCancel] at hgt
    have hlastLen : (Qp.terms[Qp.terms.length - 1]'hIdx).exp.length = b0.exp.length :=
      (hcanQp0.1 _ hlastMem).2.trans (hnvEq.trans hb0Len.symm)
    rwa [mpolyExpCmp_add_right hlastLen (hqeBLen.trans hb0Len.symm)] at hgt
  let Prod : FmpzMpoly := mpolyMulTermSpec B qc qexp
  have hProdNv : Prod.nvars = B.nvars := rfl
  have hRemProdNv : Rem.nvars = Prod.nvars := hRemNv.trans (hnvEq.trans hProdNv.symm)
  have hProdCan : mpolyIsCanonical Prod :=
    mpolyMulTerm_isCanonical qc (fun t ht => (hcanB.1 t ht).2) hqeBLen
  have hProdLead : Prod.terms = r0 :: (bRest.map fun t => ⟨t.coeff * qc,
      mpolyExpAdd t.exp qexp⟩) := by
    have h := mpolyMulTerm_direct hcanB hqcNz hqeBLen
    have h1 : Prod.terms = (mpolyMulTerm B qc qexp).terms := rfl
    rw [h1, h, hB]; simp [hcoef, haddCancel']
  have hMonNv : (mpolyMonomial A.nvars qc qexp).nvars = A.nvars := by simp [mpolyMonomial, hqcNz]
  have hQp'Eq : Qp' = mpolyAdd Qp (mpolyMonomial A.nvars qc qexp) := by
    have hcanM := mpolyMonomial_isCanonical qc hqeLen
    apply mpolyIsCanonical_ext hcanQp'
      (mpolyAdd_isCanonical (fun t ht => (hcanQp.1 t ht).2) (fun t ht => (hcanM.1 t ht).2)
        (by rw [hQpNv, hMonNv])) hQpNv.symm
    intro e
    rw [mpolyCoeffAt_add, mpolyCoeffAt, mpolyCoeffAt, mpolyTermsCoeffAt_append_singleton_a]
    have hmon : mpolyCoeffAt (mpolyMonomial A.nvars qc qexp) e = if qexp = e then qc else 0 := by
      simp [mpolyMonomial, hqcNz, mpolyCoeffAt, mpolyTermsCoeffAt]
    rw [hmon]
  have hProdEq : Prod = mpolyMul (mpolyMonomial A.nvars qc qexp) B := by
    have hlenB : mpolyExpLenOk B := fun t ht => (hcanB.1 t ht).2
    have hlenM : mpolyExpLenOk (mpolyMonomial B.nvars qc qexp) :=
      fun t ht => ((mpolyMonomial_isCanonical qc hqeBLen).1 t ht).2
    have h1 := mpolyMulTerm_eq_mul (p := B) qc (e := qexp) hlenB hqeBLen
    have h2 := mpolyMul_comm hlenB hlenM (by simp [mpolyMonomial, hqcNz])
    change mpolyMulTerm B qc qexp = _; rw [h1, h2, hnvEq]
  let Rem' : FmpzMpoly := mpolySub Rem Prod
  have hInvEq' : mpolyAdd (mpolyMul Qp' B) Rem' = A := by
    have hcanA : mpolyIsCanonical A := by
      rw [← hInvEq]
      exact mpolyAdd_isCanonical
        (fun t ht => ((mpolyMul_isCanonical (fun u hu => (hcanQp.1 u hu).2)
          (fun u hu => (hcanB.1 u hu).2) (hQpNv.trans hnvEq)).1 t ht).2)
        (fun t ht => (hcanRem.1 t ht).2)
        (by dsimp [mpolyMul, mpolyCanon]; exact hQpNv.trans hRemNv.symm)
    have hcanL : mpolyIsCanonical (mpolyAdd (mpolyMul Qp' B) Rem') :=
      mpolyAdd_isCanonical
        (fun t ht => ((mpolyMul_isCanonical (fun u hu => (hcanQp'.1 u hu).2)
          (fun u hu => (hcanB.1 u hu).2) hnvEq).1 t ht).2)
        (fun t ht => ((mpolySub_isCanonical (fun u hu => (hcanRem.1 u hu).2)
          (fun u hu => (hProdCan.1 u hu).2) hRemProdNv).1 t ht).2)
        (by dsimp [mpolyMul, mpolySub, mpolyCanon, Qp', Rem']; exact hRemNv.symm)
    apply mpolyIsCanonical_ext hcanL hcanA (by dsimp [mpolyAdd, mpolyMul, mpolyCanon, Qp'])
    intro e
    have hmulAdd : mpolyMul Qp' B = mpolyAdd (mpolyMul Qp B) Prod := by
      rw [hQp'Eq, mpolyAdd_mul (fun u hu => (hcanQp.1 u hu).2)
        (fun u hu => ((mpolyMonomial_isCanonical qc hqeLen).1 u hu).2)
        (fun u hu => (hcanB.1 u hu).2) (by rw [hQpNv, hMonNv]) (by rw [hMonNv, hnvEq]), ← hProdEq]
    rw [mpolyCoeffAt_add, hmulAdd, mpolyCoeffAt_add, mpolyCoeffAt_sub, ← hInvEq, mpolyCoeffAt_add]
    exact cmd_add_add_sub_cancel _ _ _
  have hSubLt : ∀ r ∈ Rem'.terms, mpolyExpCmp r.exp r0.exp = .lt :=
    mpolySub_cancel_lead hcanRem hProdCan hRemProdNv hRem hProdLead
  have hOrder' : ∀ t ∈ Qp'.terms, ∀ r ∈ Rem'.terms,
      mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt := by
    intro t ht r hr
    have hrGt : mpolyExpCmp r0.exp r.exp = .gt := (mpolyExpCmp_gt_iff_lt _ _).mpr (hSubLt r hr)
    simp only [Qp', List.mem_append, List.mem_singleton] at ht
    rcases ht with hOld | rfl
    · exact mpolyExpCmp_gt_trans (hOrder t hOld r0 hr0Mem) hrGt
    · rw [haddCancel]; exact hrGt
  refine ⟨hqcNz, hqeLen, hqeU32, hcanQp', hInvEq', hOrder', fun hu32Prod => ?_⟩
  exact mpolySub_cancel_lead_measure hcanRem hProdCan hRemProdNv hu32Rem hu32Prod hRem hProdLead

private theorem divReads_focus_expDiv_lead {st : PoolState} {remPtr eR eB : BitVec 64}
    {Rem : FmpzMpoly} {nv alRem : Nat} {dRem : BitVec 64 → Prop}
    {r0 b0 : MpolyTerm} {rRest : List MpolyTerm} {mStatic m : Mem 64} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost}
    (hnvLt : nv < 2 ^ 64) (hRemNv : Rem.nvars = nv) (hRemH : Rem.terms = r0 :: rRest)
    (hb0Len : b0.exp.length = nv) (hb0U32 : ∀ x ∈ b0.exp, x < 2 ^ 32)
    (heRLd : loadVal m i64 (remPtr + 8#64) = some eR)
    (hrowB0 : Array32Reads mStatic eB (b0.exp.map (BitVec.ofNat 32)))
    (hm : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆ Eq mStatic ⋆ F) m)
    (hQ : Q (if mpolyExpDivides r0.exp b0.exp then 1#64 else 0#64, ()) m) :
    mpolyExpDividesSpec (eR, eB, BitVec.ofNat 64 nv, ()) m Q X := by
  obtain ⟨cR', eR', hsR, cTailR, eTailR, hlenER, hu32R, _, hlenR, halR, _, hetR, _, _, _, hfl⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by fperm hm : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆ _) m))
  have heREq : eR = eR' :=
    Option.some.inj (heRLd.symm.trans (loadVal_cell64 (by fperm hfl)))
  rw [heREq]
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hRpos : 0 < Rem.terms.length := by rw [hRemH]; simp
  have halPos : 1 ≤ alRem := Nat.lt_of_lt_of_le hRpos (hlenR ▸ halR ▸ Nat.le_add_right _ _)
  have heRLen : (mpolyEncodeExps Rem.terms ++ eTailR).length = alRem * nv := by
    rw [List.length_append, mpolyEncodeExps_length hlenER, hetR, ← hlenR, ← Nat.add_mul, halR,
      hRemNv]
  have hnvLe : nv ≤ alRem * nv := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right nv halPos
  have hFocR := array32_slice_focus (a := eR') (xs := mpolyEncodeExps Rem.terms ++ eTailR)
    (off := 0) (len := nv) (by rw [Nat.zero_add, heRLen]; exact hnvLe)
  simp only [List.take_zero, List.drop_zero, Nat.mul_zero, BitVec.add_zero] at hFocR
  have hmF := hfl; rw [hFocR] at hmF
  obtain ⟨mRest, hmFocAll, _⟩ := sep_focus_reads_array32 (m := m) hrowB0 (fperm% hmF)
  have hdecR : ((mpolyEncodeExps Rem.terms ++ eTailR).take nv).map BitVec.toNat = r0.exp := by
    have h := mpolyEncodeExps_row (eTail := eTailR) hlenER 0 hRpos
    simp only [Nat.zero_mul, List.drop_zero, hRemNv] at h; rw [h]
    have h0 : Rem.terms[0]'hRpos = r0 := by simp [hRemH]
    rw [h0]; exact bv32_map_ofNat_toNat (hu32R r0 (by rw [hRemH]; exact List.mem_cons_self ..))
  have hdecB : (b0.exp.map (BitVec.ofNat 32)).map BitVec.toNat = b0.exp :=
    bv32_map_ofNat_toNat hb0U32
  refine ⟨(mpolyEncodeExps Rem.terms ++ eTailR).take nv, b0.exp.map (BitVec.ofNat 32), _,
    by rw [List.length_take_of_le (heRLen ▸ hnvLe), hnvNat],
    by simp [hb0Len, hnvNat], fperm% hmFocAll, by rw [hdecR, hdecB]; exact hQ⟩

private theorem divReads_focus_expSub_lead {st : PoolState} {qexp remPtr eR eB : BitVec 64}
    {Rem : FmpzMpoly} {nv alRem : Nat} {dRem : BitVec 64 → Prop} {qeWs : List (BitVec 32)}
    {r0 b0 : MpolyTerm} {rRest : List MpolyTerm} {mStatic m : Mem 64} {F : Mem 64 → Prop}
    {Q : Post []} {X : XPost}
    (hnvLt : nv < 2 ^ 64) (hnvPos : 0 < nv) (hRemNv : Rem.nvars = nv)
    (hRemH : Rem.terms = r0 :: rRest) (hb0Len : b0.exp.length = nv)
    (hb0U32 : ∀ x ∈ b0.exp, x < 2 ^ 32) (hdiv : mpolyExpDivides r0.exp b0.exp = true)
    (hqeLen : qeWs.length = nv) (heRLd : loadVal m i64 (remPtr + 8#64) = some eR)
    (hrowB0 : Array32Reads mStatic eB (b0.exp.map (BitVec.ofNat 32)))
    (hm : (optExpArrayAt qexp nv qeWs ⋆ WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      Eq mStatic ⋆ F) m)
    (hCont : ∀ (qeWs' : List (BitVec 32)) (m' : Mem 64),
      qeWs'.length = nv → qeWs'.map BitVec.toNat = mpolyExpSub r0.exp b0.exp →
      (optExpArrayAt qexp nv qeWs' ⋆ WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
       Eq mStatic ⋆ F) m' → Q () m') :
    mpolyExpSubSpec (qexp, eR, eB, BitVec.ofNat 64 nv, ()) m Q X := by
  have hnvNe0 : nv ≠ 0 := Nat.ne_of_gt hnvPos
  have hmQ : (array (t := i32) qexp qeWs ⋆ WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      Eq mStatic ⋆ F) m := by
    unfold optExpArrayAt at hm; simp only [hnvNe0, ↓reduceIte] at hm; exact hm
  have hcanR : mpolyIsCanonical Rem := by
    rcases sep_iff.mp (fperm% hmQ :
        (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆ _) m) with ⟨_, _, _, _, ⟨ha, _⟩, _⟩
    exact ha.1
  obtain ⟨cR', eR', hsR, cTailR, eTailR, hlenER, hu32R, hnvRLt, hlenR, halR, hltR, hetR, _, hdenR,
    hDR, hfl⟩ := fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (fperm% hmQ : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆ _) m))
  have heREq : eR = eR' :=
    Option.some.inj (heRLd.symm.trans (loadVal_cell64 (fperm% hfl)))
  rw [heREq]
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hRpos : 0 < Rem.terms.length := by rw [hRemH]; simp
  have halPos : 1 ≤ alRem := Nat.lt_of_lt_of_le hRpos (hlenR ▸ halR ▸ Nat.le_add_right _ _)
  have heRLen : (mpolyEncodeExps Rem.terms ++ eTailR).length = alRem * nv := by
    rw [List.length_append, mpolyEncodeExps_length hlenER, hetR, ← hlenR, ← Nat.add_mul, halR,
      hRemNv]
  have hnvLe : nv ≤ alRem * nv := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right nv halPos
  have hFocR := array32_slice_focus (a := eR') (xs := mpolyEncodeExps Rem.terms ++ eTailR)
    (off := 0) (len := nv) (by rw [Nat.zero_add, heRLen]; exact hnvLe)
  simp only [List.take_zero, List.drop_zero, Nat.mul_zero, BitVec.add_zero] at hFocR
  have hmF := hfl; rw [hFocR] at hmF
  obtain ⟨mRest, hmFocAll, hUnfoc⟩ := sep_focus_reads_array32 (m := m) hrowB0 (fperm% hmF)
  have hdecR : ((mpolyEncodeExps Rem.terms ++ eTailR).take nv).map BitVec.toNat = r0.exp := by
    have h := mpolyEncodeExps_row (eTail := eTailR) hlenER 0 hRpos
    simp only [Nat.zero_mul, List.drop_zero, hRemNv] at h; rw [h]
    have h0 : Rem.terms[0]'hRpos = r0 := by simp [hRemH]
    rw [h0]; exact bv32_map_ofNat_toNat (hu32R r0 (by rw [hRemH]; exact List.mem_cons_self ..))
  have hdecB : (b0.exp.map (BitVec.ofNat 32)).map BitVec.toNat = b0.exp :=
    bv32_map_ofNat_toNat hb0U32
  refine ⟨qeWs, (mpolyEncodeExps Rem.terms ++ eTailR).take nv, b0.exp.map (BitVec.ofNat 32), _,
    by rw [hqeLen, hnvNat], by rw [List.length_take_of_le (heRLen ▸ hnvLe), hnvNat],
    by simp [hb0Len, hnvNat], by rw [hdecR, hdecB]; exact hdiv,
    fperm% hmFocAll, fun qeWs' m' hqe'L hqe'Map hm' => ?_⟩
  rw [hnvNat] at hqe'L; rw [hdecR, hdecB] at hqe'Map
  have hm'R := hUnfoc _ m' (by fperm hm')
  have hRpack : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      (array (t := i32) qexp qeWs' ⋆ Eq mStatic ⋆ F)) m' := by
    refine fmpzMpolyAtCap_withDom_pack (p := remPtr) (cPtr := cR') (ePtr := eR')
      (hs := hsR) (cTail := cTailR) (eTail := eTailR) hcanR hu32R hnvRLt hlenR halR hltR hetR
      hdenR hDR ?_
    rw [hFocR]; fperm hm'R
  have hOpt' : (optExpArrayAt qexp nv qeWs' ⋆ WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      Eq mStatic ⋆ F) m' := by
    unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]; fperm hRpack
  exact hCont qeWs' m' hqe'L hqe'Map hOpt'

private noncomputable abbrev arELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | e => e
private noncomputable abbrev arELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | e => e
private noncomputable abbrev arECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | e => e
private noncomputable abbrev arEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | e => e
private noncomputable abbrev arEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | e => e
private noncomputable abbrev arEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | e => e
private noncomputable abbrev arEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | e => e
private noncomputable abbrev arEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | e => e

private noncomputable abbrev divReadsLoopBody
    (ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp blc : Val i64)
    (Jloop : Cont []) : Expr Val Cont [i64] :=
  fmpz_mpoly_divexact.body Val Cont (ctx, qPtr, aPtr, bPtr, ())
    |> arELet0 |> arELoad64 0#64 |> arELet0 |> arELoad64 0#64 |> arELet0 |> arEElse
    |> arELet0 |> arELoad64 0#64 |> arELet0 |> arEElse
    |> arELet0 |> arELoad64 nv |> arELet0 |> arELoad64 0#64 |> arELet0 |> arEElse
    |> arELet0 |> arELoad64 arena |> arELoad64 pool |> arELet0 |> arELoad64 savedTop
    |> arELet0 |> arELoad64 0#64 |> arECall64 rem |> arECall64 qtmp
    |> arELet0 |> arELoad64 0#64 |> arECall64 prod |> arECall64 rslot
    |> arEGrp1Body (fun _ _ => True) qexp
    |> arEGrp0Entry (fun _ _ => True)
    |> arELet0 |> arEElse |> arELet0 |> arEElse |> arELet0 |> arEElse |> arELet0 |> arEElse
    |> arEGrp0Body (fun _ _ => True)
    |> arECall64 1#64 |> arELet0 |> arEElse
    |> arELoad64 0#64 |> arELet0 |> arELet0 |> arELoad64 blc
    |> arEGrp0Body Jloop

private noncomputable abbrev divReadsStepExpr
    (ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp blc : Val i64)
    (Jloop : Cont []) : Expr Val Cont [i64] :=
  divReadsLoopBody ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp blc Jloop
    |> arELet0 |> arELoad64 0#64 |> arELet0 |> arEThen

private noncomputable abbrev divReadsExitExpr
    (ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp : Val i64) :
    Expr Val Cont [i64] :=
  divReadsLoopBody ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp 0#64
    (fun _ _ => True) |> arELet0 |> arELoad64 0#64 |> arELet0 |> arEElse

private theorem divReads_fail_alloc {ctx pool arena qPtr rem qtmp prod rslot qexp : BitVec 64}
    {st : PoolState} {ar ar5 : ArenaState} {dQ dRem dQtmp dProd dSlot dQexp : BitVec 64 → Prop}
    {PRem PQtmp PProd PSlot PQexp R : Mem 64 → Prop} {mStatic m5 : Mem 64} {Q : Post [i64]}
    (hwf5 : ar5.Wf) (hExt05 : ar.clearRetired.Extends ar5)
    (hCons5 : ar.clearRetired.Conserves ar5 (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k))
    (hUnpackFail : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆ R) m')
    (hm5O : (FlintArenaAt arena ar5 ⋆
      OptDom qexp PQexp dQexp ⋆ OptDom rslot PSlot dSlot ⋆ OptDom prod PProd dProd ⋆
      OptDom qtmp PQtmp dQtmp ⋆ OptDom rem PRem dRem ⋆
      MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      Eq mStatic) m5)
    (hQ0 : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆ R)
        (storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk m5 i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := optDom_sep_to_memDom (by fperm hm5O : (OptDom qexp _ dQexp ⋆ _) m5)
  have h2 := optDom_sep_to_memDom (by fperm h1 : (OptDom rslot _ dSlot ⋆ _) m5)
  have h3 := optDom_sep_to_memDom (by fperm h2 : (OptDom prod _ dProd ⋆ _) m5)
  have h4 := optDom_sep_to_memDom (by fperm h3 : (OptDom qtmp _ dQtmp ⋆ _) m5)
  have h5 := optDom_sep_to_memDom (by fperm h4 : (OptDom rem _ dRem ⋆ _) m5)
  have hmA := memDom_merge (by fperm h5 : (MemDom dQtmp ⋆ MemDom dRem ⋆ _) m5)
  have hmB := memDom_merge (by fperm hmA :
    (MemDom dProd ⋆ MemDom (fun k => dQtmp k ∨ dRem k) ⋆ _) m5)
  have hmC := memDom_merge (by fperm hmB :
    (MemDom dSlot ⋆ MemDom (fun k => dProd k ∨ dQtmp k ∨ dRem k) ⋆ _) m5)
  have hmD := memDom_merge (by fperm hmC :
    (MemDom dQexp ⋆ MemDom (fun k => dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k) ⋆ _) m5)
  have hcov : ∀ k, ((dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k) ∨ ar5.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar5.top - ar.top) k := by
    intro k; have hc := hCons5 k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar) (arF := ar5)
    (m := m5) hwf5 hExt05.1 hExt05.2.1 hExt05.2.2.1 hcov (by fperm hmD)
  have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx)
    (m := storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by fperm hmRel)
  exact ⟨hstTop, hQ0 (hUnpackFail (MpolyCtxPtrs ctx pool arena st ar)
    (storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) hCtx')⟩

private theorem divReads_fail_loop {ctx pool arena qPtr rslot qexp : BitVec 64}
    {stl : PoolState} {ar arl : ArenaState} {nv : Nat}
    {dQ dQexp dSlot dRemL dQtmpL dProdL : BitVec 64 → Prop}
    {PRemL PQtmpL PProdL R : Mem 64 → Prop} {rvL : BitVec 64} {qeL : List (BitVec 32)}
    {mStatic ml : Mem 64} {Q : Post [i64]}
    (h4nvLt : 4 * nv < 2 ^ 64) (hdSlot5 : dSlot = inRange rslot 8)
    (hdQexp5 : dQexp = (if nv = 0 then (fun _ => False) else inRange qexp (4 * nv)))
    (hwfArL : arl.Wf) (hExtArL : ar.clearRetired.Extends arl) (hqeLL : qeL.length = nv)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k))
    (hUnpackFail : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆ R) m')
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      WithDom PRemL dRemL ⋆ WithDom PQtmpL dQtmpL ⋆ WithDom PProdL dProdL ⋆
      cell64 rslot rvL ⋆ optExpArrayAt qexp nv qeL ⋆ Eq mStatic) ml)
    (hQ0 : (CaPolyCtxPtrs ctx pool arena stl ar ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆ R)
        (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk ml i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := withDom_sep_to_memDom (by fperm hml : (WithDom PRemL dRemL ⋆ _) ml)
  have h2 := withDom_sep_to_memDom (by fperm h1 : (WithDom PQtmpL dQtmpL ⋆ _) ml)
  have h3 := withDom_sep_to_memDom (by fperm h2 : (WithDom PProdL dProdL ⋆ _) ml)
  have h4 := cell64_to_memDom_inRange (by fperm h3 : (cell64 rslot rvL ⋆ _) ml)
  rw [← hdSlot5] at h4
  have h5 := optExpArrayAt_to_memDom hqeLL h4nvLt (by fperm h4 :
    (optExpArrayAt qexp nv qeL ⋆ _) ml)
  rw [← hdQexp5] at h5
  have hmA := memDom_merge (by fperm h5 : (MemDom dQtmpL ⋆ MemDom dRemL ⋆ _) ml)
  have hmB := memDom_merge (by fperm hmA :
    (MemDom dProdL ⋆ MemDom (fun k => dQtmpL k ∨ dRemL k) ⋆ _) ml)
  have hmC := memDom_merge (by fperm hmB :
    (MemDom dSlot ⋆ MemDom (fun k => dProdL k ∨ dQtmpL k ∨ dRemL k) ⋆ _) ml)
  have hmD := memDom_merge (by fperm hmC :
    (MemDom dQexp ⋆ MemDom (fun k => dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ⋆ _) ml)
  have hcov : ∀ k, ((dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ∨ arl.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arl.top - ar.top) k := by
    intro k; have hc := hConsL k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar) (arF := arl)
    (m := ml) hwfArL hExtArL.1 hExtArL.2.1 hExtArL.2.2.1 hcov (by fperm hmD)
  have hCtx' := mpolyCtxPtrs_pack (ctxPtr := ctx)
    (m := storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by fperm hmRel)
  exact ⟨hstTop, hQ0 (hUnpackFail (MpolyCtxPtrs ctx pool arena stl ar)
    (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) hCtx')⟩

private def divReadsLoopInv (ctx pool arena rem qtmp prod rslot qexp : BitVec 64)
    (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (b0 : MpolyTerm)
    (dQexp dSlot : BitVec 64 → Prop) (mStatic : Mem 64) (meas : Nat) (_ : PUnit)
    (ml : Mem 64) : Prop :=
  ∃ (stl : PoolState) (arl : ArenaState) (Rem Qp : FmpzMpoly)
    (alRemL alQtmpL alProdL : Nat) (dRemL dQtmpL dProdL : BitVec 64 → Prop)
    (rvL : BitVec 64) (qeL : List (BitVec 32)),
    mpolyLeadMeasure Rem = meas ∧ stl.Wf ∧ st.Extends stl ∧
    arl.Wf ∧ ar.clearRetired.Extends arl ∧ Rem.nvars = A.nvars ∧ Qp.nvars = A.nvars ∧
    qeL.length = A.nvars ∧ mpolyAdd (mpolyMul Qp B) Rem = A ∧
    (∀ t ∈ Qp.terms, ∀ r ∈ Rem.terms, mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt) ∧
    ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ∧
    (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
     WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
     WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
     WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
     cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ Eq mStatic) ml

private theorem divexact_reads_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTermReads : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermReadsDomSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    {ctx pool arena qPtr aPtr bPtr rem qtmp prod rslot qexp blc eB : Val i64} {Jloop : Cont []}
    {st stl : PoolState} {ar arl : ArenaState} {A B Rem Qp : FmpzMpoly}
    {b0 : MpolyTerm} {bRest : List MpolyTerm} {alRemL alQtmpL alProdL meas : Nat}
    {dQ dQexp dSlot dRemL dQtmpL dProdL : BitVec 64 → Prop}
    {cRem eRem rvL : BitVec 64} {hsRem cTailR : List (BitVec 64)}
    {eTailR qeL : List (BitVec 32)} {mStatic ml : Mem 64} {R : Mem 64 → Prop}
    (hnvEq : A.nvars = B.nvars) (hnvALt : A.nvars < 2 ^ 64) (h4nvLt : 4 * A.nvars < 2 ^ 64)
    (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms) (hBHead : B.terms = b0 :: bRest)
    (hRbS : FmpzMpolyReads st mStatic bPtr B)
    (hldEB0 : loadVal mStatic i64 (bPtr + 8#64) = some eB)
    (hrowB0 : Array32Reads mStatic eB (b0.exp.map (BitVec.ofNat 32)))
    (hrslNz : rslot ≠ 0#64) (hdSlot5 : dSlot = inRange rslot 8)
    (hdQexp5 : dQexp = (if A.nvars = 0 then (fun _ => False) else inRange qexp (4 * A.nvars)))
    (hdBlc : BigInt.Denotes st blc b0.coeff) (hMeas : mpolyLeadMeasure Rem = meas)
    (hwfL : stl.Wf) (hExtL : st.Extends stl) (hwfArL : arl.Wf)
    (hExtArL : ar.clearRetired.Extends arl)
    (hRemNv : Rem.nvars = A.nvars) (hQpNv : Qp.nvars = A.nvars) (hqeLL : qeL.length = A.nvars)
    (hDivEq : mpolyAdd (mpolyMul Qp B) Rem = A)
    (hOrder : ∀ t ∈ Qp.terms, ∀ r ∈ Rem.terms, mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k))
    (hcanRem : mpolyIsCanonical Rem) (hu32Rem : mpolyExpsU32 Rem.terms)
    (hlenR : hsRem.length = Rem.terms.length)
    (hdenRem : BigIntListDenotes stl hsRem (Rem.terms.map (·.coeff)))
    (hflRem : (cell64 rem cRem ⋆ cell64 (rem + 8#64) eRem ⋆
      cell64 (rem + 16#64) (BitVec.ofNat 64 Rem.terms.length) ⋆
      cell64 (rem + 24#64) (BitVec.ofNat 64 alRemL) ⋆
      cell64 (rem + 32#64) (BitVec.ofNat 64 Rem.nvars) ⋆
      array64 cRem (hsRem ++ cTailR) ⋆ array (t := i32) eRem (mpolyEncodeExps Rem.terms ++ eTailR) ⋆
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
       WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
       cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ Eq mStatic)) ml)
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
      WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
      WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
      cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ Eq mStatic) ml)
    (hremPos : 0 < (BitVec.ofNat 64 Rem.terms.length).toNat)
    (hUnpackFail : ∀ (P : Mem 64 → Prop) (m' : Mem 64), (P ⋆ Eq mStatic) m' →
      (P ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆ R) m')
    (hBack : ∀ m' xs' ml', m' < meas →
      divReadsLoopInv ctx pool arena rem qtmp prod rslot qexp st ar A B b0 dQexp dSlot mStatic
        m' xs' ml' → Jloop xs' ml')
    (hQ0 : ∀ (stl' : PoolState) (m' : Mem 64), stl'.Wf → st.Extends stl' →
      (CaPolyCtxPtrs ctx pool arena stl' ar ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (divReadsStepExpr ctx qPtr aPtr bPtr (BitVec.ofNat 64 A.nvars) arena pool
      (BitVec.ofNat 64 ar.top) rem qtmp prod rslot qexp blc Jloop) ml := by
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hb0Mem : b0 ∈ B.terms := by rw [hBHead]; exact List.mem_cons_self ..
  have hb0Len : b0.exp.length = A.nvars := (hcanB.1 b0 hb0Mem).2.trans hnvEq.symm
  have hb0U32 : ∀ x ∈ b0.exp, x < 2 ^ 32 := hu32B b0 hb0Mem
  have hFailLoop : ∀ (stl' : PoolState) (arl' : ArenaState)
      (dRemL' dQtmpL' dProdL' : BitVec 64 → Prop) (PRemL' PQtmpL' PProdL' : Mem 64 → Prop)
      (rvL' : BitVec 64) (qeL' : List (BitVec 32)) (ml' : Mem 64),
      stl'.Wf → st.Extends stl' → arl'.Wf → ar.clearRetired.Extends arl' → qeL'.length = A.nvars →
      ar.clearRetired.Conserves arl' (fun _ => False)
        (fun k => dQexp k ∨ dSlot k ∨ dProdL' k ∨ dQtmpL' k ∨ dRemL' k) →
      (FlintArenaAt arena arl' ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl' ⋆
       WithDom PRemL' dRemL' ⋆ WithDom PQtmpL' dQtmpL' ⋆ WithDom PProdL' dProdL' ⋆
       cell64 rslot rvL' ⋆ optExpArrayAt qexp A.nvars qeL' ⋆ Eq mStatic) ml' →
      storeOk ml' i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
    fun stl' arl' dRemL' dQtmpL' dProdL' _ _ _ rvL' qeL' ml' h1 h2 h3 h4 h5 h6 h7 =>
      divReads_fail_loop h4nvLt hdSlot5 hdQexp5 h3 h4 h5 h6 hUnpackFail h7 (hQ0 stl' _ h1 h2)
  dsimp only [divReadsStepExpr, divReadsLoopBody, arEThen, arEElse, arEGrp0Body, arEGrp0Entry,
    arEGrp1Body, arECall64, arELoad64, arELet0, fmpz_mpoly_divexact, fmpz_mpoly_divexact_body,
    Blocks.get]
  have hRemNe : Rem.terms ≠ [] := fun h => by rw [h] at hremPos; simp at hremPos
  rcases hRemHead : Rem.terms with _ | ⟨r0, rRest⟩
  · exact absurd hRemHead hRemNe
  refine wp_join0 (fun ml1 => ml1 = ml ∧ mpolyExpDivides r0.exp b0.exp = true)
    (fun _ ml1 ⟨hml1Eq, hExpDivOk⟩ => ?_) (fun Jdiv hJdiv => ?_)
  · rw [hml1Eq]; simp only [Blocks.get]; fsteps_straight
    have hldCR : loadVal ml i64 rem = some cRem := loadVal_cell64 (fperm% hflRem)
    have hldR0 : loadVal ml i64 (cRem + 0#64 * 8#64) =
        some (hsRem[0]'(by rw [hlenR, hRemHead]; simp)) := by
      have h := array64_load_idx_mp (m := ml) (a := cRem) (xs := hsRem ++ cTailR) (i := 0#64)
        (by rw [List.length_append, hlenR, hRemHead]; exact Nat.add_pos_left (Nat.succ_pos _) _)
        (fperm% hflRem)
      simp only [BitVec.toNat_ofNat, Nat.zero_mod,
        List.getElem_append_left (by rw [hlenR, hRemHead]; simp : 0 < hsRem.length)] at h; exact h
    have hdR0 : BigInt.Denotes stl (hsRem[0]'(by rw [hlenR, hRemHead]; simp)) r0.coeff := by
      have h := BigIntListDenotes.getElem hdenRem 0 (by rw [hlenR, hRemHead]; simp)
        (by simp [hRemHead])
      simpa [hRemHead, List.getElem_map] using h
    have hdBlcL : BigInt.Denotes stl blc b0.coeff := BigInt.Denotes.mono hExtL hdBlc
    refine wp_ld hldCR ?_; fsteps_straight; refine wp_ld hldR0 ?_
    fsteps_straight; refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
    refine ⟨stl, r0.coeff, b0.coeff, rvL, _, hwfL, hdR0, hdBlcL,
      by unfold optCell64; simp only [hrslNz, ↓reduceIte]; exact fperm% hml, ?_⟩
    dsimp only; intro qc rh stl1 ml1 hwf1 hExtL1 hDivRes hml1
    have hExt01 := PoolState.Extends.trans hExtL hExtL1
    unfold optCell64 at hml1; simp only [hrslNz, ↓reduceIte] at hml1
    have hml1M : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl1 ⋆
        WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
        WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆
        WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
        cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL ⋆ Eq mStatic) ml1 := by
      have h2 := sep_mono (P' := WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtL1 hw.1, hw.2⟩)
        (fperm% hml1 : (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml1)
      have h3 := sep_mono (P' := WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtL1 hw.1, hw.2⟩)
        (fperm% h2 : (WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆ _) ml1)
      exact fperm% h3
    fsteps_straight
    refine wp_join0_same (qc = 0#64 ∨ rh ≠ 1#64) (fun _ _ => ?_) (fun Jdf hJdf => ?_)
    · simp only [Blocks.get]; fsteps_straight
      exact wp_st_ret (hFailLoop stl1 arl dRemL dQtmpL dProdL _ _ _ rh qeL ml1
        hwf1 hExt01 hwfArL hExtArL hqeLL hConsL hml1M)
    · fbranch hqc0 hqcNz
      · fsteps_straight; exact hJdf (Or.inl hqc0)
      · have hldRs : loadVal ml1 i64 rslot = some rh := loadVal_cell64 (fperm% hml1M)
        fsteps_straight; refine wp_ld hldRs ?_
        fbranch hrhNe1 hrhEq1
        · fsteps_straight; exact hJdf (Or.inr hrhNe1)
        · rcases hDivRes with h0 | ⟨_, hdqc, hdrh⟩
          · exact absurd h0 hqcNz
          have hremMod0 : r0.coeff.emod b0.coeff = 0 :=
            (BigInt.Denotes.eq_one_iff (hdrh hrslNz).2).mp hrhEq1
          have hcoefMul : b0.coeff * (r0.coeff.ediv b0.coeff) = r0.coeff := by
            rw [Int.mul_comm]; exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hremMod0)
          fsteps_straight
          refine wp_join0 (fun ml2 =>
              ∃ qeL2 : List (BitVec 32),
                qeL2.length = A.nvars ∧ qeL2.map BitVec.toNat = mpolyExpSub r0.exp b0.exp ∧
                (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl1 ⋆
                 WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
                 WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆
                 WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
                 cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆ Eq mStatic) ml2)
            (fun _ ml2 ⟨qeL2, hqeL2L, hqeL2Map, hml2⟩ => ?_) (fun Jsub hJsub => ?_)
          · simp only [Blocks.get]; fsteps_straight
            have hQtmpRaw :=
              sep_mono (P' := WithDom (FmpzMpolyRawAtCap stl1 qtmp Qp alQtmpL) dQtmpL)
                (fun _ hw => ⟨hw.1.2, hw.2⟩)
                (fperm% hml2 : (WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆ _) ml2)
            refine wp_call_spec hPush ?_; dsimp only [vals, Arg.val]
            refine ⟨stl1, arl, Qp, r0.coeff.ediv b0.coeff, alQtmpL, qeL2, dQtmpL, _,
              hwf1, hwfArL, hdqc, by rw [hqeL2L, hQpNv],
              by rw [hQpNv]; exact fperm% hQtmpRaw, ?_⟩
            dsimp only; intro rcP arP alQtmpP dQtmpP mP _ hwfArP hExtLP hConsLP
            have hExt0P := ArenaState.Extends.trans hExtArL hExtLP
            have hConsP : ar.clearRetired.Conserves arP (fun _ => False)
                (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpP k ∨ dRemL k) :=
              arena_conserves_iff (fun _ => (or_reord5_4 _ _ _ _ _).symm)
                (arena_conserves_update_left hExtArL hExtLP hwfArP
                  (arena_conserves_iff (fun _ => or_reord5_4 _ _ _ _ _) hConsL) hConsLP)
            refine ⟨fun h1 hmP => ?_, fun h0 hdEq hmP => ?_⟩
            · subst h1; fguard; fsteps_straight
              have hStepMath := mpolyDivexact_step_a hnvEq hRemNv hQpNv hcanB hcanRem
                (by rcases sep_iff.mp (fperm% hml2 :
                      (WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆ _) ml2)
                      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1)
                hu32Rem hRemHead hBHead hExpDivOk hqeL2Map hcoefMul hDivEq hOrder
              rcases hStepMath with ⟨_, _, _, hcanQp', hDivEq', hOrder', hMeasFn⟩
              let Qp' : FmpzMpoly := ⟨A.nvars,
                Qp.terms ++ [⟨r0.coeff.ediv b0.coeff, qeL2.map BitVec.toNat⟩]⟩
              rw [hQpNv] at hmP
              have hQp'At := sep_mono (P' := WithDom (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP)
                (fun _ hw => ⟨⟨hcanQp', hw.1⟩, hw.2⟩)
                (fperm% hmP : (WithDom (FmpzMpolyRawAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ _) mP)
              refine wp_join0 (fun mFail =>
                  ∃ (stF : PoolState) (arF' : ArenaState)
                    (dRemF dProdF : BitVec 64 → Prop) (PRemF PProdF : Mem 64 → Prop),
                    stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
                    ar.clearRetired.Conserves arF' (fun _ => False)
                      (fun k => dQexp k ∨ dSlot k ∨ dProdF k ∨ dQtmpP k ∨ dRemF k) ∧
                    (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                     WithDom PRemF dRemF ⋆
                     WithDom (FmpzMpolyAtCap stF qtmp Qp' alQtmpP) dQtmpP ⋆
                     WithDom PProdF dProdF ⋆
                     cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆ Eq mStatic) mFail)
                (fun _ mFail ⟨stF, arF', dRemF, dProdF, PRemF, PProdF,
                    hwfF', hExtF', hwfArF', hExtArF', hConsF', hmFail⟩ => by
                  simp only [Blocks.get]; fsteps_straight
                  exact wp_st_ret (hFailLoop stF arF' dRemF dQtmpP dProdF PRemF _ PProdF rh qeL2
                    mFail hwfF' hExtF' hwfArF' hExtArF' hqeL2L hConsF' hmFail))
                (fun Jms hJms => ?_)
              have hCtxP := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := mP) (fperm% hQp'At)
              have hProdSl := withDom_mono_pred (P' := FmpzMpolySlot prod)
                (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw))
                (fperm% hCtxP : (WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆ _) mP)
              let FrM : Mem 64 → Prop := MemDom ar.retired ⋆
                WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
                WithDom (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ cell64 rslot rh
              have hRb1 : FmpzMpolyReads stl1 mStatic bPtr B := by
                rcases hRbS with ⟨ms, hs, ha⟩; exact ⟨ms, hs, FmpzMpolyAt.mono hExt01 ha⟩
              have hPreMT : (CaPolyCtxPtrs ctx pool arena stl1 arP ⋆
                  WithDom (FmpzMpolySlot prod) dProdL ⋆ optExpArrayAt qexp B.nvars qeL2 ⋆
                  (fun mR => FmpzMpolyReads stl1 mR bPtr B ∧ (FrM ⋆ Eq mStatic) mR)) mP := by
                have h0 : ((MpolyCtxPtrs ctx pool arena stl1 arP ⋆
                    WithDom (FmpzMpolySlot prod) dProdL ⋆ optExpArrayAt qexp B.nvars qeL2) ⋆
                    (FrM ⋆ Eq mStatic)) mP := by
                  rw [← hnvEq]; dsimp only [FrM]; exact fperm% hProdSl
                have h1 := sep_mono_r
                  (Q' := fun mR => FmpzMpolyReads stl1 mR bPtr B ∧ (FrM ⋆ Eq mStatic) mR)
                  (fun mR hmR =>
                    ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                        rcases hRb1 with ⟨ms, hs, ha⟩
                        exact ⟨ms, memSub_trans hs memSub_union_right, ha⟩, hmR⟩) h0
                change (MpolyCtxPtrs ctx pool arena stl1 arP ⋆ WithDom (FmpzMpolySlot prod) dProdL ⋆
                  optExpArrayAt qexp B.nvars qeL2 ⋆ _) mP
                exact fperm% h1
              refine wp_call_spec hMulTermReads ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stl1, arP, B, r0.coeff.ediv b0.coeff, qeL2, dProdL,
                FrM ⋆ Eq mStatic, hwf1, hwfArP, hnvEq ▸ hnvALt, hdqc,
                by rw [hqeL2L, hnvEq], hPreMT, ?_⟩
              dsimp only; intro rcM stlM arM dProdM mM _ ⟨hwfM, hExt1M, hwfArM, hExtPM⟩ hConsPM
              have hExt0M := PoolState.Extends.trans hExt01 hExt1M
              have hExtAr0M := ArenaState.Extends.trans hExt0P hExtPM
              have hConsM : ar.clearRetired.Conserves arM (fun _ => False)
                  (fun k => dQexp k ∨ dSlot k ∨ dProdM k ∨ dQtmpP k ∨ dRemL k) :=
                arena_conserves_iff (fun _ => (or_reord5_3 _ _ _ _ _).symm)
                  (arena_conserves_update_left hExt0P hExtPM hwfArM
                    (arena_conserves_iff (fun _ => or_reord5_3 _ _ _ _ _) hConsP) hConsPM)
              refine ⟨fun h1 hmM => ?_, fun h0 hmM => ?_⟩
              · subst h1; fguard
                let Prod := mpolyMulTermSpec B (r0.coeff.ediv b0.coeff) (qeL2.map BitVec.toNat)
                have hProdNvLt : Prod.nvars < 2 ^ 64 := hnvEq ▸ hnvALt
                rw [← hnvEq] at hmM; dsimp only [FrM] at hmM
                have hmM' : (MpolyCtxPtrs ctx pool arena stlM arM ⋆
                    WithDom (FmpzMpolyAt stlM prod Prod) dProdM ⋆
                    optExpArrayAt qexp A.nvars qeL2 ⋆
                    ((MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
                      WithDom (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ cell64 rslot rh) ⋆
                     Eq mStatic)) mM := hmM
                obtain ⟨alProdM, hmProdCap⟩ := fmpzMpolyAt_withDom_to_cap_a hProdNvLt (fperm% hmM')
                have hRemM := sep_mono (P' := WithDom (FmpzMpolyAtCap stlM rem Rem alRemL) dRemL)
                  (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt1M hw.1, hw.2⟩)
                  (fperm% hmProdCap : (WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆ _) mM)
                have hQtmpM :=
                  sep_mono (P' := WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP)
                    (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt1M hw.1, hw.2⟩)
                    (fperm% hRemM : (WithDom (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ _) mM)
                have hu32Prod : mpolyExpsU32 Prod.terms := by
                  obtain ⟨_, _, _, _, _, _, hu32, _, _, _, _, _, _, _, _, _⟩ :=
                    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hp => hp.2)
                      (fperm% hQtmpM :
                        (WithDom (FmpzMpolyAtCap stlM prod Prod alProdM) dProdM ⋆ _) mM))
                  exact hu32
                have hNeRP : rem ≠ prod :=
                  fmpzMpolyAtCap_withDom_disj_ne (m := mM) (fperm% hQtmpM)
                have hSubPre := fmpzMpolyBinCapPre_self_left hNeRP (fperm% hQtmpM :
                  (WithDom (FmpzMpolyAtCap stlM rem Rem alRemL) dRemL ⋆
                   WithDom (FmpzMpolyAtCap stlM prod Prod alProdM) dProdM ⋆ _) mM)
                refine wp_call_spec hSubCap ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, arena, stlM, arM, Rem, Prod, alRemL, alRemL, alProdM,
                  dRemL, dRemL, dProdM, _, hwfM, hwfArM, hRemNv.trans hnvEq, fperm% hSubPre, ?_⟩
                dsimp only
                intro rcSub stlS arS alRemS dRemS mS _ hwfS hExtMS hwfArS hExtArMS hConsMS
                have hExt0S := PoolState.Extends.trans hExt0M hExtMS
                have hExtAr0S := ArenaState.Extends.trans hExtAr0M hExtArMS
                have hConsS : ar.clearRetired.Conserves arS (fun _ => False)
                    (fun k => dQexp k ∨ dSlot k ∨ dProdM k ∨ dQtmpP k ∨ dRemS k) :=
                  arena_conserves_iff (fun _ => (or_reord5_5 _ _ _ _ _).symm)
                    (arena_conserves_update_left hExtAr0M hExtArMS hwfArS
                      (arena_conserves_iff (fun _ => or_reord5_5 _ _ _ _ _) hConsM) hConsMS)
                refine ⟨fun h1 hmS => ?_, fun h0 hmS => ?_⟩
                · subst h1; fguard; fsteps_straight
                  unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hmS
                  simp only [hNeRP, ↓reduceIte] at hmS
                  have hUnpS := mpolyCtxPtrs_unpack (m := mS) (fperm% hmS)
                  have hQtmpS :=
                    sep_mono (P' := WithDom (FmpzMpolyAtCap stlS qtmp Qp' alQtmpP) dQtmpP)
                      (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
                      (fperm% hUnpS :
                        (WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP ⋆ _) mS)
                  have hProdS :=
                    sep_mono (P' := WithDom (FmpzMpolySlotCapNv prod A.nvars alProdM) dProdM)
                    (fun _ hw => ⟨by
                      have h := fmpzMpolyAtCap_to_slotCapNv hw.1
                      dsimp [Prod, mpolyMulTermSpec, mpolyCanon] at h; rwa [← hnvEq] at h, hw.2⟩)
                    (fperm% hQtmpS :
                      (WithDom (FmpzMpolyAtCap stlS prod Prod alProdM) dProdM ⋆ _) mS)
                  exact hBack (mpolyLeadMeasure (mpolySub Rem Prod)) () mS
                    (by rw [← hMeas]; exact hMeasFn hu32Prod)
                    ⟨stlS, arS, mpolySub Rem Prod, Qp', alRemS, alQtmpP, alProdM,
                     dRemS, dQtmpP, dProdM, rh, qeL2, rfl, hwfS, hExt0S, hwfArS, hExtAr0S,
                     by dsimp [mpolySub, mpolyCanon]; exact hRemNv, rfl, hqeL2L,
                     hDivEq', hOrder', hConsS, fperm% hProdS⟩
                · subst h0; fguard; fsteps_straight
                  unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hmS
                  simp only [hNeRP, ↓reduceIte] at hmS
                  have hUnpS := mpolyCtxPtrs_unpack (m := mS) (fperm% hmS)
                  have hQtmpS :=
                    sep_mono (P' := WithDom (FmpzMpolyAtCap stlS qtmp Qp' alQtmpP) dQtmpP)
                      (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
                      (fperm% hUnpS :
                        (WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP ⋆ _) mS)
                  exact hJms mS ⟨stlS, arS, dRemS, dProdM, _, _, hwfS, hExt0S, hwfArS, hExtAr0S,
                    hConsS, fperm% hQtmpS⟩
              · subst h0; fguard; fsteps_straight
                rw [← hnvEq] at hmM; dsimp only [FrM] at hmM
                have hmM' : (MpolyCtxPtrs ctx pool arena stlM arM ⋆
                    WithDom (FmpzMpolySlot prod) dProdM ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆
                    ((MemDom ar.retired ⋆ WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
                      WithDom (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ cell64 rslot rh) ⋆
                     Eq mStatic)) mM := hmM
                have hUnpM := mpolyCtxPtrs_unpack (m := mM) (fperm% hmM')
                have hQtmpM :=
                  sep_mono (P' := WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP)
                  (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt1M hw.1, hw.2⟩)
                  (fperm% hUnpM :
                    (WithDom (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ _) mM)
                exact hJms mM ⟨stlM, arM, dRemL, dProdM, _, _, hwfM, hExt0M, hwfArM, hExtAr0M,
                  hConsM, fperm% hQtmpM⟩
            · subst h0; subst dQtmpP; fguard; fsteps_straight
              rw [hQpNv] at hmP
              exact wp_st_ret (hFailLoop stl1 arP dRemL dQtmpL dProdL _ _ _ rh qeL2 mP
                hwf1 hExt01 hwfArP hExt0P hqeL2L hConsP (fperm% hmP))
          · fbranch hnvPos hnvZ
            · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
              obtain ⟨_, eR1, _, _, _, _, _, _, _, _, _, _, _, _, _, hflR1⟩ :=
                fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                  (fperm% hml1M : (WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆ _) ml1))
              have hldER1 : loadVal ml1 i64 (rem + 8#64) = some eR1 :=
                loadVal_cell64 (fperm% hflR1)
              have hldEB1 := loadVal_of_sep_eq_right (m := ml1) hldEB0 (fperm% hml1M)
              fsteps_straight; refine wp_ld hldER1 ?_; fsteps_straight; refine wp_ld hldEB1 ?_
              fsteps_straight; refine wp_call_spec hExpSub ?_; dsimp only [vals, Arg.val]
              exact divReads_focus_expSub_lead hnvALt hnvGt0 hRemNv hRemHead hb0Len hb0U32
                hExpDivOk hqeLL hldER1 hrowB0 (fperm% hml1M)
                (fun qeL2 ml2 hqeL2L hqeL2Map hml2 => by
                  fsteps_straight; exact hJsub ml2 ⟨qeL2, hqeL2L, hqeL2Map, fperm% hml2⟩)
            · have hnv0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
                rw [hnvANat] at this; exact this
              have hr0E : r0.exp = [] := List.eq_nil_of_length_eq_zero
                (((hcanRem.1 r0 (by rw [hRemHead]; exact List.mem_cons_self ..)).2.trans
                  hRemNv).trans hnv0)
              have hb0E : b0.exp = [] := List.eq_nil_of_length_eq_zero (hb0Len.trans hnv0)
              have hqeNil : qeL = [] := List.eq_nil_of_length_eq_zero (hqeLL.trans hnv0)
              fsteps_straight
              exact hJsub ml1 ⟨qeL, hqeLL, by simp [hqeNil, hr0E, hb0E, mpolyExpSub], hml1M⟩
  · fbranch hnvPos hnvZ
    · have hldER : loadVal ml i64 (rem + 8#64) = some eRem := loadVal_cell64 (fperm% hflRem)
      have hldEBL := loadVal_of_sep_eq_right (m := ml) hldEB0 (fperm% hml)
      fsteps_straight; refine wp_ld hldER ?_; fsteps_straight; refine wp_ld hldEBL ?_
      fsteps_straight; refine wp_call_spec hExpDiv ?_; dsimp only [vals, Arg.val]
      refine divReads_focus_expDiv_lead hnvALt hRemNv hRemHead hb0Len hb0U32 hldER hrowB0
        (fperm% hml) ?_
      fbranch hdiv0 hdivNz
      · fsteps_straight
        exact wp_st_ret (hFailLoop stl arl dRemL dQtmpL dProdL _ _ _ rvL qeL ml
          hwfL hExtL hwfArL hExtArL hqeLL hConsL hml)
      · have hdivT : mpolyExpDivides r0.exp b0.exp = true := by
          cases hd : mpolyExpDivides r0.exp b0.exp with
          | true => rfl
          | false => simp [hd] at hdivNz
        fsteps_straight; exact hJdiv ml ⟨rfl, hdivT⟩
    · have hnv0 : A.nvars = 0 := by
        have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
        rw [hnvANat] at this; exact this
      have hr0E : r0.exp = [] := List.eq_nil_of_length_eq_zero
        (((hcanRem.1 r0 (by rw [hRemHead]; exact List.mem_cons_self ..)).2.trans hRemNv).trans hnv0)
      have hb0E : b0.exp = [] := List.eq_nil_of_length_eq_zero (hb0Len.trans hnv0)
      fsteps_straight; exact hJdiv ml ⟨rfl, by simp [hr0E, hb0E, mpolyExpDivides]⟩

private theorem divReads_hmBin {ctx pool arena qPtr aPtr bPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {A B : FmpzMpoly} {dQ : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzMpolySlot qPtr) dQ ⋆
      (fun mR => FmpzMpolyReads st mR aPtr A ∧ FmpzMpolyReads st mR bPtr B ∧ R mR)) m) :
    (CaPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (if qPtr = aPtr then FmpzMpolyAt st qPtr A else FmpzMpolySlot qPtr) dQ ⋆
      (fun mR => (qPtr ≠ aPtr → FmpzMpolyReads st mR aPtr A) ∧
        FmpzMpolyReads st mR bPtr B ∧ R mR)) m := by
  rcases sep_iff.mp hm with ⟨mCQ, mR, hu1, hd1, hCQ, hRa, hRb, hR⟩
  rcases sep_iff.mp hCQ with ⟨mCtx, mSl, hu2, hd2, hCtx, hSlQ, hdQ⟩
  have hqNeA : qPtr ≠ aPtr := by
    rcases hRa with ⟨mSub, hsub, hAtA⟩
    obtain ⟨_, huSub, _⟩ := memSub_split hsub
    have hSlAt : (FmpzMpolySlot qPtr ⋆ FmpzMpolyAt st aPtr A) (mSl.union mSub) := by
      refine sep_iff.mpr ⟨mSl, mSub, rfl, ?_, hSlQ, hAtA⟩
      rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
      rw [inter_eq, mem_inter_iff] at hk
      have h1 : k ∈ mCQ := by rw [← hu2, union_eq, mem_union_iff]; exact Or.inr hk.1
      have h2 : k ∈ mR := by rw [huSub, union_eq, mem_union_iff]; exact Or.inl hk.2
      have h3 : k ∈ mCQ.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩
      rw [hd1] at h3; exact Std.ExtHashMap.not_mem_empty h3
    exact fmpzMpolySlot_at_ne (R := emp) (m := mSl.union mSub) (by rw [sep_emp]; exact hSlAt)
  simp only [hqNeA, ↓reduceIte]
  exact sep_iff.mpr ⟨mCQ, mR, hu1, hd1,
    sep_iff.mpr ⟨mCtx, mSl, hu2, hd2, hCtx, ⟨hSlQ, hdQ⟩⟩, fun _ => hRa, hRb, hR⟩

/-- Exact `Reads`-mode WP proof for `fmpz_mpoly_divexact` (`q` disjoint from read-only `a, b`). -/
theorem fmpz_mpoly_divexact_reads_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec) (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTermReads : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermReadsDomSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec) :
    ∀ xs m Q X, fmpzMpolyDivexactReadsSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_divexact.body xs m Q X := by
  rintro ⟨ctx, qPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, dQ, R, hwfSt, hwfAr, hnvALt, hnvEq, hm, hQ⟩
  obtain ⟨mStatic, mR0, nvQ, alQ, hRaS, hRbS, hR0, hmStat, hUnpackSlot, hUnpackFail,
    hFinishAt⟩ := mpoly_bin_reads_setup hnvALt (divReads_hmBin hm)
  obtain ⟨hcanA, hu32A, hlaLt, cA, eA, hsA, hlenA, hdenA, hldCA0, hldEA0, hldLA0, hldNvA0,
    _, _⟩ := fmpzMpolyReads_unpack hRaS
  obtain ⟨hcanB, hu32B, hlbLt, cB, eB, hsB, hlenB, hdenB, hldCB0, hldEB0, hldLB0, hldNvB0,
    hldBi0, hrowB0'⟩ := fmpzMpolyReads_unpack hRbS
  have hnvBLt : B.nvars < 2 ^ 64 := hnvEq ▸ hnvALt
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := cmd_bv64_lt56 hlaLt
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := cmd_bv64_lt56 hlbLt
  have hUnpCtx := mpolyCtxPtrs_unpack (m := m) hmStat
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hUnpCtx)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (fperm% hUnpCtx)
  have hldNvB := loadVal_of_sep_eq_right (m := m) hldNvB0 (fperm% hUnpCtx)
  have hldLenA := loadVal_of_sep_eq_right (m := m) hldLA0 (fperm% hUnpCtx)
  have hldLenB := loadVal_of_sep_eq_right (m := m) hldLB0 (fperm% hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_divexact, fmpz_mpoly_divexact_body]
  fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldNvB ?_
  have hnvEqBv : BitVec.ofNat 64 A.nvars = BitVec.ofNat 64 B.nvars := by rw [hnvEq]
  fguard
  fsteps_straight; refine wp_ld hldLenB ?_
  fbranch hlb0 hlbNz
  · fsteps_straight
    exact (hQ 0#64 st ar A dQ m (Or.inl rfl)
      ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩
      (ArenaState.Conserves.refl ar dQ)).2 rfl (hUnpackFail _ m hmStat)
  · have hBNe : B.terms ≠ [] := fun h => hlbNz (by rw [h]; rfl)
    have hBPos : 0 < B.terms.length := List.length_pos_iff.mpr hBNe
    fsteps_straight; refine wp_ld hldNvA ?_; fsteps_straight; refine wp_ld hldLenA ?_
    fbranch hla0 hlaNz
    · have hANil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hla0; rw [hlaNat] at this; exact this)
      have hAZero : A = mpolyZero A.nvars := by cases A; simp at hANil; subst hANil; rfl
      have hmSlot0 := hUnpackSlot _ m (fperm% hUnpCtx)
      obtain ⟨hnvQLt, hldNvQ, hSameNv, hDiffNv⟩ := fmpzMpolySlotCapNv_zero_reset hwfAr hnvALt
        (fperm% hmSlot0)
      have hnvQNat : (BitVec.ofNat 64 nvQ).toNat = nvQ := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvQLt]
      fsteps_straight
      refine wp_join0 (fun m1 =>
          ∃ (ar1 : ArenaState) (alloc1 : Nat) (dQ1 : BitVec 64 → Prop),
            ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dQ dQ1 ∧
            storeOk m1 i64 (qPtr + 16#64) ∧
            (FlintArenaAt arena ar1 ⋆
             WithDom (FmpzMpolyAtCap st qPtr (mpolyZero A.nvars) alloc1) dQ1 ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0)
              (storeMem m1 i64 (qPtr + 16#64) 0#64))
        (fun _ m1 ⟨ar1, alloc1, dQ1, hwf1, hExt1, hCons1, hstL, hm2⟩ => by
          simp only [Blocks.get]; fsteps_straight
          have hPost := hFinishAt st ar1 (mpolyZero A.nvars) alloc1 dQ1
            (storeMem m1 i64 (qPtr + 16#64) 0#64) hm2
          have hmul0 : mpolyMul (mpolyZero A.nvars) B = A := by
            rw [hnvEq, mpolyZero_mul (fun t ht => (hcanB.1 t ht).2), ← hnvEq, hAZero]; rfl
          refine wp_st_imm hstL ?_; fsteps_straight
          exact (hQ 1#64 st ar1 (mpolyZero A.nvars) dQ1 _ (Or.inr rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩ hCons1).1 rfl rfl hmul0 hPost)
        (fun J0 hJ0 => ?_)
      fsteps_straight; refine wp_ld hldNvQ ?_
      fbranch hnvNe hnvEqQ
      · have hneNat : nvQ ≠ A.nvars := fun h => hnvNe (by rw [h])
        obtain ⟨hs0, hs1, hs2, ar1, dQ1, hwf1, hExt1, hCons1, hmZero⟩ := hDiffNv hneNat
        have hz := hmZero st
        fsteps_straight; refine wp_st hs0 ?_; fsteps_straight; refine wp_st_imm hs1 ?_
        fsteps_straight; exact hJ0 _ ⟨ar1, 0, dQ1, hwf1, hExt1, hCons1, hs2, fperm% hz⟩
      · have heqNat : nvQ = A.nvars := by
          have := congrArg BitVec.toNat hnvEqQ; rw [hnvQNat, hnvANat] at this; exact this
        obtain ⟨hs2, hmZero⟩ := hSameNv heqNat
        have hz := hmZero st; fsteps_straight
        exact hJ0 m ⟨ar, alQ, dQ, hwfAr, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dQ, hs2, fperm% hz⟩
    · have hANe : A.terms ≠ [] := fun h => hlaNz (by rw [h]; rfl)
      have h4nvLt : 4 * A.nvars < 2 ^ 64 := (fmpzMpolyReads_nvars_lt_of_ne_nil hANe hRaS).1
      have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        loadVal_cell64 (fperm% [FlintArenaAt] hUnpCtx)
      have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar) (fperm% hUnpCtx)
      fsteps_straight; refine wp_ld hldAr ?_; fsteps_straight; refine wp_ld hldPool ?_
      fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight; refine wp_ld hldLenA ?_
      fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_opt (ArenaState.Wf.clearRetired hwfAr) (fperm% hmFrm)
        fun rem ar1 dRem alRem m1 hwf1 hExt01 hCons1 hm1O => ?_
      rw [hnvANat] at hm1O
      fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_zero_opt (st := st) hwf1 (fperm% hm1O)
        fun qtmp ar2 dQtmp alQtmp m2 hwf2 hExt12 hCons12 hm2O => ?_
      rw [hnvANat] at hm2O
      have hExt02 := ArenaState.Extends.trans hExt01 hExt12
      have hCons2 := arena_conserves_add_temp hExt01 hExt12 hwf2 hCons1 hCons12
      have hldLenB2 := loadVal_of_sep_eq_right (m := m2) hldLB0 (fperm% hm2O)
      fsteps_straight; refine wp_ld hldLenB2 ?_
      fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_opt hwf2 (fperm% hm2O)
        fun prod ar3 dProd alProd m3 hwf3 hExt23 hCons23 hm3O => ?_
      rw [hnvANat] at hm3O
      have hExt03 := ArenaState.Extends.trans hExt02 hExt23
      have hCons3 := arena_conserves_add_temp hExt02 hExt23 hwf3 hCons2 hCons23
      fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine fmpzPolyArenaAllocSpec_cell8_opt hwf3 (fperm% hm3O)
        fun rslot ar4 dSlot rVal0 m4 hwf4 hExt34 hCons34 hdSlotEq hm4O => ?_
      have hExt04 := ArenaState.Extends.trans hExt03 hExt34
      have hCons4 := arena_conserves_add_temp hExt03 hExt34 hwf4 hCons3 hCons34
      fsteps_straight
      fjoin_vars (inv := fun qexp m5 =>
        ∃ (ar5 : ArenaState) (dQexp : BitVec 64 → Prop) (qexpWs : List (BitVec 32)),
          ar5.Wf ∧ ar.clearRetired.Extends ar5 ∧
          ar.clearRetired.Conserves ar5 (fun _ => False)
            (fun k => dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k) ∧
          (A.nvars = 0 → qexp = 0#64 ∧ qexpWs = [] ∧ dQexp = (fun _ => False)) ∧
          (0 < A.nvars → qexp ≠ 0#64 → qexpWs.length = A.nvars ∧
            dQexp = inRange qexp (4 * A.nvars)) ∧
          (FlintArenaAt arena ar5 ⋆
           OptDom qexp (optExpArrayAt qexp A.nvars qexpWs) dQexp ⋆
           OptDom rslot (cell64 rslot rVal0) dSlot ⋆
           OptDom prod (FmpzMpolySlotCapNv prod A.nvars alProd) dProd ⋆
           OptDom qtmp (FmpzMpolyAtCap st qtmp (mpolyZero A.nvars) alQtmp) dQtmp ⋆
           OptDom rem (FmpzMpolySlotCapNv rem A.nvars alRem) dRem ⋆
           MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           BiPool.At pool st ⋆ Eq mStatic) m5)
      · rintro ⟨ar5, dQexp, qexpWs, hwf5, hExt05, hCons5, hqe0, hqePos, hm5O⟩
        fsteps_straight
        refine wp_join0_same (rem = 0#64 ∨ qtmp = 0#64 ∨ prod = 0#64 ∨
            rslot = 0#64 ∨ (0 < A.nvars ∧ qexp = 0#64)) (fun _ _ => ?_) (fun Joom hJoom => ?_)
        · simp only [Blocks.get]; fsteps_straight
          exact wp_st_ret (divReads_fail_alloc hwf5 hExt05 hCons5 hUnpackFail (fperm% hm5O)
            ((hQ 0#64 st ar A dQ _ (Or.inl rfl)
              ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩
              (ArenaState.Conserves.refl ar dQ)).2 rfl))
        · fbranch hrem0 hremNz
          · fsteps_straight; exact hJoom (Or.inl hrem0)
          · fbranch hqtmp0 hqtmpNz
            · fsteps_straight; exact hJoom (Or.inr (Or.inl hqtmp0))
            · fbranch hprod0 hprodNz
              · fsteps_straight; exact hJoom (Or.inr (Or.inr (Or.inl hprod0)))
              · fbranch hrsl0 hrslNz
                · fsteps_straight; exact hJoom (Or.inr (Or.inr (Or.inr (Or.inl hrsl0))))
                · fsteps_straight
                  refine wp_join0 (fun m5' => m5' = m5 ∧ (0 < A.nvars → qexp ≠ 0#64))
                    (fun _ m5' ⟨hm5'Eq, hqexpOk⟩ => ?_) (fun Jgo hJgo => ?_)
                  · rw [hm5'Eq]; simp only [Blocks.get]; fsteps_straight
                    have hRemU := optDom_unwrap hremNz (fperm% hm5O : (OptDom rem _ dRem ⋆ _) m5)
                    have hQtmpU := optDom_unwrap hqtmpNz
                      (fperm% hRemU : (OptDom qtmp _ dQtmp ⋆ _) m5)
                    have hProdU := optDom_unwrap hprodNz
                      (fperm% hQtmpU : (OptDom prod _ dProd ⋆ _) m5)
                    have hSlotU := optDom_unwrap hrslNz
                      (fperm% hProdU : (OptDom rslot _ dSlot ⋆ _) m5)
                    have hqeLen5 : qexpWs.length = A.nvars := by
                      by_cases hnv : A.nvars = 0
                      · rw [(hqe0 hnv).2.1, hnv]; rfl
                      · exact (hqePos (Nat.pos_of_ne_zero hnv) (hqexpOk (Nat.pos_of_ne_zero hnv))).1
                    have hQexpU : (optExpArrayAt qexp A.nvars qexpWs ⋆
                        WithDom (cell64 rslot rVal0) dSlot ⋆
                        WithDom (FmpzMpolySlotCapNv prod A.nvars alProd) dProd ⋆
                        WithDom (FmpzMpolyAtCap st qtmp (mpolyZero A.nvars) alQtmp) dQtmp ⋆
                        WithDom (FmpzMpolySlotCapNv rem A.nvars alRem) dRem ⋆
                        FlintArenaAt arena ar5 ⋆ MemDom ar.retired ⋆
                        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                        Eq mStatic) m5 := by
                      by_cases hnv : A.nvars = 0
                      · have hq0 := (hqe0 hnv).1
                        have hrest := optDom_nil_elim (by rw [← hq0]; exact fperm% hSlotU :
                          (OptDom 0#64 (optExpArrayAt qexp A.nvars qexpWs) dQexp ⋆ _) m5)
                        rw [show optExpArrayAt qexp A.nvars qexpWs = emp from by
                              unfold optExpArrayAt; simp only [hnv, ↓reduceIte], emp_sep]
                        exact fperm% hrest
                      · have hqNz := hqexpOk (Nat.pos_of_ne_zero hnv)
                        have h0 := optDom_unwrap hqNz (fperm% hSlotU : (OptDom qexp _ dQexp ⋆ _) m5)
                        exact fperm% (sep_mono (P' := optExpArrayAt qexp A.nvars qexpWs)
                          (fun _ hw => hw.1) h0)
                    have hdSlot5 : dSlot = inRange rslot 8 := hdSlotEq hrslNz
                    have hdQexp5 : dQexp = (if A.nvars = 0 then (fun _ => False)
                        else inRange qexp (4 * A.nvars)) := by
                      by_cases hnv : A.nvars = 0
                      · simp only [hnv, ↓reduceIte]; exact (hqe0 hnv).2.2
                      · simp only [hnv, ↓reduceIte]
                        exact (hqePos (Nat.pos_of_ne_zero hnv) (hqexpOk (Nat.pos_of_ne_zero hnv))).2
                    have hSlotCell := sep_mono (P' := cell64 rslot rVal0) (fun _ hw => hw.1)
                      (fperm% hQexpU : (WithDom (cell64 rslot rVal0) dSlot ⋆ _) m5)
                    have hRemSl := withDom_mono_pred (P' := FmpzMpolySlot rem)
                      (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw))
                      (fperm% hSlotCell :
                        (WithDom (FmpzMpolySlotCapNv rem A.nvars alRem) dRem ⋆ _) m5)
                    let FrSet : Mem 64 → Prop := MemDom ar.retired ⋆
                      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                      WithDom (FmpzMpolyAtCap st qtmp (mpolyZero A.nvars) alQtmp) dQtmp ⋆
                      WithDom (FmpzMpolySlotCapNv prod A.nvars alProd) dProd ⋆
                      cell64 rslot rVal0 ⋆ optExpArrayAt qexp A.nvars qexpWs
                    have hPreSet : (FlintArenaAt arena ar5 ⋆ WithDom (FmpzMpolySlot rem) dRem ⋆
                        (fun mR => FmpzMpolyReads st mR aPtr A ∧ (FrSet ⋆ Eq mStatic) mR)) m5 := by
                      have h0 : ((FlintArenaAt arena ar5 ⋆ WithDom (FmpzMpolySlot rem) dRem) ⋆
                          (FrSet ⋆ Eq mStatic)) m5 := by
                        dsimp only [FrSet]; exact fperm% hRemSl
                      have h1 := sep_mono_r
                        (Q' := fun mR => FmpzMpolyReads st mR aPtr A ∧ (FrSet ⋆ Eq mStatic) mR)
                        (fun mR hmR =>
                          ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                              rcases hRaS with ⟨ms, hs, ha⟩
                              exact ⟨ms, memSub_trans hs memSub_union_right, ha⟩, hmR⟩) h0
                      exact fperm% h1
                    refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val]
                    refine ⟨st, ar5, A, dRem, FrSet ⋆ Eq mStatic, hwfSt, hwf5, hnvALt, hPreSet, ?_⟩
                    dsimp only; intro rcSet ar6 dRem6 m6 _ hwf6 hExt56 hCons56
                    have hExt06 := ArenaState.Extends.trans hExt05 hExt56
                    have hCons6 : ar.clearRetired.Conserves ar6 (fun _ => False)
                        (fun k => dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem6 k) :=
                      arena_conserves_iff (fun _ => (or_reord5_5 _ _ _ _ _).symm)
                        (arena_conserves_update_left hExt05 hExt56 hwf6
                          (arena_conserves_iff (fun _ => or_reord5_5 _ _ _ _ _) hCons5) hCons56)
                    refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
                    · subst h1; fguard; fsteps_straight
                      dsimp only [FrSet] at hm6
                      obtain ⟨alRem6, hmRemCap⟩ := fmpzMpolyAt_withDom_to_cap_a hnvALt
                        (fperm% hm6 : (WithDom (FmpzMpolyAt st rem A) dRem6 ⋆ _) m6)
                      rcases hBHead : B.terms with _ | ⟨b0, bRest⟩
                      · exact absurd hBHead hBNe
                      have hldCB6 := loadVal_of_sep_eq_right (m := m6) hldCB0 (fperm% hmRemCap)
                      have hldB06 := loadVal_of_sep_eq_right (m := m6) (hldBi0 0#64 hBPos)
                        (fperm% hmRemCap)
                      have hdBlc : BigInt.Denotes st
                          (hsB[0]'(by rw [hlenB]; exact hBPos)) b0.coeff := by
                        have h := BigIntListDenotes.getElem hdenB 0 (by rw [hlenB]; exact hBPos)
                          (by simp [hBHead])
                        simpa [hBHead, List.getElem_map] using h
                      have hrowB0 : Array32Reads mStatic eB (b0.exp.map (BitVec.ofNat 32)) := by
                        have h := hrowB0' hnvBLt 0#64 hBPos
                        simpa [hBHead] using h
                      refine wp_ld hldCB6 ?_; fsteps_straight; refine wp_ld hldB06 ?_
                      fsteps_straight
                      refine wp_loop_group
                        (divReadsLoopInv ctx pool arena rem qtmp prod rslot qexp st ar A B b0
                          dQexp dSlot mStatic)
                        (fun J meas _ ml hBack hInv => ?_)
                        (fun J hJ => ?_)
                      · simp only [Blocks.get]; fsteps_straight
                        rcases hInv with ⟨stl, arl, Rem, Qp, alRemL, alQtmpL, alProdL,
                          dRemL, dQtmpL, dProdL, rvL, qeL, hMeas, hwfL, hExtL, hwfArL, hExtArL,
                          hRemNv, hQpNv, hqeLL, hDivEq, hOrder, hConsL, hml⟩
                        have hcanRem : mpolyIsCanonical Rem := by
                          rcases sep_iff.mp (fperm% hml :
                              (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml)
                            with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
                        obtain ⟨cRem, eRem, hsRem, cTailR, eTailR, _, hu32Rem, _, hlenR, halR, hltR,
                          _, _, hdenRem, _, hflRem⟩ :=
                          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                            (fperm% hml :
                              (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml))
                        have hldRemLen : loadVal ml i64 (rem + 16#64) =
                            some (BitVec.ofNat 64 Rem.terms.length) :=
                          loadVal_cell64 (fperm% hflRem)
                        have hRemLenNat : (BitVec.ofNat 64 Rem.terms.length).toNat =
                            Rem.terms.length :=
                          cmd_bv64_lt56
                            (Nat.lt_of_le_of_lt (hlenR ▸ halR ▸ Nat.le_add_right _ _) hltR)
                        refine wp_ld hldRemLen ?_
                        fbranch hremPos hremZero
                        · exact divexact_reads_step_wp (aPtr := aPtr) hExpDiv hDivMod hExpSub hPush
                            hMulTermReads hSubCap hnvEq hnvALt h4nvLt hcanB hu32B hBHead hRbS hldEB0
                            hrowB0 hrslNz hdSlot5 hdQexp5 hdBlc hMeas hwfL hExtL hwfArL hExtArL
                            hRemNv hQpNv hqeLL hDivEq hOrder hConsL hcanRem hu32Rem hlenR hdenRem
                            (fperm% hflRem) hml hremPos hUnpackFail hBack
                            (fun stl' m' h1 h2 => (hQ 0#64 stl' ar A dQ m' (Or.inl rfl)
                              ⟨h1, h2, hwfAr, ArenaState.Extends.refl ar⟩
                              (ArenaState.Conserves.refl ar dQ)).2 rfl)
                        · have hRemNil : Rem.terms = [] := List.eq_nil_of_length_eq_zero (by
                            have : BitVec.ofNat 64 Rem.terms.length = 0#64 :=
                              BitVec.eq_of_toNat_eq (by simpa using hremZero)
                            have h1 := congrArg BitVec.toNat this
                            rw [hRemLenNat] at h1; exact h1)
                          have hRemZ : Rem = mpolyZero A.nvars := by
                            cases Rem; simp at hRemNil hRemNv; subst hRemNil; subst hRemNv; rfl
                          have hMulEqA : mpolyMul Qp B = A := by
                            have hcanQB : mpolyIsCanonical (mpolyMul Qp B) :=
                              mpolyMul_isCanonical
                                (fun t ht => by
                                  rcases sep_iff.mp (fperm% hml :
                                      (WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆ _) ml)
                                    with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact (ha.1.1 t ht).2)
                                (fun t ht => (hcanB.1 t ht).2) (hQpNv.trans hnvEq)
                            rw [hRemZ, ← hQpNv] at hDivEq
                            have h1 : mpolyAdd (mpolyMul Qp B) (mpolyZero Qp.nvars) =
                                mpolyMul Qp B := mpolyAdd_zero hcanQB
                            rw [h1] at hDivEq; exact hDivEq
                          have hd1 := withDom_sep_to_memDom (fperm% hml :
                            (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml)
                          have hd2 := withDom_sep_to_memDom (fperm% hd1 :
                            (WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆ _) ml)
                          have hd3 := cell64_to_memDom_inRange (fperm% hd2 :
                            (cell64 rslot rvL ⋆ _) ml)
                          rw [← hdSlot5] at hd3
                          have hd4 := optExpArrayAt_to_memDom hqeLL h4nvLt (fperm% hd3 :
                            (optExpArrayAt qexp A.nvars qeL ⋆ _) ml)
                          rw [← hdQexp5] at hd4
                          have hmA := memDom_merge (fperm% hd4 :
                            (MemDom dProdL ⋆ MemDom dRemL ⋆ _) ml)
                          have hmB := memDom_merge (fperm% hmA :
                            (MemDom dSlot ⋆ MemDom (fun k => dProdL k ∨ dRemL k) ⋆ _) ml)
                          have hmC := memDom_merge (fperm% hmB :
                            (MemDom dQexp ⋆ MemDom (fun k => dSlot k ∨ dProdL k ∨ dRemL k) ⋆ _) ml)
                          let dDead : BitVec 64 → Prop :=
                            fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dRemL k
                          have hConsDead : ar.clearRetired.Conserves arl (fun _ => False)
                              (fun k => dQtmpL k ∨ dDead k) :=
                            arena_conserves_iff (fun _ => or_reord5_4 _ _ _ _ _) hConsL
                          obtain ⟨hnvQLt, halQLt, hQpLenLt, hldNvQ, hldAlQ, hldLenQtmp, hSteal,
                            hFitSet⟩ := mpoly_reads_writeback_prep (dDead := dDead) (mEnd := ml)
                              hwfL hwfArL hExtArL hConsDead hUnpackSlot hFinishAt
                              (by dsimp only [dDead]; exact fperm% hmC)
                          have hnvQNat : (BitVec.ofNat 64 nvQ).toNat = nvQ := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvQLt]
                          have halQNat : (BitVec.ofNat 64 alQ).toNat = alQ := cmd_bv64_lt56 halQLt
                          have hQpLenNat : (BitVec.ofNat 64 Qp.terms.length).toNat =
                              Qp.terms.length := cmd_bv64_lt56 hQpLenLt
                          fsteps_straight
                          refine wp_join0_same (nvQ ≠ A.nvars ∨ alQ < Qp.terms.length)
                            (fun _ _ => ?_) (fun Jst hJst => ?_)
                          · simp only [Blocks.get]; fsteps_straight
                            rcases hSteal with ⟨cT', eT', ar', dQ', h0, h1, h2, h3, _, hs0, hs1,
                              hs2, hs3, hs4, hwf', hExt', hCons', hmPost⟩
                            rw [hQpNv] at hmPost
                            refine wp_ld h0 ?_; refine wp_st hs0 ?_; fsteps_straight
                            refine wp_ld h1 ?_; fsteps_straight; refine wp_st hs1 ?_
                            fsteps_straight; refine wp_ld h2 ?_; fsteps_straight
                            refine wp_st hs2 ?_; fsteps_straight; refine wp_ld h3 ?_
                            fsteps_straight; refine wp_st hs3 ?_; fsteps_straight
                            refine wp_st hs4 ?_; fsteps_straight
                            exact (hQ 1#64 stl ar' Qp dQ' _ (Or.inr rfl)
                              ⟨hwfL, hExtL, hwf', hExt'⟩ hCons').1 rfl hQpNv hMulEqA hmPost
                          · fsteps_straight; refine wp_ld hldNvQ ?_
                            fbranch hnvQ_eq hnvQ_ne
                            · have hnvQEqNat : nvQ = A.nvars := by
                                have := congrArg BitVec.toNat hnvQ_eq; rw [hnvQNat, hnvANat] at this
                                exact this
                              fsteps_straight; refine wp_ld hldAlQ ?_
                              fsteps_straight; refine wp_ld hldLenQtmp ?_
                              fbranch halGe halLt
                              · have halGeNat : Qp.terms.length ≤ alQ := by
                                  rw [halQNat, hQpLenNat] at halGe; exact halGe
                                fsteps_straight; refine wp_call_spec hSet ?_
                                dsimp only [vals, Arg.val]
                                exact hFitSet (hnvQEqNat.trans hQpNv.symm) halGeNat _ _
                                  (fun mSet hstTop hmRel => by
                                    fsteps_straight; refine wp_st hstTop ?_; fsteps_straight
                                    exact (hQ 1#64 stl ar Qp dQ _ (Or.inr rfl)
                                      ⟨hwfL, hExtL, hwfAr, ArenaState.Extends.refl ar⟩
                                      (ArenaState.Conserves.refl ar dQ)).1 rfl hQpNv hMulEqA hmRel)
                              · fsteps_straight
                                exact hJst (Or.inr
                                  (by rw [halQNat, hQpLenNat] at halLt; exact halLt))
                            · fsteps_straight; exact hJst (Or.inl (fun h => hnvQ_ne (by rw [h])))
                      · fsteps_straight
                        exact hJ (mpolyLeadMeasure A) () m6 ⟨st, ar6, A, mpolyZero A.nvars,
                          alRem6, alQtmp, alProd, dRem6, dQtmp, dProd, rVal0, qexpWs, rfl, hwfSt,
                          PoolState.Extends.refl st, hwf6, hExt06, rfl, rfl, hqeLen5,
                          by rw [hnvEq, mpolyZero_mul (fun t ht => (hcanB.1 t ht).2), ← hnvEq]
                             exact mpolyZero_add hcanA,
                          (fun _ h => by cases h), hCons6, fperm% hmRemCap⟩
                    · subst h0; fguard; fsteps_straight
                      dsimp only [FrSet] at hm6
                      exact wp_st_ret (divReads_fail_loop h4nvLt hdSlot5 hdQexp5 hwf6 hExt06
                        hqeLen5 hCons6 hUnpackFail (fperm% hm6)
                        ((hQ 0#64 st ar A dQ _ (Or.inl rfl)
                          ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩
                          (ArenaState.Conserves.refl ar dQ)).2 rfl))
                  · fbranch hnvPos hnvZ
                    · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
                      fbranch hqe0' hqeNz'
                      · fsteps_straight
                        exact hJoom (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnvGt0, hqe0'⟩))))
                      · fsteps_straight; exact hJgo m5 ⟨rfl, fun _ => hqeNz'⟩
                    · have hnv0 : A.nvars = 0 := by
                        have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
                        rw [hnvANat] at this; exact this
                      fsteps_straight
                      exact hJgo m5 ⟨rfl, fun h => absurd (hnv0 ▸ h) (Nat.lt_irrefl 0)⟩
      · fbranch hnvPos hnvZ
        · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
          have h4nvBv : (BitVec.ofNat 64 A.nvars * (4 : BitVec 64)).toNat = 4 * A.nvars := by
            rw [BitVec.toNat_mul, hnvANat, show (4 : BitVec 64).toNat = 4 from rfl,
              Nat.mul_comm, Nat.mod_eq_of_lt h4nvLt]
          have halEq : ((if (BitVec.ofNat 64 A.nvars * (4 : BitVec 64)).toNat = 0 then 8
              else (BitVec.ofNat 64 A.nvars * (4 : BitVec 64)).toNat) + 7) / 8 * 8 =
              ((4 * A.nvars + 7) / 8) * 8 := by
            rw [h4nvBv]
            simp only [Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 4) hnvGt0), ↓reduceIte]
          fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨ar4, _, hwf4, fperm% hm4O, ?_⟩
          dsimp only; intro qexp m5 hAlloc5
          rcases hAlloc5 with ⟨rfl, hm5⟩ | ⟨hqeEq, hqeNz, _, hwf5b, hExt45b, hm5⟩
          · fsteps_straight
            have hNil := optDom_nil (P := optExpArrayAt 0#64 A.nvars []) hm5
            exact hJ 0#64 m5 ⟨ar4, fun _ => False, [], hwf4, hExt04,
              arena_conserves_iff (fun _ => by simp) hCons4,
              fun h => absurd h (Nat.ne_of_gt hnvGt0), fun _ h => absurd rfl h, fperm% hNil⟩
          · rw [halEq] at hwf5b hExt45b hm5
            obtain ⟨ar5, qexpWs, hwf5, hExt45, hwsL, hCons45, hm5A⟩ :=
              arena_alloc_exp_pack (m := m5) hnvGt0 h4nvLt hqeEq hwf5b hExt45b (fperm% hm5)
            have hnvNe0 : A.nvars ≠ 0 := Nat.ne_of_gt hnvGt0
            have hm5W := sep_mono (P := array (t := i32) qexp qexpWs)
              (P' := WithDom (optExpArrayAt qexp A.nvars qexpWs) (inRange qexp (4 * A.nvars)))
              (fun _ ha => ⟨by unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]; exact ha, by
                rw [← hwsL]
                exact region_to_memDom (Nat.le_of_lt (hwsL.symm ▸ h4nvLt))
                  (array_bits_to_region (b := 4) (Nat.le_of_lt (hwsL.symm ▸ h4nvLt)) ha)⟩)
              (fperm% hm5A : (array (t := i32) qexp qexpWs ⋆ _) m5)
            fsteps_straight
            exact hJ qexp m5 ⟨ar5, inRange qexp (4 * A.nvars), qexpWs, hwf5,
              ArenaState.Extends.trans hExt04 hExt45,
              arena_conserves_add_temp hExt04 hExt45 hwf5 hCons4 hCons45,
              fun h => absurd h hnvNe0, fun _ _ => ⟨hwsL, rfl⟩,
              by have h := optDom_some hqeNz hm5W; exact fperm% h⟩
        · have hnv0 : A.nvars = 0 := by
            have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
            rw [hnvANat] at this; exact this
          fsteps_straight
          exact hJ 0#64 m4 ⟨ar4, fun _ => False, [], hwf4, hExt04,
            arena_conserves_iff (by intro k; simp) hCons4,
            fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd (hnv0 ▸ h) (Nat.lt_irrefl 0),
            by have h := optDom_nil (P := optExpArrayAt 0#64 A.nvars []) hm4O; exact fperm% h⟩

#assert_std3 fmpz_mpoly_mul_reads_wp
#assert_std3 fmpz_mpoly_mul_ca_wp
#assert_std3 fmpz_mpoly_divexact_reads_wp

end

end LeanQbe.T.Examples.Flint.Proofs
