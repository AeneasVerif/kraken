/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarScale
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
import LeanQbe.T.Logic.Bytes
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Layer 5 Constructors & Shared Helpers (`49`–`50`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `49`–`50` of `Flint/Src/Qqbar.lean` plus shared unary/ctx helpers:
* `qqbar_root_of_unity`, `qqbar_sqrt_ui`.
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
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_store2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {ctx v1 v2 : BitVec 64} {k : Expr Val Cont rs}
    (h1 : storeOk m i64 (ctx + 8#64))
    (h2 : storeOk (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64))
    (hk : wp Γ Q X k (storeMem (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) v2)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p1 =>
      .store (t := i64) (Arg.var v1) (Arg.var p1.1)
        (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p2 =>
        .store (t := i64) (Arg.var v2) (Arg.var p2.1) k)) m := by
  fsteps_straight; exact ⟨h1, by fsteps_straight; exact ⟨h2, hk⟩⟩

public section

/-! ## 0. Reusable Pure Math & Heap Helpers (Shared with `QqbarOps`) -/

theorem q_qqbarIsoAt_len_ge2 {P : FmpzPoly} {z : CComplex}
    (hnorm : zPolyIsNormal P) (hne : P ≠ []) (hroot : evalZPolyC P z = (0, 0)) :
    2 ≤ P.length := by
  cases P with
  | nil => exact absurd rfl hne
  | cons c cs =>
    cases cs with
    | cons _ _ => simp
    | nil =>
      exfalso
      have hcNe : c ≠ 0 := by simpa using zPolyIsNormal_last_ne_zero hnorm (by simp)
      rw [evalZPolyC_eq_evalZPolyComplex] at hroot
      change CComplex.ofRat (c : Rat) + z * 0 = (0 : CComplex) at hroot
      have hre : CReal.ofRat (c : Rat) = CReal.ofRat 0 := by
        have := congrArg Prod.fst hroot
        change CReal.ofRat (c : Rat) + (z.1 * 0 - z.2 * 0) = 0 at this; grind
      exact hcNe (Rat.intCast_inj.mp (show (c : Rat) = ((0 : Int) : Rat) from
        CReal.ofRat_inj.mp hre))

theorem q_spec_arbVal_neg_neg (a : ArbVal) : (Spec.ArbVal.neg (Spec.ArbVal.neg a)) = a := by
  cases a with
  | indet => rfl
  | ball b => cases b with | mk mid rad hr => simp [Spec.ArbVal.neg, RatBall.neg]

theorem q_spec_arbVal_neg_contains_iff {a : ArbVal} {x : CReal} :
    (Spec.ArbVal.neg a).contains x ↔ a.contains (-x) := by
  cases a with
  | indet => exact Iff.rfl
  | ball b =>
    unfold ArbVal.contains Spec.ArbVal.neg
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : CReal.inBall (-x) b.neg.neg := CReal.inBall_neg h
      have hb : b.neg.neg = b := by cases b; simp [RatBall.neg]
      rwa [hb] at h2
    · have h2 : CReal.inBall (-(-x)) b.neg := CReal.inBall_neg h
      rwa [show -(-x) = x by grind] at h2

theorem q_acbVal_neg_contains_iff {v : AcbVal} {w : CComplex} :
    AcbVal.contains w (Spec.ArbVal.neg v.1, Spec.ArbVal.neg v.2) ↔
    AcbVal.contains (-w.1, -w.2) v :=
  ⟨fun ⟨h1, h2⟩ => ⟨q_spec_arbVal_neg_contains_iff.mp h1, q_spec_arbVal_neg_contains_iff.mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨q_spec_arbVal_neg_contains_iff.mpr h1, q_spec_arbVal_neg_contains_iff.mpr h2⟩⟩

theorem q_acbVal_conj_contains_iff {v : AcbVal} {w : CComplex} :
    AcbVal.contains w (v.1, Spec.ArbVal.neg v.2) ↔ AcbVal.contains (w.1, -w.2) v :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, q_spec_arbVal_neg_contains_iff.mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨h1, q_spec_arbVal_neg_contains_iff.mpr h2⟩⟩

theorem q_arbVal_point_eq {q : Rat} {x : CReal}
    (hx : (ArbVal.ball (RatBall.point q)).contains x) : x = CReal.ofRat q := by
  obtain ⟨hlo, hhi⟩ := hx
  change CReal.ofRat (q - 0) ≤ x at hlo; change x ≤ CReal.ofRat (q + 0) at hhi
  rw [show q - 0 = q by grind] at hlo; rw [show q + 0 = q by grind] at hhi
  exact CReal.le_antisymm hhi hlo

theorem q_clamp_prec_le_max (wp : BitVec 64) :
    (if arbPrecMax < wp.toNat then BitVec.ofNat 64 arbPrecMax else wp).toNat ≤ arbPrecMax := by
  split
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold arbPrecMax; decide)]; exact Nat.le_refl _
  · omega

theorem q_isCyclotomic_ne_nil {n : Nat} {Phi : FmpzPoly}
    (hcyc : IsCyclotomic n Phi) (hn : 1 ≤ n) : Phi ≠ [] := by
  obtain ⟨phi, hfam, rfl⟩ := hcyc; intro hnil
  have hprod := hfam.2.2 n hn
  cases n with
  | zero => omega
  | succ m =>
    unfold zPolyDivisorProd zPolyDivisorProdAux at hprod
    simp only [Nat.mod_self, ↓reduceIte, hnil, zPolyZero_mul] at hprod
    cases m <;> simp [zPolyXnMinusOne] at hprod

theorem q_pow_one_unit (n : Nat) : cComplexPow (1, 0) n = (1, 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold cComplexPow; rw [ih]; apply Prod.ext
    · change (1 : CReal) * 1 - 0 * 0 = 1; grind
    · change (1 : CReal) * 0 + 0 * 1 = 0; grind

theorem q_pow_neg_one_even (g : Nat) : cComplexPow (-1, 0) (2 * g) = (1, 0) := by
  rw [cComplexPow_eq_cPow]
  have h2 : ((-1, 0) : CComplex) ^ 2 = (1, 0) := by
    apply Prod.ext
    · change (-1 : CReal) * ((-1 : CReal) * 1 - 0 * 0) - 0 * _ = 1; grind
    · change (-1 : CReal) * ((-1 : CReal) * 0 + 0 * 1) + 0 * _ = 0; grind
  induction g with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    change CComplex.cPow (-1, 0) (2 * k + 2) = (1, 0); rw [CComplex.cPow_add]
    change ((-1, 0) : CComplex) ^ (2 * k) * ((-1, 0) : CComplex) ^ 2 = (1, 0)
    rw [ih, h2]; change (1 : CComplex) * 1 = 1; grind

theorem q_pow_pm_i_mult4 (s : Bool) (g : Nat) :
    cComplexPow (0, if s then (1 : CReal) else -1) (4 * g) = (1, 0) := by
  rw [cComplexPow_eq_cPow]
  let z : CComplex := (0, if s then (1 : CReal) else -1)
  have hz2 : z * z = (-1, 0) := by
    cases s
    · apply Prod.ext
      · change (0 : CReal) * 0 - (-1) * (-1) = -1; grind
      · change (0 : CReal) * (-1) + (-1) * 0 = 0; grind
    · apply Prod.ext
      · change (0 : CReal) * 0 - 1 * 1 = -1; grind
      · change (0 : CReal) * 1 + 1 * 0 = 0; grind
  have hz4 : z ^ 4 = (1, 0) := by
    change z * (z * (z * (z * 1))) = (1, 0)
    have h1 : z * (z * (z * (z * 1))) = (z * z) * (z * z) := by grind
    rw [h1, hz2]; apply Prod.ext
    · change (-1 : CReal) * (-1) - 0 * 0 = 1; grind
    · change (-1 : CReal) * 0 + 0 * (-1) = 0; grind
  induction g with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega]
    change CComplex.cPow z (4 * k + 4) = (1, 0); rw [CComplex.cPow_add]
    change z ^ (4 * k) * z ^ 4 = (1, 0); rw [ih, hz4]; change (1 : CComplex) * 1 = 1; grind

theorem q_root_of_unity_gcd_props {up q : Nat} (hq : 0 < q) (hup : up < q) :
    let g := Nat.gcd up q
    let pr := up / g
    let qr := q / g
    1 ≤ g ∧ g ≤ q ∧ qr * g = q ∧ pr < qr ∧ Nat.gcd pr qr = 1 ∧
      (qr ≠ 1 → 2 ≤ qr ∧ 1 ≤ pr) := by
  dsimp only
  let g := Nat.gcd up q
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_right up hq
  have hgLe : g ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right up q)
  have hmulQ : q / g * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right up q)
  have hmulU : up / g * g = up := Nat.div_mul_cancel (Nat.gcd_dvd_left up q)
  have hprLt : up / g < q / g := by
    by_cases hge : q / g ≤ up / g
    · have := Nat.mul_le_mul_right g hge; omega
    · omega
  have hcop : Nat.gcd (up / g) (q / g) = 1 := by
    let d := Nat.gcd (up / g) (q / g)
    have hdU : d * g ∣ up := hmulU ▸ Nat.mul_dvd_mul_right (Nat.gcd_dvd_left (up / g) (q / g)) g
    have hdQ : d * g ∣ q := hmulQ ▸ Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (up / g) (q / g)) g
    have hle : d * g ≤ g := Nat.le_of_dvd hgPos (Nat.dvd_gcd hdU hdQ)
    have hqrP : 0 < q / g := by
      cases h : q / g with | zero => rw [h, Nat.zero_mul] at hmulQ; omega | succ _ => omega
    have hdPos : 0 < d := Nat.gcd_pos_of_pos_right _ hqrP
    by_cases h1 : d = 1
    · exact h1
    · have := Nat.mul_le_mul_right g (show 2 ≤ d by omega); omega
  refine ⟨by omega, hgLe, hmulQ, hprLt, hcop, fun hne1 => ?_⟩
  have hqrPos : 1 ≤ q / g := by
    cases h : q / g with | zero => rw [h, Nat.zero_mul] at hmulQ; omega | succ _ => omega
  have hprNe0 : up / g ≠ 0 := fun h0 => by
    rw [h0, Nat.gcd_zero_left] at hcop; exact hne1 hcop
  change 2 ≤ q / g ∧ 1 ≤ up / g
  have hne1' : q / g ≠ 1 := hne1
  exact ⟨by omega, Nat.pos_of_ne_zero hprNe0⟩

theorem q_bigRat_mkNorm_coprime {pr qr : Nat} (hqr : 1 ≤ qr) (hcop : Nat.gcd pr qr = 1)
    (hqrNe : (qr : Int) ≠ 0) :
    BigRat.mkNorm (pr : Int) (qr : Int) hqrNe = BigRat.ofRat ((pr : Rat) / (qr : Rat)) := by
  have hmk : (BigRat.mkNorm (pr : Int) (qr : Int) hqrNe).num = (pr : Int) ∧
      (BigRat.mkNorm (pr : Int) (qr : Int) hqrNe).den = qr := by
    unfold BigRat.mkNorm
    have hnn : ¬ ((qr : Int) < 0) := by omega
    simp only [hnn, ↓reduceIte, Int.natAbs_natCast, hcop, Nat.div_one]
    exact ⟨Int.tdiv_one _, trivial⟩
  have hrat : (BigRat.mkNorm (pr : Int) (qr : Int) hqrNe).toRat = (pr : Rat) / (qr : Rat) := by
    let r := BigRat.mkNorm (pr : Int) (qr : Int) hqrNe
    have h1 := (Rat.mkRat_self r.toRat).symm
    rw [Rat.mkRat_eq_div] at h1
    have hnum : r.toRat.num = (pr : Int) := hmk.1
    have hden : r.toRat.den = qr := hmk.2
    rw [hnum, hden, Rat.intCast_natCast] at h1; exact h1
  rw [← hrat, BigRat.ofRat_toRat]

theorem q_dyadicVal_1_se1 : dyadicVal 1 (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 2 := by
  rw [show (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 from by decide]; unfold dyadicVal; simp

theorem q_sqrt_ui_perfect {s n : Nat} (hsq : s * s = n) :
    (CReal.ofRat (s : Rat), (0 : CReal)) = (cSqrt (CReal.ofRat (n : Rat)), 0) := by
  have hsNn : (0 : CReal) ≤ CReal.ofRat (s : Rat) := (CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have hnNn : (0 : CReal) ≤ CReal.ofRat (n : Rat) := (CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg
  have hmul : CReal.ofRat (s : Rat) * CReal.ofRat (s : Rat) = CReal.ofRat (n : Rat) := by
    rw [← CReal.ofRat_mul, ← Rat.natCast_mul, hsq]
  exact congrArg (fun x => (x, (0 : CReal)))
    (CReal.eq_of_sq_eq hsNn (cSqrt_nonneg _) (hmul.trans (cSqrt_mul_self hnNn).symm))

theorem q_neg_poly_root_iff {P Q : FmpzPoly} (hlen : Q.length = P.length)
    (hcoeff : ∀ i : Nat, i < P.length →
      Q.getD i 0 = if (P.length - 1 - i) % 2 = 1 then -P.getD i 0 else P.getD i 0)
    (w : CComplex) :
    evalZPolyC Q w = (0, 0) ↔ evalZPolyC P (-w) = (0, 0) := by
  rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex]
  have haux : ∀ (odd : Bool) (L : FmpzPoly),
      (zPolyNegArgAux odd L).length = L.length ∧
      ∀ i, i < L.length → (zPolyNegArgAux odd L).getD i 0 =
        if (i % 2 == 1) != odd then -L.getD i 0 else L.getD i 0 := by
    intro odd L; induction L generalizing odd with
    | nil => exact ⟨rfl, fun _ h => by simp at h⟩
    | cons c cs ih =>
      obtain ⟨hl, hg⟩ := ih (!odd)
      refine ⟨by simp [zPolyNegArgAux, hl], fun i hi => ?_⟩
      cases i with
      | zero => cases odd <;> rfl
      | succ j =>
        simp only [zPolyNegArgAux, List.getD_cons_succ]
        rw [hg j (by simp at hi; omega)]
        cases odd <;> simp [Nat.add_mod] <;> cases h : j % 2 <;> simp <;> omega
  have hsame : Q = zPolyNegArgAux (decide ((P.length - 1) % 2 = 1)) P := by
    obtain ⟨hl, hg⟩ := haux (decide ((P.length - 1) % 2 = 1)) P
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    have h1 := hcoeff i (by omega); have h2 := hg i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at h2
    dsimp only [Option.getD] at h1 h2; rw [h1, h2]
    have hiLe : i ≤ P.length - 1 := by omega
    have hpar : decide ((P.length - 1 - i) % 2 = 1) =
        ((i % 2 == 1) != decide ((P.length - 1) % 2 = 1)) := by
      have hm1 : (P.length - 1) % 2 = 0 ∨ (P.length - 1) % 2 = 1 := by omega
      have hm2 : i % 2 = 0 ∨ i % 2 = 1 := by omega
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · simp [h1, h2, show (P.length - 1 - i) % 2 = 0 by omega]
      · simp [h1, h2, show (P.length - 1 - i) % 2 = 1 by omega]
      · simp [h1, h2, show (P.length - 1 - i) % 2 = 1 by omega]
      · simp [h1, h2, show (P.length - 1 - i) % 2 = 0 by omega]
    by_cases hcond : (P.length - 1 - i) % 2 = 1
    · have hcond' : ((i % 2 == 1) != decide ((P.length - 1) % 2 = 1)) = true := by
        rw [← hpar]; simp [hcond]
      simp [hcond, hcond']
    · have hcond' : ((i % 2 == 1) != decide ((P.length - 1) % 2 = 1)) = false := by
        rw [← hpar]; simp [hcond]
      simp [hcond, hcond']
  rw [hsame]
  have hevalAux : ∀ (L : FmpzPoly) (z : CComplex),
      evalZPolyComplex (zPolyNegArgAux false L) z = evalZPolyComplex L (-z) ∧
      evalZPolyComplex (zPolyNegArgAux true L) z = -evalZPolyComplex L (-z) := by
    intro L z; induction L with
    | nil => exact ⟨rfl, by change (0 : CComplex) = -0; grind⟩
    | cons c cs ih =>
      simp only [zPolyNegArgAux, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      refine ⟨?_, ?_⟩
      · change CComplex.ofRat (c : Rat) + z * evalZPolyComplex (zPolyNegArgAux true cs) z =
          CComplex.ofRat (c : Rat) + (-z) * evalZPolyComplex cs (-z)
        rw [ih.2]; grind
      · change CComplex.ofRat ((-c : Int) : Rat) +
            z * evalZPolyComplex (zPolyNegArgAux false cs) z =
          -(CComplex.ofRat (c : Rat) + (-z) * evalZPolyComplex cs (-z))
        rw [ih.1, Rat.intCast_neg, CComplex.ofRat_neg]; grind
  cases decide ((P.length - 1) % 2 = 1)
  · rw [(hevalAux P w).1]
  · rw [(hevalAux P w).2]; constructor <;> intro h0 <;> (change _ = (0 : CComplex) at h0 ⊢; grind)

theorem q_bi_from_mag1_at {rs : List Ty} {Γ : Env}
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1OomSpec)
    {poolPtr negBv magBv : BitVec 64} {st : PoolState} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hneg : negBv = 0#64 ∨ negBv = 1#64)
    (hm : (BiPool.At poolPtr st ⋆ R) m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res
        (if negBv = 0#64 then (magBv.toNat : Int) else -(magBv.toNat : Int))) →
      (BiPool.At poolPtr st' ⋆ R) m' → wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_from_mag1"
      (Arg.var poolPtr, Arg.imm negBv, Arg.var magBv, ()) k) m := by
  unfold BiPool.At at hm
  refine wp_call_spec hMag1 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, hneg, fperm% hm,
    fun res st' m' hwf' hExt' hscr' hres hm' => ?_⟩
  rw [← hExt'.2.1, ← hscr'] at hm'
  exact hK res st' m' hwf' hExt' hres (by unfold BiPool.At; fperm hm')

theorem q_qqbarCtxPtrs_load_poly {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 ctx = some poly := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (fperm% hu)

theorem q_qqbarCtxPtrs_load_arb {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some arb := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (fperm% hu)

theorem q_qqbarCtxPtrs_load_pool {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 poly = some pool := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (fperm% hu)

theorem q_qqbarCtxPtrs_load_arena {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (poly + 8#64) = some arena := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (fperm% hu)

theorem q_qqbarCtxPtrs_load_arb_pool {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 arb = some pool := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (fperm% hu)

theorem q_qqbarCtxPtrs_load_scr {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (arb + 8#64) = some scr := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (fperm% hu)

theorem q_qqbarCtxPtrs_load_cap {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (arb + 16#64) = some (BitVec.ofNat 64 cap) := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm; exact loadVal_cell64 (fperm% hu)

theorem q_qqbarCtxPtrs_restore_scr {ctx poly arb pool arena s0 : BitVec 64} {st : PoolState}
    {ar : ArenaState} {c0 used : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : used ≤ c0) (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hm : (cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
      cell64 (poly + 8#64) arena ⋆ FlintArenaAt arena ar ⋆
      ArbCtxPtrs arb pool st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ region s0 used ⋆ R) m) :
    storeOk m i64 (arb + 8#64) ∧
    storeOk (storeMem m i64 (arb + 8#64) s0) i64 (arb + 16#64) ∧
    (QqbarCtxPtrs ctx poly arb pool arena st ar s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (arb + 8#64) s0) i64 (arb + 16#64) (BitVec.ofNat 64 c0)) := by
  obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region hc0 hs0 hfit hle
    (fperm% hm :
      (ArbCtxPtrs arb pool st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ region s0 used ⋆ _) m)
  exact ⟨hok1, hok2, qqbarCtxPtrs_of_arbCtx (fperm% hmR)⟩

theorem q_arbCtx_alloc_step {rs : List Ty} {Γ : Env}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    {arbPtr poolPtr s0 : BitVec 64} {st : PoolState} {c0 used al : Nat} {bytesBv : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hle : used ≤ c0) (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hal : ((if bytesBv.toNat = 0 then 8 else bytesBv.toNat) + 7) / 8 * 8 = al)
    (hm : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
      region s0 used ⋆ R) m)
    (hK : ∀ (ret : BitVec 64) (used' : Nat) (m' : Mem 64),
      used' ≤ c0 →
      (ret = 0#64 → used' = used ∧
        (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used') (c0 - used') ⋆
          region s0 used' ⋆ R) m') →
      (ret ≠ 0#64 → ret = s0 + BitVec.ofNat 64 used ∧ used' = used + al ∧
        (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used') (c0 - used') ⋆
          region s0 used ⋆ region ret al ⋆ R) m') →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var arbPtr, Arg.imm bytesBv, ()) k) m := by
  obtain ⟨hc1, hs1, hfit1, hacb⟩ := arbCtxPtrs_to_acbCtx
    (fperm% hm :
      (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆ _) m)
  unfold AcbCtxPtrs at hacb
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 used, c0 - used, _, hc1, hs1, hfit1,
    fperm% hacb, fun ret m' hres => ?_⟩
  rw [hal] at hres
  rcases hres with ⟨rfl, hm'⟩ | ⟨hretEq, hretNe, halLe, hm'⟩
  · have hback : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
        region s0 used ⋆ R) m' := by
      have h0 := acbCtxPtrs_to_arbCtx hc1 hs1 hfit1
        (by unfold AcbCtxPtrs; fperm hm' :
          (AcbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
            (region s0 used ⋆ R)) m')
      fperm h0
    exact hK 0#64 used m' hle (fun _ => ⟨rfl, hback⟩) (fun h => absurd rfl h)
  · have hused'Le : used + al ≤ c0 := by omega
    have haddEq : s0 + BitVec.ofNat 64 used + BitVec.ofNat 64 al =
        s0 + BitVec.ofNat 64 (used + al) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hsubEq : c0 - used - al = c0 - (used + al) := by omega
    obtain ⟨hc2, hs2, hfit2⟩ := arbCtxPtrs_sub_bounds hc0 hs0 hfit hused'Le
    rw [haddEq, hsubEq] at hm'
    have hback : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 (used + al))
        (c0 - (used + al)) ⋆
        region s0 used ⋆ region ret al ⋆ R) m' := by
      have h0 := acbCtxPtrs_to_arbCtx hc2 hs2 hfit2
        (by rw [hretEq]; unfold AcbCtxPtrs; fperm hm' :
          (AcbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 (used + al)) (c0 - (used + al)) ⋆
            (region s0 used ⋆ region ret al ⋆ R)) m')
      fperm h0
    exact hK ret (used + al) m' hused'Le (fun h => absurd h hretNe)
      (fun _ => ⟨hretEq, rfl, hback⟩)

theorem q_region_join_used {s0 : BitVec 64} {used al : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : used + al ≤ 2 ^ 64)
    (hm : (region s0 used ⋆ region (s0 + BitVec.ofNat 64 used) al ⋆ R) m) :
    (region s0 (used + al) ⋆ R) m := by
  have h0 : ((region s0 used ⋆ region (s0 + BitVec.ofNat 64 used) al) ⋆ R) m := by
    fperm hm
  rw [← region_split hfit] at h0; exact h0

theorem q_withDom_sep_unpack {P Q : Mem 64 → Prop} {d : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (WithDom (P ⋆ Q) d ⋆ R) m) :
    ∃ dP dQ : BitVec 64 → Prop, (∀ k, d k ↔ dP k ∨ dQ k) ∧
      (WithDom P dP ⋆ WithDom Q dQ ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hPQ, hdom⟩, hm2⟩ := sep_iff.mp hm
  obtain ⟨mP, mQ, rfl, hdisj, hP, hQ⟩ := sep_iff.mp hPQ
  refine ⟨(fun k => k ∈ mP), (fun k => k ∈ mQ),
    fun k => by rw [← hdom k, union_eq, mem_union_iff], ?_⟩
  have h12 : ((WithDom P (fun k => k ∈ mP) ⋆ WithDom Q (fun k => k ∈ mQ)) ⋆ R) m :=
    sep_iff.mpr ⟨mP ∪ mQ, m2, hu, hd,
      sep_iff.mpr ⟨mP, mQ, rfl, hdisj, ⟨hP, fun _ => Iff.rfl⟩, ⟨hQ, fun _ => Iff.rfl⟩⟩, hm2⟩
  fperm h12

theorem q_withDom_congr {P : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (heq : ∀ k, d1 k ↔ d2 k) (hm : (WithDom P d1 ⋆ R) m) :
    (WithDom P d2 ⋆ R) m :=
  sep_mono (P' := WithDom P d2) (fun _ ⟨hp, hd⟩ => ⟨hp, fun k => (hd k).trans (heq k)⟩) hm

theorem q_withDom_acbSlot_dom {p : BitVec 64} {d : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (WithDom (AcbSlot p) d ⋆ R) m) :
    (∀ k, d k ↔ inRange p 80 k) ∧ (AcbSlot p ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hS, hdom⟩, hm2⟩ := sep_iff.mp hm
  have hreg := q_acbSlot_to_region80 hS
  refine ⟨fun k => by rw [← hdom k, region_to_memDom (by decide) hreg k],
    sep_iff.mpr ⟨m1, m2, hu, hd, hS, hm2⟩⟩

theorem q_withDom_acbAt_dom {st : PoolState} {p : BitVec 64} {v : AcbVal} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (AcbAt st p v) d ⋆ R) m) :
    (∀ k, d k ↔ inRange p 80 k) ∧ (AcbAt st p v ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hA, hdom⟩, hm2⟩ := sep_iff.mp hm
  have hreg := q_acbSlot_to_region80 (q_acbAt_to_slot hA)
  refine ⟨fun k => by rw [← hdom k, region_to_memDom (by decide) hreg k],
    sep_iff.mpr ⟨m1, m2, hu, hd, hA, hm2⟩⟩

theorem q_acbAt_to_withDom {st : PoolState} {p : BitVec 64} {v : AcbVal} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hd : ∀ k, d k ↔ inRange p 80 k)
    (hm : (AcbAt st p v ⋆ R) m) : (WithDom (AcbAt st p v) d ⋆ R) m :=
  sep_mono (P' := WithDom (AcbAt st p v) d)
    (fun _ hA => ⟨hA, fun k => by
      rw [hd k, region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hA)) k]⟩) hm

theorem q_acbSlot_to_withDom {p : BitVec 64} {d : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (hd : ∀ k, d k ↔ inRange p 80 k) (hm : (AcbSlot p ⋆ R) m) :
    (WithDom (AcbSlot p) d ⋆ R) m :=
  sep_mono (P' := WithDom (AcbSlot p) d)
    (fun _ hS => ⟨hS, fun k => by
      rw [hd k, region_to_memDom (by decide) (q_acbSlot_to_region80 hS) k]⟩) hm

theorem q_qqbarUnaryDom_split {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m) :
    ∃ (encX : AcbVal) (allocRes allocX : Nat) (dPR dER dPX dEX : BitVec 64 → Prop),
      Px ≠ [] ∧ evalZPolyC Px zx = (0, 0) ∧ encX.contains zx ∧
      (∀ w : CComplex, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx) ∧
      (∀ k, dRes k ↔ dPR k ∨ dER k) ∧ (resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k) ∧
      (FmpzPolyUnaryCapPre st resPtr xPtr Px allocRes allocX dPR dPX ⋆
       (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
        else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
             WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m := by
  by_cases heq : resPtr = xPtr
  · subst heq
    unfold QqbarUnaryDomPre at hm; simp only [↓reduceIte] at hm
    obtain ⟨encX, alloc, dP, dE, hne, hev, hcon, huniq, hd, hm1⟩ := qqbarIsoAt_withDom_unpack hm
    refine ⟨encX, alloc, alloc, dP, dE, dP, dE, hne, hev, hcon, huniq, hd,
      fun h => absurd rfl h, ?_⟩
    unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm1
  · unfold QqbarUnaryDomPre at hm; simp only [heq, ↓reduceIte] at hm
    obtain ⟨allocR, dPR, dER, hdR, hm1⟩ := qqbarSlot_withDom_unpack
      (fperm% hm : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
    obtain ⟨encX, allocX, dPX, dEX, hne, hev, hcon, huniq, hdX, hm2⟩ := qqbarIsoAt_withDom_unpack
      (fperm% hm1 : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)
    refine ⟨encX, allocR, allocX, dPR, dER, dPX, dEX, hne, hev, hcon, huniq, hdR, fun _ => hdX, ?_⟩
    unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm2

theorem q_qqbarUnaryDom_pack_post {st : PoolState} {resPtr xPtr : BitVec 64} {Px Pr : FmpzPoly}
    {zx zr : CComplex} {encX encR : AcbVal} {allocR allocX : Nat}
    {dPR dER dPX dEX dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hPrNe : Pr ≠ []) (hPrEv : evalZPolyC Pr zr = (0, 0)) (hConR : encR.contains zr)
    (hUniqR : ∀ w : CComplex, encR.contains w → evalZPolyC Pr w = (0, 0) → w = zr)
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w : CComplex, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdX : resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k)
    (hm : (FmpzPolyUnaryCapPost st resPtr xPtr Px Pr allocR allocX dPR dPX ⋆
      WithDom (AcbAt st (resPtr + 24#64) encR) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    (QqbarUnaryDomPost st resPtr xPtr Px Pr zx zr (fun k => dPR k ∨ dER k) dX ⋆ R) m := by
  by_cases heq : resPtr = xPtr
  · subst heq
    unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm; simp only [↓reduceIte] at hm
    have hres := qqbarIsoAt_withDom_pack hPrNe hPrEv hConR hUniqR
      (fperm% hm : (WithDom (FmpzPolyAtCap st resPtr Pr allocR) dPR ⋆
          WithDom (AcbAt st (resPtr + 24#64) encR) dER ⋆ _) m)
    unfold QqbarUnaryDomPost QqbarUnaryDomRest; simp only [↓reduceIte]; fperm hres
  · unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm; simp only [heq, ↓reduceIte] at hm
    have hres := qqbarIsoAt_withDom_pack hPrNe hPrEv hConR hUniqR
      (fperm% hm : (WithDom (FmpzPolyAtCap st resPtr Pr allocR) dPR ⋆
          WithDom (AcbAt st (resPtr + 24#64) encR) dER ⋆ _) m)
    have hx := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX
      (fperm% hres : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
          WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    have hx' := q_withDom_congr (fun k => (hdX heq k).symm) hx
    unfold QqbarUnaryDomPost QqbarUnaryDomRest; simp only [heq, ↓reduceIte]; fperm hx'

theorem q_qqbarUnaryDom_pack_fail {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {encX : AcbVal} {allocR allocX : Nat}
    {dPR dER dPX dEX dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0)) (hConX : encX.contains zx)
    (hUniqX : ∀ w : CComplex, encX.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hdX : resPtr ≠ xPtr → ∀ k, dX k ↔ dPX k ∨ dEX k)
    (hm : (FmpzPolyUnaryCapFail st resPtr xPtr Px allocR allocX dPR dPX ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m) :
    (QqbarUnaryDomFail st resPtr xPtr Px zx (fun k => dPR k ∨ dER k) dX ⋆ R) m := by
  by_cases heq : resPtr = xPtr
  · subst heq
    unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm; simp only [↓reduceIte] at hm
    have hres := qqbarSlot_withDom_pack
      (fperm% hm : (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
          WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m)
    unfold QqbarUnaryDomFail QqbarUnaryDomRest; simp only [↓reduceIte]; fperm hres
  · unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm; simp only [heq, ↓reduceIte] at hm
    have hres := qqbarSlot_withDom_pack
      (fperm% hm : (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
          WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m)
    have hx := qqbarIsoAt_withDom_pack hPxNe hPxEv hConX hUniqX
      (fperm% hres : (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆
          WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    have hx' := q_withDom_congr (fun k => (hdX heq k).symm) hx
    unfold QqbarUnaryDomFail QqbarUnaryDomRest; simp only [heq, ↓reduceIte]; fperm hx'

theorem q_fmpzPolyAtCap_withDom_unpack {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs tail : List (BitVec 64)),
      zPolyIsNormal P ∧ hs.length = P.length ∧ P.length + tail.length = alloc ∧ alloc < 2 ^ 58 ∧
      BigIntListDenotes st hs P ∧
      (∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr (hs ++ tail) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hP, hdom⟩, hm2⟩ := sep_iff.mp hm
  obtain ⟨hnorm, cPtr, hs, tail, hhs, hsum, hlt, hden, hm1⟩ := hP
  refine ⟨cPtr, hs, tail, hnorm, hhs, by omega, hlt, hden, ?_, ?_⟩
  · obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp
      (fperm% hm1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr (hs ++ tail)) m1)
    have hHreg : region p 24 mH := by
      have h3 : array64 p [cPtr, BitVec.ofNat 64 P.length, BitVec.ofNat 64 alloc] mH := by
        simp only [array64]; fperm! hH
      simpa using array64_to_region (by simp) h3
    have hAreg : region cPtr (8 * alloc) mArr := by
      have := array64_to_region (by simp; omega) hArr
      rwa [List.length_append, hsum] at this
    intro k; rw [← hdom k, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHreg k, region_to_memDom (by omega) hAreg k]
  · have h12 := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩; fperm h12

theorem q_fmpzPolyAt_mono {st st' : PoolState} {p : BitVec 64} {P : FmpzPoly} {m : Mem 64}
    (hExt : st.Extends st') (hm : FmpzPolyAt st p P m) : FmpzPolyAt st' p P m := by
  obtain ⟨hnorm, cPtr, hs, tail, hhs, hlt, hden, hsep⟩ := hm
  exact ⟨hnorm, cPtr, hs, tail, hhs, hlt, BigIntListDenotes.mono hExt hden, hsep⟩

theorem q_unary_acb_ite_mono {st st' : PoolState} {resPtr xPtr : BitVec 64} {encX : AcbVal}
    {dER dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆
      R) m) :
    ((if resPtr = xPtr then WithDom (AcbAt st' (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ WithDom (AcbAt st' (xPtr + 24#64) encX) dEX) ⋆
      R) m := by
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    exact sep_mono (P' := WithDom (AcbAt st' (resPtr + 24#64) encX) dER)
      (fun _ ⟨ha, hd⟩ => ⟨q_acbAt_mono hExt ha, hd⟩) hm
  · simp only [heq, ↓reduceIte] at hm ⊢
    have h1 := sep_mono (P' := WithDom (AcbAt st' (xPtr + 24#64) encX) dEX)
      (fun _ ⟨ha, hd⟩ => ⟨q_acbAt_mono hExt ha, hd⟩)
      (fperm% hm : (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    fperm h1

theorem q_conserves_or_right {ar ar' : ArenaState} {d1 d1' d2 : BitVec 64 → Prop}
    (h : ar.Conserves ar' d1 d1') :
    ar.Conserves ar' (fun k => d1 k ∨ d2 k) (fun k => d1' k ∨ d2 k) := by
  intro k; have hk := h k; grind

theorem q_qqbarCtxPtrs_reattach_retired {ctx poly arb pool arena s0 : BitVec 64} {st : PoolState}
    {ar arF : ArenaState} {c0 : Nat} {d d' : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF d d')
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st arF s0 c0 ⋆ MemDom ar.retired ⋆ R) m) :
    ∃ arOut : ArenaState, arOut.Wf ∧ ar.Extends arOut ∧ ar.Conserves arOut d d' ∧
      (QqbarCtxPtrs ctx poly arb pool arena st arOut s0 c0 ⋆ R) m := by
  let arOut : ArenaState := ⟨arF.bufPtr, arF.top, arF.cap, fun k => ar.retired k ∨ arF.retired k⟩
  obtain ⟨hc0, hs0, hfit, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctx poly arb pool arena st arF s0 c0 ⋆ _) m)
  unfold FlintArenaAt at hu
  let RfA : Mem 64 → Prop := cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆ cell64 poly pool ⋆
    cell64 (poly + 8#64) arena ⋆ cell64 arb pool ⋆ cell64 (arb + 8#64) s0 ⋆
    cell64 (arb + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At pool st ⋆
    cell64 arena arF.bufPtr ⋆ cell64 (arena + 8#64) (BitVec.ofNat 64 arF.top) ⋆
    cell64 (arena + 16#64) (BitVec.ofNat 64 arF.cap) ⋆
    region (arF.bufPtr + BitVec.ofNat 64 arF.top) (arF.cap - arF.top) ⋆ region s0 c0 ⋆ R
  have hret : (MemDom (fun k => ar.retired k ∨ arF.retired k) ⋆ RfA) m := by
    have h0 : ((MemDom ar.retired ⋆ MemDom arF.retired) ⋆ RfA) m := by
      dsimp only [RfA]; fperm hu
    obtain ⟨m1, m2, h12, hd12, hm1, hm2⟩ := sep_iff.mp h0
    obtain ⟨ma, mb, rfl, _, ha, hb⟩ := sep_iff.mp hm1
    refine sep_iff.mpr ⟨ma ∪ mb, m2, h12, hd12, fun k => ?_, hm2⟩
    rw [mem_union_iff, ha k, hb k]
  refine ⟨arOut, hwfF, ⟨hExtF.1, hExtF.2.1, hExtF.2.2.1, fun _ h => Or.inl h⟩, fun k => ?_,
    qqbarCtxPtrs_pack hc0 hs0 hfit ?_⟩
  · have hk := hConsF k
    simp only [ArenaState.Delta, ArenaState.clearRetired, false_or, arOut] at hk ⊢; grind
  · unfold FlintArenaAt; dsimp only [arOut, RfA] at hret ⊢; fperm hret

theorem q_fmpzPoly_raw_to_slotCap {p cPtr : BitVec 64} {len alloc : Nat} {ws : List (BitVec 64)}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : ws.length = alloc) (hle : len ≤ alloc) (hlt : alloc < 2 ^ 58)
    (hd : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * alloc) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p alloc) d ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws) ⋆ R) m := fperm% hm
  obtain ⟨mA, mB, hu, hdAB, hmA, hmB⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨mA, mB, hu, hdAB,
    ⟨⟨len, ws, hlen, cPtr, by omega, by omega, by rw [hlen]; exact hmA⟩,
    ?_⟩, hmB⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp (fperm% hmA :
    ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 len) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) mA)
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 len, BitVec.ofNat 64 alloc] mH := by
      simp only [array64]; fperm! hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * alloc) mArr := by
    have := array64_to_region (by omega) hArr; rwa [hlen] at this
  intro k; rw [hd k, union_eq, mem_union_iff,
    region_to_memDom (by decide) hHreg k, region_to_memDom (by omega) hAreg k]

theorem q_fmpzPolyUnaryCapPre_to_slot {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {allocR allocX : Nat} {dPR dPX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m) :
    (WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆
      FmpzPolyUnaryCapRest st resPtr xPtr Px allocX dPX ⋆ R) m := by
  unfold FmpzPolyUnaryCapPre at hm; unfold FmpzPolyUnaryCapRest
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have h := withDom_mono_pred (P' := FmpzPolySlotCap resPtr allocR)
      (fun _ hp => fmpzPolyAtCap_to_slotCap hp) hm
    fperm h
  · simp only [heq, ↓reduceIte] at hm ⊢; fperm hm

theorem q_unary_acb_to_slot {st : PoolState} {resPtr xPtr : BitVec 64} {encX : AcbVal}
    {dER dEX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
      else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆
      R) m) :
    (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
      (if resPtr = xPtr then emp else WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m := by
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have h := withDom_mono_pred (P' := AcbSlot (resPtr + 24#64))
      (fun _ ha => q_acbAt_to_slot ha) hm
    fperm h
  · simp only [heq, ↓reduceIte] at hm ⊢; fperm hm

theorem q_carve_acb3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 240 ⋆ R) m) :
    (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ R) m := by
  rw [show (240 : Nat) = 80 + (80 + 80) by decide, region_split (by decide),
    region_split (by decide)] at hm
  have h1 := sep_mono (P' := AcbSlot p) (fun _ h => q_region80_to_acbSlot h)
    (fperm% hm : (region p 80 ⋆ _) m)
  have h2 := sep_mono (P' := AcbSlot (p + 80#64)) (fun _ h => q_region80_to_acbSlot h)
    (fperm% h1 : (region (p + 80#64) 80 ⋆ _) m)
  have h3 := sep_mono (P' := AcbSlot (p + 160#64)) (fun _ h => q_region80_to_acbSlot h)
    (by rw [show p + 80#64 + 80#64 = p + 160#64 by bv_omega] at h2
        fperm h2 : (region (p + 160#64) 80 ⋆ _) m)
  fperm h3

theorem q_rejoin_acb3 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ AcbSlot (p + 160#64) ⋆ R) m) :
    (region p 240 ⋆ R) m := by
  have h1 := sep_mono (P' := region p 80) (fun _ h => q_acbSlot_to_region80 h)
    (fperm% hm : (AcbSlot p ⋆ _) m)
  have h2 := sep_mono (P' := region (p + 80#64) 80) (fun _ h => q_acbSlot_to_region80 h)
    (fperm% h1 : (AcbSlot (p + 80#64) ⋆ _) m)
  have h3 := sep_mono (P' := region (p + 160#64) 80) (fun _ h => q_acbSlot_to_region80 h)
    (fperm% h2 : (AcbSlot (p + 160#64) ⋆ _) m)
  have h4 : ((region p 80 ⋆ region (p + 80#64) 80 ⋆ region (p + 160#64) 80) ⋆ R) m := by
    fperm h3
  rw [show (240 : Nat) = 80 + (80 + 80) by decide, region_split (by decide),
    region_split (by decide), show p + 80#64 + 80#64 = p + 160#64 by bv_omega]
  fperm h4

/-! ## 49. `qqbar_root_of_unity_wp` -/

private theorem q_rou_i_iso {s : Bool} {st : PoolState} {resPtr : BitVec 64}
    {dP dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAt st resPtr [1, 0, 1]) dP ⋆
      WithDom (AcbAt st (resPtr + 24#64)
        (.ball (RatBall.point 0), .ball (RatBall.point (if s then 1 else -1)))) dE ⋆ R) m) :
    (WithDom (QqbarIsoAt st resPtr [1, 0, 1] (0, if s then (1 : CReal) else -1))
      (fun k => dP k ∨ dE k) ⋆ R) m := by
  have h1 : ((WithDom (FmpzPolyAt st resPtr [1, 0, 1]) dP ⋆
      WithDom (AcbAt st (resPtr + 24#64)
        (.ball (RatBall.point 0), .ball (RatBall.point (if s then 1 else -1)))) dE) ⋆ R) m := by
    fperm hm
  have h2 := sep_mono (fun _ hx => withDom_sep_intro hx) h1
  refine withDom_mono_pred (fun _ hsep => ?_) h2
  refine ⟨(.ball (RatBall.point 0), .ball (RatBall.point (if s then 1 else -1))),
    by simp, ?_, ?_, ?_, hsep⟩
  · rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_x2_plus_1_iff]; cases s <;> simp
  · refine ⟨ArbVal.contains_point 0, ?_⟩
    cases s
    · have h1 : (-1 : CReal) = CReal.ofRat (-1) := (CReal.ofRat_neg 1).symm
      rw [show (if false = true then (1 : Rat) else -1) = -1 from rfl,
        show (if false = true then (1 : CReal) else -1) = -1 from rfl, h1]
      exact ArbVal.contains_point (-1)
    · exact ArbVal.contains_point 1
  · intro w ⟨hw1, hw2⟩ _
    have hre := q_arbVal_point_eq hw1; have him := q_arbVal_point_eq hw2
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, CReal.ofRat_neg] at him ⊢; exact Prod.ext hre him
    · simp only [↓reduceIte] at him ⊢; exact Prod.ext hre him

private theorem q_rou_carve_256 {s0 awPtr zargPtr fracPtr : BitVec 64} {u3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hm : (region s0 u3 ⋆ R) m) :
    (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆
      AcbSlot (zargPtr + 80#64) ⋆ BigRat.Slot fracPtr ⋆ R) m := by
  rw [hu3, show (256 : Nat) = 40 + (40 + (80 + (80 + 16))) by decide,
    region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)] at hm
  have h1 := sep_mono (P' := ArbSlot s0) (fun _ h => q_region40_to_arbSlot h)
    (fperm% hm : (region s0 40 ⋆ _) m)
  have h2 := sep_mono (P' := ArbSlot (s0 + 40#64)) (fun _ h => q_region40_to_arbSlot h)
    (fperm% h1 : (region (s0 + 40#64) 40 ⋆ _) m)
  have h3 := sep_mono (P' := AcbSlot (s0 + 80#64)) (fun _ h => q_region80_to_acbSlot h)
    (by rw [show s0 + 40#64 + 40#64 = s0 + 80#64 by bv_omega] at h2
        fperm h2 : (region (s0 + 80#64) 80 ⋆ _) m)
  have h4 := sep_mono (P' := AcbSlot (s0 + 160#64)) (fun _ h => q_region80_to_acbSlot h)
    (by rw [show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega] at h3
        fperm h3 : (region (s0 + 160#64) 80 ⋆ _) m)
  have h5 := sep_mono (P' := BigRat.Slot (s0 + 240#64)) (fun _ h => q_region16_to_bigRatSlot h)
    (by rw [show s0 + 160#64 + 80#64 = s0 + 240#64 by bv_omega] at h4
        fperm h4 : (region (s0 + 240#64) 16 ⋆ _) m)
  rw [haw, hz, hf, show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega]; fperm h5

private theorem q_rou_rejoin_256 {s0 awPtr zargPtr fracPtr : BitVec 64} {u3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hm : (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆
      AcbSlot (zargPtr + 80#64) ⋆ BigRat.Slot fracPtr ⋆ R) m) :
    (region s0 u3 ⋆ R) m := by
  have h1 := sep_mono (P' := region awPtr 40) (fun _ h => q_arbSlot_to_region40 h)
    (fperm% hm : (ArbSlot awPtr ⋆ _) m)
  have h2 := sep_mono (P' := region (awPtr + 40#64) 40) (fun _ h => q_arbSlot_to_region40 h)
    (fperm% h1 : (ArbSlot (awPtr + 40#64) ⋆ _) m)
  have h3 := sep_mono (P' := region zargPtr 80) (fun _ h => q_acbSlot_to_region80 h)
    (fperm% h2 : (AcbSlot zargPtr ⋆ _) m)
  have h4 := sep_mono (P' := region (zargPtr + 80#64) 80) (fun _ h => q_acbSlot_to_region80 h)
    (fperm% h3 : (AcbSlot (zargPtr + 80#64) ⋆ _) m)
  have h5 := sep_mono (P' := region fracPtr 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (fperm% h4 : (BigRat.Slot fracPtr ⋆ _) m)
  rw [haw, hz, hf, show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega] at h5
  have h6 : ((region s0 40 ⋆ region (s0 + 40#64) 40 ⋆ region (s0 + 80#64) 80 ⋆
      region (s0 + 160#64) 80 ⋆ region (s0 + 240#64) 16) ⋆ R) m := fperm% h5
  rw [hu3, show (256 : Nat) = 40 + (40 + (80 + (80 + 16))) by decide,
    region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide),
    show s0 + 40#64 + 40#64 = s0 + 80#64 by bv_omega,
    show s0 + 80#64 + 80#64 = s0 + 160#64 by bv_omega,
    show s0 + 160#64 + 80#64 = s0 + 240#64 by bv_omega]
  fperm h6

private def RouLoopMem (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64)
    (c0 u3 alloc1 : Nat) (ar1 : ArenaState) (Phi : FmpzPoly) (qRat : Rat)
    (dP1 dE0 : BitVec 64 → Prop) (R : Mem 64 → Prop) (stL : PoolState) (mL : Mem 64) : Prop :=
  (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
   ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆ AcbSlot (zargPtr + 80#64) ⋆
   BigRat.AtRat stL fracPtr qRat ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
   cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
   WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆
   WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) mL

private def RouOkPost (ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64)
    (c0 u3 alloc1 : Nat) (st1 : PoolState) (ar1 : ArenaState) (Phi : FmpzPoly) (z0 : CComplex)
    (dP1 dE0 : BitVec 64 → Prop) (R : Mem 64 → Prop) (ok : BitVec 64) (m : Mem 64) : Prop :=
  ∃ stF : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st1.Extends stF ∧
    (ok = 1#64 → ∃ encF : AcbVal, encF.contains z0 ∧
      (∀ w : CComplex, encF.contains w → evalZPolyC Phi w = (0, 0) → w = z0) ∧
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
       ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ region s0 u3 ⋆
       WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
       WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ R) m) ∧
    (ok = 0#64 →
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
       ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ region s0 u3 ⋆
       WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
       WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m)

private theorem q_rou_fail_of_slots {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stF : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {z0 : CComplex} {dP1 dE0 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfF : stF.Wf) (hExt : st1.Extends stF)
    (hm : (ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆ AcbSlot (zargPtr + 80#64) ⋆
      BigRat.Slot fracPtr ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m) :
    RouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 0#64 m := by
  have hreg := q_rou_rejoin_256 (m := m) hu3 haw hz hf (fperm% hm)
  exact ⟨stF, Or.inl rfl, hwfF, hExt, fun h => absurd h (by decide),
    fun _ => by fperm hreg⟩

private theorem q_rou_case4_neg {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 gNat qNat : Nat} {st st1 : PoolState} {ar ar1 : ArenaState}
    {dRes dRes1 dP dE : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAcbNeg : Γ.Has "acb_neg" acbNegFullSpec) (hq4 : qNat = 4 * gNat)
    (hwf1 : st1.Wf) (hExt1 : st.Extends st1) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hCons1 : ar.Conserves ar1 dRes dRes1) (hdEq : ∀ j, dRes1 j ↔ dP j ∨ dE j)
    (hm1s : (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆
      WithDom (AcbAt st1 (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1))) dE ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ R) m1)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ (Pr : FmpzPoly) (z : CComplex), cComplexPow z qNat = (1, 0) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          WithDom (QqbarIsoAt st' resPtr Pr z) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "acb_neg"
      (Arg.var poolPtr, Arg.var (resPtr + 24#64), Arg.var (resPtr + 24#64), ()) k) m1 := by
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (fperm% hm1s :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ _) m1)
  obtain ⟨hdE, hmFlat⟩ := q_withDom_acbAt_dom (fperm% hctxU :
    (WithDom (AcbAt st1 (resPtr + 24#64)
      (.ball (RatBall.point 0), .ball (RatBall.point 1))) dE ⋆ _) m1)
  refine wp_call_spec (hAcbNeg.of_le Spec.le_or_right) ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, (.ball (RatBall.point 0), .ball (RatBall.point 1)), _, rfl, hwf1,
    fperm% hmFlat, fun rcN st2 vres m2 _ hwf2 hExt12 =>
      ⟨fun h1N hvEq _ hm2 => ?_, fun h0N hm2 => ?_⟩⟩
  · subst h1N
    have hP2 := sep_mono (P' := WithDom (FmpzPolyAt st2 resPtr [1, 0, 1]) dP)
      (fun _ ⟨hp, hd⟩ => ⟨q_fmpzPolyAt_mono hExt12 hp, hd⟩)
      (fperm% hm2 : (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆ _) m2)
    have hvN : vres = (.ball (RatBall.point 0), .ball (RatBall.point (-1))) := by
      rw [hvEq]; apply Prod.ext <;> simp [Spec.ArbVal.neg, RatBall.neg, RatBall.point]
    rw [hvN] at hP2
    have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (fperm% hP2 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
    have hE2 := q_acbAt_to_withDom hdE (fperm% hctx2 :
      (AcbAt st2 (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point (-1))) ⋆ _) m2)
    have hiso := q_withDom_congr (fun j => (hdEq j).symm)
      (q_rou_i_iso (s := false) (fperm% hE2 :
        (WithDom (FmpzPolyAt st2 resPtr [1, 0, 1]) dP ⋆ WithDom (AcbAt st2 (resPtr + 24#64)
          (.ball (RatBall.point 0), .ball (RatBall.point (-1)))) dE ⋆ _) m2))
    simp only [Bool.false_eq_true, ↓reduceIte] at hiso
    exact hK 1#64 m2 ((hQ 1#64 st2 ar1 dRes1 m2 (Or.inr rfl) hwf2
      (PoolState.Extends.trans hExt1 hExt12) hwfAr1 hExtAr1 hCons1).1 rfl [1, 0, 1] (0, -1)
      (by rw [hq4]; exact q_pow_pm_i_mult4 false gNat) (fperm% hiso))
  · subst h0N
    have hctx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (fperm% hm2 :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
       FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _) m2)
    have hE2 := q_acbSlot_to_withDom hdE (fperm% hctx2 :
      (AcbSlot (resPtr + 24#64) ⋆ _) m2)
    have hPslot := withDom_mono_pred (P' := FmpzPolySlot resPtr) (fun _ hp => fmpzPolyAt_to_slot hp)
      (fperm% hE2 : (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆ _) m2)
    have hQslot := q_withDom_congr (fun j => (hdEq j).symm)
      (sep_mono (fun _ hx => withDom_sep_intro hx) (fperm% hPslot :
        ((WithDom (FmpzPolySlot resPtr) dP ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE) ⋆ _) m2))
    exact hK 0#64 m2 ((hQ 0#64 st2 ar1 dRes1 m2 (Or.inl rfl) hwf2
      (PoolState.Extends.trans hExt1 hExt12) hwfAr1 hExtAr1 hCons1).2 rfl
      (by unfold QqbarSlot; fperm hQslot))

theorem q_arbCtx_alloc_join_step {rs : List Ty} {Γ : Env}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    {arbPtr poolPtr s0 : BitVec 64} {st : PoolState} {c0 used al : Nat} {bytesBv : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hle : used ≤ c0) (hc0 : c0 < 2 ^ 58) (hs0 : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hal : ((if bytesBv.toNat = 0 then 8 else bytesBv.toNat) + 7) / 8 * 8 = al)
    (hm : (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
      region s0 used ⋆ R) m)
    (hK : ∀ (ret : BitVec 64) (used' : Nat) (m' : Mem 64),
      used' ≤ c0 →
      (ArbCtxPtrs arbPtr poolPtr st (s0 + BitVec.ofNat 64 used') (c0 - used') ⋆
        region s0 used' ⋆ R) m' →
      (ret ≠ 0#64 → ret = s0 + BitVec.ofNat 64 used ∧ used' = used + al) →
      wp Γ Q X (k (ret, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var arbPtr, Arg.imm bytesBv, ()) k) m := by
  refine q_arbCtx_alloc_step hAlloc (al := al) hle hc0 hs0 hfit hal hm
    (fun ret used' m' hu' h0 hNz => ?_)
  by_cases hret : ret = 0#64
  · exact hK ret used' m' hu' (h0 hret).2 (fun h => absurd hret h)
  · obtain ⟨hEq, huEq, hmN⟩ := hNz hret
    have hjn := q_region_join_used (m := m') (s0 := s0) (used := used) (al := al) (by omega)
      (by rw [← hEq]; fperm hmN)
    rw [← huEq] at hjn
    exact hK ret used' m' hu' (fperm% hjn) (fun _ => ⟨hEq, huEq⟩)

private theorem q_rou_refine_call {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 alloc1 qNat : Nat} {st stF : PoolState} {ar ar1 : ArenaState} {Phi : FmpzPoly}
    {encF : AcbVal} {z0 : CComplex} {dRes dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mR0 : Mem 64} {precArg : Arg Val i64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwfF : stF.Wf) (hExt0F : st.Extends stF) (hwfAr1 : ar1.Wf) (hExtAr1 : ar.Extends ar1)
    (hCons1 : ar.Conserves ar1 dRes (fun j => dP1 j ∨ dE0 j))
    (hPhiNe : Phi ≠ []) (hz0Root : evalZPolyC Phi z0 = (0, 0))
    (hz0PowQ : cComplexPow z0 qNat = (1, 0))
    (hConF : encF.contains z0)
    (hUniqF : ∀ w : CComplex, encF.contains w → evalZPolyC Phi w = (0, 0) → w = z0)
    (hmR : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar1 s0 c0 ⋆
      WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ R) mR0)
    (hK : ∀ rc m', Q (rc, ()) m' → wp Γ Q X (k (rc, ())) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ (Pr : FmpzPoly) (z : CComplex), cComplexPow z qNat = (1, 0) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          WithDom (QqbarIsoAt st' resPtr Pr z) dRes' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          WithDom (QqbarSlot resPtr) dRes' ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var (resPtr + 24#64), Arg.var resPtr, precArg, ()) k) mR0 := by
  have hmArbR := qqbarCtxPtrs_to_arbCtx (fperm% hmR :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar1 s0 c0 ⋆ _) mR0)
  obtain ⟨hdE0, hmFlat⟩ := q_withDom_acbAt_dom (fperm% hmArbR :
    (WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ _) mR0)
  refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0, c0, stF, Phi, alloc1, dP1, encF, z0, _,
    hwfF, hPhiNe, hz0Root, hConF, hUniqF, fperm% hmFlat,
    fun rcR stR encR mR _ hwfR hExtFR => ⟨fun h1R hConR hUniqR hmR' => ?_, fun h0R hmR' => ?_⟩⟩
  · subst h1R
    have hctxR := qqbarCtxPtrs_of_arbCtx (fperm% hmR')
    have hE' := q_acbAt_to_withDom hdE0 (fperm% hctxR :
      (AcbAt stR (resPtr + 24#64) encR ⋆ _) mR)
    have hiso := qqbarIsoAt_withDom_pack hPhiNe hz0Root hConR hUniqR (fperm% hE' :
      (WithDom (FmpzPolyAtCap stR resPtr Phi alloc1) dP1 ⋆
        WithDom (AcbAt stR (resPtr + 24#64) encR) dE0 ⋆ _) mR)
    exact hK 1#64 mR ((hQ 1#64 stR ar1 (fun j => dP1 j ∨ dE0 j) mR (Or.inr rfl) hwfR
      (PoolState.Extends.trans hExt0F hExtFR) hwfAr1 hExtAr1 hCons1).1 rfl Phi z0 hz0PowQ
      (fperm% hiso))
  · subst h0R
    have hctxR := qqbarCtxPtrs_of_arbCtx (fperm% hmR')
    have hE' := q_acbSlot_to_withDom hdE0 (fperm% hctxR :
      (AcbSlot (resPtr + 24#64) ⋆ _) mR)
    have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc1)
      (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
      (fperm% hE' : (WithDom (FmpzPolyAtCap stR resPtr Phi alloc1) dP1 ⋆ _) mR)
    have hQslot := qqbarSlot_withDom_pack (fperm% hPslot :
      (WithDom (FmpzPolySlotCap resPtr alloc1) dP1 ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mR)
    exact hK 0#64 mR ((hQ 0#64 stR ar1 (fun j => dP1 j ∨ dE0 j) mR (Or.inl rfl) hwfR
      (PoolState.Extends.trans hExt0F hExtFR) hwfAr1 hExtAr1 hCons1).2 rfl
      (fperm% hQslot))

private theorem q_rou_mul_step {Γ : Env} {arbPtr poolPtr s0 awPtr zargPtr : BitVec 64}
    {c0 u3 : Nat} {stP2 : PoolState} {v2Pi vFq : ArbVal} {R : Mem 64 → Prop} {mP3 : Mem 64}
    {wpArg : Arg Val i64} {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec) (hwfP2 : stP2.Wf)
    (hawEq : awPtr = s0) (hzS : zargPtr = s0 + 80#64)
    (hmP3 : (ArbCtxPtrs arbPtr poolPtr stP2 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbSlot (zargPtr + 40#64) ⋆ ArbAt stP2 awPtr v2Pi ⋆
      ArbAt stP2 (awPtr + 40#64) vFq ⋆ R) mP3)
    (hK : ∀ (rc : BitVec 64) (stP4 : PoolState) (vTh : ArbVal) (mP4 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP4.Wf → stP2.Extends stP4 →
      (rc = 1#64 → (∀ x y, v2Pi.contains x → vFq.contains y → vTh.contains (x * y)) →
        (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbAt stP4 (zargPtr + 40#64) vTh ⋆ ArbAt stP4 awPtr v2Pi ⋆
         ArbAt stP4 (awPtr + 40#64) vFq ⋆ R) mP4 → wp Γ Q X (k (1#64, ())) mP4) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbSlot (zargPtr + 40#64) ⋆ ArbAt stP4 awPtr v2Pi ⋆
         ArbAt stP4 (awPtr + 40#64) vFq ⋆ R) mP4 → wp Γ Q X (k (0#64, ())) mP4)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
      (Arg.var arbPtr, Arg.var (zargPtr + 40#64), Arg.var awPtr,
       Arg.var (awPtr + BitVec.signExtend 64 (1 : BitVec 32) * 40#64), wpArg, ()) k) mP3 := by
  have hse : BitVec.signExtend 64 (1 : BitVec 32) * 40#64 = 40#64 := by decide
  have hawNe : awPtr ≠ awPtr + 40#64 := fun h => by
    have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_add] at h1
    change awPtr.toNat = (awPtr.toNat + 40) % 2 ^ 64 at h1; omega
  have hz1 : zargPtr + 40#64 ≠ awPtr := by
    rw [hawEq, hzS]; intro h
    have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_add, BitVec.toNat_add] at h1
    change ((s0.toNat + 80) % 2 ^ 64 + 40) % 2 ^ 64 = s0.toNat at h1; omega
  have hz2 : zargPtr + 40#64 ≠ awPtr + 40#64 := by
    rw [hawEq, hzS]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add] at h1
    change ((s0.toNat + 80) % 2 ^ 64 + 40) % 2 ^ 64 = (s0.toNat + 40) % 2 ^ 64 at h1; omega
  refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stP2, c0 - u3, v2Pi, vFq, R, hwfP2,
    by unfold ArbBinPre; rw [hse]; simp only [hz1, hz2, hawNe, ↓reduceIte]; fperm hmP3,
    fun rc stP4 vTh mP4 h01 hwfP4 hExt24 => ⟨fun h1 hvTh _ hmP4 => ?_, fun h0 hmP4 => ?_⟩⟩
  · subst h1; unfold ArbBinRest at hmP4; rw [hse] at hmP4
    simp only [hz1, hz2, hawNe, ↓reduceIte] at hmP4
    exact (hK 1#64 stP4 vTh mP4 h01 hwfP4 hExt24).1 rfl (fun x y hx hy => hvTh x y hx hy trivial)
      (fperm% hmP4)
  · subst h0; unfold ArbBinRest at hmP4; rw [hse] at hmP4
    simp only [hz1, hz2, hawNe, ↓reduceIte] at hmP4
    exact (hK 0#64 stP4 vTh mP4 h01 hwfP4 hExt24).2 rfl (fperm% hmP4)

private theorem q_rou_exp_step {Γ : Env} {arbPtr poolPtr s0 resPtr zargPtr : BitVec 64}
    {c0 u3 : Nat} {stP4 : PoolState} {vZ : AcbVal} {dE0 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mP5 : Mem 64} {wpBv : BitVec 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAcbExp : Γ.Has "acb_exp" acbExpFullSpec) (hwfP4 : stP4.Wf) (hwpLe : wpBv.toNat ≤ 2 ^ 27)
    (hmP5 : (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ AcbAt stP4 zargPtr vZ ⋆ R) mP5)
    (hK : ∀ (rc : BitVec 64) (stP6 : PoolState) (vEnc : AcbVal) (mP6 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP6.Wf → stP4.Extends stP6 →
      (rc = 1#64 → (∀ w, vZ.contains w → vEnc.contains (cComplexExp w)) →
        (∀ k, dE0 k ↔ inRange (resPtr + 24#64) 80 k) →
        (ArbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         AcbAt stP6 (resPtr + 24#64) vEnc ⋆ AcbAt stP6 zargPtr vZ ⋆ R) mP6 →
        wp Γ Q X (k (1#64, ())) mP6) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ AcbAt stP6 zargPtr vZ ⋆ R) mP6 →
        wp Γ Q X (k (0#64, ())) mP6)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "acb_exp"
      (Arg.var arbPtr, Arg.var (resPtr + 24#64), Arg.var zargPtr, Arg.var wpBv, ()) k) mP5 := by
  obtain ⟨hdE0, hflat⟩ := q_withDom_acbSlot_dom (fperm% hmP5 :
    (WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mP5)
  obtain ⟨hc5, hs5, hfit5, hAcb5⟩ := arbCtxPtrs_to_acbCtx (fperm% hflat :
    (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP5)
  refine wp_call_spec hAcbExp ?_; dsimp only [vals, Arg.val]
  refine ⟨hwpLe, Or.inl ⟨poolPtr, s0 + BitVec.ofNat 64 u3, c0 - u3, stP4, vZ, R,
    hwfP4, hc5, hs5, hfit5, fperm% hAcb5,
    fun rc stP6 vEnc mP6 h01 hwfP6 hExt46 => ⟨fun h1 hvEnc hmP6 => ?_, fun h0 hmP6 => ?_⟩⟩⟩
  · subst h1
    have hArb6 := acbCtxPtrs_to_arbCtx hc5 hs5 hfit5 (fperm% hmP6 :
      (AcbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP6)
    exact (hK 1#64 stP6 vEnc mP6 h01 hwfP6 hExt46).1 rfl (fun w hw => hvEnc w hw trivial) hdE0
      (fperm% hArb6)
  · subst h0
    have hArb6 := acbCtxPtrs_to_arbCtx hc5 hs5 hfit5 (fperm% hmP6 :
      (AcbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP6)
    have hE6 := q_acbSlot_to_withDom hdE0 (fperm% hArb6 :
      (AcbSlot (resPtr + 24#64) ⋆ _) mP6)
    exact (hK 0#64 stP6 vEnc mP6 h01 hwfP6 hExt46).2 rfl (fperm% hE6)

private theorem q_rou_drop_post_exp {stA stB : PoolState} {awPtr zargPtr fracPtr : BitVec 64}
    {v1 v2 : ArbVal} {vz : AcbVal} {qRat : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt stA awPtr v1 ⋆ ArbAt stA (awPtr + 40#64) v2 ⋆
      AcbAt stB zargPtr vz ⋆ BigRat.AtRat stA fracPtr qRat ⋆ R) m) :
    (ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ AcbSlot zargPtr ⋆ BigRat.Slot fracPtr ⋆ R) m := by
  have h1 := q_arbAt_to_slot_sep (fperm% hm : (ArbAt stA awPtr v1 ⋆ _) m)
  have h2 := q_arbAt_to_slot_sep (fperm% h1 : (ArbAt stA (awPtr + 40#64) v2 ⋆ _) m)
  have h3 := q_acbAt_to_slot_sep (fperm% h2 : (AcbAt stB zargPtr vz ⋆ _) m)
  have h4 := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
    (fperm% h3 : (BigRat.AtRat stA fracPtr qRat ⋆ _) m)
  fperm h4

private theorem q_rou_acb_zero_step {Γ : Env} {arbPtr poolPtr s0 zargPtr : BitVec 64}
    {c0 u3 : Nat} {stP7 : PoolState} {vD : AcbVal} {R : Mem 64 → Prop} {mP7 : Mem 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec) (hwfP7 : stP7.Wf)
    (hmP7 : (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbAt stP7 (zargPtr + 80#64) vD ⋆ R) mP7)
    (hK : ∀ rcZ : BitVec 64, (rcZ = 0#64 → ¬ vD.contains (0, 0)) →
      (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
        AcbSlot (zargPtr + 80#64) ⋆ R) mP7 → wp Γ Q X (k (rcZ, ())) mP7) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero"
      (Arg.var poolPtr, Arg.var (zargPtr + 80#64), ()) k) mP7 := by
  obtain ⟨hc7, hs7, hfit7, hAcb7⟩ := arbCtxPtrs_to_acbCtx (fperm% hmP7 :
    (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP7)
  unfold AcbCtxPtrs at hAcb7
  refine wp_call_spec hAcbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stP7, vD, _, hwfP7, fperm% hAcb7, fun rcZ _ hZ0 => ?_⟩
  have hArb7 := acbCtxPtrs_to_arbCtx hc7 hs7 hfit7 (by unfold AcbCtxPtrs; fperm hAcb7 :
    (AcbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mP7)
  have hZ1S := q_acbAt_to_slot_sep (fperm% hArb7 :
    (AcbAt stP7 (zargPtr + 80#64) vD ⋆ _) mP7)
  exact hK rcZ hZ0 (fperm% hZ1S)

private theorem q_rou_pi_step {Γ : Env} {arbPtr poolPtr s0 resPtr awPtr fracPtr : BitVec 64}
    {c0 u3 alloc1 : Nat} {stL : PoolState} {Phi : FmpzPoly} {qRat : Rat}
    {dP1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mL : Mem 64} {wpBv : BitVec 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hPi : Γ.Has "arb_const_pi" arbConstPiFullSpec) (hwfL : stL.Wf) (hwpLe : wpBv.toNat ≤ 2 ^ 27)
    (hmL : (ArbCtxPtrs arbPtr poolPtr stL (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ ArbSlot awPtr ⋆
      BigRat.AtRat stL fracPtr qRat ⋆ WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆ R) mL)
    (hK : ∀ (rc : BitVec 64) (stP1 : PoolState) (vPi : ArbVal) (mP1 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP1.Wf → stL.Extends stP1 →
      (rc = 1#64 → vPi.contains cPi →
        (ArbCtxPtrs arbPtr poolPtr stP1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ ArbAt stP1 awPtr vPi ⋆
         BigRat.AtRat stP1 fracPtr qRat ⋆
         WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ R) mP1 →
        wp Γ Q X (k (1#64, ())) mP1) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ ArbSlot awPtr ⋆
         BigRat.Slot fracPtr ⋆ WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ R) mP1 →
        wp Γ Q X (k (0#64, ())) mP1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_pi"
      (Arg.var arbPtr, Arg.var awPtr, Arg.var wpBv, ()) k) mL := by
  refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stL, c0 - u3, _, hwfL, hwpLe, fperm% hmL,
    fun rc stP1 vPi mP1 h01 hwfP1 hExtLP1 => ⟨fun h1 hvPi hmP1 => ?_, fun h0 hmP1 => ?_⟩⟩
  · subst h1
    have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLP1 h)
      (fperm% hmP1 : (WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆ _) mP1)
    have hF1 := sep_mono (P' := BigRat.AtRat stP1 fracPtr qRat)
      (fun _ h => BigRat.AtRat.mono hExtLP1 h)
      (fperm% hP1 : (BigRat.AtRat stL fracPtr qRat ⋆ _) mP1)
    exact (hK 1#64 stP1 vPi mP1 h01 hwfP1 hExtLP1).1 rfl hvPi (fperm% hF1)
  · subst h0
    have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLP1 h)
      (fperm% hmP1 : (WithDom (FmpzPolyAtCap stL resPtr Phi alloc1) dP1 ⋆ _) mP1)
    have hF1 := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (fperm% hP1 : (BigRat.AtRat stL fracPtr qRat ⋆ _) mP1)
    exact (hK 0#64 stP1 vPi mP1 h01 hwfP1 hExtLP1).2 rfl (fperm% hF1)

private theorem q_rou_fmpq_step {Γ : Env} {arbPtr poolPtr s0 resPtr awPtr fracPtr : BitVec 64}
    {c0 u3 alloc1 : Nat} {stP1 : PoolState} {Phi : FmpzPoly} {vPi : ArbVal} {qRat : Rat}
    {dP1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP1 : Mem 64} {wpArg : Arg Val i64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hArbFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec) (hwfP1 : stP1.Wf)
    (hmP1 : (ArbCtxPtrs arbPtr poolPtr stP1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbAt stP1 awPtr vPi ⋆ ArbSlot (awPtr + 40#64) ⋆ BigRat.AtRat stP1 fracPtr qRat ⋆
      WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ R) mP1)
    (hK : ∀ (rc : BitVec 64) (stP2 : PoolState) (vFq : ArbVal) (mP2 : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stP2.Wf → stP1.Extends stP2 →
      (rc = 1#64 → vFq.contains (CReal.ofRat qRat) →
        (ArbCtxPtrs arbPtr poolPtr stP2 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbAt stP2 awPtr vPi ⋆ ArbAt stP2 (awPtr + 40#64) vFq ⋆ BigRat.AtRat stP2 fracPtr qRat ⋆
         WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ R) mP2 →
        wp Γ Q X (k (1#64, ())) mP2) ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr stP2 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         ArbSlot awPtr ⋆ ArbSlot (awPtr + 40#64) ⋆ BigRat.Slot fracPtr ⋆
         WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ R) mP2 →
        wp Γ Q X (k (0#64, ())) mP2)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_fmpq"
      (Arg.var arbPtr, Arg.var (awPtr + BitVec.signExtend 64 (1 : BitVec 32) * 40#64),
       Arg.var fracPtr, wpArg, ()) k) mP1 := by
  have hse : BitVec.signExtend 64 (1 : BitVec 32) * 40#64 = 40#64 := by decide
  refine wp_call_spec hArbFmpq ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, stP1, c0 - u3, qRat, _, hwfP1,
    by rw [hse]; fperm hmP1,
    fun rc stP2 vFq mP2 h01 hwfP2 hExt12 => ⟨fun h1 hvFq hmP2 => ?_, fun h0 hmP2 => ?_⟩⟩
  · subst h1; rw [hse] at hmP2
    have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
      (fperm% hmP2 : (WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ _) mP2)
    have hPi2 := sep_mono (P' := ArbAt stP2 awPtr vPi) (fun _ h => q_arbAt_mono hExt12 h)
      (fperm% hP2 : (ArbAt stP1 awPtr vPi ⋆ _) mP2)
    exact (hK 1#64 stP2 vFq mP2 h01 hwfP2 hExt12).1 rfl hvFq (fperm% hPi2)
  · subst h0; rw [hse] at hmP2
    have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
      (fperm% hmP2 : (WithDom (FmpzPolyAtCap stP1 resPtr Phi alloc1) dP1 ⋆ _) mP2)
    have hAwS := q_arbAt_to_slot_sep (fperm% hP2 : (ArbAt stP1 awPtr vPi ⋆ _) mP2)
    have hFrS := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (fperm% hAwS : (BigRat.AtRat stP2 fracPtr qRat ⋆ _) mP2)
    exact (hK 0#64 stP2 vFq mP2 h01 hwfP2 hExt12).2 rfl (fperm% hFrS)

private theorem q_rou_br_norm_step {Γ : Env} {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 st3 : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {prN qrN : Nat} {z0 : CComplex}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64} {hp hq : BitVec 64}
    {Q : Post [i64]} {X : XPost} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hwf3 : st3.Wf) (hExt13 : st1.Extends st3) (hqrGe1 : 1 ≤ qrN) (hcop : Nat.gcd prN qrN = 1)
    (hu3Val : u3 = 256) (hawEq : awPtr = s0) (hzS : zargPtr = s0 + 80#64)
    (hfS : fracPtr = s0 + 240#64)
    (hhpD : BigInt.Denotes st3 hp (prN : Int)) (hhqD : BigInt.Denotes st3 hq (qrN : Int))
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      region s0 u3 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆
      WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m3)
    (hK : ∀ (rcB : BitVec 64) (st4 : PoolState) (m4 : Mem 64),
      (rcB = 0#64 ∨ rcB = 1#64) → st4.Wf → st3.Extends st4 →
      (rcB = 1#64 →
        RouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr fracPtr
          c0 u3 alloc1 ar1 Phi ((prN : Rat) / (qrN : Rat)) dP1 dE0 R st4 m4 →
        wp Γ Q X (k (1#64, ())) m4) ∧
      (rcB = 0#64 →
        RouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1
          Phi z0 dP1 dE0 R 0#64 m4 →
        wp Γ Q X (k (0#64, ())) m4)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
      (Arg.var poolPtr, Arg.var fracPtr, Arg.var hp, Arg.var hq, ()) k) m3 := by
  have hcarve := q_rou_carve_256 hu3Val hawEq hzS hfS
    (fperm% hm3 : (region s0 u3 ⋆ _) m3)
  obtain ⟨hc3', hs3', hfit3', hAcb3⟩ := arbCtxPtrs_to_acbCtx (fperm% hcarve :
    (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) m3)
  unfold AcbCtxPtrs at hAcb3
  refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, (prN : Int), (qrN : Int), _, hwf3, hhpD, hhqD, fperm% hAcb3,
    fun rcB st4 m4 h01 hwf4 hExt34 => ⟨fun h1B hqrNeI hm4 => ?_, fun h0B hm4 => ?_⟩⟩
  · subst h1B
    have hP4 := sep_mono (P' := WithDom (FmpzPolyAtCap st4 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt34 h)
      (fperm% hm4 : (WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆ _) m4)
    have hAtR : BigRat.At st4 fracPtr (BigRat.mkNorm (prN : Int) (qrN : Int) hqrNeI) =
        BigRat.AtRat st4 fracPtr ((prN : Rat) / (qrN : Rat)) := by
      unfold BigRat.AtRat; rw [q_bigRat_mkNorm_coprime hqrGe1 hcop hqrNeI]
    rw [hAtR] at hP4
    have hmLoop0 := acbCtxPtrs_to_arbCtx hc3' hs3' hfit3'
      (by unfold AcbCtxPtrs; fperm hP4 :
        (AcbCtxPtrs arbPtr poolPtr st4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) m4)
    exact (hK 1#64 st4 m4 h01 hwf4 hExt34).1 rfl (by unfold RouLoopMem; fperm hmLoop0)
  · subst h0B
    have hP4 := sep_mono (P' := WithDom (FmpzPolyAtCap st4 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt34 h)
      (fperm% hm4 : (WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆ _) m4)
    have hmArb4 := acbCtxPtrs_to_arbCtx hc3' hs3' hfit3'
      (by unfold AcbCtxPtrs; fperm hP4 :
      (AcbCtxPtrs arbPtr poolPtr st4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) m4)
    exact (hK 0#64 st4 m4 h01 hwf4 hExt34).2 rfl
      (q_rou_fail_of_slots hu3Val hawEq hzS hfS hwf4 (PoolState.Extends.trans hExt13 hExt34)
        (fperm% hmArb4))

private theorem q_rou_eval_deriv_step {Γ : Env} {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stP4 stP6 : PoolState}
    {ar1 : ArenaState} {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {vZ vEnc : AcbVal}
    {qRat : Rat} {z0 : CComplex} {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mP6 : Mem 64} {wpArg : Arg Val i64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hwfP6 : stP6.Wf) (hExt16 : st1.Extends stP6)
    (hu3Val : u3 = 256) (hawEq : awPtr = s0) (hzS : zargPtr = s0 + 80#64)
    (hfS : fracPtr = s0 + 240#64) (hdE0 : ∀ j, dE0 j ↔ inRange (resPtr + 24#64) 80 j)
    (hmP6 : (ArbCtxPtrs arbPtr poolPtr stP6 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbSlot (zargPtr + 80#64) ⋆ WithDom (FmpzPolyAtCap stP6 resPtr Phi alloc1) dP1 ⋆
      AcbAt stP6 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
      ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆
      BigRat.AtRat stP4 fracPtr qRat ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr ar1 ⋆ R) mP6)
    (hK : ∀ (rcD : BitVec 64) (stP7 : PoolState) (vD : AcbVal) (mP7 : Mem 64),
      (rcD = 0#64 ∨ rcD = 1#64) → stP7.Wf → stP6.Extends stP7 →
      (rcD = 1#64 → (∀ u, vEnc.contains u → vD.contains (evalZPolyC (zPolyDeriv Phi) u)) →
        (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
         AcbAt stP7 (zargPtr + 80#64) vD ⋆ WithDom (FmpzPolyAtCap stP7 resPtr Phi alloc1) dP1 ⋆
         AcbAt stP7 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
         ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆
         BigRat.AtRat stP4 fracPtr qRat ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         FlintArenaAt arenaPtr ar1 ⋆ R) mP7 → wp Γ Q X (k (1#64, ())) mP7) ∧
      (rcD = 0#64 →
        RouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1
          Phi z0 dP1 dE0 R 0#64 mP7 →
        wp Γ Q X (k (0#64, ())) mP7)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "qqbar_eval_poly_deriv_acb"
      (Arg.var arbPtr, Arg.var (zargPtr + BitVec.signExtend 64 (1 : BitVec 32) * 80#64),
       Arg.var resPtr, Arg.var (resPtr + 24#64), wpArg, ()) k) mP6 := by
  have hse8 : BitVec.signExtend 64 (1 : BitVec 32) * 80#64 = 80#64 := by decide
  refine wp_call_spec hEvalD ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u3, c0 - u3, stP6, Phi, alloc1, dP1, vEnc, _,
    hwfP6, by rw [hse8]; fperm hmP6,
    fun rcD stP7 vD mP7 h01 hwfP7 hExt67 => ⟨fun h1D hvD hmP7 => ?_, fun h0D hmP7 => ?_⟩⟩
  · subst h1D; rw [hse8] at hmP7
    exact (hK 1#64 stP7 vD mP7 h01 hwfP7 hExt67).1 rfl hvD (fperm% hmP7)
  · subst h0D; rw [hse8] at hmP7
    have hDrop := q_rou_drop_post_exp (zargPtr := zargPtr) (m := mP7) (fperm% hmP7)
    have hES := q_acbAt_to_slot_sep (fperm% hDrop :
      (AcbAt stP7 (resPtr + 24#64) vEnc ⋆ _) mP7)
    have hE7 := q_acbSlot_to_withDom hdE0 (fperm% hES :
      (AcbSlot (resPtr + 24#64) ⋆ _) mP7)
    exact (hK 0#64 stP7 vD mP7 h01 hwfP7 hExt67).2 rfl
      (q_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP7 (PoolState.Extends.trans hExt16 hExt67)
        (fperm% hE7))

private theorem q_rou_loop_cert {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stP4 stP6 stP7 : PoolState} {ar1 : ArenaState}
    {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {vZ vEnc vD : AcbVal} {qRat : Rat} {z0 : CComplex}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP7 : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfP7 : stP7.Wf) (hExt17 : st1.Extends stP7) (hz0Root : evalZPolyC Phi z0 = (0, 0))
    (hConZ0 : vEnc.contains z0)
    (hvD : ∀ u, vEnc.contains u → vD.contains (evalZPolyC (zPolyDeriv Phi) u))
    (hZ0 : ¬ vD.contains (0, 0)) (hdE0 : ∀ j, dE0 j ↔ inRange (resPtr + 24#64) 80 j)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbSlot (zargPtr + 80#64) ⋆ WithDom (FmpzPolyAtCap stP7 resPtr Phi alloc1) dP1 ⋆
      AcbAt stP7 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
      ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆ BigRat.AtRat stP4 fracPtr qRat ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mP7) :
    RouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 1#64 mP7 := by
  have hDrop := q_rou_drop_post_exp (zargPtr := zargPtr) (m := mP7) (fperm% hm)
  have hreg := q_rou_rejoin_256 (m := mP7) hu3 haw hz hf (fperm% hDrop)
  have hE := q_acbAt_to_withDom hdE0 (fperm% hreg :
    (AcbAt stP7 (resPtr + 24#64) vEnc ⋆ _) mP7)
  have hUniq : ∀ w : CComplex, vEnc.contains w → evalZPolyC Phi w = (0, 0) → w = z0 :=
    fun w hw hwr => by
      rw [evalZPolyC_eq_evalZPolyComplex] at hwr
      exact qqbar_unique_root_of_any_deriv_encl
        (fun u hu => by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hvD u hu)
        hZ0 w z0 hw hConZ0 hwr (by rw [← evalZPolyC_eq_evalZPolyComplex]; exact hz0Root)
  exact ⟨stP7, Or.inr rfl, hwfP7, hExt17, fun _ => ⟨vEnc, hConZ0, hUniq, fperm% hE⟩,
    fun h => absurd h (by decide)⟩

private theorem q_rou_loop_cont {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {stP4 stP6 stP7 : PoolState} {ar1 : ArenaState}
    {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {vZ vEnc : AcbVal} {qRat : Rat}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP7 : Mem 64}
    (hExt47 : stP4.Extends stP7) (hdE0 : ∀ j, dE0 j ↔ inRange (resPtr + 24#64) 80 j)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP7 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      AcbSlot (zargPtr + 80#64) ⋆ WithDom (FmpzPolyAtCap stP7 resPtr Phi alloc1) dP1 ⋆
      AcbAt stP7 (resPtr + 24#64) vEnc ⋆ ArbAt stP4 awPtr v2Pi ⋆
      ArbAt stP4 (awPtr + 40#64) vFq ⋆ AcbAt stP6 zargPtr vZ ⋆ BigRat.AtRat stP4 fracPtr qRat ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mP7) :
    RouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr fracPtr
      c0 u3 alloc1 ar1 Phi qRat dP1 dE0 R stP7 mP7 := by
  have h1 := q_arbAt_to_slot_sep (fperm% hm : (ArbAt stP4 awPtr v2Pi ⋆ _) mP7)
  have h2 := q_arbAt_to_slot_sep (fperm% h1 : (ArbAt stP4 (awPtr + 40#64) vFq ⋆ _) mP7)
  have h3 := q_acbAt_to_slot_sep (fperm% h2 : (AcbAt stP6 zargPtr vZ ⋆ _) mP7)
  have h4 := q_acbAt_to_slot_sep (fperm% h3 :
    (AcbAt stP7 (resPtr + 24#64) vEnc ⋆ _) mP7)
  have h5 := q_acbSlot_to_withDom hdE0 (fperm% h4 : (AcbSlot (resPtr + 24#64) ⋆ _) mP7)
  have h6 := sep_mono (P' := BigRat.AtRat stP7 fracPtr qRat) (fun _ h => BigRat.AtRat.mono hExt47 h)
    (fperm% h5 : (BigRat.AtRat stP4 fracPtr qRat ⋆ _) mP7)
  unfold RouLoopMem; fperm h6

private theorem q_rou_loop_fail_m {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr awPtr zargPtr
    fracPtr : BitVec 64} {c0 u3 alloc1 : Nat} {st1 stP2 stP4 : PoolState} {ar1 : ArenaState}
    {Phi : FmpzPoly} {v2Pi vFq : ArbVal} {qRat : Rat} {z0 : CComplex}
    {dP1 dE0 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP4 : Mem 64}
    (hu3 : u3 = 256) (haw : awPtr = s0) (hz : zargPtr = s0 + 80#64) (hf : fracPtr = s0 + 240#64)
    (hwfP4 : stP4.Wf) (hExt14 : st1.Extends stP4) (hExt24 : stP2.Extends stP4)
    (hm : (ArbCtxPtrs arbPtr poolPtr stP4 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      ArbSlot (zargPtr + 40#64) ⋆ ArbAt stP4 awPtr v2Pi ⋆ ArbAt stP4 (awPtr + 40#64) vFq ⋆
      ArbSlot zargPtr ⋆ AcbSlot (zargPtr + 80#64) ⋆ BigRat.AtRat stP2 fracPtr qRat ⋆
      WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar1 ⋆ R) mP4) :
    RouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr c0 u3 alloc1 st1 ar1 Phi z0
      dP1 dE0 R 0#64 mP4 := by
  have hP := sep_mono (P' := WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt24 h)
    (fperm% hm : (WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ _) mP4)
  have h1 := q_arbAt_to_slot_sep (fperm% hP : (ArbAt stP4 awPtr v2Pi ⋆ _) mP4)
  have h2 := q_arbAt_to_slot_sep (fperm% h1 : (ArbAt stP4 (awPtr + 40#64) vFq ⋆ _) mP4)
  have h3 := q_acbSlot_pack (fperm% h2 :
    (ArbSlot zargPtr ⋆ ArbSlot (zargPtr + 40#64) ⋆ _) mP4)
  have h4 := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
    (fperm% h3 : (BigRat.AtRat stP2 fracPtr qRat ⋆ _) mP4)
  exact q_rou_fail_of_slots hu3 haw hz hf hwfP4 hExt14 (fperm% h4)

private theorem q_rou_cyc_step {Γ : Env}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr : BitVec 64}
    {c0 : Nat} {st : PoolState} {ar : ArenaState} {dRes : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} {qrArg : Arg Val i64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hCyc : Γ.Has "fmpz_poly_cyclotomic" fmpzPolyCyclotomicPtrsSpec)
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      WithDom (QqbarSlot resPtr) dRes ⋆ R) m)
    (hK : ∀ (rcC : BitVec 64) (st1 : PoolState) (ar1 : ArenaState) (alloc1 : Nat)
      (dP1 dE0 : BitVec 64 → Prop) (m1 : Mem 64),
      (rcC = 0#64 ∨ rcC = 1#64) → st1.Wf → st.Extends st1 → ar1.Wf → ar.Extends ar1 →
      ar.Conserves ar1 dRes (fun j => dP1 j ∨ dE0 j) →
      c0 < 2 ^ 58 → 0 < s0.toNat → s0.toNat + c0 < 2 ^ 64 →
      (rcC = 1#64 → ∀ Phi : FmpzPoly, IsCyclotomic qrArg.val.toNat Phi →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
         WithDom (FmpzPolyAtCap st1 resPtr Phi alloc1) dP1 ⋆
         WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m1 → wp Γ Q X (k (1#64, ())) m1) ∧
      (rcC = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆
         WithDom (QqbarSlot resPtr) (fun j => dP1 j ∨ dE0 j) ⋆ R) m1 →
        wp Γ Q X (k (0#64, ())) m1)) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_cyclotomic"
      (Arg.var polyPtr, Arg.var resPtr, qrArg, ()) k) m := by
  obtain ⟨alloc0, dP0, dE0, hdRes0, hmS0⟩ := qqbarSlot_withDom_unpack (fperm% hm :
    (WithDom (QqbarSlot resPtr) dRes ⋆ _) m)
  obtain ⟨hc0, hs0, hfit, hmPoly⟩ := qqbarCtxPtrs_to_polyCtx (fperm% hmS0 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine wp_call_spec hCyc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, arenaPtr, st, ar, alloc0, dP0, _, hwfSt, hwfAr, fperm% hmPoly,
    fun rcC st1 ar1 alloc1 dP1 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 hConsP _ =>
      ⟨fun h1 Phi hCycPhi hm1 => ?_, fun h0 hm1 => ?_⟩⟩
  · subst h1
    have hCons1 : ar.Conserves ar1 dRes (fun j => dP1 j ∨ dE0 j) :=
      ArenaState.Conserves.congr (fun j => (hdRes0 j).symm) (fun _ => Iff.rfl)
        (q_conserves_or_right hConsP)
    have hmCtx1 := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (fperm% hm1 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
         region s0 c0 ⋆ _)) m1)
    exact (hK 1#64 st1 ar1 alloc1 dP1 dE0 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 hCons1 hc0 hs0 hfit).1
      rfl Phi hCycPhi (fperm% hmCtx1)
  · subst h0
    have hCons1 : ar.Conserves ar1 dRes (fun j => dP1 j ∨ dE0 j) :=
      ArenaState.Conserves.congr (fun j => (hdRes0 j).symm) (fun _ => Iff.rfl)
        (q_conserves_or_right hConsP)
    have hmCtx1 := qqbarCtxPtrs_of_polyCtx hc0 hs0 hfit (fperm% hm1 :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st1 ar1 ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) s0 ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆
         region s0 c0 ⋆ _)) m1)
    have hQslot := qqbarSlot_withDom_pack (fperm% hmCtx1 :
      (WithDom (FmpzPolySlotCap resPtr alloc1) dP1 ⋆ WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) m1)
    exact (hK 0#64 st1 ar1 alloc1 dP1 dE0 m1 h01 hwf1 hExt1 hwfAr1 hExtAr1 hCons1 hc0 hs0 hfit).2
      rfl (fperm% hQslot)

theorem qqbar_root_of_unity_wp (Γ : Env) (hT : QqbarTrigLaws)
    (hGcd : Γ.Has "qqbar_u64_gcd" qqbarU64GcdSpec)
    (hOne : Γ.Has "qqbar_one" qqbarOneFullSpec)
    (hSetSi : Γ.Has "qqbar_set_si" qqbarSetSiFullSpec)
    (hI : Γ.Has "qqbar_i" qqbarIFullSpec)
    (hAcbNeg : Γ.Has "acb_neg" acbNegFullSpec)
    (hCyc : Γ.Has "fmpz_poly_cyclotomic" fmpzPolyCyclotomicPtrsSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1OomSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hClamp : Γ.Has "qqbar_clamp_prec" qqbarClampPrecSpec)
    (hPi : Γ.Has "arb_const_pi" arbConstPiFullSpec)
    (hArbFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec)
    (hMul2Exp : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAcbExp : Γ.Has "acb_exp" acbExpFullSpec)
    (hEvalD : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hAcbZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarRootOfUnityFullSpec xs m Q X →
      Func.wp Γ qqbar_root_of_unity.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, pBv, qBv, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hqPos, hm, hQ⟩
  dsimp only [Func.wp, qqbar_root_of_unity, qqbar_root_of_unity_body]
  have hqNe0 : qBv ≠ 0#64 := fun h0 => by subst h0; simp at hqPos
  fbranch hq0 hqNz
  · exact absurd hq0 hqNe0
  fjoin_vars (inv := fun up0 m1 => m = m1 ∧ up0.toNat < qBv.toNat)
  rotate_left
  · fbranch hpGe0 hpNeg
    · rw [wp_let_urem_eq]; refine ⟨hqNe0, ?_⟩
      fsteps_straight
      exact hJ (pBv % qBv) m ⟨rfl, by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hqPos⟩
    · fsteps_straight; exact hJ ((0#64 - pBv) % qBv) m
        ⟨rfl, by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hqPos⟩
  rintro ⟨rfl, hup0Lt⟩
  fjoin_vars (inv := fun up m2 => m = m2 ∧ up.toNat < qBv.toNat)
  rotate_left
  · fbranch hpNeg hpGe0
    · fbranch hupNz hup0
      · fsteps_straight
        have hsubLt : (qBv - up0).toNat < qBv.toNat := by
          have hupPos : 1 ≤ up0.toNat := by
            have : up0.toNat ≠ 0 := fun h => hupNz (BitVec.eq_of_toNat_eq h); omega
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
        exact hJ (qBv - up0) m ⟨rfl, hsubLt⟩
      · fsteps_straight; exact hJ up0 m ⟨rfl, hup0Lt⟩
    · fsteps_straight; exact hJ up0 m ⟨rfl, hup0Lt⟩
  rintro ⟨rfl, hupLt⟩
  refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]; unfold qqbarU64GcdSpec; dsimp only
  obtain ⟨hg1, hgLe, hmulQ, hprLt, hcop, hqr2⟩ := q_root_of_unity_gcd_props hqPos hupLt
  let gNat := Nat.gcd up.toNat qBv.toNat
  have hgNat : (BitVec.ofNat 64 gNat).toNat = gNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hgNe0 : BitVec.ofNat 64 gNat ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0; rw [hgNat] at this; simp at this; omega
  rw [wp_let_udiv_eq]; refine ⟨hgNe0, ?_⟩
  rw [wp_let_udiv_eq]; refine ⟨hgNe0, ?_⟩
  let prBv := up / BitVec.ofNat 64 gNat; let qrBv := qBv / BitVec.ofNat 64 gNat
  have hprN : prBv.toNat = up.toNat / gNat := by rw [BitVec.toNat_udiv, hgNat]
  have hqrN : qrBv.toNat = qBv.toNat / gNat := by rw [BitVec.toNat_udiv, hgNat]
  fbranch hqr1 hqrNe1
  · refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    exact ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
      fun rc st' ar' dRes' m' _ hwf' hExt' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 P hm' => by
          subst h1; exact (hQ 1#64 st' ar' dRes' m' (Or.inr rfl) hwf' hExt' hwfAr' hExtAr' hCons').1
            rfl P (1, 0) (q_pow_one_unit qBv.toNat) hm',
         fun h0 hm' => by
          subst h0; exact (hQ 0#64 st' ar' dRes' m' (Or.inl rfl) hwf' hExt' hwfAr' hExtAr' hCons').2
            rfl hm'⟩⟩
  fbranch hqr2Eq hqrNe2
  · fsteps_straight; refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    have hqEven : qBv.toNat = 2 * gNat := by
      have h2 : qrBv.toNat = 2 := by simpa [qrBv, gNat] using congrArg BitVec.toNat hqr2Eq
      rw [hqrN] at h2; rw [show qBv.toNat / (up.toNat.gcd qBv.toNat) = 2 from h2] at hmulQ
      exact hmulQ.symm
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
      fun rc st' ar' dRes' m' _ hwf' hExt' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 P hm' => ?_,
         fun h0 hm' => by
          subst h0; exact (hQ 0#64 st' ar' dRes' m' (Or.inl rfl) hwf' hExt' hwfAr' hExtAr' hCons').2
            rfl hm'⟩⟩
    subst h1
    have hneg1 : (CReal.ofRat ((BitVec.signExtend 64 (-(1 : BitVec 32))).toInt : Rat),
        (0 : CReal)) = (-1, 0) :=
      congrArg (fun x => (x, (0 : CReal))) (by
        rw [show (BitVec.signExtend 64 (-(1 : BitVec 32))).toInt = -1 from by decide,
          Rat.intCast_neg, CReal.ofRat_neg]; rfl)
    rw [hneg1] at hm'
    exact (hQ 1#64 st' ar' dRes' m' (Or.inr rfl) hwf' hExt' hwfAr' hExtAr' hCons').1 rfl P (-1, 0)
      (by rw [hqEven]; exact q_pow_neg_one_even gNat) hm'
  fbranch hqr4Eq hqrNe4
  · have hq4 : qBv.toNat = 4 * gNat := by
      have h4 : qrBv.toNat = 4 := by simpa [qrBv, gNat] using congrArg BitVec.toNat hqr4Eq
      rw [hqrN] at h4; rw [show qBv.toNat / (up.toNat.gcd qBv.toNat) = 4 from h4] at hmulQ
      exact hmulQ.symm
    refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
      fun rc st1 ar1 dRes1 m1 _ hwf1 hExt1 hwfAr1 hExtAr1 hCons1 =>
        ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1; fguard
      obtain ⟨dP, dE, hdEq, hm1s⟩ := q_withDom_sep_unpack (fperm% hm1 :
        (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1] ⋆
          AcbAt st1 (resPtr + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1))) dRes1 ⋆
         _) m1)
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fbranch hpr3 hprNe3
      · fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arb (fperm% hm1s)) ?_
        fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arb_pool (by fperm hm1s)) ?_
        exact q_rou_case4_neg hAcbNeg hq4 hwf1 hExt1 hwfAr1 hExtAr1 hCons1 hdEq
          (fperm% hm1s) (fun rc m' h => by fsteps_straight; exact hJ rc m' h) hQ
      · fsteps_straight
        have hiso := q_withDom_congr (fun j => (hdEq j).symm)
          (q_rou_i_iso (s := true) (fperm% hm1s :
            (WithDom (FmpzPolyAt st1 resPtr [1, 0, 1]) dP ⋆ WithDom (AcbAt st1 (resPtr + 24#64)
              (.ball (RatBall.point 0), .ball (RatBall.point 1))) dE ⋆ _) m1))
        exact hJ 1#64 m1 ((hQ 1#64 st1 ar1 dRes1 m1 (Or.inr rfl) hwf1 hExt1 hwfAr1 hExtAr1 hCons1).1
          rfl [1, 0, 1] (0, 1) (by rw [hq4]; exact q_pow_pm_i_mult4 true gNat)
          (fperm% hiso))
    · subst h0; fguard
      fsteps_straight; exact (hQ 0#64 st1 ar1 dRes1 m1 (Or.inl rfl) hwf1 hExt1
        hwfAr1 hExtAr1 hCons1).2 rfl hm1
  have hqrNe1N : qrBv.toNat ≠ 1 := fun h => hqrNe1 (BitVec.eq_of_toNat_eq h)
  obtain ⟨hqrGe2, hprGe1⟩ := hqr2 (by rw [← hqrN]; exact hqrNe1N)
  rw [← hqrN] at hqrGe2; rw [← hprN] at hprGe1
  have hprLtQr : prBv.toNat < qrBv.toNat := by rw [hprN, hqrN]; exact hprLt
  have hcopBv : Nat.gcd prBv.toNat qrBv.toNat = 1 := by rw [hprN, hqrN]; exact hcop
  have hqrMulG : qrBv.toNat * gNat = qBv.toNat := by rw [hqrN]; exact hmulQ
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_poly (fperm% hm)) ?_
  refine q_rou_cyc_step hCyc hwfSt hwfAr (fperm% hm)
    (fun rcC st1 ar1 alloc1 dP1 dE0 m1 _ hwf1 hExt1 hwfAr1 hExtAr1 hCons1 hc0 hs0 hfit =>
      ⟨fun h1 Phi hCycPhi hmCtx1 => ?_, fun h0 hmCtx1 => ?_⟩)
  rotate_left
  · subst h0; fguard
    fsteps_straight
    exact (hQ 0#64 st1 ar1 (fun j => dP1 j ∨ dE0 j) m1 (Or.inl rfl) hwf1 hExt1
      hwfAr1 hExtAr1 hCons1).2 rfl hmCtx1
  subst h1; fguard
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arb (fperm% hmCtx1)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_scr (fperm% hmCtx1)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_cap (fperm% hmCtx1)) ?_
  let Rf1 : Mem 64 → Prop := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar1 ⋆ WithDom (FmpzPolyAtCap st1 resPtr Phi alloc1) dP1 ⋆
    WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R
  have hmArb1 : (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆
      region s0 0 ⋆ Rf1) m1 := by
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, region_zero]
    have h0 := qqbarCtxPtrs_to_arbCtx (fperm% hmCtx1 :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar1 s0 c0 ⋆ _) m1)
    dsimp only [Rf1]; fperm h0
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 80) (Nat.zero_le c0) hc0 hs0 hfit
    (by decide) hmArb1 (fun awPtr u1 mA hu1 hmA hAwOk => ?_)
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 160) hu1 hc0 hs0 hfit
    (by decide) hmA (fun zargPtr u2 mB hu2 hmB hZargOk => ?_)
  refine q_arbCtx_alloc_join_step hArbAlloc (al := 16) hu2 hc0 hs0 hfit
    (by decide) hmB (fun fracPtr u3 mC hu3 hmCReg hFracOk => ?_)
  let qRat : Rat := (prBv.toNat : Rat) / (qrBv.toNat : Rat)
  let θ : CReal := CReal.ofRat 2 * cPi * CReal.ofRat qRat
  let z0 : CComplex := cComplexExp (0, θ)
  have hPhiNe : Phi ≠ [] := q_isCyclotomic_ne_nil hCycPhi (Nat.le_trans (by decide) hqrGe2)
  obtain ⟨hPrim, hPowQ⟩ := qqbar_root_of_unity_primitive hT (g := gNat) hqrGe2 hprGe1 hprLtQr hcopBv
  have hz0Root : evalZPolyC Phi z0 = (0, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex]; exact qqbar_cyclotomic_root_of_primitive hCycPhi hPrim
  have hz0PowQ : cComplexPow z0 qBv.toNat = (1, 0) := by rw [← hqrMulG]; exact hPowQ
  let RPost := RouOkPost ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    c0 u3 alloc1 st1 ar1 Phi z0 dP1 dE0 R
  fjoin_vars (inv := fun ok mF => RPost ok mF)
  · rintro ⟨stF, hok01, hwfF, hExt1F, hOk1, hOk0⟩
    have hExt0F := PoolState.Extends.trans hExt1 hExt1F
    rcases hok01 with rfl | rfl
    · have hmF0 := hOk0 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu3 hc0 hs0 hfit
        (fperm% hmF0 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr ar1 ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
          region s0 u3 ⋆ _) mF)
      refine wp_store2 hok1 hok2 ?_; fsteps_straight
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard
      fsteps_straight
      have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc1)
        (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
        (fperm% hmR : (WithDom (FmpzPolyAtCap stF resPtr Phi alloc1) dP1 ⋆ _) mR0)
      have hQslot := qqbarSlot_withDom_pack (fperm% hPslot :
        (WithDom (FmpzPolySlotCap resPtr alloc1) dP1 ⋆
          WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mR0)
      exact hJ 0#64 mR0 ((hQ 0#64 stF ar1 (fun j => dP1 j ∨ dE0 j) mR0
        (Or.inl rfl) hwfF hExt0F hwfAr1 hExtAr1 hCons1).2 rfl (fperm% hQslot))
    · obtain ⟨encF, hConF, hUniqF, hmF⟩ := hOk1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu3 hc0 hs0 hfit
        (fperm% hmF : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr ar1 ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
          region s0 u3 ⋆ _) mF)
      refine wp_store2 hok1 hok2 ?_; fsteps_straight
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      fjoin_vars (inv := fun rcF mF => Q (rcF, ()) mF)
      · intro hqf; fsteps_straight; exact hqf
      fguard
      fsteps_straight
      exact q_rou_refine_call hRefine hwfF hExt0F hwfAr1 hExtAr1 hCons1
        hPhiNe hz0Root hz0PowQ hConF hUniqF (fperm% hmR)
        (fun rc m' h => by fsteps_straight; exact hJ rc m' h) hQ
  have hExit := hJ
  have hRetFailC : RPost 0#64 mC := ⟨st1, Or.inl rfl, hwf1, PoolState.Extends.refl st1,
     fun h => absurd h (by decide), fun _ => by dsimp only [Rf1] at hmCReg; fperm hmCReg⟩
  fbranch hawNz haw0; rotate_left
  · fsteps_straight; exact hExit 0#64 mC hRetFailC
  fbranch hzargNz hzarg0; rotate_left
  · fsteps_straight; exact hExit 0#64 mC hRetFailC
  fbranch hfracNz hfrac0; rotate_left
  · fsteps_straight; exact hExit 0#64 mC hRetFailC
  obtain ⟨hawEq0, hu1E⟩ := hAwOk hawNz
  obtain ⟨hzEq0, hu2E⟩ := hZargOk hzargNz
  obtain ⟨hfEq0, hu3E⟩ := hFracOk hfracNz
  have hawEq : awPtr = s0 := by
    rw [hawEq0, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  have hu3Val : u3 = 256 := by omega
  have hzS : zargPtr = s0 + 80#64 := by rw [hzEq0, hu1E]
  have hfS : fracPtr = s0 + 240#64 := by rw [hfEq0, hu2E, hu1E]
  dsimp only [Rf1] at hmCReg
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmCReg)) ?_
  obtain ⟨hc3, hs3, hfit3, hAcbC⟩ := arbCtxPtrs_to_acbCtx (fperm% hmCReg :
    (ArbCtxPtrs arbPtr poolPtr st1 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) mC)
  unfold AcbCtxPtrs at hAcbC
  refine q_bi_from_mag1_at hMag1 hwf1 (Or.inl rfl) (fperm% hAcbC)
    (fun hp st2 m2 hwf2 hExt12 hpRes hm2 => ?_)
  have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
    (fperm% hm2 : (WithDom (FmpzPolyAtCap st1 resPtr Phi alloc1) dP1 ⋆ _) m2)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hP2)) ?_
  refine q_bi_from_mag1_at hMag1 hwf2 (Or.inl rfl) (fperm% hP2)
    (fun hq st3 m3 hwf3 hExt23 hqRes hm3 => ?_)
  have hExt13 := PoolState.Extends.trans hExt12 hExt23
  have hP3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
    (fperm% hm3 : (WithDom (FmpzPolyAtCap st2 resPtr Phi alloc1) dP1 ⋆ _) m3)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hP3)) ?_
  refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, Phi, alloc1, dP1, _, hwf3, fperm% hP3, fun _ => ?_⟩
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, hldLenPhi, _, _⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (fperm% hP3 :
      (WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆ _) m3))
  fsteps_straight; refine wp_ld (hldLenPhi) ?_; fsteps_straight
  have hmArb3 : (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆
      region s0 u3 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr ar1 ⋆ WithDom (FmpzPolyAtCap st3 resPtr Phi alloc1) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) m3 := by
    have h0 := acbCtxPtrs_to_arbCtx hc3 hs3 hfit3 (by unfold AcbCtxPtrs; fperm hP3 :
      (AcbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u3) (c0 - u3) ⋆ _) m3)
    fperm h0
  fjoin_vars (inv := fun okI mI => RPost okI mI)
  · intro hI; fsteps_straight; exact hExit okI mI hI
  have hIfExit := hJ
  have hRetFail3 : RPost 0#64 m3 := ⟨st3, Or.inl rfl, hwf3, hExt13,
    fun h => absurd h (by decide), fun _ => by fperm hmArb3⟩
  fbranch hhpNz hhp0; rotate_left
  · fsteps_straight; exact hIfExit 0#64 m3 hRetFail3
  fbranch hhqNz hhq0; rotate_left
  · fsteps_straight; exact hIfExit 0#64 m3 hRetFail3
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmArb3)) ?_
  have hhpD : BigInt.Denotes st3 hp (prBv.toNat : Int) := by
    have h := hpRes.resolve_left hhpNz
    simp only [show ((0 : BitVec 64) = 0#64) from rfl, ↓reduceIte] at h
    exact BigInt.Denotes.mono hExt23 h
  have hhqD : BigInt.Denotes st3 hq (qrBv.toNat : Int) := by
    have h := hqRes.resolve_left hhqNz
    simp only [show ((0 : BitVec 64) = 0#64) from rfl, ↓reduceIte] at h; exact h
  refine q_rou_br_norm_step (z0 := z0) hBrNorm hwf3 hExt13 (by omega) hcopBv
    hu3Val hawEq hzS hfS hhpD hhqD (fperm% hmArb3)
    (fun rcB st4 m4 _ hwf4 hExt34 => ⟨fun h1B hmLoop0 => ?_, fun h0B hF4 => ?_⟩)
  rotate_left
  · subst h0B; fguard
    · fsteps_straight; exact hIfExit 0#64 m4 hF4
  subst h1B; fguard
  have hExt14 := PoolState.Extends.trans hExt13 hExt34
  let LM := RouLoopMem ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr
    awPtr zargPtr fracPtr c0 u3 alloc1 ar1 Phi qRat dP1 dE0 R
  fjoin_vars (inv := fun okL ipE mL => RPost okL mL)
  · intro hL; fsteps_straight; exact hIfExit okL mL hL
  have hLoopExit := hJ
  fwhile_vars (μ := fun ip => 8192 - ip.toNat)
    (inv := fun ip mL => ∃ stL : PoolState, stL.Wf ∧ st4.Extends stL ∧
      128 ≤ ip.toNat ∧ ip.toNat ≤ 8192 ∧ LM stL mL)
  rotate_left
  · exact hJ 128#64 m4 ⟨st4, hwf4, PoolState.Extends.refl st4, by decide, by decide, hmLoop0⟩
  rintro ⟨stL, hwfL, hExt4L, hip128, hipLe, hmL⟩
  have hExt1L := PoolState.Extends.trans hExt14 hExt4L
  fbranch hipOk hipDone; rotate_left
  · fsteps_straight; unfold LM RouLoopMem at hmL
    have hFrS := sep_mono (P' := BigRat.Slot fracPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (fperm% hmL : (BigRat.AtRat stL fracPtr qRat ⋆ _) mL)
    exact hLoopExit 0#64 ip mL (q_rou_fail_of_slots hu3Val hawEq hzS hfS hwfL hExt1L
      (fperm% hFrS))
  have hip4096 : ip.toNat ≤ 4096 := hipOk
  fsteps_straight; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  have hwpLe : (if arbPrecMax < (ip + 32#64).toNat then
      BitVec.ofNat 64 arbPrecMax else ip + 32#64).toNat ≤ 2 ^ 27 :=
    Nat.le_trans (q_clamp_prec_le_max (ip + 32#64)) (by unfold arbPrecMax; decide)
  fsteps_straight; refine wp_call_spec hClamp ?_; dsimp only [vals, Arg.val]
  unfold LM RouLoopMem at hmL
  refine q_rou_pi_step hPi hwfL hwpLe (fperm% hmL)
    (fun rcPi stP1 vPi mP1 _ hwfP1 hExtLP1 => ⟨fun h1P hvPi hmP1 => ?_, fun h0P hmP1 => ?_⟩)
  rotate_left
  · subst h0P; fguard
    fsteps_straight; exact hLoopExit 0#64 ip mP1 (q_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP1
      (PoolState.Extends.trans hExt1L hExtLP1) (fperm% hmP1))
  subst h1P; fguard
  fsteps_straight
  refine q_rou_fmpq_step hArbFmpq hwfP1 (fperm% hmP1)
    (fun rcFq stP2 vFq mP2 _ hwfP2 hExt12 => ⟨fun h1F hvFq hmP2 => ?_, fun h0F hmP2 => ?_⟩)
  rotate_left
  · subst h0F; fguard
    fsteps_straight; exact hLoopExit 0#64 ip mP2 (q_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP2
      (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP1 hExt12))
      (fperm% hmP2))
  subst h1F; dsimp only
  have hExtLP2 := PoolState.Extends.trans hExtLP1 hExt12
  fguard
  fsteps_straight; refine wp_call_spec hMul2Exp ?_; dsimp only [vals, Arg.val]
  refine ⟨stP2, vPi, _, hwfP2, by unfold ArbUnaryPre; simp only [↓reduceIte]; fperm hmP2,
    fun v2Pi mP3 hv2Pi _ _ hmP3 => ?_⟩
  dsimp only; unfold ArbUnaryRest at hmP3; simp only [↓reduceIte] at hmP3
  have hv2PiC : v2Pi.contains (CReal.ofRat 2 * cPi) := by
    have h0 := hv2Pi cPi hvPi
    rw [show dyadicVal 1 (1#64 : BitVec 64).toInt = 2 from q_dyadicVal_1_se1] at h0
    rwa [CReal.mul_comm] at h0
  have hzUnp := q_acbSlot_unpack (fperm% hmP3 : (AcbSlot zargPtr ⋆ _) mP3)
  fsteps_straight
  refine q_rou_mul_step hArbMul hwfP2 hawEq hzS (fperm% hzUnp)
    (fun rcM stP4 vTh mP4 _ hwfP4 hExt24 => ⟨fun h1M hvTh hmP4 => ?_, fun h0M hmP4 => ?_⟩)
  rotate_left
  · subst h0M; fguard
    fsteps_straight; exact hLoopExit 0#64 ip mP4 (q_rou_loop_fail_m hu3Val hawEq hzS hfS hwfP4
      (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP2 hExt24))
      hExt24 (fperm% hmP4))
  subst h1M; dsimp only
  have hExtLP4 := PoolState.Extends.trans hExtLP2 hExt24
  have hP_P4 := sep_mono (P' := WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt24 h)
    (fperm% hmP4 : (WithDom (FmpzPolyAtCap stP2 resPtr Phi alloc1) dP1 ⋆ _) mP4)
  have hFR_P4 := sep_mono (P' := BigRat.AtRat stP4 fracPtr qRat)
    (fun _ h => BigRat.AtRat.mono hExt24 h)
    (fperm% hP_P4 : (BigRat.AtRat stP2 fracPtr qRat ⋆ _) mP4)
  fguard
  refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
  refine ⟨stP4, _, hwfP4, fperm% hFR_P4, fun mP5 hmP5 => ?_⟩
  dsimp only
  have hzPack := q_acbAt_pack (fperm% hmP5 :
    (ArbAt stP4 zargPtr (.ball (RatBall.point 0)) ⋆ ArbAt stP4 (zargPtr + 40#64) vTh ⋆ _) mP5)
  have hvZarg : AcbVal.contains (0, θ) (.ball (RatBall.point 0), vTh) :=
    ⟨ArbVal.contains_point 0, hvTh _ _ hv2PiC hvFq⟩
  fsteps_straight
  refine q_rou_exp_step hAcbExp hwfP4 (by omega) (fperm% hzPack)
    (fun rcE stP6 vEnc mP6 _ hwfP6 hExt46 => ⟨fun h1E hvEnc hdE0 hmP6 => ?_, fun h0E hmP6 => ?_⟩)
  rotate_left
  · subst h0E; fguard
    fsteps_straight
    have hP_P6 := sep_mono (P' := WithDom (FmpzPolyAtCap stP6 resPtr Phi alloc1) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt46 h)
      (fperm% hmP6 : (WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1 ⋆ _) mP6)
    have hDrop := q_rou_drop_post_exp (zargPtr := zargPtr) (m := mP6) (fperm% hP_P6)
    exact hLoopExit 0#64 ip mP6 (q_rou_fail_of_slots hu3Val hawEq hzS hfS hwfP6
      (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtLP4 hExt46))
      (fperm% hDrop))
  subst h1E; dsimp only
  have hExtLP6 := PoolState.Extends.trans hExtLP4 hExt46
  have hP_P6 := sep_mono (P' := WithDom (FmpzPolyAtCap stP6 resPtr Phi alloc1) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt46 h)
    (fperm% hmP6 : (WithDom (FmpzPolyAtCap stP4 resPtr Phi alloc1) dP1 ⋆ _) mP6)
  fguard
  fsteps_straight
  refine q_rou_eval_deriv_step (z0 := z0) hEvalD hwfP6 (PoolState.Extends.trans hExt1L hExtLP6)
    hu3Val hawEq hzS hfS hdE0 (fperm% hP_P6)
    (fun rcD stP7 vD mP7 _ hwfP7 hExt67 => ⟨fun h1D hvD hmP7 => ?_, fun h0D hF7 => ?_⟩)
  rotate_left
  · subst h0D; fguard
    fsteps_straight; exact hLoopExit 0#64 ip mP7 hF7
  subst h1D; dsimp only
  have hExt47 := PoolState.Extends.trans hExt46 hExt67
  have hExtLP7 := PoolState.Extends.trans hExtLP6 hExt67
  fguard
  fsteps_straight; refine wp_ld (arbCtxPtrs_load_pool (fperm% hmP7)) ?_; fsteps_straight
  refine q_rou_acb_zero_step hAcbZero hwfP7 (by fperm! hmP7) (fun rcZ hZ0 hZ1S7 => ?_)
  fbranch hcz0 hczNz
  · fsteps_straight
    exact hLoopExit 1#64 ip mP7 (q_rou_loop_cert hu3Val hawEq hzS hfS hwfP7
      (PoolState.Extends.trans hExt1L hExtLP7) hz0Root (hvEnc (0, θ) hvZarg) hvD (hZ0 hcz0) hdE0
      (fperm% hZ1S7))
  · have hip2N : (ip * 2#64).toNat = ip.toNat * 2 := by
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    fsteps_straight; exact hBack (ip * 2#64) mP7 (by omega) ⟨stP7, hwfP7,
      PoolState.Extends.trans hExt4L hExtLP7, by omega, by omega,
      q_rou_loop_cont hExt47 hdE0 (fperm% hZ1S7)⟩

/-! ## 50. `qqbar_sqrt_ui_wp` -/

private theorem q_sqrt_ui_pn_root (n : Nat) :
    evalZPolyC [-(n : Int), 0, 1] (cSqrt (CReal.ofRat (n : Rat)), 0) = (0, 0) := by
  rw [evalZPolyC_eq_evalZPolyComplex]
  have hsq := cSqrt_mul_self ((CReal.ofRat_le_iff 0 (n : Rat)).mpr Rat.natCast_nonneg)
  have h0 : CComplex.ofRat ((0 : Int) : Rat) = (0 : CComplex) := rfl
  have h1 : CComplex.ofRat ((1 : Int) : Rat) = (1 : CComplex) := rfl
  change CComplex.ofRat ((-(n : Int) : Int) : Rat) +
    (cSqrt (CReal.ofRat (n : Rat)), 0) * (CComplex.ofRat ((0 : Int) : Rat) +
      (cSqrt (CReal.ofRat (n : Rat)), 0) *
        (CComplex.ofRat ((1 : Int) : Rat) + _ * 0)) = (0 : CComplex)
  have hsqC : (cSqrt (CReal.ofRat (n : Rat)), (0 : CReal)) *
      (cSqrt (CReal.ofRat (n : Rat)), (0 : CReal)) = CComplex.ofRat (n : Rat) := by
    apply Prod.ext
    · change cSqrt (CReal.ofRat (n : Rat)) * cSqrt (CReal.ofRat (n : Rat)) - 0 * 0 =
        CReal.ofRat (n : Rat)
      rw [hsq]; grind
    · change cSqrt (CReal.ofRat (n : Rat)) * 0 + 0 * cSqrt (CReal.ofRat (n : Rat)) = 0; grind
  rw [h0, h1, Rat.intCast_neg, Rat.intCast_natCast, CComplex.ofRat_neg_grind]
  grind

theorem qqbar_sqrt_ui_wp (Γ : Env)
    (hIsqrt : Γ.Has "qqbar_u64_isqrt" qqbarU64IsqrtSpec)
    (hSetSi : Γ.Has "qqbar_set_si" qqbarSetSiFullSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1OomSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hArbAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbFmpz : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hArbSqrt : Γ.Has "arb_sqrt" arbSqrtFullSpec)
    (hArbPos : Γ.Has "arb_is_positive" arbIsPositiveFullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec) :
    ∀ xs m Q X, qqbarSqrtUiFullSpec xs m Q X → Func.wp Γ qqbar_sqrt_ui.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, nBv, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_sqrt_ui, qqbar_sqrt_ui_body]
  refine wp_call_spec hIsqrt ?_; unfold qqbarU64IsqrtSpec
  intro sBv hsLo hsHi hsLt32
  have hsSqNat : (sBv * sBv).toNat = sBv.toNat * sBv.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by
      calc sBv.toNat * sBv.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hsLt32 hsLt32
        _ = 2 ^ 64 := by decide)]
  fbranch hPerf hNonPerf
  · have hsqEq : sBv.toNat * sBv.toNat = nBv.toNat := by
      have := congrArg BitVec.toNat hPerf; rwa [hsSqNat] at this
    refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes, R, hwfSt, hwfAr, hm,
      fun rc st' ar' dRes' m' _ hwf' hExt' hwfAr' hExtAr' hCons' =>
        ⟨fun h1 P hm' => ?_,
         fun h0 hm' => by
           subst h0
           exact (hQ 0#64 st' ar' dRes' m' (Or.inl rfl) hwf' hExt' hwfAr' hExtAr' hCons').2
             rfl hm'⟩⟩
    subst h1
    have hsInt : sBv.toInt = (sBv.toNat : Int) := q_bv64_toInt_of_lt_2_63 (by omega)
    rw [hsInt, Rat.intCast_natCast, q_sqrt_ui_perfect hsqEq] at hm'
    exact (hQ 1#64 st' ar' dRes' m' (Or.inr rfl) hwf' hExt' hwfAr' hExtAr' hCons').1 rfl P hm'
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_poly (fperm% hm)) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_pool (fperm% hm)) ?_
  obtain ⟨hc0, hs0, hfit, hctxU⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆ _) m)
  refine q_bi_from_mag1_at hMag1 hwfSt (Or.inr rfl) (fperm% hctxU)
    (fun negN st1 m1 hwf1 hExt1 hnegRes hm1 => ?_)
  refine q_bi_from_mag1_at hMag1 hwf1 (Or.inl rfl) hm1
    (fun posN st2 m2 hwf2 hExt12 hposRes hm2 => ?_)
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  have hmCtx2 := qqbarCtxPtrs_pack hc0 hs0 hfit (fperm% hm2 :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
     FlintArenaAt arenaPtr ar ⋆ region s0 c0 ⋆ _) m2)
  obtain ⟨alloc0, dP0, dE0, hdRes0, hmS2⟩ := qqbarSlot_withDom_unpack
    (fperm% hmCtx2 : (WithDom (QqbarSlot resPtr) dRes ⋆ _) m2)
  have hRet0Fail := fun (arF : ArenaState) (allocF : Nat) (dPF : BitVec 64 → Prop) (mF : Mem 64)
      (hwfArF : arF.Wf) (hExtArF : ar.Extends arF) (hConsPF : ar.Conserves arF dP0 dPF)
      (hmF : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 arF s0 c0 ⋆
        WithDom (FmpzPolySlotCap resPtr allocF) dPF ⋆
        WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) mF) => by
    have hConsF : ar.Conserves arF dRes (fun k => dPF k ∨ dE0 k) :=
      ArenaState.Conserves.congr (fun k => (hdRes0 k).symm) (fun _ => Iff.rfl)
        (q_conserves_or_right hConsPF)
    have hQslot := qqbarSlot_withDom_pack (fperm% hmF :
      (WithDom (FmpzPolySlotCap resPtr allocF) dPF ⋆
        WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mF)
    exact (hQ 0#64 st2 arF (fun k => dPF k ∨ dE0 k) mF (Or.inl rfl) hwf2 hExt02
      hwfArF hExtArF hConsF).2 rfl (fperm% hQslot)
  fbranch hneg0 hnegNz
  · fsteps_straight; exact hRet0Fail ar alloc0 dP0 m2 hwfAr (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dP0) (fperm% hmS2)
  fbranch hpos0 hposNz
  · fsteps_straight; exact hRet0Fail ar alloc0 dP0 m2 hwfAr (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dP0) (fperm% hmS2)
  have hldPoly2 : loadVal m2 i64 ctxPtr = some polyPtr := q_qqbarCtxPtrs_load_poly (fperm% hmS2)
  have hldArena2 : loadVal m2 i64 (polyPtr + 8#64) = some arenaPtr :=
    q_qqbarCtxPtrs_load_arena (fperm% hmS2)
  fsteps_straight; refine wp_ld hldPoly2 ?_; fsteps_straight; refine wp_ld hldArena2 ?_
  obtain ⟨n0, ws0, hws0Len, hmBuf⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
    (fperm% hmS2 : (WithDom (FmpzPolySlotCap resPtr alloc0) dP0 ⋆ _) m2)
  obtain ⟨_, _, _, hmCtx2U⟩ := qqbarCtxPtrs_unpack (fperm% hmBuf :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar s0 c0 ⋆ _) m2)
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, n0, ws0, dP0, _, hwfAr, fperm% hmCtx2U,
    fun rcF ar1 ws1 dP1 m3 _ hwfAr1 hExtAr1 hConsP1 _ =>
      ⟨fun h1F _ h3Le _ hm3 => ?_, fun h0F _ _ hm3 => ?_⟩⟩
  rotate_left
  · subst h0F; fguard
    fsteps_straight
    have hslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr alloc0)
      (fun _ hb => ⟨n0, ws0, hws0Len, hb⟩)
      (fperm% hm3 : (WithDom (FmpzPolyBufAt resPtr n0 ws0) dP0 ⋆ _) m3)
    have hctx3 := qqbarCtxPtrs_pack hc0 hs0 hfit (fperm% hslot :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
       FlintArenaAt arenaPtr ar ⋆ region s0 c0 ⋆ _) m3)
    exact hRet0Fail ar alloc0 dP0 m3 hwfAr (ArenaState.Extends.refl ar)
      (ArenaState.Conserves.refl ar dP0) (fperm% hctx3)
  subst h1F; fguard
  have h3LeN : 3 ≤ ws1.length := by simpa using h3Le
  obtain ⟨cRes, hn0Le, hws1Lt, hdP1Eq, hflat3⟩ := q_fmpzPolyBufAt_withDom_unpack
    (fperm% hm3 : (WithDom (FmpzPolyBufAt resPtr n0 ws1) dP1 ⋆ _) m3)
  have hldC0 : loadVal m3 i64 resPtr = some cRes := loadVal_cell64 (fperm% hflat3)
  obtain ⟨hok0, ms0⟩ := store_array64 (i := 0) negN (by omega)
    (fperm% hflat3 : (array64 cRes ws1 ⋆ _) m3)
  have hldC1 : loadVal (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN) i64 resPtr =
      some cRes := loadVal_cell64 (fperm% ms0)
  obtain ⟨hok1, ms1⟩ := store_array64 (i := 1) 1#64 (by simp; omega)
    (fperm% ms0 :
      (array64 cRes (ws1.set 0 negN) ⋆ _)
        (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN))
  have hldC2 : loadVal (storeMem (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN)
      i64 (cRes + BitVec.ofNat 64 (8 * 1)) 1#64) i64 resPtr =
      some cRes := loadVal_cell64 (fperm% ms1)
  obtain ⟨hok2, ms2⟩ := store_array64 (i := 2) 3#64 (by simp; omega)
    (fperm% ms1 :
      (array64 cRes ((ws1.set 0 negN).set 1 1#64) ⋆ _)
        (storeMem (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN)
          i64 (cRes + BitVec.ofNat 64 (8 * 1)) 1#64))
  obtain ⟨hokLen, ms3⟩ := store_cell64 3#64
    (fperm% ms2 :
      (cell64 (resPtr + 8#64) (BitVec.ofNat 64 n0) ⋆ _)
        (storeMem (storeMem (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN)
          i64 (cRes + BitVec.ofNat 64 (8 * 1)) 1#64)
          i64 (cRes + BitVec.ofNat 64 (8 * 2)) 3#64))
  let wsF := ((ws1.set 0 negN).set 1 1#64).set 2 3#64
  let Pn : FmpzPoly := [-(nBv.toNat : Int), 0, 1]
  have hPnNorm : zPolyIsNormal Pn := zPolyIsNormal_of_last_ne_zero (Or.inr (by simp [Pn]))
  have hnegD2 : BigInt.Denotes st2 negN (-(nBv.toNat : Int)) := by
    have h := hnegRes.resolve_left hnegNz
    simp only [show ((1 : BitVec 64) ≠ 0#64) by decide, ↓reduceIte] at h
    exact BigInt.Denotes.mono hExt12 h
  have hposD2 : BigInt.Denotes st2 posN (nBv.toNat : Int) := by
    have h := hposRes.resolve_left hposNz
    simp only [show ((0 : BitVec 64) = 0#64) from rfl, ↓reduceIte] at h; exact h
  have hdenPn : BigIntListDenotes st2 (wsF.take 3) Pn := by
    refine BigIntListDenotes.of_getElem (by simp [Pn, wsF]; omega) fun j _ hj2 => ?_
    rw [List.getElem_take]; have hj3 : j < 3 := by simp [Pn] at hj2; exact hj2
    match j with
    | 0 => simp [wsF]; exact hnegD2
    | 1 => simp [wsF, Pn]; exact BigInt.Denotes.zero st2
    | 2 => simp [wsF, Pn]; exact BigInt.Denotes.one st2
  have hpackP := q_fmpzPolyAtCap_withDom_pack (P := Pn) (hs := wsF.take 3)
    (tail := wsF.drop 3) (alloc := ws1.length) hPnNorm
    (by simp [Pn, wsF]; omega) (by simp [wsF]; omega) hws1Lt hdenPn hdP1Eq
    (by rw [List.take_append_drop]
        change (cell64 resPtr cRes ⋆ cell64 (resPtr + 8#64) 3#64 ⋆
          cell64 (resPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cRes wsF ⋆ _)
          (storeMem (storeMem (storeMem (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN)
            i64 (cRes + BitVec.ofNat 64 (8 * 1)) 1#64)
            i64 (cRes + BitVec.ofNat 64 (8 * 2)) 3#64) i64 (resPtr + 8#64) 3#64)
        fperm ms3)
  have hctx4 := qqbarCtxPtrs_pack hc0 hs0 hfit (fperm% hpackP :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) s0 ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 c0) ⋆ BiPool.At poolPtr st2 ⋆
     FlintArenaAt arenaPtr ar1 ⋆ region s0 c0 ⋆ _)
      (storeMem (storeMem (storeMem (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN)
        i64 (cRes + BitVec.ofNat 64 (8 * 1)) 1#64)
        i64 (cRes + BitVec.ofNat 64 (8 * 2)) 3#64) i64 (resPtr + 8#64) 3#64))
  fsteps_straight; refine wp_ld hldC0 ?_
  fsteps_straight; rw [wp_store]; dsimp only [Arg.val, lift2]; refine ⟨by simpa using hok0, ?_⟩
  fsteps_straight; refine wp_ld hldC1 ?_
  fsteps_straight; rw [wp_store]; dsimp only [Arg.val, lift2]; refine ⟨by simpa using hok1, ?_⟩
  fsteps_straight; refine wp_ld hldC2 ?_
  fsteps_straight; rw [wp_store]; dsimp only [Arg.val, lift2]; refine ⟨by simpa using hok2, ?_⟩
  fsteps_straight; rw [wp_store]; dsimp only [Arg.val, lift2]; refine ⟨hokLen, ?_⟩
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_arb hctx4) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_scr hctx4) ?_
  fsteps_straight; refine wp_ld (q_qqbarCtxPtrs_load_cap hctx4) ?_
  have hctx4' : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 s0 c0 ⋆
      WithDom (FmpzPolyAtCap st2 resPtr Pn ws1.length) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R)
      (storeMem (storeMem (storeMem (storeMem m3 i64 (cRes + 0 * 8) negN)
        i64 (cRes + 1 * 8) 1) i64 (cRes + 2 * 8) 3) i64 (resPtr + 8) 3) := by
    change (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 s0 c0 ⋆
      WithDom (FmpzPolyAtCap st2 resPtr Pn ws1.length) dP1 ⋆
      WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R)
      (storeMem (storeMem (storeMem (storeMem m3 i64 (cRes + BitVec.ofNat 64 (8 * 0)) negN)
        i64 (cRes + BitVec.ofNat 64 (8 * 1)) 1#64)
        i64 (cRes + BitVec.ofNat 64 (8 * 2)) 3#64) i64 (resPtr + 8#64) 3#64)
    fperm hctx4
  generalize hm4Eq : storeMem (storeMem (storeMem (storeMem m3 i64 (cRes + 0 * 8) negN)
      i64 (cRes + 1 * 8) 1) i64 (cRes + 2 * 8) 3) i64 (resPtr + 8) 3 = m4 at hctx4' ⊢
  let RfSq : Mem 64 → Prop := cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
    cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
    FlintArenaAt arenaPtr ar1 ⋆ WithDom (FmpzPolyAtCap st2 resPtr Pn ws1.length) dP1 ⋆
    WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R
  have hmArb4 : (ArbCtxPtrs arbPtr poolPtr st2 (s0 + BitVec.ofNat 64 0) (c0 - 0) ⋆
      region s0 0 ⋆ RfSq) m4 := by
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero,
      Nat.sub_zero, region_zero]
    have h0 := qqbarCtxPtrs_to_arbCtx (fperm% hctx4' :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar1 s0 c0 ⋆ _) m4)
    dsimp only [RfSq]; fperm h0
  refine q_arbCtx_alloc_step hArbAlloc (al := 40) (Nat.zero_le c0) hc0 hs0 hfit (by decide)
    hmArb4 (fun tnPtr u1 mA hu1 hTn0 hTnNz => ?_)
  have hCons1 : ar.Conserves ar1 dRes (fun k => dP1 k ∨ dE0 k) :=
    ArenaState.Conserves.congr (fun k => (hdRes0 k).symm) (fun _ => Iff.rfl)
      (q_conserves_or_right hConsP1)
  fjoin_vars (inv := fun ok mF =>
    ∃ stF : PoolState, (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st2.Extends stF ∧
      (ok = 1#64 → ∃ encF : AcbVal,
        encF.contains (cSqrt (CReal.ofRat (nBv.toNat : Rat)), 0) ∧
        (∀ w : CComplex, encF.contains w → evalZPolyC Pn w = (0, 0) →
          w = (cSqrt (CReal.ofRat (nBv.toNat : Rat)), 0)) ∧
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         FlintArenaAt arenaPtr ar1 ⋆
         ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
         region s0 u1 ⋆ WithDom (FmpzPolyAtCap stF resPtr Pn ws1.length) dP1 ⋆
         WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ R) mF) ∧
      (ok = 0#64 →
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
         FlintArenaAt arenaPtr ar1 ⋆
         ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
         region s0 u1 ⋆ WithDom (FmpzPolyAtCap stF resPtr Pn ws1.length) dP1 ⋆
         WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ R) mF))
  · rintro ⟨stF, hok01, hwfF, hExt2F, hOk1, hOk0⟩
    have hExt0F := PoolState.Extends.trans hExt02 hExt2F
    rcases hok01 with rfl | rfl
    · have hmF0 := hOk0 rfl
      obtain ⟨hokR1, hokR2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu1 hc0 hs0 hfit
        (fperm% hmF0 : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr ar1 ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
          region s0 u1 ⋆ _) mF)
      refine wp_store2 hokR1 hokR2 ?_; fsteps_straight
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      have hPslot := withDom_mono_pred (P' := FmpzPolySlotCap resPtr ws1.length)
        (fun _ hp => fmpzPolyAtCap_to_slotCap hp)
        (fperm% hmR : (WithDom (FmpzPolyAtCap stF resPtr Pn ws1.length) dP1 ⋆ _) mR0)
      have hQslot := qqbarSlot_withDom_pack (fperm% hPslot :
        (WithDom (FmpzPolySlotCap resPtr ws1.length) dP1 ⋆
          WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mR0)
      exact (hQ 0#64 stF ar1 (fun k => dP1 k ∨ dE0 k) mR0 (Or.inl rfl) hwfF hExt0F
        hwfAr1 hExtAr1 hCons1).2 rfl (fperm% hQslot)
    · obtain ⟨encF, hConF, hUniqF, hmF⟩ := hOk1 rfl
      obtain ⟨hokR1, hokR2, hmR⟩ := q_qqbarCtxPtrs_restore_scr hu1 hc0 hs0 hfit
        (fperm% hmF : (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
          cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
          FlintArenaAt arenaPtr ar1 ⋆
          ArbCtxPtrs arbPtr poolPtr stF (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆
          region s0 u1 ⋆ _) mF)
      refine wp_store2 hokR1 hokR2 ?_; fsteps_straight
      generalize hmR0 : storeMem (storeMem mF i64 (arbPtr + 8#64) s0) i64
        (arbPtr + 16#64) (BitVec.ofNat 64 c0) = mR0 at hmR ⊢
      have hiso := qqbarIsoAt_withDom_pack (by simp) (q_sqrt_ui_pn_root nBv.toNat)
        hConF hUniqF (fperm% hmR :
          (WithDom (FmpzPolyAtCap stF resPtr Pn ws1.length) dP1 ⋆
            WithDom (AcbAt stF (resPtr + 24#64) encF) dE0 ⋆ _) mR0)
      exact (hQ 1#64 stF ar1 (fun k => dP1 k ∨ dE0 k) mR0 (Or.inr rfl) hwfF hExt0F
        hwfAr1 hExtAr1 hCons1).1 rfl Pn (fperm% hiso)
  have hExit := hJ
  fbranch htnNz htn0; rotate_left
  · fsteps_straight
    have hm0 := (hTn0 htn0).2; dsimp only [RfSq] at hm0
    exact hExit 0#64 mA ⟨st2, Or.inl rfl, hwf2, PoolState.Extends.refl st2,
      fun h => absurd h (by decide), fun _ => by fperm hm0⟩
  obtain ⟨htnEq, hu1Eq, hmN⟩ := hTnNz htnNz
  rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at htnEq
  rw [Nat.zero_add] at hu1Eq; rw [region_zero] at hmN
  have hTnSlot := sep_mono (P' := ArbSlot tnPtr) (fun _ h => q_region40_to_arbSlot h)
    (fperm% hmN : (region tnPtr 40 ⋆ _) mA)
  refine wp_call_spec hArbFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, (nBv.toNat : Int), _, hwf2, hposD2, fperm% hTnSlot, fun mB hmB => ?_⟩
  fguard
  obtain ⟨hdE0, hflatE⟩ := q_withDom_acbSlot_dom
    (fperm% hmB : (WithDom (AcbSlot (resPtr + 24#64)) dE0 ⋆ _) mB)
  have hUnpE := q_acbSlot_unpack (fperm% hflatE : (AcbSlot (resPtr + 24#64) ⋆ _) mB)
  have hreNeTn : resPtr + (24 : BitVec 64) ≠ tnPtr := by
    intro heq; rw [show (24 : BitVec 64) = 24#64 from rfl] at heq; subst heq
    have h1 := q_arbSlot_unpack (fperm% hUnpE : (ArbSlot (resPtr + 24#64) ⋆ _) mB)
    obtain ⟨_, _, _, h2⟩ := q_arbAt_unpack (fperm% h1 :
      (ArbAt st2 (resPtr + 24#64) _ ⋆ _) mB)
    obtain ⟨w1, _, _, hu1'⟩ := arfSlot_unpack (fperm% h2 :
      (ArfSlot (resPtr + 24#64) ⋆ _) mB)
    obtain ⟨w2, _, _, _, hu2'⟩ := arfAt_unpack (fperm% hu1' :
      (ArfAt st2 (resPtr + 24#64) _ ⋆ _) mB)
    exact cell64_sep_ne (fperm% hu2' :
      (cell64 (resPtr + 24#64) w1 ⋆ cell64 (resPtr + 24#64) w2 ⋆ _) mB) rfl
  fsteps_straight; refine wp_call_spec hArbSqrt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, s0 + BitVec.ofNat 64 u1, st2, c0 - u1,
    .ball (RatBall.point ((nBv.toNat : Int) : Rat)), _, hwf2, (fun _ h => by cases h),
    by unfold ArbUnaryPre; simp only [hreNeTn, ↓reduceIte]; fperm hUnpE,
    fun rcSq st3 vRe mC _ hwf3 hExt23 => ⟨fun h1Sq hvRe _ hmC => ?_, fun h0Sq hmC => ?_⟩⟩
  rotate_left
  · subst h0Sq; dsimp only
    unfold ArbUnaryRest at hmC; simp only [hreNeTn, ↓reduceIte] at hmC
    fguard
    fsteps_straight
    have hP3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 resPtr Pn ws1.length) dP1)
      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
      (fperm% hmC : (WithDom (FmpzPolyAtCap st2 resPtr Pn ws1.length) dP1 ⋆ _) mC)
    have hAcbS := q_acbSlot_pack (fperm% hP3 :
      (ArbSlot (resPtr + 24#64) ⋆ ArbSlot (resPtr + 24#64 + 40#64) ⋆ _) mC)
    have hEC := q_acbSlot_to_withDom hdE0 (fperm% hAcbS :
      (AcbSlot (resPtr + 24#64) ⋆ _) mC)
    have hregC := sep_mono (P' := region s0 u1)
      (fun _ h => by rw [hu1Eq, ← htnEq]; exact q_arbSlot_to_region40 (q_arbAt_to_slot h))
      (fperm% hEC :
        (ArbAt st3 tnPtr (.ball (RatBall.point ((nBv.toNat : Int) : Rat))) ⋆ _) mC)
    exact hExit 0#64 mC ⟨st3, Or.inl rfl, hwf3, hExt23,
      fun h => absurd h (by decide), fun _ => by fperm hregC⟩
  subst h1Sq; dsimp only
  unfold ArbUnaryRest at hmC; simp only [hreNeTn, ↓reduceIte] at hmC
  have hP3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 resPtr Pn ws1.length) dP1)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
    (fperm% hmC : (WithDom (FmpzPolyAtCap st2 resPtr Pn ws1.length) dP1 ⋆ _) mC)
  fguard
  have hldPoolC : loadVal mC i64 arbPtr = some poolPtr := arbCtxPtrs_load_pool (fperm% hP3)
  fsteps_straight; refine wp_ld (hldPoolC) ?_
  obtain ⟨hc1, hs1, hfit1, hAcbC⟩ := arbCtxPtrs_to_acbCtx (fperm% hP3 :
    (ArbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ _) mC)
  unfold AcbCtxPtrs at hAcbC
  refine wp_call_spec hArbPos ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, vRe, _, hwf3,
    q_arbReads_of_arbAt (fperm% hAcbC : (ArbAt st3 (resPtr + 24#64) vRe ⋆ _) mC),
    fperm% hAcbC, fun rcP h01P _ hPosP => ?_⟩
  dsimp only
  have hArbC := acbCtxPtrs_to_arbCtx hc1 hs1 hfit1 (by unfold AcbCtxPtrs; fperm hAcbC :
    (AcbCtxPtrs arbPtr poolPtr st3 (s0 + BitVec.ofNat 64 u1) (c0 - u1) ⋆ _) mC)
  fbranch hposNz' hpos0'
  · have hrcP1 : rcP = 1#64 := h01P.resolve_left hposNz'
    fsteps_straight; refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, _, hwf3, fperm!% hArbC, fun mD hmD => ?_⟩
    dsimp only
    have hAcbD := q_acbAt_pack (fperm!% hmD :
      (ArbAt st3 (resPtr + 24#64) vRe ⋆
        ArbAt st3 (resPtr + 24#64 + 40#64) (.ball (RatBall.point 0)) ⋆ _) mD)
    have hED := q_acbAt_to_withDom hdE0 (fperm% hAcbD :
      (AcbAt st3 (resPtr + 24#64) (vRe, .ball (RatBall.point 0)) ⋆ _) mD)
    have hregD := sep_mono (P' := region s0 u1)
      (fun _ h => by rw [hu1Eq, ← htnEq]; exact q_arbSlot_to_region40 (q_arbAt_to_slot h))
      (fperm% hED :
        (ArbAt st3 tnPtr (.ball (RatBall.point ((nBv.toNat : Int) : Rat))) ⋆ _) mD)
    have hConSqrt : AcbVal.contains (cSqrt (CReal.ofRat (nBv.toNat : Rat)), 0)
        (vRe, ArbVal.ball (RatBall.point 0)) :=
      ⟨hvRe (CReal.ofRat (nBv.toNat : Rat))
        (by rw [Rat.intCast_natCast]; exact ArbVal.contains_point _)
        ((CReal.ofRat_le_iff 0 _).mpr Rat.natCast_nonneg),
       ArbVal.contains_point 0⟩
    have hUniqSqrt : ∀ w : CComplex, AcbVal.contains w (vRe, ArbVal.ball (RatBall.point 0)) →
        evalZPolyC Pn w = (0, 0) → w = (cSqrt (CReal.ofRat (nBv.toNat : Rat)), 0) :=
      fun w ⟨hw1, hw2⟩ hwRoot => by
        rw [evalZPolyC_eq_evalZPolyComplex] at hwRoot
        exact evalZPolyComplex_x2_minus_n_pos_unique (hPosP hrcP1 w.1 hw1)
          (q_arbVal_point_eq hw2) hwRoot
    fsteps_straight; exact hExit 1#64 mD ⟨st3, Or.inr rfl, hwf3, hExt23,
      fun _ => ⟨(vRe, .ball (RatBall.point 0)), hConSqrt, hUniqSqrt,
        fperm% hregD⟩, fun h => absurd h (by decide)⟩
  · fsteps_straight
    have hReS := q_arbAt_to_slot_sep (fperm% hArbC :
      (ArbAt st3 (resPtr + 24#64) vRe ⋆ _) mC)
    have hAcbS := q_acbSlot_pack (fperm% hReS :
      (ArbSlot (resPtr + 24#64) ⋆ ArbSlot (resPtr + 24#64 + 40#64) ⋆ _) mC)
    have hEC := q_acbSlot_to_withDom hdE0 (fperm% hAcbS :
      (AcbSlot (resPtr + 24#64) ⋆ _) mC)
    have hregC := sep_mono (P' := region s0 u1)
      (fun _ h => by rw [hu1Eq, ← htnEq]; exact q_arbSlot_to_region40 (q_arbAt_to_slot h))
      (fperm% hEC :
        (ArbAt st3 tnPtr (.ball (RatBall.point ((nBv.toNat : Int) : Rat))) ⋆ _) mC)
    exact hExit 0#64 mC ⟨st3, Or.inl rfl, hwf3, hExt23,
      fun h => absurd h (by decide), fun _ => by fperm hregC⟩

/-! ## 3. Shared Unary `Qqbar` Helpers (`QqbarUnary` / `QqbarPowRat` / `QqbarOps`) -/

theorem q_qqbarUnaryDom_pre_to_fail {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m) :
    (QqbarUnaryDomFail st resPtr xPtr Px zx dRes dX ⋆ R) m := by
  unfold QqbarUnaryDomPre at hm; unfold QqbarUnaryDomFail QqbarUnaryDomRest
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm ⊢
    have h := withDom_mono_pred (P' := QqbarSlot resPtr) (fun _ h0 => qqbarIsoAt_to_slot h0) hm
    fperm h
  · simp only [heq, ↓reduceIte] at hm ⊢; fperm hm

theorem q_qqbarUnaryDom_x_iso {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {zx : CComplex} {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m) :
    ∃ R' : Mem 64 → Prop, (QqbarIsoAt st xPtr Px zx ⋆ R') m := by
  unfold QqbarUnaryDomPre at hm
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm; exact ⟨R, withDom_elim hm⟩
  · simp only [heq, ↓reduceIte] at hm
    exact ⟨WithDom (QqbarSlot resPtr) dRes ⋆ R,
      withDom_elim (fperm% hm : (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ _) m)⟩

theorem q_fmpzPolyUnaryCapPre_x_reads {st : PoolState} {resPtr xPtr : BitVec 64} {Px : FmpzPoly}
    {allocR allocX : Nat} {dPR dPX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m) :
    FmpzPolyReads st m xPtr Px := by
  unfold FmpzPolyUnaryCapPre at hm
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm
    exact fmpzPolyAtCap_reads (withDom_elim hm)
  · simp only [heq, ↓reduceIte] at hm
    exact fmpzPolyAtCap_reads (withDom_elim (fperm% hm :
      (WithDom (FmpzPolyAtCap st xPtr Px allocX) dPX ⋆ _) m))

theorem q_unary_const_call {Γ : Env} {sym : Sym} {zVal : CComplex}
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr s0 resPtr xPtr : BitVec 64} {c0 : Nat}
    {st : PoolState} {ar : ArenaState} {Px : FmpzPoly} {zx : CComplex}
    {dRes dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hCall : Γ.Has sym (qqbarConstFullSpec zVal))
    (hwfSt : st.Wf) (hwfAr : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar s0 c0 ⋆
      QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dRes dRes' →
      (rc = 1#64 → ∀ Pr : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomPost st' resPtr xPtr Px Pr zx zVal dRes' dX ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' s0 c0 ⋆
          QqbarUnaryDomFail st' resPtr xPtr Px zx dRes' dX ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) sym
      (Arg.var ctxPtr, Arg.var resPtr, ()) fun p => Expr.ret (Arg.var p.fst, ())) m := by
  have hmF := q_qqbarUnaryDom_pre_to_fail (fperm% hm :
    (QqbarUnaryDomPre st resPtr xPtr Px zx dRes dX ⋆ _) m)
  unfold QqbarUnaryDomFail at hmF
  refine wp_call_spec hCall ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, s0, c0, st, ar, dRes,
    QqbarUnaryDomRest st resPtr xPtr Px zx dX ⋆ R, hwfSt, hwfAr, fperm% hmF,
    fun rc st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons' =>
      ⟨fun h1 Pr hm' => ?_, fun h0 hm' => ?_⟩⟩
  · subst h1
    have hRest' := sep_mono (P' := QqbarUnaryDomRest st' resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (fperm% hm' : (QqbarUnaryDomRest st resPtr xPtr Px zx dX ⋆ _) m')
    exact (hQ 1#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').1 rfl Pr
      (by unfold QqbarUnaryDomPost; fperm hRest')
  · subst h0
    have hRest' := sep_mono (P' := QqbarUnaryDomRest st' resPtr xPtr Px zx dX)
      (fun _ h => QqbarUnaryDomRest.mono hExt' h)
      (fperm% hm' : (QqbarUnaryDomRest st resPtr xPtr Px zx dX ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes' m' h01 hwf' hExt' hwfAr' hExtAr' hCons').2 rfl
      (by unfold QqbarUnaryDomFail; fperm hRest')

theorem q_unary_acb_set_zx {rs : List Ty} {Γ : Env} {st : PoolState}
    {dstPtr resPtr xPtr : BitVec 64} {encX : AcbVal} {dER dEX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) (hwf : st.Wf)
    (hm : (AcbSlot dstPtr ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m)
    (hK : ∀ m', (AcbAt st dstPtr encX ⋆
      (if resPtr = xPtr then WithDom (AcbAt st (resPtr + 24#64) encX) dER
       else WithDom (AcbSlot (resPtr + 24#64)) dER ⋆
            WithDom (AcbAt st (xPtr + 24#64) encX) dEX) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var dstPtr, Arg.var (xPtr + 24#64), ()) k) m := by
  by_cases heq : resPtr = xPtr
  · subst heq; simp only [↓reduceIte] at hm
    obtain ⟨hd, hf⟩ := q_withDom_acbAt_dom (fperm% hm :
      (WithDom (AcbAt st (resPtr + 24#64) encX) dER ⋆ _) m)
    refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    refine ⟨st, encX, R, hwf, fperm% hf, fun m' hm' => ?_⟩
    have hE := q_acbAt_to_withDom hd (fperm% hm' :
      (AcbAt st (resPtr + 24#64) encX ⋆ _) m')
    exact hK m' (by simp only [↓reduceIte]; fperm hE)
  · simp only [heq, ↓reduceIte] at hm
    obtain ⟨hd, hf⟩ := q_withDom_acbAt_dom (fperm% hm :
      (WithDom (AcbAt st (xPtr + 24#64) encX) dEX ⋆ _) m)
    refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
    refine ⟨st, encX, WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ R, hwf, fperm% hf,
      fun m' hm' => ?_⟩
    have hE := q_acbAt_to_withDom hd (fperm% hm' :
      (AcbAt st (xPtr + 24#64) encX ⋆ _) m')
    exact hK m' (by simp only [heq, ↓reduceIte]; fperm hE)

theorem q_unary_acb_set_res {rs : List Ty} {Γ : Env} {st : PoolState}
    {resPtr srcPtr : BitVec 64} {vSrc : AcbVal} {dER : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec) (hwf : st.Wf)
    (hm : (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ AcbAt st srcPtr vSrc ⋆ R) m)
    (hK : ∀ m', (WithDom (AcbAt st (resPtr + 24#64) vSrc) dER ⋆ AcbAt st srcPtr vSrc ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "acb_set"
      (Arg.var (resPtr + 24#64), Arg.var srcPtr, ()) k) m := by
  obtain ⟨hd, hf⟩ := q_withDom_acbSlot_dom (fperm% hm :
    (WithDom (AcbSlot (resPtr + 24#64)) dER ⋆ _) m)
  refine wp_call_spec (hAcbSet.of_le Spec.le_or_left) ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vSrc, R, hwf, fperm% hf, fun m' hm' => ?_⟩
  have hE := q_acbAt_to_withDom hd
    (fperm% hm' : (AcbAt st (resPtr + 24#64) vSrc ⋆ _) m')
  exact hK m' (fperm% hE)

theorem q_unary_refine_zx_step {rs : List Ty} {Γ : Env}
    {arbPtr poolPtr scrPtr zxPtr resPtr xPtr : BitVec 64} {scrCap allocR allocX : Nat}
    {st : PoolState} {Px : FmpzPoly} {zx : CComplex} {vz : AcbVal} {dPR dPX : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} {precArg : Arg Val i64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hwf : st.Wf) (hPxNe : Px ≠ []) (hPxEv : evalZPolyC Px zx = (0, 0))
    (hCon : vz.contains zx) (hUniq : ∀ w, vz.contains w → evalZPolyC Px w = (0, 0) → w = zx)
    (hm : (ArbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆ AcbAt st zxPtr vz ⋆
      FmpzPolyUnaryCapPre st resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (vz' : AcbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → vz'.contains zx →
        (∀ w, vz'.contains w → evalZPolyC Px w = (0, 0) → w = zx) →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbAt st' zxPtr vz' ⋆
          FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ AcbSlot zxPtr ⋆
          FmpzPolyUnaryCapPre st' resPtr xPtr Px allocR allocX dPR dPX ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zxPtr, Arg.var xPtr, precArg, ()) k) m := by
  by_cases heq : resPtr = xPtr
  · subst heq; unfold FmpzPolyUnaryCapPre at hm; simp only [↓reduceIte] at hm
    refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocR, dPR, vz, zx, R,
      hwf, hPxNe, hPxEv, hCon, hUniq, fperm% hm,
      fun rc st' vz' m' h01 hwf' hExt => ⟨fun h1 hc hu hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1; exact (hK 1#64 st' vz' m' h01 hwf' hExt).1 rfl hc hu
        (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm')
    · subst h0; exact (hK 0#64 st' vz' m' h01 hwf' hExt).2 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; fperm hm')
  · unfold FmpzPolyUnaryCapPre at hm; simp only [heq, ↓reduceIte] at hm
    refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, st, Px, allocX, dPX, vz, zx,
      WithDom (FmpzPolySlotCap resPtr allocR) dPR ⋆ R,
      hwf, hPxNe, hPxEv, hCon, hUniq, fperm% hm,
      fun rc st' vz' m' h01 hwf' hExt => ⟨fun h1 hc hu hm' => ?_, fun h0 hm' => ?_⟩⟩
    · subst h1; exact (hK 1#64 st' vz' m' h01 hwf' hExt).1 rfl hc hu
        (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm')
    · subst h0; exact (hK 0#64 st' vz' m' h01 hwf' hExt).2 rfl
        (by unfold FmpzPolyUnaryCapPre; simp only [heq, ↓reduceIte]; fperm hm')

end

#assert_std3 qqbar_root_of_unity_wp
#assert_std3 qqbar_sqrt_ui_wp

end LeanQbe.T.Examples.Flint.Proofs
