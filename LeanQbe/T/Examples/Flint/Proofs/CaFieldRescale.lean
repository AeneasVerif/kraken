/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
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
# FrameCalc WP Proofs for Homogeneous Vieta Rescaling (`Flint/Proofs/CaFieldRescale.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for the 3 homogeneous scaling helpers in `Flint/Src/CaField.lean`:
* `ca_bi_pow_u64` (exact binary-squaring BigInt exponentiation `base ^ exp`)
* `ca_mpoly_homog_scale` (in-place homogeneous rescaling by `sSrc ^ |e| * sDst ^ (D - |e|)`)
* `ca_mpoly_q_rescale` (unconditional `fmpz_mpoly_q_t` scale change `sSrc → sDst`).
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
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs}
    (h : storeOk m t p) (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

/-! ## 1. Pure Algebra & Homogeneous Rescaling Lemmas -/

private theorem int_pow_pos_rs {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by rw [Int.pow_zero]; decide
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos_rs ha n) ha

private theorem mpolyTermsSorted_map_coeff (f : MpolyTerm → Int) :
    ∀ ts : List MpolyTerm, mpolyTermsSorted ts →
      mpolyTermsSorted (ts.map fun t => ⟨f t, t.exp⟩)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: t2 :: rest, ⟨hcmp, hrest⟩ =>
    ⟨hcmp, mpolyTermsSorted_map_coeff f (t2 :: rest) hrest⟩

private theorem foldl_add_shift_rs (l : List Nat) (a : Nat) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + x), ih x]; omega

private theorem foldl_add_le_mul_rs (l : List Nat) (B : Nat) (hB : ∀ x ∈ l, x < B) :
    l.foldl (· + ·) 0 ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [foldl_add_shift_rs]
    have hx := hB x List.mem_cons_self
    have hr := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    omega

private theorem caComplexPow_ofRat_int_rs (z : Int) (n : Nat) :
    caComplexPow (CReal.ofRat (z : Rat), 0) n = (CReal.ofRat ((z ^ n : Int) : Rat), 0) := by
  induction n with
  | zero => simp [caComplexPow, CReal.ofRat_one]
  | succ k ih =>
    simp only [caComplexPow, ih, Int.pow_succ, Rat.intCast_mul, CComplex.cMul,
      CReal.mul_zero, CReal.zero_mul, CReal.sub_zero, CReal.add_zero, CReal.ofRat_mul]

private theorem evalMonomialCAux_scale_rs (s : CComplex) (α : Nat → CComplex) :
    ∀ (idx : Nat) (exp : List Nat),
      evalMonomialCAux (fun j => CComplex.cMul s (α j)) idx exp =
        CComplex.cMul (caComplexPow s (exp.foldl (· + ·) 0)) (evalMonomialCAux α idx exp)
  | _, [] => by
    simp only [evalMonomialCAux, List.foldl_nil, caComplexPow]
    exact (one_cMul_pair _).symm
  | idx, e :: es => by
    simp only [evalMonomialCAux, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_rs, evalMonomialCAux_scale_rs s α (idx + 1) es,
        caComplexPow_mul_base, caComplexPow_add]
    change (caComplexPow s e * caComplexPow (α idx) e) *
        (caComplexPow s (es.foldl (· + ·) 0) * evalMonomialCAux α (idx + 1) es) =
      (caComplexPow s e * caComplexPow s (es.foldl (· + ·) 0)) *
        (caComplexPow (α idx) e * evalMonomialCAux α (idx + 1) es)
    grind

private theorem evalMpolyC_foldl_mul_left_rs (c : CComplex) (f : MpolyTerm → CComplex) :
    ∀ (ts : List MpolyTerm) (acc : CComplex),
      ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul c (f t))) (CComplex.cMul c acc) =
        CComplex.cMul c (ts.foldl (fun a t => CComplex.cAdd a (f t)) acc)
  | [], _ => rfl
  | t :: rest, acc => by
    simp only [List.foldl_cons]
    have hdist : CComplex.cAdd (CComplex.cMul c acc) (CComplex.cMul c (f t)) =
        CComplex.cMul c (CComplex.cAdd acc (f t)) := by
      change c * acc + c * f t = c * (acc + f t); grind
    rw [hdist]
    exact evalMpolyC_foldl_mul_left_rs c f rest (CComplex.cAdd acc (f t))

public section

theorem mpolyIsCanonical_homogScale {P : FmpzMpoly} {sSrc sDst : Int} {maxDeg : Nat}
    (hCan : mpolyIsCanonical P) (hs1 : 0 < sSrc) (hs2 : 0 < sDst) :
    mpolyIsCanonical (mpolyHomogScale P sSrc sDst maxDeg) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [mpolyHomogScale, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have h1 : 0 < sSrc ^ mpolyTermDeg u := int_pow_pos_rs hs1 _
    have h2 : 0 < sDst ^ (maxDeg - mpolyTermDeg u) := int_pow_pos_rs hs2 _
    have hfac : sSrc ^ mpolyTermDeg u * sDst ^ (maxDeg - mpolyTermDeg u) ≠ 0 :=
      Int.ne_of_gt (Int.mul_pos h1 h2)
    exact ⟨Int.mul_ne_zero (hCan.1 u hu).1 hfac, (hCan.1 u hu).2⟩
  · exact mpolyTermsSorted_map_coeff _ P.terms hCan.2

#assert_std3 mpolyIsCanonical_homogScale

theorem mpolyExpsU32_homogScale {P : FmpzMpoly} {sSrc sDst : Int} {maxDeg : Nat}
    (hU32 : mpolyExpsU32 P.terms) :
    mpolyExpsU32 (mpolyHomogScale P sSrc sDst maxDeg).terms := by
  intro t ht e he
  simp only [mpolyHomogScale, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  exact hU32 u hu e he

#assert_std3 mpolyExpsU32_homogScale

theorem evalMpolyC_mpolyHomogScale (P : FmpzMpoly) (sSrc sDst : Int) (maxDeg : Nat)
    (hDeg : ∀ t ∈ P.terms, mpolyTermDeg t ≤ maxDeg) (α : Nat → CComplex) :
    evalMpolyC (mpolyHomogScale P sSrc sDst maxDeg)
      (fun j => CComplex.cMul (CReal.ofRat (sDst : Rat), 0) (α j)) =
    CComplex.cMul (caComplexPow (CReal.ofRat (sDst : Rat), 0) maxDeg)
      (evalMpolyC P (fun j => CComplex.cMul (CReal.ofRat (sSrc : Rat), 0) (α j))) := by
  let cSrc : CComplex := (CReal.ofRat (sSrc : Rat), 0)
  let cDst : CComplex := (CReal.ofRat (sDst : Rat), 0)
  unfold evalMpolyC mpolyHomogScale; dsimp only
  rw [List.foldl_map]
  have hzero : CComplex.cMul (caComplexPow cDst maxDeg) (0, 0) = (0, 0) :=
    CComplex.cMul_zero _
  have hterm : ∀ (t : MpolyTerm), mpolyTermDeg t ≤ maxDeg →
      CComplex.cMul (CReal.ofRat ((t.coeff * (sSrc ^ mpolyTermDeg t *
          sDst ^ (maxDeg - mpolyTermDeg t)) : Int) : Rat), 0)
        (evalMonomialCAux (fun j => CComplex.cMul cDst (α j)) 0 t.exp) =
      CComplex.cMul (caComplexPow cDst maxDeg)
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux (fun j => CComplex.cMul cSrc (α j)) 0 t.exp)) := by
    intro t ht
    rw [evalMonomialCAux_scale_rs cDst α 0 t.exp, evalMonomialCAux_scale_rs cSrc α 0 t.exp]
    change CComplex.cMul
        (CReal.ofRat ((t.coeff * (sSrc ^ mpolyTermDeg t *
          sDst ^ (maxDeg - mpolyTermDeg t)) : Int) : Rat), 0)
        (CComplex.cMul (caComplexPow cDst (mpolyTermDeg t)) (evalMonomialCAux α 0 t.exp)) = _
    have hcoeff :
        (CReal.ofRat ((t.coeff * (sSrc ^ mpolyTermDeg t *
          sDst ^ (maxDeg - mpolyTermDeg t)) : Int) : Rat), (0 : CReal)) =
        CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (CComplex.cMul (caComplexPow cSrc (mpolyTermDeg t))
            (caComplexPow cDst (maxDeg - mpolyTermDeg t))) := by
      rw [caComplexPow_ofRat_int_rs, caComplexPow_ofRat_int_rs]
      simp only [Rat.intCast_mul, CReal.ofRat_mul, CComplex.cMul,
        CReal.mul_zero, CReal.zero_mul, CReal.sub_zero, CReal.add_zero]
    have hpow : CComplex.cMul (caComplexPow cDst (maxDeg - mpolyTermDeg t))
        (caComplexPow cDst (mpolyTermDeg t)) = caComplexPow cDst maxDeg := by
      rw [← caComplexPow_add, Nat.sub_add_cancel ht]
    rw [hcoeff]
    have h1 :
      CComplex.cMul
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (CComplex.cMul (caComplexPow cSrc (mpolyTermDeg t))
            (caComplexPow cDst (maxDeg - mpolyTermDeg t))))
        (CComplex.cMul (caComplexPow cDst (mpolyTermDeg t)) (evalMonomialCAux α 0 t.exp)) =
      CComplex.cMul
        (CComplex.cMul (caComplexPow cDst (maxDeg - mpolyTermDeg t))
          (caComplexPow cDst (mpolyTermDeg t)))
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (CComplex.cMul (caComplexPow cSrc (mpolyTermDeg t)) (evalMonomialCAux α 0 t.exp))) := by
      change ((CReal.ofRat (t.coeff : Rat), (0 : CReal)) *
            (caComplexPow cSrc (mpolyTermDeg t) *
              caComplexPow cDst (maxDeg - mpolyTermDeg t))) *
          (caComplexPow cDst (mpolyTermDeg t) * evalMonomialCAux α 0 t.exp) =
        (caComplexPow cDst (maxDeg - mpolyTermDeg t) * caComplexPow cDst (mpolyTermDeg t)) *
          ((CReal.ofRat (t.coeff : Rat), (0 : CReal)) *
            (caComplexPow cSrc (mpolyTermDeg t) * evalMonomialCAux α 0 t.exp))
      grind
    rw [h1, hpow]; rfl
  have hfold : ∀ (ts : List MpolyTerm) (acc : CComplex),
      (∀ t ∈ ts, mpolyTermDeg t ≤ maxDeg) →
      ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul
        (CReal.ofRat ((t.coeff * (sSrc ^ mpolyTermDeg t *
          sDst ^ (maxDeg - mpolyTermDeg t)) : Int) : Rat), 0)
        (evalMonomialCAux (fun j => CComplex.cMul cDst (α j)) 0 t.exp))) acc =
      ts.foldl (fun a t => CComplex.cAdd a (CComplex.cMul (caComplexPow cDst maxDeg)
        (CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
          (evalMonomialCAux (fun j => CComplex.cMul cSrc (α j)) 0 t.exp)))) acc := by
    intro ts; induction ts with
    | nil => intro _ _; rfl
    | cons t rest ih =>
      intro acc hts
      simp only [List.foldl_cons]
      rw [hterm t (hts t List.mem_cons_self)]
      exact ih _ (fun u hu => hts u (List.mem_cons_of_mem _ hu))
  rw [hfold P.terms (0, 0) hDeg]
  have hL := evalMpolyC_foldl_mul_left_rs (caComplexPow cDst maxDeg)
    (fun t => CComplex.cMul (CReal.ofRat (t.coeff : Rat), 0)
      (evalMonomialCAux (fun j => CComplex.cMul cSrc (α j)) 0 t.exp))
    P.terms (0, 0)
  rw [hzero] at hL
  exact hL

#assert_std3 evalMpolyC_mpolyHomogScale

theorem caComplexPow_int_pos_ne_zero {s : Int} (hs : 0 < s) (D : Nat) :
    caComplexPow (CReal.ofRat (s : Rat), 0) D ≠ (0, 0) := by
  apply caComplexPow_ne_zero
  intro h0
  have h1 : (s : Rat) = 0 :=
    CReal.ofRat_inj.mp (by rw [CReal.ofRat_zero]; exact congrArg Prod.fst h0)
  have h2 := congrArg Rat.num h1
  simp only [Rat.num_intCast] at h2
  have h3 : (0 : Rat).num = 0 := rfl
  rw [h3] at h2; omega

theorem caFieldEntry_mpoly_scale_pos {exts : List CaExtEntry} {es : List Nat}
    {id : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    (hwf : (CaFieldEntry.mpoly es id iv sc vp).Wf exts) : 0 < sc := by
  obtain ⟨_, _, _, _, hF, hT, _, _⟩ := hwf
  cases iv with
  | false => have := hF rfl; omega
  | true => exact (hT rfl).1

theorem caFieldEntry_mpoly_env_eq_scale {exts : List CaExtEntry} {es : List Nat}
    {id : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    (hwf : (CaFieldEntry.mpoly es id iv sc vp).Wf exts) :
    ((CaFieldEntry.mpoly es id iv sc vp).toRef exts).env =
      fun j => CComplex.cMul (CReal.ofRat (sc : Rat), 0)
        (match es[j]? with
         | some e => match exts[e]? with | some ent => ent.kind.denote | none => (0, 0)
         | none => (0, 0)) := by
  obtain ⟨_, hBnd, _, _, hF, _, _, _⟩ := hwf
  funext j; unfold CaFieldRef.env CaFieldEntry.toRef
  cases iv with
  | false =>
    have hsc1 : sc = 1 := hF rfl; subst hsc1
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_map, Rat.intCast_one, CReal.ofRat_one]
    cases hj : es[j]? with
    | none => exact (CComplex.cMul_zero _).symm
    | some e =>
      have heLt : e < exts.length := hBnd e (List.mem_of_getElem? hj)
      simp only [Option.map_some, List.getElem?_eq_getElem heLt]
      exact (one_cMul_pair _).symm
  | true =>
    simp only [↓reduceIte, List.getElem?_map]
    cases hj : es[j]? with
    | none => exact (CComplex.cMul_zero _).symm
    | some e => simp only [Option.map_some, CaExtKind.denote]; rfl

theorem caFieldFullAt_load_vietaScale {st : PoolState} {p : BitVec 64} {es : List Nat}
    {id : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldFullAt st p (.mpoly es id iv sc vp) ⋆ R) m) :
    ∃ hSc : BitVec 64, BigInt.Denotes st hSc sc ∧ loadVal m i64 (p + 88#64) = some hSc := by
  obtain ⟨m1, m2, rfl, hd, ⟨extP, idP, hSc, idCap, _, _, hDen, hF⟩, hR⟩ := sep_iff.mp hm
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hF, hR⟩
  exact ⟨hSc, hDen, loadVal_cell64 (fperm% h0)⟩

end

/-! ## 2. Private Heap & BitVec Helpers for WP Proofs -/

private theorem bv_zext32_ofNat_rs {e : Nat} (he : e < 2 ^ 32) :
    (BitVec.ofNat 32 e).zeroExtend 64 = BitVec.ofNat 64 e := by
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (by omega : e < 2 ^ 64)]

private theorem array32_append_rs {p : BitVec 64} {xs ys : List (BitVec 32)} {m : Mem 64} :
    array (t := i32) p (xs ++ ys) m ↔
      (array (t := i32) p xs ⋆ array (t := i32) (p + BitVec.ofNat 64 (4 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [array, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, array, List.length_cons]
    have h4 : BitVec.ofNat 64 i32.bytes = 4#64 := by decide
    have haddr : p + BitVec.ofNat 64 i32.bytes + BitVec.ofNat 64 (4 * xt.length) =
        p + BitVec.ofNat 64 (4 * (xt.length + 1)) := by
      rw [h4, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 4 + 4 * xt.length = 4 * (xt.length + 1) := by omega
      rw [← Nat.add_mod, this]
    constructor
    · intro h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; fperm h0
    · intro h
      have h0 : (cell (t := i32) p x ⋆ (array (t := i32) (p + BitVec.ofNat 64 i32.bytes) xt ⋆
          array (t := i32) (p + BitVec.ofNat 64 (4 * (xt.length + 1))) ys)) m := fperm% h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

private theorem array32_length_le_rs {p : BitVec 64} {es : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (array (t := i32) p es ⋆ R) m) :
    es.length ≤ 2 ^ 62 := by
  apply Classical.byContradiction; intro hgt
  have hlt : 2 ^ 62 < es.length := by omega
  have h1 : es = es.take (2 ^ 62) ++ (es[2 ^ 62]'hlt) :: es.drop (2 ^ 62 + 1) := by
    have ha := List.take_append_drop (2 ^ 62) es
    have hb : es.drop (2 ^ 62) = (es[2 ^ 62]'hlt) :: es.drop (2 ^ 62 + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [← hb]; exact ha.symm
  have htk : (es.take (2 ^ 62)).length = 2 ^ 62 := List.length_take_of_le (by omega)
  obtain ⟨w0, rest, htkEq⟩ : ∃ w0 rest, es.take (2 ^ 62) = w0 :: rest := by
    cases ht : es.take (2 ^ 62) with
    | nil => simp [ht] at htk
    | cons w0 rest => exact ⟨w0, rest, rfl⟩
  rw [h1] at hm
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hm
  rw [array32_append_rs, htk, htkEq] at ha
  simp only [array] at ha
  have hzero : p + BitVec.ofNat 64 (4 * 2 ^ 62) = p := by
    rw [show BitVec.ofNat 64 (4 * 2 ^ 62) = 0#64 by decide, BitVec.add_zero]
  rw [hzero] at ha
  obtain ⟨mA, mB, _, hdAB, hA, hB⟩ := sep_iff.mp
    (fperm% ha : (cell (t := i32) p w0 ⋆ (cell (t := i32) p (es[2 ^ 62]'hlt) ⋆
      (array (t := i32) (p + 4#64) rest ⋆ array (t := i32) (p + 4#64) (es.drop (2 ^ 62 + 1))))) ma)
  obtain ⟨mC, mD, hBeq, _, hC, _⟩ := sep_iff.mp hB
  have hp1 : p ∈ mA := by
    rw [← hA, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ mC := by
    rw [← hC, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hpB : p ∈ mB := by rw [← hBeq, union_eq, mem_union_iff]; exact Or.inl hp2
  exact (eq_empty_iff_forall_not_mem.mp hdAB p) (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hpB⟩)

private theorem mpolyEncodeExps_length_rs {nv : Nat} : ∀ {ts : List MpolyTerm},
    (∀ t ∈ ts, t.exp.length = nv) → (mpolyEncodeExps ts).length = ts.length * nv
  | [], _ => by simp [mpolyEncodeExps]
  | t :: ts, h => by
    simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [h t (List.mem_cons_self ..)]
    have ih := mpolyEncodeExps_length_rs (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [mpolyEncodeExps] at ih; rw [ih]; omega

private theorem mpolyEncodeExps_getElem_rs {nv : Nat} : ∀ {ts : List MpolyTerm}
    (hlen : ∀ t ∈ ts, t.exp.length = nv) {i v : Nat} (hi : i < ts.length) (hv : v < nv),
    ∃ hidx : i * nv + v < (mpolyEncodeExps ts).length,
      (mpolyEncodeExps ts)[i * nv + v]'hidx =
        BitVec.ofNat 32 ((ts[i]'hi).exp[v]'(by rw [hlen _ (List.getElem_mem hi)]; exact hv))
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | t :: ts, hlen, 0, v, _, hv => by
    have htl : t.exp.length = nv := hlen t (List.mem_cons_self ..)
    have hidx : 0 * nv + v < (mpolyEncodeExps (t :: ts)).length := by
      rw [mpolyEncodeExps_length_rs hlen]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    refine ⟨hidx, ?_⟩
    simp only [mpolyEncodeExps, List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
    rw [List.getElem_append_left (by simp [htl, hv]), List.getElem_map]; rfl
  | t :: ts, hlen, i + 1, v, hi, hv => by
    have htl : t.exp.length = nv := hlen t (List.mem_cons_self ..)
    have hts : ∀ u ∈ ts, u.exp.length = nv := fun u hu => hlen u (List.mem_cons_of_mem _ hu)
    obtain ⟨hidx', hget'⟩ := mpolyEncodeExps_getElem_rs hts (Nat.lt_of_succ_lt_succ hi) hv
    have hltSub : i * nv + v < ts.length * nv := by
      rw [← mpolyEncodeExps_length_rs hts]; exact hidx'
    have hidx : (i + 1) * nv + v < (mpolyEncodeExps (t :: ts)).length := by
      rw [mpolyEncodeExps_length_rs hlen]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    refine ⟨hidx, ?_⟩
    simp only [mpolyEncodeExps, List.flatMap_cons]
    have hge : (t.exp.map (BitVec.ofNat 32)).length ≤ (i + 1) * nv + v := by
      simp only [List.length_map, htl, Nat.add_mul, Nat.one_mul]; omega
    rw [List.getElem_append_right hge]
    have hsub : (i + 1) * nv + v - (t.exp.map (BitVec.ofNat 32)).length = i * nv + v := by
      simp only [List.length_map, htl, Nat.add_mul, Nat.one_mul]; omega
    simp only [hsub]; exact hget'

private theorem mpolyEncodeExps_homogScale (P : FmpzMpoly) (sSrc sDst : Int) (maxDeg : Nat) :
    mpolyEncodeExps (mpolyHomogScale P sSrc sDst maxDeg).terms = mpolyEncodeExps P.terms := by
  simp [mpolyEncodeExps, mpolyHomogScale, List.flatMap_map]

private theorem bigIntListDenotes_getElem_rs {st : PoolState} {hs : List (BitVec 64)}
    {zs : List Int} (h : BigIntListDenotes st hs zs) {k : Nat} (hk : k < zs.length) :
    ∃ hlt : k < hs.length, BigInt.Denotes st (hs[k]'hlt) (zs[k]'hk) := by
  induction hs generalizing zs k with
  | nil => cases zs with | nil => simp at hk | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      cases k with
      | zero => exact ⟨Nat.zero_lt_succ _, h.1⟩
      | succ k' =>
        obtain ⟨hlt, hd⟩ := ih h.2 (Nat.lt_of_succ_lt_succ hk)
        exact ⟨Nat.succ_lt_succ hlt, hd⟩

private theorem bigIntListDenotes_of_getElem_rs {st : PoolState} {hs : List (BitVec 64)}
    {zs : List Int} (hlen : hs.length = zs.length)
    (h : ∀ (k : Nat) (hk : k < zs.length), BigInt.Denotes st (hs[k]'(by omega)) (zs[k]'hk)) :
    BigIntListDenotes st hs zs := by
  induction hs generalizing zs with
  | nil => cases zs with | nil => trivial | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      refine ⟨h 0 (Nat.zero_lt_succ _), ih (by simpa using hlen) fun k hk => ?_⟩
      exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem cmpInt64_eq_zero_iff_rs (a b : Int) : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]; constructor <;> intro h
    · exact absurd h (by decide)
    · omega
  · by_cases hgt : b < a
    · simp only [hlt, hgt, ↓reduceIte]; constructor <;> intro h
      · exact absurd h (by decide)
      · omega
    · simp only [hlt, hgt, ↓reduceIte]; constructor <;> intro _
      · omega
      · trivial

private theorem fmpzMpolyAt_to_slot_rs {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {m : Mem 64} (hNvLt : P.nvars < 2 ^ 64) (h : FmpzMpolyAt st p P m) :
    FmpzMpolySlot p m := by
  obtain ⟨cP, eP, hs, cT, eT, hCan, _, hHs, hAl, hET, _, hC⟩ := h
  have hEncLen := mpolyEncodeExps_length_rs (nv := P.nvars) (fun t ht => (hCan.1 t ht).2)
  refine ⟨hs.length + cT.length, cP, eP, BitVec.ofNat 64 P.nvars, P.terms.length,
    hs ++ cT, mpolyEncodeExps P.terms ++ eT, by simp [hHs], by simp, hAl, ?_, hC⟩
  rw [List.length_append, hEncLen, hET, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNvLt, hHs,
    Nat.add_mul]

private theorem loadVal_mpoly_exp_rs {ePtr : BitVec 64} {P : FmpzMpoly}
    {eTail : List (BitVec 32)} {F : Mem 64 → Prop} {m : Mem 64}
    (hCan : mpolyIsCanonical P) (hNv24 : P.nvars < 2 ^ 24)
    (hLen62 : (mpolyEncodeExps P.terms ++ eTail).length ≤ 2 ^ 62)
    (hm : (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ F) m)
    {iv vv : BitVec 64} (hi : iv.toNat < P.terms.length) (hv : vv.toNat < P.nvars) :
    loadVal m i32 (ePtr + (iv * BitVec.ofNat 64 P.nvars + vv) * 4#64) =
      some (BitVec.ofNat 32 ((P.terms[iv.toNat]'hi).exp[vv.toNat]'(by
        rw [(hCan.1 _ (List.getElem_mem hi)).2]; exact hv))) := by
  obtain ⟨hidx, hget⟩ := mpolyEncodeExps_getElem_rs (fun t ht => (hCan.1 t ht).2) hi hv
  have hltE : iv.toNat * P.nvars + vv.toNat < (mpolyEncodeExps P.terms ++ eTail).length := by
    simp only [List.length_append]; omega
  have hNvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hMulNat : (iv * BitVec.ofNat 64 P.nvars).toNat = iv.toNat * P.nvars := by
    rw [BitVec.toNat_mul, hNvNat, Nat.mod_eq_of_lt (by omega)]
  have hIdxNat : (iv * BitVec.ofNat 64 P.nvars + vv).toNat = iv.toNat * P.nvars + vv.toNat := by
    rw [BitVec.toNat_add, hMulNat, Nat.mod_eq_of_lt (by omega)]
  have hAddr : ePtr + (iv * BitVec.ofNat 64 P.nvars + vv) * 4#64 =
      ePtr + BitVec.ofNat 64 (i32.bytes * (iv.toNat * P.nvars + vv.toNat)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hb4 : i32.bytes = 4 := by decide
    rw [hb4, BitVec.toNat_mul, hIdxNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (4 % 2 ^ 64 : Nat) = 4 by decide, Nat.mul_comm]
  rw [hAddr]
  have hld := loadVal_array (t := i32) (by decide) hltE hm
  rw [List.getElem_append_left hidx, hget] at hld
  exact hld

private theorem ca_mpoly_exp_step_rs {P : FmpzMpoly} {iv vv d : BitVec 64}
    (hCan : mpolyIsCanonical P) (hU32 : mpolyExpsU32 P.terms) (hNv24 : P.nvars < 2 ^ 24)
    (hi : iv.toNat < P.terms.length) (hv : vv.toNat < P.nvars)
    (hdEq : d.toNat = ((P.terms[iv.toNat]'hi).exp.take vv.toNat).foldl (· + ·) 0) :
    (d + (BitVec.ofNat 32 ((P.terms[iv.toNat]'hi).exp[vv.toNat]'(by
      rw [(hCan.1 _ (List.getElem_mem hi)).2]; exact hv))).zeroExtend 64).toNat =
      ((P.terms[iv.toNat]'hi).exp.take (vv.toNat + 1)).foldl (· + ·) 0 := by
  have hExpLen : (P.terms[iv.toNat]'hi).exp.length = P.nvars :=
    (hCan.1 _ (List.getElem_mem hi)).2
  have hExpU32 : ∀ e ∈ (P.terms[iv.toNat]'hi).exp, e < 2 ^ 32 :=
    hU32 _ (List.getElem_mem hi)
  have heU32 : (P.terms[iv.toNat]'hi).exp[vv.toNat]'(by omega) < 2 ^ 32 :=
    hExpU32 _ (List.getElem_mem (by omega))
  have hdBnd : d.toNat ≤ vv.toNat * 2 ^ 32 := by
    rw [hdEq]
    have h1 := foldl_add_le_mul_rs ((P.terms[iv.toNat]'hi).exp.take vv.toNat) (2 ^ 32)
      (fun x hx => hExpU32 x (List.mem_of_mem_take hx))
    have hlen : ((P.terms[iv.toNat]'hi).exp.take vv.toNat).length = vv.toNat :=
      List.length_take_of_le (by omega)
    rwa [hlen] at h1
  have hdMul : vv.toNat * 2 ^ 32 < 2 ^ 24 * 2 ^ 32 :=
    Nat.mul_lt_mul_of_pos_right (by omega : vv.toNat < 2 ^ 24) (by decide)
  have hZext : (BitVec.ofNat 32 ((P.terms[iv.toNat]'hi).exp[vv.toNat]'(by omega))).zeroExtend 64 =
      BitVec.ofNat 64 ((P.terms[iv.toNat]'hi).exp[vv.toNat]'(by omega)) :=
    bv_zext32_ofNat_rs heU32
  have hAddNat : (d + (BitVec.ofNat 32
      ((P.terms[iv.toNat]'hi).exp[vv.toNat]'(by omega))).zeroExtend 64).toNat =
      d.toNat + (P.terms[iv.toNat]'hi).exp[vv.toNat]'(by omega) := by
    rw [hZext, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hTkStep : (P.terms[iv.toNat]'hi).exp.take (vv.toNat + 1) =
      (P.terms[iv.toNat]'hi).exp.take vv.toNat ++
        [(P.terms[iv.toNat]'hi).exp[vv.toNat]'(by omega)] :=
    List.take_succ_eq_append_getElem (by omega)
  rw [hAddNat, hTkStep, List.foldl_append, List.foldl_cons, List.foldl_nil, hdEq]

/-! ## 3. WP Proofs (`ca_bi_pow_u64`, `ca_mpoly_homog_scale`, `ca_mpoly_q_rescale`) -/

public section

theorem ca_bi_pow_u64_wp (Γ : Env)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, caBiPowU64FullSpec xs m Q X →
      Func.wp Γ ca_bi_pow_u64.body xs m Q X := by
  rintro ⟨pool, baseH, exp, ⟨⟩⟩ m Q X ⟨st, base, R, hst, hBaseD, hm, hQ⟩
  dsimp only [Func.wp, ca_bi_pow_u64, ca_bi_pow_u64_body]
  fwhile_vars (μ := fun _ _ e => e.toNat)
    (inv := fun acc cur e ml =>
      ∃ (stL : PoolState) (accV curV : Int),
        CaPoolStep st stL ∧ BigInt.Denotes stL acc accV ∧ BigInt.Denotes stL cur curV ∧
        accV * curV ^ e.toNat = base ^ exp.toNat ∧ (BiPool.At pool stL ⋆ R) ml)
  · rintro ⟨stL, accV, curV, hStepL, hAccD, hCurD, hInv, hml⟩
    fbranch hePos heZero
    · rw [show (0 : BitVec 64).toNat = 0 from rfl] at hePos
      have hHalfEq : (e >>> 1#64).toNat = e.toNat / 2 := by
        change (e >>> (1 : Nat)).toNat = e.toNat / 2
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hHalfLt : (e >>> 1#64).toNat < e.toNat := by omega
      have hBitEq : (e &&& 1#64).toNat = e.toNat % 2 := by
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl]
        exact Nat.and_one_is_mod e.toNat
      refine wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun acc1 m1 => ∃ (st1 : PoolState) (accV1 : Int),
          CaPoolStep st st1 ∧ BigInt.Denotes st1 acc1 accV1 ∧ BigInt.Denotes st1 cur curV ∧
          accV1 = (if e.toNat % 2 = 1 then accV * curV else accV) ∧
          (BiPool.At pool st1 ⋆ R) m1)
        (fun _ acc1 m1 ⟨st1, accV1, hStep1, hAcc1D, hCur1D, hAcc1Eq, hm1⟩ => by
          fsteps_straight
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (fun cur2 m2 => ∃ (st2 : PoolState) (curV2 : Int),
              CaPoolStep st st2 ∧ BigInt.Denotes st2 acc1 accV1 ∧ BigInt.Denotes st2 cur2 curV2 ∧
              accV1 * curV2 ^ (e >>> 1#64).toNat = base ^ exp.toNat ∧
              (BiPool.At pool st2 ⋆ R) m2)
            (fun _ cur2 m2 ⟨st2, curV2, hStep2, hAcc2D, hCur2D, hInv2, hm2⟩ => by
              fsteps_straight
              exact hBack acc1 cur2 (e >>> 1#64) m2 hHalfLt
                ⟨st2, accV1, curV2, hStep2, hAcc2D, hCur2D, hInv2, hm2⟩)
            (fun J2 hJ2 => by
              fsteps_straight; fbranch hHalfPos hHalfZ
              · refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, curV, curV, R, hStep1.1, hCur1D, hCur1D, hm1,
                  fun res st2 m2 hst2 hExt2 hRes hm2 => ?_⟩
                fsteps_straight; fbranch hOom hOk
                · exact hQ 0#64 st2 m2 (CaPoolStep.trans hStep1 ⟨hst2, hExt2⟩) (Or.inl rfl) hm2
                · rcases hRes with h0 | hResD
                  · exact absurd h0 hOk
                  · have hAlg : accV1 * (curV * curV) ^ (e >>> 1#64).toNat = base ^ exp.toNat := by
                      have hSq : (curV * curV) ^ (e.toNat / 2) = curV ^ (2 * (e.toNat / 2)) := by
                        rw [show curV * curV = curV ^ 2 by rw [Int.pow_succ, Int.pow_one],
                            ← Int.pow_mul]
                      rw [hHalfEq, hSq, hAcc1Eq]
                      by_cases hmod : e.toNat % 2 = 1
                      · simp only [hmod, ↓reduceIte]
                        have hExp : curV ^ e.toNat = curV * curV ^ (2 * (e.toNat / 2)) := by
                          generalize hk : e.toNat / 2 = k
                          have h1 : e.toNat = 2 * k + 1 := by omega
                          rw [h1, Int.pow_succ, Int.mul_comm]
                        rw [Int.mul_assoc, ← hExp]; exact hInv
                      · simp only [hmod, ↓reduceIte]
                        have hExp : 2 * (e.toNat / 2) = e.toNat := by omega
                        rw [hExp]; exact hInv
                    exact hJ2 res m2 ⟨st2, curV * curV, CaPoolStep.trans hStep1 ⟨hst2, hExt2⟩,
                      BigInt.Denotes.mono hExt2 hAcc1D, hResD, hAlg, hm2⟩
              · have hHz : (e >>> 1#64).toNat = 0 := by
                  change (e >>> 1#64).toNat ≤ 0 at hHalfZ; omega
                have he1 : e.toNat = 1 := by omega
                have hAlg : accV1 * curV ^ (e >>> 1#64).toNat = base ^ exp.toNat := by
                  rw [hHz, Int.pow_zero, Int.mul_one, hAcc1Eq]
                  have hm1 : e.toNat % 2 = 1 := by omega
                  simp only [hm1, ↓reduceIte]
                  rw [he1, Int.pow_one] at hInv; exact hInv
                exact hJ2 cur m1 ⟨st1, curV, hStep1, hAcc1D, hCur1D, hAlg, hm1⟩))
        (fun J1 hJ1 => by
          fsteps_straight; fbranch hOdd hEven
          · have hm1 : e.toNat % 2 = 1 := by
              have hne : (e &&& 1#64).toNat ≠ 0 := fun h0 =>
                hOdd (BitVec.eq_of_toNat_eq h0)
              omega
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨stL, accV, curV, R, hStepL.1, hAccD, hCurD, hml,
              fun res st1 m1 hst1 hExt1 hRes hm1' => ?_⟩
            fsteps_straight; fbranch hOom hOk
            · exact hQ 0#64 st1 m1 (CaPoolStep.trans hStepL ⟨hst1, hExt1⟩) (Or.inl rfl) hm1'
            · rcases hRes with h0 | hResD
              · exact absurd h0 hOk
              · exact hJ1 res m1 ⟨st1, accV * curV, CaPoolStep.trans hStepL ⟨hst1, hExt1⟩,
                  hResD, BigInt.Denotes.mono hExt1 hCurD, by simp [hm1], hm1'⟩
          · have hm0 : e.toNat % 2 = 0 := by
              have h0 := congrArg BitVec.toNat hEven
              rw [show (1 : BitVec 64) = 1#64 from rfl, hBitEq] at h0; exact h0
            exact hJ1 acc ml ⟨stL, accV, hStepL, hAccD, hCurD, by simp [hm0], hml⟩)
    · have he0 : e.toNat = 0 := by
        have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
      rw [he0, Int.pow_zero, Int.mul_one] at hInv
      rw [hInv] at hAccD
      fsteps_straight
      exact hQ acc stL ml hStepL (Or.inr hAccD) hml
  · fsteps_straight
    exact hJ 3#64 baseH exp m ⟨st, 1, base, CaPoolStep.refl hst,
      BigInt.Denotes.one st, hBaseD, Int.one_mul _, hm⟩

#assert_std3 ca_bi_pow_u64_wp

theorem ca_mpoly_homog_scale_wp (Γ : Env)
    (hPow : Γ.Has "ca_bi_pow_u64" caBiPowU64FullSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, caMpolyHomogScaleFullSpec xs m Q X →
      Func.wp Γ ca_mpoly_homog_scale.body xs m Q X := by
  rintro ⟨pool, pPtr, sSrcH, sDstH, maxDeg, ⟨⟩⟩ m Q X
    ⟨st, P, sSrc, sDst, R, hst, hNv24, hSrcPos, hDstPos, hDegLe, hSrcD, hDstD, hm, hQ⟩
  obtain ⟨mP, mRest, hEqP, hdP,
    ⟨cPtr, ePtr, hs0, cTail, eTail, hCan, hU32, hHsLen, hAl56, hETLen, hDen0, hPCells⟩, hRest⟩ :=
    sep_iff.mp (fperm% hm : (FmpzMpolyAt st pPtr P ⋆ (BiPool.At pool st ⋆ R)) m)
  have hmU : (BiPool.At pool st ⋆ cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) ePtr ⋆
      cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
      cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hs0.length + cTail.length)) ⋆
      cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
      array64 cPtr (hs0 ++ cTail) ⋆
      array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m := by
    have h0 := sep_iff.mpr ⟨mP, mRest, hEqP, hdP, hPCells, hRest⟩; fperm h0
  have hLen62 : (mpolyEncodeExps P.terms ++ eTail).length ≤ 2 ^ 62 :=
    array32_length_le_rs (m := m) (fperm% hmU)
  have hEncLen := mpolyEncodeExps_length_rs (nv := P.nvars) (fun t ht => (hCan.1 t ht).2)
  have hNvNat : (BitVec.ofNat 64 P.nvars).toNat = P.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let scaled := mpolyHomogScale P sSrc sDst maxDeg.toNat
  have hScaledLen : scaled.terms.length = P.terms.length := by simp [scaled, mpolyHomogScale]
  have hToSlot : ∀ (st' : PoolState) (hs' : List (BitVec 64)) (m' : Mem 64),
      hs'.length = P.terms.length →
      (BiPool.At pool st' ⋆ cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) ePtr ⋆
        cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
        cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hs0.length + cTail.length)) ⋆
        cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
        array64 cPtr (hs' ++ cTail) ⋆
        array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m' →
      (BiPool.At pool st' ⋆ FmpzMpolySlot pPtr ⋆ R) m' := by
    intro st' hs' m' hhs' hm'
    have hsp : ((cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) ePtr ⋆
        cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
        cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hs0.length + cTail.length)) ⋆
        cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
        array64 cPtr (hs' ++ cTail) ⋆
        array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)) ⋆
        (BiPool.At pool st' ⋆ R)) m' := fperm% hm'
    obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
    have hSl : FmpzMpolySlot pPtr ma :=
      ⟨hs0.length + cTail.length, cPtr, ePtr, BitVec.ofNat 64 P.nvars, P.terms.length,
       hs' ++ cTail, mpolyEncodeExps P.terms ++ eTail,
       by simp [hhs'], by simp [hhs', hHsLen], hAl56,
       by rw [List.length_append, hEncLen, hETLen, hNvNat, hHsLen, Nat.add_mul], ha⟩
    have h1 := sep_iff.mpr ⟨ma, mb, hEq, hd, hSl, hb⟩; fperm h1
  have hldNv0 : loadVal m i64 (pPtr + 32#64) = some (BitVec.ofNat 64 P.nvars) :=
    loadVal_cell64 (fperm% hmU)
  dsimp only [Func.wp, ca_mpoly_homog_scale, ca_mpoly_homog_scale_body]
  fsteps_straight; refine wp_ld hldNv0 ?_; fsteps_straight
  fwhile_vars (μ := fun iv => P.terms.length - iv.toNat)
    (inv := fun iv ml =>
      ∃ (hiLe : iv.toNat ≤ P.terms.length) (stL : PoolState) (hsL : List (BitVec 64))
        (hhsL : hsL.length = P.terms.length),
        CaPoolStep st stL ∧
        (∀ (k : Nat) (hk : k < iv.toNat),
          BigInt.Denotes stL (hsL[k]'(by omega)) ((scaled.terms[k]'(by omega)).coeff)) ∧
        (∀ (k : Nat) (hk : k < P.terms.length), iv.toNat ≤ k →
          BigInt.Denotes stL (hsL[k]'(by omega)) ((P.terms[k]'hk).coeff)) ∧
        (BiPool.At pool stL ⋆ cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) ePtr ⋆
          cell64 (pPtr + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
          cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hs0.length + cTail.length)) ⋆
          cell64 (pPtr + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
          array64 cPtr (hsL ++ cTail) ⋆
          array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) ml)
  · rintro ⟨hiLe, stL, hsL, hhsL, hStepL, hDoneD, hTodoD, hml⟩
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hml)) ?_; fsteps_straight
    fbranch hiLt hiGe
    · rw [hLenNat] at hiLt
      have hi1 : (iv + 1#64).toNat = iv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hExpLen : (P.terms[iv.toNat]'hiLt).exp.length = P.nvars :=
        (hCan.1 _ (List.getElem_mem hiLt)).2
      let hBackOuter := hBack
      fwhile_vars (μ := fun _ vv => P.nvars - vv.toNat)
        (inv := fun d vv mv => mv = ml ∧ vv.toNat ≤ P.nvars ∧
          d.toNat = ((P.terms[iv.toNat]'hiLt).exp.take vv.toNat).foldl (· + ·) 0)
      · rintro ⟨rfl, hvLe, hdEq⟩
        fbranch hvLt hvGe
        · rw [hNvNat] at hvLt
          have hv1 : (vv + 1#64).toNat = vv.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hldE : loadVal mv i64 (pPtr + 8#64) = some ePtr :=
            loadVal_cell64 (fperm% hml)
          have hldExp := loadVal_mpoly_exp_rs (m := mv) hCan hNv24 hLen62
            (fperm% hml) hiLt hvLt
          fsteps_straight; refine wp_ld hldE ?_; fsteps_straight
          refine wp_ld hldExp ?_; fsteps_straight
          refine hBack _ (vv + 1#64) mv (by rw [hv1]; omega) ⟨rfl, by rw [hv1]; omega, ?_⟩
          rw [hv1]
          exact ca_mpoly_exp_step_rs hCan hU32 hNv24 hiLt hvLt hdEq
        · rw [hNvNat] at hvGe
          have hdEqFull : d.toNat = mpolyTermDeg (P.terms[iv.toNat]'hiLt) := by
            rw [hdEq, show vv.toNat = (P.terms[iv.toNat]'hiLt).exp.length by omega,
                List.take_length]; rfl
          fsteps_straight; fbranch hGt hLe
          · exfalso
            have hdeg := hDegLe (P.terms[iv.toNat]'hiLt) (List.getElem_mem hiLt)
            omega
          · refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
            refine ⟨stL, sSrc, _, hStepL.1, BigInt.Denotes.mono hStepL.2 hSrcD, fperm% hml,
              fun p1 st1 m1 hStep1 hP1 hm1 => ?_⟩
            fsteps_straight; fbranch hOom1 hOk1
            · fsteps_straight
              exact (hQ 0#64 st1 m1 (Or.inl rfl) (CaPoolStep.trans hStepL hStep1)).2 rfl
                (hToSlot st1 hsL m1 hhsL (fperm% hm1))
            · rcases hP1 with h0 | hP1D
              · exact absurd h0 hOk1
              · have hStep01 := CaPoolStep.trans hStepL hStep1
                have hSubNat : (maxDeg - d).toNat = maxDeg.toNat - mpolyTermDeg
                    (P.terms[iv.toNat]'hiLt) := by
                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLe), hdEqFull]
                fsteps_straight; refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, sDst, _, hStep01.1, BigInt.Denotes.mono hStep01.2 hDstD, fperm% hm1,
                  fun p2 st2 m2 hStep2 hP2 hm2 => ?_⟩
                fsteps_straight; fbranch hOom2 hOk2
                · fsteps_straight
                  exact (hQ 0#64 st2 m2 (Or.inl rfl) (CaPoolStep.trans hStep01 hStep2)).2 rfl
                    (hToSlot st2 hsL m2 hhsL (fperm% hm2))
                · rcases hP2 with h0 | hP2D
                  · exact absurd h0 hOk2
                  · have hStep02 := CaPoolStep.trans hStep01 hStep2
                    fsteps_straight; refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, sSrc ^ d.toNat, sDst ^ (maxDeg - d).toNat, _, hStep02.1,
                      BigInt.Denotes.mono hStep2.2 hP1D, hP2D, fperm% hm2,
                      fun fac st3 m3 hst3 hExt3 hFac hm3 => ?_⟩
                    have hStep03 := CaPoolStep.trans hStep02 ⟨hst3, hExt3⟩
                    fsteps_straight; fbranch hOom3 hOk3
                    · fsteps_straight
                      exact (hQ 0#64 st3 m3 (Or.inl rfl) hStep03).2 rfl
                        (hToSlot st3 hsL m3 hhsL (fperm% hm3))
                    · rcases hFac with h0 | hFacD
                      · exact absurd h0 hOk3
                      · have hldCi : loadVal m3 i64 (cPtr + iv * 8#64) =
                            some (hsL[iv.toNat]'(by omega)) := by
                          have hlt : iv.toNat < (hsL ++ cTail).length := by simp [hhsL]; omega
                          have hld := loadVal_array64 hlt
                            (fperm% hm3 : (array64 cPtr (hsL ++ cTail) ⋆ _) m3)
                          rw [List.getElem_append_left (by omega)] at hld
                          have hAddr : cPtr + iv * 8#64 = cPtr + BitVec.ofNat 64 (8 * iv.toNat) :=
                            by rw [← bv64_mul_nat_ofNat 8 iv.toNat, bv64_ofNat_toNat_eq]
                          rw [hAddr]; exact hld
                        fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm3)) ?_
                        fsteps_straight; refine wp_ld hldCi ?_; fsteps_straight
                        have hCiD : BigInt.Denotes st3 (hsL[iv.toNat]'(by omega))
                            (P.terms[iv.toNat]'hiLt).coeff :=
                          BigInt.Denotes.mono (PoolState.Extends.trans hStep1.2
                            (PoolState.Extends.trans hStep2.2 hExt3))
                            (hTodoD iv.toNat hiLt (Nat.le_refl _))
                        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                        refine ⟨st3, (P.terms[iv.toNat]'hiLt).coeff,
                          sSrc ^ d.toNat * sDst ^ (maxDeg - d).toNat, _, hst3, hCiD, hFacD,
                          fperm% hm3, fun nc st4 m4 hst4 hExt4 hNc hm4 => ?_⟩
                        have hStep04 := CaPoolStep.trans hStep03 ⟨hst4, hExt4⟩
                        fsteps_straight; fbranch hOom4 hOk4
                        · fsteps_straight
                          exact (hQ 0#64 st4 m4 (Or.inl rfl) hStep04).2 rfl
                            (hToSlot st4 hsL m4 hhsL (fperm% hm4))
                        · rcases hNc with h0 | hNcD
                          · exact absurd h0 hOk4
                          · obtain ⟨okC, hStC⟩ := store_array64 nc (i := iv.toNat)
                              (by simp [hhsL]; omega)
                              (fperm% hm4 : (array64 cPtr (hsL ++ cTail) ⋆ _) m4)
                            have hAddr : cPtr + iv * (8 : BitVec 64) =
                                cPtr + BitVec.ofNat 64 (8 * iv.toNat) := by
                              rw [show (8 : BitVec 64) = 8#64 from rfl,
                                ← bv64_mul_nat_ofNat 8 iv.toNat, bv64_ofNat_toNat_eq]
                            have hSetApp : (hsL ++ cTail).set iv.toNat nc =
                                hsL.set iv.toNat nc ++ cTail :=
                              List.set_append_left (s := hsL) (t := cTail) (i := iv.toNat)
                                (x := nc) (by omega)
                            rw [hSetApp] at hStC
                            fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm4)) ?_
                            fsteps_straight; refine wp_st (by rw [hAddr]; exact okC) ?_
                            fsteps_straight
                            rw [hAddr]
                            have hExtL4 : stL.Extends st4 := PoolState.Extends.trans hStep1.2
                              (PoolState.Extends.trans hStep2.2
                                (PoolState.Extends.trans hExt3 hExt4))
                            refine hBackOuter (iv + 1#64) _ (by rw [hi1]; omega)
                              ⟨by rw [hi1]; omega, st4, hsL.set iv.toNat nc, by simp [hhsL],
                               hStep04, fun k hk => ?_, fun k hk hge => ?_, fperm% hStC⟩
                            · by_cases hki : k = iv.toNat
                              · subst hki
                                rw [List.getElem_set_self (by simp [hhsL]; omega)]
                                have hScK : (scaled.terms[iv.toNat]'(by omega)).coeff =
                                    (P.terms[iv.toNat]'hiLt).coeff *
                                      (sSrc ^ mpolyTermDeg (P.terms[iv.toNat]'hiLt) *
                                       sDst ^ (maxDeg.toNat -
                                         mpolyTermDeg (P.terms[iv.toNat]'hiLt))) := by
                                  simp [scaled, mpolyHomogScale]
                                rw [hScK]; rwa [hdEqFull, hSubNat] at hNcD
                              · rw [List.getElem_set_ne (by omega)]
                                exact BigInt.Denotes.mono hExtL4
                                  (hDoneD k (by rw [hi1] at hk; omega))
                            · rw [List.getElem_set_ne (by rw [hi1] at hge; omega)]
                              exact BigInt.Denotes.mono hExtL4
                                (hTodoD k hk (by rw [hi1] at hge; omega))
      · fsteps_straight; exact hJ 0#64 0#64 ml ⟨rfl, Nat.zero_le _, rfl⟩
    · rw [hLenNat] at hiGe
      have hiEq : iv.toNat = P.terms.length := by omega
      have hDenFin : BigIntListDenotes stL hsL (scaled.terms.map fun t => t.coeff) := by
        apply bigIntListDenotes_of_getElem_rs (by simp [hhsL, hScaledLen])
        intro k hk
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact hDoneD k (by omega)
      have hsp : ((cell64 pPtr cPtr ⋆ cell64 (pPtr + 8#64) ePtr ⋆
          cell64 (pPtr + 16#64) (BitVec.ofNat 64 scaled.terms.length) ⋆
          cell64 (pPtr + 24#64) (BitVec.ofNat 64 (hsL.length + cTail.length)) ⋆
          cell64 (pPtr + 32#64) (BitVec.ofNat 64 scaled.nvars) ⋆
          array64 cPtr (hsL ++ cTail) ⋆
          array (t := i32) ePtr (mpolyEncodeExps scaled.terms ++ eTail)) ⋆
          (BiPool.At pool stL ⋆ R)) ml := by
        rw [hScaledLen, hhsL, ← hHsLen, mpolyEncodeExps_homogScale]
        dsimp only [scaled, mpolyHomogScale]
        fperm! hml
      obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
      have hAtFin : FmpzMpolyAt stL pPtr scaled ma :=
        ⟨cPtr, ePtr, hsL, cTail, eTail,
         mpolyIsCanonical_homogScale hCan hSrcPos hDstPos,
         mpolyExpsU32_homogScale hU32,
         by rw [hhsL, hScaledLen], by rw [hhsL, ← hHsLen]; exact hAl56,
         hETLen, hDenFin, ha⟩
      have hmFin := sep_iff.mpr ⟨ma, mb, hEq, hd, hAtFin, hb⟩
      exact (hQ 1#64 stL ml (Or.inr rfl) hStepL).1 rfl (fperm% hmFin)
  · fsteps_straight
    refine hJ 0#64 m ⟨Nat.zero_le _, st, hs0, hHsLen, CaPoolStep.refl hst,
      fun _ hk => absurd hk (Nat.not_lt_zero _), fun k hk _ => ?_, hmU⟩
    have h := (bigIntListDenotes_getElem_rs hDen0 (by simp; exact hk)).2
    simpa only [List.getElem_map] using h

#assert_std3 ca_mpoly_homog_scale_wp

private theorem fmpzMpolyAt_unpack_scan {st : PoolState} {pPtr : BitVec 64} {P : FmpzMpoly}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st pPtr P ⋆ F) m) :
    ∃ (ePtr : BitVec 64) (eTail : List (BitVec 32)),
      mpolyIsCanonical P ∧ mpolyExpsU32 P.terms ∧ P.terms.length < 2 ^ 56 ∧
      (mpolyEncodeExps P.terms ++ eTail).length ≤ 2 ^ 62 ∧
      loadVal m i64 (pPtr + 8#64) = some ePtr ∧
      loadVal m i64 (pPtr + 16#64) = some (BitVec.ofNat 64 P.terms.length) ∧
      loadVal m i64 (pPtr + 32#64) = some (BitVec.ofNat 64 P.nvars) ∧
      ∃ F' : Mem 64 → Prop, (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ F') m := by
  obtain ⟨mP, mRest, hEqP, hdP,
    ⟨cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hHsLen, hAl56, _, _, hPCells⟩, hRest⟩ :=
    sep_iff.mp hm
  have hmU := sep_iff.mpr ⟨mP, mRest, hEqP, hdP, hPCells, hRest⟩
  have hLen62 : (mpolyEncodeExps P.terms ++ eTail).length ≤ 2 ^ 62 :=
    array32_length_le_rs (m := m) (fperm% hmU)
  exact ⟨ePtr, eTail, hCan, hU32, by omega, hLen62,
    loadVal_cell64 (fperm% hmU),
    loadVal_cell64 (fperm% hmU),
    loadVal_cell64 (fperm% hmU),
    _, fperm% hmU⟩

theorem ca_mpoly_q_rescale_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hScale : Γ.Has "ca_mpoly_homog_scale" caMpolyHomogScaleFullSpec) :
    ∀ xs m Q X, caMpolyQRescaleFullSpec xs m Q X →
      Func.wp Γ ca_mpoly_q_rescale.body xs m Q X := by
  rintro ⟨pool, qPtr, sSrcH, sDstH, ⟨⟩⟩ m Q X
    ⟨st, num, den, sSrc, sDst, R, hst, hNv24, hDenNv, hDenNe, hSrcPos, hDstPos,
      hSrcD, hDstD, hm, hQ⟩
  dsimp only [Func.wp, ca_mpoly_q_rescale, ca_mpoly_q_rescale_body]
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, sSrc, sDst, FmpzMpolyAt st qPtr num ⋆ FmpzMpolyAt st (qPtr + 40#64) den ⋆ R,
    hst, hSrcD, hDstD, fperm% hm, ?_⟩
  fsteps_straight; fbranch hEqSc hNeSc
  · have hScEq : sSrc = sDst := (cmpInt64_eq_zero_iff_rs sSrc sDst).mp hEqSc
    subst hScEq
    exact (hQ 1#64 st num den 0 m (Or.inr rfl) (CaPoolStep.refl hst)).1 rfl rfl hDenNv hDenNe
      (fun α => by
        simp only [caComplexPow]
        exact ⟨(one_cMul_pair _).symm, (one_cMul_pair _).symm⟩)
      hm
  · obtain ⟨ePtrN, eTailN, hCanN, hU32N, hNLen56, hNLen62, hldEN, hldLN, hldNv, _, hArrN⟩ :=
      fmpzMpolyAt_unpack_scan (fperm% hm : (FmpzMpolyAt st qPtr num ⋆ _) m)
    obtain ⟨ePtrD, eTailD, hCanD, hU32D, hDLen56, hDLen62, hldED, hldLD, _, _, hArrD⟩ :=
      fmpzMpolyAt_unpack_scan (fperm% hm : (FmpzMpolyAt st (qPtr + 40#64) den ⋆ _) m)
    have hNvNat : (BitVec.ofNat 64 num.nvars).toNat = num.nvars := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNLenNat : (BitVec.ofNat 64 num.terms.length).toNat = num.terms.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hDLenNat : (BitVec.ofNat 64 den.terms.length).toNat = den.terms.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    fsteps_straight; refine wp_ld hldNv ?_; fsteps_straight
    fwhile_vars (μ := fun _ iv => num.terms.length - iv.toNat)
      (inv := fun md iv ml => ml = m ∧
        ∃ (hiLe : iv.toNat ≤ num.terms.length),
          ∀ (k : Nat) (hk : k < iv.toNat), mpolyTermDeg (num.terms[k]'(by omega)) ≤ md.toNat)
    · rintro ⟨rfl, hiLe, hPrevN⟩
      fsteps_straight; refine wp_ld hldLN ?_; fsteps_straight
      fbranch hiLt hiGe
      · rw [hNLenNat] at hiLt
        have hi1 : (iv + 1#64).toNat = iv.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hExpLenN : (num.terms[iv.toNat]'hiLt).exp.length = num.nvars :=
          (hCanN.1 _ (List.getElem_mem hiLt)).2
        let hBackN := hBack
        fwhile_vars (μ := fun _ vv => num.nvars - vv.toNat)
          (inv := fun d vv mv => mv = ml ∧ vv.toNat ≤ num.nvars ∧
            d.toNat = ((num.terms[iv.toNat]'hiLt).exp.take vv.toNat).foldl (· + ·) 0)
        · rintro ⟨rfl, hvLe, hdEq⟩
          fbranch hvLt hvGe
          · rw [hNvNat] at hvLt
            have hv1 : (vv + 1#64).toNat = vv.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hldExp := loadVal_mpoly_exp_rs hCanN hNv24 hNLen62 hArrN hiLt hvLt
            fsteps_straight; refine wp_ld hldEN ?_; fsteps_straight
            refine wp_ld hldExp ?_; fsteps_straight
            refine hBack _ (vv + 1#64) mv (by rw [hv1]; omega) ⟨rfl, by rw [hv1]; omega, ?_⟩
            rw [hv1]; exact ca_mpoly_exp_step_rs hCanN hU32N hNv24 hiLt hvLt hdEq
          · rw [hNvNat] at hvGe
            have hdEqFull : d.toNat = mpolyTermDeg (num.terms[iv.toNat]'hiLt) := by
              rw [hdEq, show vv.toNat = (num.terms[iv.toNat]'hiLt).exp.length by omega,
                  List.take_length]; rfl
            refine wp_join_state1 (t := i64) (α := BitVec 64) id
              (fun md' m1 => m1 = mv ∧ md.toNat ≤ md'.toNat ∧ d.toNat ≤ md'.toNat)
              (fun _ md' m1 ⟨hm1Eq, h1, h2⟩ => by
                subst hm1Eq; fsteps_straight
                refine hBackN md' (iv + 1#64) m1 (by rw [hi1]; omega)
                  ⟨rfl, by rw [hi1]; omega, fun k hk => ?_⟩
                by_cases hki : k = iv.toNat
                · subst hki; omega
                · have := hPrevN k (by rw [hi1] at hk; omega); omega)
              (fun Jm hJm => by
                fsteps_straight; fbranch hGt hLe
                · exact hJm d mv ⟨rfl, by omega, Nat.le_refl _⟩
                · exact hJm md mv ⟨rfl, Nat.le_refl _, by omega⟩)
        · fsteps_straight; exact hJ 0#64 0#64 ml ⟨rfl, Nat.zero_le _, rfl⟩
      · rw [hNLenNat] at hiGe
        have hNumDeg : ∀ t ∈ num.terms, mpolyTermDeg t ≤ md.toNat := fun t ht => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
          exact hPrevN k (by omega)
        fwhile_vars (μ := fun _ jv => den.terms.length - jv.toNat)
          (inv := fun md2 jv mj => mj = ml ∧ md.toNat ≤ md2.toNat ∧
            ∃ (hjLe : jv.toNat ≤ den.terms.length),
              ∀ (k : Nat) (hk : k < jv.toNat), mpolyTermDeg (den.terms[k]'(by omega)) ≤ md2.toNat)
        · rintro ⟨rfl, hMdGe, hjLe, hPrevD⟩
          fsteps_straight
          refine wp_ld (by
            rw [show qPtr + 40#64 + 16#64 = qPtr + 56#64 by rw [BitVec.add_assoc]; rfl] at hldLD
            exact hldLD) ?_
          fsteps_straight
          fbranch hjLt hjGe
          · rw [hDLenNat] at hjLt
            have hj1 : (jv + 1#64).toNat = jv.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hExpLenD : (den.terms[jv.toNat]'hjLt).exp.length = num.nvars := by
              rw [← hDenNv]; exact (hCanD.1 _ (List.getElem_mem hjLt)).2
            let hBackD := hBack
            fwhile_vars (μ := fun _ vv => num.nvars - vv.toNat)
              (inv := fun d vv mv => mv = mj ∧ vv.toNat ≤ num.nvars ∧
                d.toNat = ((den.terms[jv.toNat]'hjLt).exp.take vv.toNat).foldl (· + ·) 0)
            · rintro ⟨rfl, hvLe, hdEq⟩
              fbranch hvLt hvGe
              · rw [hNvNat] at hvLt
                have hv1 : (vv + 1#64).toNat = vv.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hldExp := loadVal_mpoly_exp_rs (vv := vv) hCanD (by omega) hDLen62 hArrD
                  hjLt (by omega)
                have hldExp' :
                    loadVal mv i32 (ePtrD + (jv * BitVec.ofNat 64 num.nvars + vv) * 4#64) =
                      some (BitVec.ofNat 32
                        ((den.terms[jv.toNat]'hjLt).exp[vv.toNat]'(by omega))) := by
                  rw [← hDenNv]; exact hldExp
                fsteps_straight
                refine wp_ld (by
                  rw [show qPtr + 40#64 + 8#64 = qPtr + 48#64 by
                    rw [BitVec.add_assoc]; rfl] at hldED
                  exact hldED) ?_
                fsteps_straight; refine wp_ld hldExp' ?_; fsteps_straight
                have hStepD := ca_mpoly_exp_step_rs (iv := jv) (vv := vv) (d := d)
                  hCanD hU32D (by omega) hjLt (by omega) hdEq
                refine hBack _ (vv + 1#64) mv (by rw [hv1]; omega) ⟨rfl, by rw [hv1]; omega, ?_⟩
                rw [hv1]; exact hStepD
              · rw [hNvNat] at hvGe
                have hdEqFull : d.toNat = mpolyTermDeg (den.terms[jv.toNat]'hjLt) := by
                  rw [hdEq, show vv.toNat = (den.terms[jv.toNat]'hjLt).exp.length by omega,
                      List.take_length]; rfl
                refine wp_join_state1 (t := i64) (α := BitVec 64) id
                  (fun md' m1 => m1 = mv ∧ md2.toNat ≤ md'.toNat ∧ d.toNat ≤ md'.toNat)
                  (fun _ md' m1 ⟨hm1Eq, h1, h2⟩ => by
                    subst hm1Eq; fsteps_straight
                    refine hBackD md' (jv + 1#64) m1 (by rw [hj1]; omega)
                      ⟨rfl, by omega, by rw [hj1]; omega, fun k hk => ?_⟩
                    by_cases hkj : k = jv.toNat
                    · subst hkj; omega
                    · have := hPrevD k (by rw [hj1] at hk; omega); omega)
                  (fun Jm hJm => by
                    fsteps_straight; fbranch hGt hLe
                    · exact hJm d mv ⟨rfl, by omega, Nat.le_refl _⟩
                    · exact hJm md2 mv ⟨rfl, Nat.le_refl _, by omega⟩)
            · fsteps_straight; exact hJ 0#64 0#64 mj ⟨rfl, Nat.zero_le _, rfl⟩
          · rw [hDLenNat] at hjGe
            have hNumDeg2 : ∀ t ∈ num.terms, mpolyTermDeg t ≤ md2.toNat := fun t ht =>
              Nat.le_trans (hNumDeg t ht) hMdGe
            have hDenDeg2 : ∀ t ∈ den.terms, mpolyTermDeg t ≤ md2.toNat := fun t ht => by
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
              exact hPrevD k (by omega)
            refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
            refine ⟨st, num, sSrc, sDst, FmpzMpolyAt st (qPtr + 40#64) den ⋆ R,
              hst, hNv24, hSrcPos, hDstPos, hNumDeg2, hSrcD, hDstD, fperm% hm,
              fun rc1 st1 m1 _ hStep1 => ⟨fun _ hm1 => ?_, fun _ hm1 => ?_⟩⟩
            · fsteps_straight; fbranch hBad0 _hNz; · exact absurd hBad0 (by decide)
              have hDen1 := sep_mono (P := FmpzMpolyAt st (qPtr + 40#64) den)
                (P' := FmpzMpolyAt st1 (qPtr + 40#64) den)
                (fun _ h => FmpzMpolyAt.mono hStep1.2 h)
                (fperm% hm1 : (FmpzMpolyAt st (qPtr + 40#64) den ⋆ _) m1)
              refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
              refine ⟨st1, den, sSrc, sDst,
                FmpzMpolyAt st1 qPtr (mpolyHomogScale num sSrc sDst md2.toNat) ⋆ R,
                hStep1.1, by omega, hSrcPos, hDstPos, hDenDeg2,
                BigInt.Denotes.mono hStep1.2 hSrcD, BigInt.Denotes.mono hStep1.2 hDstD,
                fperm% hDen1,
                fun rc2 st2 m2 _ hStep2 => ⟨fun _ hm2 => ?_, fun _ hm2 => ?_⟩⟩
              · have hStep12 := CaPoolStep.trans hStep1 hStep2
                have hNum2 := sep_mono
                  (P := FmpzMpolyAt st1 qPtr (mpolyHomogScale num sSrc sDst md2.toNat))
                  (P' := FmpzMpolyAt st2 qPtr (mpolyHomogScale num sSrc sDst md2.toNat))
                  (fun _ h => FmpzMpolyAt.mono hStep2.2 h)
                  (fperm% hm2 : (FmpzMpolyAt st1 qPtr _ ⋆ _) m2)
                have hDenNe' : (mpolyHomogScale den sSrc sDst md2.toNat).terms ≠ [] := by
                  simp [mpolyHomogScale, hDenNe]
                exact (hQ 1#64 st2 (mpolyHomogScale num sSrc sDst md2.toNat)
                  (mpolyHomogScale den sSrc sDst md2.toNat) md2.toNat m2 (Or.inr rfl) hStep12).1
                  rfl rfl hDenNv hDenNe'
                  (fun α => ⟨evalMpolyC_mpolyHomogScale num sSrc sDst md2.toNat hNumDeg2 α,
                             evalMpolyC_mpolyHomogScale den sSrc sDst md2.toNat hDenDeg2 α⟩)
                  (fperm% hNum2)
              · have hStep12 := CaPoolStep.trans hStep1 hStep2
                have hNumSl := sep_mono
                  (P := FmpzMpolyAt st1 qPtr (mpolyHomogScale num sSrc sDst md2.toNat))
                  (P' := FmpzMpolySlot qPtr)
                  (fun _ h => fmpzMpolyAt_to_slot_rs (by simp [mpolyHomogScale]; omega) h)
                  (fperm% hm2 : (FmpzMpolyAt st1 qPtr _ ⋆ _) m2)
                exact (hQ 0#64 st2 num den 0 m2 (Or.inl rfl) hStep12).2 rfl
                  (fperm% hNumSl)
            · fsteps_straight; fbranch _h0 hBad0
              · have hDenSl := sep_mono (P := FmpzMpolyAt st (qPtr + 40#64) den)
                  (P' := FmpzMpolySlot (qPtr + 40#64))
                  (fun _ h => fmpzMpolyAt_to_slot_rs (by omega) h)
                  (fperm% hm1 : (FmpzMpolyAt st (qPtr + 40#64) den ⋆ _) m1)
                exact (hQ 0#64 st1 num den 0 m1 (Or.inl rfl) hStep1).2 rfl
                  (fperm% hDenSl)
              · exact absurd rfl hBad0
        · fsteps_straight
          exact hJ md 0#64 ml ⟨rfl, Nat.le_refl _, Nat.zero_le _,
            fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · fsteps_straight
      exact hJ 0#64 0#64 m ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

#assert_std3 ca_mpoly_q_rescale_wp

end

end LeanQbe.T.Examples.Flint.Proofs
