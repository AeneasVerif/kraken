/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Univariate PRS GCD WP Proof (`31`)

Weakest-precondition proof (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `31` `fmpz_mpoly_gcd_univar` — univariate primitive PRS GCD candidate (`G.nvars = 1`,
  `G.terms ≠ []`, positive leading coefficient) with strict univariate degree-measure termination.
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

public section

/-! ## 1. Pure Univariate Degree Measure & PRS Step Lemmas -/

private def mpolyUnivarDegMeas (P : FmpzMpoly) : Nat :=
  match P.terms with
  | [] => 0
  | t :: _ => t.exp.getD 0 0 + 1

private theorem mpolyUnivar_exp_singleton {P : FmpzMpoly} {t : MpolyTerm}
    (hcan : mpolyIsCanonical P) (hnv : P.nvars = 1) (ht : t ∈ P.terms) :
    t.exp = [t.exp.getD 0 0] := by
  have hlen : t.exp.length = 1 := (hcan.1 t ht).2.trans hnv
  cases he : t.exp with
  | nil => simp [he] at hlen
  | cons d rest =>
    cases rest with
    | nil => simp
    | cons _ _ => simp [he] at hlen

private theorem mpolyScale_direct_pos {P : FmpzMpoly} {k : Int}
    (hcan : mpolyIsCanonical P) (hk : k ≠ 0) :
    mpolyScaleSpec k P = ⟨P.nvars, P.terms.map fun t => ⟨k * t.coeff, t.exp⟩⟩ := by
  have hcan' : mpolyIsCanonical ⟨P.nvars, P.terms.map fun t => ⟨k * t.coeff, t.exp⟩⟩ := by
    refine ⟨fun u hu => ?_, ?_⟩
    · simp only [List.mem_map] at hu; rcases hu with ⟨t, ht, rfl⟩
      have h1 := hcan.1 t ht
      exact ⟨Int.mul_ne_zero hk h1.1, h1.2⟩
    · have hs : ∀ ts : List MpolyTerm, mpolyTermsSorted ts →
          mpolyTermsSorted (ts.map fun t => ⟨k * t.coeff, t.exp⟩) := by
        intro ts; induction ts with
        | nil => intro _; trivial
        | cons t rest ih =>
          cases rest with
          | nil => intro _; trivial
          | cons t2 tl =>
            intro h; exact ⟨h.1, ih h.2⟩
      exact hs P.terms hcan.2
  apply mpolyIsCanonical_ext (mpolyScale_isCanonical k (fun t ht => (hcan.1 t ht).2)) hcan' rfl
  intro e
  rw [mpolyCoeffAt_scale]; unfold mpolyCoeffAt
  exact (mpolyTermsCoeffAt_map_scale k P.terms e).symm

private theorem mpolyUnivarDegMeas_of_scale {P P' : FmpzMpoly} {k : Int}
    (hcan' : mpolyIsCanonical P') (hk : k ≠ 0) (heq : mpolyScaleSpec k P' = P) :
    mpolyUnivarDegMeas P' = mpolyUnivarDegMeas P := by
  rw [← heq, mpolyScale_direct_pos hcan' hk]
  unfold mpolyUnivarDegMeas; cases P'.terms <;> simp

private theorem mpolyGcdUnivar_step_deg {U V : FmpzMpoly}
    {u0 v0 : MpolyTerm} {uRest vRest : List MpolyTerm}
    (hcanU : mpolyIsCanonical U) (hcanV : mpolyIsCanonical V)
    (hUnv : U.nvars = 1) (hVnv : V.nvars = 1)
    (hU : U.terms = u0 :: uRest) (hV : V.terms = v0 :: vRest)
    (hlvPos : 0 < v0.coeff) (hdegGe : v0.exp.getD 0 0 ≤ u0.exp.getD 0 0) :
    let Usc := mpolyScaleSpec v0.coeff U
    let Prod := mpolyMulTermSpec V u0.coeff [u0.exp.getD 0 0 - v0.exp.getD 0 0]
    mpolyUnivarDegMeas (mpolySub Usc Prod) < mpolyUnivarDegMeas U := by
  have hu0Mem : u0 ∈ U.terms := by rw [hU]; exact List.mem_cons_self ..
  have hv0Mem : v0 ∈ V.terms := by rw [hV]; exact List.mem_cons_self ..
  have hu0Nz : u0.coeff ≠ 0 := (hcanU.1 u0 hu0Mem).1
  have hv0Nz : v0.coeff ≠ 0 := by omega
  have hu0E : u0.exp = [u0.exp.getD 0 0] := mpolyUnivar_exp_singleton hcanU hUnv hu0Mem
  have hv0E : v0.exp = [v0.exp.getD 0 0] := mpolyUnivar_exp_singleton hcanV hVnv hv0Mem
  let Usc := mpolyScaleSpec v0.coeff U
  let Prod := mpolyMulTermSpec V u0.coeff [u0.exp.getD 0 0 - v0.exp.getD 0 0]
  have hcanUsc : mpolyIsCanonical Usc :=
    mpolyScale_isCanonical v0.coeff (fun t ht => (hcanU.1 t ht).2)
  have hcanProd : mpolyIsCanonical Prod :=
    mpolyMulTerm_isCanonical u0.coeff (fun t ht => (hcanV.1 t ht).2) (by simp [hVnv])
  have hUscH : Usc.terms = ⟨v0.coeff * u0.coeff, u0.exp⟩ ::
      (uRest.map fun t => ⟨v0.coeff * t.coeff, t.exp⟩) := by
    dsimp only [Usc]; rw [mpolyScale_direct_pos hcanU hv0Nz, hU]; rfl
  have hProdH : Prod.terms = ⟨v0.coeff * u0.coeff, u0.exp⟩ ::
      (vRest.map fun t => ⟨t.coeff * u0.coeff,
            mpolyExpAdd t.exp [u0.exp.getD 0 0 - v0.exp.getD 0 0]⟩) := by
    have h :=
      mpolyMulTerm_direct hcanV hu0Nz (by simp [hVnv] : [u0.exp.getD 0 0 - v0.exp.getD 0 0].length =
            V.nvars)
    change (mpolyMulTerm V u0.coeff [u0.exp.getD 0 0 - v0.exp.getD 0 0]).terms = _
    rw [h, hV, List.map_cons]
    have h1 : mpolyExpAdd v0.exp [u0.exp.getD 0 0 - v0.exp.getD 0 0] = u0.exp := by
      generalize hdv : v0.exp.getD 0 0 = dv at hdegGe hv0E
      rw [hv0E, mpolyExpAdd]; simp only [mpolyExpAdd, Nat.add_sub_of_le hdegGe]; exact hu0E.symm
    rw [h1]
  have hsubCan : mpolyIsCanonical (mpolySub Usc Prod) :=
    mpolySub_isCanonical (fun t ht => (hcanUsc.1 t ht).2) (fun t ht => (hcanProd.1 t ht).2)
      (by dsimp [Usc, Prod, mpolyScaleSpec, mpolyMulTermSpec, mpolyCanon]; omega)
  have hsubNv : (mpolySub Usc Prod).nvars = 1 := by
    dsimp [mpolySub, mpolyCanon, Usc, mpolyScaleSpec]; exact hUnv
  change mpolyUnivarDegMeas (mpolySub Usc Prod) < mpolyUnivarDegMeas U
  unfold mpolyUnivarDegMeas; rw [hU]
  cases hs : (mpolySub Usc Prod).terms with
  | nil => simp
  | cons w wr =>
    have hwMem : w ∈ (mpolySub Usc Prod).terms := by rw [hs]; exact List.mem_cons_self ..
    have hlt := mpolySub_cancel_lead hcanUsc hcanProd
      (by dsimp [Usc, Prod, mpolyScaleSpec, mpolyMulTermSpec, mpolyCanon]; omega)
      hUscH hProdH w hwMem
    have hwE : w.exp = [w.exp.getD 0 0] := mpolyUnivar_exp_singleton hsubCan hsubNv hwMem
    rw [hwE, hu0E] at hlt
    simp only [mpolyExpCmp] at hlt
    by_cases h1 : w.exp.getD 0 0 < u0.exp.getD 0 0
    · dsimp only; omega
    · by_cases h2 : u0.exp.getD 0 0 < w.exp.getD 0 0
      · simp only [h1, h2, ↓reduceIte] at hlt; cases hlt
      · simp only [h1, h2, ↓reduceIte] at hlt; cases hlt

private theorem array32_pair_eq (p : BitVec 64) (w0 w1 : BitVec 32) :
    array (t := i32) p [w0, w1] = array (t := i32) p [w0] ⋆ array (t := i32) (p + 4#64) [w1] := by
  have h := array_append (t := i32) (a := p) (xs := [w0]) (ys := [w1])
  simpa [List.length_singleton, Ty.bytes, Ty.size] using h

private theorem region8_to_two_u32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) :
    ∃ w0 w1 : BitVec 32,
      (array (t := i32) p [w0] ⋆ array (t := i32) (p + 4#64) [w1] ⋆ R) m := by
  obtain ⟨ws, hlen, hmA⟩ := region_to_array32_sep (n := 2) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [array32_pair_eq] at hmA; exact ⟨w0, w1, by framecalc using hmA⟩
  · simp at hlen

private theorem two_u32_to_memDom {p : BitVec 64} {w0 w1 : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) p [w0] ⋆ array (t := i32) (p + 4#64) [w1] ⋆ R) m) :
    (MemDom (inRange p 8) ⋆ R) m := by
  have h1 : (array (t := i32) p [w0, w1] ⋆ R) m := by rw [array32_pair_eq]; framecalc using hm
  have hle : 4 * ([w0, w1] : List (BitVec 32)).length ≤ 2 ^ 64 := by simp
  exact sep_mono (P := array (t := i32) p [w0, w1]) (P' := MemDom (inRange p 8))
    (fun _ ha => region_to_memDom (by decide) (by
      have hr := array_bits_to_region (b := 4) hle ha; simpa using hr)) h1

private theorem fmpzPolyArenaAllocSpec_u32x2_opt {arPrev : ArenaState} {arena : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfPrev : arPrev.Wf) (hm : (FlintArenaAt arena arPrev ⋆ R) m)
    (hCont : ∀ (ret : BitVec 64) (arNew : ArenaState) (d : BitVec 64 → Prop)
        (w0 w1 : BitVec 32) (m' : Mem 64),
      arNew.Wf → arPrev.Extends arNew → arPrev.Conserves arNew (fun _ => False) d →
      (ret ≠ 0#64 → d = inRange ret 8) →
      (FlintArenaAt arena arNew ⋆
       OptDom ret (array (t := i32) ret [w0] ⋆ array (t := i32) (ret + 4#64) [w1]) d ⋆ R) m' →
      Q (ret, ()) m') :
    fmpzPolyArenaAllocSpec (arena, 8#64, ()) m Q X := by
  refine ⟨arPrev, R, hwfPrev, hm, fun ret m' hAlloc => ?_⟩
  have hal8 : ((if (8#64 : BitVec 64).toNat = 0 then 8 else (8#64 : BitVec 64).toNat) + 7) / 8 * 8 =
    8 := by decide
  rcases hAlloc with ⟨rfl, hm'⟩ | ⟨heq, hnz, _, hwf, hExt, hm'⟩
  · have h :=
      optDom_nil (P := array (t := i32) 0#64 [0#32] ⋆ array (t := i32) (0#64 + 4#64) [0#32]) hm'
    exact hCont 0#64 arPrev (fun _ => False) 0#32 0#32 m' hwfPrev (ArenaState.Extends.refl arPrev)
      (ArenaState.Conserves.refl arPrev _) (fun h => absurd rfl h) (by framecalc using h)
  · rw [hal8] at hwf hExt hm'
    obtain ⟨w0, w1, hmA⟩ := region8_to_two_u32 (by framecalc using hm' : (region ret 8 ⋆ _) m')
    have hCons : arPrev.Conserves (arPrev.bump 8) (fun _ => False) (inRange ret 8) := by
      intro k; rw [heq]; simp [ArenaState.bump, ArenaState.Delta]; grind
    have hmW : (WithDom (array (t := i32) ret [w0] ⋆ array (t := i32) (ret + 4#64) [w1])
        (inRange ret 8) ⋆ (FlintArenaAt arena (arPrev.bump 8) ⋆ R)) m' :=
      sep_mono (P := array (t := i32) ret [w0] ⋆ array (t := i32) (ret + 4#64) [w1])
        (P' := WithDom (array (t := i32) ret [w0] ⋆ array (t :=
              i32) (ret + 4#64) [w1]) (inRange ret 8))
        (fun m0 ha => ⟨ha, by
          have h := two_u32_to_memDom (R := emp) (m := m0) (by framecalc using ha)
          rw [sep_emp] at h; exact h⟩)
        (by framecalc using hmA)
    exact hCont ret (arPrev.bump 8) (inRange ret 8) w0 w1 m' hwf hExt hCons (fun _ => rfl)
      (by have h := optDom_some hnz hmW; framecalc using h)

private theorem fmpzMpolyUnaryCapPre_disj {st : PoolState} {r a : BitVec 64} {A : FmpzMpoly}
    {nvR alR alA : Nat} {dR dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hNe : r ≠ a)
    (hm : (WithDom (FmpzMpolySlotCapNv r nvR alR) dR ⋆ WithDom (FmpzMpolyAtCap st a A alA) dA ⋆
          R) m) :
    (FmpzMpolyUnaryCapPre st r a A nvR alR alA dR dA ⋆ R) m := by
  unfold FmpzMpolyUnaryCapPre; simp only [hNe, ↓reduceIte]; framecalc using hm

private theorem array32_load_univar0 {ePtr : BitVec 64} {P : FmpzMpoly}
    {t0 : MpolyTerm} {tRest : List MpolyTerm} {eTail : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hH : P.terms = t0 :: tRest) (hE : t0.exp = [t0.exp.getD 0 0])
    (hm : (array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail) ⋆ R) m) :
    loadVal m i32 (ePtr + 0#64 * 4#64) = some (BitVec.ofNat 32 (t0.exp.getD 0 0)) := by
  have hEnc : mpolyEncodeExps P.terms =
      BitVec.ofNat 32 (t0.exp.getD 0 0) :: mpolyEncodeExps tRest := by
    rw [hH]; simp only [mpolyEncodeExps, List.flatMap_cons]; rw [hE]; rfl
  rw [hEnc] at hm
  have h := array32_load_idx (m := m) (a := ePtr) (i := 0#64) (by simp) hm
  simpa using h

private theorem fmpzMpolySlotCap_withDom_to_nv_local {p : BitVec 64} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCap p alloc) d ⋆ R) m) :
    ∃ nv : Nat, (WithDom (FmpzMpolySlotCapNv p nv alloc) d ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨h1, hd1⟩, h2⟩
  obtain ⟨nv, hnv⟩ := fmpzMpolySlotCap_to_nv h1
  exact ⟨nv, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hnv, hd1⟩, h2⟩⟩

/-! ## 2. `fmpz_mpoly_gcd_univar` (`31`) WP Proof -/

private abbrev gcdELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | _ => .hlt

private abbrev gcdELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | _ => .hlt

private abbrev gcdELoad32 (v : Val i32) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 32) _ k => k v
  | _ => .hlt

private abbrev gcdECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | _ => .hlt

private abbrev gcdEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | _ => .hlt

private abbrev gcdEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | _ => .hlt

private abbrev gcdEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | _ => .hlt

private abbrev gcdEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | _ => .hlt

private abbrev gcdEGrp2Body (J : Cont [i64, i64]) (a b : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, b, ())
  | _ => .hlt

private abbrev gcdEGrp2Entry (J : Cont [i64, i64]) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64]]) _ k => k (J, ())
  | _ => .hlt

private abbrev gcdOuterGroup (ctx gPtr aPtr bPtr arena pool savedTop prod shExp : Val i64) :
    Expr Val Cont [i64] :=
  fmpz_mpoly_gcd_univar.body Val Cont (ctx, gPtr, aPtr, bPtr, ())
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdEElse
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdEElse
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdEElse
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdEElse
    |> gcdELet0 |> gcdELoad64 arena |> gcdELoad64 pool |> gcdELet0 |> gcdELoad64 savedTop
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdECall64 0#64
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdECall64 0#64
    |> gcdECall64 prod |> gcdECall64 shExp
    |> gcdEGrp0Entry (fun _ _ => True)
    |> gcdELet0 |> gcdEElse |> gcdELet0 |> gcdEElse |> gcdELet0 |> gcdEElse
    |> gcdELet0 |> gcdEElse
    |> gcdEGrp0Entry (fun _ _ => True)
    |> gcdECall64 1#64 |> gcdELet0 |> gcdEElse
    |> gcdECall64 1#64 |> gcdELet0 |> gcdEElse
    |> gcdECall64 1#64 |> gcdELet0 |> gcdEElse
    |> gcdECall64 1#64 |> gcdELet0 |> gcdEElse

private abbrev gcdWritebackExpr (gPtr arena savedTop uPtr : Val i64) : Expr Val Cont [i64] :=
  gcdOuterGroup 0#64 gPtr 0#64 0#64 arena 0#64 savedTop 0#64 0#64
    |> gcdEGrp2Body (fun _ _ => True) uPtr 0#64

private abbrev gcdOuterBodyExpr (ctx arena pool savedTop prod shExp uPtr vPtr : Val i64)
    (Bcont Lcont : Cont [i64, i64]) : Expr Val Cont [i64] :=
  gcdOuterGroup ctx 0#64 0#64 0#64 arena pool savedTop prod shExp
    |> gcdEGrp2Entry Bcont |> gcdEGrp2Body Lcont uPtr vPtr

private abbrev gcdInnerLoopExpr (ctx arena pool savedTop prod shExp u' v' : Val i64)
    (Bcont Lcont : Cont [i64, i64]) : Expr Val Cont [i64] :=
  gcdOuterBodyExpr ctx arena pool savedTop prod shExp 0#64 0#64 Bcont Lcont
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdEThen
    |> gcdEGrp0Body (fun _ _ => True)
    |> gcdEGrp2Body (fun _ _ => True) u' v'

private abbrev gcdInnerStepExpr (ctx arena pool savedTop prod shExp u' v' : Val i64)
    (Jin : Cont []) : Expr Val Cont [i64] :=
  gcdInnerLoopExpr ctx arena pool savedTop prod shExp u' v' (fun _ _ => True) (fun _ _ => True)
    |> gcdEGrp0Body Jin
    |> gcdEGrp0Entry (fun _ _ => True)
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdEThen
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdELet0 |> gcdELoad32 0#32
    |> gcdELet0 |> gcdELoad64 0#64 |> gcdELet0 |> gcdELet0 |> gcdELoad32 0#32
    |> gcdELet0 |> gcdEThen

private def gcdBrkPost (ctx pool arena gPtr aPtr bPtr prod shExp : BitVec 64)
    (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (allocG allocA allocB : Nat)
    (dG dA dB dSh : BitVec 64 → Prop) (w1 : BitVec 32) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64]) (mOut : Mem 64) : Prop :=
  let uPtr := xs.1
  ∃ (otherPtr : BitVec 64) (stO : PoolState) (arO : ArenaState)
    (G : FmpzMpoly) (alUO alVO alPO : Nat)
    (dUO dVO dPO : BitVec 64 → Prop) (w0O : BitVec 32),
    stO.Wf ∧ st.Extends stO ∧ arO.Wf ∧ ar.clearRetired.Extends arO ∧
    G.nvars = 1 ∧ G.terms ≠ [] ∧
    (match G.terms with | t :: _ => 0 < t.coeff | [] => False) ∧
    ar.clearRetired.Conserves arO (fun _ => False) (fun k => dSh k ∨ dPO k ∨ dVO k ∨ dUO k) ∧
    (FlintArenaAt arena arO ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stO ⋆
     WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
     WithDom (FmpzMpolyAtCap stO aPtr A allocA) dA ⋆
     WithDom (FmpzMpolyAtCap stO bPtr B allocB) dB ⋆
     WithDom (FmpzMpolyAtCap stO uPtr G alUO) dUO ⋆
     WithDom (FmpzMpolySlotCapNv otherPtr 1 alVO) dVO ⋆
     WithDom (FmpzMpolySlotCapNv prod 1 alPO) dPO ⋆
     array (t := i32) shExp [w0O] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) mOut

private def gcdOuterInv (ctx pool arena gPtr aPtr bPtr prod shExp : BitVec 64)
    (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (allocG allocA allocB : Nat)
    (dG dA dB dSh : BitVec 64 → Prop) (w1 : BitVec 32) (R : Mem 64 → Prop)
    (meas : Nat) (xs : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let uPtr := xs.1; let vPtr := xs.2.1
  ∃ (stl : PoolState) (arl : ArenaState) (U V : FmpzMpoly)
    (alUL alVL alPL : Nat) (dUL dVL dPL : BitVec 64 → Prop) (w0L : BitVec 32),
    mpolyUnivarDegMeas V = meas ∧
    stl.Wf ∧ st.Extends stl ∧ arl.Wf ∧ ar.clearRetired.Extends arl ∧
    U.nvars = 1 ∧ V.nvars = 1 ∧ U.terms ≠ [] ∧
    (match U.terms with | t :: _ => 0 < t.coeff | [] => False) ∧
    (V.terms ≠ [] → match V.terms with | t :: _ => 0 < t.coeff | [] => False) ∧
    ar.clearRetired.Conserves arl (fun _ => False) (fun k => dSh k ∨ dPL k ∨ dVL k ∨ dUL k) ∧
    (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
     WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
     WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
     WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
     WithDom (FmpzMpolyAtCap stl uPtr U alUL) dUL ⋆
     WithDom (FmpzMpolyAtCap stl vPtr V alVL) dVL ⋆
     WithDom (FmpzMpolySlotCapNv prod 1 alPL) dPL ⋆
     array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) ml

private def gcdInnerInv (ctx pool arena gPtr aPtr bPtr prod shExp u' v' : BitVec 64)
    (st : PoolState) (ar : ArenaState) (A B Vs : FmpzMpoly) (allocG allocA allocB alVs : Nat)
    (dG dA dB dVs dSh : BitVec 64 → Prop) (w1 : BitVec 32) (R : Mem 64 → Prop)
    (im : Nat) (_ : Tup Val []) (mli : Mem 64) : Prop :=
  ∃ (sti : PoolState) (ari : ArenaState) (Ui : FmpzMpoly)
    (alUi alPi : Nat) (dUi dPi : BitVec 64 → Prop) (w0i : BitVec 32),
    mpolyUnivarDegMeas Ui = im ∧
    sti.Wf ∧ st.Extends sti ∧ ari.Wf ∧ ar.clearRetired.Extends ari ∧
    Ui.nvars = 1 ∧
    ar.clearRetired.Conserves ari (fun _ => False) (fun k => dSh k ∨ dPi k ∨ dVs k ∨ dUi k) ∧
    (FlintArenaAt arena ari ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool sti ⋆
     WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
     WithDom (FmpzMpolyAtCap sti aPtr A allocA) dA ⋆
     WithDom (FmpzMpolyAtCap sti bPtr B allocB) dB ⋆
     WithDom (FmpzMpolyAtCap sti u' Ui alUi) dUi ⋆
     WithDom (FmpzMpolyAtCap sti v' Vs alVs) dVs ⋆
     WithDom (FmpzMpolySlotCapNv prod 1 alPi) dPi ⋆
     array (t := i32) shExp [w0i] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) mli

private theorem gcd_fail_loop {ctx pool arena gPtr aPtr bPtr shExp : BitVec 64}
    {stl : PoolState} {ar arl : ArenaState} {A B : FmpzMpoly}
    {allocG allocA allocB : Nat} {dG dA dB dSh dUL dVL dProdL : BitVec 64 → Prop}
    {PUL PVL PProdL R : Mem 64 → Prop} {w0L w1 : BitVec 32} {ml : Mem 64} {Q : Post [i64]}
    (hdSh4 : dSh = inRange shExp 8) (hwfArL : arl.Wf) (hExtArL : ar.clearRetired.Extends arl)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dSh k ∨ dProdL k ∨ dVL k ∨ dUL k))
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
      WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
      WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
      WithDom PUL dUL ⋆ WithDom PVL dVL ⋆ WithDom PProdL dProdL ⋆
      array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) ml)
    (hQ0 : (MpolyCtxPtrs ctx pool arena stl ar ⋆
      WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
      WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
      WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆ R)
        (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk ml i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := withDom_sep_to_memDom (by framecalc using hml : (WithDom PUL dUL ⋆ _) ml)
  have h2 := withDom_sep_to_memDom (by framecalc using h1 : (WithDom PVL dVL ⋆ _) ml)
  have h3 := withDom_sep_to_memDom (by framecalc using h2 : (WithDom PProdL dProdL ⋆ _) ml)
  have h4 := two_u32_to_memDom (by framecalc using h3 :
    (array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ _) ml)
  rw [← hdSh4] at h4
  have hmA := memDom_merge (by framecalc using h4 : (MemDom dVL ⋆ MemDom dUL ⋆ _) ml)
  have hmB := memDom_merge (by framecalc using hmA :
    (MemDom dProdL ⋆ MemDom (fun k => dVL k ∨ dUL k) ⋆ _) ml)
  have hmC := memDom_merge (by framecalc using hmB :
    (MemDom dSh ⋆ MemDom (fun k => dProdL k ∨ dVL k ∨ dUL k) ⋆ _) ml)
  have hcov : ∀ k, ((dSh k ∨ dProdL k ∨ dVL k ∨ dUL k) ∨ arl.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arl.top - ar.top) k := by
    intro k; have hc := hConsL k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := arl) (m := ml) hwfArL hExtArL.1 hExtArL.2.1 hExtArL.2.2.1 hcov (by framecalc using hmC)
  have hCtx' := mpolyCtxPtrs_pack
    (m := storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hmRel)
  exact ⟨hstTop, hQ0 (by framecalc using hCtx')⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
private theorem gcd_writeback_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    {ctx pool arena gPtr aPtr bPtr prod shExp uPtr vPtr : Val i64}
    {st : PoolState} {ar : ArenaState} {A B : FmpzMpoly}
    {allocG allocA allocB : Nat} {dG dA dB dSh : BitVec 64 → Prop}
    {w1 : BitVec 32} {R : Mem 64 → Prop} {mOut : Mem 64}
    (hwfAr : ar.Wf) (hdSh4 : dSh = inRange shExp 8)
    (hBrk : gcdBrkPost ctx pool arena gPtr aPtr bPtr prod shExp st ar A B allocG allocA allocB
      dG dA dB dSh w1 R (uPtr, vPtr, ()) mOut)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocG' : Nat)
        (dG' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' dG dG' →
        (rc = 1#64 → ∀ G : FmpzMpoly, G.nvars = 1 → G.terms ≠ [] →
          (match G.terms with | t :: _ => 0 < t.coeff | [] => False) →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolyAtCap st' gPtr G allocG') dG' ⋆
           WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (FmpzMpolySlotCap gPtr allocG') dG' ⋆
           WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA ⋆
           WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (gcdWritebackExpr gPtr arena (BitVec.ofNat 64 ar.top) uPtr) mOut := by
  dsimp only [gcdWritebackExpr, gcdOuterGroup, gcdEGrp2Body, gcdEGrp0Entry, gcdECall64,
    gcdELoad64, gcdELet0, gcdEThen, gcdEElse, fmpz_mpoly_gcd_univar, fmpz_mpoly_gcd_univar_body,
    Blocks.get]
  wp_unfold
  rcases hBrk with ⟨otherPtr, stO, arO, G, alUO, alVO, alPO,
    dUO, dVO, dPO, w0O, hwfO, hExtO, hwfArO, hExtArO,
    hGnv, hGne, hGlc, hConsO, hmO⟩
  obtain ⟨nvG, hmGNv⟩ := fmpzMpolySlotCap_withDom_to_nv_local
    (by framecalc using hmO : (WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆ _) mOut)
  have hBufG : ∃ nG csG esG, csG.length = allocG ∧
      (WithDom (FmpzMpolyBufAt gPtr nvG nG csG esG) dG ⋆
       (FlintArenaAt arena arO ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stO ⋆
        WithDom (FmpzMpolyAtCap stO aPtr A allocA) dA ⋆
        WithDom (FmpzMpolyAtCap stO bPtr B allocB) dB ⋆
        WithDom (FmpzMpolyAtCap stO uPtr G alUO) dUO ⋆
        WithDom (FmpzMpolySlotCapNv otherPtr 1 alVO) dVO ⋆
        WithDom (FmpzMpolySlotCapNv prod 1 alPO) dPO ⋆
        array (t := i32) shExp [w0O] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R)) mOut := by
    rcases sep_iff.mp (by framecalc using hmGNv :
        (WithDom (FmpzMpolySlotCapNv gPtr nvG allocG) dG ⋆
         (FlintArenaAt arena arO ⋆ MemDom ar.retired ⋆
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stO ⋆
          WithDom (FmpzMpolyAtCap stO aPtr A allocA) dA ⋆
          WithDom (FmpzMpolyAtCap stO bPtr B allocB) dB ⋆
          WithDom (FmpzMpolyAtCap stO uPtr G alUO) dUO ⋆
          WithDom (FmpzMpolySlotCapNv otherPtr 1 alVO) dVO ⋆
          WithDom (FmpzMpolySlotCapNv prod 1 alPO) dPO ⋆
          array (t := i32) shExp [w0O] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R)) mOut)
      with ⟨mA, mB, hu, hd, ⟨⟨nG, csG, esG, hlG, hbG⟩, hdG⟩, hB⟩
    exact ⟨nG, csG, esG, hlG, sep_iff.mpr ⟨mA, mB, hu, hd, ⟨hbG, hdG⟩, hB⟩⟩
  obtain ⟨nG, csG, esG, hcsGLen, hmBufG⟩ := hBufG
  obtain ⟨cG, eG, _, hcsGLt, hnvGLt, _, _, _, hflatG⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBufG
  have hnvGNat : (BitVec.ofNat 64 nvG).toNat = nvG := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvGLt]
  have hallocGNat : (BitVec.ofNat 64 allocG).toNat = allocG := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldNvG : loadVal mOut i64 (gPtr + 32#64) = some (BitVec.ofNat 64 nvG) :=
    loadVal_cell64 (by framecalc using hflatG)
  have hldAlG : loadVal mOut i64 (gPtr + 24#64) = some (BitVec.ofNat 64 allocG) := by
    rw [hcsGLen] at hflatG; exact loadVal_cell64 (by framecalc using hflatG)
  obtain ⟨_, _, _, _, _, _, _, _, hlenG, halG, hltG, _, _, _, _, hflG⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hmGNv : (WithDom (FmpzMpolyAtCap stO uPtr G alUO) dUO ⋆ _) mOut))
  have hGLenNat : (BitVec.ofNat 64 G.terms.length).toNat = G.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldLenU : loadVal mOut i64 (uPtr + 16#64) =
      some (BitVec.ofNat 64 G.terms.length) :=
    loadVal_cell64 (by framecalc using hflG)
  refine wp_join0_same (nvG ≠ 1 ∨ allocG < G.terms.length)
    (fun _ _ => ?_) (fun Jst hJst => ?_)
  · wp_unfold
    have hd1 := withDom_sep_to_memDom (by framecalc using hmGNv :
      (WithDom (FmpzMpolySlotCapNv otherPtr 1 alVO) dVO ⋆ _) mOut)
    have hd2 := withDom_sep_to_memDom (by framecalc using hd1 :
      (WithDom (FmpzMpolySlotCapNv prod 1 alPO) dPO ⋆ _) mOut)
    have hd3 := two_u32_to_memDom (by framecalc using hd2 :
      (array (t := i32) shExp [w0O] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ _) mOut)
    rw [← hdSh4] at hd3
    have hmA := memDom_merge (by framecalc using hd3 : (MemDom dPO ⋆ MemDom dVO ⋆ _) mOut)
    have hmB := memDom_merge (by framecalc using hmA :
      (MemDom dSh ⋆ MemDom (fun k => dPO k ∨ dVO k) ⋆ _) mOut)
    let dDead : BitVec 64 → Prop := fun k => dSh k ∨ dPO k ∨ dVO k
    obtain ⟨cT', eT', ar', dG', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
      hwf', hExt', hCons', hmPost⟩ :=
      fmpzMpolySlotCapNv_steal_tmp (m := mOut) (dDead := dDead) hwfArO hExtArO
        (arena_conserves_iff (fun _ => or_reord4_4 _ _ _ _) hConsO)
        (by dsimp [dDead]; framecalc using hmB)
    rw [hGnv] at hmPost
    have hCtx' := mpolyCtxPtrs_pack (m := storeMem (storeMem (storeMem (storeMem
        (storeMem mOut i64 gPtr cT') i64 (gPtr + 8#64) eT')
        i64 (gPtr + 16#64) (BitVec.ofNat 64 G.terms.length))
        i64 (gPtr + 24#64) (BitVec.ofNat 64 alUO)) i64 (gPtr + 32#64) 1#64)
      (by framecalc using hmPost)
    exact ⟨cT', h0, hs0, eT', h1, hs1,
      BitVec.ofNat 64 G.terms.length, h2, hs2,
      BitVec.ofNat 64 alUO, h3, hs3, hs4,
      (hQ 1#64 stO ar' alUO dG' _ (Or.inr rfl) hwfO hExtO hwf' hExt' hCons').1
        rfl G hGnv hGne hGlc (by framecalc using hCtx')⟩
  · wp_unfold; refine ⟨BitVec.ofNat 64 nvG, hldNvG, ?_⟩
    fbranch hnvG1 hnvGne
    · have hnvGEq : nvG = 1 := by
        have := congrArg BitVec.toNat hnvG1; rw [hnvGNat] at this; exact this
      refine ⟨BitVec.ofNat 64 allocG, hldAlG,
        BitVec.ofNat 64 G.terms.length, hldLenU, ?_⟩
      fbranch halGe halLt
      · have halGeNat : G.terms.length ≤ allocG := by
          rw [hallocGNat, hGLenNat] at halGe; omega
        have hNeGU : gPtr ≠ uPtr :=
          fmpzMpolySlotCapNv_atCap_ne (m := mOut) (by framecalc using hmGNv)
        have hUnaryPre :=
          fmpzMpolyUnaryCapPre_disj hNeGU
            (by framecalc using hmGNv : (WithDom (FmpzMpolySlotCapNv gPtr nvG allocG) dG ⋆
                  WithDom (FmpzMpolyAtCap stO uPtr G alUO) dUO ⋆ _) mOut)
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨stO, arO, G, nvG, allocG, alUO, dG, dUO, _,
          hwfO, hwfArO, by framecalc using hUnaryPre, ?_⟩
        dsimp only; intro rcSet arSet alSet dGSet mSet _ _ _ _ hNoRealloc
        have ⟨hrc1, harEq, hdEq, halEq⟩ :=
          hNoRealloc (Or.inr ⟨by rw [hGnv, hnvGEq], halGeNat⟩)
        refine ⟨fun _ hmSet => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
        subst arSet; subst dGSet; subst alSet; wp_unfold
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hmSet
        simp only [hNeGU, ↓reduceIte] at hmSet
        have h1 := withDom_sep_to_memDom (by framecalc using hmSet :
          (WithDom (FmpzMpolyAtCap stO uPtr G alUO) dUO ⋆ _) mSet)
        have h2 := withDom_sep_to_memDom (by framecalc using h1 :
          (WithDom (FmpzMpolySlotCapNv otherPtr 1 alVO) dVO ⋆ _) mSet)
        have h3 := withDom_sep_to_memDom (by framecalc using h2 :
          (WithDom (FmpzMpolySlotCapNv prod 1 alPO) dPO ⋆ _) mSet)
        have h4 := two_u32_to_memDom (by framecalc using h3 :
          (array (t := i32) shExp [w0O] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ _) mSet)
        rw [← hdSh4] at h4
        have hmA := memDom_merge (by framecalc using h4 : (MemDom dVO ⋆ MemDom dUO ⋆ _) mSet)
        have hmB := memDom_merge (by framecalc using hmA :
          (MemDom dPO ⋆ MemDom (fun k => dVO k ∨ dUO k) ⋆ _) mSet)
        have hmC := memDom_merge (by framecalc using hmB :
          (MemDom dSh ⋆ MemDom (fun k => dPO k ∨ dVO k ∨ dUO k) ⋆ _) mSet)
        have hcov : ∀ k, ((dSh k ∨ dPO k ∨ dVO k ∨ dUO k) ∨ arO.retired k) ↔
            inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arO.top - ar.top) k := by
          intro k; have hc := hConsO k
          dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
          simp only [false_or] at hc ⊢; exact hc
        obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
          (arF := arO) (m := mSet) hwfArO hExtArO.1 hExtArO.2.1 hExtArO.2.2.1 hcov
          (by framecalc using hmC)
        have hCtx' :=
          mpolyCtxPtrs_pack (m := storeMem mSet i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
          (by framecalc using hmRel)
        exact ⟨hstTop, (hQ 1#64 stO ar allocG dG _ (Or.inr rfl) hwfO hExtO hwfAr
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dG)).1
          rfl G hGnv hGne hGlc (by framecalc using hCtx')⟩
      · exact hJst (Or.inr (by rw [hallocGNat, hGLenNat] at halLt; omega))
    · exact hJst (Or.inl (fun h => hnvGne (by rw [h]; rfl)))

private theorem gcd_scale_pack {stS : PoolState} {u' cU0 eU0 : BitVec 64} {Ui : FmpzMpoly}
    {k : Int} {alUi : Nat} {csS cTailU0 : List (BitVec 64)} {eTailU0 : List (BitVec 32)}
    {dUi : BitVec 64 → Prop} {R' : Mem 64 → Prop} {mlS : Mem 64}
    (hcanUi : mpolyIsCanonical Ui) (hu32U0 : mpolyExpsU32 Ui.terms) (hnvU0Lt : Ui.nvars < 2 ^ 64)
    (hkNz : k ≠ 0) (hcsSL : csS.length = Ui.terms.length)
    (halU0 : Ui.terms.length + cTailU0.length = alUi) (hltU0 : alUi < 2 ^ 56)
    (hetU0 : eTailU0.length = cTailU0.length * Ui.nvars)
    (hdPre : BigIntListDenotes stS csS (Ui.terms.map fun t => k * t.coeff))
    (hDU0 : ∀ x, dUi x ↔ inRange u' 40 x ∨ inRange cU0 (8 * alUi) x ∨
      inRange eU0 (4 * (alUi * Ui.nvars)) x)
    (hmlS : (cell64 u' cU0 ⋆ cell64 (u' + 8#64) eU0 ⋆
      cell64 (u' + 16#64) (BitVec.ofNat 64 Ui.terms.length) ⋆
      cell64 (u' + 24#64) (BitVec.ofNat 64 alUi) ⋆
      cell64 (u' + 32#64) (BitVec.ofNat 64 Ui.nvars) ⋆
      array64 cU0 (csS ++ cTailU0) ⋆ array (t := i32) eU0 (mpolyEncodeExps Ui.terms ++ eTailU0) ⋆
      R') mlS) :
    (WithDom (FmpzMpolyAtCap stS u' (mpolyScaleSpec k Ui) alUi) dUi ⋆ R') mlS := by
  let Usc := mpolyScaleSpec k Ui
  have hUscDirect := mpolyScale_direct_pos hcanUi hkNz
  have hcanUsc : mpolyIsCanonical Usc := mpolyScale_isCanonical k (fun t ht => (hcanUi.1 t ht).2)
  have hEncEq : mpolyEncodeExps Usc.terms = mpolyEncodeExps Ui.terms := by
    dsimp only [Usc]; rw [hUscDirect]; unfold mpolyEncodeExps; simp [List.flatMap_map]
  have hMapEq : Usc.terms.map (·.coeff) = Ui.terms.map (fun t => k * t.coeff) := by
    dsimp only [Usc]; rw [hUscDirect]; simp [List.map_map]
  have hLenEq : Usc.terms.length = Ui.terms.length := by dsimp only [Usc]; rw [hUscDirect]; simp
  have hNvEq : Usc.nvars = Ui.nvars := by dsimp only [Usc]; rw [hUscDirect]
  have hu32Usc : mpolyExpsU32 Usc.terms := by
    dsimp only [Usc]; rw [hUscDirect]
    intro u hu; simp only [List.mem_map] at hu; rcases hu with ⟨t, ht, rfl⟩; exact hu32U0 t ht
  exact fmpzMpolyAtCap_withDom_pack (m := mlS) (D := dUi) (p := u') (cPtr := cU0) (ePtr := eU0)
    (hs := csS) (cTail := cTailU0) (eTail := eTailU0)
    hcanUsc hu32Usc (by rw [hNvEq]; exact hnvU0Lt) (by rw [hLenEq]; exact hcsSL)
    (by rw [hcsSL]; exact halU0) hltU0 (by rw [hNvEq]; exact hetU0) (by rw [hMapEq]; exact hdPre)
    (by intro x; rw [hDU0 x, hNvEq]) (by rw [hLenEq, hNvEq, hEncEq]; exact hmlS)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem gcd_inner_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    {ctx pool arena gPtr aPtr bPtr prod shExp u' v' : Val i64} {Jin : Cont []}
    {st sti : PoolState} {ar ari : ArenaState} {A B Ui Vs : FmpzMpoly}
    {ui0 vs0 : MpolyTerm} {uiRest vsRest : List MpolyTerm}
    {allocG allocA allocB alUi alVs alPi im : Nat}
    {dG dA dB dUi dVs dPi dSh : BitVec 64 → Prop}
    {cUi eUi cVs eVs : BitVec 64} {hsUi cTailUi hsVs cTailVs : List (BitVec 64)}
    {eTailUi eTailVs : List (BitVec 32)} {w0i w1 : BitVec 32}
    {R : Mem 64 → Prop} {mli : Mem 64}
    (hcanUi : mpolyIsCanonical Ui) (hcanVs : mpolyIsCanonical Vs)
    (hUinv : Ui.nvars = 1) (hVsnv : Vs.nvars = 1)
    (hUiH : Ui.terms = ui0 :: uiRest) (hVsH : Vs.terms = vs0 :: vsRest)
    (hvs0Pos : 0 < vs0.coeff) (hui0DegLt : ui0.exp.getD 0 0 < 2 ^ 32)
    (hvs0DegLt : vs0.exp.getD 0 0 < 2 ^ 32)
    (hUiLenNat : (BitVec.ofNat 64 Ui.terms.length).toNat = Ui.terms.length)
    (_hdSh4 : dSh = inRange shExp 8) (hIm : mpolyUnivarDegMeas Ui = im)
    (hwfI : sti.Wf) (hExtI : st.Extends sti) (hwfArI : ari.Wf)
    (hExtArI : ar.clearRetired.Extends ari)
    (hConsI : ar.clearRetired.Conserves ari (fun _ => False)
      (fun k => dSh k ∨ dPi k ∨ dVs k ∨ dUi k))
    (hlenUi : hsUi.length = Ui.terms.length) (hlenVs : hsVs.length = Vs.terms.length)
    (halUi : hsUi.length + cTailUi.length = alUi) (_halVs : hsVs.length + cTailVs.length = alVs)
    (hltUi : alUi < 2 ^ 56)
    (hdenUi : BigIntListDenotes sti hsUi (Ui.terms.map (·.coeff)))
    (hdenVs : BigIntListDenotes sti hsVs (Vs.terms.map (·.coeff)))
    (hflUi : (cell64 u' cUi ⋆ cell64 (u' + 8#64) eUi ⋆
      cell64 (u' + 16#64) (BitVec.ofNat 64 Ui.terms.length) ⋆
      cell64 (u' + 24#64) (BitVec.ofNat 64 alUi) ⋆
      cell64 (u' + 32#64) (BitVec.ofNat 64 Ui.nvars) ⋆
      array64 cUi (hsUi ++ cTailUi) ⋆ array (t := i32) eUi (mpolyEncodeExps Ui.terms ++ eTailUi) ⋆
      (FlintArenaAt arena ari ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool sti ⋆
       WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
       WithDom (FmpzMpolyAtCap sti aPtr A allocA) dA ⋆
       WithDom (FmpzMpolyAtCap sti bPtr B allocB) dB ⋆
       WithDom (FmpzMpolyAtCap sti v' Vs alVs) dVs ⋆
       WithDom (FmpzMpolySlotCapNv prod 1 alPi) dPi ⋆
       array (t := i32) shExp [w0i] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R)) mli)
    (hflVs : (cell64 v' cVs ⋆ cell64 (v' + 8#64) eVs ⋆
      cell64 (v' + 16#64) (BitVec.ofNat 64 Vs.terms.length) ⋆
      cell64 (v' + 24#64) (BitVec.ofNat 64 alVs) ⋆
      cell64 (v' + 32#64) (BitVec.ofNat 64 Vs.nvars) ⋆
      array64 cVs (hsVs ++ cTailVs) ⋆ array (t := i32) eVs (mpolyEncodeExps Vs.terms ++ eTailVs) ⋆
      (FlintArenaAt arena ari ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool sti ⋆
       WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
       WithDom (FmpzMpolyAtCap sti aPtr A allocA) dA ⋆
       WithDom (FmpzMpolyAtCap sti bPtr B allocB) dB ⋆
       WithDom (FmpzMpolyAtCap sti u' Ui alUi) dUi ⋆
       WithDom (FmpzMpolySlotCapNv prod 1 alPi) dPi ⋆
       array (t := i32) shExp [w0i] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R)) mli)
    (hmli : (FlintArenaAt arena ari ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool sti ⋆
      WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
      WithDom (FmpzMpolyAtCap sti aPtr A allocA) dA ⋆
      WithDom (FmpzMpolyAtCap sti bPtr B allocB) dB ⋆
      WithDom (FmpzMpolyAtCap sti u' Ui alUi) dUi ⋆
      WithDom (FmpzMpolyAtCap sti v' Vs alVs) dVs ⋆
      WithDom (FmpzMpolySlotCapNv prod 1 alPi) dPi ⋆
      array (t := i32) shExp [w0i] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) mli)
    (hldEUi : loadVal mli i64 (u' + 8#64) = some eUi)
    (hldEVs : loadVal mli i64 (v' + 8#64) = some eVs)
    (hldUiE0 : loadVal mli i32 (eUi + 0#64 * 4#64) = some (BitVec.ofNat 32 (ui0.exp.getD 0 0)))
    (hldVsE0 : loadVal mli i32 (eVs + 0#64 * 4#64) = some (BitVec.ofNat 32 (vs0.exp.getD 0 0)))
    (hdegGe :
      (BitVec.ofNat 32 (vs0.exp.getD 0 0)).toNat ≤ (BitVec.ofNat 32 (ui0.exp.getD 0 0)).toNat)
    (hBackIn : ∀ im' xs' mli', im' < im →
      gcdInnerInv ctx pool arena gPtr aPtr bPtr prod shExp u' v' st ar A B Vs
        allocG allocA allocB alVs dG dA dB dVs dSh w1 R im' xs' mli' → Jin xs' mli')
    (hFailGcd : ∀ (stl : PoolState) (arl : ArenaState) (dUL dVL dProdL : BitVec 64 → Prop)
      (PUL PVL PProdL : Mem 64 → Prop) (w0L : BitVec 32) (ml : Mem 64),
      stl.Wf → st.Extends stl → arl.Wf → ar.clearRetired.Extends arl →
      ar.clearRetired.Conserves arl (fun _ => False) (fun k => dSh k ∨ dProdL k ∨ dVL k ∨ dUL k) →
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
       WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
       WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
       WithDom PUL dUL ⋆ WithDom PVL dVL ⋆ WithDom PProdL dProdL ⋆
       array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) ml →
      storeOk ml i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (gcdInnerStepExpr ctx arena pool (BitVec.ofNat 64 ar.top) prod shExp u' v' Jin) mli :=
      by
  dsimp only [gcdInnerStepExpr, gcdInnerLoopExpr, gcdOuterBodyExpr, gcdOuterGroup,
    gcdEGrp0Body, gcdEGrp0Entry, gcdEGrp2Body, gcdEGrp2Entry, gcdECall64, gcdELoad64,
    gcdELoad32, gcdELet0, gcdEThen, gcdEElse, fmpz_mpoly_gcd_univar, fmpz_mpoly_gcd_univar_body,
    Blocks.get]
  have hdegGeNat : vs0.exp.getD 0 0 ≤ ui0.exp.getD 0 0 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hui0DegLt, Nat.mod_eq_of_lt hvs0DegLt] at hdegGe
    exact hdegGe
  -- Inner loop body: lv = v->coeffs[0]; lu = u->coeffs[0]; shift_exp[0] = u->exps[0] - v->exps[0];
  have hldCVs : loadVal mli i64 v' = some cVs := loadVal_cell64 (by framecalc using hflVs)
  have hldLV : loadVal mli i64 (cVs + 0#64 * 8#64) = some (hsVs[0]'(by rw [hlenVs, hVsH]; simp)) :=
    by
    have h := array64_load_idx_mp (m := mli) (a := cVs) (xs := hsVs ++ cTailVs) (i := 0#64)
      (by rw [List.length_append, hlenVs, hVsH]; simp; omega) (by framecalc using hflVs)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod,
          List.getElem_append_left (by rw [hlenVs, hVsH]; simp : 0 < hsVs.length)] at h; exact h
  have hldCUi : loadVal mli i64 u' = some cUi := loadVal_cell64 (by framecalc using hflUi)
  have hldLU : loadVal mli i64 (cUi + 0#64 * 8#64) = some (hsUi[0]'(by rw [hlenUi, hUiH]; simp)) :=
    by
    have h := array64_load_idx_mp (m := mli) (a := cUi) (xs := hsUi ++ cTailUi) (i := 0#64)
      (by rw [List.length_append, hlenUi, hUiH]; simp; omega) (by framecalc using hflUi)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod,
          List.getElem_append_left (by rw [hlenUi, hUiH]; simp : 0 < hsUi.length)] at h; exact h
  have hdLV : BigInt.Denotes sti (hsVs[0]'(by rw [hlenVs, hVsH]; simp)) vs0.coeff := by
    have h := BigIntListDenotes.getElem hdenVs 0 (by rw [hlenVs, hVsH]; simp) (by simp [hVsH])
    simpa [hVsH, List.getElem_map] using h
  have hdLU : BigInt.Denotes sti (hsUi[0]'(by rw [hlenUi, hUiH]; simp)) ui0.coeff := by
    have h := BigIntListDenotes.getElem hdenUi 0 (by rw [hlenUi, hUiH]; simp) (by simp [hUiH])
    simpa [hUiH, List.getElem_map] using h
  let diffW : BitVec 32 := BitVec.ofNat 32 (ui0.exp.getD 0 0) - BitVec.ofNat 32 (vs0.exp.getD 0 0)
  have hdiffNat : diffW.toNat = ui0.exp.getD 0 0 - vs0.exp.getD 0 0 := by
    dsimp only [diffW]
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hui0DegLt, Nat.mod_eq_of_lt hvs0DegLt]; exact hdegGeNat),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hui0DegLt, Nat.mod_eq_of_lt hvs0DegLt]
  obtain ⟨hstSh, hmlia⟩ := array32_store_idx (m := mli) (a := shExp)
    (xs := [w0i]) (i := 0#64) (v := diffW) (by simp)
    (by framecalc using hmli : (array (t := i32) shExp [w0i] ⋆ _) mli)
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.set_cons_zero] at hmlia
  refine ⟨cVs, hldCVs, hsVs[0]'(by rw [hlenVs, hVsH]; simp), hldLV,
    cUi, hldCUi, hsUi[0]'(by rw [hlenUi, hUiH]; simp), hldLU,
    eUi, hldEUi, BitVec.ofNat 32 (ui0.exp.getD 0 0), hldUiE0,
    eVs, hldEVs, BitVec.ofNat 32 (vs0.exp.getD 0 0), hldVsE0, hstSh, ?_⟩
  -- if (lv != BI_ONE) scale u by lv in-place
  let Usc := mpolyScaleSpec vs0.coeff Ui
  refine wp_join0 (fun mSc =>
      ∃ stSc : PoolState, stSc.Wf ∧ sti.Extends stSc ∧
        (FlintArenaAt arena ari ⋆ MemDom ar.retired ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stSc ⋆
         WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
         WithDom (FmpzMpolyAtCap stSc aPtr A allocA) dA ⋆
         WithDom (FmpzMpolyAtCap stSc bPtr B allocB) dB ⋆
         WithDom (FmpzMpolyAtCap stSc u' Usc alUi) dUi ⋆
         WithDom (FmpzMpolyAtCap stSc v' Vs alVs) dVs ⋆
         WithDom (FmpzMpolySlotCapNv prod 1 alPi) dPi ⋆
         array (t := i32) shExp [diffW] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) mSc)
    (fun _ mSc ⟨stSc, hwfSc, hExtISc, hmSc⟩ => ?_)
    (fun Jsc hJsc => ?_)
  · -- After scaling: mul_term(prod, v, lu, shift_exp), sub(u, u, prod)
    wp_unfold
    have hExt0Sc := PoolState.Extends.trans hExtI hExtISc
    refine wp_join0 (fun mFail =>
        ∃ (stF : PoolState) (arF' : ArenaState) (dUiF dPiF : BitVec 64 → Prop)
          (PUF PPF : Mem 64 → Prop),
          stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
          ar.clearRetired.Conserves arF' (fun _ => False)
            (fun k => dSh k ∨ dPiF k ∨ dVs k ∨ dUiF k) ∧
          (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
           WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
           WithDom (FmpzMpolyAtCap stF aPtr A allocA) dA ⋆
           WithDom (FmpzMpolyAtCap stF bPtr B allocB) dB ⋆
           WithDom PUF dUiF ⋆
           WithDom (FmpzMpolyAtCap stF v' Vs alVs) dVs ⋆
           WithDom PPF dPiF ⋆
           array (t := i32) shExp [diffW] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) mFail)
      (fun _ mFail ⟨stF, arF', dUiF, dPiF, PUF, PPF,
          hwfF', hExtF', hwfArF', hExtArF', hConsF', hmFail⟩ => by
        simp only [Blocks.get]; wp_unfold
        exact hFailGcd stF arF' dUiF dVs dPiF PUF _ PPF diffW mFail
          hwfF' hExtF' hwfArF' hExtArF' hConsF' hmFail)
      (fun Jms hJms => ?_)
    have hCtxSc := mpolyCtxPtrs_pack (m := mSc) (by framecalc using hmSc)
    have hProdSl :=
      sep_mono (P' := WithDom (FmpzMpolySlotCap prod alPi) dPi)
        (fun _ hw => ⟨fmpzMpolySlotCapNv_to_slotCap hw.1, hw.2⟩)
        (by framecalc using hCtxSc : (WithDom (FmpzMpolySlotCapNv prod 1 alPi) dPi ⋆ _) mSc)
    have hOptSh := sep_mono (P := array (t := i32) shExp [diffW])
      (P' := optExpArrayAt shExp Vs.nvars [diffW])
      (fun _ ha => by
        unfold optExpArrayAt; rw [hVsnv]; simp only [Nat.one_ne_zero, ↓reduceIte]; exact ha)
      (by framecalc using hProdSl : (array (t := i32) shExp [diffW] ⋆ _) mSc)
    refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, stSc, ari, Vs, ui0.coeff, alPi, alVs, [diffW], dPi, dVs, _,
      hwfSc, hwfArI, BigInt.Denotes.mono hExtISc hdLU, by simp [hVsnv],
      by framecalc using hOptSh, ?_⟩
    dsimp only; intro rcM stM arM alPiM dPiM mM _ hwfM hExtScM hwfArM hExtArIM hConsIM
    have hExt0M := PoolState.Extends.trans hExt0Sc hExtScM
    have hExtAr0M := ArenaState.Extends.trans hExtArI hExtArIM
    have hConsM : ar.clearRetired.Conserves arM (fun _ => False)
        (fun k => dSh k ∨ dPiM k ∨ dVs k ∨ dUi k) :=
      arena_conserves_iff (fun _ => (or_reord4_2 _ _ _ _).symm)
        (arena_conserves_update_left hExtArI hExtArIM hwfArM
          (arena_conserves_iff (fun _ => or_reord4_2 _ _ _ _) hConsI) hConsIM)
    refine ⟨fun h1 hmM => ?_, fun h0 hmM => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      unfold optExpArrayAt at hmM; rw [hVsnv] at hmM; simp only [Nat.one_ne_zero, ↓reduceIte] at hmM
      have hUscM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM u' Usc alUi) dUi)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtScM hw.1, hw.2⟩)
        (by framecalc using hmM : (WithDom (FmpzMpolyAtCap stSc u' Usc alUi) dUi ⋆ _) mM)
      have hAM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM aPtr A allocA) dA)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtScM hw.1, hw.2⟩)
        (by framecalc using hUscM : (WithDom (FmpzMpolyAtCap stSc aPtr A allocA) dA ⋆ _) mM)
      have hBM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM bPtr B allocB) dB)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtScM hw.1, hw.2⟩)
        (by framecalc using hAM : (WithDom (FmpzMpolyAtCap stSc bPtr B allocB) dB ⋆ _) mM)
      let Prod := mpolyMulTermSpec Vs ui0.coeff ([diffW].map BitVec.toNat)
      have hNeUP : u' ≠ prod := fmpzMpolyAtCap_withDom_disj_ne (m := mM) (by framecalc using hBM)
      have hSubPre := fmpzMpolyBinCapPre_self_left hNeUP
        (by framecalc using hBM :
          (WithDom (FmpzMpolyAtCap stM u' Usc alUi) dUi ⋆
           WithDom (FmpzMpolyAtCap stM prod Prod alPiM) dPiM ⋆ _) mM)
      refine wp_call_spec hSubCap ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stM, arM, Usc, Prod, alUi, alUi, alPiM, dUi, dUi, dPiM, _,
        hwfM, hwfArM, by dsimp [Usc, Prod, mpolyScaleSpec, mpolyMulTermSpec, mpolyCanon]; omega,
        by framecalc using hSubPre, ?_⟩
      dsimp only; intro rcSub stS arS alUiS dUiS mS _ hwfS hExtMS hwfArS hExtArMS hConsMS
      have hExt0S := PoolState.Extends.trans hExt0M hExtMS
      have hExtAr0S := ArenaState.Extends.trans hExtAr0M hExtArMS
      have hConsS : ar.clearRetired.Conserves arS (fun _ => False)
          (fun k => dSh k ∨ dPiM k ∨ dVs k ∨ dUiS k) :=
        arena_conserves_iff (fun _ => (or_reord4_4 _ _ _ _).symm)
          (arena_conserves_update_left hExtAr0M hExtArMS hwfArS
            (arena_conserves_iff (fun _ => or_reord4_4 _ _ _ _) hConsM) hConsMS)
      refine ⟨fun h1 hmS => ?_, fun h0 hmS => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hmS
        simp only [hNeUP, ↓reduceIte] at hmS
        have hUnpS := mpolyCtxPtrs_unpack (by framecalc using hmS :
          (MpolyCtxPtrs ctx pool arena stS arS ⋆ _) mS)
        have hVsS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS v' Vs alVs) dVs)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
          (by framecalc using hUnpS : (WithDom (FmpzMpolyAtCap stM v' Vs alVs) dVs ⋆ _) mS)
        have hAS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS aPtr A allocA) dA)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
          (by framecalc using hVsS : (WithDom (FmpzMpolyAtCap stM aPtr A allocA) dA ⋆ _) mS)
        have hBS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS bPtr B allocB) dB)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
          (by framecalc using hAS : (WithDom (FmpzMpolyAtCap stM bPtr B allocB) dB ⋆ _) mS)
        have hProdS := sep_mono (P' := WithDom (FmpzMpolySlotCapNv prod 1 alPiM) dPiM)
          (fun _ hw => ⟨by
            have h := fmpzMpolyAtCap_to_slotCapNv hw.1
            dsimp [Prod, mpolyMulTermSpec, mpolyCanon] at h; rwa [hVsnv] at h, hw.2⟩)
          (by framecalc using hBS : (WithDom (FmpzMpolyAtCap stS prod Prod alPiM) dPiM ⋆ _) mS)
        have hDegDec : mpolyUnivarDegMeas (mpolySub Usc Prod) < im := by
          rw [← hIm]
          have hPeq : Prod = mpolyMulTermSpec Vs ui0.coeff [ui0.exp.getD 0 0 - vs0.exp.getD 0 0] :=
            by
            dsimp only [Prod]; simp [hdiffNat]
          rw [hPeq]
          exact mpolyGcdUnivar_step_deg hcanUi hcanVs hUinv hVsnv hUiH hVsH hvs0Pos hdegGeNat
        exact hBackIn (mpolyUnivarDegMeas (mpolySub Usc Prod)) () mS hDegDec
          ⟨stS, arS, mpolySub Usc Prod, alUiS, alPiM, dUiS, dPiM, diffW,
           rfl, hwfS, hExt0S, hwfArS, hExtAr0S,
           by dsimp [mpolySub, mpolyCanon, Usc, mpolyScaleSpec]; exact hUinv,
           hConsS, by framecalc using hProdS⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hmS
        simp only [hNeUP, ↓reduceIte] at hmS
        have hUnpS := mpolyCtxPtrs_unpack (by framecalc using hmS :
          (MpolyCtxPtrs ctx pool arena stS arS ⋆ _) mS)
        have hVsS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS v' Vs alVs) dVs)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
          (by framecalc using hUnpS : (WithDom (FmpzMpolyAtCap stM v' Vs alVs) dVs ⋆ _) mS)
        have hAS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS aPtr A allocA) dA)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
          (by framecalc using hVsS : (WithDom (FmpzMpolyAtCap stM aPtr A allocA) dA ⋆ _) mS)
        have hBS := sep_mono (P' := WithDom (FmpzMpolyAtCap stS bPtr B allocB) dB)
          (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtMS hw.1, hw.2⟩)
          (by framecalc using hAS : (WithDom (FmpzMpolyAtCap stM bPtr B allocB) dB ⋆ _) mS)
        exact hJms mS ⟨stS, arS, dUiS, dPiM, _, _,
          hwfS, hExt0S, hwfArS, hExtAr0S, hConsS, by framecalc using hBS⟩
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      unfold optExpArrayAt at hmM; rw [hVsnv] at hmM; simp only [Nat.one_ne_zero, ↓reduceIte] at hmM
      have hUnpM := mpolyCtxPtrs_unpack (by framecalc using hmM :
        (MpolyCtxPtrs ctx pool arena stM arM ⋆ _) mM)
      have hAM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM aPtr A allocA) dA)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtScM hw.1, hw.2⟩)
        (by framecalc using hUnpM : (WithDom (FmpzMpolyAtCap stSc aPtr A allocA) dA ⋆ _) mM)
      have hBM := sep_mono (P' := WithDom (FmpzMpolyAtCap stM bPtr B allocB) dB)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtScM hw.1, hw.2⟩)
        (by framecalc using hAM : (WithDom (FmpzMpolyAtCap stSc bPtr B allocB) dB ⋆ _) mM)
      exact hJms mM ⟨stM, arM, dUi, dPiM, _, _,
        hwfM, hExt0M, hwfArM, hExtAr0M, hConsM, by framecalc using hBM⟩
  · -- `if (lv != BI_ONE)` scaling loop
    fbranch hlvNe3 hlvEq3
    · let mSc0 := storeMem mli i32 (shExp + 0#64 * 4#64) diffW
      obtain ⟨cU0, eU0, hsU0, cTailU0, eTailU0, hlenEU0, hu32U0,
          hnvU0Lt, hlenU0, halU0, hltU0, hetU0, _, hdenU0, hDU0, hflU0⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hu => hu.2)
          (by dsimp only [mSc0]; framecalc using hmlia :
            (WithDom (FmpzMpolyAtCap sti u' Ui alUi) dUi ⋆ _) mSc0))
      have hvs0Nz : vs0.coeff ≠ 0 := by omega
      have hUscDirect := mpolyScale_direct_pos hcanUi hvs0Nz
      fwhile_vars (μ := fun idx => Ui.terms.length - idx.toNat)
        (inv := fun idx mlS =>
          ∃ (stS : PoolState) (csS : List (BitVec 64)),
            idx.toNat ≤ Ui.terms.length ∧ csS.length = Ui.terms.length ∧
            stS.Wf ∧ sti.Extends stS ∧
            BigIntListDenotes stS (csS.take idx.toNat)
              ((Ui.terms.take idx.toNat).map fun t => vs0.coeff * t.coeff) ∧
            BigIntListDenotes stS (csS.drop idx.toNat)
              ((Ui.terms.drop idx.toNat).map (·.coeff)) ∧
            (cell64 u' cU0 ⋆ cell64 (u' + 8#64) eU0 ⋆
             cell64 (u' + 16#64) (BitVec.ofNat 64 Ui.terms.length) ⋆
             cell64 (u' + 24#64) (BitVec.ofNat 64 alUi) ⋆
             cell64 (u' + 32#64) (BitVec.ofNat 64 Ui.nvars) ⋆
             array64 cU0 (csS ++ cTailU0) ⋆
             array (t := i32) eU0 (mpolyEncodeExps Ui.terms ++ eTailU0) ⋆
             FlintArenaAt arena ari ⋆ MemDom ar.retired ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stS ⋆
             WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
             WithDom (FmpzMpolyAtCap stS aPtr A allocA) dA ⋆
             WithDom (FmpzMpolyAtCap stS bPtr B allocB) dB ⋆
             WithDom (FmpzMpolyAtCap stS v' Vs alVs) dVs ⋆
             WithDom (FmpzMpolySlotCapNv prod 1 alPi) dPi ⋆
             array (t := i32) shExp [diffW] ⋆
             array (t := i32) (shExp + 4#64) [w1] ⋆ R) mlS)
      · rintro ⟨stS, csS, hidxLe, hcsSL, hwfS, hExtIS, hdPre, hdPost, hmlS⟩
        have hldLenS : loadVal mlS i64 (u' + 16#64) =
            some (BitVec.ofNat 64 Ui.terms.length) :=
          loadVal_cell64 (by framecalc using hmlS)
        refine ⟨BitVec.ofNat 64 Ui.terms.length, hldLenS, ?_⟩
        fbranch hidxLt hidxGe
        · rw [hUiLenNat] at hidxLt
          have hidx' : (idx + 1#64).toNat = idx.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hldCS : loadVal mlS i64 u' = some cU0 :=
            loadVal_cell64 (by framecalc using hmlS)
          have hldElem : loadVal mlS i64 (cU0 + idx * 8#64) =
              some (csS[idx.toNat]'(by omega)) := by
            have h := array64_load_idx_mp (m := mlS) (a := cU0)
              (xs := csS ++ cTailU0) (i := idx)
              (by rw [List.length_append, hcsSL]; omega) (by framecalc using hmlS)
            rwa [List.getElem_append_left (by omega)] at h
          have hdElem : BigInt.Denotes stS (csS[idx.toNat]'(by omega))
              (Ui.terms[idx.toNat]'hidxLt).coeff := by
            have h := BigIntListDenotes.getElem hdPost 0
              (by simp [hcsSL]; omega) (by simp; omega)
            simpa [List.getElem_drop, List.getElem_map] using h
          refine ⟨cU0, hldCS, csS[idx.toNat]'(by omega), hldElem, ?_⟩
          refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
          refine ⟨stS, (Ui.terms[idx.toNat]'hidxLt).coeff, vs0.coeff, _,
            hwfS, hdElem, BigInt.Denotes.mono hExtIS hdLV,
            by framecalc using hmlS, ?_⟩
          dsimp only; intro sc stS1 mlS1 hwfS1 hExtSS1 hscRes hmlS1
          have hExtIS1 := PoolState.Extends.trans hExtIS hExtSS1
          have hExt0S1 := PoolState.Extends.trans hExtI hExtIS1
          have hAS1 := sep_mono (P' := WithDom (FmpzMpolyAtCap stS1 aPtr A allocA) dA)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtSS1 hw.1, hw.2⟩)
            (by framecalc using hmlS1 : (WithDom (FmpzMpolyAtCap stS aPtr A allocA) dA ⋆ _) mlS1)
          have hBS1 := sep_mono (P' := WithDom (FmpzMpolyAtCap stS1 bPtr B allocB) dB)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtSS1 hw.1, hw.2⟩)
            (by framecalc using hAS1 : (WithDom (FmpzMpolyAtCap stS bPtr B allocB) dB ⋆ _) mlS1)
          have hVS1 := sep_mono (P' := WithDom (FmpzMpolyAtCap stS1 v' Vs alVs) dVs)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtSS1 hw.1, hw.2⟩)
            (by framecalc using hBS1 : (WithDom (FmpzMpolyAtCap stS v' Vs alVs) dVs ⋆ _) mlS1)
          fbranch hsc0 hscNz
          · have h0 := fmpzMpolyBufAt_withDom_pack (m := mlS1) (p := u') (cPtr := cU0) (ePtr := eU0)
                (nv := Ui.nvars) (n := Ui.terms.length) (cs := csS ++ cTailU0)
                (es := mpolyEncodeExps Ui.terms ++ eTailU0) (D := dUi)
                (by simp [hcsSL]) (by simp [hcsSL]; omega) hnvU0Lt
                (by rw [List.length_append, mpolyEncodeExps_length hlenEU0, hetU0,
                  List.length_append, hcsSL, ← Nat.add_mul])
                (by intro k; rw [hDU0 k, List.length_append, hcsSL,
                  List.length_append, mpolyEncodeExps_length hlenEU0, hetU0, ← Nat.add_mul,
                  show Ui.terms.length + cTailU0.length = alUi by omega])
                (by rw [List.length_append, hcsSL,
                  show Ui.terms.length + cTailU0.length = alUi by omega]; framecalc using hVS1)
            have hBufU := sep_mono (P' := WithDom (FmpzMpolySlotCapNv u' 1 alUi) dUi)
                (fun _ hw => ⟨⟨Ui.terms.length, csS ++ cTailU0,
                  mpolyEncodeExps Ui.terms ++ eTailU0,
                  by simp [hcsSL]; omega,
                  by have h1 := hw.1; rwa [hUinv] at h1⟩, hw.2⟩) h0
            exact hFailGcd stS1 ari dUi dVs dPi _ _ _ diffW mlS1
              hwfS1 hExt0S1 hwfArI hExtArI hConsI (by framecalc using hBufU)
          · have hdsc : BigInt.Denotes stS1 sc
                (vs0.coeff * (Ui.terms[idx.toNat]'hidxLt).coeff) := by
              rw [Int.mul_comm]; exact hscRes.elim (fun h => absurd h hscNz) id
            have hldCS1 : loadVal mlS1 i64 u' = some cU0 :=
              loadVal_cell64 (by framecalc using hVS1)
            obtain ⟨hstSc, hmlS2⟩ := array64_store_idx_mp (i := idx) (v := sc)
              (by rw [List.length_append, hcsSL]; omega)
              (by framecalc using hVS1 : (array64 cU0 (csS ++ cTailU0) ⋆ _) mlS1)
            rw [List.set_append_left (h := (by omega : idx.toNat < csS.length))] at hmlS2
            refine ⟨cU0, hldCS1, hstSc, ?_⟩; wp_unfold
            have hdPre' : BigIntListDenotes stS1 ((csS.set idx.toNat sc).take (idx.toNat + 1))
                ((Ui.terms.take (idx.toNat + 1)).map fun t => vs0.coeff * t.coeff) := by
              rw [List.take_succ_eq_append_getElem (by simp [hcsSL]; omega),
                List.getElem_set_self, list_take_set_of_le (Nat.le_refl _),
                List.take_succ_eq_append_getElem hidxLt, List.map_append,
                List.map_cons, List.map_nil]
              exact BigIntListDenotes.append (BigIntListDenotes.mono hExtSS1 hdPre) ⟨hdsc, trivial⟩
            have hdPost' : BigIntListDenotes stS1 ((csS.set idx.toNat sc).drop (idx.toNat + 1))
                ((Ui.terms.drop (idx.toNat + 1)).map (·.coeff)) := by
              have hdropEq : (csS.set idx.toNat sc).drop (idx.toNat + 1) =
                  csS.drop (idx.toNat + 1) := by
                apply List.ext_getElem (by simp)
                intro k _ _
                simp [List.getElem_set_ne (by omega : idx.toNat ≠ idx.toNat + 1 + k)]
              rw [hdropEq]
              have h1 := BigIntListDenotes.mono hExtSS1 hdPost
              rw [List.drop_eq_getElem_cons (by omega : idx.toNat < csS.length),
                List.drop_eq_getElem_cons hidxLt, List.map_cons] at h1
              exact h1.2
            exact hBack (idx + 1#64) _ (by omega)
              ⟨stS1, csS.set idx.toNat sc, by omega, by simp [hcsSL], hwfS1, hExtIS1,
               by rw [hidx']; exact hdPre', by rw [hidx']; exact hdPost',
               by framecalc using hmlS2⟩
        · rw [hUiLenNat] at hidxGe
          have hidxEq : idx.toNat = Ui.terms.length := by omega
          rw [hidxEq, List.take_of_length_le (by omega), List.take_length] at hdPre
          have hUscPack := gcd_scale_pack (mlS := mlS) hcanUi hu32U0 hnvU0Lt hvs0Nz hcsSL
            (by rw [← hlenU0]; exact halU0) hltU0 hetU0 hdPre hDU0 (by framecalc using hmlS)
          exact hJsc mlS ⟨stS, hwfS, hExtIS, by framecalc using hUscPack⟩
      · wp_unfold
        exact hJ 0#64 mSc0 ⟨sti, hsU0, Nat.zero_le _, hlenU0, hwfI,
          PoolState.Extends.refl sti, by simp [BigIntListDenotes],
          by simpa using hdenU0, by framecalc using hflU0⟩
    · wp_unfold
      have hvs0Eq1 : vs0.coeff = 1 := (BigInt.Denotes.eq_three_iff hdLV).mp hlvEq3
      have hUscEq : Usc = Ui := by
        dsimp only [Usc]; rw [hvs0Eq1, mpolyScale_direct_pos hcanUi (by decide)]
        cases Ui; simp
      exact hJsc (storeMem mli i32 (shExp + 0#64 * 4#64) diffW)
        ⟨sti, hwfI, PoolState.Extends.refl sti, by rw [hUscEq]; framecalc using hmlia⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
private theorem gcd_inner_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPrim : Γ.Has "fmpz_mpoly_primitive_part_inplace" fmpzMpolyPrimitivePartInplaceSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    {ctx pool arena gPtr aPtr bPtr prod shExp u' v' : Val i64}
    {Bcont Lcont : Cont [i64, i64]}
    {st stl : PoolState} {ar arl : ArenaState} {A B Us Vs : FmpzMpoly}
    {allocG allocA allocB alUs alVs alPL meas : Nat}
    {dG dA dB dUs dVs dPL dSh : BitVec 64 → Prop}
    {w0L w1 : BitVec 32} {R : Mem 64 → Prop} {ml : Mem 64}
    (hdSh4 : dSh = inRange shExp 8)
    (hwfL : stl.Wf) (hExtL : st.Extends stl) (hwfArL : arl.Wf)
    (hExtArL : ar.clearRetired.Extends arl)
    (hUsnv : Us.nvars = 1) (hVsnv : Vs.nvars = 1) (hVsne : Vs.terms ≠ [])
    (hVslc : match Vs.terms with | t :: _ => 0 < t.coeff | [] => False)
    (hVsMeasLe : mpolyUnivarDegMeas Vs ≤ meas)
    (hConsS : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dSh k ∨ dPL k ∨ dVs k ∨ dUs k))
    (hmlS : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
      WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
      WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
      WithDom (FmpzMpolyAtCap stl u' Us alUs) dUs ⋆
      WithDom (FmpzMpolyAtCap stl v' Vs alVs) dVs ⋆
      WithDom (FmpzMpolySlotCapNv prod 1 alPL) dPL ⋆
      array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) ml)
    (hBrk : ∀ r m', gcdBrkPost ctx pool arena gPtr aPtr bPtr prod shExp st ar A B
      allocG allocA allocB dG dA dB dSh w1 R r m' → Bcont r m')
    (hBack : ∀ n' ys m', n' < meas → gcdOuterInv ctx pool arena gPtr aPtr bPtr prod shExp st ar A B
      allocG allocA allocB dG dA dB dSh w1 R n' ys m' → Lcont ys m')
    (hFailGcd : ∀ (stl : PoolState) (arl : ArenaState) (dUL dVL dProdL : BitVec 64 → Prop)
      (PUL PVL PProdL : Mem 64 → Prop) (w0L : BitVec 32) (ml : Mem 64),
      stl.Wf → st.Extends stl → arl.Wf → ar.clearRetired.Extends arl →
      ar.clearRetired.Conserves arl (fun _ => False) (fun k => dSh k ∨ dProdL k ∨ dVL k ∨ dUL k) →
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
       WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
       WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
       WithDom PUL dUL ⋆ WithDom PVL dVL ⋆ WithDom PProdL dProdL ⋆
       array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) ml →
      storeOk ml i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (gcdInnerLoopExpr ctx arena pool (BitVec.ofNat 64 ar.top) prod shExp u' v'
      Bcont Lcont) ml := by
  dsimp only [gcdInnerLoopExpr, gcdOuterBodyExpr, gcdOuterGroup, gcdEGrp0Body, gcdEGrp0Entry,
    gcdEGrp2Body, gcdEGrp2Entry, gcdECall64, gcdELoad64, gcdELet0, gcdEThen, gcdEElse,
    fmpz_mpoly_gcd_univar, fmpz_mpoly_gcd_univar_body, Blocks.get]
  have hcanVs : mpolyIsCanonical Vs := by
    rcases sep_iff.mp (by framecalc using hmlS :
        (WithDom (FmpzMpolyAtCap stl v' Vs alVs) dVs ⋆ _) ml)
      with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
  rcases hVsH : Vs.terms with _ | ⟨vs0, vsRest⟩
  · exact absurd hVsH hVsne
  have hvs0Pos : 0 < vs0.coeff := by rw [hVsH] at hVslc; exact hVslc
  have hvs0E := mpolyUnivar_exp_singleton hcanVs hVsnv
    (by rw [hVsH]; exact List.mem_cons_self ..)
  refine wp_loop_group
    (gcdInnerInv ctx pool arena gPtr aPtr bPtr prod shExp u' v' st ar A B Vs
      allocG allocA allocB alVs dG dA dB dVs dSh w1 R)
    (fun Jin im _ mli hBackIn hInvIn => ?_)
    (fun Jin hJin => ?_)
  · wp_unfold
    rcases hInvIn with ⟨sti, ari, Ui, alUi, alPi, dUi, dPi, w0i,
      hIm, hwfI, hExtI, hwfArI, hExtArI, hUinv, hConsI, hmli⟩
    have hcanUi : mpolyIsCanonical Ui := by
      rcases sep_iff.mp (by framecalc using hmli :
          (WithDom (FmpzMpolyAtCap sti u' Ui alUi) dUi ⋆ _) mli)
        with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
    obtain ⟨cUi, eUi, hsUi, cTailUi, eTailUi, hlenEUi, hu32Ui, _, hlenUi,
        halUi, hltUi, hetUi, _, hdenUi, hDUi, hflUi⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hu => hu.2)
        (by framecalc using hmli : (WithDom (FmpzMpolyAtCap sti u' Ui alUi) dUi ⋆ _) mli))
    obtain ⟨cVs, eVs, hsVs, cTailVs, eTailVs, _, hu32Vs, _, hlenVs,
        halVs, _, _, _, hdenVs, _, hflVs⟩ :=
      fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hv => hv.2)
        (by framecalc using hmli : (WithDom (FmpzMpolyAtCap sti v' Vs alVs) dVs ⋆ _) mli))
    have hUiLenNat : (BitVec.ofNat 64 Ui.terms.length).toNat = Ui.terms.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hldLenUi : loadVal mli i64 (u' + 16#64) =
        some (BitVec.ofNat 64 Ui.terms.length) :=
      loadVal_cell64 (by framecalc using hflUi)
    refine wp_join0_same (Ui.terms = [] ∨ mpolyUnivarDegMeas Ui < mpolyUnivarDegMeas Vs)
      (fun _ hDoneIn => ?_) (fun JexitIn hExitIn => ?_)
    · -- Inner loop exited!
      wp_unfold; refine ⟨BitVec.ofNat 64 Ui.terms.length, hldLenUi, ?_⟩
      fbranch hui0 huiNz
      · -- u->length == 0 -> u = v; break;
        have hUiSlot :=
          sep_mono (P' := WithDom (FmpzMpolySlotCapNv u' 1 alUi) dUi)
            (fun _ hw => ⟨by
              have h := fmpzMpolyAtCap_to_slotCapNv hw.1
              rwa [hUinv] at h, hw.2⟩)
            (by framecalc using hmli : (WithDom (FmpzMpolyAtCap sti u' Ui alUi) dUi ⋆ _) mli)
        exact hBrk (v', v', ()) mli ⟨u', sti, ari, Vs, alVs, alUi, alPi,
          dVs, dUi, dPi, w0i, hwfI, hExtI, hwfArI, hExtArI, hVsnv, hVsne,
          hVslc, arena_conserves_iff (fun _ => or_reord4_swap34 _ _ _ _) hConsI,
          by framecalc using hUiSlot⟩
      · -- u->length > 0 -> prim(u), swap u and v, back-edge to outer loop!
        have hUine : Ui.terms ≠ [] := fun h => huiNz (by rw [h]; rfl)
        have hUiDegLt : mpolyUnivarDegMeas Ui < mpolyUnivarDegMeas Vs :=
          hDoneIn.elim (fun h => absurd h hUine) id
        refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
        refine ⟨sti, Ui, alUi, dUi, _, hwfI, by framecalc using hmli, ?_⟩
        dsimp only; intro rcP stP mP _ hwfP hExtIP
        have hExt0P := PoolState.Extends.trans hExtI hExtIP
        refine ⟨fun h1 Uprim hUpnv _ hUppos hScale hmP => ?_, fun h0 hmP => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          obtain ⟨hUpne, hUplc⟩ := hUppos hUine
          rcases hScale with ⟨k, hkNz, hkEq⟩
          have hcanUp : mpolyIsCanonical Uprim := by
            rcases sep_iff.mp (by framecalc using hmP :
                (WithDom (FmpzMpolyAtCap stP u' Uprim alUi) dUi ⋆ _) mP)
              with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
          have hMeasEq := mpolyUnivarDegMeas_of_scale hcanUp hkNz hkEq
          have hVsP := sep_mono (P' := WithDom (FmpzMpolyAtCap stP v' Vs alVs) dVs)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtIP hw.1, hw.2⟩)
            (by framecalc using hmP : (WithDom (FmpzMpolyAtCap sti v' Vs alVs) dVs ⋆ _) mP)
          have hAP := sep_mono (P' := WithDom (FmpzMpolyAtCap stP aPtr A allocA) dA)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtIP hw.1, hw.2⟩)
            (by framecalc using hVsP : (WithDom (FmpzMpolyAtCap sti aPtr A allocA) dA ⋆ _) mP)
          have hBP := sep_mono (P' := WithDom (FmpzMpolyAtCap stP bPtr B allocB) dB)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtIP hw.1, hw.2⟩)
            (by framecalc using hAP : (WithDom (FmpzMpolyAtCap sti bPtr B allocB) dB ⋆ _) mP)
          exact hBack (mpolyUnivarDegMeas Uprim) (v', u', ()) mP
            (by omega)
            ⟨stP, ari, Vs, Uprim, alVs, alUi, alPi, dVs, dUi, dPi, w0i,
             rfl, hwfP, hExt0P, hwfArI, hExtArI, hVsnv, hUpnv.trans hUinv,
             hVsne, hVslc, fun _ => hUplc,
             arena_conserves_iff (fun _ => or_reord4_swap34 _ _ _ _) hConsI,
             by framecalc using hBP⟩
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          have hVsP := sep_mono (P' := WithDom (FmpzMpolyAtCap stP v' Vs alVs) dVs)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtIP hw.1, hw.2⟩)
            (by framecalc using hmP : (WithDom (FmpzMpolyAtCap sti v' Vs alVs) dVs ⋆ _) mP)
          have hAP := sep_mono (P' := WithDom (FmpzMpolyAtCap stP aPtr A allocA) dA)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtIP hw.1, hw.2⟩)
            (by framecalc using hVsP : (WithDom (FmpzMpolyAtCap sti aPtr A allocA) dA ⋆ _) mP)
          have hBP := sep_mono (P' := WithDom (FmpzMpolyAtCap stP bPtr B allocB) dB)
            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtIP hw.1, hw.2⟩)
            (by framecalc using hAP : (WithDom (FmpzMpolyAtCap sti bPtr B allocB) dB ⋆ _) mP)
          exact hFailGcd stP ari dUi dVs dPi _ _ _ w0i mP
            hwfP hExt0P hwfArI hExtArI hConsI (by framecalc using hBP)
    · -- Check `u->length > 0 && u->exps[0] >= v->exps[0]`
      refine ⟨BitVec.ofNat 64 Ui.terms.length, hldLenUi, ?_⟩
      fbranch huiPos huiZ
      · have hUine : Ui.terms ≠ [] := by intro h; rw [h] at huiPos; simp at huiPos
        rcases hUiH : Ui.terms with _ | ⟨ui0, uiRest⟩
        · exact absurd hUiH hUine
        have hui0E := mpolyUnivar_exp_singleton hcanUi hUinv
          (by rw [hUiH]; exact List.mem_cons_self ..)
        have hui0DegLt : ui0.exp.getD 0 0 < 2 ^ 32 := by
          have h := hu32Ui ui0 (by rw [hUiH]; exact List.mem_cons_self ..)
          rw [hui0E] at h; exact h _ (List.mem_cons_self ..)
        have hvs0DegLt : vs0.exp.getD 0 0 < 2 ^ 32 := by
          have h := hu32Vs vs0 (by rw [hVsH]; exact List.mem_cons_self ..)
          rw [hvs0E] at h; exact h _ (List.mem_cons_self ..)
        have hldEUi : loadVal mli i64 (u' + 8#64) = some eUi :=
          loadVal_cell64 (by framecalc using hflUi)
        have hldEVs : loadVal mli i64 (v' + 8#64) = some eVs :=
          loadVal_cell64 (by framecalc using hflVs)
        have hldUiE0 : loadVal mli i32 (eUi + 0#64 * 4#64) =
          some (BitVec.ofNat 32 (ui0.exp.getD 0 0)) :=
          array32_load_univar0 hUiH hui0E (by framecalc using hflUi)
        have hldVsE0 : loadVal mli i32 (eVs + 0#64 * 4#64) =
          some (BitVec.ofNat 32 (vs0.exp.getD 0 0)) :=
          array32_load_univar0 hVsH hvs0E (by framecalc using hflVs)
        refine ⟨eUi, hldEUi, BitVec.ofNat 32 (ui0.exp.getD 0 0), hldUiE0,
          eVs, hldEVs, BitVec.ofNat 32 (vs0.exp.getD 0 0), hldVsE0, ?_⟩
        fbranch hdegGe hdegLt
        · exact gcd_inner_step_wp (cUi := cUi) (eUi := eUi) (cVs := cVs) (eVs := eVs)
            (eTailUi := eTailUi) (eTailVs := eTailVs) (mli := mli)
            hMulOom hMulTerm hSubCap hcanUi hcanVs hUinv hVsnv hUiH hVsH
            hvs0Pos hui0DegLt hvs0DegLt hUiLenNat hdSh4 hIm hwfI hExtI hwfArI hExtArI hConsI hlenUi
            hlenVs halUi halVs hltUi hdenUi hdenVs
            (by framecalc using hflUi) (by framecalc using hflVs)
            hmli hldEUi hldEVs hldUiE0 hldVsE0 hdegGe hBackIn hFailGcd
        · -- u->exps[0] < v->exps[0] -> exit inner loop!
          have hdegLtNat : ui0.exp.getD 0 0 < vs0.exp.getD 0 0 := by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hui0DegLt, Nat.mod_eq_of_lt hvs0DegLt] at hdegLt
            exact hdegLt
          exact hExitIn (Or.inr (by unfold mpolyUnivarDegMeas; rw [hUiH, hVsH]; dsimp only; omega))
      · -- u->length == 0 -> exit inner loop!
        exact hExitIn (Or.inl (List.eq_nil_of_length_eq_zero (by
          have : (BitVec.ofNat 64 Ui.terms.length).toNat = 0 := by
            have : BitVec.ofNat 64 Ui.terms.length = 0#64 := by
              apply BitVec.eq_of_toNat_eq; simpa using huiZ
            rw [this]; rfl
          rw [hUiLenNat] at this; exact this)))
  · -- Inner loop entry
    wp_unfold
    exact hJin (mpolyUnivarDegMeas Us) () _
      ⟨stl, arl, Us, alUs, alPL, dUs, dPL, w0L, rfl,
       hwfL, hExtL, hwfArL, hExtArL, hUsnv, hConsS, hmlS⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
private theorem gcd_outer_body_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPrim : Γ.Has "fmpz_mpoly_primitive_part_inplace" fmpzMpolyPrimitivePartInplaceSpec)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    {ctx pool arena gPtr aPtr bPtr prod shExp uPtr vPtr : Val i64}
    {Bcont Lcont : Cont [i64, i64]}
    {st : PoolState} {ar : ArenaState} {A B : FmpzMpoly}
    {allocG allocA allocB meas : Nat} {dG dA dB dSh : BitVec 64 → Prop}
    {w1 : BitVec 32} {R : Mem 64 → Prop} {ml : Mem 64}
    (hdSh4 : dSh = inRange shExp 8)
    (hInv : gcdOuterInv ctx pool arena gPtr aPtr bPtr prod shExp st ar A B allocG allocA allocB
      dG dA dB dSh w1 R meas (uPtr, vPtr, ()) ml)
    (hBrk : ∀ r m', gcdBrkPost ctx pool arena gPtr aPtr bPtr prod shExp st ar A B
      allocG allocA allocB dG dA dB dSh w1 R r m' → Bcont r m')
    (hBack : ∀ n' ys m', n' < meas → gcdOuterInv ctx pool arena gPtr aPtr bPtr prod shExp st ar A B
      allocG allocA allocB dG dA dB dSh w1 R n' ys m' → Lcont ys m')
    (hFailGcd : ∀ (stl : PoolState) (arl : ArenaState) (dUL dVL dProdL : BitVec 64 → Prop)
      (PUL PVL PProdL : Mem 64 → Prop) (w0L : BitVec 32) (ml : Mem 64),
      stl.Wf → st.Extends stl → arl.Wf → ar.clearRetired.Extends arl →
      ar.clearRetired.Conserves arl (fun _ => False) (fun k => dSh k ∨ dProdL k ∨ dVL k ∨ dUL k) →
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
       WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
       WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
       WithDom PUL dUL ⋆ WithDom PVL dVL ⋆ WithDom PProdL dProdL ⋆
       array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) ml →
      storeOk ml i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (gcdOuterBodyExpr ctx arena pool (BitVec.ofNat 64 ar.top) prod shExp uPtr vPtr
      Bcont Lcont) ml := by
  dsimp only [gcdOuterBodyExpr, gcdOuterGroup, gcdEGrp0Entry, gcdEGrp2Body, gcdEGrp2Entry,
    gcdECall64, gcdELoad64, gcdELet0, gcdEThen, gcdEElse, fmpz_mpoly_gcd_univar,
    fmpz_mpoly_gcd_univar_body, Blocks.get]
  simp only [Blocks.get]; wp_unfold
  rcases hInv with ⟨stl, arl, U, V, alUL, alVL, alPL, dUL, dVL, dPL, w0L,
    hMeas, hwfL, hExtL, hwfArL, hExtArL, hUnv, hVnv, hUne, hUlc, hVlc,
    hConsL, hml⟩
  have hcanU : mpolyIsCanonical U := by
    rcases sep_iff.mp (by framecalc using hml :
        (WithDom (FmpzMpolyAtCap stl uPtr U alUL) dUL ⋆ _) ml)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  have hcanV : mpolyIsCanonical V := by
    rcases sep_iff.mp (by framecalc using hml :
        (WithDom (FmpzMpolyAtCap stl vPtr V alVL) dVL ⋆ _) ml)
      with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
  obtain ⟨cV, eV, hsV, cTailV, eTailV, hlenEV, hu32V, _, hlenV, halV, hltV,
      hetV, _, hdenV, _, hflV⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hv => hv.2)
      (by framecalc using hml : (WithDom (FmpzMpolyAtCap stl vPtr V alVL) dVL ⋆ _) ml))
  have hVLenNat : (BitVec.ofNat 64 V.terms.length).toNat = V.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldLenV : loadVal ml i64 (vPtr + 16#64) =
      some (BitVec.ofNat 64 V.terms.length) :=
    loadVal_cell64 (by framecalc using hflV)
  refine ⟨BitVec.ofNat 64 V.terms.length, hldLenV, ?_⟩
  fbranch hvPos hvZero
  · have hVne : V.terms ≠ [] := by intro h; rw [h] at hvPos; simp at hvPos
    have hVlcPos := hVlc hVne
    rcases hVHead : V.terms with _ | ⟨v0, vRest⟩
    · exact absurd hVHead hVne
    rcases hUHead : U.terms with _ | ⟨u0, uRest⟩
    · exact absurd hUHead hUne
    -- Check `if (v->length == 1ULL && v->exps[0ULL] == 0u)`
    refine wp_join0 (fun ml1 => ml1 = ml)
      (fun _ ml1 hml1Eq => ?_) (fun Jc1 hJc1 => ?_)
    · rcases hml1Eq.symm with rfl; wp_unfold
      -- Swap if u->exps[0] < v->exps[0]
      obtain ⟨_, eU, _, _, eTailU, hlenEU, hu32U, _, _, halU, _, _, _, _, _, hflU⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hu => hu.2)
          (by framecalc using hml : (WithDom (FmpzMpolyAtCap stl uPtr U alUL) dUL ⋆ _) ml))
      have hldEU : loadVal ml i64 (uPtr + 8#64) = some eU :=
        loadVal_cell64 (by framecalc using hflU)
      have hldEV : loadVal ml i64 (vPtr + 8#64) = some eV :=
        loadVal_cell64 (by framecalc using hflV)
      have hu0E :=
        mpolyUnivar_exp_singleton hcanU hUnv (by rw [hUHead]; exact List.mem_cons_self ..)
      have hv0E :=
        mpolyUnivar_exp_singleton hcanV hVnv (by rw [hVHead]; exact List.mem_cons_self ..)
      have hldUexp0 :
        loadVal ml i32 (eU + 0#64 * 4#64) = some (BitVec.ofNat 32 (u0.exp.getD 0 0)) :=
        array32_load_univar0 hUHead hu0E (by framecalc using hflU)
      have hldVexp0 :
        loadVal ml i32 (eV + 0#64 * 4#64) = some (BitVec.ofNat 32 (v0.exp.getD 0 0)) :=
        array32_load_univar0 hVHead hv0E (by framecalc using hflV)
      have hu0DegLt : u0.exp.getD 0 0 < 2 ^ 32 := by
        have h := hu32U u0 (by rw [hUHead]; exact List.mem_cons_self ..)
        rw [hu0E] at h; exact h _ (List.mem_cons_self ..)
      have hv0DegLt : v0.exp.getD 0 0 < 2 ^ 32 := by
        have h := hu32V v0 (by rw [hVHead]; exact List.mem_cons_self ..)
        rw [hv0E] at h; exact h _ (List.mem_cons_self ..)
      fjoin_vars (inv := fun u' v' mlS =>
        mlS = ml ∧
        ∃ (Us Vs : FmpzMpoly) (alUs alVs : Nat) (dUs dVs : BitVec 64 → Prop),
          Us.nvars = 1 ∧ Vs.nvars = 1 ∧ Vs.terms ≠ [] ∧
          (match Vs.terms with | t :: _ => 0 < t.coeff | [] => False) ∧
          mpolyUnivarDegMeas Vs ≤ meas ∧
          ar.clearRetired.Conserves arl (fun _ => False)
            (fun k => dSh k ∨ dPL k ∨ dVs k ∨ dUs k) ∧
          (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
           WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
           WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
           WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
           WithDom (FmpzMpolyAtCap stl u' Us alUs) dUs ⋆
           WithDom (FmpzMpolyAtCap stl v' Vs alVs) dVs ⋆
           WithDom (FmpzMpolySlotCapNv prod 1 alPL) dPL ⋆
           array (t := i32) shExp [w0L] ⋆ array (t := i32) (shExp + 4#64) [w1] ⋆ R) mlS)
      · rintro ⟨hmlEq, Us, Vs, alUs, alVs, dUs, dVs, hUsnv, hVsnv, hVsne,
          hVslc, hVsMeasLe, hConsS, hmlS⟩
        rcases hmlEq.symm with rfl
        exact gcd_inner_loop_wp hPrim hMulOom hMulTerm hSubCap hdSh4 hwfL hExtL hwfArL hExtArL hUsnv
          hVsnv hVsne hVslc hVsMeasLe hConsS hmlS hBrk hBack hFailGcd
      · -- Evaluate `if (u->exps[0] < v->exps[0]) swap(u, v)`
        refine ⟨eU, hldEU, BitVec.ofNat 32 (u0.exp.getD 0 0), hldUexp0,
          eV, hldEV, BitVec.ofNat 32 (v0.exp.getD 0 0), hldVexp0, ?_⟩
        fbranch hltDeg hgeDeg
        · have hltNat : u0.exp.getD 0 0 < v0.exp.getD 0 0 := by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hu0DegLt, Nat.mod_eq_of_lt hv0DegLt] at hltDeg
            exact hltDeg
          exact hJ vPtr uPtr ml ⟨rfl, V, U, alVL, alUL, dVL, dUL,
            hVnv, hUnv, hUne, hUlc,
            by rw [← hMeas]; unfold mpolyUnivarDegMeas; rw [hUHead, hVHead]; dsimp only; omega,
            arena_conserves_iff (fun _ => or_reord4_swap34 _ _ _ _) hConsL, by framecalc using hml⟩
        · exact hJ uPtr vPtr ml ⟨rfl, U, V, alUL, alVL, dUL, dVL,
            hUnv, hVnv, hVne, hVlcPos, by rw [← hMeas]; exact Nat.le_refl _, hConsL, hml⟩
    · -- Evaluate `if (v->length == 1ULL && v->exps[0ULL] == 0u)`
      refine ⟨BitVec.ofNat 64 V.terms.length, hldLenV, ?_⟩
      fbranch hv1 hvNe1
      · have hldEV : loadVal ml i64 (vPtr + 8#64) = some eV :=
          loadVal_cell64 (by framecalc using hflV)
        have hv0E := mpolyUnivar_exp_singleton hcanV hVnv
          (by rw [hVHead]; exact List.mem_cons_self ..)
        have hldVexp0 :
          loadVal ml i32 (eV + 0#64 * 4#64) = some (BitVec.ofNat 32 (v0.exp.getD 0 0)) :=
          array32_load_univar0 hVHead hv0E (by framecalc using hflV)
        refine ⟨eV, hldEV, BitVec.ofNat 32 (v0.exp.getD 0 0), hldVexp0, ?_⟩
        fbranch he0 heNz
        · -- Call fmpz_mpoly_one(arena, u) then break!
          have hUSlot :=
            sep_mono (P' := WithDom (FmpzMpolySlotCapNv uPtr 1 alUL) dUL)
              (fun _ hw => ⟨by
                have h := fmpzMpolyAtCap_to_slotCapNv hw.1
                rwa [hUnv] at h, hw.2⟩)
              (by framecalc using hml : (WithDom (FmpzMpolyAtCap stl uPtr U alUL) dUL ⋆ _) ml)
          refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
          refine ⟨stl, arl, 1, alUL, dUL, _, hwfL, hwfArL,
            by framecalc using hUSlot, ?_⟩
          dsimp only; intro rcO arO alUO dUO mO _ hwfArO hExtLO hConsLO _
          have hExt0O := ArenaState.Extends.trans hExtArL hExtLO
          have hConsO : ar.clearRetired.Conserves arO (fun _ => False)
              (fun k => dSh k ∨ dPL k ∨ dVL k ∨ dUO k) :=
            arena_conserves_iff (fun _ => (or_reord4_4 _ _ _ _).symm)
              (arena_conserves_update_left hExtArL hExtLO hwfArO
                (arena_conserves_iff (fun _ => or_reord4_4 _ _ _ _) hConsL) hConsLO)
          refine ⟨fun h1 hmO => ?_, fun h0 hmO => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            have hVSl :=
              sep_mono (P' := WithDom (FmpzMpolySlotCapNv vPtr 1 alVL) dVL)
                (fun _ hw => ⟨by
                  have h := fmpzMpolyAtCap_to_slotCapNv hw.1
                  rwa [hVnv] at h, hw.2⟩)
                (by framecalc using hmO : (WithDom (FmpzMpolyAtCap stl vPtr V alVL) dVL ⋆ _) mO)
            exact hBrk (uPtr, vPtr, ()) mO ⟨vPtr, stl, arO, mpolyOne 1, alUO, alVL, alPL,
              dUO, dVL, dPL, w0L, hwfL, hExtL, hwfArO, hExt0O, rfl,
              by simp [mpolyOne], by simp [mpolyOne], hConsO,
              by framecalc using hVSl⟩
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            exact hFailGcd stl arO dUO dVL dPL _ _ _ w0L mO
              hwfL hExtL hwfArO hExt0O hConsO (by framecalc using hmO)
        · exact hJc1 ml rfl
      · exact hJc1 ml rfl
  · -- v->length == 0 -> break!
    have hVSl :=
      sep_mono (P' := WithDom (FmpzMpolySlotCapNv vPtr 1 alVL) dVL)
        (fun _ hw => ⟨by
          have h := fmpzMpolyAtCap_to_slotCapNv hw.1
          rwa [hVnv] at h, hw.2⟩)
        (by framecalc using hml : (WithDom (FmpzMpolyAtCap stl vPtr V alVL) dVL ⋆ _) ml)
    exact hBrk (uPtr, vPtr, ()) ml ⟨vPtr, stl, arl, U, alUL, alVL, alPL,
      dUL, dVL, dPL, w0L, hwfL, hExtL, hwfArL, hExtArL, hUnv, hUne, hUlc,
      hConsL, by framecalc using hVSl⟩

set_option maxHeartbeats 1200000 in
/-- `fmpz_mpoly_gcd_univar(ctx, g, a, b) -> {0, 1}`: univariate primitive PRS GCD candidate. -/
theorem fmpz_mpoly_gcd_univar_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hPrim : Γ.Has "fmpz_mpoly_primitive_part_inplace" fmpzMpolyPrimitivePartInplaceSpec)
    (hOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec) :
    ∀ xs m Q X, fmpzMpolyGcdUnivarSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_gcd_univar.body xs m Q X := by
  rintro ⟨ctx, gPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocG, allocA, allocB, dG, dA, dB, R, hwfSt, hwfAr, hm, hQ⟩
  have hUnpCtx := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨cA, eA, hsA, cTailA, eTailA, _, _, hnvALt, hlenA, halA, hltA, _, _, _, _, hflA⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hUnpCtx : (WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ _) m))
  obtain ⟨cB, eB, hsB, cTailB, eTailB, _, _, hnvBLt, hlenB, halB, hltB, _, _, _, _, hflB⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2)
      (by framecalc using hUnpCtx : (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ _) m))
  have hldNvA : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) :=
    loadVal_cell64 (by framecalc using hflA)
  have hldLenA : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) :=
    loadVal_cell64 (by framecalc using hflA)
  have hldNvB : loadVal m i64 (bPtr + 32#64) = some (BitVec.ofNat 64 B.nvars) :=
    loadVal_cell64 (by framecalc using hflB)
  have hldLenB : loadVal m i64 (bPtr + 16#64) = some (BitVec.ofNat 64 B.terms.length) :=
    loadVal_cell64 (by framecalc using hflB)
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hnvBNat : (BitVec.ofNat 64 B.nvars).toNat = B.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvBLt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
    loadVal_cell64 (by framecalc using hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool :=
    loadVal_cell64 (by framecalc using hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_gcd_univar, fmpz_mpoly_gcd_univar_body]
  wp_unfold
  have hRet0 : Q (0#64, ()) m :=
    (hQ 0#64 st ar allocG dG m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
      hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dG)).2 rfl hm
  refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
  fbranch hAnvNe hAnvEq
  · exact hRet0
  · refine ⟨BitVec.ofNat 64 B.nvars, hldNvB, ?_⟩
    fbranch hBnvNe hBnvEq
    · exact hRet0
    · refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
      fbranch hA0 hAnz
      · exact hRet0
      · refine ⟨BitVec.ofNat 64 B.terms.length, hldLenB, ?_⟩
        fbranch hB0 hBnz
        · exact hRet0
        · have hAnv1 : A.nvars = 1 := by
            have := congrArg BitVec.toNat hAnvEq; rw [hnvANat] at this; exact this
          have hBnv1 : B.nvars = 1 := by
            have := congrArg BitVec.toNat hBnvEq; rw [hnvBNat] at this; exact this
          have hANe : A.terms ≠ [] := fun h => hAnz (by rw [h]; rfl)
          have hBNe : B.terms ≠ [] := fun h => hBnz (by rw [h]; rfl)
          have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
            loadVal_cell64 (by unfold FlintArenaAt at hUnpCtx; framecalc using hUnpCtx)
          have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
            (by framecalc using hUnpCtx : (FlintArenaAt arena ar ⋆ _) m)
          refine ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 ar.top, hldTop,
            BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
          -- 1) alloc u
          refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
          refine fmpzMpolyAllocTempSpec_opt (ArenaState.Wf.clearRetired hwfAr)
            (by framecalc using hmFrm)
            fun u0 ar1 dU alU m1 hwf1 hExt01 hCons1 hm1O => ?_
          have hldLenB1 : loadVal m1 i64 (bPtr + 16#64) = some (BitVec.ofNat 64 B.terms.length) :=
            by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfl⟩ :=
              fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2)
                (by framecalc using hm1O : (WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ _) m1))
            exact loadVal_cell64 (by framecalc using hfl)
          refine ⟨BitVec.ofNat 64 B.terms.length, hldLenB1, ?_⟩
          -- 2) alloc v
          refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
          refine fmpzMpolyAllocTempSpec_opt hwf1 (by framecalc using hm1O)
            fun v0 ar2 dV alV m2 hwf2 hExt12 hCons12 hm2O => ?_
          have hExt02 := ArenaState.Extends.trans hExt01 hExt12
          have hCons2 := arena_conserves_add_temp hExt01 hExt12 hwf2 hCons1 hCons12
          -- 3) alloc prod
          refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
          refine fmpzMpolyAllocTempSpec_opt hwf2 (by framecalc using hm2O)
            fun prod ar3 dProd alProd m3 hwf3 hExt23 hCons23 hm3O => ?_
          have hExt03 := ArenaState.Extends.trans hExt02 hExt23
          have hCons3 := arena_conserves_add_temp hExt02 hExt23 hwf3 hCons2 hCons23
          -- 4) alloc shift_exp (8 bytes)
          refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
          refine fmpzPolyArenaAllocSpec_u32x2_opt hwf3 (by framecalc using hm3O)
            fun shExp ar4 dSh w0 w1 m4 hwf4 hExt34 hCons34 hdShEq hm4O => ?_
          have hExt04 := ArenaState.Extends.trans hExt03 hExt34
          have hCons4 := arena_conserves_add_temp hExt03 hExt34 hwf4 hCons3 hCons34
          refine wp_join0_same (u0 = 0#64 ∨ v0 = 0#64 ∨ prod = 0#64 ∨ shExp = 0#64)
            (fun _ _ => ?_) (fun Joom hJoom => ?_)
          · wp_unfold
            have h1 := optDom_sep_to_memDom (by framecalc using hm4O : (OptDom shExp _ dSh ⋆ _) m4)
            have h2 := optDom_sep_to_memDom (by framecalc using h1 : (OptDom prod _ dProd ⋆ _) m4)
            have h3 := optDom_sep_to_memDom (by framecalc using h2 : (OptDom v0 _ dV ⋆ _) m4)
            have h4 := optDom_sep_to_memDom (by framecalc using h3 : (OptDom u0 _ dU ⋆ _) m4)
            have hmA := memDom_merge (by framecalc using h4 : (MemDom dV ⋆ MemDom dU ⋆ _) m4)
            have hmB := memDom_merge (by framecalc using hmA :
              (MemDom dProd ⋆ MemDom (fun k => dV k ∨ dU k) ⋆ _) m4)
            have hmC := memDom_merge (by framecalc using hmB :
              (MemDom dSh ⋆ MemDom (fun k => dProd k ∨ dV k ∨ dU k) ⋆ _) m4)
            have hcov : ∀ k, ((dSh k ∨ dProd k ∨ dV k ∨ dU k) ∨ ar4.retired k) ↔
                inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar4.top - ar.top) k := by
              intro k; have hc := hCons4 k
              dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
              simp only [false_or] at hc ⊢; exact hc
            obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
              (arF := ar4) (m := m4) hwf4 hExt04.1 hExt04.2.1 hExt04.2.2.1 hcov
              (by framecalc using hmC)
            have hCtx' :=
              mpolyCtxPtrs_pack (m := storeMem m4 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
              (by framecalc using hmRel)
            exact ⟨hstTop, (hQ 0#64 st ar allocG dG _ (Or.inl rfl) hwfSt
              (PoolState.Extends.refl st) hwfAr (ArenaState.Extends.refl ar)
              (ArenaState.Conserves.refl ar dG)).2 rfl (by framecalc using hCtx')⟩
          · fbranch hu0Z hu0Nz
            · exact hJoom (Or.inl hu0Z)
            · fbranch hv0Z hv0Nz
              · exact hJoom (Or.inr (Or.inl hv0Z))
              · fbranch hprZ hprNz
                · exact hJoom (Or.inr (Or.inr (Or.inl hprZ)))
                · fbranch hshZ hshNz
                  · exact hJoom (Or.inr (Or.inr (Or.inr hshZ)))
                  · have hdSh4 : dSh = inRange shExp 8 := hdShEq hshNz
                    have hU4 :=
                      optDom_unwrap hu0Nz (by framecalc using hm4O : (OptDom u0 _ dU ⋆ _) m4)
                    have hV4 :=
                      optDom_unwrap hv0Nz (by framecalc using hU4 : (OptDom v0 _ dV ⋆ _) m4)
                    have hP4 :=
                      optDom_unwrap hprNz (by framecalc using hV4 : (OptDom prod _ dProd ⋆ _) m4)
                    have hS4 :=
                      optDom_unwrap hshNz (by framecalc using hP4 : (OptDom shExp _ dSh ⋆ _) m4)
                    have hShArr : (array (t := i32) shExp [w0] ⋆ array (t :=
                      i32) (shExp + 4#64) [w1] ⋆
                        WithDom (FmpzMpolySlotCapNv prod 1 alProd) dProd ⋆
                        WithDom (FmpzMpolySlotCapNv v0 1 alV) dV ⋆
                        WithDom (FmpzMpolySlotCapNv u0 1 alU) dU ⋆
                        FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆
                        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                        WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
                        WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆
                        WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ R) m4 := by
                      have h0 := sep_mono (P' := array (t := i32) shExp [w0] ⋆
                          array (t := i32) (shExp + 4#64) [w1]) (fun _ hw => hw.1) hS4
                      framecalc using h0
                    have hFailGcd : ∀ (stl : PoolState) (arl : ArenaState)
                        (dUL dVL dProdL : BitVec 64 → Prop) (PUL PVL PProdL : Mem 64 → Prop)
                        (w0L : BitVec 32) (ml : Mem 64),
                        stl.Wf → st.Extends stl → arl.Wf → ar.clearRetired.Extends arl →
                        ar.clearRetired.Conserves arl (fun _ => False)
                          (fun k => dSh k ∨ dProdL k ∨ dVL k ∨ dUL k) →
                        (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
                         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                         WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
                         WithDom (FmpzMpolyAtCap stl aPtr A allocA) dA ⋆
                         WithDom (FmpzMpolyAtCap stl bPtr B allocB) dB ⋆
                         WithDom PUL dUL ⋆ WithDom PVL dVL ⋆ WithDom PProdL dProdL ⋆
                         array (t := i32) shExp [w0L] ⋆ array (t :=
                               i32) (shExp + 4#64) [w1] ⋆ R) ml →
                        storeOk ml i64 (arena + 8#64) ∧
                        Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
                      fun stl arl dUL dVL dProdL _ _ _ w0L ml h1 h2 h3 h4 h5 h6 =>
                        gcd_fail_loop hdSh4 h3 h4 h5 h6
                          ((hQ 0#64 stl ar allocG dG _ (Or.inl rfl) h1 h2 hwfAr
                            (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dG)).2 rfl)
                    -- Init: set(u, a), set(v, b), prim(u), prim(v)
                    refine wp_join0 (fun mInitF =>
                        ∃ (stF : PoolState) (arF' : ArenaState) (dUF dVF : BitVec 64 → Prop)
                          (PUF PVF : Mem 64 → Prop),
                          stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
                          ar.clearRetired.Conserves arF' (fun _ => False)
                            (fun k => dSh k ∨ dProd k ∨ dVF k ∨ dUF k) ∧
                          (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
                           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                           WithDom (FmpzMpolySlotCap gPtr allocG) dG ⋆
                           WithDom (FmpzMpolyAtCap stF aPtr A allocA) dA ⋆
                           WithDom (FmpzMpolyAtCap stF bPtr B allocB) dB ⋆
                           WithDom PUF dUF ⋆ WithDom PVF dVF ⋆
                           WithDom (FmpzMpolySlotCapNv prod 1 alProd) dProd ⋆
                           array (t := i32) shExp [w0] ⋆ array (t :=
                                 i32) (shExp + 4#64) [w1] ⋆ R) mInitF)
                      (fun _ mInitF ⟨stF, arF', dUF, dVF, PUF, PVF, hwfF', hExtF', hwfArF',
                          hExtArF', hConsF', hmF⟩ => by
                        simp only [Blocks.get]; wp_unfold
                        exact hFailGcd stF arF' dUF dVF dProd PUF PVF _ w0 mInitF
                          hwfF' hExtF' hwfArF' hExtArF' hConsF' hmF)
                      (fun JinitF hJinitF => ?_)
                    have hNeUA : u0 ≠ aPtr :=
                      fmpzMpolySlotCapNv_atCap_ne (m := m4) (by framecalc using hShArr)
                    have hSetUPre :=
                      fmpzMpolyUnaryCapPre_disj hNeUA
                        (by framecalc using hShArr : (WithDom (FmpzMpolySlotCapNv u0 1 alU) dU ⋆
                              WithDom (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ _) m4)
                    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                    refine ⟨st, ar4, A, 1, alU, allocA, dU, dA, _, hwfSt, hwf4,
                      by framecalc using hSetUPre, ?_⟩
                    dsimp only; intro rc1 ar5 alU5 dU5 m5 _ hwf5 hExt45 hCons45 _
                    have hExt05 := ArenaState.Extends.trans hExt04 hExt45
                    have hCons5 : ar.clearRetired.Conserves ar5 (fun _ => False)
                        (fun k => dSh k ∨ dProd k ∨ dV k ∨ dU5 k) :=
                      arena_conserves_iff (fun _ => (or_reord4_4 _ _ _ _).symm)
                        (arena_conserves_update_left hExt04 hExt45 hwf5
                          (arena_conserves_iff (fun _ => or_reord4_4 _ _ _ _) hCons4) hCons45)
                    refine ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩
                    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                      unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm5
                      simp only [hNeUA, ↓reduceIte] at hm5
                      have hNeVB : v0 ≠ bPtr :=
                        fmpzMpolySlotCapNv_atCap_ne (m := m5) (by framecalc using hm5)
                      have hSetVPre :=
                        fmpzMpolyUnaryCapPre_disj hNeVB
                          (by framecalc using hm5 : (WithDom (FmpzMpolySlotCapNv v0 1 alV) dV ⋆
                                WithDom (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ _) m5)
                      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                      refine ⟨st, ar5, B, 1, alV, allocB, dV, dB, _, hwfSt, hwf5,
                        by framecalc using hSetVPre, ?_⟩
                      dsimp only; intro rc2 ar6 alV6 dV6 m6 _ hwf6 hExt56 hCons56 _
                      have hExt06 := ArenaState.Extends.trans hExt05 hExt56
                      have hCons6 : ar.clearRetired.Conserves ar6 (fun _ => False)
                          (fun k => dSh k ∨ dProd k ∨ dV6 k ∨ dU5 k) :=
                        arena_conserves_iff (fun _ => (or_reord4_3 _ _ _ _).symm)
                          (arena_conserves_update_left hExt05 hExt56 hwf6
                            (arena_conserves_iff (fun _ => or_reord4_3 _ _ _ _) hCons5) hCons56)
                      refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
                      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm6
                        simp only [hNeVB, ↓reduceIte] at hm6
                        -- prim(u0)
                        refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
                        refine ⟨st, A, alU5, dU5, _, hwfSt, by framecalc using hm6, ?_⟩
                        dsimp only; intro rc3 st7 m7 _ hwf7 hExt07
                        refine ⟨fun h1 U0 hU0nv _ hU0pos _ hm7 => ?_, fun h0 hm7 => ?_⟩
                        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                          obtain ⟨hU0ne, hU0lc⟩ := hU0pos hANe
                          have hU0nv1 : U0.nvars = 1 := hU0nv.trans hAnv1
                          have hV7 := sep_mono (P' := WithDom (FmpzMpolyAtCap st7 v0 B alV6) dV6)
                            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt07 hw.1, hw.2⟩)
                            (by framecalc using hm7 : (WithDom (FmpzMpolyAtCap st v0 B alV6) dV6 ⋆
                                  _) m7)
                          have hA7 := sep_mono (P' := WithDom (FmpzMpolyAtCap st7 aPtr A allocA) dA)
                            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt07 hw.1, hw.2⟩)
                            (by framecalc using hV7 : (WithDom
                                  (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ _) m7)
                          have hB7 := sep_mono (P' := WithDom (FmpzMpolyAtCap st7 bPtr B allocB) dB)
                            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt07 hw.1, hw.2⟩)
                            (by framecalc using hA7 : (WithDom
                                  (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ _) m7)
                          -- prim(v0)
                          refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
                          refine ⟨st7, B, alV6, dV6, _, hwf7, by framecalc using hB7, ?_⟩
                          dsimp only; intro rc4 st8 m8 _ hwf8 hExt78
                          have hExt08 := PoolState.Extends.trans hExt07 hExt78
                          refine ⟨fun h1 V0 hV0nv _ hV0pos _ hm8 => ?_, fun h0 hm8 => ?_⟩
                          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                            obtain ⟨hV0ne, hV0lc⟩ := hV0pos hBNe
                            have hV0nv1 : V0.nvars = 1 := hV0nv.trans hBnv1
                            have hU8 := sep_mono (P' := WithDom (FmpzMpolyAtCap st8 u0 U0 alU5) dU5)
                              (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt78 hw.1, hw.2⟩)
                              (by framecalc using hm8 : (WithDom
                                    (FmpzMpolyAtCap st7 u0 U0 alU5) dU5 ⋆ _) m8)
                            have hA8 :=
                              sep_mono (P' := WithDom (FmpzMpolyAtCap st8 aPtr A allocA) dA)
                              (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt78 hw.1, hw.2⟩)
                              (by framecalc using hU8 : (WithDom
                                    (FmpzMpolyAtCap st7 aPtr A allocA) dA ⋆ _) m8)
                            have hB8 :=
                              sep_mono (P' := WithDom (FmpzMpolyAtCap st8 bPtr B allocB) dB)
                              (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt78 hw.1, hw.2⟩)
                              (by framecalc using hA8 : (WithDom
                                    (FmpzMpolyAtCap st7 bPtr B allocB) dB ⋆ _) m8)
                            refine wp_loop_break_group
                              (gcdBrkPost ctx pool arena gPtr aPtr bPtr prod shExp st ar A B
                                allocG allocA allocB dG dA dB dSh w1 R)
                              (gcdOuterInv ctx pool arena gPtr aPtr bPtr prod shExp st ar A B
                                allocG allocA allocB dG dA dB dSh w1 R)
                              (fun Bcont ⟨uPtr, vPtr, ⟨⟩⟩ mOut hBrk => ?_)
                              (fun Bcont Lcont meas ⟨uPtr, vPtr, ⟨⟩⟩ ml hBrk hBack hInv => ?_)
                              (fun Bcont Lcont _ hL => ?_)
                            · simp only [Blocks.get]
                              exact gcd_writeback_wp hSet hwfAr hdSh4 hBrk hQ
                            · simp only [Blocks.get]
                              exact gcd_outer_body_wp hPrim hOne hMulOom hMulTerm hSubCap hdSh4
                                hInv hBrk hBack hFailGcd
                            · -- Outer loop entry
                              wp_unfold
                              exact hL (mpolyUnivarDegMeas V0) (u0, v0, ()) m8
                                ⟨st8, ar6, U0, V0, alU5, alV6, alProd, dU5, dV6, dProd, w0,
                                 rfl, hwf8, hExt08, hwf6, hExt06, hU0nv1, hV0nv1, hU0ne, hU0lc,
                                 fun _ => hV0lc, hCons6, by framecalc using hB8⟩
                          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                            have hU8 := sep_mono (P' := WithDom (FmpzMpolyAtCap st8 u0 U0 alU5) dU5)
                              (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt78 hw.1, hw.2⟩)
                              (by framecalc using hm8 : (WithDom
                                    (FmpzMpolyAtCap st7 u0 U0 alU5) dU5 ⋆ _) m8)
                            have hA8 :=
                              sep_mono (P' := WithDom (FmpzMpolyAtCap st8 aPtr A allocA) dA)
                              (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt78 hw.1, hw.2⟩)
                              (by framecalc using hU8 : (WithDom
                                    (FmpzMpolyAtCap st7 aPtr A allocA) dA ⋆ _) m8)
                            have hB8 :=
                              sep_mono (P' := WithDom (FmpzMpolyAtCap st8 bPtr B allocB) dB)
                              (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt78 hw.1, hw.2⟩)
                              (by framecalc using hA8 : (WithDom
                                    (FmpzMpolyAtCap st7 bPtr B allocB) dB ⋆ _) m8)
                            exact hJinitF m8 ⟨st8, ar6, dU5, dV6, _, _, hwf8, hExt08, hwf6, hExt06,
                              hCons6, by framecalc using hB8⟩
                        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                          have hV7 := sep_mono (P' := WithDom (FmpzMpolyAtCap st7 v0 B alV6) dV6)
                            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt07 hw.1, hw.2⟩)
                            (by framecalc using hm7 : (WithDom (FmpzMpolyAtCap st v0 B alV6) dV6 ⋆
                                  _) m7)
                          have hA7 := sep_mono (P' := WithDom (FmpzMpolyAtCap st7 aPtr A allocA) dA)
                            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt07 hw.1, hw.2⟩)
                            (by framecalc using hV7 : (WithDom
                                  (FmpzMpolyAtCap st aPtr A allocA) dA ⋆ _) m7)
                          have hB7 := sep_mono (P' := WithDom (FmpzMpolyAtCap st7 bPtr B allocB) dB)
                            (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt07 hw.1, hw.2⟩)
                            (by framecalc using hA7 : (WithDom
                                  (FmpzMpolyAtCap st bPtr B allocB) dB ⋆ _) m7)
                          exact hJinitF m7 ⟨st7, ar6, dU5, dV6, _, _, hwf7, hExt07, hwf6, hExt06,
                            hCons6, by framecalc using hB7⟩
                      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                        unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm6
                        simp only [hNeVB, ↓reduceIte] at hm6
                        exact hJinitF m6 ⟨st, ar6, dU5, dV6, _, _, hwfSt, PoolState.Extends.refl st,
                          hwf6, hExt06, hCons6, by framecalc using hm6⟩
                    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                      unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm5
                      simp only [hNeUA, ↓reduceIte] at hm5
                      exact hJinitF m5 ⟨st, ar5, dU5, dV, _, _, hwfSt, PoolState.Extends.refl st,
                        hwf5, hExt05, hCons5, by framecalc using hm5⟩

end

end LeanQbe.T.Examples.Flint.Proofs
