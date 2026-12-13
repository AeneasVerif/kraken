/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CalciumModule
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarDepsBridge
public import LeanQbe.T.Examples.Flint.Proofs.QqbarModule
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeAcb
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeFmpqPoly
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpoly
public import LeanQbe.T.Examples.Flint.Proofs.RealTrans
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeCore
import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeQqbar
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatDet
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatCharpoly
import LeanQbe.T.Examples.Flint.Proofs.QqbarEqual
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Examples.Flint.Proofs.ArfOom
import LeanQbe.T.Examples.Flint.Proofs.ArbModule
import LeanQbe.T.Examples.Flint.Proofs.AcbModule
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyModule
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyModule
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatModule
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsModule
import LeanQbe.T.Examples.Flint.Proofs.CaModule
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for FLINT 3 / Calcium (`488` Fns)
(`Flint/Proofs/CalciumUnit.lean`)

Discharges ALL `91` rows of `CaDeps.caDepsSpecs` directly against the verified lower FLINT 3 /
Arb / Acb / Poly / Mat / Mpoly / Qqbar / QqbarRoots modules, closing `flintCaSegCert_closed` into:
* `flintCalciumMod_ok : ModuleOk flintCalciumModEnv flintCalciumModule` (`488` functions:
  `40` `BigNum` + `30` `Mag` + `32` `Arf` + `44` `Arb` + `32` `Acb` + `36` `FmpzPoly` +
  `22` `FmpqPoly` + `12` `FmpqMat` + `43` `FmpzMpoly` + `75` `Qqbar` + `15` `QqbarRoots` +
  `107` `Ca`; `0` externs, `0` exits, strictly acyclic, `<= std3`, `0` `sorry`).
* `flintCalciumUnit : QbeUnit` and `@[interp_realization] flintCalciumInterpReal`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Src.CaPoly
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Src.CalciumModule
open LeanQbe.T.Examples.Flint.Spec

@[expose] public section

/-! ## 1. Extended `SpecEntry` Tables for All `488` Functions -/

/-- `14`-row `brCore` table extending `fmpqMatBrCoreOomSpecs` with `Reads`-mode
`br_{add,sub,mul,div}`. -/
def calciumBrCoreSpecs : List SpecEntry :=
  [ ⟨"br_normalize", [i64, i64, i64, i64], [i64], brNormalizeSpec.or brNormalizeOomSpec, false⟩
  , ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64Spec.or brFromI64OomSpec, false⟩
  , ⟨"br_from_i64_pair", [i64, i64, i64, i64], [i64], brFromI64PairSpec, false⟩
  , ⟨"br_add", [i64, i64, i64, i64], [i64],
      (brAddSpec.or brAddOomAliasSpec).or CaDeps.brAddOomSpec, false⟩
  , ⟨"br_sub", [i64, i64, i64, i64], [i64],
      (brSubSpec.or brSubOomAliasSpec).or CaDeps.brSubOomSpec, false⟩
  , ⟨"br_mul", [i64, i64, i64, i64], [i64],
      (brMulSpec.or brMulOomAliasSpec).or CaDeps.brMulOomSpec, false⟩
  , ⟨"br_div", [i64, i64, i64, i64], [i64],
      (brDivSpec.or brDivOomAliasSpec).or CaDeps.brDivOomSpec, false⟩
  , ⟨"br_cmp", [i64, i64, i64], [i64], brCmpSpec, false⟩
  , ⟨"br_floor", [i64, i64], [i64], brFloorSpec, false⟩
  , ⟨"qd_add", [i64, i64, i64, i64], [i64], qdAddSpec, false⟩
  , ⟨"qd_sub", [i64, i64, i64, i64], [i64], qdSubSpec, false⟩
  , ⟨"qd_cmp", [i64, i64, i64], [i64], qdCmpSpec, false⟩
  , ⟨"qd_mul_rat", [i64, i64, i64, i64], [i64], qdMulRatSpec, false⟩
  , ⟨"qd_floor", [i64, i64], [i64], qdFloorSpec, false⟩ ]

/-- `40`-row closed `BigNum` spec table extending `qqbarRootsBigNumSpecs` for Calcium. -/
def calciumBigNumSpecs : List SpecEntry :=
  limbPrimSpecs ++ qqbarRootsBiCoreSpecs ++ calciumBrCoreSpecs

/-- `36`-row `fmpz_poly` spec table extending `flintFmpzPolyQqbarSpecs` on `set`, `equal`,
and `derivative`. -/
def calciumFmpzPolySpecs : List SpecEntry :=
  flintFmpzPolyQqbarSpecs.take 7 ++
  [ ⟨"fmpz_poly_set", [i64, i64, i64], [i64],
      fmpzPolySetFullSpec.or CaDeps.fmpzPolySetFromReadsSpec, false⟩
  , ⟨"fmpz_poly_is_zero", [i64], [i64], fmpzPolyIsZeroSpec, false⟩
  , ⟨"fmpz_poly_equal", [i64, i64, i64], [i64],
      fmpzPolyEqualSpec.or CaDeps.fmpzPolyEqualReadsSpec, false⟩ ] ++
  (flintFmpzPolyQqbarSpecs.drop 10).take 8 ++
  [ ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64],
      (fmpzPolyDerivativeSpec.or QqbarDeps.fmpzPolyDerivativeCapSpec).or
        CaDeps.fmpzPolyDerivCtxSpec, false⟩ ] ++
  flintFmpzPolyQqbarSpecs.drop 19

/-- `22`-row `fmpq_poly` spec table extending `flintFmpqPolyFullSpecs` with `Reads`-mode and
raw-input `make_monic` contracts for Calcium. -/
def calciumFmpqPolySpecs : List SpecEntry :=
  [ ⟨"fmpq_poly_arena_alloc", [i64, i64], [i64], fmpqPolyArenaAllocSpec, false⟩
  , ⟨"fmpq_poly_fit_length", [i64, i64, i64], [i64], fmpqPolyFitLengthSpec, false⟩
  , ⟨"fmpq_poly_pow_bi", [i64, i64, i64], [i64], fmpqPolyPowBiSpec, false⟩
  , ⟨"fmpq_poly_normalise", [i64], [], fmpqPolyNormaliseSpec, false⟩
  , ⟨"fmpq_poly_canonicalise", [i64, i64], [i64], fmpqPolyCanonicaliseFullSpec, false⟩
  , ⟨"fmpq_poly_zero", [i64], [], fmpqPolyZeroSpec, false⟩
  , ⟨"fmpq_poly_one", [i64, i64], [i64], fmpqPolyOneSpec, false⟩
  , ⟨"fmpq_poly_is_zero", [i64], [i64], fmpqPolyIsZeroSpec, false⟩
  , ⟨"fmpq_poly_equal", [i64, i64, i64], [i64],
      fmpqPolyEqualSpec.or CaDeps.fmpqPolyEqualReadsSpec, false⟩
  , ⟨"fmpq_poly_set", [i64, i64, i64], [i64],
      fmpqPolySetSpec.or fmpqPolySetCaFullSpec, false⟩
  , ⟨"fmpq_poly_neg", [i64, i64, i64], [i64],
      fmpqPolyNegSpec.or CaDeps.fmpqPolyNegSpec, false⟩
  , ⟨"fmpq_poly_make_monic", [i64, i64, i64], [i64],
      fmpqPolyMakeMonicSpec.or CaDeps.fmpqPolyMakeMonicRawSpec, false⟩
  , ⟨"fmpq_poly_add", [i64, i64, i64, i64], [i64],
      fmpqPolyAddFullSpec.or CaDeps.fmpqPolyAddSpec, false⟩
  , ⟨"fmpq_poly_sub", [i64, i64, i64, i64], [i64],
      fmpqPolySubFullSpec.or CaDeps.fmpqPolySubSpec, false⟩
  , ⟨"fmpq_poly_mul", [i64, i64, i64, i64], [i64],
      fmpqPolyMulFullSpec.or CaDeps.fmpqPolyMulSpec, false⟩
  , ⟨"fmpq_poly_divrem", [i64, i64, i64, i64, i64], [i64],
      fmpqPolyDivremCapSpec.or fmpqPolyDivremNullQCapReadsSpec, false⟩
  , ⟨"fmpq_poly_rem", [i64, i64, i64, i64], [i64],
      fmpqPolyRemCapSpec.or (fmpqPolyRemCapReadsSpec.or CaDeps.fmpqPolyRemSpec), false⟩
  , ⟨"fmpq_poly_alloc_temp", [i64, i64], [i64], fmpqPolyAllocTempSpec, false⟩
  , ⟨"fmpq_poly_gcd", [i64, i64, i64, i64], [i64], fmpqPolyGcdSpec, false⟩
  , ⟨"fmpq_poly_scale_frac", [i64, i64, i64, i64], [i64], fmpqPolyScaleFracSpec, false⟩
  , ⟨"fmpq_poly_xgcd", [i64, i64, i64, i64, i64, i64], [i64],
      fmpqPolyXgcdCapSpec.or fmpqPolyXgcdInvmodReadsSpec, false⟩
  , ⟨"fmpq_poly_invmod", [i64, i64, i64, i64], [i64],
      fmpqPolyInvmodCapSpec.or CaDeps.fmpqPolyInvmodSpec, false⟩ ]

/-- `12`-row `fmpq_mat` spec table extending `flintFmpqMatFullSpecs` with `CaPolyCtxPtrs`-preserving
`det` and `charpoly`. -/
def calciumFmpqMatSpecs : List SpecEntry :=
  flintFmpqMatFullSpecs.take 10 ++
  [ ⟨"fmpq_mat_det", [i64, i64, i64], [i64],
      fmpqMatDetSpec.or CaDeps.fmpqMatDetCtxSpec, false⟩
  , ⟨"fmpq_mat_charpoly", [i64, i64, i64], [i64],
      fmpqMatCharpolySpec.or CaDeps.fmpqMatCharpolyCtxSpec, false⟩ ]

/-- `75`-row `qqbar` spec table extending `flintQqbarModuleSpecs` with `qqbar_equal` (preserving
explicit enclosures) and exact `qqbar_root_of_unity`. -/
def calciumQqbarSpecs : List SpecEntry :=
  flintQqbarModuleSpecs.take 47 ++
  [ ⟨"qqbar_equal", [i64, i64, i64], [i64],
      qqbarEqualFullSpec.or CaDeps.qqbarEqualCtxSpec, false⟩
  , ⟨"qqbar_root_of_unity", [i64, i64, i64, i64], [i64],
      qqbarRootOfUnityFullSpec.or CaDeps.qqbarRootOfUnityCtxSpec, false⟩ ] ++
  flintQqbarModuleSpecs.drop 49

/-- Complete closed `488`-row specification table for `flintCalciumModule`. -/
def flintCalciumModSpecs : List SpecEntry :=
  calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
    flintAcbCaSpecs ++ calciumFmpzPolySpecs ++ calciumFmpqPolySpecs ++ calciumFmpqMatSpecs ++
    flintFmpzMpolyCaSpecs ++ calciumQqbarSpecs ++ flintQqbarRootsFullSpecs ++ flintCaFullSpecs

/-- Closed `488`-function specification environment for `flintCalciumModule`. -/
abbrev flintCalciumModEnv : Env := Env.ofTable flintCalciumModSpecs

end

/-! ## 2. Generic `Sat` / `TableImpl` Combinators -/

private theorem sat_cons_same_ca {Γ : Env} {e : SpecEntry} {xs ys : List SpecEntry}
    (htl : Γ.Sat xs → Γ.Sat ys) (h : Γ.Sat (e :: xs)) : Γ.Sat (e :: ys) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact h a (List.mem_cons_self ..)
  · exact htl (fun b hb => h b (List.mem_cons_of_mem _ hb)) a ha'

private theorem sat_cons_or_left_ca {Γ : Env} {nm : Sym} {as rs : List Ty} {S1 S2 : Spec as rs}
    {xs ys : List SpecEntry}
    (htl : Γ.Sat xs → Γ.Sat ys)
    (h : Γ.Sat (⟨nm, as, rs, S1.or S2, false⟩ :: xs)) :
    Γ.Sat (⟨nm, as, rs, S1, false⟩ :: ys) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact (Env.Sat.has_of_noExit_false h (List.mem_cons_self ..) rfl).of_le Spec.le_or_left
  · exact htl (fun b hb => h b (List.mem_cons_of_mem _ hb)) a ha'

private theorem has_at_ca {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hi : ts[i]? = some ⟨nm, as, rs, S, false⟩) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false h (List.mem_of_getElem? hi) rfl

private theorem has_or_right_ca {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S1 S2 : Spec as rs}
    (hi : ts[i]? = some ⟨nm, as, rs, S1.or S2, false⟩) : Γ.Has nm S2 :=
  (has_at_ca h i hi).of_le Spec.le_or_right

private theorem has_or_right2_ca {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S1 S2 S3 : Spec as rs}
    (hi : ts[i]? = some ⟨nm, as, rs, S1.or (S2.or S3), false⟩) : Γ.Has nm S3 :=
  ((has_at_ca h i hi).of_le Spec.le_or_right).of_le Spec.le_or_right

private theorem tableImpl_cons_same_ca {Γ : Env} {fn : Fn} {e : SpecEntry}
    {fns : List Fn} {tbl1 tbl2 : List SpecEntry}
    (htl : TableImpl Γ fns tbl1 → TableImpl Γ fns tbl2)
    (h : TableImpl Γ (fn :: fns) (e :: tbl1)) : TableImpl Γ (fn :: fns) (e :: tbl2) :=
  ⟨h.1, htl h.2⟩

private theorem tableImpl_cons_or_ca {Γ : Env} {fn : Fn} {nm : Sym}
    {S1 S2 : Spec fn.as fn.rs} {fns : List Fn} {tbl1 tbl2 : List SpecEntry}
    (h2 : ∀ xs m Q X, S2 xs m Q X → Func.wp Γ fn.body xs m Q X)
    (htl : TableImpl Γ fns tbl1 → TableImpl Γ fns tbl2)
    (h : TableImpl Γ (fn :: fns) (⟨nm, fn.as, fn.rs, S1, false⟩ :: tbl1)) :
    TableImpl Γ (fn :: fns) (⟨nm, fn.as, fn.rs, S1.or S2, false⟩ :: tbl2) :=
  ⟨⟨h.1.1, Spec.impl_or h.1.2 h2⟩, htl h.2⟩

/-! ## 3. Downward Monotonicity (`Sat` Projections) -/

private theorem sat_qrBigNum_of_caBigNum {Γ : Env} (h : Γ.Sat calciumBigNumSpecs) :
    Γ.Sat qqbarRootsBigNumSpecs := by
  have h12 := h.left
  have hBr := h.right
  have hBr' : Γ.Sat fmpqMatBrCoreOomSpecs := by
    revert hBr
    dsimp only [calciumBrCoreSpecs, fmpqMatBrCoreOomSpecs]
    repeat (first | exact id | refine sat_cons_same_ca ?_ | refine sat_cons_or_left_ca ?_)
  exact h12.append hBr'

private theorem sat_fmpzPolyQqbar_of_ca {Γ : Env} (h : Γ.Sat calciumFmpzPolySpecs) :
    Γ.Sat flintFmpzPolyQqbarSpecs := by
  revert h
  dsimp only [calciumFmpzPolySpecs, flintFmpzPolyQqbarSpecs, List.take, List.drop,
    List.cons_append, List.nil_append]
  repeat (first | exact id | refine sat_cons_same_ca ?_ | refine sat_cons_or_left_ca ?_)

private theorem sat_fmpqPolyFull_of_ca {Γ : Env} (h : Γ.Sat calciumFmpqPolySpecs) :
    Γ.Sat flintFmpqPolyFullSpecs := by
  revert h
  dsimp only [calciumFmpqPolySpecs, flintFmpqPolyFullSpecs]
  repeat (first | exact id | refine sat_cons_same_ca ?_ | refine sat_cons_or_left_ca ?_)

private theorem sat_fmpqMatFull_of_ca {Γ : Env} (h : Γ.Sat calciumFmpqMatSpecs) :
    Γ.Sat flintFmpqMatFullSpecs := by
  revert h
  dsimp only [calciumFmpqMatSpecs, flintFmpqMatFullSpecs, List.take, List.cons_append,
    List.nil_append]
  repeat (first | exact id | refine sat_cons_same_ca ?_ | refine sat_cons_or_left_ca ?_)

private theorem sat_qqbarModule_of_ca {Γ : Env} (h : Γ.Sat calciumQqbarSpecs) :
    Γ.Sat flintQqbarModuleSpecs := by
  revert h
  dsimp only [calciumQqbarSpecs, flintQqbarModuleSpecs, List.take, List.drop,
    List.cons_append, List.nil_append]
  repeat (first | exact id | refine sat_cons_same_ca ?_ | refine sat_cons_or_left_ca ?_)

/-! ## 4. Extended Segment Certificates -/

private theorem calciumBigNumSegCert :
    SegCert [] bigNumMod.fns calciumBigNumSpecs := by
  intro Γ hDeps hOwn
  have hQr := sat_qrBigNum_of_caBigNum hOwn
  have hBase := qqbarRootsBigNumSegCert Γ hDeps hQr
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat (sat_fmpqMat_of_qrBigNum hQr)
  have hAdd := has_bi_add_oom hBn
  have hSub := has_bi_sub_oom hBn
  have hMul := has_bi_mul_oom hBn
  have hNorm := has_br_normalize_oom hBn
  dsimp only [bigNumMod, calciumBigNumSpecs, qqbarRootsBigNumSpecs, limbPrimSpecs,
    qqbarRootsBiCoreSpecs, calciumBrCoreSpecs, fmpqMatBrCoreOomSpecs,
    biLimbPrims, biCore_fns, brCore_fns, List.cons_append, List.nil_append] at hBase ⊢
  revert hBase
  repeat (first
    | exact id
    | refine tableImpl_cons_same_ca ?_
    | refine tableImpl_cons_or_ca (br_add_ca_wp Γ hAdd hMul hNorm) ?_
    | refine tableImpl_cons_or_ca (br_sub_ca_wp Γ hSub hMul hNorm) ?_
    | refine tableImpl_cons_or_ca (br_mul_ca_wp Γ hMul hNorm) ?_
    | refine tableImpl_cons_or_ca (br_div_ca_wp Γ hMul hNorm) ?_)

private theorem calciumFmpzPolySegCert :
    SegCert fmpqMatBigNumOomSpecs flintFmpzPoly_fns calciumFmpzPolySpecs := by
  intro Γ hDeps hOwn
  have hZp := sat_fmpzPolyQqbar_of_ca hOwn
  have hBase := flintFmpzPolyQqbarSegCert Γ hDeps hZp
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hDeps
  have hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec := has_at_ca hZp 1 rfl
  have hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec :=
    (has_at_ca hZp 3 rfl).of_le Spec.le_or_right
  have hCmp := has_bi_cmp (sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hBn))
  have hFrom := has_bi_from_i64_oom hBn
  have hMul := has_bi_mul_oom hBn
  dsimp only [calciumFmpzPolySpecs, flintFmpzPolyQqbarSpecs, flintFmpzPoly_fns,
    List.take, List.drop, List.cons_append, List.nil_append] at hBase ⊢
  revert hBase
  repeat (first
    | exact id
    | refine tableImpl_cons_same_ca ?_
    | refine tableImpl_cons_or_ca (fmpz_poly_set_ca_wp Γ hFit) ?_
    | refine tableImpl_cons_or_ca (fmpz_poly_equal_ca_wp Γ hCmp) ?_
    | refine tableImpl_cons_or_ca (fmpz_poly_derivative_ca_wp Γ hFit hFrom hMul hNorm) ?_)

private theorem calciumFmpqPolySegCert :
    SegCert bigNumOomSpecs flintFmpqPoly_fns calciumFmpqPolySpecs := by
  intro Γ hDeps hOwn
  have hQp := sat_fmpqPolyFull_of_ca hOwn
  have hBase := flintFmpqPolySegCert Γ hDeps hQp
  have hBi := sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hDeps)
  have hCmp := has_bi_cmp hBi
  have hNeg := has_bi_neg_oom hDeps
  have hAdd := has_bi_add_oom hDeps
  have hSub := has_bi_sub_oom hDeps
  have hMul := has_bi_mul_oom hDeps
  have hDiv := has_bi_divmod_oom hDeps
  have hGcd := has_bi_gcd_oom hDeps
  have hAlloc : Γ.Has "fmpq_poly_arena_alloc" fmpqPolyArenaAllocSpec := has_at_ca hQp 0 rfl
  have hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec := has_at_ca hQp 1 rfl
  have hPow : Γ.Has "fmpq_poly_pow_bi" fmpqPolyPowBiSpec := has_at_ca hQp 2 rfl
  have hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseSpec :=
    (has_at_ca hQp 4 rfl).of_le Spec.le_or_left
  have hCanCap : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec :=
    (has_at_ca hQp 4 rfl).of_le Spec.le_or_right
  have hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec := has_at_ca hQp 5 rfl
  have hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec := has_at_ca hQp 6 rfl
  have hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec := has_at_ca hQp 9 rfl
  have hSetCa : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec := has_or_right_ca hOwn 9 rfl
  have hNegCa : Γ.Has "fmpq_poly_neg" CaDeps.fmpqPolyNegSpec := has_or_right_ca hOwn 10 rfl
  have hSubCap : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec :=
    (has_at_ca hQp 13 rfl).of_le Spec.le_or_right
  have hMulCap : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec :=
    (has_at_ca hQp 14 rfl).of_le Spec.le_or_right
  have hDivremCap : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec := has_at_ca hQp 15 rfl
  have hDivremCa : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremNullQCapReadsSpec :=
    has_or_right_ca hOwn 15 rfl
  have hRemCap : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapReadsSpec :=
    ((has_at_ca hOwn 16 rfl).of_le Spec.le_or_right).of_le Spec.le_or_left
  have hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec := has_at_ca hQp 17 rfl
  have hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec := has_at_ca hQp 19 rfl
  have hXgcdCa : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdInvmodReadsSpec := has_or_right_ca hOwn 20 rfl
  have hRemBoth : ∀ xs m Q X,
      (fmpqPolyRemCapReadsSpec.or CaDeps.fmpqPolyRemSpec) xs m Q X →
      Func.wp Γ fmpq_poly_rem.body xs m Q X :=
    Spec.impl_or (fmpq_poly_rem_cap_reads_wp Γ hDivremCa) (fmpq_poly_rem_ca_wp Γ hDivremCa)
  dsimp only [calciumFmpqPolySpecs, flintFmpqPolyFullSpecs, flintFmpqPoly_fns] at hBase ⊢
  revert hBase
  repeat (first
    | exact id
    | refine tableImpl_cons_same_ca ?_
    | refine tableImpl_cons_or_ca (fmpq_poly_equal_ca_wp Γ hCmp) ?_
    | refine tableImpl_cons_or_ca (fmpq_poly_set_ca_full_wp Γ hZero hFit) ?_
    | refine tableImpl_cons_or_ca (fmpq_poly_neg_ca_wp Γ hZero hFit hNeg) ?_
    | refine tableImpl_cons_or_ca (fmpq_poly_make_monic_ca_wp Γ hSetCa hCan) ?_
    | refine tableImpl_cons_or_ca
        (fmpq_poly_add_ca_wp Γ hSetCa hFit hGcd hDiv hMul hAdd hCan) ?_
    | refine tableImpl_cons_or_ca
        (fmpq_poly_sub_ca_wp Γ hSetCa hNegCa hFit hGcd hDiv hMul hSub hCan) ?_
    | refine tableImpl_cons_or_ca (fmpq_poly_mul_ca_wp Γ hZero hAlloc hMul hAdd hCan) ?_
    | refine tableImpl_cons_or_ca
        (fmpq_poly_divrem_nullq_ca_wp Γ hSetCa hZero hAlloc hMul hSub hPow hCanCap) ?_
    | refine tableImpl_cons_or_ca hRemBoth ?_
    | refine tableImpl_cons_or_ca
        (fmpq_poly_xgcd_invmod_reads_wp Γ hZero hOne hSet hSetCa hFit hCanCap hTemp
          hDivremCap hMulCap hSubCap hScale) ?_
    | refine tableImpl_cons_or_ca
        (fmpq_poly_invmod_ca_wp Γ hZero hFit hTemp hXgcdCa hCmp hRemCap) ?_)

private theorem calciumFmpqMatSegCert :
    SegCert fmpqMatBigNumOomSpecs flintFmpqMat_fns calciumFmpqMatSpecs := by
  intro Γ hDeps hOwn
  have hMat := sat_fmpqMatFull_of_ca hOwn
  have hBase := flintFmpqMatSegCert Γ hDeps hMat
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hDeps
  have hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec := has_at_ca hMat 0 rfl
  have hFit : Γ.Has "fmpq_mat_poly_fit_length" fmpqMatPolyFitLengthSpec := has_at_ca hMat 1 rfl
  have hCan : Γ.Has "fmpq_mat_poly_canonicalise" fmpqMatPolyCanonicaliseSpec :=
    has_at_ca hMat 2 rfl
  have hSet : Γ.Has "fmpq_mat_set" fmpqMatSetSpec := has_at_ca hMat 5 rfl
  have hMulM : Γ.Has "fmpq_mat_mul" fmpqMatMulPtrsSpec :=
    (has_at_ca hMat 8 rfl).of_le Spec.le_or_right
  have hTrM : Γ.Has "fmpq_mat_trace" fmpqMatTracePtrsSpec :=
    (has_at_ca hMat 9 rfl).of_le Spec.le_or_right
  have hFrom := has_bi_from_i64_oom hBn
  have hNeg := has_bi_neg_oom hBn
  have hMul := has_bi_mul_oom hBn
  have hDiv := has_bi_divmod_oom hBn
  have hGcd := has_bi_gcd_oom hBn
  have hBrAdd := has_br_add_oom_alias hDeps
  have hBrSub := has_br_sub_oom_alias hDeps
  have hBrMul := has_br_mul_oom_alias hDeps
  have hBrDiv := has_br_div_oom_alias hDeps
  dsimp only [calciumFmpqMatSpecs, flintFmpqMatFullSpecs, flintFmpqMat_fns,
    List.take, List.cons_append, List.nil_append] at hBase ⊢
  revert hBase
  repeat (first
    | exact id
    | refine tableImpl_cons_same_ca ?_
    | refine tableImpl_cons_or_ca
        (fmpq_mat_det_ca_wp Γ hAlloc hNeg hBrSub hBrMul hBrDiv) ?_
    | refine tableImpl_cons_or_ca
        (fmpq_mat_charpoly_ca_wp Γ hAlloc hFit hCan hSet hMulM hTrM
          hFrom hNeg hMul hDiv hGcd hBrAdd hBrMul) ?_)

private theorem calciumQqbarSegCert (hTrig : QqbarTrigLaws) :
    SegCert
      (fmpqMatBigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs)
      flintQqbar_fns calciumQqbarSpecs := by
  intro Γ hDeps hOwn
  have hQb := sat_qqbarModule_of_ca hOwn
  have hBase := flintQqbarSegCert hTrig Γ hDeps hQb
  have hPreZp := hDeps.left
  have hZp := hDeps.right
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hZp
  have hQbFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hQb
  have hPreAcb := hPreZp.left
  have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left
  have hArb := hPreAcb.right
  have hPreArf := hPreArb.left
  have hArf := hPreArb.right
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := hPreArf.left
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hEqWp := qqbar_equal_ca_wp Γ
    (has_at_ca hZpFull 9 rfl) (has_acb_overlaps hAcb) (has_or_right_ca hQb 4 rfl)
    (has_or_right_ca hZp 26 rfl) (has_fmpz_poly_primitive_part_cap hZpFull)
    (has_fmpz_poly_divexact_cap hZpFull) (has_arb_ctx_alloc hArf) (has_acb_set hAcb)
    (has_qqbar_poly_max_bits hQbFull) (has_qqbar_clamp_prec hQbFull)
    (has_qqbar_eval_poly_acb hQbFull) (has_acb_contains_zero hAcb)
    (has_qqbar_acb_hull hQbFull) (has_qqbar_eval_poly_deriv_acb hQbFull)
    (has_qqbar_refine_enclosure hQbFull)
  have hRouWp := qqbar_root_of_unity_ca_wp Γ hTrig
    (has_qqbar_u64_gcd hQbFull) (has_qqbar_one hQbFull) (has_qqbar_set_si hQbFull)
    (has_qqbar_i hQbFull) (has_acb_neg hAcb) (has_or_right_ca hZp 28 rfl)
    (has_arb_ctx_alloc hArf) (has_bi_from_mag1_oom hBn) (has_qqbar_poly_max_bits hQbFull)
    (has_br_normalize_oom hBn) (has_qqbar_clamp_prec hQbFull) (has_arb_const_pi hArb)
    (has_arb_set_fmpq hArb) (has_arb_mul_2exp_si hArb) (has_arb_mul hArb)
    (has_arb_zero hArb) (has_acb_exp hAcb) (has_qqbar_eval_poly_deriv_acb hQbFull)
    (has_acb_contains_zero hAcb) (has_qqbar_refine_enclosure hQbFull)
  dsimp only [calciumQqbarSpecs, flintQqbarModuleSpecs, flintQqbar_fns,
    List.take, List.drop, List.cons_append, List.nil_append] at hBase ⊢
  revert hBase
  repeat (first
    | exact id
    | refine tableImpl_cons_same_ca ?_
    | refine tableImpl_cons_or_ca hEqWp ?_
    | refine tableImpl_cons_or_ca hRouWp ?_)

/-! ## 5. Discharging All `91` Rows of `CaDeps.caDepsSpecs` -/

private theorem sat_caDeps_of_calcium {Γ : Env}
    (hBnCa : Γ.Sat calciumBigNumSpecs) (hMag : Γ.Sat flintMagSpecs)
    (hArbCa : Γ.Sat flintArbCaAcbSpecs) (hAcbCa : Γ.Sat flintAcbCaSpecs)
    (hZpCa : Γ.Sat calciumFmpzPolySpecs) (hQpCa : Γ.Sat calciumFmpqPolySpecs)
    (hMatCa : Γ.Sat calciumFmpqMatSpecs) (hMpCa : Γ.Sat flintFmpzMpolyCaSpecs)
    (hQbCa : Γ.Sat calciumQqbarSpecs) (hQr : Γ.Sat flintQqbarRootsFullSpecs) :
    Γ.Sat CaDeps.caDepsSpecs := by
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs :=
    sat_fmpqMat_of_qrBigNum (sat_qrBigNum_of_caBigNum hBnCa)
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBi := sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hBn)
  have hArb : Γ.Sat flintArbFullSpecs := sat_flintArbFullSpecs_of_caAcb hArbCa
  have hAcb := has_caDeps_acb_of_acbCa hAcbCa
  have hQp : Γ.Sat flintFmpqPolyFullSpecs := sat_fmpqPolyFull_of_ca hQpCa
  have hQb : Γ.Sat flintQqbarModuleSpecs := sat_qqbarModule_of_ca hQbCa
  intro e he
  dsimp only [CaDeps.caDepsSpecs, CaDeps.dSE] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- 0..8: bi_*
  · exact has_bi_is_neg hBi
  · exact has_bi_from_i64_oom hBn
  · exact has_bi_cmp hBi
  · exact has_bi_neg_oom hBn
  · exact has_bi_add_oom hBn
  · exact has_bi_sub_oom hBn
  · exact has_bi_mul_oom hBn
  · exact has_bi_divmod_oom hBn
  · exact has_bi_gcd_oom hBn
  -- 9..14: br_*
  · exact has_br_normalize_oom hBn
  · exact (has_br_from_i64_oom hBnMat).of_le brFromI64_le_ca
  · exact has_or_right_ca hBnCa.right 3 rfl
  · exact has_or_right_ca hBnCa.right 4 rfl
  · exact has_or_right_ca hBnCa.right 5 rfl
  · exact has_or_right_ca hBnCa.right 6 rfl
  -- 15..17: fmpz_poly_*
  · exact has_or_right_ca hZpCa 7 rfl
  · exact has_or_right_ca hZpCa 9 rfl
  · exact has_or_right_ca hZpCa 18 rfl
  -- 18..29: fmpq_poly_*
  · exact (has_at_ca hQp 4 rfl).of_le fmpqPolyCanon_le_ca
  · exact (has_at_ca hQp 5 rfl).of_le fmpqPolyZero_le_ca
  · exact (has_at_ca hQp 6 rfl).of_le fmpqPolyOne_le_ca
  · exact has_or_right_ca hQpCa 8 rfl
  · exact (has_or_right_ca hQpCa 9 rfl).of_le fmpqPolySetCaFull_le_ca
  · exact has_or_right_ca hQpCa 11 rfl
  · exact has_or_right_ca hQpCa 10 rfl
  · exact has_or_right_ca hQpCa 12 rfl
  · exact has_or_right_ca hQpCa 13 rfl
  · exact has_or_right_ca hQpCa 14 rfl
  · exact has_or_right2_ca hQpCa 16 rfl
  · exact has_or_right_ca hQpCa 21 rfl
  -- 30..31: fmpq_mat_*
  · exact has_or_right_ca hMatCa 10 rfl
  · exact has_or_right_ca hMatCa 11 rfl
  -- 32..50: fmpz_mpoly_* & fmpz_mpoly_q_*
  · exact has_or_right_ca hMpCa 8 rfl
  · exact (has_at_ca hMpCa 12 rfl).of_le fmpzMpolyOne_le_ca
  · exact has_or_right2_ca hMpCa 14 rfl
  · exact (has_at_ca hMpCa 16 rfl).of_le fmpzMpolyIsOne_le_ca
  · exact has_or_right_ca hMpCa 17 rfl
  · exact (has_at_ca hMpCa 20 rfl).of_le fmpzMpolySortCombine_le_ca
  · exact has_or_right2_ca hMpCa 21 rfl
  · exact has_or_right_ca hMpCa 23 rfl
  · exact has_or_right_ca hMpCa 24 rfl
  · exact has_or_right2_ca hMpCa 25 rfl
  · exact has_or_right2_ca hMpCa 26 rfl
  · exact has_or_right_ca hMpCa 28 rfl
  · exact has_or_right_ca hMpCa 34 rfl
  · exact has_or_right_ca hMpCa 35 rfl
  · exact has_or_right_ca hMpCa 38 rfl
  · exact has_or_right_ca hMpCa 39 rfl
  · exact has_or_right_ca hMpCa 40 rfl
  · exact has_or_right_ca hMpCa 41 rfl
  · exact has_or_right_ca hMpCa 42 rfl
  -- 51: mag_zero
  · exact hMag.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  -- 52..66: arb_*
  · exact has_at_ca hArb 1 rfl
  · exact has_at_ca hArb 2 rfl
  · exact (has_at_ca hArb 5 rfl).of_le arbSetSi_le_ca
  · exact (has_at_ca hArb 6 rfl).of_le arbSetFmpz_le_ca
  · exact (has_at_ca hArb 10 rfl).of_le arbAbs_le_ca
  · exact (has_at_ca hArb 13 rfl).of_le arbIsZero_le_ca
  · exact (has_at_ca hArb 15 rfl).of_le arbIsPositive_le_ca
  · exact (has_at_ca hArb 23 rfl).of_le arbLt_le_ca
  · exact (has_at_ca hArb 27 rfl).of_le arbMulSi_le_ca
  · exact (has_at_ca hArb 31 rfl).of_le arbSqrt_le_ca
  · exact (has_at_ca hArb 36 rfl).of_le arbConstPi_le_ca
  · exact (has_at_ca hArb 38 rfl).of_le arbConstLog2_le_ca
  · exact (has_at_ca hArb 19 rfl).of_le arbSub_le_ca
  · exact (has_at_ca hArb 28 rfl).of_le arbDiv_le_ca
  · exact (has_at_ca hArb 24 rfl).of_le arbGetUniqueFmpz_le_ca
  -- 67..85: acb_*
  · exact hAcb.1
  · exact hAcb.2.1
  · exact hAcb.2.2.1
  · exact hAcb.2.2.2.1
  · exact hAcb.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hAcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- 86..90: qqbar_* & qqbar_roots_*
  · exact (has_at_ca hQb 21 rfl).of_le qqbarInit_le_ca
  · exact has_or_right_ca hQbCa 47 rfl
  · exact has_or_right_ca hQbCa 48 rfl
  · exact (has_at_ca hQr 11 rfl).of_le qqbarRootsRealCert_le_ca_any
  · exact (has_at_ca hQr 14 rfl).of_le qqbarRootsFmpqPoly_le_ca_any

/-! ## 6. Closed `488`-Function `flintCalciumMod_ok` & `flintCalciumUnit` -/

private theorem sat_qrExtraDeps_of_ca {Γ : Env}
    (hQrBn : Γ.Sat qqbarRootsBigNumSpecs) (hPoly : Γ.Sat flintFmpzPolyQqbarSpecs) :
    Γ.Sat qqbarRootsExtraDepSpecs := by
  have hMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  intro e he
  simp only [qqbarRootsExtraDepSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact has_or_right_ca hQrBn.left.right 6 rfl
  · exact has_br_from_i64_oom hMat
  · exact has_br_add_oom_alias hMat
  · exact has_br_sub_oom_alias hMat
  · exact has_br_mul_oom_alias hMat
  · exact has_or_right_ca hPoly 29 rfl
  · exact has_or_right_ca hPoly 18 rfl
  · exact has_or_right_ca hPoly 26 rfl

private theorem calciumBigNumSpecs_sigs :
    calciumBigNumSpecs.map SpecEntry.sig = bigNumMod.fns.map Fn.sig := rfl

private theorem caUnit_mag_sigs :
    flintMagSpecs.map SpecEntry.sig = flintMag_fns.map Fn.sig := rfl

private theorem calciumFmpzPolySpecs_sigs :
    calciumFmpzPolySpecs.map SpecEntry.sig = flintFmpzPoly_fns.map Fn.sig := rfl

private theorem calciumFmpqPolySpecs_sigs :
    calciumFmpqPolySpecs.map SpecEntry.sig = flintFmpqPoly_fns.map Fn.sig := rfl

private theorem calciumFmpqMatSpecs_sigs :
    calciumFmpqMatSpecs.map SpecEntry.sig = flintFmpqMat_fns.map Fn.sig := rfl

private theorem calciumQqbarSpecs_sigs :
    calciumQqbarSpecs.map SpecEntry.sig = flintQqbar_fns.map Fn.sig := rfl

public section

theorem flintCalciumMod_sigs :
    flintCalciumModSpecs.map SpecEntry.sig = flintCalciumModule.fns.map Fn.sig := by
  simp only [flintCalciumModSpecs, flintCalciumModule, flintCalciumFns, List.map_append,
    calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs, flintArbCaAcbSpecs_sigs,
    flintAcbCaSpecs_sigs, calciumFmpzPolySpecs_sigs, calciumFmpqPolySpecs_sigs,
    calciumFmpqMatSpecs_sigs, flintFmpzMpolyCaSpecs_sigs, calciumQqbarSpecs_sigs,
    flintQqbarRootsFullSpecs_sigs, flintCaFullSpecs_sigs, List.append_assoc]

/-- Closed whole-module FrameCalc soundness for all `488` functions in `flintCalciumModule`
(`40` `BigNum` + `30` `Mag` + `32` `Arf` + `44` `Arb` + `32` `Acb` + `36` `FmpzPoly` +
`22` `FmpqPoly` + `12` `FmpqMat` + `43` `FmpzMpoly` + `75` `Qqbar` + `15` `QqbarRoots` +
`107` `Ca`; `0` externs, `0` exits, strictly acyclic, `<= std3`, `0` `sorry`). -/
theorem flintCalciumMod_ok_of (hLaws : RealTransLaws) (hTrig : QqbarTrigLaws)
    (hTrans : CaTransLaws) :
    ModuleOk flintCalciumModEnv flintCalciumModule := by
  refine ModuleOk.ofCanonicalTrie flintCalciumModule_checkAcyclicTrie flintCalciumModule_allFns_wf
    (names_eq_of_sigs_eq flintCalciumMod_sigs) (fun Γ hSat => ?_)
  have hPreCa := hSat.left
  have hCa := hSat.right
  have hPreQr := hPreCa.left
  have hQr := hPreCa.right
  have hPreQb := hPreQr.left
  have hQbCa := hPreQr.right
  have hPreMp := hPreQb.left
  have hMpCa := hPreQb.right
  have hPreMat := hPreMp.left
  have hMatCa := hPreMp.right
  have hPreQp := hPreMat.left
  have hQpCa := hPreMat.right
  have hPreZp := hPreQp.left
  have hZpCa := hPreQp.right
  have hPreAcb := hPreZp.left
  have hAcbCa := hPreZp.right
  have hPreArb := hPreAcb.left
  have hArbCa := hPreAcb.right
  have hPreArf := hPreArb.left
  have hArfCa := hPreArb.right
  have hBnCa := hPreArf.left
  have hMag := hPreArf.right
  have hQrBn : Γ.Sat qqbarRootsBigNumSpecs := sat_qrBigNum_of_caBigNum hBnCa
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hArf : Γ.Sat flintArfOomSpecs := sat_flintArfOomSpecs_of_caAcb hArfCa
  have hArb : Γ.Sat flintArbFullSpecs := sat_flintArbFullSpecs_of_caAcb hArbCa
  have hAcb : Γ.Sat flintAcbFullSpecs := sat_flintAcbFullSpecs_of_ca hAcbCa
  have hZp : Γ.Sat flintFmpzPolyQqbarSpecs := sat_fmpzPolyQqbar_of_ca hZpCa
  have hQp : Γ.Sat flintFmpqPolyFullSpecs := sat_fmpqPolyFull_of_ca hQpCa
  have hQb : Γ.Sat flintQqbarModuleSpecs := sat_qqbarModule_of_ca hQbCa
  have hBmCa := hBn.append hMag
  have hBmaCa := hBmCa.append hArfCa
  have hBmaaCa := hBmaCa.append hArbCa
  have hQbDeps := ((((hBnMat.append hMag).append hArf).append hArb).append hAcb).append hZp
  have hZpFull := sat_fmpzPolyFullSpecs_of_qqbar hZp
  have hQbFull := sat_qqbarFullSpecs_of_module hQb
  have hQrDeps : Γ.Sat qqbarRootsUpstreamSpecs :=
    ((((((((hBn.append hMag).append hArf).append hArb).append hAcb).append hZpFull).append
      hQp).append hQbFull).append (sat_qrExtraDeps_of_ca hQrBn hZp))
  have hCaDeps : Γ.Sat CaDeps.caDepsSpecs :=
    sat_caDeps_of_calcium hBnCa hMag hArbCa hAcbCa hZpCa hQpCa hMatCa hMpCa hQbCa hQr
  have hS1 : (calciumBigNumSpecs ++ flintMagSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs]
  have hS2 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs]
  have hS3 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++
        flintArbCaAcbSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs]
  have hS4 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
        flintAcbCaSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++
        flintAcb_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs]
  have hS5 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
        flintAcbCaSpecs ++ calciumFmpzPolySpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs, calciumFmpzPolySpecs_sigs]
  have hS6 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
        flintAcbCaSpecs ++ calciumFmpzPolySpecs ++ calciumFmpqPolySpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns ++ flintFmpqPoly_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs, calciumFmpzPolySpecs_sigs,
      calciumFmpqPolySpecs_sigs]
  have hS7 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
        flintAcbCaSpecs ++ calciumFmpzPolySpecs ++ calciumFmpqPolySpecs ++
        calciumFmpqMatSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns ++ flintFmpqPoly_fns ++ flintFmpqMat_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs, calciumFmpzPolySpecs_sigs,
      calciumFmpqPolySpecs_sigs, calciumFmpqMatSpecs_sigs]
  have hS8 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
        flintAcbCaSpecs ++ calciumFmpzPolySpecs ++ calciumFmpqPolySpecs ++ calciumFmpqMatSpecs ++
        flintFmpzMpolyCaSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns ++ flintFmpqPoly_fns ++ flintFmpqMat_fns ++
        flintFmpzMpoly_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs, calciumFmpzPolySpecs_sigs,
      calciumFmpqPolySpecs_sigs, calciumFmpqMatSpecs_sigs, flintFmpzMpolyCaSpecs_sigs]
  have hS9 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
        flintAcbCaSpecs ++ calciumFmpzPolySpecs ++ calciumFmpqPolySpecs ++ calciumFmpqMatSpecs ++
        flintFmpzMpolyCaSpecs ++ calciumQqbarSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns ++ flintFmpqPoly_fns ++ flintFmpqMat_fns ++ flintFmpzMpoly_fns ++
        flintQqbar_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs, calciumFmpzPolySpecs_sigs,
      calciumFmpqPolySpecs_sigs, calciumFmpqMatSpecs_sigs, flintFmpzMpolyCaSpecs_sigs,
      calciumQqbarSpecs_sigs]
  have hS10 : (calciumBigNumSpecs ++ flintMagSpecs ++ flintArfCaAcbSpecs ++ flintArbCaAcbSpecs ++
        flintAcbCaSpecs ++ calciumFmpzPolySpecs ++ calciumFmpqPolySpecs ++ calciumFmpqMatSpecs ++
        flintFmpzMpolyCaSpecs ++ calciumQqbarSpecs ++
        flintQqbarRootsFullSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns ++ flintFmpqPoly_fns ++ flintFmpqMat_fns ++ flintFmpzMpoly_fns ++
        flintQqbar_fns ++ flintQqbarRoots_fns).map Fn.sig := by
    simp only [List.map_append, calciumBigNumSpecs_sigs, caUnit_mag_sigs, flintArfCaAcbSpecs_sigs,
      flintArbCaAcbSpecs_sigs, flintAcbCaSpecs_sigs, calciumFmpzPolySpecs_sigs,
      calciumFmpqPolySpecs_sigs, calciumFmpqMatSpecs_sigs, flintFmpzMpolyCaSpecs_sigs,
      calciumQqbarSpecs_sigs, flintQqbarRootsFullSpecs_sigs]
  have hMain :=
    TableImpl.append_sigs
      (TableImpl.append_sigs
        (TableImpl.append_sigs
          (TableImpl.append_sigs
            (TableImpl.append_sigs
              (TableImpl.append_sigs
                (TableImpl.append_sigs
                  (TableImpl.append_sigs
                    (TableImpl.append_sigs
                      (TableImpl.append_sigs
                        (TableImpl.append_sigs
                          (calciumBigNumSegCert Γ (Env.Sat.nil Γ) hBnCa)
                          calciumBigNumSpecs_sigs
                          (flintMagSegCert_pub Γ (Env.Sat.nil Γ) hMag))
                        hS1
                        (flintArfCaAcbSegCert Γ hBmCa hArfCa))
                      hS2
                      (flintArbCaAcbSegCert Γ hBmaCa hArbCa))
                    hS3
                    (flintAcbCaSegCert hLaws Γ hBmaaCa hAcbCa))
                  hS4
                  (calciumFmpzPolySegCert Γ hBnMat hZpCa))
                hS5
                (calciumFmpqPolySegCert Γ hBn hQpCa))
              hS6
              (calciumFmpqMatSegCert Γ hBnMat hMatCa))
            hS7
            (flintFmpzMpolyCaSegCert Γ hBn hMpCa))
          hS8
          (calciumQqbarSegCert hTrig Γ hQbDeps hQbCa))
        hS9
        (flintQqbarRootsSegCert Γ hQrDeps hQr))
      hS10
      (flintCaSegCert hTrans Γ hCaDeps hCa)
  simpa only [flintCalciumModule, flintCalciumFns, flintCalciumModSpecs, List.append_assoc]
    using hMain

/-- Unconditional closed `488`-function `ModuleOk` for FLINT 3 / Calcium (`<= std3`, `0`
`sorry`). -/
theorem flintCalciumMod_ok : ModuleOk flintCalciumModEnv flintCalciumModule :=
  flintCalciumMod_ok_of (realTransLaws_of_ref realRefSpec) (qqbarTrigLaws_of_ref realRefSpec)
    caTransLaws

/-- Unconditional verified arch-free `QbeUnit` for FLINT 3 / Calcium (`488` functions). -/
@[expose] def flintCalciumUnit : QbeUnit :=
  ⟨flintCalciumModule, flintCalciumModEnv, flintCalciumMod_ok⟩

/-- Registered verified interpreter realization for `flintCalciumUnit`. -/
@[interp_realization]
public noncomputable def flintCalciumInterpReal : InterpRealization flintCalciumUnit :=
  InterpRealization.ofUnit flintCalciumUnit rfl

/-! ## 7. Inductive Context Invariants & Unconditional Semantic Soundness Headlines -/

/-- Every well-formed Calcium context state satisfies `CaCtxRef.Valid` (every extension generator
is well-formed and every defining ideal relation vanishes at the generator values). -/
theorem caCtxState_wf_toRef_valid {L : CaCtxLayout} {cs : CaCtxState} (h : cs.Wf L) :
    cs.toRef.Valid := by
  intro F hF
  rcases List.mem_map.mp hF with ⟨f, hf, rfl⟩
  exact (h.2.2.2.2.2.2.1 f hf).1

/-- The freshly initialized Calcium context (`ca_ctx_init`) satisfies all inductive soundness
invariants: `CaCtxRef.Valid`, `LogNonzero`, `CanonQuad`, and `precLim < 2^63`. -/
theorem caCtxState_init_invariants :
    CaCtxState.init.toRef.Valid ∧ CaCtxState.init.LogNonzero ∧
    CaCtxState.init.CanonQuad ∧ CaCtxState.init.precLim.toNat < 2 ^ 63 := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro F hF
    simp only [CaCtxState.toRef, CaCtxState.init, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hF
    subst hF
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro e he; cases he
  · intro e he; cases he

/-- Every `CaStep` preserves `LogNonzero`, `CanonQuad`, `precLim < 2^63`, and `CaCtxRef.Valid`
(from `CaCtxState.Wf`). -/
theorem caStep_preserves_invariants {L : CaCtxLayout} {st st' : PoolState} {ar ar' : ArenaState}
    {cs cs' : CaCtxState} (hStep : CaStep st st' ar ar' cs cs') :
    (cs'.Wf L → cs'.toRef.Valid) ∧ (cs.LogNonzero → cs'.LogNonzero) ∧
    (cs.CanonQuad → cs'.CanonQuad) ∧ (cs.precLim.toNat < 2 ^ 63 → cs'.precLim.toNat < 2 ^ 63) :=
  ⟨caCtxState_wf_toRef_valid, hStep.2.2.2.2.2.2, hStep.2.2.2.2.2.1,
    fun h => by rw [hStep.2.2.2.2.1.2.2.2.2.2.2.2]; exact h⟩

private theorem flintCalciumModEnv_sat : flintCalciumModEnv.Sat flintCalciumModSpecs := by
  have hndM : (flintCalciumModule.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp flintCalciumMod_ok.nodup).1
  have hndS : (flintCalciumModSpecs.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq flintCalciumMod_sigs]; exact hndM
  exact Env.Sat.ofTable_self hndS

private theorem flintCalcium_wp_of_has {fn : Fn} {S : Spec fn.as fn.rs}
    (hMem : fn ∈ flintCalciumModule.fns) (hHas : flintCalciumModEnv.Has fn.name S) :
    ∀ xs m Q X, S xs m Q X → Func.wp flintCalciumModEnv fn.body xs m Q X := by
  obtain ⟨pre, post, hSplit⟩ := List.append_of_mem hMem
  have ⟨_, _, hwp⟩ := flintCalciumMod_ok.fnsOk pre fn post hSplit
  intro xs m Q X hS
  exact hwp xs m Q X (hHas xs m Q X hS)

private theorem flintCalcium_has_ca {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hMem : ⟨nm, as, rs, S, false⟩ ∈ flintCaFullSpecs) :
    flintCalciumModEnv.Has nm S :=
  flintCalciumModEnv_sat.has_of_noExit_false
    (by
      dsimp only [flintCalciumModSpecs]
      simp only [List.mem_append]; exact Or.inr hMem) rfl

/-- End-to-end closed-module soundness of `ca_ctx_init` (`491` functions, `0` externs, `<= std3`):
initializing a Calcium context succeeds with `rc = 1` and establishes `CaCtxFullAt` for
`CaCtxState.init` together with `CaCtxRef.Valid`, `LogNonzero`, `CanonQuad`, and
`precLim < 2^63`. -/
theorem flintCalcium_ctx_init_sound
    {ctxPtr polyPtr arbPtr qctxPtr bufsPtr : BitVec 64} {L : CaCtxLayout} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hP : L.polyPtr = polyPtr) (hA : L.arbPtr = arbPtr) (hQ : L.qctxPtr = qctxPtr)
    (hst : st.Wf) (har : ar.Wf) (hL : L.Wf)
    (hm : (region ctxPtr 120 ⋆ CaCtxBufsAt bufsPtr L ⋆
      CaQqbarCtxPtrs qctxPtr polyPtr arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆
      region L.extsPtr (224 * L.extCap) ⋆ region L.fieldsPtr (96 * L.fieldCap) ⋆
      region L.argsPtr (144 * L.argCap) ⋆ R) m) :
    Func.wp flintCalciumModEnv ca_ctx_init.body (ctxPtr, polyPtr, arbPtr, qctxPtr, bufsPtr, ()) m
      (fun r m' => r.1 = 1#64 ∧
        (CaCtxFullAt L ctxPtr st ar CaCtxState.init ⋆ CaCtxBufsAt bufsPtr L ⋆ R) m' ∧
        CaCtxState.init.toRef.Valid ∧ CaCtxState.init.LogNonzero ∧
        CaCtxState.init.CanonQuad ∧ CaCtxState.init.precLim.toNat < 2 ^ 63)
      (fun _ _ _ _ => False) := by
  have hMem : ca_ctx_init ∈ flintCalciumModule.fns := by
    simp [flintCalciumModule, flintCalciumFns, flintCaField_fns]
  have hHas : flintCalciumModEnv.Has "ca_ctx_init" caCtxInitFullSpec :=
    flintCalcium_has_ca (by simp [flintCaFullSpecs, flintCaFieldFullSpecs, CaDeps.dSE])
  exact flintCalcium_wp_of_has hMem hHas _ m _ _
    ⟨L, st, ar, R, hP, hA, hQ, hst, har, hL, hm,
      fun m' hm' => ⟨rfl, hm', caCtxState_init_invariants⟩⟩

private theorem caDen_mono_of_extends {L : CaCtxLayout} {cs cs' : CaCtxState} {e : CaElemRef}
    {z0 : CComplex} (hWf0 : cs.Wf L) (hExt : cs.Extends cs') (hewf : CaElemWf cs e)
    (hD : caDen cs.toRef e = some z0) : caDen cs'.toRef e = some z0 := by
  cases e with
  | rat q => exact hD
  | nf fi p =>
    obtain ⟨hfiLt, ⟨ei, nfMod, hfg⟩, _⟩ := hewf
    have hfEq := hExt.2.2.2.2.1 fi hfiLt
    have hwfF := hWf0.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfg)
    obtain ⟨P, z1, ent, hei, hkd, _⟩ := hwfF.2
    have heiLt : ei < cs.exts.length :=
      Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (by omega)] at hei; cases hei
    obtain ⟨e1, e2, he1, he2, hkdEq, _⟩ := hExt.2.2.2.1 ei heiLt
    rw [hei] at he1; cases he1
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfEq, hfg, Option.map_some,
      CaFieldEntry.toRef, hei, he2, CaFieldRef.env, hkdEq] at hD ⊢
    exact hD
  | mpolyQ fi num den =>
    obtain ⟨es, idl, iv, sc, vp, hfg, _⟩ := hewf
    have hfiLt : fi < cs.fields.length :=
      Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (by omega)] at hfg; cases hfg
    have hfEq := hExt.2.2.2.2.1 fi hfiLt
    have hesLt := (hWf0.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfg)).2.1
    have hRefEq : (CaFieldEntry.mpoly es idl iv sc vp).toRef cs'.exts =
        (CaFieldEntry.mpoly es idl iv sc vp).toRef cs.exts := by
      simp only [CaFieldEntry.toRef]
      split <;> congr 1 <;> refine List.map_congr_left fun ei hei => ?_
      · obtain ⟨e1, e2, he1, he2, hkdEq, _⟩ := hExt.2.2.2.1 ei (hesLt ei hei)
        simp only [he1, he2, hkdEq]
      · obtain ⟨e1, e2, he1, he2, hkdEq, _⟩ := hExt.2.2.2.1 ei (hesLt ei hei)
        simp only [he1, he2, hkdEq]
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfEq, hfg, Option.map_some,
      hRefEq] at hD ⊢
    exact hD
  | special _ => cases hD

/-- End-to-end unconditional closed-module soundness of `ca_check_is_zero` (`491` functions,
`0` externs, `<= std3`, NO `caFieldScale = 1` or `precLim` or finite-denotation side conditions):
for ANY well-formed Calcium element `x` (including Vieta fields of arbitrary scale `D ≥ 1`,
`0/0` poles, and `.special` values), `rc = 0` (`T_TRUE`) certifies `caDen cs'.toRef x = some (0, 0)`
and `rc = 1` (`T_FALSE`) certifies `∃ z, caDen cs'.toRef x = some z ∧ z ≠ (0, 0)`, while preserving
all context invariants (`CaCtxRef.Valid`, `LogNonzero`, `CanonQuad`). -/
theorem flintCalcium_ca_check_is_zero_sound
    {ctxPtr xPtr : BitVec 64} {L : CaCtxLayout} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hxwf : CaElemWf cs x) (hLog : cs.LogNonzero)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPre L st cs xPtr x R) m) :
    Func.wp flintCalciumModEnv ca_check_is_zero.body (ctxPtr, xPtr, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState),
        (r.1 = 0#64 ∨ r.1 = 1#64 ∨ r.1 = 2#64) ∧ CaStep st st' ar ar' cs cs' ∧
        cs'.toRef.Valid ∧ cs'.LogNonzero ∧ (cs.CanonQuad → cs'.CanonQuad) ∧
        CaIsZeroSound cs'.toRef x (CaTruth.fromNat r.1.toNat) ∧
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : ca_check_is_zero ∈ flintCalciumModule.fns := by
    simp [flintCalciumModule, flintCalciumFns, flintCa_fns]
  have hHas : flintCalciumModEnv.Has "ca_check_is_zero" caCheckIsZeroFullSpec :=
    flintCalcium_has_ca (by simp [flintCaFullSpecs, flintCaOnlyFullSpecs, CaDeps.dSE])
  refine flintCalcium_wp_of_has hMem hHas _ m _ _
    ⟨L, st, ar, cs, x, R, hst, har, hxwf, hLog, hm, ?_⟩
  intro rc st' ar' cs' m' hrc hStep hSnd hm'
  have hWf' : cs'.Wf L := by obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm'; exact hC.1
  have hInv := caStep_preserves_invariants (L := L) hStep
  exact ⟨st', ar', cs', hrc, hStep, hInv.1 hWf', hInv.2.1 hLog, hInv.2.2.1, hSnd, hm'⟩

/-- End-to-end unconditional closed-module soundness of `ca_check_equal` (`491` functions,
`0` externs, `<= std3`, NO `caFieldScale = 1` or `precLim` side conditions): for ANY pair of
well-formed Calcium elements `x, y` (even across different Vieta scales `s_x ≠ s_y`) with finite
complex denotations `caDen cs.toRef x = some zx` and `caDen cs.toRef y = some zy`, `rc = 0`
(`T_TRUE`) certifies `zx = zy` and `rc = 1` (`T_FALSE`) certifies `zx ≠ zy`, while preserving all
context invariants (`CaCtxRef.Valid`, `LogNonzero`, `CanonQuad`). -/
theorem flintCalcium_ca_check_equal_sound
    {ctxPtr xPtr yPtr : BitVec 64} {L : CaCtxLayout} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {x y : CaElemRef} {zx zy : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hxwf : CaElemWf cs x) (hywf : CaElemWf cs y)
    (hLog : cs.LogNonzero)
    (hDenX : caDen cs.toRef x = some zx) (hDenY : caDen cs.toRef y = some zy)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaReadPairPre L st cs xPtr yPtr x y R) m) :
    Func.wp flintCalciumModEnv ca_check_equal.body (ctxPtr, xPtr, yPtr, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState),
        (r.1 = 0#64 ∨ r.1 = 1#64 ∨ r.1 = 2#64) ∧ CaStep st st' ar ar' cs cs' ∧
        cs'.toRef.Valid ∧ cs'.LogNonzero ∧ (cs.CanonQuad → cs'.CanonQuad) ∧
        (r.1 = 0#64 → zx = zy) ∧ (r.1 = 1#64 → zx ≠ zy) ∧
        (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ R) m')
      (fun _ _ _ _ => False) := by
  have hMem : ca_check_equal ∈ flintCalciumModule.fns := by
    simp [flintCalciumModule, flintCalciumFns, flintCa_fns]
  have hHas : flintCalciumModEnv.Has "ca_check_equal" caCheckEqualFullSpec :=
    flintCalcium_has_ca (by simp [flintCaFullSpecs, flintCaOnlyFullSpecs, CaDeps.dSE])
  refine flintCalcium_wp_of_has hMem hHas _ m _ _
    ⟨L, st, ar, cs, x, y, R, hst, har, hxwf, hywf, hLog, hm, ?_⟩
  intro rc st' ar' cs' m' hrc hStep hSnd hm'
  have hWf0 : cs.Wf L := by obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm; exact hC.1
  have hWf' : cs'.Wf L := by obtain ⟨_, _, _, _, hC, _⟩ := sep_iff.mp hm'; exact hC.1
  have hInv := caStep_preserves_invariants (L := L) hStep
  have hSound := hSnd zx zy hDenX hDenY
  have hDenX' := caDen_mono_of_extends hWf0 hStep.2.2.2.2.1 hxwf hDenX
  have hDenY' := caDen_mono_of_extends hWf0 hStep.2.2.2.2.1 hywf hDenY
  refine ⟨st', ar', cs', hrc, hStep, hInv.1 hWf', hInv.2.1 hLog, hInv.2.2.1, ?_, ?_, hm'⟩
  · intro h0; subst h0
    obtain ⟨z, hz1, hz2⟩ := hSound.1 rfl
    rw [hDenX'] at hz1; rw [hDenY'] at hz2
    exact (Option.some.inj hz1).trans (Option.some.inj hz2).symm
  · intro h1; subst h1
    obtain ⟨z1, z2, hz1, hz2, hne⟩ := hSound.2 rfl
    rw [hDenX'] at hz1; rw [hDenY'] at hz2
    cases Option.some.inj hz1; cases Option.some.inj hz2; exact hne

/-- End-to-end unconditional closed-module soundness of `ca_sqrt` (`491` functions, `0` externs,
`<= std3`, NO `CanonQuad` or `caFieldScale = 1` side conditions, aliasing-safe): on `rc = 1`,
unconditionally certifies the exact principal complex square root `caComplexSqrt z`. -/
theorem flintCalcium_ca_sqrt_sound
    {ctxPtr resPtr xPtr : BitVec 64} {L : CaCtxLayout} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {x : CaElemRef} {z : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hxwf : CaElemWf cs x) (hDen : caDen cs.toRef x = some z)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m) :
    Func.wp flintCalciumModEnv ca_sqrt.body (ctxPtr, resPtr, xPtr, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ CaStep st st' ar ar' cs cs' ∧
        (r.1 = 1#64 → ∃ xr : CaElemRef, CaElemWf cs' xr ∧
          caDen cs'.toRef xr = some (caComplexSqrt z) ∧
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m') ∧
        (r.1 = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hMem : ca_sqrt ∈ flintCalciumModule.fns := by
    simp [flintCalciumModule, flintCalciumFns, flintCa_fns]
  have hHas : flintCalciumModEnv.Has "ca_sqrt" caSqrtFullSpec :=
    flintCalcium_has_ca (by simp [flintCaFullSpecs, flintCaOnlyFullSpecs, CaDeps.dSE])
  refine flintCalcium_wp_of_has hMem hHas _ m _ _
    ⟨L, st, ar, cs, x, R, hst, har, hxwf, Or.inl ⟨z, hDen⟩, hm, ?_⟩
  intro rc st' ar' cs' xr m' hrc hStep
  refine ⟨fun h1 hwf' _ _ hEq _ hm' => ?_, fun h0 hm' => ?_⟩
  · subst h1
    exact ⟨st', ar', cs', hrc, hStep,
      fun _ => ⟨xr, hwf', hEq z hDen, hm'⟩, fun h => absurd h (by decide)⟩
  · subst h0
    exact ⟨st', ar', cs', hrc, hStep, fun h => absurd h (by decide), fun _ => hm'⟩

/-- End-to-end unconditional closed-module soundness of `ca_conj` (`491` functions, `0` externs,
`<= std3`, NO `ConjSound` or `caFieldScale = 1` side conditions): on `rc = 1`, unconditionally
certifies exact complex conjugation `CComplex.cConj z`. -/
theorem flintCalcium_ca_conj_sound
    {ctxPtr resPtr xPtr : BitVec 64} {L : CaCtxLayout} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {x : CaElemRef} {z : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hxwf : CaElemWf cs x) (hDen : caDen cs.toRef x = some z)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr x R) m) :
    Func.wp flintCalciumModEnv ca_conj.body (ctxPtr, resPtr, xPtr, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ CaStep st st' ar ar' cs cs' ∧
        (r.1 = 1#64 → ∃ xr : CaElemRef, CaElemWf cs' xr ∧
          caDen cs'.toRef xr = some (CComplex.cConj z) ∧
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' resPtr xr ⋆ R) m') ∧
        (r.1 = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot resPtr ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hMem : ca_conj ∈ flintCalciumModule.fns := by
    simp [flintCalciumModule, flintCalciumFns, flintCa_fns]
  have hHas : flintCalciumModEnv.Has "ca_conj" caConjFullSpec :=
    flintCalcium_has_ca (by simp [flintCaFullSpecs, flintCaOnlyFullSpecs, CaDeps.dSE])
  refine flintCalcium_wp_of_has hMem hHas _ m _ _
    ⟨L, st, ar, cs, x, R, hst, har, hxwf, hm, ?_⟩
  intro rc st' ar' cs' xr m' hrc hStep
  refine ⟨fun h1 hwf' _ hEq _ hm' => ?_, fun h0 hm' => ?_⟩
  · subst h1
    exact ⟨st', ar', cs', hrc, hStep,
      fun _ => ⟨xr, hwf', hEq z hDen trivial, hm'⟩, fun h => absurd h (by decide)⟩
  · subst h0
    exact ⟨st', ar', cs', hrc, hStep, fun h => absurd h (by decide), fun _ => hm'⟩

/-- End-to-end unconditional closed-module soundness of `ca_mat_det` (`491` functions, `0` externs,
`<= std3`, ALL `n ≥ 0` and ALL complex/Vieta matrices): on `rc = 1`, unconditionally certifies
`caDen cs'.toRef xr = some (caMatDetC n ...)`. -/
theorem flintCalcium_ca_mat_det_sound
    {ctxPtr detPtr matPtr : BitVec 64} {L : CaCtxLayout} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {n : Nat} {es : List CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hLog : cs.LogNonzero)
    (hwfEs : ∀ e ∈ es, CaElemWf cs e) (hFin : ∀ e ∈ es, ∃ v, caDen cs.toRef e = some v)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ CaFullSlot detPtr ⋆
      CaMatFullAt st matPtr n n es ⋆ R) m) :
    Func.wp flintCalciumModEnv ca_mat_det.body (ctxPtr, detPtr, matPtr, ()) m
      (fun r m' => ∃ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState),
        (r.1 = 0#64 ∨ r.1 = 1#64) ∧ CaStep st st' ar ar' cs cs' ∧
        (r.1 = 1#64 → ∃ xr : CaElemRef, CaElemWf cs' xr ∧
          caDen cs'.toRef xr = some (caMatDetC n (fun i j =>
            (caDen cs.toRef (es.getD (i * n + j) (.rat 0))).getD (0, 0))) ∧
          (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullAt st' detPtr xr ⋆
           CaMatFullAt st' matPtr n n es ⋆ R) m') ∧
        (r.1 = 0#64 → (CaCtxFullAt L ctxPtr st' ar' cs' ⋆ CaFullSlot detPtr ⋆
           CaMatFullAt st' matPtr n n es ⋆ R) m'))
      (fun _ _ _ _ => False) := by
  have hMem : ca_mat_det ∈ flintCalciumModule.fns := by
    simp [flintCalciumModule, flintCalciumFns, flintCaMat_fns]
  have hHas : flintCalciumModEnv.Has "ca_mat_det" caMatDetFullSpec :=
    flintCalcium_has_ca (by simp [flintCaFullSpecs, flintCaMatFullSpecs, CaDeps.dSE])
  refine flintCalcium_wp_of_has hMem hHas _ m _ _
    ⟨L, st, ar, cs, n, es, R, hst, har, hLog, hwfEs, hm, ?_⟩
  intro rc st' ar' cs' xr m' hrc hStep
  refine ⟨fun h1 hwf' hDet _ _ _ hm' => ?_, fun h0 hm' => ?_⟩
  · subst h1
    exact ⟨st', ar', cs', hrc, hStep,
      fun _ => ⟨xr, hwf', hDet hFin, hm'⟩, fun h => absurd h (by decide)⟩
  · subst h0
    exact ⟨st', ar', cs', hrc, hStep, fun h => absurd h (by decide), fun _ => hm'⟩

end

end LeanQbe.T.Examples.Flint.Proofs
