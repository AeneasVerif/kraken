/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsCmp
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSqfree
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmCore
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmBuild
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsBisect
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsDfs
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturm
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsAberthIso
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsAberth
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed Segment FrameCalc Proof for FLINT `qqbar_roots` (`Flint/Proofs/QqbarRootsModule.lean`)

Assembles all `15` `qqbar_roots_*` FrameCalc WP proofs (`QqbarRootsCmp`, `QqbarRootsSqfree`,
`QqbarRootsSturmCore`, `QqbarRootsSturmBuild`, `QqbarRootsBisect`, `QqbarRootsDfs`,
`QqbarRootsSturm`, `QqbarRootsAberthIso`, `QqbarRootsAberth`) into:
* `flintQqbarRoots_allFns_wf : AllFns Fn.Wf flintQqbarRoots_fns`
* `flintQqbarRootsFullSpecs_sigs : flintQqbarRootsFullSpecs.map SpecEntry.sig =
    flintQqbarRoots_fns.map Fn.sig`
* `flintQqbarRootsSegCert : SegCert qqbarRootsUpstreamSpecs flintQqbarRoots_fns
    flintQqbarRootsFullSpecs`
* `#assert_std3` guards on all `15` WP theorems and `flintQqbarRootsSegCert` (`<= std3`, `0`
  `sorry`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps

@[expose] public section

/-- Decoupled strengthened upstream capability table (`8` entries) required by `qqbar_roots_*`. -/
def qqbarRootsExtraDepSpecs : List SpecEntry :=
  [ ⟨"bi_from_i64", [i64, i64], [i64], biFromI64InlineOomSpec, false⟩
  , ⟨"br_from_i64", [i64, i64, i64], [i64], brFromI64OomSpec, false⟩
  , ⟨"br_add", [i64, i64, i64, i64], [i64], brAddOomAliasSpec, false⟩
  , ⟨"br_sub", [i64, i64, i64, i64], [i64], brSubOomAliasSpec, false⟩
  , ⟨"br_mul", [i64, i64, i64, i64], [i64], brMulOomAliasSpec, false⟩
  , ⟨"fmpz_poly_evaluate_fmpq", [i64, i64, i64, i64], [i64],
      fmpzPolyEvaluateFmpqCapSpec, false⟩
  , ⟨"fmpz_poly_derivative", [i64, i64, i64], [i64], fmpzPolyDerivativeCapSpec, false⟩
  , ⟨"fmpz_poly_gcd", [i64, i64, i64, i64], [i64], fmpzPolyGcdCapSpec, false⟩
  ]

/-- Full upstream specification environment assumed by `flintQqbarRootsSegCert`. -/
def qqbarRootsUpstreamSpecs : List SpecEntry :=
  bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
  flintAcbFullSpecs ++ flintFmpzPolyFullSpecs ++ flintFmpqPolyFullSpecs ++
  flintQqbarFullSpecs ++ qqbarRootsExtraDepSpecs

end

public section

theorem flintQqbarRoots_allFns_wf : AllFns Fn.Wf flintQqbarRoots_fns := by
  simp only [AllFns, flintQqbarRoots_fns]
  exact ⟨qqbar_cmp_root_order_wf, qqbar_fmpq_poly_to_sqfree_z_wf,
    qqbar_cauchy_bound_pow2_wf, qqbar_eval_zpoly_sgn_wf, qqbar_sturm_build_wf,
    qqbar_sturm_var_wf, qqbar_br_mid_wf, qqbar_pull_endpoint_wf,
    qqbar_bisect_refine_real_wf, qqbar_sturm_push_wf, qqbar_sturm_isolate_dfs_wf,
    qqbar_roots_fmpq_poly_real_cert_wf, qqbar_aberth_isolate_all_wf,
    qqbar_swap_elem_wf, qqbar_roots_fmpq_poly_wf, trivial⟩

theorem flintQqbarRootsFullSpecs_sigs :
    flintQqbarRootsFullSpecs.map SpecEntry.sig = flintQqbarRoots_fns.map Fn.sig := rfl

private theorem sat_left {Γ : Env} {xs ys : List SpecEntry} (h : Γ.Sat (xs ++ ys)) :
    Γ.Sat xs := fun e he => h e (List.mem_append_left _ he)

private theorem sat_right {Γ : Env} {xs ys : List SpecEntry} (h : Γ.Sat (xs ++ ys)) :
    Γ.Sat ys := fun e he => h e (List.mem_append_right _ he)

private theorem has_of_mem_false {Γ : Env} {tbl : List SpecEntry} (h : Γ.Sat tbl)
    {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (he : ⟨nm, as, rs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  h.has_of_noExit_false he rfl

/-- Reusable `Γ`-parametric segment certificate for all `15` FLINT `qqbar_roots` C0 functions. -/
theorem flintQqbarRootsSegCert :
    SegCert qqbarRootsUpstreamSpecs flintQqbarRoots_fns flintQqbarRootsFullSpecs := by
  intro Γ hDeps hOwn
  have h01 : Γ.Sat (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
      flintAcbFullSpecs ++ flintFmpzPolyFullSpecs ++ flintFmpqPolyFullSpecs ++
      flintQqbarFullSpecs) := sat_left hDeps
  have hExtra : Γ.Sat qqbarRootsExtraDepSpecs := sat_right hDeps
  have h02 := sat_left h01
  have hQb : Γ.Sat flintQqbarFullSpecs := sat_right h01
  have h03 := sat_left h02
  have hQp : Γ.Sat flintFmpqPolyFullSpecs := sat_right h02
  have h04 := sat_left h03
  have hZp : Γ.Sat flintFmpzPolyFullSpecs := sat_right h03
  have h05 := sat_left h04
  have hAcb : Γ.Sat flintAcbFullSpecs := sat_right h04
  have h06 := sat_left h05
  have hArb : Γ.Sat flintArbFullSpecs := sat_right h05
  have h07 := sat_left h06
  have hArf : Γ.Sat flintArfOomSpecs := sat_right h06
  have hBn : Γ.Sat bigNumOomSpecs := sat_left h07
  have hMag : Γ.Sat flintMagSpecs := sat_right h07
  -- BigNum + BigRat dependencies
  have hBnOrig : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBn
  have hBi := sat_biSpecs_of_bigNumSpecs hBnOrig
  have hIsNeg := has_bi_is_neg hBi
  have hBiCmp := has_bi_cmp hBi
  have hBiNeg := has_bi_neg_oom hBn
  have hBiAdd := has_bi_add_oom hBn
  have hBiMul := has_bi_mul_oom hBn
  have hDivMod := has_bi_divmod_oom hBn
  have hBrNorm := has_br_normalize_oom hBn
  -- Mag + Arf dependencies
  have hMagZero : Γ.Has "mag_zero" magZeroSpec :=
    hMag.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagMax : Γ.Has "mag_max" magMaxSpec :=
    hMag.has (e := ⟨"mag_max", [i64, i64, i64], [], magMaxSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hScrAlloc := has_arb_ctx_alloc hArf
  have hBitlen := has_arf_bi_bitlen hArf
  have hShl := has_arf_bi_shl_oom hArf
  have hArfGetMag := has_arf_get_mag_reads hArf
  -- Arb dependencies
  have hArbZero := has_arb_zero hArb
  have hArbSetSi := has_arb_set_si hArb
  have hArbSetZ := has_arb_set_fmpz hArb
  have hArbSetFmpq := has_arb_set_fmpq hArb
  have hArbAbs := has_arb_abs hArb
  have hArbGt := has_arb_gt hArb
  have hArbLt := has_arb_lt hArb
  have hArbMul2 := has_arb_mul_2exp_si hArb
  have hArbAdd := has_arb_add hArb
  have hArbMul := has_arb_mul hArb
  have hArbDivSi := has_arb_div_si hArb
  have hConstPi := has_arb_const_pi hArb
  have hSinCos := has_arb_sin_cos hArb
  -- Acb dependencies
  have hAcbZero := has_acb_zero hAcb
  have hAcbOne := has_acb_one hAcb
  have hAcbSet := has_acb_set hAcb
  have hAcbIsZero := has_acb_is_zero hAcb
  have hAcbCZ := has_acb_contains_zero hAcb
  have hOverlaps := has_acb_overlaps hAcb
  have hAcbAdd := has_acb_add hAcb
  have hAcbSub := has_acb_sub hAcb
  have hAcbMul := has_acb_mul hAcb
  have hAcbInv := has_acb_inv hAcb
  have hAcbDiv := has_acb_div hAcb
  -- fmpz_poly + fmpq_poly dependencies
  have hArenaAlloc := has_fmpz_poly_arena_alloc hZp
  have hFitLen := has_fmpz_poly_fit_length hZp
  have hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseFullSpec :=
    has_of_mem_false hZp (by simp [flintFmpzPolyFullSpecs])
  have hZpSet : Γ.Has "fmpz_poly_set" fmpzPolySetFullSpec :=
    has_of_mem_false hZp (by simp [flintFmpzPolyFullSpecs])
  have hScalarDiv : Γ.Has "fmpz_poly_scalar_divexact_fmpz" fmpzPolyScalarDivexactFmpzFullSpec :=
    has_of_mem_false hZp (by simp [flintFmpzPolyFullSpecs])
  have hCont : Γ.Has "fmpz_poly_content" fmpzPolyContentFullSpec :=
    has_of_mem_false hZp (by simp [flintFmpzPolyFullSpecs])
  have hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartFullSpec :=
    has_of_mem_false hZp (by simp [flintFmpzPolyFullSpecs])
  have hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactFullSpec :=
    has_of_mem_false hZp (by simp [flintFmpzPolyFullSpecs])
  have hQNeg := has_fmpq_poly_neg hQp
  have hQRem := has_fmpq_poly_rem_cap hQp
  -- qqbar dependencies
  have hAllocZp := has_qqbar_alloc_zp hQb
  have hAllocQp := has_qqbar_alloc_qp hQb
  have hArbHull := has_qqbar_arb_hull hQb
  have hEvalPoly := has_qqbar_eval_poly_acb hQb
  have hEvalDeriv := has_qqbar_eval_poly_deriv_acb hQb
  have hMaxBits := has_qqbar_poly_max_bits hQb
  have hKrawczyk := has_qqbar_krawczyk_cert hQb
  have hRefine := has_qqbar_refine_enclosure hQb
  have hQqbarInit := has_qqbar_init hQb
  have hSetFmpq := has_qqbar_set_fmpq hQb
  have hCertReal := has_qqbar_poly_cert_real hQb
  have hIsReal := has_qqbar_is_real hQb
  have hSimplify := has_qqbar_simplify_poly hQb
  have hConj := has_qqbar_conj hQb
  have hEqual := has_qqbar_equal hQb
  have hCmpRe : Γ.Has "qqbar_cmp_re" qqbarCmpReFullSpec :=
    has_of_mem_false hQb (by simp [flintQqbarFullSpecs])
  have hCmpIm : Γ.Has "qqbar_cmp_im" qqbarCmpImFullSpec :=
    has_of_mem_false hQb (by simp [flintQqbarFullSpecs])
  -- Decoupled strengthened dependencies (`qqbarRootsExtraDepSpecs`)
  have hBiFromI64 : Γ.Has "bi_from_i64" biFromI64InlineOomSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  have hBrFromI64 : Γ.Has "br_from_i64" brFromI64OomSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  have hBrAdd : Γ.Has "br_add" brAddOomAliasSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  have hBrSub : Γ.Has "br_sub" brSubOomAliasSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  have hBrMul : Γ.Has "br_mul" brMulOomAliasSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  have hEvalFmpq : Γ.Has "fmpz_poly_evaluate_fmpq" fmpzPolyEvaluateFmpqCapSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  have hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  have hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec :=
    has_of_mem_false hExtra (by simp [qqbarRootsExtraDepSpecs])
  -- Internal `qqbar_roots` dependencies
  have hCmpOrd := has_qqbar_cmp_root_order hOwn
  have hToSqfree := has_qqbar_fmpq_poly_to_sqfree_z hOwn
  have hCauchy := has_qqbar_cauchy_bound_pow2 hOwn
  have hEvalSgn := has_qqbar_eval_zpoly_sgn hOwn
  have hSturmBuild := has_qqbar_sturm_build hOwn
  have hSturmVar := has_qqbar_sturm_var hOwn
  have hBrMid := has_qqbar_br_mid hOwn
  have hPull := has_qqbar_pull_endpoint hOwn
  have hBisect := has_qqbar_bisect_refine_real hOwn
  have hPush := has_qqbar_sturm_push hOwn
  have hSturmDfs := has_qqbar_sturm_isolate_dfs hOwn
  have hRealCert := has_qqbar_roots_fmpq_poly_real_cert_full hOwn
  have hAberth := has_qqbar_aberth_isolate_all hOwn
  have hSwap := has_qqbar_swap_elem hOwn
  simp only [TableImpl, flintQqbarRoots_fns, flintQqbarRootsFullSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cmp_root_order_wp Γ hIsReal hCmpRe hCmpIm hScrAlloc hAcbSet
      hArbAbs hArbLt hArbGt hArenaAlloc hQqbarInit hConj hEqual hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_fmpq_poly_to_sqfree_z_wp Γ hFitLen hNorm hPrim hAllocZp
      hDeriv hGcd hDivex⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_cauchy_bound_pow2_wp Γ hIsNeg hBiNeg hBiCmp hDivMod
      hBiFromI64 hBiAdd hBitlen hShl⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_eval_zpoly_sgn_wp Γ hEvalFmpq hIsNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_sturm_build_wp Γ hArenaAlloc hAllocQp hZpSet hDeriv
      hQRem hQNeg hCont hScalarDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_sturm_var_wp Γ hEvalSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_br_mid_wp Γ hBrAdd hBiFromI64 hBiMul hBrNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_pull_endpoint_wp Γ hBrMid hEvalSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_bisect_refine_real_wp Γ hScrAlloc hEvalSgn hPull hMaxBits
      hArbSetFmpq hArbHull hArbZero hEvalDeriv hAcbCZ hBrMid hAcbSet hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_sturm_push_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_sturm_isolate_dfs_wp Γ hArenaAlloc hCauchy hBiNeg hScrAlloc
      hBiFromI64 hSturmVar hBisect hBrMid hEvalSgn hPush hBrSub hBrAdd hBrMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_roots_fmpq_poly_real_cert_wp Γ hAllocZp hToSqfree hScrAlloc
      hBiNeg hBrNorm hBrFromI64 hBrSub hBrAdd hQqbarInit hSetFmpq hArenaAlloc
      hSturmBuild hSturmDfs hAcbSet hFitLen hSimplify⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_aberth_isolate_all_wp Γ hScrAlloc hCauchy hArbSetZ hConstPi
      hArbSetSi hArbDivSi hArbMul2 hArbMul hArbAdd hSinCos hMagZero hMaxBits hEvalPoly
      hEvalDeriv hAcbIsZero hAcbCZ hAcbDiv hAcbZero hAcbSub hAcbInv hAcbAdd hAcbOne
      hAcbMul hArfGetMag hMagMax hKrawczyk hOverlaps hAcbSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_swap_elem_wp Γ hScrAlloc hAcbSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, qqbar_roots_fmpq_poly_wp Γ hAllocZp hToSqfree hScrAlloc hRealCert
      hAberth hCertReal hAcbSet hQqbarInit hFitLen hSimplify hCmpOrd hSwap⟩,
    trivial⟩

#assert_std3 qqbar_cmp_root_order_wp
#assert_std3 qqbar_fmpq_poly_to_sqfree_z_wp
#assert_std3 qqbar_cauchy_bound_pow2_wp
#assert_std3 qqbar_eval_zpoly_sgn_wp
#assert_std3 qqbar_sturm_build_wp
#assert_std3 qqbar_sturm_var_wp
#assert_std3 qqbar_br_mid_wp
#assert_std3 qqbar_pull_endpoint_wp
#assert_std3 qqbar_bisect_refine_real_wp
#assert_std3 qqbar_sturm_push_wp
#assert_std3 qqbar_sturm_isolate_dfs_wp
#assert_std3 qqbar_roots_fmpq_poly_real_cert_wp
#assert_std3 qqbar_aberth_isolate_all_wp
#assert_std3 qqbar_swap_elem_wp
#assert_std3 qqbar_roots_fmpq_poly_wp
#assert_std3 flintQqbarRoots_allFns_wf
#assert_std3 flintQqbarRootsFullSpecs_sigs
#assert_std3 flintQqbarRootsSegCert

end

end LeanQbe.T.Examples.Flint.Proofs
