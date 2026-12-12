/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarDepsBridge
public import LeanQbe.T.Examples.Flint.Proofs.QqbarModule
public import LeanQbe.T.Examples.Flint.Proofs.RealTrans
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Examples.Flint.Proofs.ArfOom
import LeanQbe.T.Examples.Flint.Proofs.ArbModule
import LeanQbe.T.Examples.Flint.Proofs.AcbModule
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyModule
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyModule
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsModule
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for FLINT `qqbar_roots` (`326` Fns)
(`Flint/Proofs/QqbarRootsUnit.lean`)

Closes `flintQqbarRootsSegCert` by discharging all `8` rows of `qqbarRootsExtraDepSpecs`
directly against the verified lower Flint modules (`fmpqMatBigNumOomSpecs` + inline no-OOM
on `bi_from_i64`, and `flintFmpzPolyQqbarSpecs`), yielding:
* `flintQqbarRootsMod_ok : ModuleOk flintQqbarRootsModEnv flintQqbarRootsMod` (`326` functions:
  `40` `BigNum` + `30` `Mag` + `32` `Arf` + `44` `Arb` + `32` `Acb` + `36` `FmpzPoly` + `75`
  `Qqbar` + `22` `FmpqPoly` + `15` `QqbarRoots`; `0` externs, `0` exits, strictly acyclic).
* `flintQqbarRootsUnit : QbeUnit` and `@[interp_realization] flintQqbarRootsInterpReal`.
* `flintQqbarRootsExports`: canonical `6`-symbol export list matching
  `scripts/manifests/flint_native.json`'s `FlintQqbarRoots.exports` verbatim.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Src.Arb
open LeanQbe.T.Examples.Flint.Src.Acb
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec

@[expose] public section

/-- `16`-row `biCore` spec table extending `biCoreOomSpecs` on `bi_from_i64` with the inline
no-OOM contract `QqbarRootsDeps.biFromI64InlineOomSpec`. -/
def qqbarRootsBiCoreSpecs : List SpecEntry :=
  [ ⟨"bi_pool_init", [i64, i64, i64, i64], [i64], biPoolInitSpec, false⟩
  , ⟨"bi_is_neg", [i64, i64], [i64], biIsNegSpec, false⟩
  , ⟨"bi_limb_len", [i64, i64], [i64], biLimbLenSpec, false⟩
  , ⟨"bi_unpack_mag", [i64, i64, i64], [i64], biUnpackMagSpec, false⟩
  , ⟨"bi_from_mag1", [i64, i64, i64], [i64], biFromMag1Spec.or biFromMag1OomSpec, false⟩
  , ⟨"bi_pack_limbs", [i64, i64, i64, i64], [i64], biPackLimbsSpec.or biPackLimbsOomSpec, false⟩
  , ⟨"bi_from_i64", [i64, i64], [i64],
      (biFromI64Spec.or biFromI64OomSpec).or QqbarRootsDeps.biFromI64InlineOomSpec, false⟩
  , ⟨"bi_cmp_pool_mag", [i64, i64, i64, i64], [i64], biCmpPoolMagSpec, false⟩
  , ⟨"bi_cmp", [i64, i64, i64], [i64], biCmpSpec, false⟩
  , ⟨"bi_neg", [i64, i64], [i64], biNegSpec.or biNegOomSpec, false⟩
  , ⟨"bi_add_core", [i64, i64, i64, i64], [i64], biAddCoreSpec.or biAddCoreOomSpec, false⟩
  , ⟨"bi_add", [i64, i64, i64], [i64], biAddSpec.or biAddOomSpec, false⟩
  , ⟨"bi_sub", [i64, i64, i64], [i64], biSubSpec.or biSubOomSpec, false⟩
  , ⟨"bi_mul", [i64, i64, i64], [i64], biMulSpec.or biMulOomSpec, false⟩
  , ⟨"bi_divmod", [i64, i64, i64, i64], [i64], biDivModSpec.or biDivModOomSpec, false⟩
  , ⟨"bi_gcd", [i64, i64, i64], [i64], biGcdSpec.or biGcdOomSpec, false⟩ ]

/-- `40`-row closed `BigNum` spec table extending `fmpqMatBigNumOomSpecs` with inline no-OOM on
`bi_from_i64`. -/
def qqbarRootsBigNumSpecs : List SpecEntry :=
  limbPrimSpecs ++ qqbarRootsBiCoreSpecs ++ fmpqMatBrCoreOomSpecs

/-- Closed `326`-row specification table for `flintQqbarRootsMod`. -/
def flintQqbarRootsModSpecs : List SpecEntry :=
  qqbarRootsBigNumSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
    flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs ++ flintQqbarModuleSpecs ++
    flintFmpqPolyFullSpecs ++ flintQqbarRootsFullSpecs

/-- Closed `326`-function specification environment for `flintQqbarRootsMod`. -/
abbrev flintQqbarRootsModEnv : Env := Env.ofTable flintQqbarRootsModSpecs

end

private theorem sat_cons_same_qr {Γ : Env} {e : SpecEntry} {xs ys : List SpecEntry}
    (htl : Γ.Sat xs → Γ.Sat ys) (h : Γ.Sat (e :: xs)) : Γ.Sat (e :: ys) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact h a (List.mem_cons_self ..)
  · exact htl (fun b hb => h b (List.mem_cons_of_mem _ hb)) a ha'

private theorem sat_cons_or_left_qr {Γ : Env} {nm : Sym} {as rs : List Ty} {S1 S2 : Spec as rs}
    {xs ys : List SpecEntry}
    (htl : Γ.Sat xs → Γ.Sat ys)
    (h : Γ.Sat (⟨nm, as, rs, S1.or S2, false⟩ :: xs)) :
    Γ.Sat (⟨nm, as, rs, S1, false⟩ :: ys) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha'
  · exact (Env.Sat.has_of_noExit_false h (List.mem_cons_self ..) rfl).of_le Spec.le_or_left
  · exact htl (fun b hb => h b (List.mem_cons_of_mem _ hb)) a ha'

private theorem sat_fmpqMat_of_qrBigNum {Γ : Env} (h : Γ.Sat qqbarRootsBigNumSpecs) :
    Γ.Sat fmpqMatBigNumOomSpecs := by
  have h12 := h.left
  have hBr := h.right
  have hLimb := h12.left
  have hBi := h12.right
  have hBi' : Γ.Sat biCoreOomSpecs := by
    revert hBi
    dsimp only [qqbarRootsBiCoreSpecs, biCoreOomSpecs]
    repeat (first | exact id | refine sat_cons_same_qr ?_ | refine sat_cons_or_left_qr ?_)
  exact (hLimb.append hBi').append hBr

private theorem bi_from_i64_inline_oom_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hMag1Oom : Γ.Has "bi_from_mag1" biFromMag1OomSpec) :
    ∀ xs m Q X, QqbarRootsDeps.biFromI64InlineOomSpec xs m Q X →
      Func.wp Γ bi_from_i64.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  by_cases hi : isInlineInt x.toInt
  · unfold Func.wp bi_from_i64 bi_from_i64_body
    wp_unfold; constructor
    · intro _
      have henc := bv64_ofNat_lt_2_62_encode hi
      have hne0 : encodeInline x.toInt ≠ 0#64 := by
        intro h0
        have hlsb : ((x <<< 1#64) ||| 1#64).getLsbD 0 = true := by simp
        rw [henc, h0] at hlsb
        simp at hlsb
      change Q ((x <<< 1#64) ||| 1#64, ()) m; rw [henc]
      exact hQ (encodeInline x.toInt) st m hwf (PoolState.Extends.refl st)
        (fun _ => ⟨hne0, Or.inl ⟨hi, rfl⟩⟩) (Or.inr (Or.inl ⟨hi, rfl⟩)) hm
    · intro hge
      have hlt : (x + 0x4000000000000000#64).toNat < (0x8000000000000000#64).toNat :=
        (bv64_inline_check x).mpr hi
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge
      exact absurd hlt hge
  · exact bi_from_i64_oom_wp Γ hMag1 hMag1Oom (pool, x, ()) m Q X
      ⟨st, R, hwf, hm, fun res st' m' hwf' hExt hres hm' =>
        hQ res st' m' hwf' hExt (fun h => absurd h hi) hres hm'⟩

private theorem qqbarRootsBigNumSpecs_sigs :
    qqbarRootsBigNumSpecs.map SpecEntry.sig = bigNumMod.fns.map Fn.sig := rfl

private theorem qqbarRootsBigNumSegCert :
    SegCert [] bigNumMod.fns qqbarRootsBigNumSpecs := by
  intro Γ hDeps hOwn
  have hMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hOwn
  have hBaseImpl : TableImpl Γ bigNumMod.fns fmpqMatBigNumOomSpecs :=
    fmpqMatBigNumOomSegCert Γ hDeps hMat
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hMat
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs (sat_bigNumSpecs_of_oom hBn)
  have hMag1 := has_bi_from_mag1 hBi
  have hMag1Oom := has_bi_from_mag1_oom hBn
  simp only [TableImpl, bigNumMod, biLimbPrims, biCore_fns, brCore_fns,
    qqbarRootsBigNumSpecs, fmpqMatBigNumOomSpecs, limbPrimSpecs, qqbarRootsBiCoreSpecs,
    biCoreOomSpecs, fmpqMatBrCoreOomSpecs, List.cons_append, List.nil_append] at hBaseImpl ⊢
  rcases hBaseImpl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h17.2 (bi_from_i64_inline_oom_wp Γ hMag1 hMag1Oom)⟩,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, trivial⟩

private theorem has_or_right_qr {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S1 S2 : Spec as rs}
    (hi : ts[i]? = some ⟨nm, as, rs, S1.or S2, false⟩) : Γ.Has nm S2 :=
  (Env.Sat.has_of_noExit_false h (List.mem_of_getElem? hi) rfl).of_le Spec.le_or_right

private theorem sat_extraDeps_of_qr {Γ : Env}
    (hQrBn : Γ.Sat qqbarRootsBigNumSpecs) (hPoly : Γ.Sat flintFmpzPolyQqbarSpecs) :
    Γ.Sat qqbarRootsExtraDepSpecs := by
  have hMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hBiInl : Γ.Has "bi_from_i64" QqbarRootsDeps.biFromI64InlineOomSpec :=
    has_or_right_qr hQrBn.left.right 6 rfl
  have hBrFrom : Γ.Has "br_from_i64" QqbarRootsDeps.brFromI64OomSpec :=
    has_br_from_i64_oom hMat
  have hBrAdd : Γ.Has "br_add" QqbarRootsDeps.brAddOomAliasSpec :=
    has_br_add_oom_alias hMat
  have hBrSub : Γ.Has "br_sub" QqbarRootsDeps.brSubOomAliasSpec :=
    has_br_sub_oom_alias hMat
  have hBrMul : Γ.Has "br_mul" QqbarRootsDeps.brMulOomAliasSpec :=
    has_br_mul_oom_alias hMat
  have hEval : Γ.Has "fmpz_poly_evaluate_fmpq" QqbarRootsDeps.fmpzPolyEvaluateFmpqCapSpec :=
    has_or_right_qr hPoly 29 rfl
  have hDeriv : Γ.Has "fmpz_poly_derivative" QqbarDeps.fmpzPolyDerivativeCapSpec :=
    has_or_right_qr hPoly 18 rfl
  have hGcd : Γ.Has "fmpz_poly_gcd" QqbarDeps.fmpzPolyGcdCapSpec :=
    has_or_right_qr hPoly 26 rfl
  intro e he
  simp only [qqbarRootsExtraDepSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hBiInl
  · exact hBrFrom
  · exact hBrAdd
  · exact hBrSub
  · exact hBrMul
  · exact hEval
  · exact hDeriv
  · exact hGcd

private theorem qrMod_mag_sigs :
    flintMagSpecs.map SpecEntry.sig = flintMag_fns.map Fn.sig := rfl

private theorem qrMod_arf_sigs :
    flintArfOomSpecs.map SpecEntry.sig = flintArf_fns.map Fn.sig := rfl

public section

theorem flintQqbarRootsMod_allFns_wf : AllFns Fn.Wf flintQqbarRootsMod.fns :=
  AllFns.append (AllFns.append flintQqbarMod_allFns_wf flintFmpqPoly_allFns_wf)
    flintQqbarRoots_allFns_wf

theorem flintQqbarRootsMod_sigs :
    flintQqbarRootsModSpecs.map SpecEntry.sig = flintQqbarRootsMod.fns.map Fn.sig := by
  simp only [flintQqbarRootsModSpecs, flintQqbarRootsMod, flintQqbarMod, List.map_append,
    qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs, qrMod_arf_sigs, flintArbFullSpecs_sigs,
    flintAcbFullSpecs_sigs, flintFmpzPolyQqbarSpecs_sigs, flintQqbarModuleSpecs_sigs,
    flintFmpqPolyFullSpecs_sigs, flintQqbarRootsFullSpecs_sigs]

theorem flintQqbarRootsMod_checkAcyclicTrie : flintQqbarRootsMod.checkAcyclicTrie = true := by
  decide +kernel

/-- Closed whole-module FrameCalc soundness for all `326` functions in `flintQqbarRootsMod`
(`40` `BigNum` + `30` `Mag` + `32` `Arf` + `44` `Arb` + `32` `Acb` + `36` `FmpzPoly` +
`75` `Qqbar` + `22` `FmpqPoly` + `15` `QqbarRoots`; `0` externs, `0` exits, strictly acyclic,
`<= std3`, `0` `sorry`). -/
theorem flintQqbarRootsMod_ok_of (hLaws : RealTransLaws) (hTrig : QqbarTrigLaws) :
    ModuleOk flintQqbarRootsModEnv flintQqbarRootsMod := by
  refine ModuleOk.ofCanonicalTrie flintQqbarRootsMod_checkAcyclicTrie flintQqbarRootsMod_allFns_wf
    (names_eq_of_sigs_eq flintQqbarRootsMod_sigs) (fun Γ hSat => ?_)
  have hPreQr := hSat.left
  have hQr := hSat.right
  have hPreQp := hPreQr.left
  have hQp := hPreQr.right
  have hPreQb := hPreQp.left
  have hQb := hPreQp.right
  have hPreZp := hPreQb.left
  have hZp := hPreQb.right
  have hPreAcb := hPreZp.left
  have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left
  have hArb := hPreAcb.right
  have hPreArf := hPreArb.left
  have hArf := hPreArb.right
  have hQrBn := hPreArf.left
  have hMag := hPreArf.right
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hBn : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBmOrig := hBn.append hMag
  have hBmaOrig := hBmOrig.append hArf
  have hBmaaOrig := hBmaOrig.append hArb
  have hQbDeps := ((((hBnMat.append hMag).append hArf).append hArb).append hAcb).append hZp
  have hZpFull := sat_fmpzPolyFullSpecs_of_qqbar hZp
  have hQbFull := sat_qqbarFullSpecs_of_module hQb
  have hQrDeps : Γ.Sat qqbarRootsUpstreamSpecs :=
    ((((((((hBn.append hMag).append hArf).append hArb).append hAcb).append hZpFull).append
      hQp).append hQbFull).append (sat_extraDeps_of_qr hQrBn hZp))
  have hS1 : (qqbarRootsBigNumSpecs ++ flintMagSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns).map Fn.sig := by
    simp only [List.map_append, qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs]
  have hS2 : (qqbarRootsBigNumSpecs ++ flintMagSpecs ++ flintArfOomSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns).map Fn.sig := by
    simp only [List.map_append, qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs, qrMod_arf_sigs]
  have hS3 : (qqbarRootsBigNumSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++
        flintArbFullSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns).map Fn.sig := by
    simp only [List.map_append, qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs, qrMod_arf_sigs,
      flintArbFullSpecs_sigs]
  have hS4 : (qqbarRootsBigNumSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++
        flintAcb_fns).map Fn.sig := by
    simp only [List.map_append, qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs, qrMod_arf_sigs,
      flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs]
  have hS5 : (qqbarRootsBigNumSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns).map Fn.sig := by
    simp only [List.map_append, qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs, qrMod_arf_sigs,
      flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs, flintFmpzPolyQqbarSpecs_sigs]
  have hS6 : (qqbarRootsBigNumSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs ++ flintQqbarModuleSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns ++ flintQqbar_fns).map Fn.sig := by
    simp only [List.map_append, qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs, qrMod_arf_sigs,
      flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs, flintFmpzPolyQqbarSpecs_sigs,
      flintQqbarModuleSpecs_sigs]
  have hS7 : (qqbarRootsBigNumSpecs ++ flintMagSpecs ++ flintArfOomSpecs ++ flintArbFullSpecs ++
        flintAcbFullSpecs ++ flintFmpzPolyQqbarSpecs ++ flintQqbarModuleSpecs ++
        flintFmpqPolyFullSpecs).map SpecEntry.sig =
      (bigNumMod.fns ++ flintMag_fns ++ flintArf_fns ++ flintArb_fns ++ flintAcb_fns ++
        flintFmpzPoly_fns ++ flintQqbar_fns ++ flintFmpqPoly_fns).map Fn.sig := by
    simp only [List.map_append, qqbarRootsBigNumSpecs_sigs, qrMod_mag_sigs, qrMod_arf_sigs,
      flintArbFullSpecs_sigs, flintAcbFullSpecs_sigs, flintFmpzPolyQqbarSpecs_sigs,
      flintQqbarModuleSpecs_sigs, flintFmpqPolyFullSpecs_sigs]
  have hMain :=
    TableImpl.append_sigs
      (TableImpl.append_sigs
        (TableImpl.append_sigs
          (TableImpl.append_sigs
            (TableImpl.append_sigs
              (TableImpl.append_sigs
                (TableImpl.append_sigs
                  (TableImpl.append_sigs
                    (qqbarRootsBigNumSegCert Γ (Env.Sat.nil Γ) hQrBn)
                    qqbarRootsBigNumSpecs_sigs
                    (flintMagSegCert_pub Γ (Env.Sat.nil Γ) hMag))
                  hS1
                  (flintArfOomSegCert Γ hBmOrig hArf))
                hS2
                (flintArbSegCert Γ hBmaOrig hArb))
              hS3
              (flintAcbSegCert hLaws Γ hBmaaOrig hAcb))
            hS4
            (flintFmpzPolyQqbarSegCert Γ hBnMat hZp))
          hS5
          (flintQqbarSegCert hTrig Γ hQbDeps hQb))
        hS6
        (flintFmpqPolySegCert Γ hBn hQp))
      hS7
      (flintQqbarRootsSegCert Γ hQrDeps hQr)
  simpa only [flintQqbarRootsMod, flintQqbarMod, flintAcbMod, flintQqbarRootsModSpecs,
    List.append_assoc] using hMain

/-- Unconditional closed `326`-function `ModuleOk` for FLINT `qqbar_roots` (`<= std3`, `0`
`sorry`). -/
theorem flintQqbarRootsMod_ok : ModuleOk flintQqbarRootsModEnv flintQqbarRootsMod :=
  flintQqbarRootsMod_ok_of (realTransLaws_of_ref realRefSpec) (qqbarTrigLaws_of_ref realRefSpec)

/-- Unconditional verified arch-free `QbeUnit` for FLINT `qqbar_roots` (`326` functions). -/
@[expose] def flintQqbarRootsUnit : QbeUnit :=
  ⟨flintQqbarRootsMod, flintQqbarRootsModEnv, flintQqbarRootsMod_ok⟩

/-- Registered verified interpreter realization for `flintQqbarRootsUnit`. -/
@[interp_realization]
public noncomputable def flintQqbarRootsInterpReal : InterpRealization flintQqbarRootsUnit :=
  InterpRealization.ofUnit flintQqbarRootsUnit rfl

/-- Canonical exported `qqbar_roots_*` entrypoints matching `scripts/manifests/flint_native.json`
verbatim for dual-arch `NativeFlintQqbarRoots` realization. -/
@[expose] def flintQqbarRootsExports : List Sym :=
  [ "qqbar_roots_fmpq_poly"
  , "qqbar_roots_fmpq_poly_real_cert"
  , "qqbar_add"
  , "qqbar_mul"
  , "qqbar_cmp_re"
  , "qqbar_cmp_im"
  ]

end

end LeanQbe.T.Examples.Flint.Proofs
