/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Query.Src.RurCheck
public import LeanQbe.T.Examples.BRep.Query.Spec.RurCheck
public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.AcbFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsUnit
public import LeanQbe.T.Examples.Flint.Proofs.RurCert
public import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckMath
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckSignWp
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckD5Wp
import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckWp
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp

/-!
# Closed Whole-Module `ModuleOk` & `QbeUnit` for Proof-Carrying RUR Verifier (`339` Fns)
  (`BRep/Query/Proofs/RurCheckUnit.lean`)

Packages all `13` verified Extended C0 functions in `BRep/Query/Src/RurCheck.lean` together with
their closed FLINT `qqbar_roots` dependency stack (`flintQqbarRootsMod`, `326` functions) into:
1. `brepRurCheckSegCert`: reusable `Γ`-parametric segment certificate for all `13` RUR functions.
2. `brepRurCheckMod` & `brepRurCheckMod_ok : ModuleOk brepRurCheckModEnv brepRurCheckMod`:
   unconditional closed **`339`-function** (`326` `flintQqbarRootsMod` + `13` `brepRurCheck_fns`;
   `0` externs, `0` exits, strictly acyclic via `Module.checkAcyclicTrie`, `<= std3`, `0 sorry`)
   verification unit ready for dual-arch `Amd64` + `Arm64` `Realization byteSem`.
3. `brepRurCheckUnit : QbeUnit`: verified arch-free `QbeUnit`.
4. `brepRurCheckUnit_root_sound_rurCert`: end-to-end semantic soundness corollary lifting
   `brep_rur_check_root`'s `rc = 1` result inside `brepRurCheckUnit` directly to
   `Flint.Proofs.SatisfiesSemiAlg` over `RurMPoly` / `RurIneq` / `evalQPolyReal`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Query.Src.RurCheck
open LeanQbe.T.Examples.BRep.Query.Spec

/-! ## 1. Private `ModuleOk` → `SegCert` Lifting & Dependency Accessors -/

private theorem rur_ofTable_le_of_sat {Γ : Env} :
    ∀ {tbl : List SpecEntry}, Γ.Sat tbl →
      ∀ f as bs xs m Q X, Env.ofTable tbl f as bs xs m Q X → Γ f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | e :: es, hSat, f, as, bs, xs, m, Q, X, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, he⟩ | ⟨_, hrest⟩
    · exact hSat e (List.mem_cons_self ..) xs m Q X he
    · exact rur_ofTable_le_of_sat (fun e' he' => hSat e' (List.mem_cons_of_mem _ he'))
        f as bs xs m Q X hrest

private theorem rur_tableImpl_of_moduleOk_aux {Γ : Env} {tblAll : List SpecEntry} {M : Module}
    (hOk : ModuleOk (Env.ofTable tblAll) M)
    (hndTbl : (tblAll.map SpecEntry.name).Nodup)
    (hLe : ∀ g as bs xs m Q X, Env.ofTable tblAll g as bs xs m Q X → Γ g as bs xs m Q X) :
    ∀ (pre fs : List Fn) (es : List SpecEntry),
      M.fns = pre ++ fs →
      (∀ e ∈ es, e ∈ tblAll) →
      es.map SpecEntry.sig = fs.map Fn.sig →
      TableImpl Γ fs es
  | _, [], [], _, _, _ => trivial
  | _, _ :: _, [], _, _, hsigs => by simp at hsigs
  | _, [], _ :: _, _, _, hsigs => by simp at hsigs
  | pre, fn :: fs, e :: es, hsplit, hsub, hsigs => by
    simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig, Prod.mk.injEq] at hsigs
    rcases hsigs with ⟨⟨hnm, has, hrs⟩, hsigs'⟩
    have hMem : e ∈ tblAll := hsub e (List.mem_cons_self ..)
    have hFnOk := hOk.fnsOk pre fn fs hsplit
    refine ⟨⟨⟨hnm, has, hrs⟩, fun xs m Q X hs => ?_⟩,
      rur_tableImpl_of_moduleOk_aux hOk hndTbl hLe (pre ++ [fn]) fs es
        (by simpa [List.append_assoc] using hsplit)
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hsigs'⟩
    cases e with
    | mk enm eas ers espec eno =>
      dsimp only at hnm has hrs hs ⊢
      subst hnm; subst has; subst hrs
      have hOf : Env.ofTable tblAll fn.name fn.as fn.rs xs m Q X :=
        Env.ofTable_of_mem hMem hndTbl hs
      exact wp_env_mono hLe (fn.body Val Cont xs) m (hFnOk.2.2 xs m Q X hOf)

private theorem rur_segCert_of_moduleOk {M : Module} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hOk : ModuleOk (Env.ofTable tbl) M) :
    SegCert [] M.fns tbl := by
  intro Γ _ hOwn
  have hndFns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk.nodup).1
  have hndTbl : (tbl.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq hsigs]; exact hndFns
  exact rur_tableImpl_of_moduleOk_aux hOk hndTbl (rur_ofTable_le_of_sat hOwn)
    [] M.fns tbl rfl (fun _ h => h) hsigs

private theorem rur_has_or_right {Γ : Env} {ts : List SpecEntry} (h : Γ.Sat ts) (i : Nat)
    {nm : Sym} {as rs : List Ty} {S1 S2 : Spec as rs}
    (hi : ts[i]? = some ⟨nm, as, rs, S1.or S2, false⟩) : Γ.Has nm S2 :=
  (Env.Sat.has_of_noExit_false h (List.mem_of_getElem? hi) rfl).of_le Spec.le_or_right

/-! ## 2. Exposed Dependency Table, `13`-Fn Segment Certificate, & Closed `339`-Fn Module -/

/-- Exact FLINT dependency specification table required by `brepRurCheck_fns`. -/
@[expose] public def brepRurCheckDepSpecs : List SpecEntry :=
  fmpqMatBigNumOomSpecs ++
  flintFmpzPolyQqbarSpecs ++
  flintFmpqPolyFullSpecs ++
  flintArbFullSpecs ++
  flintAcbFullSpecs ++
  flintQqbarFullSpecs

public theorem brepRurCheck_allFns_wf : AllFns Fn.Wf brepRurCheck_fns := by
  simp only [AllFns, brepRurCheck_fns]
  exact ⟨brep_rur_br_cmp_wf, brep_rur_eval_fmpq_poly_rat_wf, brep_rur_check_ivt_wf,
    brep_rur_d5_decide_wf, brep_rur_eval_sgn_wf, brep_nf_prim_sgn_wf,
    brep_rur_mul_mod_wf, brep_rur_pow_mod_wf, brep_rur_compose_term_mod_wf,
    brep_rur_compose_poly_mod_wf, brep_rur_check_eqs_wf, brep_rur_check_ineqs_wf,
    brep_rur_check_root_wf, trivial⟩

public theorem brepRurCheckSpecs_sigs :
    brepRurCheckSpecs.map SpecEntry.sig = brepRurCheck_fns.map Fn.sig := rfl

/-- Reusable `Γ`-parametric segment certificate for ALL `13` functions in `brepRurCheck_fns`
(`<= std3`, `0 sorry`). -/
public theorem brepRurCheckSegCert :
    SegCert brepRurCheckDepSpecs brepRurCheck_fns brepRurCheckSpecs := by
  intro Γ hDeps hOwn
  have hPreQb := hDeps.left; have hQq := hDeps.right
  have hPreAcb := hPreQb.left; have hAcb := hPreQb.right
  have hPreArb := hPreAcb.left; have hArb := hPreAcb.right
  have hPreQp := hPreArb.left; have hQp := hPreArb.right
  have hBnMat := hPreQp.left; have hZpQq := hPreQp.right
  have hBnOom : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hBnMat
  have hBn : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBnOom
  have hBi : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs hBn
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hZpQq
  have hIsNeg := has_bi_is_neg hBi
  have hBiCmp := has_bi_cmp hBi
  have hBiMul := has_bi_mul_oom hBnOom
  have hBrFromI64 := has_br_from_i64_oom hBnMat
  have hBrNorm := has_br_normalize_oom hBnOom
  have hAlloc := has_fmpz_poly_arena_alloc hZpFull
  have hEvalFmpq : Γ.Has "fmpz_poly_evaluate_fmpq" QqbarRootsDeps.fmpzPolyEvaluateFmpqCapSpec :=
    rur_has_or_right hZpQq 29 rfl
  have hAllocTmp := has_fmpq_poly_alloc_temp hQp
  have hZero := has_fmpq_poly_zero hQp
  have hOne := has_fmpq_poly_one hQp
  have hIsZero : Γ.Has "fmpq_poly_is_zero" fmpqPolyIsZeroSpec :=
    Env.Sat.has_of_noExit_false
      (e := ⟨"fmpq_poly_is_zero", [i64], [i64], fmpqPolyIsZeroSpec, false⟩)
      hQp (by simp [flintFmpqPolyFullSpecs]) rfl
  have hSet := has_fmpq_poly_set hQp
  have hAdd := has_fmpq_poly_add_cap hQp
  have hMul := has_fmpq_poly_mul_cap hQp
  have hDivrem := has_fmpq_poly_divrem_cap hQp
  have hRem := has_fmpq_poly_rem_cap hQp
  have hXgcd := has_fmpq_poly_xgcd_cap hQp
  have hScaleFrac := has_fmpq_poly_scale_frac hQp
  have hAcbSet := has_acb_set_disj hAcb
  have hArbPos := has_arb_is_positive hArb
  have hArbNeg := has_arb_is_negative hArb
  have hEvalAcb := has_qqbar_eval_poly_acb hQq
  have hRefine := has_qqbar_refine_enclosure hQq
  have hBrCmp : Γ.Has "brep_rur_br_cmp" brepRurBrCmpSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_br_cmp", as := [i64, i64, i64], rs := [i64],
              spec := brepRurBrCmpSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hEvalRat : Γ.Has "brep_rur_eval_fmpq_poly_rat" brepRurEvalFmpqPolyRatSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_eval_fmpq_poly_rat", as := [i64, i64, i64, i64], rs := [i64],
              spec := brepRurEvalFmpqPolyRatSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hCheckIvt : Γ.Has "brep_rur_check_ivt" brepRurCheckIvtSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_check_ivt", as := [i64, i64], rs := [i64],
              spec := brepRurCheckIvtSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hDecide : Γ.Has "brep_rur_d5_decide" brepRurD5DecideSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_d5_decide", as := [i64, i64, i64, i64, i64], rs := [i64],
              spec := brepRurD5DecideSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hEvalSgn : Γ.Has "brep_rur_eval_sgn" brepRurEvalSgnSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_eval_sgn", as := [i64, i64, i64, i64, i64], rs := [i64],
              spec := brepRurEvalSgnSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hPrimSgn : Γ.Has "brep_nf_prim_sgn" brepNfPrimSgnSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_nf_prim_sgn", as := [i64, i64, i64, i64, i64], rs := [i64],
              spec := brepNfPrimSgnSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hMulMod : Γ.Has "brep_rur_mul_mod" brepRurMulModSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_mul_mod", as := [i64, i64, i64, i64, i64], rs := [i64],
              spec := brepRurMulModSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hPowMod : Γ.Has "brep_rur_pow_mod" brepRurPowModSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_pow_mod", as := [i64, i64, i64, i64, i64], rs := [i64],
              spec := brepRurPowModSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hTermMod : Γ.Has "brep_rur_compose_term_mod" brepRurComposeTermModSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_compose_term_mod", as := [i64, i64, i64, i64, i64, i64],
              rs := [i64], spec := brepRurComposeTermModSpec })
      hOwn (by simp [brepRurCheckSpecs]) rfl
  have hCompPoly : Γ.Has "brep_rur_compose_poly_mod" brepRurComposePolyModSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_compose_poly_mod", as := [i64, i64, i64, i64, i64, i64],
              rs := [i64], spec := brepRurComposePolyModSpec })
      hOwn (by simp [brepRurCheckSpecs]) rfl
  have hCheckEqs : Γ.Has "brep_rur_check_eqs" brepRurCheckEqsSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_check_eqs", as := [i64, i64, i64], rs := [i64],
              spec := brepRurCheckEqsSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  have hCheckIneqs : Γ.Has "brep_rur_check_ineqs" brepRurCheckIneqsSpec :=
    Env.Sat.has_of_noExit_false
      (e := { name := "brep_rur_check_ineqs", as := [i64, i64, i64, i64], rs := [i64],
              spec := brepRurCheckIneqsSpec }) hOwn (by simp [brepRurCheckSpecs]) rfl
  simp only [TableImpl, brepRurCheck_fns, brepRurCheckSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_br_cmp_wp Γ hBiMul hBiCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_eval_fmpq_poly_rat_wp Γ hBrFromI64 hAlloc hEvalFmpq hBiMul hBrNorm⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_check_ivt_wp Γ hBrCmp hAlloc hEvalRat hIsNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_d5_decide_wp Γ hAlloc hAcbSet hArbPos hArbNeg hEvalAcb hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_eval_sgn_wp Γ hIsNeg hAlloc hAcbSet hArbPos hArbNeg hEvalAcb
      hRefine⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_nf_prim_sgn_wp Γ hAllocTmp hRem hIsZero hXgcd hDivrem hDecide hEvalSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_mul_mod_wp Γ hAllocTmp hMul hRem⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_pow_mod_wp Γ hOne hAllocTmp hMulMod hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_compose_term_mod_wp Γ hOne hAllocTmp hPowMod hMulMod hSet
      hScaleFrac⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_compose_poly_mod_wp Γ hZero hAllocTmp hTermMod hAdd hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_check_eqs_wp Γ hAllocTmp hCompPoly hIsZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_check_ineqs_wp Γ hAllocTmp hAlloc hCompPoly hPrimSgn⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_rur_check_root_wp Γ hCheckIvt hCheckEqs hCheckIneqs⟩,
    trivial⟩

/-- Closed self-contained `339`-function QBE `Module` (`326` `flintQqbarRootsMod` + `13`
`brepRurCheck_fns`; `0` externs, `0` exits, strictly acyclic). -/
@[expose] public def brepRurCheckMod : Module :=
  { fns := flintQqbarRootsMod.fns ++ brepRurCheck_fns, externs := [], exits := [] }

/-- Closed `339`-row specification table for `brepRurCheckMod`. -/
@[expose] public def brepRurCheckModSpecs : List SpecEntry :=
  flintQqbarRootsModSpecs ++ brepRurCheckSpecs

/-- Closed `339`-function specification environment for `brepRurCheckMod`. -/
@[expose] public def brepRurCheckModEnv : Env :=
  Env.ofTable brepRurCheckModSpecs

public theorem brepRurCheckMod_len : brepRurCheckMod.fns.length = 339 := by
  decide +kernel

public theorem brepRurCheckMod_checkAcyclicTrie :
    brepRurCheckMod.checkAcyclicTrie = true := by
  decide +kernel

public theorem brepRurCheckMod_allFns_wf : AllFns Fn.Wf brepRurCheckMod.fns :=
  AllFns.append flintQqbarRootsMod_allFns_wf brepRurCheck_allFns_wf

public theorem brepRurCheckMod_sigs :
    brepRurCheckModSpecs.map SpecEntry.sig = brepRurCheckMod.fns.map Fn.sig := by
  simp only [brepRurCheckModSpecs, brepRurCheckMod, List.map_append,
    flintQqbarRootsMod_sigs, brepRurCheckSpecs_sigs]

private theorem sat_rurDeps_of_qqbarRoots {Γ : Env} (h : Γ.Sat flintQqbarRootsModSpecs) :
    Γ.Sat brepRurCheckDepSpecs := by
  have hPreQr := h.left
  have hPreQp := hPreQr.left; have hQp := hPreQr.right
  have hPreQb := hPreQp.left; have hQb := hPreQp.right
  have hPreZp := hPreQb.left; have hZp := hPreQb.right
  have hPreAcb := hPreZp.left; have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left; have hArb := hPreAcb.right
  have hPreArf := hPreArb.left; have hQrBn := hPreArf.left
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hQbFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hQb
  exact ((((hBnMat.append hZp).append hQp).append hArb).append hAcb).append hQbFull

/-- Unconditional closed **`339`-function** `ModuleOk` for the Proof-Carrying RUR Root & D5
Primitive Sign Verifier (`326` `flintQqbarRootsMod` + `13` `brepRurCheck_fns`; `0` externs,
`0` exits, strictly acyclic, `<= std3`, `0 sorry`). -/
public theorem brepRurCheckMod_ok :
    ModuleOk brepRurCheckModEnv brepRurCheckMod := by
  refine ModuleOk.ofCanonicalTrie brepRurCheckMod_checkAcyclicTrie
    brepRurCheckMod_allFns_wf (names_eq_of_sigs_eq brepRurCheckMod_sigs)
    (fun Γ hSat => ?_)
  have hQr : Γ.Sat flintQqbarRootsModSpecs := hSat.left
  have hRur : Γ.Sat brepRurCheckSpecs := hSat.right
  have hBase := rur_segCert_of_moduleOk flintQqbarRootsMod_sigs flintQqbarRootsMod_ok
    Γ (Env.Sat.nil Γ) hQr
  have hCheck := brepRurCheckSegCert Γ (sat_rurDeps_of_qqbarRoots hQr) hRur
  exact TableImpl.append_sigs hBase flintQqbarRootsMod_sigs hCheck

/-- Unconditional verified arch-free `QbeUnit` for `RurCheck` (`339` functions, dual-arch
`Amd64` + `Arm64` `Realization byteSem` ready). -/
@[expose] public def brepRurCheckUnit : QbeUnit :=
  ⟨brepRurCheckMod, brepRurCheckModEnv, brepRurCheckMod_ok⟩

/-- End-to-end closed-unit soundness theorem extracted directly from `brepRurCheckUnit.modOk`:
evaluating `brep_rur_check_root.body` in the verified `339`-function environment
`brepRurCheckUnit.env` satisfies `Func.wp`, and whenever it returns `rc = 1#64` (`BREP_RUR_OK`),
the postcondition directly receives a certified `Flint.Proofs.RurCert` exact real root
`θ ∈ [F.lo, F.hi]` with `evalQPolyReal F.minPoly θ = 0` and `SatisfiesSemiAlg` over `RurMPoly`
and `RurIneq`. -/
public theorem brepRurCheckUnit_root_sound_rurCert
    (qctxPtr nfPtr certPtr maxPrec : Val i64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (st : PoolState) (ar : ArenaState) (scrPtr : BitVec 64) (scrCap : Nat)
    (F : RurFieldModel) (eqs : List RurPolyModel) (ineqs : List RurIneqModel)
    (coords : List FmpqPoly) (R : Mem 64 → Prop)
    (hStWf : st.Wf) (hArWf : ar.Wf)
    (hScrPos : 0 < scrPtr.toNat) (hScrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hIso : RurFieldIsolates F)
    (hm : (QqbarCtxAt qctxPtr st ar scrPtr scrCap ⋆ BrepRurFieldAt st nfPtr F ⋆
      BrepRurCertAt st certPtr eqs ineqs coords ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64 ∨ rc = 2#64 ∨ rc = 3#64) →
      st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 →
        ∃ (hEqVars : ∀ fj ∈ eqs, rurPolyVarsOk coords.length fj)
          (hIqVars : ∀ iq ∈ ineqs, rurPolyVarsOk coords.length iq.poly)
          (θ : CReal),
          CReal.ofRat F.lo ≤ θ ∧ θ ≤ CReal.ofRat F.hi ∧
          evalQPolyReal F.minPoly θ = 0 ∧
          SatisfiesSemiAlg
            (rurEqsToRurCert coords.length eqs hEqVars)
            (rurIneqsToRurCert coords.length ineqs hIqVars)
            (fun i => evalQPolyReal (rurCoordsToFn coords i) θ)) →
      (QqbarCtxAt qctxPtr st' ar' scrPtr scrCap ⋆ BrepRurFieldAt st' nfPtr F ⋆
       BrepRurCertAt st' certPtr eqs ineqs coords ⋆ R) m' →
      Q (rc, ()) m') :
    Func.wp brepRurCheckUnit.env brep_rur_check_root.body
      (qctxPtr, nfPtr, certPtr, maxPrec, ()) m Q X := by
  have hSplit : brepRurCheckUnit.mod.fns =
      (flintQqbarRootsMod.fns ++
        [brep_rur_br_cmp, brep_rur_eval_fmpq_poly_rat, brep_rur_check_ivt,
         brep_rur_d5_decide, brep_rur_eval_sgn, brep_nf_prim_sgn,
         brep_rur_mul_mod, brep_rur_pow_mod, brep_rur_compose_term_mod,
         brep_rur_compose_poly_mod, brep_rur_check_eqs, brep_rur_check_ineqs]) ++
      brep_rur_check_root :: [] := by
    simp [brepRurCheckUnit, brepRurCheckMod, brepRurCheck_fns, List.append_assoc]
  have hFnOk := brepRurCheckUnit.modOk.fnsOk _ brep_rur_check_root [] hSplit
  have hndTbl : (brepRurCheckModSpecs.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq brepRurCheckMod_sigs]
    exact (List.nodup_append.mp brepRurCheckUnit.modOk.nodup).1
  have hMem : (⟨"brep_rur_check_root", [i64, i64, i64, i64], [i64],
      brepRurCheckRootSpec, false⟩ : SpecEntry) ∈ brepRurCheckModSpecs := by
    simp [brepRurCheckModSpecs, brepRurCheckSpecs]
  have hEnv : brepRurCheckUnit.env brep_rur_check_root.name brep_rur_check_root.as
      brep_rur_check_root.rs (qctxPtr, nfPtr, certPtr, maxPrec, ()) m Q X := by
    change Env.ofTable brepRurCheckModSpecs "brep_rur_check_root" [i64, i64, i64, i64] [i64]
      (qctxPtr, nfPtr, certPtr, maxPrec, ()) m Q X
    refine Env.ofTable_of_mem hMem hndTbl ?_
    refine ⟨st, ar, scrPtr, scrCap, F, eqs, ineqs, coords, R,
      hStWf, hArWf, hScrPos, hScrFit, hIso, hm, ?_⟩
    intro rc st' ar' m' hRc hSt' hStExt hAr' hArExt hCert hm'
    refine hQ rc st' ar' m' hRc hSt' hStExt hAr' hArExt (fun h1 => ?_) hm'
    rcases hCert h1 with ⟨_, hBr, hEqs, hIneqs⟩
    exact ⟨fun fj h => (hEqs fj h).1, fun iq h => (hIneqs iq h).1,
      rur_check_root_sound_rurCert hIso hBr hEqs hIneqs⟩
  exact hFnOk.2.2 (qctxPtr, nfPtr, certPtr, maxPrec, ()) m Q X hEnv

/-! ## 3. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 brepRurCheckDepSpecs
#assert_std3 brepRurCheck_allFns_wf
#assert_std3 brepRurCheckSpecs_sigs
#assert_std3 brepRurCheckSegCert
#assert_std3 brepRurCheckMod
#assert_std3 brepRurCheckModSpecs
#assert_std3 brepRurCheckModEnv
#assert_std3 brepRurCheckMod_len
#assert_std3 brepRurCheckMod_checkAcyclicTrie
#assert_std3 brepRurCheckMod_allFns_wf
#assert_std3 brepRurCheckMod_sigs
#assert_std3 brepRurCheckMod_ok
#assert_std3 brepRurCheckUnit
#assert_std3 brepRurCheckUnit_root_sound_rurCert

namespace RurCheckUnitKit

open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit

public theorem sat_of_sub {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat s2) (hSub : ∀ e, e ∈ s1 → e ∈ s2) : Γ.Sat s1 :=
  fun e he => h e (hSub e he)
public theorem sat_rurDeps_of_qqbarRoots_comb {Γ : Env} (h : Γ.Sat flintQqbarRootsModSpecs) :
    Γ.Sat brepRurCheckDepSpecs := by
  have hPreQr := h.left
  have hPreQp := hPreQr.left; have hQp := hPreQr.right
  have hPreQb := hPreQp.left; have hQb := hPreQp.right
  have hPreZp := hPreQb.left; have hZp := hPreQb.right
  have hPreAcb := hPreZp.left; have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left; have hArb := hPreAcb.right
  have hPreArf := hPreArb.left; have hQrBn := hPreArf.left
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hQbFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hQb
  exact ((((hBnMat.append hZp).append hQp).append hArb).append hAcb).append hQbFull
public theorem tableImpl_of_moduleOk_aux {Γ : Env} {tblAll : List SpecEntry} {M : Module}
    (hOk : ModuleOk (Env.ofTable tblAll) M)
    (hndTbl : (tblAll.map SpecEntry.name).Nodup)
    (hLe : ∀ g as bs xs m Q X, Env.ofTable tblAll g as bs xs m Q X → Γ g as bs xs m Q X) :
    ∀ (pre fs : List Fn) (es : List SpecEntry),
      M.fns = pre ++ fs →
      (∀ e ∈ es, e ∈ tblAll) →
      es.map SpecEntry.sig = fs.map Fn.sig →
      TableImpl Γ fs es
  | _, [], [], _, _, _ => trivial
  | _, _ :: _, [], _, _, hsigs => by simp at hsigs
  | _, [], _ :: _, _, _, hsigs => by simp at hsigs
  | pre, fn :: fs, e :: es, hsplit, hsub, hsigs => by
    simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig, Prod.mk.injEq] at hsigs
    rcases hsigs with ⟨⟨hnm, has, hrs⟩, hsigs'⟩
    have hMem : e ∈ tblAll := hsub e (List.mem_cons_self ..)
    have hFnOk := hOk.fnsOk pre fn fs hsplit
    refine ⟨⟨⟨hnm, has, hrs⟩, fun xs m Q X hs => ?_⟩,
      tableImpl_of_moduleOk_aux hOk hndTbl hLe (pre ++ [fn]) fs es
        (by simpa [List.append_assoc] using hsplit)
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hsigs'⟩
    cases e with
    | mk enm eas ers espec eno =>
      dsimp only at hnm has hrs hs ⊢
      subst hnm; subst has; subst hrs
      have hOf : Env.ofTable tblAll fn.name fn.as fn.rs xs m Q X :=
        Env.ofTable_of_mem hMem hndTbl hs
      exact wp_env_mono hLe (fn.body Val Cont xs) m (hFnOk.2.2 xs m Q X hOf)
public theorem segCert_of_moduleOk {M : Module} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hOk : ModuleOk (Env.ofTable tbl) M) :
    SegCert [] M.fns tbl := by
  intro Γ _ hOwn
  have hndFns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk.nodup).1
  have hndTbl : (tbl.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq hsigs]; exact hndFns
  exact tableImpl_of_moduleOk_aux hOk hndTbl (rur_ofTable_le_of_sat hOwn)
    [] M.fns tbl rfl (fun _ h => h) hsigs

end RurCheckUnitKit

end LeanQbe.T.Examples.BRep.Query.Proofs
