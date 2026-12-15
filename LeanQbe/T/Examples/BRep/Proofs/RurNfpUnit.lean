/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.RurNfpMod
public import LeanQbe.T.Examples.BRep.Query.Proofs.RurCheckUnit
public import LeanQbe.T.Examples.BRep.Proofs.NumFieldPrimUnit
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Combined Closed `349`-Fn `ModuleOk` & `QbeUnit` for `RurCheck` + `NumFieldPrim`
  (`BRep/Proofs/RurNfpUnit.lean`)

Composes the closed `326`-function `flintQqbarRootsMod` (`289` `flintQqbarMod` + `37`
`fmpq_poly`/`qqbar_roots`) with ALL `13` verified `RurCheck` functions (`brep_rur_*`,
`brep_nf_prim_sgn`) and ALL `10` verified `NumFieldPrim` D5 functions (`brep_nfp_*`) into ONE
closed **`349`-function** `QbeUnit`:
* `brepRurNfpMod := brepRurNfpSrcMod` (definitional equality for zero-cast prefix-reuse
  Strategy-A+ dual-arch `NativeBRepRurNfp` realization).
* `brepRurNfpMod_ok : ModuleOk brepRurNfpModEnv brepRurNfpMod` (`0` externs, `0` exits,
  strictly acyclic via `Module.checkAcyclicTrie`, `<= std3`, `0 sorry`).
* `brepRurNfpUnit : QbeUnit`: arch-free verified unit ready for `Amd64` + `Arm64`
  `Realization byteSem` exporting all `23` B-Rep RUR/D5 symbols.
* `brepRurNfpUnit_root_sound_rurCert`: end-to-end semantic soundness corollary lifting
  `brep_rur_check_root`'s `rc = 1` result inside `brepRurNfpUnit` directly to
  `Flint.Proofs.SatisfiesSemiAlg` over `RurMPoly` / `RurIneq` / `evalQPolyReal`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.NumFieldPrim
open LeanQbe.T.Examples.BRep.Src.RurNfpMod
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Query.Src.RurCheck
open LeanQbe.T.Examples.BRep.Query.Spec
open LeanQbe.T.Examples.BRep.Query.Proofs

/-! ## 1. Private `ModuleOk` → `SegCert` & Dependency Extraction Helpers -/

private theorem rurnfp_ofTable_le_of_sat {Γ : Env} :
    ∀ {tbl : List SpecEntry}, Γ.Sat tbl →
      ∀ f as bs xs m Q X, Env.ofTable tbl f as bs xs m Q X → Γ f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, h => False.elim h
  | e :: es, hSat, f, as, bs, xs, m, Q, X, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, he⟩ | ⟨_, hrest⟩
    · exact hSat e (List.mem_cons_self ..) xs m Q X he
    · exact rurnfp_ofTable_le_of_sat (fun e' he' => hSat e' (List.mem_cons_of_mem _ he'))
        f as bs xs m Q X hrest

private theorem rurnfp_tableImpl_of_moduleOk_aux {Γ : Env} {tblAll : List SpecEntry}
    {M : Module} (hOk : ModuleOk (Env.ofTable tblAll) M)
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
      rurnfp_tableImpl_of_moduleOk_aux hOk hndTbl hLe (pre ++ [fn]) fs es
        (by simpa [List.append_assoc] using hsplit)
        (fun e' he' => hsub e' (List.mem_cons_of_mem _ he')) hsigs'⟩
    cases e with
    | mk enm eas ers espec eno =>
      dsimp only at hnm has hrs hs ⊢
      subst hnm; subst has; subst hrs
      have hOf : Env.ofTable tblAll fn.name fn.as fn.rs xs m Q X :=
        Env.ofTable_of_mem hMem hndTbl hs
      exact wp_env_mono hLe (fn.body Val Cont xs) m (hFnOk.2.2 xs m Q X hOf)

private theorem rurnfp_segCert_of_moduleOk {M : Module} {tbl : List SpecEntry}
    (hsigs : tbl.map SpecEntry.sig = M.fns.map Fn.sig)
    (hOk : ModuleOk (Env.ofTable tbl) M) :
    SegCert [] M.fns tbl := by
  intro Γ _ hOwn
  have hndFns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hOk.nodup).1
  have hndTbl : (tbl.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq hsigs]; exact hndFns
  exact rurnfp_tableImpl_of_moduleOk_aux hOk hndTbl (rurnfp_ofTable_le_of_sat hOwn)
    [] M.fns tbl rfl (fun _ h => h) hsigs

private theorem sat_rurDeps_of_qqbarRoots_comb {Γ : Env} (h : Γ.Sat flintQqbarRootsModSpecs) :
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

private theorem sat_nfpDeps_of_qqbarRoots_comb {Γ : Env} (h : Γ.Sat flintQqbarRootsModSpecs) :
    Γ.Sat (bigNumSpecs ++ flintFmpzPolyFullSpecs ++ flintFmpqPolyFullSpecs ++
      flintArbFullSpecs ++ flintAcbFullSpecs ++ flintQqbarFullSpecs) := by
  have hPreQr := h.left
  have hPreQp := hPreQr.left; have hQp := hPreQr.right
  have hPreQb := hPreQp.left; have hQb := hPreQp.right
  have hPreZp := hPreQb.left; have hZp := hPreQb.right
  have hPreAcb := hPreZp.left; have hAcb := hPreZp.right
  have hPreArb := hPreAcb.left; have hArb := hPreAcb.right
  have hPreArf := hPreArb.left; have hQrBn := hPreArf.left
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs := sat_fmpqMat_of_qrBigNum hQrBn
  have hBn : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom (sat_bigNumOomSpecs_of_fmpqMat hBnMat)
  have hZpFull : Γ.Sat flintFmpzPolyFullSpecs := sat_fmpzPolyFullSpecs_of_qqbar hZp
  have hQbFull : Γ.Sat flintQqbarFullSpecs := sat_qqbarFullSpecs_of_module hQb
  exact ((((hBn.append hZpFull).append hQp).append hArb).append hAcb).append hQbFull

/-! ## 2. Closed Combined `349`-Fn Module, `ModuleOk`, & `QbeUnit` -/

/-- Closed self-contained `349`-function QBE `Module` (`289` `flintQqbarMod` + `37`
`fmpq_poly`/`qqbar_roots` + `13` `brepRurCheck_fns` + `10` `brepNumFieldPrim_fns`,
definitionally equal to `brepRurNfpSrcMod`). -/
@[expose] public def brepRurNfpMod : Module := brepRurNfpSrcMod

/-- Closed `349`-row specification table for `brepRurNfpMod`. -/
@[expose] public def brepRurNfpModSpecs : List SpecEntry :=
  flintQqbarRootsModSpecs ++ brepRurCheckSpecs ++ brepNumFieldPrimSpecs

/-- Closed `349`-function specification environment for `brepRurNfpMod`. -/
@[expose] public def brepRurNfpModEnv : Env :=
  Env.ofTable brepRurNfpModSpecs

public theorem brepRurNfpMod_fns_eq_roots :
    brepRurNfpMod.fns = flintQqbarRootsMod.fns ++ brepRurCheck_fns ++ brepNumFieldPrim_fns := by
  simp only [brepRurNfpMod, brepRurNfpSrcMod, brepRurNfpTailFns, flintQqbarRootsMod,
    List.append_assoc]

public theorem brepRurNfpMod_len : brepRurNfpMod.fns.length = 349 := by
  decide +kernel

public theorem brepRurNfpMod_checkAcyclicTrie :
    brepRurNfpMod.checkAcyclicTrie = true := by
  decide +kernel

public theorem brepRurNfpMod_allFns_wf : AllFns Fn.Wf brepRurNfpMod.fns := by
  rw [brepRurNfpMod_fns_eq_roots]
  exact AllFns.append (AllFns.append flintQqbarRootsMod_allFns_wf brepRurCheck_allFns_wf)
    brepNumFieldPrim_allFns_wf

public theorem brepRurNfpMod_sigs :
    brepRurNfpModSpecs.map SpecEntry.sig = brepRurNfpMod.fns.map Fn.sig := by
  rw [brepRurNfpMod_fns_eq_roots]
  simp only [brepRurNfpModSpecs, List.map_append, flintQqbarRootsMod_sigs,
    brepRurCheckSpecs_sigs, brepNumFieldPrimSpecs_sigs]

/-- Unconditional closed **`349`-function** `ModuleOk` for the combined RUR Root & D5
Primitive Number-Field Verifier (`289` `flintQqbarMod` + `37` `fmpq_poly`/`qqbar_roots` +
`13` `brepRurCheck_fns` + `10` `brepNumFieldPrim_fns`; `0` externs, `0` exits, strictly
acyclic, `<= std3`, `0 sorry`). -/
public theorem brepRurNfpMod_ok :
    ModuleOk brepRurNfpModEnv brepRurNfpMod := by
  refine ModuleOk.ofCanonicalTrie brepRurNfpMod_checkAcyclicTrie
    brepRurNfpMod_allFns_wf (names_eq_of_sigs_eq brepRurNfpMod_sigs)
    (fun Γ hSat => ?_)
  have hPreNfp : Γ.Sat (flintQqbarRootsModSpecs ++ brepRurCheckSpecs) := hSat.left
  have hQr : Γ.Sat flintQqbarRootsModSpecs := hPreNfp.left
  have hRur : Γ.Sat brepRurCheckSpecs := hPreNfp.right
  have hNfp : Γ.Sat brepNumFieldPrimSpecs := hSat.right
  have hBase := rurnfp_segCert_of_moduleOk flintQqbarRootsMod_sigs flintQqbarRootsMod_ok
    Γ (Env.Sat.nil Γ) hQr
  have hCheck := brepRurCheckSegCert Γ (sat_rurDeps_of_qqbarRoots_comb hQr) hRur
  have hPrim := brepNumFieldPrimSegCert Γ (sat_nfpDeps_of_qqbarRoots_comb hQr) hNfp
  have hQrRur := TableImpl.append_sigs hBase flintQqbarRootsMod_sigs hCheck
  have hSigsQrRur : (flintQqbarRootsModSpecs ++ brepRurCheckSpecs).map SpecEntry.sig =
      (flintQqbarRootsMod.fns ++ brepRurCheck_fns).map Fn.sig := by
    simp only [List.map_append, flintQqbarRootsMod_sigs, brepRurCheckSpecs_sigs]
  have hAll := TableImpl.append_sigs hQrRur hSigsQrRur hPrim
  rwa [brepRurNfpMod_fns_eq_roots]

/-- Unconditional verified arch-free `QbeUnit` for the combined `349`-function RUR + D5
Number-Field stack (`Amd64` + `Arm64` `Realization byteSem` ready). -/
@[expose] public def brepRurNfpUnit : QbeUnit :=
  ⟨brepRurNfpMod, brepRurNfpModEnv, brepRurNfpMod_ok⟩

/-- End-to-end closed-unit soundness theorem extracted directly from `brepRurNfpUnit.modOk`:
evaluating `brep_rur_check_root.body` in the combined `349`-function environment
`brepRurNfpUnit.env` satisfies `Func.wp`, and whenever it returns `rc = 1#64` (`BREP_RUR_OK`),
the postcondition directly receives a certified `Flint.Proofs.RurCert` exact real root
`θ ∈ [F.lo, F.hi]` with `evalQPolyReal F.minPoly θ = 0` and `SatisfiesSemiAlg`. -/
public theorem brepRurNfpUnit_root_sound_rurCert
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
    Func.wp brepRurNfpUnit.env brep_rur_check_root.body
      (qctxPtr, nfPtr, certPtr, maxPrec, ()) m Q X := by
  have hSplit : brepRurNfpUnit.mod.fns =
      (flintQqbarRootsMod.fns ++
        [brep_rur_br_cmp, brep_rur_eval_fmpq_poly_rat, brep_rur_check_ivt,
         brep_rur_d5_decide, brep_rur_eval_sgn, brep_nf_prim_sgn,
         brep_rur_mul_mod, brep_rur_pow_mod, brep_rur_compose_term_mod,
         brep_rur_compose_poly_mod, brep_rur_check_eqs, brep_rur_check_ineqs]) ++
      brep_rur_check_root :: brepNumFieldPrim_fns := by
    change brepRurNfpMod.fns = _
    rw [brepRurNfpMod_fns_eq_roots]
    simp [brepRurCheck_fns, List.append_assoc]
  have hFnOk := brepRurNfpUnit.modOk.fnsOk _ brep_rur_check_root brepNumFieldPrim_fns hSplit
  have hndTbl : (brepRurNfpModSpecs.map SpecEntry.name).Nodup := by
    rw [names_eq_of_sigs_eq brepRurNfpMod_sigs]
    exact (List.nodup_append.mp brepRurNfpUnit.modOk.nodup).1
  have hMem : (⟨"brep_rur_check_root", [i64, i64, i64, i64], [i64],
      brepRurCheckRootSpec, false⟩ : SpecEntry) ∈ brepRurNfpModSpecs := by
    simp [brepRurNfpModSpecs, brepRurCheckSpecs]
  have hEnv : brepRurNfpUnit.env brep_rur_check_root.name brep_rur_check_root.as
      brep_rur_check_root.rs (qctxPtr, nfPtr, certPtr, maxPrec, ()) m Q X := by
    change Env.ofTable brepRurNfpModSpecs "brep_rur_check_root" [i64, i64, i64, i64] [i64]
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

#assert_std3 brepRurNfpMod
#assert_std3 brepRurNfpModSpecs
#assert_std3 brepRurNfpModEnv
#assert_std3 brepRurNfpMod_fns_eq_roots
#assert_std3 brepRurNfpMod_len
#assert_std3 brepRurNfpMod_checkAcyclicTrie
#assert_std3 brepRurNfpMod_allFns_wf
#assert_std3 brepRurNfpMod_sigs
#assert_std3 brepRurNfpMod_ok
#assert_std3 brepRurNfpUnit
#assert_std3 brepRurNfpUnit_root_sound_rurCert

end LeanQbe.T.Examples.BRep.Proofs
