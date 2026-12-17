/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `Proj`/`Nat`/`Whnf`/`Quot`/`Recursor` Helper Deep-WP Proofs (`SingleFile/UnivTcWhnfDeepWpRec`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) deep-WP proofs for `8` compiled specs
(complementing the `4` binary `Nat` proofs in `UnivTcWhnfDeepWpBase` and `induct_rec_deep_wp` in
`UnivTcWhnfDeepWp`):
1. `reduce_proj_core_deep_wp` (`leanTcReduceProjCoreSpec`),
2. `reduce_nat_deep_wp` (`leanTcReduceNatSpec`),
3. `whnf_core_app_deep_wp` (`leanTcWhnfCoreApp` + `leanTcWhnfBetaLoop`),
4. `quot_rec_deep_wp` (`leanTcQuotReduceRecSpec`),
5. `mk_nullary_cnstr_deep_wp` (`leanTcMkNullaryCnstrSpec`),
6. `expand_eta_struct_deep_wp` (`leanTcExpandEtaStructSpec` + `recExpandEtaLoop`),
7. `to_cnstr_when_K_deep_wp` (`leanTcToCnstrWhenKSpec`),
8. `to_cnstr_when_structure_deep_wp` (`leanTcToCnstrWhenStructureSpec`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcWhnfDeepWpRec leaked arch imports: {arch.toList}"

local macro "wcall" hext:ident h:term : tactic =>
  `(tactic| (refine cCall_of_extSub $hext ($h) (by decide)))

public section

/-! ## 1. Field 1: `reduce_proj_core_deep_wp` (`leanTcReduceProjCoreSpec`) -/

/-- Deep WP soundness proof for `lean__tc_reduce_proj_core` walking EVERY branch of compiled
`leanTcReduceProjCoreSpec` (string-literal normalization + `collectAppArgsSpec` + `whnfTcGetCinfo`
+ `lk_cinfo_is_ctor` + `whnfNameEq` + `lk_nat_to_u64_sat` + `mRd64` + `proj_red_sound`). -/
theorem reduce_proj_core_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt c sn idx snN idxN inner' innerTy c' proj' projTy A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : denVOf env lkenv lps den.expr Δ c c')
    (hsn : den.name sn snN) (hidx : idx.toNat = idxN)
    (hdeqC : env.IsDefEq lps.length Δ.toVCtx inner' c' innerTy)
    (htrP : TrProj env lkenv lps.length Δ.toVCtx snN idxN inner' innerTy proj' projTy)
    (hprojT : env.HasType lps.length Δ.toVCtx proj' A)
    (hWhnf : WhnfFnOk env lkenv tc invCore den Γc k Δ lps rt F)
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps proj' A F Q) :
    leanTcReduceProjCoreSpec Γc (rt, tc, c, sn, idx, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  have hBody : ∀ ownC cur cur' m0, (invCore Δ lps k ⋆ F) m0 →
      denVOf env lkenv lps den.expr Δ cur cur' →
      env.IsDefEq lps.length Δ.toVCtx inner' cur' innerTy →
      leanTcReduceProjCoreBody Γc rt tc sn idx ownC cur Q m0 := by
    intro ownC cur cur' m0 hm0 ⟨curE, hdCur, htrCur⟩ hdeqCur
    dsimp only [leanTcReduceProjCoreBody]
    refine wCollectArgs hext hl hrt hm0 hdCur
      (fun m1 hm1 => by
        rw [ite_eq_left rfl]
        refine wFail hext hl hm1 fun ec m2 hm2 => ?_
        wcall hext (hl.u64VecFree_ok Δ lps k rt 0#64 F m2 _ hrt hm2 fun m3 hm3 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt ownC F m3 _ hrt hm3 fun _ m4 hm4 =>
          hQ false false 0#64 ec m4 hm4 fun hc => by cases hc))
      (fun data sz mk mkE argEs argPtrs m1 hmk0 hdz hszLt hsp _ hlenE hlenP hdMk hdenArgs hbf => ?_)
    rw [ite_eq_right hmk0]
    let F1 : Mem 64 → Prop := if data = 0#64 then F else array64 data argPtrs ⋆ F
    have hm1 : (invCore Δ lps k ⋆ F1) m1 := hbf
    have hClean : ∀ (res : Tup Val tExpOE) m2, (invCore Δ lps k ⋆ F1) m2 →
        (res.1 = true → res.2.1 = true → ∃ r', denVOf env lkenv lps den.expr Δ res.2.2.1 r' ∧
          env.IsDefEq lps.length Δ.toVCtx proj' r' A) →
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
          (cDec Γc rt ownC (fun m' => Q res m')) m2 := fun ⟨ok, hv, r, ec, ⟨⟩⟩ m2 hm2 hres => by
      refine wVecFree hext hl hrt hm2 fun m3 hm3 => ?_
      wcall hext (hl.dec_ok Δ lps k rt ownC F m3 _ hrt hm3 fun _ m4 hm4 =>
        hQ ok hv r ec m4 hm4 hres)
    wcall hext (hl.tag_ok Δ lps k mk F1 m1 _ hm1 fun mt m2 hm2 h4 _ _ _ _ => ?_); dsimp only
    by_cases hmt : mt ≠ 4#32
    · rw [ite_eq_left hmt]
      exact hClean (true, false, 0#64, 0#32, ()) m2 hm2 fun _ hc => by cases hc
    · rw [ite_eq_right hmt]
      have hmt4 : mt = 4#32 := Decidable.of_not_not hmt
      obtain ⟨mkNmN, mkUs, rfl⟩ := h4 hmt4 mkE hdMk
      wcall hext (hl.ctorGet_ok Δ lps k mk 0#32 F1 m2 _ hm2 fun mkNm m3 hm3 _ _ _ hmkNm _ _ _ => ?_)
      refine wTcGetCinfo hext hl hm3 (hmkNm rfl mkNmN mkUs hdMk)
        (fun ec m4 hm4 => hClean (false, false, 0#64, ec, ()) m4 hm4 fun hc => by cases hc)
        (fun ci ciV m4 hm4 hci hfind => ?_)
      wcall hext (hl.cinfoIsCtor_ok Δ lps k ci ciV F1 m4 _ hm4 hci fun isc m5 hm5 hisc => ?_)
      dsimp only
      by_cases hisc0 : isc = 0#32
      · rw [ite_eq_left hisc0]
        exact hClean (true, false, 0#64, 0#32, ()) m5 hm5 fun _ hc => by cases hc
      · rw [ite_eq_right hisc0]
        obtain ⟨cv, rfl⟩ := hisc hisc0
        wcall hext (hl.cinfoVal_ok Δ lps k ci (.ctorInfo cv) F1 m5 _ hm5 hci
          fun cval m6 hm6 hcv _ _ => ?_)
        have hcval := hcv cv rfl
        wcall hext (hl.ctorValInduct_ok Δ lps k cval cv F1 m6 _ hm6 hcval
          fun indNm m7 hm7 hindNm => ?_)
        obtain ⟨st, R1, h1, _, _, _, _, pool, R3, h3, _, _, _, _⟩ := hl.inv_ptrs Δ lps k F1 m7 hm7
        refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
        refine wNameEq hext hl hm7 hindNm hsn fun eqN m8 hm8 heqN => ?_; dsimp only
        by_cases heqF : eqN = false
        · rw [ite_eq_left heqF]
          exact hClean (true, false, 0#64, 0#32, ()) m8 hm8 fun _ hc => by cases hc
        · rw [ite_eq_right heqF]
          have hcvInd : cv.induct = snN := heqN (by cases eqN <;> simp_all)
          wcall hext (hl.ctorValNparams_ok Δ lps k cval cv F1 m8 _ hm8 hcval
            fun npObj m9 hm9 hnpObj => ?_)
          wcall hext (hl.natToU64Sat_ok Δ lps k npObj cv.numParams F1 m9 _ hm9 hnpObj
            fun np m10 hm10 hnpSat => ?_); dsimp only
          by_cases hcond : idx.ult sz = true ∧ np.ult (sz - idx) = true
          · rw [ite_eq_left hcond]
            have hidxLt : idx.toNat < sz.toNat := (bv64_ult_iff idx sz).mp hcond.1
            have hnpLt : np.toNat < sz.toNat - idx.toNat := by
              have := (bv64_ult_iff np (sz - idx)).mp hcond.2
              rwa [bv64_sub_toNat sz idx (Nat.le_of_lt hidxLt)] at this
            have hnpNe : np ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by
              have : np.toNat = 2 ^ 64 - 1 := by rw [h]; rfl
              omega
            have hnpEq : np.toNat = cv.numParams := hnpSat.1 hnpNe
            have hposLt : cv.numParams + idxN < sz.toNat := by omega
            have hposEq : (np + idx).toNat = cv.numParams + idxN := by
              rw [bv64_add_toNat np idx (by omega), hnpEq, hidx]
            have hdataNe : data ≠ 0#64 := fun hd0 => by
              have hz := hdz hd0; rw [hz] at hidxLt; exact absurd hidxLt (Nat.not_lt_zero _)
            have hidxP : cv.numParams + idxN < argPtrs.length := hlenP.symm ▸ hposLt
            obtain ⟨Ra, hRa⟩ := bufFrame_rd64 hm10 hdataNe hidxP
            have hmul : (np + idx) * 8#64 = BitVec.ofNat 64 ((cv.numParams + idxN) * 8) := by
              rw [bv64_mul8_eq (np + idx) (by omega), hposEq]
            rw [← hmul] at hRa
            refine ⟨argPtrs[cv.numParams + idxN]'hidxP, Ra, hRa, ?_⟩
            wcall hext (hl.inc_ok Δ lps k (argPtrs[cv.numParams + idxN]'hidxP) F1 m10 _ hm10
              fun m11 hm11 => ?_)
            refine hClean (true, true, argPtrs[cv.numParams + idxN]'hidxP, 0#32, ()) m11 hm11
              fun _ _ => ?_
            obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, hcurEq⟩ :=
              trExprS_mkAppSpine_inv (hsp ▸ htrCur)
            cases htrHd with
            | const hls =>
              have hidxE : cv.numParams + idxN < argEs.length := hlenE.symm ▸ hposLt
              have hidxV : cv.numParams + idxN < argVs.length := hlenV.symm ▸ hidxE
              have hpr := hr.proj_red_sound hwf htrP hdeqCur hls hcurEq hfind hcvInd hidxV
              exact ⟨argVs[cv.numParams + idxN]'hidxV,
                ⟨argEs[cv.numParams + idxN]'hidxE, hdenArgs _ hposLt, htrArgs _ hidxE⟩,
                hmE.cast_defeq hwf hpr hprojT⟩
          · rw [ite_eq_right hcond]
            exact hClean (true, false, 0#64, 0#32, ()) m10 hm10 fun _ hc => by cases hc
  obtain ⟨cE, hdC, htrC⟩ := hd
  dsimp only [leanTcReduceProjCoreSpec]
  wcall hext (hl.tag_ok Δ lps k c F m _ hm fun ct m1 hm1 _ _ h9 _ _ => ?_); dsimp only
  by_cases hct : ct = 9#32
  · rw [ite_eq_left hct]
    obtain ⟨l, rfl⟩ := h9 hct cE hdC
    wcall hext (hl.ctorGet_ok Δ lps k c 0#32 F m1 _ hm1 fun lit m2 hm2 hlit _ _ _ _ _ _ => ?_)
    wcall hext (hl.tag_ok Δ lps k lit F m2 _ hm2 fun lt m3 hm3 _ _ _ _ _ => ?_); dsimp only
    by_cases hlt : lt = 1#32
    · rw [ite_eq_left hlt]
      wcall hext (hl.strLitToCtor_ok Δ lps k rt c F m3 _ hrt hm3 fun scRaw m4 hm4 hsc => ?_)
      refine wAdoptExpr hext hl hm4
        (fun ec m5 hm5 => by
          wcall hext (hl.dec_ok Δ lps k rt 1#64 F m5 _ hrt hm5 fun _ m6 hm6 =>
            hQ false false 0#64 ec m6 hm6 fun hc => by cases hc))
        (fun hsc0 => ?_)
      obtain ⟨sc', ⟨scE, hdSc, htrSc⟩, hdeqSc⟩ :=
        hsc hsc0 c' innerTy ⟨.lit l, hdC, htrC⟩ hdeqC.refl_r
      refine cCall_intro (hWhnf hm4 hdSc htrSc hdeqSc.refl_r fun okW wc errW m5 hm5 hwc => ?_)
      dsimp only; cases okW
      · simp only [↓reduceIte]
        wcall hext (hl.dec_ok Δ lps k rt scRaw F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt 1#64 F m6 _ hrt hm6 fun _ m7 hm7 =>
          hQ false false 0#64 errW m7 hm7 fun hc => by cases hc)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨wc', hdWc, hdeqWc⟩ := hwc rfl
        wcall hext (hl.dec_ok Δ lps k rt 1#64 F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt 1#64 F m6 _ hrt hm6 fun _ m7 hm7 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt scRaw F m7 _ hrt hm7 fun _ m8 hm8 =>
          hBody wc wc wc' m8 hm8 hdWc (.trans hdeqC (.trans hdeqSc hdeqWc)))
    · rw [ite_eq_right hlt]; exact hBody 1#64 c c' m3 hm3 ⟨.lit l, hdC, htrC⟩ hdeqC
  · rw [ite_eq_right hct]; exact hBody 1#64 c c' m1 hm1 ⟨cE, hdC, htrC⟩ hdeqC

/-! ## 2. Field 6: `reduce_nat_deep_wp` (`leanTcReduceNatSpec`, ZERO Extra Preconditions!) -/

/-- Field 6: `lean__tc_reduce_nat` (`leanTcReduceNatSpec`), stepping through unary `Nat.succ` +
`ScopedNatDepth` and dispatching all `4` binary `Nat.*` helpers (proved in `UnivTcWhnfDeepWpBase`)
with discharged operator guards! -/
theorem reduce_nat_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt e e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnf : WhnfFnOk env lkenv tc invCore den Γc k Δ lps rt F)
    (hBinNat : ∀ {op x cs fnm a1E a2E x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
      den.expr x (.app (.app (.const fnm []) a1E) a2E) → LkNatBinOpMatch fnm op →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      env.HasType lps.length Δ.toVCtx x' T → OptDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
      Γc "lean__tc_reduce_bin_nat_op" tBinNat tExpOE (rt, tc, op, x, cs, ()) m' Q'
        (fun _ _ _ _ => False))
    (hPow : ∀ {x fnm a1E a2E x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
      den.expr x (.app (.app (.const fnm []) a1E) a2E) → fnm = lkStrName2 "Nat" "pow" →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      env.HasType lps.length Δ.toVCtx x' T → OptDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
      Γc "lean__tc_reduce_pow" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hShl : ∀ {x fnm a1E a2E x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
      den.expr x (.app (.app (.const fnm []) a1E) a2E) → fnm = lkStrName2 "Nat" "shiftLeft" →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      env.HasType lps.length Δ.toVCtx x' T → OptDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
      Γc "lean__tc_reduce_shiftLeft" t3 tExpOE (rt, tc, x, ()) m' Q' (fun _ _ _ _ => False))
    (hPred : ∀ {op x fnm a1E a2E x' T m' Q'}, (invCore Δ lps k ⋆ F) m' →
      den.expr x (.app (.app (.const fnm []) a1E) a2E) → LkNatPredMatch fnm op →
      TrExprS env lkenv lps Δ (.app (.app (.const fnm []) a1E) a2E) x' →
      env.HasType lps.length Δ.toVCtx x' T → OptDefEqQ env lkenv invCore den k Δ lps x' T F Q' →
      Γc "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE (rt, tc, op, x, ()) m' Q'
        (fun _ _ _ _ => False))
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcReduceNatSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcReduceNatSpec]
  wcall hext (hl.getAppNumArgs_ok Δ lps k e eE F m _ hm hdE fun nargs m1 hm1 hnargs => ?_)
  dsimp only
  rcases hnargs with ⟨hdE0, argEs, hsp, hlen, _⟩
  by_cases hn1 : nargs = 1#64
  · rw [ite_eq_left hn1]
    have h1 : argEs.length = 1 := by rw [hlen, hn1]; rfl
    rcases argEs with _ | ⟨aE, _ | _⟩ <;> try cases h1
    dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
    wcall hext (hl.ctorGet_ok Δ lps k e 0#32 F m1 _ hm1 fun f m2 hm2 _ hf _ _ _ _ _ => ?_)
    have hdF := hf rfl hdE0 aE hdE
    wcall hext (hl.tag_ok Δ lps k f F m2 _ hm2 fun ft m3 hm3 h4 _ _ _ _ => ?_); dsimp only
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft]; exact hQ true false 0#64 0#32 m3 hm3 fun _ hc => by cases hc
    · rw [ite_eq_right hft]
      obtain ⟨fnm, us, rfl⟩ := h4 (Decidable.of_not_not hft) hdE0 hdF
      wcall hext (hl.ctorGet_ok Δ lps k f 1#32 F m3 _ hm3 fun lvls m4 hm4 _ _ _ _ hlv _ _ => ?_)
      dsimp only; by_cases hlv0 : (lvls &&& 1#64) = 0#64
      · rw [ite_eq_left hlv0]; exact hQ true false 0#64 0#32 m4 hm4 fun _ hc => by cases hc
      · rw [ite_eq_right hlv0]
        have husNil : us = [] := (hlv rfl fnm us hdF).2 hlv0; subst husNil
        wcall hext (hl.ctorGet_ok Δ lps k f 0#32 F m4 _ hm4 fun fnmP m5 hm5 _ _ _ hfn _ _ _ => ?_)
        wcall hext (hl.nameIsNatOp_ok Δ lps k fnmP fnm F m5 _ hm5 (hfn rfl fnm [] hdF)
          fun op m6 hm6 h1op _ _ _ _ => ?_); dsimp only
        by_cases hop1 : op ≠ 1#32
        · rw [ite_eq_left hop1]; exact hQ true false 0#64 0#32 m6 hm6 fun _ hc => by cases hc
        · rw [ite_eq_right hop1]
          have hsuccNm : fnm = lkStrName2 "Nat" "succ" := h1op (Decidable.of_not_not hop1)
          subst hsuccNm
          refine wNatDepthEnter hext hl hm6
            (fun m' hm' => wErrCode hext hl hm' fun ec m'' hm'' =>
              hQ false false 0#64 ec m'' hm'' fun hc => by cases hc)
            (fun m7 hm7 => ?_)
          dsimp only [leanTcReduceNatSuccBody]
          have hqExit : ∀ (res : Tup Val tExpOE) m', (invCore Δ lps k ⋆ F) m' →
              (res.1 = true → res.2.1 = true → ∃ r', denVOf env lkenv lps den.expr Δ res.2.2.1 r' ∧
                env.IsDefEq lps.length Δ.toVCtx e' r' A) →
              scopedNatDepthExit tc (fun m'' => Q res m'') m' :=
            fun ⟨ok, hv, r, ec, ⟨⟩⟩ m' hm' hres =>
              wNatDepthExit hl hm' fun m'' hm'' => hQ ok hv r ec m'' hm'' hres
          cases htrE with
          | app htrS htrA =>
            cases htrS with
            | const hls =>
              cases hls
              obtain ⟨B, C, hsuccT, haT, hA⟩ := hmE.app_inv hwf heT
              wcall hext (hl.ctorGet_ok Δ lps k e 1#32 F m7 _ hm7 fun a m8 hm8 _ _ ha _ _ _ _ => ?_)
              refine cCall_intro (hWhnf hm8 (ha rfl _ _ hdE) htrA haT
                fun okA arg errA m9 hm9 harg => ?_); dsimp only
              cases okA
              · simp only [↓reduceIte]
                exact hqExit (false, false, 0#64, errA, ()) m9 hm9 fun hc => by cases hc
              · simp only [Bool.true_eq_false, ↓reduceIte]
                obtain ⟨a', hda', hdeqA⟩ := harg rfl
                wcall hext (hl.exprToNatVal_ok Δ lps k arg F m9 _ hm9 fun v0 m10 hm10 hv0 => ?_)
                dsimp only; by_cases hv00 : v0 = 0#64
                · rw [ite_eq_left hv00]
                  wcall hext (hl.dec_ok Δ lps k rt arg F m10 _ hrt hm10 fun _ m11 hm11 =>
                    hqExit (true, false, 0#64, 0#32, ()) m11 hm11 fun _ hc => by cases hc)
                · rw [ite_eq_right hv00]
                  obtain ⟨n, hdn, haEq⟩ := hv0 hv00
                  have haLit : a' = trNatLit n := haEq a' hda'
                  obtain ⟨st, R1, h1, _, _, _, _, pool, R3, h3, _, _, _, _⟩ :=
                    hl.inv_ptrs Δ lps k F m10 hm10
                  refine ⟨st, R1, h1, pool, R3, h3, ?_⟩
                  wcall hext (hl.natSucc_ok Δ lps k rt pool v0 n F m10 _ hrt hm10 hdn
                    fun v1Raw m11 hm11 hv1 => ?_)
                  refine wAdoptExpr hext hl hm11
                    (fun ec m12 hm12 => by
                      wcall hext (hl.dec_ok Δ lps k rt arg F m12 _ hrt hm12 fun _ m13 hm13 =>
                        hqExit (false, false, 0#64, ec, ()) m13 hm13 fun hc => by cases hc))
                    (fun hv10 => ?_)
                  have hdn1 := hv1 hv10
                  wcall hext (hl.natSizeInBytes_ok Δ lps k v1Raw F m11 _ hm11
                    fun (nb, ()) m12 hm12 => ?_)
                  wcall hext (hl.checkNatSize_ok Δ lps k nb F m12 _ hm12
                    fun (okS, ()) m13 hm13 => ?_); dsimp only
                  by_cases hokS : okS = 0#32
                  · rw [ite_eq_left hokS]
                    obtain ⟨ec, Rec, hmec⟩ := hl.inv_err Δ lps k F m13 hm13
                    refine ⟨ec, Rec, hmec, ?_⟩
                    wcall hext (hl.dec_ok Δ lps k rt v1Raw F m13 _ hrt hm13 fun _ m14 hm14 => ?_)
                    wcall hext (hl.dec_ok Δ lps k rt arg F m14 _ hrt hm14 fun _ m15 hm15 =>
                      hqExit (false, false, 0#64, ec, ()) m15 hm15 fun hc => by cases hc)
                  · rw [ite_eq_right hokS]
                    wcall hext (hl.litMkNat_ok Δ lps k rt v1Raw (n + 1) F m13 _ hrt hm13 hdn1
                      fun litRaw m14 hm14 hlit => ?_)
                    refine wAdoptExpr hext hl hm14
                      (fun ec m15 hm15 => by
                        wcall hext (hl.dec_ok Δ lps k rt 1#64 F m15 _ hrt hm15 fun _ m16 hm16 => ?_)
                        wcall hext (hl.dec_ok Δ lps k rt arg F m16 _ hrt hm16 fun _ m17 hm17 =>
                          hqExit (false, false, 0#64, ec, ()) m17 hm17 fun hc => by cases hc))
                      (fun hlit0 => ?_)
                    wcall hext (hl.exprMkLit_ok Δ lps k rt litRaw (.natVal (n + 1)) F m14 _ hrt hm14
                      (hlit hlit0) fun reRaw m15 hm15 hre => ?_)
                    refine wAdoptExpr hext hl hm15
                      (fun ec m16 hm16 => by
                        wcall hext (hl.dec_ok Δ lps k rt 1#64 F m16 _ hrt hm16 fun _ m17 hm17 => ?_)
                        wcall hext (hl.dec_ok Δ lps k rt 1#64 F m17 _ hrt hm17 fun _ m18 hm18 => ?_)
                        wcall hext (hl.dec_ok Δ lps k rt arg F m18 _ hrt hm18 fun _ m19 hm19 =>
                          hqExit (false, false, 0#64, ec, ()) m19 hm19 fun hc => by cases hc))
                      (fun hre0 => ?_)
                    wcall hext (hl.dec_ok Δ lps k rt 1#64 F m15 _ hrt hm15 fun _ m16 hm16 => ?_)
                    wcall hext (hl.dec_ok Δ lps k rt 1#64 F m16 _ hrt hm16 fun _ m17 hm17 => ?_)
                    wcall hext (hl.dec_ok Δ lps k rt arg F m17 _ hrt hm17 fun _ m18 hm18 => ?_)
                    refine hqExit (true, true, reRaw, 0#32, ()) m18 hm18 fun _ _ => ?_
                    have hcongr : env.IsDefEq lps.length Δ.toVCtx
                        (.app (.const vNameNatSucc []) _)
                        (.app (.const vNameNatSucc []) (trNatLit n)) A :=
                      let ⟨_, hEqA⟩ := hA
                      .defeq hEqA (.appDF hsuccT (haLit ▸ hdeqA))
                    have hred := tc_reduce_nat_sound (U := lps.length) (Γ := Δ.toVCtx) hmE.closed
                      (hr.natOps.nat_succ n) trivial
                    exact ⟨trNatLit (n + 1), ⟨.lit (.natVal (n + 1)), hre hre0, .lit⟩,
                      .trans hcongr (hmE.cast_defeq hwf hred hcongr.refl_r)⟩
  · rw [ite_eq_right hn1]
    by_cases hn2 : nargs = 2#64
    · rw [ite_eq_left hn2]
      have h2 : argEs.length = 2 := by rw [hlen, hn2]; rfl
      rcases argEs with _ | ⟨a1E, _ | ⟨a2E, _ | _⟩⟩ <;> try cases h2
      dsimp only [lkMkAppSpine, List.foldl] at hsp; subst hsp
      wcall hext (hl.ctorGet_ok Δ lps k e 0#32 F m1 _ hm1 fun ef m2 hm2 _ hef _ _ _ _ _ => ?_)
      have hdEf := hef rfl _ _ hdE
      wcall hext (hl.ctorGet_ok Δ lps k ef 0#32 F m2 _ hm2 fun f m3 hm3 _ hf _ _ _ _ _ => ?_)
      have hdF := hf rfl hdE0 a1E hdEf
      wcall hext (hl.tag_ok Δ lps k f F m3 _ hm3 fun ft m4 hm4 h4 _ _ _ _ => ?_); dsimp only
      by_cases hft : ft ≠ 4#32
      · rw [ite_eq_left hft]; exact hQ true false 0#64 0#32 m4 hm4 fun _ hc => by cases hc
      · rw [ite_eq_right hft]
        obtain ⟨fnm, us, rfl⟩ := h4 (Decidable.of_not_not hft) hdE0 hdF
        wcall hext (hl.ctorGet_ok Δ lps k f 1#32 F m4 _ hm4 fun lvls m5 hm5 _ _ _ _ hlv _ _ => ?_)
        dsimp only; by_cases hlv0 : (lvls &&& 1#64) = 0#64
        · rw [ite_eq_left hlv0]; exact hQ true false 0#64 0#32 m5 hm5 fun _ hc => by cases hc
        · rw [ite_eq_right hlv0]
          have husNil : us = [] := (hlv rfl fnm us hdF).2 hlv0; subst husNil
          wcall hext (hl.ctorGet_ok Δ lps k f 0#32 F m5 _ hm5 fun fnmP m6 hm6 _ _ _ hfn _ _ _ => ?_)
          wcall hext (hl.nameIsNatOp_ok Δ lps k fnmP fnm F m6 _ hm6 (hfn rfl fnm [] hdF)
            fun op m7 hm7 _ hbin hpow hprd hshl => ?_); dsimp only
          by_cases hop01 : op = 0#32 ∨ op = 1#32
          · rw [ite_eq_left hop01]; exact hQ true false 0#64 0#32 m7 hm7 fun _ hc => by cases hc
          · rw [ite_eq_right hop01]
            refine wNatDepthEnter hext hl hm7
              (fun m' hm' => wErrCode hext hl hm' fun ec m'' hm'' =>
                hQ false false 0#64 ec m'' hm'' fun hc => by cases hc)
              (fun m8 hm8 => ?_)
            dsimp only [leanTcReduceNatBinBody]
            have hqExit : ∀ ok hv r err m', (invCore Δ lps k ⋆ F) m' →
                (ok = true → hv = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
                  env.IsDefEq lps.length Δ.toVCtx e' r' A) →
                scopedNatDepthExit tc (fun m'' => Q (ok, hv, r, err, ()) m'') m' :=
              fun ok hv r err m' hm' hres =>
                wNatDepthExit hl hm' fun m'' hm'' => hQ ok hv r err m'' hm'' hres
            by_cases hc1 : op = 2#32 ∨ op = 3#32 ∨ op = 4#32
            · rw [ite_eq_left hc1]
              have hmB : LkNatBinOpMatch fnm op := hbin (by rcases hc1 with h | h | h <;> simp [h])
              exact cCall_intro (hBinNat hm8 hdE hmB htrE heT hqExit)
            · rw [ite_eq_right hc1]; by_cases hc8 : op = 8#32
              · rw [ite_eq_left hc8]
                exact cCall_intro (hPow hm8 hdE (hpow hc8) htrE heT hqExit)
              · rw [ite_eq_right hc8]
                by_cases hc2 : op = 7#32 ∨ op = 6#32 ∨ op = 5#32 ∨ op = 11#32 ∨
                    op = 12#32 ∨ op = 13#32 ∨ op = 15#32
                · rw [ite_eq_left hc2]
                  have hmB : LkNatBinOpMatch fnm op :=
                    hbin (by rcases hc2 with h | h | h | h | h | h | h <;> simp [h])
                  exact cCall_intro (hBinNat hm8 hdE hmB htrE heT hqExit)
                · rw [ite_eq_right hc2]; by_cases hcP : op = 9#32 ∨ op = 10#32
                  · rw [ite_eq_left hcP]
                    exact cCall_intro (hPred hm8 hdE (hprd hcP) htrE heT hqExit)
                  · rw [ite_eq_right hcP]; by_cases hc14 : op = 14#32
                    · rw [ite_eq_left hc14]
                      exact cCall_intro (hShl hm8 hdE (hshl hc14) htrE heT hqExit)
                    · rw [ite_eq_right hc14]
                      exact hqExit true false 0#64 0#32 m8 hm8 fun _ hc => by cases hc
    · rw [ite_eq_right hn2]; exact hQ true false 0#64 0#32 m1 hm1 fun _ hc => by cases hc

/-! ## 4. Field 7: `whnf_core_app_deep_wp` (`leanTcWhnfCoreApp` + `leanTcWhnfBetaLoop`) -/

private theorem whnf_beta_loop_deep {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps sz f' F cont} :
    ∀ (rem : Nat) {curF mCnt : BitVec 64} {nm : LkName} {domE bodyE : LkExpr} {bi : LkBinderInfo}
      {doms : List VExpr} {dom' body' : VExpr} {m : Mem 64},
      mCnt.toNat + rem = sz.toNat → sz.toNat < 2 ^ 61 →
      doms.length + 1 = mCnt.toNat →
      f' = VExpr.lams (doms ++ [dom']) body' →
      den.expr curF (.lam nm domE bodyE bi) →
      TrExprS env lkenv lps
        ((doms ++ [dom']).foldl (fun acc d => acc.pushLam none d) Δ) bodyE body' →
      (invCore Δ lps k ⋆ F) m →
      (∀ curF1 mCnt1 nm1 domE1 bodyE1 bi1 (doms1 : List VExpr) body1' m1,
        1 ≤ mCnt1.toNat → mCnt1.toNat ≤ sz.toNat → doms1.length = mCnt1.toNat →
        f' = VExpr.lams doms1 body1' →
        den.expr curF1 (.lam nm1 domE1 bodyE1 bi1) →
        TrExprS env lkenv lps (doms1.foldl (fun acc d => acc.pushLam none d) Δ) bodyE1 body1' →
        (invCore Δ lps k ⋆ F) m1 → cont curF1 mCnt1 m1) →
      leanTcWhnfBetaLoop Γc sz cont (rem + 1) curF mCnt m
  | rem, curF, mCnt, nm, domE, bodyE, bi, doms, dom', body', m,
      hsum, hszLt, hdlen, hfEq, hdCur, htrBody, hm, hExit => by
    dsimp only [leanTcWhnfBetaLoop]
    wcall hext (hl.ctorGet_ok Δ lps k curF 2#32 F m _ hm fun bodyP m1 hm1 _ _ _ _ _ hbod _ => ?_)
    have hdBody := hbod rfl nm domE bodyE bi hdCur
    wcall hext (hl.tag_ok Δ lps k bodyP F m1 _ hm1 fun bt m2 hm2 _ h6 _ _ _ => ?_); dsimp only
    by_cases hcond : bt = 6#32 ∧ mCnt.ult sz = true
    · rw [ite_eq_left hcond]
      obtain ⟨nm2, domE2, bodyE2, bi2, rfl⟩ := h6 hcond.1 bodyE hdBody
      have hlt : mCnt.toNat < sz.toNat := (bv64_ult_iff mCnt sz).mp hcond.2
      cases rem with
      | zero => omega
      | succ rem' =>
        cases htrBody with
        | lam _hdom2 htrBody2 =>
          rename_i dom2' body2'
          wcall hext (hl.ctorGet_ok Δ lps k curF 2#32 F m2 _ hm2
            fun bodyP2 m3 hm3 _ _ _ _ _ hbod2 _ => ?_)
          have hdBody2 := hbod2 rfl nm domE (.lam nm2 domE2 bodyE2 bi2) bi hdCur
          have hm1Eq : (mCnt + 1#64).toNat = mCnt.toNat + 1 :=
            bv64_add_toNat mCnt 1#64 (by simp; omega)
          have hfEq2 : f' = VExpr.lams ((doms ++ [dom']) ++ [dom2']) body2' :=
            hfEq.trans (VExpr.lams_append (doms ++ [dom']) [dom2'] body2').symm
          have htr2 : TrExprS env lkenv lps
              (((doms ++ [dom']) ++ [dom2']).foldl (fun acc d => acc.pushLam none d) Δ)
              bodyE2 body2' := by
            simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using htrBody2
          exact whnf_beta_loop_deep hl hext rem' (by omega) hszLt
            (by simp [hdlen, hm1Eq]) hfEq2 hdBody2 htr2 hm3 hExit
    · rw [ite_eq_right hcond]
      exact hExit curF mCnt nm domE bodyE bi (doms ++ [dom']) body' m2 (by omega) (by omega)
        (by simp [hdlen]) hfEq hdCur htrBody hm2

/-- Field 7: `leanTcWhnfCoreApp` (`APP` branch of `lean__tc_whnf_core_cached`), stepping through
`whnfCollectAppRevArgs`, `lean__tc_whnf_core`, `leanTcWhnfBetaLoop` (multi-λ β-reduction),
`lk_tc_reduce_recursor`, head rebuild (`lk_apply_rev_args`), and cache store! -/
theorem whnf_core_app_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt st pool e cr cp cache fE aE e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : den.expr e (.app fE aE))
    (htr : TrExprS env lkenv lps Δ (.app fE aE) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hWhnfCore : ∀ {x x' T cr' cp' F' m' Q'}, (invCore Δ lps k ⋆ F') m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', (invCore Δ lps k ⋆ F') m'' →
        (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core" t3bb tExpE (rt, tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hWhnfCoreC : ∀ {x x' T cr' cp' ca' F' m' Q'}, (invCore Δ lps k ⋆ F') m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ ok r err m'', (invCore Δ lps k ⋆ F') m'' →
        (ok = true → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_whnf_core_cached" t3bbb tExpE (rt, tc, x, cr', cp', ca', ()) m' Q'
        (fun _ _ _ _ => False))
    (hRedRec : ∀ {x x' T cr' cp' F' m' Q'}, (invCore Δ lps k ⋆ F') m' →
      denVOf env lkenv lps den.expr Δ x x' → env.HasType lps.length Δ.toVCtx x' T →
      (∀ r m'', (invCore Δ lps k ⋆ F') m'' →
        (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
          env.IsDefEq lps.length Δ.toVCtx x' r' T) → Q' (r, ()) m'') →
      Γc "lk_tc_reduce_recursor" t2ii t1 (tc, x, cr', cp', ()) m' Q' (fun _ _ _ _ => False))
    (hQ : ExpDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcWhnfCoreApp Γc rt tc st pool e cr cp cache Q m := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  dsimp only [leanTcWhnfCoreApp]
  refine wCollectRevArgs hext hl hrt hm hd
    (fun m1 hm1 => by
      dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_left rfl]
      refine wFail hext hl hm1 fun ec m2 hm2 => ?_
      wcall hext (hl.u64VecFree_ok Δ lps k rt 0#64 F m2 _ hrt hm2 fun m3 hm3 => ?_)
      wcall hext (hl.dec_ok Δ lps k rt 1#64 F m3 _ hrt hm3 fun _ m4 hm4 =>
        wRecDepthExit hl hm4 fun m5 hm5 => hQ false 0#64 ec m5 hm5 fun hc => by cases hc))
    (fun data sz f0 f0E argEs revPtrs m1 hdata0 hf00 hszPos hszLt hsp hlenE hlenP hdF0 hdenRev
      hm1 => ?_)
  dsimp only [leanTcWhnfAppAfterVec]; rw [ite_eq_right hf00]
  let F1 : Mem 64 → Prop := array64 data revPtrs ⋆ F
  have hFreeVec : ∀ m', (invCore Δ lps k ⋆ F1) m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => (invCore Δ lps k ⋆ F) m'') m' := fun m' hm' => by
    refine cCall_of_extSub hext (hl.u64VecFree_ok Δ lps k rt data F m' _ hrt ?_ fun _ h => h)
      (by decide)
    rw [ite_eq_right hdata0]; exact ⟨revPtrs, hm'⟩
  have hFreeErr : ∀ ec m', (invCore Δ lps k ⋆ F1) m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γc rt 1#64
        (scopedRecDepthExit tc (fun m'' => Q (false, 0#64, ec, ()) m''))) m' := fun ec m' hm' =>
    cCall_mono (hFreeVec m' hm') fun _ m2 hm2 => by
      wcall hext (hl.dec_ok Δ lps k rt 1#64 F m2 _ hrt hm2 fun _ m3 hm3 =>
        wRecDepthExit hl hm3 fun m4 hm4 => hQ false 0#64 ec m4 hm4 fun hc => by cases hc)
  have hStore : ∀ r r' m', (invCore Δ lps k ⋆ F) m' →
      denVOf env lkenv lps den.expr Δ r r' → env.IsDefEq lps.length Δ.toVCtx e' r' A →
      leanTcWhnfCoreCacheStore Γc rt tc st pool e cr cp cache r Q m' :=
    fun r r' m' hm' hdr hdeq => by
    dsimp only [leanTcWhnfCoreCacheStore]
    by_cases hcs : cache = true ∧ cr = false ∧ cp = false
    · rw [ite_eq_left hcs]
      wcall hext (hl.mapInsert_ok Δ lps k rt pool (st + 88#64) e r F m' _ hrt hm'
        fun (ins, ()) m2 hm2 => ?_); dsimp only
      by_cases hi2 : ins = 2#32
      · rw [ite_eq_left hi2]
        refine wFail hext hl hm2 fun ec m3 hm3 => ?_
        wcall hext (hl.dec_ok Δ lps k rt r F m3 _ hrt hm3 fun _ m4 hm4 =>
          wRecDepthExit hl hm4 fun m5 hm5 => hQ false 0#64 ec m5 hm5 fun hc => by cases hc)
      · rw [ite_eq_right hi2]
        exact wRecDepthExit hl hm2 fun m3 hm3 => hQ true r 0#32 m3 hm3 fun _ => ⟨r', hdr, hdeq⟩
    · rw [ite_eq_right hcs]
      exact wRecDepthExit hl hm' fun m2 hm2 => hQ true r 0#32 m2 hm2 fun _ => ⟨r', hdr, hdeq⟩
  obtain ⟨f0', argVs, hlenV, htrF0, htrArgs, heEq⟩ := trExprS_mkAppSpine_inv (hsp ▸ htr)
  obtain ⟨T0, hf0T⟩ := hasType_apps_head hmE hwf (heEq ▸ heT)
  refine cCall_intro (hWhnfCore hm1 ⟨f0E, hdF0, htrF0⟩ hf0T fun okF f errF m2 hm2 hf => ?_)
  dsimp only; cases okF
  · simp only [↓reduceIte]; exact hFreeErr errF m2 hm2
  · simp only [Bool.true_eq_false, ↓reduceIte]
    obtain ⟨f', ⟨fE1, hdF1, htrF1⟩, hdeqF⟩ := hf rfl
    have happsEq : env.IsDefEq lps.length Δ.toVCtx e' (VExpr.apps f' argVs) A := by
      rw [heEq]; exact isDefEq_apps_head hmE hwf (heEq ▸ heT) hdeqF
    wcall hext (hl.tag_ok Δ lps k f F1 m2 _ hm2 fun ft m3 hm3 _ h6 _ _ _ => ?_); dsimp only
    by_cases hft : ft = 6#32
    · rw [ite_eq_left hft]
      obtain ⟨nm0, domE0, bE0, bi0, rfl⟩ := h6 hft fE1 hdF1
      cases htrF1 with
      | lam _hdom0 htrB0 =>
        rename_i dom0' body0'
        refine ⟨sz.toNat, ?_⟩
        rw [show sz.toNat = (sz.toNat - 1) + 1 by omega]
        refine whnf_beta_loop_deep hl hext (sz.toNat - 1) (mCnt := 1#64) (doms := [])
          (by simp; omega) hszLt rfl rfl hdF1 (by simpa using htrB0) hm3
          fun curF1 mCnt1 nm1 domE1 bodyE1 bi1 doms1 body1' m4 hm1Ge hm1Le hdl1 hf1Eq hdCur1
            htrBody1 hm4 => ?_
        dsimp only [leanTcWhnfBetaCont]
        wcall hext (hl.ctorGet_ok Δ lps k curF1 2#32 F1 m4 _ hm4
          fun bodyP m5 hm5 _ _ _ _ _ hbod _ => ?_)
        have hsub : (sz - mCnt1) * 8#64 = BitVec.ofNat 64 ((argEs.length - mCnt1.toNat) * 8) := by
          rw [bv64_mul8_eq (sz - mCnt1) (by rw [bv64_sub_toNat sz mCnt1 hm1Le]; omega),
            bv64_sub_toNat sz mCnt1 hm1Le, hlenE]
        rw [hsub]
        have hargBoth : ∀ (i : Nat) (hi : i < argEs.length),
            den.expr (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i] ∧
            TrExprS env lkenv lps Δ argEs[i] (argVs[i]'(hlenV.symm ▸ hi)) := fun i hi => by
          have hiSz : i < sz.toNat := hlenE ▸ hi
          refine ⟨?_, htrArgs i hi⟩
          simpa only [hlenE] using hdenRev i hiSz
        wcall hext (hl.exprInstantiate_ok Δ lps k rt bodyP bodyE1 doms1 body1' mCnt1 data revPtrs
          argEs argVs F m5 _ hrt hm5 (hbod rfl nm1 domE1 bodyE1 bi1 hdCur1)
          (hlenP.trans hlenE.symm) hlenV hdl1 (hlenE.symm ▸ hm1Le) hargBoth htrBody1
          fun instRaw m6 hm6 hinst => ?_)
        refine wAdoptExpr hext hl hm6
          (fun ec m7 hm7 => by
            wcall hext (hl.dec_ok Δ lps k rt f F1 m7 _ hrt hm7 fun _ m8 hm8 => hFreeErr ec m8 hm8))
          (fun hi0 => ?_)
        obtain ⟨instE, hdInst, htrInst⟩ := hinst hi0
        have hcntEq : (sz - mCnt1).toNat = argEs.length - mCnt1.toNat := by
          rw [bv64_sub_toNat sz mCnt1 hm1Le, hlenE]
        wcall hext (hl.applyRevArgs_ok Δ lps k rt instRaw instE data revPtrs argEs (sz - mCnt1)
          F m6 _ hrt hm6 hdInst (hlenP.trans hlenE.symm)
          (fun i hi => (hargBoth i hi).1) (by omega) fun appRaw m7 hm7 happ => ?_)
        refine wAdoptExpr hext hl hm7
          (fun ec m8 hm8 => by
            wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m8 _ hrt hm8 fun _ m9 hm9 => ?_)
            wcall hext (hl.dec_ok Δ lps k rt f F1 m9 _ hrt hm9 fun _ m10 hm10 =>
              hFreeErr ec m10 hm10))
          (fun ha0 => ?_)
        have hdropEq : argEs.length - (sz - mCnt1).toNat = mCnt1.toNat := by omega
        have hdApp := happ ha0
        rw [hdropEq] at hdApp
        have htrApp : TrExprS env lkenv lps Δ (lkMkAppSpine instE (argEs.drop mCnt1.toNat))
            (VExpr.apps (body1'.instList (argVs.take mCnt1.toNat)) (argVs.drop mCnt1.toNat)) :=
          trExprS_mkAppSpine_drop hlenV mCnt1.toNat htrInst htrArgs
        have hbeta : env.IsDefEq lps.length Δ.toVCtx (VExpr.apps (VExpr.lam dom0' body0') argVs)
            (VExpr.apps (body1'.instList (argVs.take mCnt1.toNat)) (argVs.drop mCnt1.toNat)) A := by
          have hsplit : argVs = argVs.take mCnt1.toNat ++ argVs.drop mCnt1.toNat :=
            (List.take_append_drop mCnt1.toNat argVs).symm
          have hlenTake : doms1.length = (argVs.take mCnt1.toNat).length := by
            simp [hdl1, List.length_take, hlenV, hlenE, hm1Le]
          have hf1' : VExpr.lam dom0' body0' = VExpr.lams doms1 body1' := hf1Eq
          have hT' : env.HasType lps.length Δ.toVCtx
              (VExpr.apps (VExpr.lams doms1 body1')
                (argVs.take mCnt1.toNat ++ argVs.drop mCnt1.toNat)) A := by
            rw [← hf1', ← hsplit]; exact happsEq.refl_r
          have hres := isDefEq_beta_many_extra hmE hwf hlenTake hT'
          rwa [← hf1', ← hsplit] at hres
        have heAppEq : env.IsDefEq lps.length Δ.toVCtx e' _ A := .trans happsEq hbeta
        refine cCall_intro (hWhnfCoreC hm7 ⟨_, hdApp, htrApp⟩ heAppEq.refl_r
          fun okB rB errB m8 hm8 hrB => ?_); dsimp only
        cases okB
        · simp only [↓reduceIte]
          wcall hext (hl.dec_ok Δ lps k rt appRaw F1 m8 _ hrt hm8 fun _ m9 hm9 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m9 _ hrt hm9 fun _ m10 hm10 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt f F1 m10 _ hrt hm10 fun _ m11 hm11 =>
            hFreeErr errB m11 hm11)
        · simp only [Bool.true_eq_false, ↓reduceIte]
          obtain ⟨rB', hdrB', hdeqB⟩ := hrB rfl
          wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m8 _ hrt hm8 fun _ m9 hm9 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m9 _ hrt hm9 fun _ m10 hm10 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt appRaw F1 m10 _ hrt hm10 fun _ m11 hm11 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m11 _ hrt hm11 fun _ m12 hm12 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt f F1 m12 _ hrt hm12 fun _ m13 hm13 => ?_)
          exact cCall_mono (hFreeVec m13 hm13) fun _ m14 hm14 =>
            hStore rB rB' m14 hm14 hdrB' (.trans heAppEq hdeqB)
    · rw [ite_eq_right hft]
      have hSame : ∀ same m4, (invCore Δ lps k ⋆ F1) m4 →
          leanTcWhnfSameCont Γc rt tc st pool e data sz f cr cp cache Q same m4 :=
        fun same m4 hm4 => by
        dsimp only [leanTcWhnfSameCont]
        by_cases hs2 : same = 2#32
        · rw [ite_eq_left hs2]
          refine wFail hext hl hm4 fun ec m5 hm5 => ?_
          wcall hext (hl.dec_ok Δ lps k rt f F1 m5 _ hrt hm5 fun _ m6 hm6 => hFreeErr ec m6 hm6)
        · rw [ite_eq_right hs2]; by_cases hs0 : same ≠ 0#32
          · rw [ite_eq_left hs0]
            refine cCall_intro (hRedRec hm4 ⟨.app fE aE, hd, htr⟩ heT fun rawRr m5 hm5 hrr => ?_)
            refine wAdoptTcOptRes hext hl hrt hm5
              (fun ec m6 hm6 => by
                wcall hext (hl.dec_ok Δ lps k rt f F1 m6 _ hrt hm6 fun _ m7 hm7 =>
                  hFreeErr ec m7 hm7))
              (by
                wcall hext (hl.inc_ok Δ lps k e F1 m5 _ hm5 fun m6 hm6 => ?_)
                wcall hext (hl.dec_ok Δ lps k rt f F1 m6 _ hrt hm6 fun _ m7 hm7 => ?_)
                refine cCall_mono (hFreeVec m7 hm7) fun _ m8 hm8 => ?_
                wcall hext (hl.dec_ok Δ lps k rt 1#64 F m8 _ hrt hm8 fun _ m9 hm9 =>
                  wRecDepthExit hl hm9 fun m10 hm10 =>
                    hQ true e 0#32 m10 hm10 fun _ => ⟨e', ⟨.app fE aE, hd, htr⟩, heT⟩))
              (fun hrr0 => ?_)
            obtain ⟨rr', hdRr', hdeqRr⟩ := hrr hrr0
            refine cCall_intro (hWhnfCoreC hm5 hdRr' hdeqRr.refl_r fun okR rR errR m6 hm6 hrR => ?_)
            wcall hext (hl.dec_ok Δ lps k rt rawRr F1 m6 _ hrt hm6 fun _ m7 hm7 => ?_)
            wcall hext (hl.dec_ok Δ lps k rt f F1 m7 _ hrt hm7 fun _ m8 hm8 => ?_)
            refine cCall_mono (hFreeVec m8 hm8) fun _ m9 hm9 => ?_
            wcall hext (hl.dec_ok Δ lps k rt 1#64 F m9 _ hrt hm9 fun _ m10 hm10 =>
              wRecDepthExit hl hm10 fun m11 hm11 =>
                hQ okR rR errR m11 hm11 fun hok =>
                  let ⟨r', hdr', hdeqR⟩ := hrR hok; ⟨r', hdr', .trans hdeqRr hdeqR⟩)
          · rw [ite_eq_right hs0]
            wcall hext (hl.applyRevArgs_ok Δ lps k rt f fE1 data revPtrs argEs sz F m4 _ hrt hm4
              hdF1 (hlenP.trans hlenE.symm)
              (fun i hi => by simpa only [hlenE] using hdenRev i (hlenE ▸ hi))
              (by omega) fun appRaw m5 hm5 happ => ?_)
            refine wAdoptExpr hext hl hm5
              (fun ec m6 hm6 => by
                wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m6 _ hrt hm6 fun _ m7 hm7 =>
                  hFreeErr ec m7 hm7))
              (fun ha0 => ?_)
            have hdApp : den.expr appRaw (lkMkAppSpine fE1 argEs) := by
              have h := happ ha0; rw [hlenE, Nat.sub_self, List.drop_zero] at h; exact h
            have htrApp : TrExprS env lkenv lps Δ (lkMkAppSpine fE1 argEs) (VExpr.apps f' argVs) :=
              trExprS_mkAppSpine hlenV htrF1 htrArgs
            refine cCall_intro (hWhnfCoreC hm5 ⟨_, hdApp, htrApp⟩ happsEq.refl_r
              fun okA rA errA m6 hm6 hrA => ?_); dsimp only
            cases okA
            · simp only [↓reduceIte]
              wcall hext (hl.dec_ok Δ lps k rt appRaw F1 m6 _ hrt hm6 fun _ m7 hm7 => ?_)
              wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m7 _ hrt hm7 fun _ m8 hm8 =>
                hFreeErr errA m8 hm8)
            · simp only [Bool.true_eq_false, ↓reduceIte]
              obtain ⟨rA', hdrA', hdeqA⟩ := hrA rfl
              wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m6 _ hrt hm6 fun _ m7 hm7 => ?_)
              wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m7 _ hrt hm7 fun _ m8 hm8 => ?_)
              wcall hext (hl.dec_ok Δ lps k rt appRaw F1 m8 _ hrt hm8 fun _ m9 hm9 => ?_)
              wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m9 _ hrt hm9 fun _ m10 hm10 => ?_)
              exact cCall_mono (hFreeVec m10 hm10) fun _ m11 hm11 =>
                hStore rA rA' m11 hm11 hdrA' (.trans happsEq hdeqA)
      by_cases hfeq : f = f0
      · rw [ite_eq_left hfeq]; exact hSame 1#32 m3 hm3
      · rw [ite_eq_right hfeq]
        wcall hext (hl.exprEqv_ok Δ lps k rt pool f f0 F1 m3 _ hrt hm3 fun (same, ()) m4 hm4 =>
          hSame same m4 hm4)

/-! ## 5. Field 8: `quot_rec_deep_wp` (`leanTcQuotReduceRecSpec`) -/

/-- Field 8: `lean__tc_quot_reduce_rec` (`leanTcQuotReduceRecSpec`), walking both `Quot.lift`
(`mkPos = 5`) and `Quot.ind` (`mkPos = 4`) branches with extra trailing args via
`lk_tc_mk_app_slice`! -/
theorem quot_rec_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt e e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A) (hq : lkenv.quotInit = true)
    (hWhnf : ∀ F', LkWhnfOk env lkenv tc invCore den Γc k Δ lps F')
    (hQ : OptDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcQuotReduceRecSpec Γc (rt, tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcQuotReduceRecSpec]
  wcall hext (hl.getAppFn_ok Δ lps k e eE F m _ hm hdE fun fn m1 hm1 hfn => ?_)
  rcases hfn with ⟨hdE0, args0, hsp0, hdFn, hna0⟩
  wcall hext (hl.tag_ok Δ lps k fn F m1 _ hm1 fun ft m2 hm2 h4 _ _ _ _ => ?_); dsimp only
  by_cases hft : ft ≠ 4#32
  · rw [ite_eq_left hft]; exact hQ true false 0#64 0#32 m2 hm2 fun _ hc => by cases hc
  · rw [ite_eq_right hft]
    obtain ⟨fnNmN, us0, rfl⟩ := h4 (Decidable.of_not_not hft) hdE0 hdFn
    wcall hext (hl.ctorGet_ok Δ lps k fn 0#32 F m2 _ hm2 fun fnNm m3 hm3 _ _ _ hfnNm _ _ _ => ?_)
    wcall hext (hl.isQuotName_ok Δ lps k fnNm fnNmN F m3 _ hm3 (hfnNm rfl fnNmN us0 hdFn)
      fun qk m4 hm4 _ hq2 hq3 => ?_); dsimp only
    by_cases hqk : qk ≠ 2#32 ∧ qk ≠ 3#32
    · rw [ite_eq_left hqk]; exact hQ true false 0#64 0#32 m4 hm4 fun _ hc => by cases hc
    · rw [ite_eq_right hqk]
      have hqk23 : qk = 2#32 ∨ qk = 3#32 := by
        by_cases h2 : qk = 2#32
        · exact Or.inl h2
        · exact Or.inr (Decidable.of_not_not fun h3 => hqk ⟨h2, h3⟩)
      dsimp only [leanTcQuotReduceBody]
      let mkPos : BitVec 64 := if qk = 2#32 then 5#64 else 4#64
      refine wCollectArgs hext hl hrt hm4 hdE
        (fun m5 hm5 => by
          rw [ite_eq_left rfl]
          refine wFail hext hl hm5 fun ec m6 hm6 => ?_
          wcall hext (hl.u64VecFree_ok Δ lps k rt 0#64 F m6 _ hrt hm6 fun m7 hm7 =>
            hQ false false 0#64 ec m7 hm7 fun hc => by cases hc))
        (fun data sz hdP hdE1 argEs argPtrs m5 hhd0 hdz hszLt hsp1 hna1 hlenE hlenP hdHd hdenArgs
          hbf => ?_)
      rw [ite_eq_right hhd0]
      let F1 : Mem 64 → Prop := if data = 0#64 then F else array64 data argPtrs ⋆ F
      have hm5 : (invCore Δ lps k ⋆ F1) m5 := hbf
      have hFreeRet : ∀ (res : Tup Val tExpOE) m', (invCore Δ lps k ⋆ F1) m' →
          (res.1 = true → res.2.1 = true → ∃ r', denVOf env lkenv lps den.expr Δ res.2.2.1 r' ∧
            env.IsDefEq lps.length Δ.toVCtx e' r' A) →
          cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'') m' :=
        fun ⟨ok, hv, r, ec, ⟨⟩⟩ m' hm' hres =>
          wVecFree hext hl hrt hm' fun m'' hm'' => hQ ok hv r ec m'' hm'' hres
      by_cases hsz : mkPos.ult sz = false
      · rw [ite_eq_left hsz]
        exact hFreeRet (true, false, 0#64, 0#32, ()) m5 hm5 fun _ hc => by cases hc
      · rw [ite_eq_right hsz]
        have hmpLt : mkPos.toNat < sz.toNat := by
          have : mkPos.ult sz = true := by cases h : mkPos.ult sz <;> simp_all
          exact (bv64_ult_iff mkPos sz).mp this
        have hmpPos : 4 ≤ mkPos.toNat ∧ mkPos.toNat ≤ 5 := by
          rcases hqk23 with h2 | h3
          · simp [mkPos, h2]
          · simp [mkPos, h3]
        have hdataNe : data ≠ 0#64 := fun hd0 => by
          have hz := hdz hd0; rw [hz] at hmpLt; exact absurd hmpLt (Nat.not_lt_zero _)
        have ⟨hhdEq, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hna1 (hsp0.symm.trans hsp1)
        subst hhdEq
        obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, heEq⟩ := trExprS_mkAppSpine_inv (hsp1 ▸ htrE)
        cases htrHd with
        | const hls =>
          rename_i fnUs'
          have hmpP : mkPos.toNat < argPtrs.length := hlenP.symm ▸ hmpLt
          have hmpE : mkPos.toNat < argEs.length := hlenE.symm ▸ hmpLt
          have hmpV : mkPos.toNat < argVs.length := hlenV.symm ▸ hmpE
          obtain ⟨Tmaj, hmajT⟩ := hasType_apps_arg hmE hwf (heEq ▸ heT) mkPos.toNat hmpV
          obtain ⟨Rmaj, hRmaj⟩ := bufFrame_rd64 hm5 hdataNe hmpP
          have hmulMp : mkPos * 8#64 = BitVec.ofNat 64 (mkPos.toNat * 8) :=
            bv64_mul8_eq mkPos (by omega)
          rw [← hmulMp] at hRmaj
          refine ⟨argPtrs[mkPos.toNat]'hmpP, Rmaj, hRmaj, ?_⟩
          refine cCall_intro (hWhnf F1 hm5 ⟨argEs[mkPos.toNat]'hmpE, hdenArgs _ hmpLt,
            htrArgs _ hmpE⟩ hmajT fun rawMk m6 hm6 hmk => ?_)
          refine wAdoptTcRes hext hl hrt hm6
            (fun ec m7 hm7 => hFreeRet (false, false, 0#64, ec, ()) m7 hm7 fun hc => by cases hc)
            (fun hmk0 => ?_)
          obtain ⟨mk', ⟨mkE, hdMkE, htrMkE⟩, hdeqMk⟩ := hmk hmk0
          have hDecFree : ∀ (res : Tup Val tExpOE) m', (invCore Δ lps k ⋆ F1) m' →
              (res.1 = true → res.2.1 = true → ∃ r', denVOf env lkenv lps den.expr Δ res.2.2.1 r' ∧
                env.IsDefEq lps.length Δ.toVCtx e' r' A) →
              cDec Γc rt rawMk (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
                (fun m'' => Q res m'')) m' := fun res m' hm' hres => by
            wcall hext (hl.dec_ok Δ lps k rt rawMk F1 m' _ hrt hm' fun _ m'' hm'' =>
              hFreeRet res m'' hm'' hres)
          wcall hext (hl.getAppFn_ok Δ lps k rawMk mkE F1 m6 _ hm6 hdMkE
            fun mkFn m7 hm7 hmkFn => ?_)
          rcases hmkFn with ⟨mkHdE, mkArgs0, hmkSp0, hdMkFn, hmkNa0⟩
          wcall hext (hl.tag_ok Δ lps k mkFn F1 m7 _ hm7 fun mt m8 hm8 h4m _ _ _ _ => ?_)
          dsimp only
          by_cases hmt : mt ≠ 4#32
          · rw [ite_eq_left hmt]
            exact hDecFree (true, false, 0#64, 0#32, ()) m8 hm8 fun _ hc => by cases hc
          · rw [ite_eq_right hmt]
            obtain ⟨mkNmN, mkUs, rfl⟩ := h4m (Decidable.of_not_not hmt) mkHdE hdMkFn
            wcall hext (hl.ctorGet_ok Δ lps k mkFn 0#32 F1 m8 _ hm8
              fun mkNm m9 hm9 _ _ _ hmkNm _ _ _ => ?_)
            wcall hext (hl.isQuotName_ok Δ lps k mkNm mkNmN F1 m9 _ hm9
              (hmkNm rfl mkNmN mkUs hdMkFn) fun mq m10 hm10 hq1 _ _ => ?_); dsimp only
            by_cases hmq : mq ≠ 1#32
            · rw [ite_eq_left hmq]
              exact hDecFree (true, false, 0#64, 0#32, ()) m10 hm10 fun _ hc => by cases hc
            · rw [ite_eq_right hmq]
              have hmkNmEq : mkNmN = lkStrName2 "Quot" "mk" := hq1 (Decidable.of_not_not hmq)
              subst hmkNmEq
              wcall hext (hl.getAppNumArgs_ok Δ lps k rawMk mkE F1 m10 _ hm10 hdMkE
                fun ma m11 hm11 hma => ?_); dsimp only
              by_cases hma3 : ma ≠ 3#64
              · rw [ite_eq_left hma3]
                exact hDecFree (true, false, 0#64, 0#32, ()) m11 hm11 fun _ hc => by cases hc
              · rw [ite_eq_right hma3]
                rcases hma with ⟨mkHd1, mkArgs1, hmkSp1, hmkLen1, hmkNa1⟩
                have ⟨hmkH, hmkAs⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hmkNa1
                  (hmkSp0.symm.trans hmkSp1)
                subst hmkH
                have hlen3 : mkArgs1.length = 3 := by rw [hmkLen1, Decidable.of_not_not hma3]; rfl
                rcases mkArgs1 with _ | ⟨αME, _ | ⟨rME, _ | ⟨aME, _ | _⟩⟩⟩ <;> try cases hlen3
                dsimp only [lkMkAppSpine, List.foldl] at hmkSp1
                have h3P : 3 < argPtrs.length := by omega
                have h3E : 3 < argEs.length := by omega
                obtain ⟨Rf, hRf⟩ := bufFrame_rd64 hm11 hdataNe h3P
                refine ⟨argPtrs[3]'h3P, Rf, hRf, ?_⟩
                wcall hext (hl.ctorGet_ok Δ lps k rawMk 1#32 F1 m11 _ hm11
                  fun aP m12 hm12 _ _ haP _ _ _ _ => ?_)
                have hdA : den.expr aP aME := haP rfl _ aME (hmkSp1 ▸ hdMkE)
                wcall hext (hl.inc_ok Δ lps k (argPtrs[3]'h3P) F1 m12 _ hm12 fun m13 hm13 => ?_)
                wcall hext (hl.inc_ok Δ lps k aP F1 m13 _ hm13 fun m14 hm14 => ?_)
                wcall hext (hl.exprMkApp_ok Δ lps k rt (argPtrs[3]'h3P) aP (argEs[3]'h3E) aME F1
                  m14 _ hrt hm14 (hdenArgs 3 (by omega)) hdA fun rRaw m15 hm15 hrRaw => ?_)
                refine wAdoptExpr hext hl hm15
                  (fun ec m16 hm16 => hDecFree (false, false, 0#64, ec, ()) m16 hm16
                    fun hc => by cases hc)
                  (fun hr0 => ?_)
                -- Derive core `Quot.lift` / `Quot.ind` reduction on the first `mkPos + 1` args!
                obtain ⟨mkHd', mkVs, hmkLenV, htrMkHd, htrMkArgs, hmkEq⟩ :=
                  trExprS_mkAppSpine_inv (argEs := [αME, rME, aME]) (hmkSp1 ▸ htrMkE)
                cases htrMkHd with
                | const hmkLs =>
                  rcases mkVs with _ | ⟨αM', _ | ⟨rM', _ | ⟨aM', _ | _⟩⟩⟩ <;> try cases hmkLenV
                  have htrAM : TrExprS env lkenv lps Δ aME aM' := htrMkArgs 2 (by simp)
                  have h3V : 3 < argVs.length := by omega
                  have htrFA : TrExprS env lkenv lps Δ (.app (argEs[3]'h3E) aME)
                      (.app (argVs[3]'h3V) aM') := .app (htrArgs 3 h3E) htrAM
                  have hCoreRed : env.IsDefEq lps.length Δ.toVCtx e'
                      (VExpr.apps (.app (argVs[3]'h3V) aM') (argVs.drop (mkPos.toNat + 1))) A := by
                    have hsplit : argVs = argVs.take (mkPos.toNat + 1) ++
                        argVs.drop (mkPos.toNat + 1) :=
                      (List.take_append_drop (mkPos.toNat + 1) argVs).symm
                    have hT0 : env.HasType lps.length Δ.toVCtx
                        (VExpr.apps (VExpr.apps (.const (lkNameToVName fnNmN) fnUs')
                          (argVs.take (mkPos.toNat + 1))) (argVs.drop (mkPos.toNat + 1))) A := by
                      rw [← VExpr.apps_append, ← hsplit, ← heEq]; exact heT
                    obtain ⟨Tpre, hTpre⟩ := hasType_apps_head hmE hwf hT0
                    have hPreRed : env.IsDefEq lps.length Δ.toVCtx
                        (VExpr.apps (.const (lkNameToVName fnNmN) fnUs')
                          (argVs.take (mkPos.toNat + 1)))
                        (.app (argVs[3]'h3V) aM') Tpre := by
                      rcases hqk23 with h2 | h3
                      · have hfnLift : fnNmN = lkStrName2 "Quot" "lift" := hq2 h2
                        have hmp5 : mkPos.toNat = 5 := by simp [mkPos, h2]
                        have hlen6 : (argVs.take (mkPos.toNat + 1)).length = 6 := by
                          simp [List.length_take]; omega
                        rcases htk : argVs.take (mkPos.toNat + 1) with
                          _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;>
                          try (rw [htk] at hlen6; cases hlen6)
                        have hv3 : v3 = argVs[3]'h3V := by
                          have := congrArg (fun l => l[3]?) htk
                          simp [List.getElem?_eq_getElem h3V, hmp5] at this
                          exact this.symm
                        have hv5 : v5 = argVs[mkPos.toNat]'hmpV := by
                          have := congrArg (fun l => l[5]?) htk
                          simp [hmp5, List.getElem?_eq_getElem (hmp5 ▸ hmpV)] at this
                          simpa [hmp5] using this.symm
                        subst hfnLift; rw [htk] at hTpre; rw [hv3] at hTpre ⊢
                        exact hr.quot_lift_red_sound hwf hq hTpre (hv5 ▸ hmkEq ▸ hdeqMk)
                      · have hne2 : qk ≠ 2#32 := by rw [h3]; decide
                        have hfnInd : fnNmN = lkStrName2 "Quot" "ind" := hq3 h3
                        have hmp4 : mkPos.toNat = 4 := by simp [mkPos, hne2]
                        have hlen5 : (argVs.take (mkPos.toNat + 1)).length = 5 := by
                          simp [List.length_take]; omega
                        rcases htk : argVs.take (mkPos.toNat + 1) with
                          _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;>
                          try (rw [htk] at hlen5; cases hlen5)
                        have hv3 : v3 = argVs[3]'h3V := by
                          have := congrArg (fun l => l[3]?) htk
                          simp [List.getElem?_eq_getElem h3V, hmp4] at this
                          exact this.symm
                        have hv4 : v4 = argVs[mkPos.toNat]'hmpV := by
                          have := congrArg (fun l => l[4]?) htk
                          simp [hmp4, List.getElem?_eq_getElem (hmp4 ▸ hmpV)] at this
                          simpa [hmp4] using this.symm
                        subst hfnInd; rw [htk] at hTpre; rw [hv3] at hTpre ⊢
                        exact hr.quot_ind_red_sound hwf hq hTpre (hv4 ▸ hmkEq ▸ hdeqMk)
                    have hApp := isDefEq_apps_head hmE hwf hT0 hPreRed
                    rwa [← VExpr.apps_append, ← hsplit, ← heEq] at hApp
                  let ea : BitVec 64 := mkPos + 1#64
                  have heaEq : ea.toNat = mkPos.toNat + 1 :=
                    bv64_add_toNat mkPos 1#64 (by simp; omega)
                  by_cases hea : ea.ult sz = true
                  · rw [ite_eq_left hea]
                    have heaLt : ea.toNat < sz.toNat := (bv64_ult_iff ea sz).mp hea
                    have hcntEq : (sz - ea).toNat = sz.toNat - ea.toNat :=
                      bv64_sub_toNat sz ea (Nat.le_of_lt heaLt)
                    wcall hext (hl.mkAppSlice_ok Δ lps k rt rRaw (.app (argEs[3]'h3E) aME) data
                      argPtrs argEs ea (sz - ea) F m15 _ hrt (bufFrame_eq_ite.mp hm15)
                      (fun hd0 => absurd hd0 hdataNe) (hrRaw hr0) (hlenP.trans hlenE.symm)
                      (fun i hi => hdenArgs i (hlenE ▸ hi)) (by omega) fun r2 m16 hm16 hr2 => ?_)
                    dsimp only; by_cases hr20 : r2 = 0#64
                    · rw [ite_eq_left hr20]
                      refine wFail hext hl (bufFrame_eq_ite.mpr hm16) fun ec m17 hm17 => ?_
                      wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m17 _ hrt hm17 fun _ m18 hm18 =>
                        hDecFree (false, false, 0#64, ec, ()) m18 hm18 fun hc => by cases hc)
                    · rw [ite_eq_right hr20]
                      wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m16 _ hrt (bufFrame_eq_ite.mpr hm16)
                        fun _ m17 hm17 =>
                          hDecFree (true, true, r2, 0#32, ()) m17 hm17 fun _ _ => ?_)
                      have htakeAll : (argEs.drop ea.toNat).take (sz - ea).toNat =
                          argEs.drop (mkPos.toNat + 1) := by
                        rw [heaEq, List.take_of_length_le (by simp [hlenE, hcntEq, heaEq])]
                      exact ⟨_, ⟨_, htakeAll ▸ hr2 hr20,
                        trExprS_mkAppSpine_drop hlenV (mkPos.toNat + 1) htrFA htrArgs⟩, hCoreRed⟩
                  · rw [ite_eq_right hea]
                    have heaGe : sz.toNat ≤ ea.toNat :=
                      (bv64_ult_false_iff ea sz).mp (by cases h : ea.ult sz <;> simp_all)
                    have hdropNil : argVs.drop (mkPos.toNat + 1) = [] :=
                      List.drop_eq_nil_of_le (by omega)
                    rw [hdropNil] at hCoreRed
                    exact hDecFree (true, true, rRaw, 0#32, ()) m15 hm15 fun _ _ =>
                      ⟨.app (argVs[3]'h3V) aM', ⟨_, hrRaw hr0, htrFA⟩, hCoreRed⟩

/-! ## 6. Fields 9–12: `mk_nullary_cnstr`, `expand_eta_struct`, `to_cnstr_when_{K,structure}` -/

/-- Field 9: `lean__tc_mk_nullary_cnstr` (`leanTcMkNullaryCnstrSpec`), guarded by `IsKTargetInEnv`
and `HeadIsConst` — discharges universal K-equality directly via `VEnv.IsDefEq.proofIrrel`! -/
theorem mk_nullary_cnstr_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt iv ty np indV ty' w F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hiv : aux.inductVal iv indV)
    (hkTgt : IsKTargetInEnv env lkenv indV)
    (hnp : np.toNat = indV.numParams)
    (hhead : HeadIsConst den.expr ty indV.toConstantVal.name)
    (hd : denVOf env lkenv lps den.expr Δ ty ty')
    (htyT : env.HasType lps.length Δ.toVCtx ty' (.sort w))
    (hQ : ∀ ok hv nc err m', (invCore Δ lps k ⋆ F) m' →
      (ok = true → hv = true → ∃ ncE nc' T,
        den.expr nc ncE ∧ TrExprS env lkenv lps Δ ncE nc' ∧
        env.HasType lps.length Δ.toVCtx nc' T ∧
        (∀ e' w', env.HasType lps.length Δ.toVCtx e' ty' →
          env.IsDefEq lps.length Δ.toVCtx ty' T (.sort w') →
          env.IsDefEq lps.length Δ.toVCtx e' nc' ty')) →
      Q (ok, hv, nc, err, ()) m') :
    leanTcMkNullaryCnstrSpec Γc (rt, tc, iv, ty, np, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  obtain ⟨tyE, hdTy, htrTy⟩ := hd
  obtain ⟨usH, argsH, hdTyH⟩ := hhead
  have htyEq : tyE = lkMkAppSpine (.const indV.toConstantVal.name usH) argsH :=
    hl.denExpr_func ty tyE _ hdTy hdTyH
  dsimp only [leanTcMkNullaryCnstrSpec]
  refine wCollectArgs hext hl hrt hm hdTy
    (fun m1 hm1 => by
      rw [ite_eq_left rfl]
      refine wFail hext hl hm1 fun ec m2 hm2 => ?_
      wcall hext (hl.u64VecFree_ok Δ lps k rt 0#64 F m2 _ hrt hm2 fun m3 hm3 =>
        hQ false false 0#64 ec m3 hm3 fun hc => by cases hc))
    (fun data sz d dE argEs argPtrs m1 hd0 hdz hszLt hsp hna hlenE hlenP hdD hdenArgs hbf => ?_)
  rw [ite_eq_right hd0]
  let F1 : Mem 64 → Prop := if data = 0#64 then F else array64 data argPtrs ⋆ F
  have hm1 : (invCore Δ lps k ⋆ F1) m1 := hbf
  have hFreeRet : ∀ (res : Tup Val tExpOE) m', (invCore Δ lps k ⋆ F1) m' →
      (res.1 = true → res.2.1 = true → ∃ ncE nc' T,
        den.expr res.2.2.1 ncE ∧ TrExprS env lkenv lps Δ ncE nc' ∧
        env.HasType lps.length Δ.toVCtx nc' T ∧
        (∀ e' w', env.HasType lps.length Δ.toVCtx e' ty' →
          env.IsDefEq lps.length Δ.toVCtx ty' T (.sort w') →
          env.IsDefEq lps.length Δ.toVCtx e' nc' ty')) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'') m' :=
    fun ⟨ok, hv, nc, ec, ⟨⟩⟩ m' hm' hres =>
      wVecFree hext hl hrt hm' fun m'' hm'' => hQ ok hv nc ec m'' hm'' hres
  have ⟨hdEeq, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hna (htyEq.symm.trans hsp)
  subst hdEeq
  wcall hext (hl.tag_ok Δ lps k d F1 m1 _ hm1 fun dt m2 hm2 _ _ _ _ _ => ?_); dsimp only
  by_cases hdt : dt ≠ 4#32
  · rw [ite_eq_left hdt]
    exact hFreeRet (true, false, 0#64, 0#32, ()) m2 hm2 fun _ hc => by cases hc
  · rw [ite_eq_right hdt]
    wcall hext (hl.inductValCtors_ok Δ lps k iv indV F1 m2 _ hm2 hiv fun ctors m3 hm3 hcs hne => ?_)
    dsimp only; by_cases hcEmpty : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hcEmpty]
      exact hFreeRet (true, false, 0#64, 0#32, ()) m3 hm3 fun _ hc => by cases hc
    · rw [ite_eq_right hcEmpty]
      obtain ⟨_, _, ctorNm, hctorsEq, hKprop⟩ := hkTgt
      rw [hctorsEq] at hcs
      wcall hext (hl.listHead_ok Δ lps k ctors ctorNm [] F1 m3 _ hm3 hcs fun cn m4 hm4 hcn => ?_)
      wcall hext (hl.ctorGet_ok Δ lps k d 1#32 F1 m4 _ hm4 fun lvls m5 hm5 _ _ _ _ hlv _ _ => ?_)
      wcall hext (hl.inc_ok Δ lps k cn F1 m5 _ hm5 fun m6 hm6 => ?_)
      wcall hext (hl.inc_ok Δ lps k lvls F1 m6 _ hm6 fun m7 hm7 => ?_)
      wcall hext (hl.exprMkConst_ok Δ lps k rt cn ctorNm lvls usH F1 m7 _ hrt hm7 hcn
        (hlv rfl _ usH hdD).1 fun cRaw m8 hm8 hcRaw => ?_)
      refine wAdoptExpr hext hl hm8
        (fun ec m9 hm9 => hFreeRet (false, false, 0#64, ec, ()) m9 hm9 fun hc => by cases hc)
        (fun hc0 => ?_)
      obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, htyVeq⟩ := trExprS_mkAppSpine_inv (hsp ▸ htrTy)
      cases htrHd with
      | const hls =>
        rename_i us'
        obtain ⟨hnpLe, htyProp, T, hncT⟩ := hKprop hwf hls (htyVeq ▸ htyT)
        let cnt : BitVec 64 := if np.ult sz = true then np else sz
        have hcntEq : cnt.toNat = indV.numParams := by
          by_cases hlt : np.ult sz = true
          · simp [cnt, hlt, hnp]
          · have hge : sz.toNat ≤ np.toNat :=
              (bv64_ult_false_iff np sz).mp (by cases h : np.ult sz <;> simp_all)
            have : sz.toNat = indV.numParams := by omega
            simp [cnt, hlt, this]
        wcall hext (hl.mkAppSlice_ok Δ lps k rt cRaw (.const ctorNm usH) data argPtrs argEs 0#64
          cnt F m8 _ hrt (bufFrame_eq_ite.mp hm8)
          (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenE, hdz hd0]; rfl))
          (hcRaw hc0) (hlenP.trans hlenE.symm)
          (fun i hi => hdenArgs i (hlenE ▸ hi)) (by simp [hcntEq]; omega) fun r m9 hm9 hr => ?_)
        dsimp only; by_cases hr0 : r = 0#64
        · rw [ite_eq_left hr0]
          refine wFail hext hl (bufFrame_eq_ite.mpr hm9) fun ec m10 hm10 => ?_
          wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m10 _ hrt hm10 fun _ m11 hm11 =>
            hFreeRet (false, false, 0#64, ec, ()) m11 hm11 fun hc => by cases hc)
        · rw [ite_eq_right hr0]
          wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m9 _ hrt (bufFrame_eq_ite.mpr hm9)
            fun _ m10 hm10 => hFreeRet (true, true, r, 0#32, ()) m10 hm10 fun _ _ => ?_)
          have htrNc : TrExprS env lkenv lps Δ
              (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
              (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take indV.numParams)) := by
            simpa only [hcntEq, List.drop_zero] using
              trExprS_mkAppSpine_slice hlenV 0 cnt.toNat (.const hls) htrArgs
          exact ⟨_, _, T, hr hr0, htrNc, hncT,
            isDefEq_of_proofIrrel_nullary (htyVeq.symm ▸ htyProp) hncT⟩

private theorem expand_eta_loop_deep {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt iName e eE data argPtrs indNm baseE nfields F Q}
    (hrt : rtOk rt) (hnm : den.name iName indNm) (he : den.expr e eE)
    (hnfLt : nfields < 2 ^ 63)
    (hFreeErr : ∀ ec m', bufFrame invCore Δ lps k data argPtrs F m' →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q (false, 0#64, ec, ()) m'') m')
    (hDone : ∀ res m', bufFrame invCore Δ lps k data argPtrs F m' →
      den.expr res (lkMkAppSpine baseE ((List.range nfields).map (fun j => .proj indNm j eE))) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q (true, res, 0#32, ()) m'') m') :
    ∀ (rem : Nat) (i res : BitVec 64) (m : Mem 64),
      i.toNat + rem = nfields →
      bufFrame invCore Δ lps k data argPtrs F m →
      den.expr res (lkMkAppSpine baseE ((List.range i.toNat).map (fun j => .proj indNm j eE))) →
      recExpandEtaLoop Γc rt tc iName e data Q rem i res m
  | 0, i, res, m, hsum, hm, hdRes => by
    dsimp only [recExpandEtaLoop]
    have hiEq : i.toNat = nfields := by omega
    wcall hext (hl.dec_ok Δ lps k rt 1#64 _ m _ hrt hm fun _ m1 hm1 =>
      hDone res m1 hm1 (hiEq ▸ hdRes))
  | rem + 1, i, res, m, hsum, hm, hdRes => by
    dsimp only [recExpandEtaLoop]
    let F1 : Mem 64 → Prop := if data = 0#64 then F else array64 data argPtrs ⋆ F
    have hm1 : (invCore Δ lps k ⋆ F1) m := hm
    wcall hext (hl.inc_ok Δ lps k iName F1 m _ hm1 fun m2 hm2 => ?_)
    wcall hext (hl.box_ok Δ lps k i F1 m2 _ hm2 (by omega) fun boxI m3 hm3 hbox => ?_)
    wcall hext (hl.inc_ok Δ lps k e F1 m3 _ hm3 fun m4 hm4 => ?_)
    wcall hext (hl.exprMkProj_ok Δ lps k rt iName indNm boxI i.toNat e eE F1 m4 _ hrt hm4
      hnm hbox he fun prRaw m5 hm5 hpr => ?_)
    refine wAdoptExpr hext hl hm5
      (fun ec m6 hm6 => by
        wcall hext (hl.dec_ok Δ lps k rt res F1 m6 _ hrt hm6 fun _ m7 hm7 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m7 _ hrt hm7 fun _ m8 hm8 => hFreeErr ec m8 hm8))
      (fun hpr0 => ?_)
    wcall hext (hl.exprMkApp_ok Δ lps k rt res prRaw _ (.proj indNm i.toNat eE) F1 m5 _ hrt hm5
      hdRes (hpr hpr0) fun nxt m6 hm6 hnxt => ?_); dsimp only
    by_cases hn0 : nxt = 0#64
    · rw [ite_eq_left hn0]
      refine wFail hext hl hm6 fun ec m7 hm7 => ?_
      wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m7 _ hrt hm7 fun _ m8 hm8 => ?_)
      wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m8 _ hrt hm8 fun _ m9 hm9 => ?_)
      wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m9 _ hrt hm9 fun _ m10 hm10 => hFreeErr ec m10 hm10)
    · rw [ite_eq_right hn0]
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add_toNat i 1#64 (by simp; omega)
      have hdNxt : den.expr nxt (lkMkAppSpine baseE
          ((List.range (i + 1#64).toNat).map (fun j => .proj indNm j eE))) := by
        rw [hi1, List.range_succ, List.map_append, List.map_singleton, lkMkAppSpine_append]
        exact hnxt hn0
      wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m6 _ hrt hm6 fun _ m7 hm7 => ?_)
      wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m7 _ hrt hm7 fun _ m8 hm8 =>
        expand_eta_loop_deep hl hext hrt hnm he hnfLt hFreeErr hDone rem (i + 1#64) nxt m8
          (by omega) hm8 hdNxt)

/-- Field 10: `lean__tc_expand_eta_struct` (`leanTcExpandEtaStructSpec`, including full
`recExpandEtaLoop` `while (i < nfields)` induction!), guarded by `IsEtaStructInEnv` &
`HeadIsConst`. -/
theorem expand_eta_struct_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt iv eType e indV eTy' e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hiv : aux.inductVal iv indV)
    (heta : IsEtaStructInEnv env lkenv indV)
    (hhead : HeadIsConst den.expr eType indV.toConstantVal.name)
    (hdTy : denVOf env lkenv lps den.expr Δ eType eTy')
    (hdE : denVOf env lkenv lps den.expr Δ e e')
    (heTy : env.HasType lps.length Δ.toVCtx e' eTy')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ExpDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcExpandEtaStructSpec Γc (rt, tc, iv, eType, e, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  obtain ⟨eTyE, hdETy, htrETy⟩ := hdTy
  obtain ⟨eE, hdEE, htrEE⟩ := hdE
  obtain ⟨usH, argsH, hdTyH⟩ := hhead
  have htyEq : eTyE = lkMkAppSpine (.const indV.toConstantVal.name usH) argsH :=
    hl.denExpr_func eType eTyE _ hdETy hdTyH
  dsimp only [leanTcExpandEtaStructSpec]
  refine wCollectArgs hext hl hrt hm hdETy
    (fun m1 hm1 => by
      dsimp only [recEtaAfterCollect]; rw [ite_eq_left rfl]
      refine wFail hext hl hm1 fun ec m2 hm2 => ?_
      wcall hext (hl.u64VecFree_ok Δ lps k rt 0#64 F m2 _ hrt hm2 fun m3 hm3 =>
        hQ false 0#64 ec m3 hm3 fun hc => by cases hc))
    (fun data sz ind indE argEs argPtrs m1 hind0 hdz hszLt hsp hna hlenE hlenP hdInd hdenArgs
      hbf => ?_)
  dsimp only [recEtaAfterCollect]; rw [ite_eq_right hind0]
  let F1 : Mem 64 → Prop := if data = 0#64 then F else array64 data argPtrs ⋆ F
  have hm1 : (invCore Δ lps k ⋆ F1) m1 := hbf
  have hFreeRet : ∀ (res : Tup Val tExpE) m', (invCore Δ lps k ⋆ F1) m' →
      (res.1 = true → ∃ r', denVOf env lkenv lps den.expr Δ res.2.1 r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'') m' :=
    fun ⟨ok, r, ec, ⟨⟩⟩ m' hm' hres =>
      wVecFree hext hl hrt hm' fun m'' hm'' => hQ ok r ec m'' hm'' hres
  have hRetOrig : ∀ m', (invCore Δ lps k ⋆ F1) m' →
      cInc Γc e (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q (true, e, 0#32, ()) m'')) m' := fun m' hm' => by
    wcall hext (hl.inc_ok Δ lps k e F1 m' _ hm' fun m'' hm'' =>
      hFreeRet (true, e, 0#32, ()) m'' hm'' fun _ => ⟨e', ⟨eE, hdEE, htrEE⟩, heT⟩)
  have ⟨hdEeq, _⟩ := lkMkAppSpine_inj (fun _ _ h => by cases h) hna (htyEq.symm.trans hsp)
  subst hdEeq
  wcall hext (hl.tag_ok Δ lps k ind F1 m1 _ hm1 fun it m2 hm2 _ _ _ _ _ => ?_); dsimp only
  by_cases hit : it ≠ 4#32
  · rw [ite_eq_left hit]; exact hRetOrig m2 hm2
  · rw [ite_eq_right hit]
    wcall hext (hl.inductValCtors_ok Δ lps k iv indV F1 m2 _ hm2 hiv fun ctors m3 hm3 hcs _ => ?_)
    dsimp only; by_cases hcEmpty : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hcEmpty]; exact hRetOrig m3 hm3
    · rw [ite_eq_right hcEmpty]
      obtain ⟨_, _, ctorNm, cv, hctorsEq, hcvFind, _, _, hnfLt, hEtaRule⟩ := heta
      rw [hctorsEq] at hcs
      wcall hext (hl.listHead_ok Δ lps k ctors ctorNm [] F1 m3 _ hm3 hcs fun cNmP m4 hm4 hcNm => ?_)
      refine wRecTcFindCinfo hext hl hm4 hcNm fun ctorCi m5 hm5 hci => ?_
      dsimp only [recEtaAfterCtorCi]
      by_cases hci0 : ctorCi = 0#64
      · rw [ite_eq_left hci0]
        exact wFail hext hl hm5 fun ec m6 hm6 =>
          hFreeRet (false, 0#64, ec, ()) m6 hm6 fun hc => by cases hc
      · rw [ite_eq_right hci0]
        obtain ⟨ciV, haci, _, hfind⟩ := hci hci0
        rw [hcvFind] at hfind; injection hfind with hciEq; subst hciEq
        wcall hext (hl.cinfoIsCtor_ok Δ lps k ctorCi (.ctorInfo cv) F1 m5 _ hm5 haci
          fun isC m6 hm6 _ => ?_); dsimp only
        by_cases hisC : isC = 0#32
        · rw [ite_eq_left hisC]; exact hRetOrig m6 hm6
        · rw [ite_eq_right hisC]
          wcall hext (hl.cinfoVal_ok Δ lps k ctorCi (.ctorInfo cv) F1 m6 _ hm6 haci
            fun ctorVal m7 hm7 hcv _ _ => ?_)
          have hcvR := hcv cv rfl
          wcall hext (hl.ctorValNparams_ok Δ lps k ctorVal cv F1 m7 _ hm7 hcvR
            fun npRaw m8 hm8 hnpRaw => ?_)
          wcall hext (hl.natToU64Sat_ok Δ lps k npRaw cv.numParams F1 m8 _ hm8 hnpRaw
            fun nparams m9 hm9 hnpSat => ?_)
          wcall hext (hl.ctorValNfields_ok Δ lps k ctorVal cv F1 m9 _ hm9 hcvR
            fun nfRaw m10 hm10 hnfRaw => ?_)
          wcall hext (hl.natToU64Sat_ok Δ lps k nfRaw cv.numFields F1 m10 _ hm10 hnfRaw
            fun nfields m11 hm11 hnfSat => ?_)
          have hnfEq : nfields.toNat = cv.numFields := hnfSat.2 (by omega)
          wcall hext (hl.ctorGet_ok Δ lps k ind 0#32 F1 m11 _ hm11
            fun iName m12 hm12 _ _ _ hiNm _ _ _ => ?_)
          wcall hext (hl.ctorGet_ok Δ lps k ind 1#32 F1 m12 _ hm12
            fun lvls m13 hm13 _ _ _ _ hlv _ _ => ?_)
          wcall hext (hl.inc_ok Δ lps k cNmP F1 m13 _ hm13 fun m14 hm14 => ?_)
          wcall hext (hl.inc_ok Δ lps k lvls F1 m14 _ hm14 fun m15 hm15 => ?_)
          wcall hext (hl.exprMkConst_ok Δ lps k rt cNmP ctorNm lvls usH F1 m15 _ hrt hm15 hcNm
            (hlv rfl _ usH hdInd).1 fun cRaw m16 hm16 hcRaw => ?_)
          refine wAdoptExpr hext hl hm16
            (fun ec m17 hm17 => hFreeRet (false, 0#64, ec, ()) m17 hm17 fun hc => by cases hc)
            (fun hc0 => ?_)
          obtain ⟨hd', argVs, hlenV, htrHd, htrArgs, htyVeq⟩ :=
            trExprS_mkAppSpine_inv (hsp ▸ htrETy)
          cases htrHd with
          | const hls =>
            rename_i us'
            obtain ⟨hnpLe, fieldVs, hlenF, htrFlds, hEtaEq⟩ :=
              hEtaRule hwf hls htrEE (htyVeq ▸ heTy)
            have hnpEq : nparams.toNat = cv.numParams := hnpSat.2 (by omega)
            let cnt : BitVec 64 := if nparams.ult sz = true then nparams else sz
            have hcntEq : cnt.toNat = cv.numParams := by
              by_cases hlt : nparams.ult sz = true
              · simp [cnt, hlt, hnpEq]
              · have hge : sz.toNat ≤ nparams.toNat :=
                  (bv64_ult_false_iff nparams sz).mp (by cases h : nparams.ult sz <;> simp_all)
                have : sz.toNat = cv.numParams := by omega
                simp [cnt, hlt, this]
            wcall hext (hl.mkAppSlice_ok Δ lps k rt cRaw (.const ctorNm usH) data argPtrs argEs 0#64
              cnt F m16 _ hrt (bufFrame_eq_ite.mp hm16)
              (fun hd0 => List.eq_nil_of_length_eq_zero (by rw [hlenE, hdz hd0]; rfl))
              (hcRaw hc0) (hlenP.trans hlenE.symm)
              (fun i hi => hdenArgs i (hlenE ▸ hi)) (by simp [hcntEq]; omega)
              fun rRaw m17 hm17 hrRaw => ?_)
            refine wAdoptExpr hext hl (bufFrame_eq_ite.mpr hm17)
              (fun ec m18 hm18 => by
                wcall hext (hl.dec_ok Δ lps k rt 1#64 F1 m18 _ hrt hm18 fun _ m19 hm19 =>
                  hFreeRet (false, 0#64, ec, ()) m19 hm19 fun hc => by cases hc))
              (fun hr0 => ?_)
            rw [hnfEq]
            refine expand_eta_loop_deep hl hext hrt (hiNm rfl _ usH hdInd) hdEE hnfLt
              (fun ec m' hm' => hFreeRet (false, 0#64, ec, ()) m' hm' fun hc => by cases hc)
              (fun res m' hm' hdRes => hFreeRet (true, res, 0#32, ()) m' hm' fun _ => ?_)
              cv.numFields 0#64 rRaw m17 (by simp) (bufFrame_eq_ite.mpr hm17)
                (by
                  simpa only [BitVec.toNat_ofNat, Nat.zero_mod, List.range_zero, List.map_nil,
                    lkMkAppSpine, List.foldl_nil] using hrRaw hr0)
            have htrBase : TrExprS env lkenv lps Δ
                (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
                (VExpr.apps (.const (lkNameToVName ctorNm) us') (argVs.take cv.numParams)) := by
              simpa only [hcntEq, List.drop_zero] using
                trExprS_mkAppSpine_slice hlenV 0 cnt.toNat (.const hls) htrArgs
            have htrFull : TrExprS env lkenv lps Δ
                (lkMkAppSpine (lkMkAppSpine (.const ctorNm usH) ((argEs.drop 0).take cnt.toNat))
                  ((List.range cv.numFields).map (fun j => .proj indV.toConstantVal.name j eE)))
                (VExpr.apps (.const (lkNameToVName ctorNm) us')
                  (argVs.take cv.numParams ++ fieldVs)) := by
              rw [VExpr.apps_append]
              refine trExprS_mkAppSpine (by simp [hlenF]) htrBase fun i hi => ?_
              have hi' : i < cv.numFields := by simpa using hi
              simpa only [List.getElem_map, List.getElem_range] using htrFlds i hi'
            exact ⟨_, ⟨_, hdRes, htrFull⟩, hmE.cast_defeq hwf hEtaEq heT⟩

/-- Field 11: `lean__tc_to_cnstr_when_K` (`leanTcToCnstrWhenKSpec`), guarded by `IsKTargetInEnv`
& `np.toNat = indV.numParams` — discharges `mk_nullary_cnstr`'s `HeadIsConst` guard via
`recIsInductConst`! -/
theorem to_cnstr_when_K_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt iv np e flags indV e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hiv : aux.inductVal iv indV)
    (hkTgt : IsKTargetInEnv env lkenv indV)
    (hnp : np.toNat = indV.numParams)
    (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hMkNull : MkNullaryOk env lkenv tc invCore den aux Γc k Δ lps rt F)
    (hInf : LkInferOk env lkenv tc invCore den Γc k Δ lps F)
    (hWhnf : LkWhnfOk env lkenv tc invCore den Γc k Δ lps F)
    (hWhnfC : LkWhnfCoreOk env lkenv tc invCore den Γc k Δ lps F)
    (hDefEq : LkIsDefEqOk env lkenv tc invCore den Γc k Δ lps F)
    (hQ : ExpDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcToCnstrWhenKSpec Γc (rt, tc, iv, np, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  dsimp only [leanTcToCnstrWhenKSpec]
  refine wRecInferExt hext hl hrt hm (fun hm' => hInf hm' hdE fun _ => ⟨e', A, htrE, heT⟩)
    (fun ec m1 hm1 => hQ false 0#64 ec m1 hm1 fun hc => by cases hc)
    (fun eTy m1 hm1 heTyPost => ?_)
  obtain ⟨eTyE, e1', eTy', u, hdETy, _, htrE1, htrETy, he1T, heTySort⟩ := heTyPost
  have heEq1 : env.IsDefEq lps.length Δ.toVCtx e' e1' A := hmE.tr_defeq hwf hdE htrE htrE1 heT
  have heETy : env.HasType lps.length Δ.toVCtx e' eTy' :=
    (hmE.cast_defeq hwf (.symm heEq1) he1T).refl_r
  refine wRecWhnfMajor hext hl hrt hm1
    (fun hm' => hWhnf hm' ⟨eTyE, hdETy, htrETy⟩ heTySort)
    (fun hm' => hWhnfC hm' ⟨eTyE, hdETy, htrETy⟩ heTySort)
    (fun ec m2 hm2 => by
      wcall hext (hl.dec_ok Δ lps k rt eTy F m2 _ hrt hm2 fun _ m3 hm3 =>
        hQ false 0#64 ec m3 hm3 fun hc => by cases hc))
    (fun appType appTy' m2 hm2 hdApp hdeqApp => ?_)
  obtain ⟨appTyE, hdAppE, htrAppE⟩ := hdApp
  have heAppTy : env.HasType lps.length Δ.toVCtx e' appTy' := .defeq hdeqApp heETy
  dsimp only [recKAfterAppType]
  have hRetOrig : ∀ m', (invCore Δ lps k ⋆ F) m' →
      cInc Γc e (cDec Γc rt appType (cDec Γc rt eTy
        (fun m'' => Q (true, e, 0#32, ()) m''))) m' := fun m' hm' => by
    wcall hext (hl.inc_ok Δ lps k e F m' _ hm' fun m3 hm3 => ?_)
    wcall hext (hl.dec_ok Δ lps k rt appType F m3 _ hrt hm3 fun _ m4 hm4 => ?_)
    wcall hext (hl.dec_ok Δ lps k rt eTy F m4 _ hrt hm4 fun _ m5 hm5 =>
      hQ true e 0#32 m5 hm5 fun _ => ⟨e', ⟨eE, hdE, htrE⟩, heT⟩)
  wcall hext (hl.getAppFn_ok Δ lps k appType appTyE F m2 _ hm2 hdAppE fun appTypeI m3 hm3 hfn => ?_)
  rcases hfn with ⟨hdA, argsA, hspA, hdAppI, _⟩
  refine wRecIsInductConst hext hl hm3 hiv hdAppI hRetOrig fun us m4 hm4 hhdEq => ?_
  have hHeadInd : HeadIsConst den.expr appType indV.toConstantVal.name :=
    ⟨us, argsA, by rw [← hhdEq, ← hspA]; exact hdAppE⟩
  dsimp only [recKAfterIndConst]
  refine cCall_intro (hMkNull hm4 hiv hkTgt hnp hHeadInd ⟨appTyE, hdAppE, htrAppE⟩ hdeqApp.refl_r
    fun ok hasV nc err m5 hm5 hnc => ?_); dsimp only
  cases ok
  · simp only [↓reduceIte]
    wcall hext (hl.dec_ok Δ lps k rt appType F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
    wcall hext (hl.dec_ok Δ lps k rt eTy F m6 _ hrt hm6 fun _ m7 hm7 =>
      hQ false 0#64 err m7 hm7 fun hc => by cases hc)
  · simp only [Bool.true_eq_false, ↓reduceIte]; cases hasV
    · simp only [↓reduceIte]; exact hRetOrig m5 hm5
    · simp only [Bool.true_eq_false, ↓reduceIte]
      obtain ⟨ncE, nc', T, hdNc, htrNc, hncT, hKeq⟩ := hnc rfl rfl
      refine wRecInferExt hext hl hrt hm5 (fun hm' => hInf hm' hdNc fun _ => ⟨nc', T, htrNc, hncT⟩)
        (fun ec m6 hm6 => by
          wcall hext (hl.dec_ok Δ lps k rt nc F m6 _ hrt hm6 fun _ m7 hm7 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt appType F m7 _ hrt hm7 fun _ m8 hm8 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt eTy F m8 _ hrt hm8 fun _ m9 hm9 =>
            hQ false 0#64 ec m9 hm9 fun hc => by cases hc))
        (fun newTy m6 hm6 hnewPost => ?_)
      obtain ⟨newTyE, nc1', newTy', u2, hdNewTy, _, htrNc1, htrNewTy, hnc1T, hnewSort⟩ := hnewPost
      refine wRecIsDefEqExt hext hl hm6
        (fun hm' => hDefEq hm' ⟨appTyE, hdAppE, htrAppE⟩ ⟨newTyE, hdNewTy, htrNewTy⟩
          hdeqApp.refl_r ⟨_, hnewSort⟩)
        (fun ec m7 hm7 => by
          wcall hext (hl.dec_ok Δ lps k rt newTy F m7 _ hrt hm7 fun _ m8 hm8 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt nc F m8 _ hrt hm8 fun _ m9 hm9 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt appType F m9 _ hrt hm9 fun _ m10 hm10 => ?_)
          wcall hext (hl.dec_ok Δ lps k rt eTy F m10 _ hrt hm10 fun _ m11 hm11 =>
            hQ false 0#64 ec m11 hm11 fun hc => by cases hc))
        (fun deq m7 hm7 hdeq => ?_)
      cases deq
      · simp only [↓reduceIte]
        wcall hext (hl.inc_ok Δ lps k e F m7 _ hm7 fun m8 hm8 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt newTy F m8 _ hrt hm8 fun _ m9 hm9 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt nc F m9 _ hrt hm9 fun _ m10 hm10 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt appType F m10 _ hrt hm10 fun _ m11 hm11 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt eTy F m11 _ hrt hm11 fun _ m12 hm12 =>
          hQ true e 0#32 m12 hm12 fun _ => ⟨e', ⟨eE, hdE, htrE⟩, heT⟩)
      · simp only [Bool.true_eq_false, ↓reduceIte]
        wcall hext (hl.dec_ok Δ lps k rt newTy F m7 _ hrt hm7 fun _ m8 hm8 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt appType F m8 _ hrt hm8 fun _ m9 hm9 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt eTy F m9 _ hrt hm9 fun _ m10 hm10 =>
          hQ true nc 0#32 m10 hm10 fun _ => ?_)
        have hAppNew := hdeq rfl
        have hncEq : env.IsDefEq lps.length Δ.toVCtx nc' nc1' T :=
          hmE.tr_defeq hwf hdNc htrNc htrNc1 hncT
        obtain ⟨w2, hNewT⟩ := hmE.type_uniq hwf hnc1T hncEq.refl_r
        have hNewTU : env.IsDefEq lps.length Δ.toVCtx newTy' T (.sort u) :=
          hmE.cast_defeq hwf hNewT hAppNew.refl_r
        have hENc := hKeq e' u heAppTy (.trans hAppNew hNewTU)
        exact ⟨nc', ⟨ncE, hdNc, htrNc⟩, hmE.cast_defeq hwf hENc heT⟩

/-- Field 12: `lean__tc_to_cnstr_when_structure` (`leanTcToCnstrWhenStructureSpec`), guarded by
`aux.inductVal iv indV` in `lkenv` — discharges BOTH `IsEtaStructInEnv` & `HeadIsConst` for
`lean__tc_expand_eta_struct`! -/
theorem to_cnstr_when_structure_deep_wp {env lkenv tc rtOk invCore} {den : TcDen} {aux : TcAuxDen}
    {Γext Γc : Env}
    (hmE : TcEnvMetaExt env lkenv den.expr)
    (hr : WhnfRecCicRules env lkenv)
    (hl : WhnfRecLowerExt env lkenv tc rtOk invCore den aux Γext)
    (hext : ExtSub Γext Γc)
    {k Δ lps rt iv e flags indV e' A F m Q}
    (hrt : rtOk rt) (hm : (invCore Δ lps k ⋆ F) m)
    (hiv : aux.inductVal iv indV)
    (hfindIv : lkenv.find? indV.toConstantVal.name = some (.inductInfo indV))
    (hd : denVOf env lkenv lps den.expr Δ e e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hEta : ExpandEtaOk env lkenv tc invCore den aux Γc k Δ lps rt F)
    (hInf : LkInferOk env lkenv tc invCore den Γc k Δ lps F)
    (hWhnf : LkWhnfOk env lkenv tc invCore den Γc k Δ lps F)
    (hWhnfC : LkWhnfCoreOk env lkenv tc invCore den Γc k Δ lps F)
    (hQ : ExpDefEqQ env lkenv invCore den k Δ lps e' A F Q) :
    leanTcToCnstrWhenStructureSpec Γc (rt, tc, iv, e, flags, ()) m Q (fun _ _ _ _ => False) := by
  have hwf := hl.inv_ctx_wf Δ lps k F m hm
  obtain ⟨eE, hdE, htrE⟩ := hd
  have hRetE : ∀ m', (invCore Δ lps k ⋆ F) m' →
      cInc Γc e (fun m'' => Q (true, e, 0#32, ()) m'') m' := fun m' hm' => by
    wcall hext (hl.inc_ok Δ lps k e F m' _ hm' fun m'' hm'' =>
      hQ true e 0#32 m'' hm'' fun _ => ⟨e', ⟨eE, hdE, htrE⟩, heT⟩)
  dsimp only [leanTcToCnstrWhenStructureSpec]
  wcall hext (hl.inductValHasEta_ok Δ lps k iv indV F m _ hm hiv fun heta m1 hm1 hhasEta => ?_)
  dsimp only; by_cases hhe : heta = 0#32
  · rw [ite_eq_left hhe]; exact hRetE m1 hm1
  · rw [ite_eq_right hhe]
    have hEtaStruct : IsEtaStructInEnv env lkenv indV := hr.ind_has_eta hfindIv (hhasEta hhe)
    wcall hext (hl.isCtorApp_ok Δ lps k e F m1 _ hm1 fun ica m2 hm2 => ?_); dsimp only
    by_cases hica : ica ≠ 0#32
    · rw [ite_eq_left hica]; exact hRetE m2 hm2
    · rw [ite_eq_right hica]
      refine wRecInferExt hext hl hrt hm2 (fun hm' => hInf hm' hdE fun _ => ⟨e', A, htrE, heT⟩)
        (fun ec m3 hm3 => hQ false 0#64 ec m3 hm3 fun hc => by cases hc)
        (fun eTy0 m3 hm3 hty0Post => ?_)
      obtain ⟨eTy0E, e1', eTy0', u, hdETy0, _, htrE1, htrETy0, he1T, heTy0Sort⟩ := hty0Post
      have heEq1 : env.IsDefEq lps.length Δ.toVCtx e' e1' A := hmE.tr_defeq hwf hdE htrE htrE1 heT
      have heETy0 : env.HasType lps.length Δ.toVCtx e' eTy0' :=
        (hmE.cast_defeq hwf (.symm heEq1) he1T).refl_r
      refine wRecWhnfMajor hext hl hrt hm3
        (fun hm' => hWhnf hm' ⟨eTy0E, hdETy0, htrETy0⟩ heTy0Sort)
        (fun hm' => hWhnfC hm' ⟨eTy0E, hdETy0, htrETy0⟩ heTy0Sort)
        (fun ec m4 hm4 => by
          wcall hext (hl.dec_ok Δ lps k rt eTy0 F m4 _ hrt hm4 fun _ m5 hm5 =>
            hQ false 0#64 ec m5 hm5 fun hc => by cases hc))
        (fun eType eType' m4 hm4 hdEType hdeqEType => ?_)
      obtain ⟨eTypeE, hdETypeE, htrETypeE⟩ := hdEType
      have heEType : env.HasType lps.length Δ.toVCtx e' eType' := .defeq hdeqEType heETy0
      dsimp only [recStructAfterEType]
      have hRetOrig : ∀ m', (invCore Δ lps k ⋆ F) m' →
          cInc Γc e (cDec Γc rt eType (cDec Γc rt eTy0
            (fun m'' => Q (true, e, 0#32, ()) m''))) m' := fun m' hm' => by
        wcall hext (hl.inc_ok Δ lps k e F m' _ hm' fun m5 hm5 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt eType F m5 _ hrt hm5 fun _ m6 hm6 => ?_)
        wcall hext (hl.dec_ok Δ lps k rt eTy0 F m6 _ hrt hm6 fun _ m7 hm7 =>
          hQ true e 0#32 m7 hm7 fun _ => ⟨e', ⟨eE, hdE, htrE⟩, heT⟩)
      wcall hext (hl.getAppFn_ok Δ lps k eType eTypeE F m4 _ hm4 hdETypeE fun fn m5 hm5 hfn => ?_)
      rcases hfn with ⟨hdF, argsF, hspF, hdFn, _⟩
      refine wRecIsInductConst hext hl hm5 hiv hdFn hRetOrig fun us m6 hm6 hhdEq => ?_
      have hHeadInd : HeadIsConst den.expr eType indV.toConstantVal.name :=
        ⟨us, argsF, by rw [← hhdEq, ← hspF]; exact hdETypeE⟩
      refine cCall_intro (hEta hm6 hiv hEtaStruct hHeadInd ⟨eTypeE, hdETypeE, htrETypeE⟩
        ⟨eE, hdE, htrE⟩ heEType heT fun ok r err m7 hm7 hr => ?_)
      wcall hext (hl.dec_ok Δ lps k rt eType F m7 _ hrt hm7 fun _ m8 hm8 => ?_)
      wcall hext (hl.dec_ok Δ lps k rt eTy0 F m8 _ hrt hm8 fun _ m9 hm9 =>
        hQ ok r err m9 hm9 hr)

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 reduce_proj_core_deep_wp
#assert_std3 reduce_nat_deep_wp
#assert_std3 whnf_core_app_deep_wp
#assert_std3 quot_rec_deep_wp
#assert_std3 mk_nullary_cnstr_deep_wp
#assert_std3 expand_eta_struct_deep_wp
#assert_std3 to_cnstr_when_K_deep_wp
#assert_std3 to_cnstr_when_structure_deep_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpRec
