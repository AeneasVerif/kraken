/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLam
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpPi
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLet
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpProj
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Pure 19-Rule `IsDefEqCastB` Master `8/8` `Infer` + `instantiate1` Discharge (`UnivTcInferCastBWp`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` top-level discharge lifting ALL `8/8`
`SF-2b1` `Infer` + `instantiate1` WPs directly to `SF-C2`'s 19-rule `IsDefEqCastB` +
`LkExprLevelsBound`/`LkExprSortBound` + `TcCastMeta` + polymorphic `Frame : Type` + literal
`LiveExprIn` (ZERO `SfCastB13Bridge`, ZERO `Sf2b1ToSfC2Bridge`, ZERO `toLevelEquivHeapDen`!):

1. `inst1_app_castB_of_lower` & `inst1_let_castB_of_lower` (`lk_expr_instantiate1`).
2. `infer_const_castB_of_lower` (`leanTcInferConstantSpec` + `leanTcCheckLevelsLoop`, using
   `trExprCastB_instantiateLParamsRaw` + `trExprCastB_of_levelEquiv` directly on literal
   `LiveExprIn`).
3. `infer_app_io_castB_of_lower` (`leanTcInferAppSpec` `io = true` + `collectAppArgsSpec` +
   `leanTcInferAppLoop` with `LkExprSortBound`).
4. Master `8/8` theorem `tcLowerDeepInferCastB_of_lower` discharging `TcLowerDeepInferCastB`
   (`infer_const`, `infer_lambda`, `infer_pi`, `infer_app_io`, `infer_let`, `infer_proj`,
   `inst1_app`, `inst1_let`) directly from `TcInferCastBLowerExt` + `TcInferCastBMeta` +
   `TcEnvProjCastBMeta`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWp

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLam
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpPi
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpLet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpProj

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCastBWp leaked arch imports: {arch.toList}"

local macro "ecallM" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem vLevel_eval_inst_eq (v : Nat → Nat) (ls : List VLevel) :
    ∀ l : VLevel, (l.inst ls).eval v = l.eval (fun i => (ls.map (VLevel.eval v)).getD i 0)
  | .zero => rfl
  | .succ l => by simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_eq v ls l]
  | .max a b | .imax a b => by
    simp [VLevel.inst, VLevel.eval, vLevel_eval_inst_eq v ls a, vLevel_eval_inst_eq v ls b]
  | .param i => by
    simp only [VLevel.inst, VLevel.eval, List.getD, List.getElem?_map]; cases ls[i]? <;> rfl

private theorem freshOwnedH_of_ext_leftC {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop}
    {r : BitVec 64} (hext : LkHeapExt H0 H1) (hf : FreshOwnedH H1 H2 S r) :
    FreshOwnedH H0 H2 S r :=
  ⟨borrowStepH_trans (borrowStepH_of_heapExt hext) hf.1, hf.2.1,
   fun Sc hs1 hs2 hfp hSc hhs hSafe =>
     hf.2.2 Sc hs1 hs2 (liveFootprint_mono_on hfp (hext.1.to_on.anti fun _ _ => trivial))
       hSc hhs (lkHandlesSafe_mono_ext hext hSafe)⟩

/-! ## 1. `inst1_app_sound` & `inst1_let_sound` (`lk_expr_instantiate1`) -/

public section

/-- **Pure 19-Rule Polymorphic-`Frame` `inst1_app_sound` (`SF-D4a`)**:
discharges `lk_expr_instantiate1` for dependent application typing directly over 19-rule
`IsDefEqCastB`, `TrExprCastB`, `TcCheckRuleCastB19`, and `SF-C2`-aligned RC ownership. -/
theorem inst1_app_castB_of_lower {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    {H S Fr Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' uPi u m} {Q : Post t1}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hfb : LiveExprIn H fb bodyE) (harg : LiveExprIn H arg aE)
    (hlcPi : lkExprLC (.forallE nm domE bodyE bi)) (hlcA : lkExprLC aE)
    (hpi : TrExprCastB InBound bud env oc lkenv lps v Δ
      (.forallE nm domE bodyE bi) (.forallE A' B'))
    (hf' : TrExprCastB InBound bud env oc lkenv lps v Δ fE f')
    (ha' : TrExprCastB InBound bud env oc lkenv lps v Δ aE a')
    (hfT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx f' (.forallE A' B'))
    (_hBuPi : InBound (uPi.eval v))
    (hPiU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.forallE A' B') (.sort uPi))
    (haT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A2')
    (hBu : InBound (u.eval v))
    (hconv : IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx A2' A' (.sort u))
    (hQ : ∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.app fE aE) res) →
      Q (res, ()) m') :
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False) := by
  cases hpi with | forallE _ htrBody =>
  have haA' : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx a' A' := .defeq hBu hconv haT
  obtain ⟨uA, hBuA, hAU⟩ := hmI.metaCast.pi_inv hPiU
  obtain ⟨uR, hBuR, hBRU0⟩ := hmI.metaCast.pi_inv_cod hPiU
  have hBRU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (B'.inst a' 0) (.sort uR) := by
    have hb := IsDefEqCastB.beta hBuA hAU hBRU0 haA'
    simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.refl_r hb
  have hbvrBody : bodyE.structLooseBVarRange ≤ 1 := by
    have h0 : (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 := hlcPi
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; omega
  have hbvrRes : lkExprLC (bodyE.instantiatePure 0 [aE] false) :=
    Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [aE]) (rev := false)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hlcA) (off := 0)
      (by simpa using hbvrBody))
  have htrInst : TrExprCastB InBound bud env oc lkenv lps v Δ
      (bodyE.instantiatePure 0 [aE] false) (B'.inst a' 0) :=
    trExprCastB_instantiate1_lam hmI.metaCast.closed hmI.curIdx_lt htrBody ha' haA'
  exact hl.inst1_ok H S Fr Δ lps k fb arg bodyE aE m _ hfp hm hfb harg
    fun res H' m' hb hm' hres => hQ res H' m' hb hm' fun hr0 =>
      let ⟨hf, hd⟩ := hres hr0
      ⟨hf, _, .app f' a', B'.inst a' 0, uR, hd, hbvrRes,
        .app hf' ha' hfT haT hBu hconv htrInst, .app hf' ha', htrInst, .appDF hfT haA',
        hBuR, hBRU⟩

/-- **Pure 19-Rule Polymorphic-`Frame` `inst1_let_sound` (`SF-D4a`)**:
discharges `lk_expr_instantiate1` for let-body ζ-reduction directly over 19-rule `IsDefEqCastB`,
`TrExprCastB`, and `SF-C2`-aligned RC ownership. -/
theorem inst1_let_castB_of_lower {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    {H S Fr Δ lps k lb lv nm ty val body nd e' A m} {Q : Post t1}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hlb : LiveExprIn H lb body) (hlv : LiveExprIn H lv val)
    (hlc : lkExprLC (.letE nm ty val body nd))
    (hlet : TrExprCastB InBound bud env oc lkenv lps v Δ (.letE nm ty val body nd) e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A)
    (hQ : ∀ res H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (res ≠ 0#64 → FreshOwnedH H H' S res ∧
        ∃ r', denVCastB InBound bud env oc lkenv lps v H' Δ res r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A) → Q (res, ()) m') :
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False) := by
  cases hlet with | letE _ htrVal _ _ _ htrBody =>
  have htrInst : TrExprCastB InBound bud env oc lkenv lps v Δ
      (body.instantiatePure 0 [val] false) e' :=
    trExprCastB_instantiate1_let hmI.metaCast.closed hmI.curIdx_lt htrBody htrVal
  have hbvr0 : (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0 := hlc
  have hbvrVal : val.structLooseBVarRange = 0 := by
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hbvr0; exact hbvr0.1.2
  have hbvrBody : body.structLooseBVarRange ≤ 1 := by
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hbvr0; omega
  have hbvrRes : lkExprLC (body.instantiatePure 0 [val] false) :=
    Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [val]) (rev := false)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hbvrVal) (off := 0)
      (by simpa using hbvrBody))
  exact hl.inst1_ok H S Fr Δ lps k lb lv body val m _ hfp hm hlb hlv
    fun res H' m' hb hm' hres => hQ res H' m' hb hm' fun hr0 =>
      let ⟨hf, hd⟩ := hres hr0
      ⟨hf, e', ⟨_, hd, hbvrRes, htrInst⟩, heT⟩

end

/-! ## 2. `infer_const` (`leanTcInferConstantSpec` + `leanTcCheckLevelsLoop`) -/

private theorem checkLevelsLoop_castB {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hext : ExtSub Γext Γc) {H0 Fr k Δ lps} {onOk : Mem 64 → Prop} {Q : Post tExpE}
    (hFail : ∀ ec H' m', LkHeapExt H0 H' → invH H' Fr Δ lps k m' → Q (false, 0#64, ec, ()) m') :
    ∀ (ls : List LkLevel) (cur : BitVec 64) (H : LkHeapMap) (m : Mem 64),
      LkHeapExt H0 H → invH H Fr Δ lps k m → LiveLevelsIn H cur ls →
      (∀ H' us' m', LkHeapExt H H' → invH H' Fr Δ lps k m' →
        lkLevelsToVLevels lps ls = some us' → onOk m') →
      leanTcCheckLevelsLoop Γc tc onOk Q (ls.length + 1) cur m
  | [], cur, H, m, _, hm, hd, hok => by
    dsimp only [leanTcCheckLevelsLoop]
    have hnot : ¬ (cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64) := fun h => by
      obtain ⟨_, _, hcons⟩ := (liveLevelsIn_cons_iff hd).mp h; cases hcons
    rw [ite_eq_right hnot]; exact hok H [] m (LkHeapExt.refl H) hm rfl
  | u :: rest, cur, H, m, hext0, hm, hd, hok => by
    dsimp only [leanTcCheckLevelsLoop]
    have hcons : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 :=
      (liveLevelsIn_cons_iff hd).mpr ⟨u, rest, rfl⟩
    rw [ite_eq_left hcons]
    ecallM hext hl.listHead_ok H Fr Δ lps k cur m _ hm (Or.inl ⟨u, rest, hd⟩)
      fun hdP m1 hm1 hhd _ => ?_
    have hdu : LiveLevelIn H hdP u := hhd u rest hd
    ecallM hext hl.checkLevel_ok H Fr Δ lps k hdP u m1 _ hm1 hdu
      fun ok H2 m2 hext2 hm2 hchk => ?_
    have hext02 : LkHeapExt H0 H2 := LkHeapExt.trans hext0 hext2
    dsimp only
    by_cases h0 : ok = 0#32
    · rw [ite_eq_left h0]
      exact castBErrCode hl hext hm2 fun ec H3 m3 hext3 hm3 =>
        hFail ec H3 m3 (LkHeapExt.trans hext02 hext3) hm3
    · rw [ite_eq_right h0]
      obtain ⟨u', hu'⟩ := hchk h0
      have hd2 := liveLevelsIn_mono_on hext2.1.to_on (heapClosed_true H) trivial hd
      ecallM hext hl.listTail_ok H2 Fr Δ lps k cur u rest m2 _ hm2 hd2 fun tl m3 hm3 hdtl => ?_
      exact checkLevelsLoop_castB hl hext hFail rest tl H2 m3 hext02 hm3 hdtl
        fun H' rest' m' hext' hm' hrest' =>
          hok H' (u' :: rest') m' (LkHeapExt.trans hext2 hext') hm'
            (by simp [lkLevelsToVLevels, hu', hrest'])

public section

/-- **Pure 19-Rule Polymorphic-`Frame` `infer_const_realizes` (`SF-D4a`)**:
walks `leanTcInferConstantSpec` and `leanTcCheckLevelsLoop` directly over 19-rule `IsDefEqCastB`,
`TrExprCastB`, `TcCheckRuleCastB19`, `LkExprLevelsBound`, and literal `LiveExprIn` (via
`trExprCastB_of_levelEquiv`, ZERO `toLevelEquivHeapDen` wrapper!). -/
theorem infer_const_castB_of_lower {Frame InBound bud env oc lkenv dom v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom)
    (heP : TcEnvProjCastBMeta InBound bud env oc lkenv)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e nm ls io m Q}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hde : LiveExprIn H e (.const nm ls))
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v Δ io (.const nm ls))
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferConstantSpec]
  refine castB_tcStPool hl hm ?_
  ecallM hext hl.ctorGet_ok H Fr Δ lps k e (.const nm ls) 0#32 m _ hm hde (Or.inl rfl)
    fun nmP m1 hm1 _ _ hnm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdNm : LiveNameIn H nmP nm := hnm rfl nm ls rfl
  ecallM hext hl.ctorGet_ok H Fr Δ lps k e (.const nm ls) 1#32 m1 _ hm1 hde (Or.inr rfl)
    fun lsP m2 hm2 _ _ _ hls _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdLs : LiveLevelsIn H lsP ls := hls rfl nm ls rfl
  refine castBTcFindCinfo hl hext hm2 hdNm fun ci H3 m3 hext3 hm3 hci => ?_
  have hde3 := liveExprIn_mono_on hext3.1.to_on (heapClosed_true H) trivial hde
  have hdNm3 := liveNameIn_mono_on hext3.1.to_on (heapClosed_true H) trivial hdNm
  have hdLs3 := liveLevelsIn_mono_on hext3.1.to_on (heapClosed_true H) trivial hdLs
  have hFail3 : ∀ ec H' m', LkHeapExt H3 H' → invH H' Fr Δ lps k m' →
      Q (false, 0#64, ec, ()) m' := fun ec H' m' hext' hm' =>
    hQ false 0#64 ec H' m' (borrowStepH_of_heapExt (LkHeapExt.trans hext3 hext')) hm'
      fun hc => by cases hc
  dsimp only [leanTcInferConstAfterCi]
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact castBFail hl hext hm3 (liveExprIn_liveObjAtH hde3) (Or.inl rfl)
      (liveNameIn_liveObjAtH hdNm3) hFail3
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hdCi, hfind⟩ := hci hci0
    ecallM hext hl.cinfoLparams_ok H3 Fr Δ lps k ci cinfo m3 _ hm3 hdCi fun psP m4 hm4 hdPs => ?_
    ecallM hext hl.listLen_ok H3 Fr Δ lps k psP m4 _ hm4 (Or.inl ⟨_, hdPs⟩)
      fun np m5 hm5 hnp _ => ?_
    ecallM hext hl.listLen_ok H3 Fr Δ lps k lsP m5 _ hm5 (Or.inr ⟨_, hdLs3⟩)
      fun nl m6 hm6 _ hnl => ?_
    dsimp only
    by_cases hlenNe : np ≠ nl
    · rw [ite_eq_left hlenNe]
      exact castBFail hl hext hm6 (liveExprIn_liveObjAtH hde3) (Or.inl rfl)
        (liveNameIn_liveObjAtH hdNm3) hFail3
    · rw [ite_eq_right hlenNe]
      have hlen : ls.length = cinfo.toConstantVal.levelParams.length := by
        have heq : np = nl := Decidable.of_not_not hlenNe
        rw [← hnl ls hdLs3, ← heq, hnp _ hdPs]
      obtain ⟨vc, hvc, _, hvcUv, htrAll⟩ := heP.consts_tr nm cinfo hfind
      have hinstTy : ∀ H7 us' m7, LkHeapExt H3 H7 → invH H7 Fr Δ lps k m7 →
          lkLevelsToVLevels lps ls = some us' →
          bud.okConst (lkNameToVName nm) (us'.map (VLevel.eval v)) →
          cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
          cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, psP, lsP, ())
            (fun res => mAdoptExpr Γc tc res (fun ec m' => Q (false, 0#64, ec, ()) m')
              (fun rv m' => Q (true, rv, 0#32, ()) m'))) m7 :=
        fun H7 us' m7 hext37 hm7 hus' hokConst => by
        have hext07 : LkHeapExt H H7 := LkHeapExt.trans hext3 hext37
        have hdCi7 := liveCInfoIn_mono_on hext37.1.to_on (heapClosed_true H3) trivial hdCi
        have hdPs7 := liveLpsIn_mono_on hext37.1.to_on (heapClosed_true H3) trivial hdPs
        have hdLs7 := liveLevelsIn_mono_on hext37.1.to_on (heapClosed_true H3) trivial hdLs3
        have ⟨husLen, hwfU⟩ := lkLevelsToVLevels_wf hus'
        have husUvars : us'.length = vc.uvars := husLen.trans (hlen.trans hvcUv.symm)
        obtain ⟨htrTy, uTy, hBuTy, htyT⟩ :=
          htrAll (us'.map (VLevel.eval v)) (by simp [husUvars]) hokConst
        have htrRaw : TrExprCastB InBound bud env oc lkenv lps v Δ
            (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
              cinfo.toConstantVal.levelParams ls) (vc.type.instL us') :=
          trExprCastB_instantiateLParamsRaw hlen hus' (heP.const_proj_instL hlen hus') htrTy
        have hleEquiv :=
          lkExpr_instantiateLParamsPure_levelEquiv_raw hlen hus' (trExprCastB_levelsValid htrTy)
        have hbvrRaw : (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
            cinfo.toConstantVal.levelParams ls).structLooseBVarRange = 0 := by
          rw [lkExprInstantiateLParamsRaw_bvr]; exact trExprCastB_empty_bvr_zero htrTy
        have hbvrPure : lkExprLC (cinfo.toConstantVal.type.instantiateLParamsPure
            cinfo.toConstantVal.levelParams ls) :=
          (lkExprLevelEquiv_bvr hleEquiv).trans hbvrRaw
        have hBuTy' : InBound ((uTy.inst us').eval v) := by rwa [vLevel_eval_inst_eq]
        have htySort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (vc.type.instL us') (.sort (uTy.inst us')) := by
          simpa [HasTypeCastB, VExpr.instL] using
            isDefEqCastB_append_tail (Γtail := Δ.toVCtx) (isDefEqCastB_instL hwfU htyT)
        obtain ⟨ty', htrPure, hdeq⟩ := trExprCastB_of_levelEquiv hmI hleEquiv htrRaw htySort
        have ⟨hred, hdep⟩ := hl.invH_cinfo_levels_wf hm7 hdCi7
        have hoff := hl.invH_lvls_offset_lt hm7 hdLs7
        have hfp7 : LiveFootprint H7 S :=
          liveFootprint_mono_on hfp (hext07.1.to_on.anti fun _ _ => trivial)
        ecallM hext hl.cinfoType_ok H7 Fr Δ lps k ci cinfo m7 _ hm7 hdCi7
          fun cty m8 hm8 hdCty => ?_
        ecallM hext hl.instLParams_ok H7 S Fr Δ lps k cty psP lsP cinfo.toConstantVal.type
          cinfo.toConstantVal.levelParams ls us' m8 _ hfp7 hm8 hdCty hdPs7 hdLs7 hus' hred
          hdep hoff fun res H9 m9 hb9 hm9 hres => ?_
        refine castBAdoptExpr hl hext hm9
          (fun ec H10 m10 hext10 hm10 =>
            hQ false 0#64 ec H10 m10
              (borrowStepH_trans (borrowStepH_of_heapExt hext07)
                (borrowStepH_trans hb9 (borrowStepH_of_heapExt hext10))) hm10
              fun hc => by cases hc) fun hr0 => ?_
        obtain ⟨hf9, hdRes9⟩ := hres hr0
        have hf09 := freshOwnedH_of_ext_leftC hext07 hf9
        have hConstT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (.const (lkNameToVName nm) us') ty' :=
          .defeq hBuTy' hdeq
            (.constDF hvc husUvars husUvars hwfU hwfU (VLevel.listEquiv_refl _) hokConst)
        exact hQ true res 0#32 H9 m9 hf09.1 hm9 fun _ =>
          ⟨hf09, _, .const (lkNameToVName nm) us', ty', uTy.inst us', hdRes9, hbvrPure,
            .const hfind hvc hus' husUvars hokConst htrPure hBuTy' hdeq, .const hus', htrPure,
            hConstT, hBuTy', IsDefEqCastB.refl_r hdeq⟩
      cases io
      · simp only [↓reduceIte]
        have hRunLvls : ∀ mx, invH H3 Fr Δ lps k mx →
            ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP mx := fun mx hmx =>
          ⟨ls.length + 1,
            checkLevelsLoop_castB hl hext hFail3 ls lsP H3 mx (LkHeapExt.refl H3) hmx hdLs3
              fun H7 us' m' hext37 hm' hus' =>
                hinstTy H7 us' m' hext37 hm' hus' ((hpre.1 rfl) us' hus' (by simp [hvc]))⟩
        have hChkDef : ∀ m7, invH H3 Fr Δ lps k m7 →
            cCall1 Γc "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m8 =>
              if isd ≠ 0#32 then cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                cCall1 Γc "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m9 =>
                  if dsf = 2#32 then mRd32 (tc + 32#64) (fun ds m10 =>
                    if ds = 1#32 then mTcFail Γc tc 13#32 e 0#64 nmP
                      (fun ec m' => Q (false, 0#64, ec, ()) m') m10
                    else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m10) m9
                  else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m9)) m8
              else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m8) m7 := fun m7 hm7 => by
          ecallM hext hl.cinfoIsDefn_ok H3 Fr Δ lps k ci cinfo m7 _ hm7 hdCi
            fun isd m8 hm8 hisdOk => ?_; dsimp only
          by_cases hisd : isd ≠ 0#32
          · rw [ite_eq_left hisd]
            obtain ⟨dvVal, rfl⟩ := hisdOk hisd
            ecallM hext hl.cinfoVal_ok H3 Fr Δ lps k ci (.defnInfo dvVal) m8 _ hm8 hdCi
              fun dv m9 hm9 _ hdvOk => ?_
            ecallM hext hl.defnValSafety_ok H3 Fr Δ lps k dv dvVal m9 _ hm9
              (hdvOk dvVal rfl) fun dsf m10 hm10 => ?_; dsimp only
            by_cases hdsf : dsf = 2#32
            · rw [ite_eq_left hdsf]
              refine castB_ex_rd32 (hl.inv_ptrs hm10).2.2.2.2.1 fun ds => ?_
              by_cases hds1 : ds = 1#32
              · rw [ite_eq_left hds1]
                exact castBFail hl hext hm10 (liveExprIn_liveObjAtH hde3) (Or.inl rfl)
                  (liveNameIn_liveObjAtH hdNm3) hFail3
              · rw [ite_eq_right hds1]; exact hRunLvls m10 hm10
            · rw [ite_eq_right hdsf]; exact hRunLvls m10 hm10
          · rw [ite_eq_right hisd]; exact hRunLvls m8 hm8
        ecallM hext hl.cinfoIsUnsafe_ok H3 Fr Δ lps k ci cinfo m6 _ hm6 hdCi
          fun isu m7 hm7 => ?_; dsimp only
        by_cases hisu : isu ≠ 0#32
        · rw [ite_eq_left hisu]
          refine castB_ex_rd32 (hl.inv_ptrs hm7).2.2.2.2.1 fun ds => ?_
          by_cases hds0 : ds ≠ 0#32
          · rw [ite_eq_left hds0]
            exact castBFail hl hext hm7 (liveExprIn_liveObjAtH hde3) (Or.inl rfl)
              (liveNameIn_liveObjAtH hdNm3) hFail3
          · rw [ite_eq_right hds0]; exact hChkDef m7 hm7
        · rw [ite_eq_right hisu]; exact hChkDef m7 hm7
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨⟨_, _, htrC, hvT⟩, _⟩ := hpre.2 rfl
        cases htrC with | const hus' =>
        obtain ⟨_, _, _, hokConst⟩ := hmI.const_inv hvT
        exact hinstTy H3 _ m6 (LkHeapExt.refl H3) hm6 hus' hokConst

end

/-! ## 3. `infer_app_io` (`leanTcInferAppSpec` `io = true` + `leanTcInferAppLoop`) -/

private theorem vExpr_apps_appendC (hd : VExpr) (xs ys : List VExpr) :
    VExpr.apps hd (xs ++ ys) = VExpr.apps (VExpr.apps hd xs) ys := by
  induction xs generalizing hd with
  | nil => rfl
  | cons x rest ih => exact ih (.app hd x)

private theorem vExpr_apps_snocC (hd : VExpr) (xs : List VExpr) (a : VExpr) :
    VExpr.apps hd (xs ++ [a]) = .app (VExpr.apps hd xs) a := by
  rw [vExpr_apps_appendC]; rfl

private theorem list_eq_snoc_of_ne_nilC {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, last, heq⟩ := list_eq_snoc_of_ne_nilC (b :: rest) (by simp)
    ⟨a :: init, last, by simp [heq]⟩

private theorem listRel_takeC {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hr : ListRel R xs ys) : ∀ m : Nat, ListRel R (xs.take m) (ys.take m) := by
  induction hr with
  | nil => intro _; simp only [List.take_nil]; exact .nil
  | cons h1 _ ih => intro m; cases m with | zero => exact .nil | succ j => exact .cons h1 (ih j)

private theorem vExpr_apps_hasType_peelC {InBound bud env oc lkenv dom}
    (hmI : TcInferCastBMeta InBound bud env oc lkenv dom) {lps : List LkName} {v : Nat → Nat}
    {Δ : VLCtx} {hd' : VExpr} :
    ∀ (args' : List VExpr) {T},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps hd' args') T →
      (∃ Thd, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx hd' Thd) ∧
      (∀ (k : Nat) (hk : k < args'.length), ∃ Ak Bk,
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps hd' (args'.take k)) (.forallE Ak Bk) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx args'[k] Ak) := by
  intro args'
  suffices h : ∀ (n : Nat) (xs' : List VExpr) (_hlen : xs'.length = n) {T},
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (VExpr.apps hd' xs') T →
      (∃ Thd, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx hd' Thd) ∧
      (∀ (k : Nat) (hk : k < xs'.length), ∃ Ak Bk,
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps hd' (xs'.take k)) (.forallE Ak Bk) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx xs'[k] Ak) from
    fun {T} => h args'.length args' rfl
  intro n; induction n with
  | zero =>
    intro xs' hlen T hT
    cases xs' with
    | nil => exact ⟨⟨T, hT⟩, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons _ _ => cases hlen
  | succ m ih =>
    intro xs' hlen T hT
    have hne' : xs' ≠ [] := fun h => by subst h; cases hlen
    obtain ⟨init', last', hsp'⟩ := list_eq_snoc_of_ne_nilC xs' hne'
    subst hsp'
    have hdlLen' : init'.length = m := by simp at hlen; omega
    rw [vExpr_apps_snocC] at hT
    obtain ⟨A, B, hfT, haT⟩ := hmI.metaCast.app_inv hT
    obtain ⟨hHd, hPrev⟩ := ih init' hdlLen' hfT
    refine ⟨hHd, fun k hk => ?_⟩
    by_cases hlt : k < m
    · have htake : (init' ++ [last']).take k = init'.take k :=
        List.take_append_of_le_length (by omega)
      have hget : (init' ++ [last'])[k] = init'[k]'(by omega) := List.getElem_append_left (by omega)
      rw [htake, hget]; exact hPrev k (by omega)
    · have hkEq : k = m := by simp at hk; omega
      subst hkEq
      have htake : (init' ++ [last']).take k = init' := by rw [← hdlLen', List.take_left]
      have hget : (init' ++ [last'])[k]'hk = last' := by simp [hdlLen']
      rw [htake, hget]; exact ⟨A, B, hfT, haT⟩

private theorem drop_take_snocC {α : Type} (xs : List α) {j i : Nat} (hji : j ≤ i)
    (hi : i < xs.length) :
    (xs.drop j).take (i - j) ++ [xs[i]] = (xs.drop j).take (i + 1 - j) := by
  have hlt : i - j < (xs.drop j).length := by simp; omega
  have h1 := List.take_succ_eq_append_getElem hlt
  have h2 : (xs.drop j)[i - j]'hlt = xs[i]'hi := by
    rw [List.getElem_drop]; congr 1; omega
  rw [show i + 1 - j = (i - j) + 1 by omega, h1, h2]

private theorem lkApps_snocC : ∀ (hdE : LkExpr) (xs : List LkExpr) (a : LkExpr),
    lkApps hdE (xs ++ [a]) = .app (lkApps hdE xs) a
  | _, [], _ => rfl
  | hdE, x :: xs, a => lkApps_snocC (.app hdE x) xs a

private theorem liveExprIn_lkApps_take {H : LkHeapMap} {S : BitVec 64 → Prop}
    (hcl : HeapClosed H S) {hdE : LkExpr} :
    ∀ {args : List LkExpr} {e : BitVec 64}, S e → LiveExprIn H e (lkApps hdE args) →
      ∀ k ≤ args.length, ∃ p, S p ∧ LiveExprIn H p (lkApps hdE (args.take k)) := by
  have hrev : ∀ (rev : List LkExpr) {e : BitVec 64},
      S e → LiveExprIn H e (lkApps hdE rev.reverse) →
      ∀ k ≤ rev.length, ∃ p, S p ∧ LiveExprIn H p (lkApps hdE (rev.reverse.take k)) := by
    intro rev; induction rev with
    | nil =>
      intro e hSe hde k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact ⟨e, hSe, hde⟩
    | cons a tl ih =>
      intro e hSe hde k hk
      rw [List.reverse_cons, lkApps_snocC] at hde
      by_cases hfull : k = tl.length + 1
      · subst hfull
        rw [List.reverse_cons, show tl.length + 1 = (tl.reverse ++ [a]).length by simp,
          List.take_length, lkApps_snocC]
        exact ⟨e, hSe, hde⟩
      · have hkle : k ≤ tl.length := by simp at hk; omega
        obtain ⟨pf, pa, hc, hdF, _⟩ := hde
        have hSpf : S pf := hcl e pf hSe (Or.inl ⟨5, [pf, pa], _, hc, List.mem_cons_self⟩)
        obtain ⟨p, hSp, hdp⟩ := ih hSpf hdF k hkle
        rw [List.reverse_cons, List.take_append_of_le_length (by simp; omega)]
        exact ⟨p, hSp, hdp⟩
  intro args e hSe hde k hk
  have := hrev args.reverse hSe (by rwa [List.reverse_reverse]) k (by simpa using hk)
  rwa [List.reverse_reverse] at this

private theorem trExprCastB_lkAppsC {InBound bud env oc lkenv lps v Δ}
    {args : List LkExpr} {args' : List VExpr}
    (hrel : ListRel (TrExprCastB InBound bud env oc lkenv lps v Δ) args args') :
    ∀ {hdE : LkExpr} {hd' : VExpr},
      TrExprCastB InBound bud env oc lkenv lps v Δ hdE hd' →
      TrExprCastB InBound bud env oc lkenv lps v Δ (lkApps hdE args) (VExpr.apps hd' args') := by
  induction hrel with
  | nil => intro _ _ hhd; exact hhd
  | cons h1 _ ih => intro _ _ hhd; exact ih (.app hhd h1)

private theorem listRel_mem_exists {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ∀ y ∈ ys, ∃ x, R x y
  | [], [], .nil, _, hy => by cases hy
  | x :: _, _ :: _, .cons h1 hr, y, hy =>
    (List.mem_cons.mp hy).elim (fun h => ⟨x, h ▸ h1⟩) (listRel_mem_exists hr y)

private theorem inferAppLoop_castB {Frame InBound bud env oc lkenv v rt pool st tc invH Γext Γc}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv hl.domExpr) (hext : ExtSub Γext Γc)
    {H0 Fr k Δ lps e data nargs fE aE hdE args ptrs hd' args'} {capB : Nat}
    {S0 : BitVec 64 → Prop} {Q : Post tExpE}
    (hfp0 : LiveFootprint H0 S0) (hSe0 : S0 e) (hde0 : LiveExprIn H0 e (.app fE aE))
    (hPtrsS0 : ∀ p ∈ ptrs, S0 p)
    (hEnsurePi : TcCalleeEnsurePi19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S0 H0 H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H0 H' S0 r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m')
    (hnone : nargs ≠ 0#64 → hl.extOf Fr data = none)
    (hsp : .app fE aE = lkApps hdE args) (hnargs : nargs.toNat = args.length)
    (hna : ∀ f a, hdE ≠ .app f a)
    (hargsBvr : ∀ a ∈ args, a.structLooseBVarRange = 0)
    (hrelT : ListRel (TrExprCastB InBound bud env oc lkenv lps v Δ) args args')
    (htrHd : TrExprCastB InBound bud env oc lkenv lps v Δ hdE hd')
    (hpeel : ∀ (idx : Nat) (hidx : idx < args'.length), ∃ Ak Bk,
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps hd' (args'.take idx)) (.forallE Ak Bk) ∧
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx args'[idx] Ak) :
    ∀ (n : Nat) (H : LkHeapMap) (i j fType : BitVec 64) (fTypeE : LkExpr) (Ti : VExpr)
      (ui : VLevel) (m : Mem 64),
      nargs.toNat - i.toNat < n → j.toNat ≤ i.toNat → (hleN : i.toNat ≤ nargs.toNat) →
      OwnedStateC S0 H0 H [fType] →
      invH H (hl.frUpd Fr (allocMapAdd (hl.extOf Fr) data nargs capB) (hl.headOf Fr)
        (u64VecMem data nargs nargs capB ptrs ⋆ emp)) Δ lps k m →
      ListRel (LiveExprIn H) ptrs args → LiveExprIn H fType fTypeE →
      fTypeE.structLooseBVarRange ≤ i.toNat - j.toNat →
      TrExprCastB InBound bud env oc lkenv lps v Δ
        (fTypeE.instantiatePure 0 ((args.drop j.toNat).take (i.toNat - j.toNat)) true) Ti →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
        (VExpr.apps hd' (args'.take i.toNat)) Ti →
      InBound (ui.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx Ti (.sort ui) →
      ((hpos : i.toNat > 0) → ∃ Af Bf uAf,
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
          (VExpr.apps hd' (args'.take (i.toNat - 1))) (.forallE Af Bf) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (args'[i.toNat - 1]'(by
          have := listRel_length hrelT; rw [← this, ← hnargs]; omega)) Af ∧
        InBound (uAf.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx Af (.sort uAf) ∧
        Ti = Bf.inst (args'[i.toNat - 1]'(by
          have := listRel_length hrelT; rw [← this, ← hnargs]; omega)) 0) →
      leanTcInferAppLoop Γc rt tc e data nargs Q n i j fType m := by
  let ext0 := hl.extOf Fr; let head0 := hl.headOf Fr
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i j fType fTypeE Ti ui m hlt hji hle hOS hm hrelP hdFt hbvrFt htrTi happT hBuI hTiU
      hlast
    dsimp only [leanTcInferAppLoop]
    have hClean : ∀ H' ft res (ret : Option (BitVec 64)) m',
        OwnedStateRetC S0 H0 H' [ft] ret → (res.1 = true → ret = some res.2.1) →
        invH H' (hl.frUpd Fr (allocMapAdd ext0 data nargs capB) head0
          (u64VecMem data nargs nargs capB ptrs ⋆ emp)) Δ lps k m' →
        (∀ H'', LkHeapLeOn (withRootsC H' S0 ret.toList) H' H'' →
          res.1 = true →
          TcInferPostCastB19 InBound bud env oc lkenv lps v H'' Δ (.app fE aE) res.2.1) →
        cDec Γc rt ft
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'')) m' :=
      fun H' ft ⟨ok, rv, err, ⟨⟩⟩ ret m' hOS' hretEq hm' hok => by
        refine castBDecOwned hl hext hfp0 hm' hOS' fun H1 m1 hle1 hOS1 hm1 => ?_
        ecallM hext hl.u64VecFree_ok H1 Fr ext0 head0 emp Δ lps k data nargs nargs capB ptrs m1 _
          hnone hm1 fun m2 hm2 => ?_
        refine hQ ok rv err H1 m2 ⟨hOS1.1, hOS1.2.1⟩ (hl.invH_frUpd_id.mp hm2) fun hokT => ?_
        have ⟨hwf1, hnd1, _⟩ := hl.invH_wf hm2
        have hretSome := hretEq hokT
        subst hretSome
        exact ⟨ownedStateRetC_finish hfp0 hwf1 hnd1 hOS1, hok H1 hle1 hokT⟩
    have hlenT : args.length = args'.length := listRel_length hrelT
    have hlenP : ptrs.length = args.length := listRel_length hrelP
    by_cases hltN : i.ult nargs = true
    · rw [ite_eq_left hltN]
      have hiLt : i.toNat < nargs.toNat := BitVec.ult_iff_toNat_lt.mp hltN
      have hiLtA : i.toNat < args.length := by omega
      have hiLtA' : i.toNat < args'.length := by omega
      have hi1Nat : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := nargs.isLt; omega)]
      have htake1 : args'.take (i.toNat + 1) = args'.take i.toNat ++ [args'[i.toNat]'hiLtA'] :=
        List.take_succ_eq_append_getElem hiLtA'
      have htrArg : TrExprCastB InBound bud env oc lkenv lps v Δ args[i.toNat] args'[i.toNat] :=
        listRel_getElem hrelT hiLtA hiLtA'
      obtain ⟨Ai, Bi, hfAi, haAi⟩ := hpeel i.toNat hiLtA'
      ecallM hext hl.tag_ok H _ Δ lps k fType fTypeE m _ hm hdFt fun tag m1 hm1 _ hT7 _ _ _ _ _ =>
        ?_
      dsimp only
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 ht7
        rw [instP_forallE] at htrTi
        have htrTiPi := htrTi
        cases htrTi with | @forallE _ _ _ _ _ At Bt _ htrBody =>
        obtain ⟨pF, hSpF, hdpF0⟩ :=
          liveExprIn_lkApps_take hfp0.1 hSe0 (hsp ▸ hde0) i.toNat (by omega)
        have hdpF := liveExprIn_mono_on hOS.1 hfp0.1 hSpF hdpF0
        have htrPrefix : TrExprCastB InBound bud env oc lkenv lps v Δ
            (lkApps hdE (args.take i.toNat)) (VExpr.apps hd' (args'.take i.toNat)) :=
          trExprCastB_lkAppsC (listRel_takeC hrelT i.toNat) htrHd
        have hsubDom : ∀ a ∈ (args.drop j.toNat).take (i.toNat - j.toNat), hl.domExpr Δ a :=
          fun a ha => by
            obtain ⟨pa, hpa⟩ := listRel_mem_exists hrelP a
              (List.mem_of_mem_drop (List.mem_of_mem_take ha))
            exact ⟨H, _, lps, k, m1, pa, hm1, hpa⟩
        obtain ⟨uDomEq, hBuDomEq, hdeqA⟩ :=
          hmI.pi_dom_eq ⟨H, _, lps, k, m1, pF, hm1, hdpF⟩ ⟨H, _, lps, k, m1, fType, hm1, hdFt⟩
            hsubDom (instP_forallE _ _ _ _ _ _ _) htrPrefix htrTiPi happT hfAi
        have haAt : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx args'[i.toNat] At :=
          .defeq hBuDomEq hdeqA.symm haAi
        obtain ⟨uAt, hBuAt, hAtU⟩ := hmI.metaCast.pi_inv hTiU
        obtain ⟨uBt, hBuBt, hBtU⟩ := hmI.metaCast.pi_inv_cod hTiU
        have hNextU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (Bt.inst args'[i.toNat] 0) (.sort uBt) := by
          have hb := IsDefEqCastB.beta hBuAt hAtU hBtU haAt
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.refl_r hb
        have htrNext : TrExprCastB InBound bud env oc lkenv lps v Δ
            (bodyE.instantiatePure 0 ((args.drop j.toNat).take ((i + 1#64).toNat - j.toNat)) true)
            (Bt.inst args'[i.toNat] 0) := by
          have h1 := trExprCastB_instantiate1_lam hmI.metaCast.closed hmI.curIdx_lt
            htrBody htrArg haAt
          rw [lkExpr_instantiatePure_rev_snoc, drop_take_snocC args hji hiLtA, ← hi1Nat] at h1
          exact h1
        have happNext : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps hd' (args'.take (i + 1#64).toNat)) (Bt.inst args'[i.toNat] 0) := by
          rw [hi1Nat, htake1, vExpr_apps_snocC]; exact .appDF happT haAt
        have hbvrB : bodyE.structLooseBVarRange ≤ (i + 1#64).toNat - j.toNat := by
          simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvrFt; omega
        ecallM hext hl.ctorGet_ok H _ Δ lps k fType (.forallE nm domE bodyE bi) 2#32 m1 _ hm1 hdFt
          (Or.inr (Or.inr rfl)) fun bP m2 hm2 hclB _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        have hdB : LiveExprIn H bP bodyE := hbP rfl nm domE bodyE bi rfl
        have hfp1 : LiveFootprint H (withRootsC H S0 [fType]) := by
          simpa using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm2).2.1 hOS
        ecallM hext hl.inc_ok H (withRootsC H S0 [fType]) _ Δ lps k bP m2 _ hm2 hfp1
          (liveExprIn_liveObjAtH hdB) fun H3 m3 hb3 hfrB hm3 => ?_
        have hdB3 := liveExprIn_mono_on hb3.1 (withRootsC_closed H S0 [fType])
          (hclB _ (withRootsC_closed H S0 [fType]) (withRootsC_mem List.mem_cons_self)) hdB
        have hrelP3 := listRel_liveExpr_mono_on hb3.1 (withRootsC_closed H S0 [fType])
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP
        have hOS3 : OwnedStateC S0 H0 H3 [fType, bP] :=
          ownedStateC_push_fresh (loc1 := [fType]) (loc2 := []) hOS (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) hfrB
        refine castBDecOwned hl hext hfp0 hm3 hOS3 fun H4 m4 hle4 hOS4 hm4 => ?_
        have hdB4 := liveExprIn_mono_on hle4 (withRootsC_closed H3 S0 _)
          (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdB3
        have hrelP4 := listRel_liveExpr_mono_on hle4 (withRootsC_closed H3 S0 _)
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP3
        exact ih H4 (i + 1#64) j bP bodyE (Bt.inst args'[i.toNat] 0) uBt m4
          (by omega) (by omega) (by omega) hOS4 hm4 hrelP4 hdB4 hbvrB htrNext happNext hBuBt
          hNextU fun _ =>
            ⟨At, Bt, uAt, by simpa [hi1Nat] using happT, by simpa [hi1Nat] using haAt, hBuAt, hAtU,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
      · rw [ite_eq_right ht7]
        have hijSub : (i - j).toNat = i.toNat - j.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hji)
        have hndH := (hl.invH_wf hm1).2.1
        have hfpCur : LiveFootprint H (withRootsC H S0 [fType]) :=
          liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx => by
            rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hdFt
        ecallM hext hl.instRev_ok H (withRootsC H S0 [fType]) Fr (allocMapAdd ext0 data nargs capB)
          head0 emp Δ lps k fType fTypeE data nargs nargs capB ptrs args j (i - j) m1 _ hfpCur
          hm1 hdFt hrelP (by omega) fun instRaw H2 m2 hb2 hm2 hinst => ?_
        have hOS2b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
          (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb2
        have hrelP2 := listRel_liveExpr_mono_on hb2.1 (withRootsC_closed H S0 [fType])
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP
        refine castBAdoptExpr hl hext hm2
          (fun ec H3 m3 hext3 hm3 =>
            hClean H3 fType (false, 0#64, ec, ()) none m3 (ownedStateRetC_heapExt hOS2b hext3)
              (fun hc => by cases hc) hm3 fun _ _ hc => by cases hc)
          fun hinst0 => ?_
        obtain ⟨hfInst, hdInst2'⟩ := hinst hinst0
        have hdInst2 : LiveExprIn H2 instRaw (fTypeE.instantiatePure 0
            ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
          simpa [hijSub] using hdInst2'
        have hOS2 : OwnedStateC S0 H0 H2 [fType, instRaw] :=
          ownedStateC_push_fresh (loc1 := [fType]) (loc2 := []) hOS (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) hfInst
        have hinstBvr : lkExprLC (fTypeE.instantiatePure 0
            ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
          refine Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (off := 0) ?_ ?_)
          · intro a ha; exact hargsBvr a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
          · simp only [Nat.zero_add, List.length_take, List.length_drop]; omega
        refine castBDecOwned hl hext hfp0 hm2 hOS2 fun H3 m3 hle3 hOS3 hm3 => ?_
        have hdInst3 := liveExprIn_mono_on hle3 (withRootsC_closed H2 S0 _)
          (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdInst2
        have hrelP3 := listRel_liveExpr_mono_on hle3 (withRootsC_closed H2 S0 _)
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP2
        have hnd3 := (hl.invH_wf hm3).2.1
        have hfpCur3 : LiveFootprint H3 (withRootsC H3 S0 [instRaw]) :=
          liveFootprint_withRootsC hfp0 hOS3.1 hnd3 fun x hx => by
            rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hdInst3
        refine castBEnsurePi hl hext hEnsurePi (S := withRootsC H3 S0 [instRaw]) hfpCur3
          (withRootsC_mem List.mem_cons_self) (Or.inr (withRootsC_left hSe0))
          hm3 ⟨_, hdInst3, hinstBvr, htrTi⟩ hBuI hTiU
          (fun ec H4 m4 hb4 hm4 =>
            hClean H4 instRaw (false, 0#64, ec, ()) none m4
              (ownedStateRetC_borrow hOS3 (fun _ => withRootsC_left)
                (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb4)
              (fun hc => by cases hc) hm4 fun _ _ hc => by cases hc)
          (fun pi nm domE bodyE bi Ap Bp H4 m4 hfPi hm4 hdpi hbvrPi htrPi hdeq => ?_)
        have hOS4 : OwnedStateC S0 H0 H4 [instRaw, pi] :=
          ownedStateC_push_fresh (loc1 := [instRaw]) (loc2 := []) hOS3 (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) hfPi
        have hrelP4 := listRel_liveExpr_mono_on hfPi.1.1 (withRootsC_closed H3 S0 [instRaw])
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP3
        have happPi : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps hd' (args'.take i.toNat)) (.forallE Ap Bp) := .defeq hBuI hdeq happT
        obtain ⟨pF, hSpF, hdpF0⟩ :=
          liveExprIn_lkApps_take hfp0.1 hSe0 (hsp ▸ hde0) i.toNat (by omega)
        have hdpF4 := liveExprIn_mono_on hOS4.1 hfp0.1 hSpF hdpF0
        have htrPrefix : TrExprCastB InBound bud env oc lkenv lps v Δ
            (lkApps hdE (args.take i.toNat)) (VExpr.apps hd' (args'.take i.toNat)) :=
          trExprCastB_lkAppsC (listRel_takeC hrelT i.toNat) htrHd
        obtain ⟨uDomEq, hBuDomEq, hdeqA⟩ :=
          hmI.pi_dom_eq ⟨H4, _, lps, k, m4, pF, hm4, hdpF4⟩ ⟨H4, _, lps, k, m4, pi, hm4, hdpi⟩
            (fun _ hc => by cases hc) (lkExpr_instantiatePure_nil _ 0 true) htrPrefix htrPi
            happPi hfAi
        have haAp : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx args'[i.toNat] Ap :=
          .defeq hBuDomEq hdeqA.symm haAi
        obtain ⟨uAp, hBuAp, hApU⟩ := hmI.metaCast.pi_inv (IsDefEqCastB.refl_r hdeq)
        obtain ⟨uBp, hBuBp, hBpU⟩ := hmI.metaCast.pi_inv_cod (IsDefEqCastB.refl_r hdeq)
        have hNextU : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (Bp.inst args'[i.toNat] 0) (.sort uBp) := by
          have hb := IsDefEqCastB.beta hBuAp hApU hBpU haAp
          simpa [HasTypeCastB, VExpr.inst] using IsDefEqCastB.refl_r hb
        cases htrPi with | forallE _ htrBody =>
        have htrNext : TrExprCastB InBound bud env oc lkenv lps v Δ
            (bodyE.instantiatePure 0 ((args.drop i.toNat).take ((i + 1#64).toNat - i.toNat)) true)
            (Bp.inst args'[i.toNat] 0) := by
          have h1 := trExprCastB_instantiate1_lam hmI.metaCast.closed hmI.curIdx_lt
            htrBody htrArg haAp
          have htakeS :
              (args.drop i.toNat).take ((i + 1#64).toNat - i.toNat) = [args[i.toNat]] := by
            rw [hi1Nat, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hiLtA]; rfl
          rw [htakeS, lkExpr_instantiatePure_singleton_rev]; exact h1
        have happNext : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (VExpr.apps hd' (args'.take (i + 1#64).toNat)) (Bp.inst args'[i.toNat] 0) := by
          rw [hi1Nat, htake1, vExpr_apps_snocC]; exact .appDF happPi haAp
        have hbvrB : bodyE.structLooseBVarRange ≤ (i + 1#64).toNat - i.toNat := by
          have h0 : (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 := hbvrPi
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at h0; omega
        refine castBDecOwned hl hext hfp0 hm4 hOS4 fun H5 m5 hle5 hOS5 hm5 => ?_
        have hdpi5 := liveExprIn_mono_on hle5 (withRootsC_closed H4 S0 _)
          (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdpi
        have hrelP5 := listRel_liveExpr_mono_on hle5 (withRootsC_closed H4 S0 _)
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP4
        ecallM hext hl.ctorGet_ok H5 _ Δ lps k pi (.forallE nm domE bodyE bi) 2#32 m5 _ hm5 hdpi5
          (Or.inr (Or.inr rfl)) fun bP m6 hm6 hclB5 _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        have hdB5 : LiveExprIn H5 bP bodyE := hbP rfl nm domE bodyE bi rfl
        have hfp5 : LiveFootprint H5 (withRootsC H5 S0 [pi]) := by
          simpa using ownedStateRetC_liveFootprint hfp0 (hl.invH_wf hm6).2.1 hOS5
        ecallM hext hl.inc_ok H5 (withRootsC H5 S0 [pi]) _ Δ lps k bP m6 _ hm6 hfp5
          (liveExprIn_liveObjAtH hdB5) fun H7 m7 hb7 hfrB hm7 => ?_
        have hdB7 := liveExprIn_mono_on hb7.1 (withRootsC_closed H5 S0 [pi])
          (hclB5 _ (withRootsC_closed H5 S0 [pi]) (withRootsC_mem List.mem_cons_self)) hdB5
        have hrelP7 := listRel_liveExpr_mono_on hb7.1 (withRootsC_closed H5 S0 [pi])
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP5
        have hOS7 : OwnedStateC S0 H0 H7 [pi, bP] :=
          ownedStateC_push_fresh (loc1 := [pi]) (loc2 := []) hOS5 (fun _ => withRootsC_left)
            (fun _ hx => withRootsC_mem hx) hfrB
        refine castBDecOwned hl hext hfp0 hm7 hOS7 fun H8 m8 hle8 hOS8 hm8 => ?_
        have hdB8 := liveExprIn_mono_on hle8 (withRootsC_closed H7 S0 _)
          (withRootsC_mem (List.mem_append_left _ List.mem_cons_self)) hdB7
        have hrelP8 := listRel_liveExpr_mono_on hle8 (withRootsC_closed H7 S0 _)
          (fun _ hp => withRootsC_left (hPtrsS0 _ hp)) hrelP7
        exact ih H8 (i + 1#64) i bP bodyE (Bp.inst args'[i.toNat] 0) uBp m8
          (by omega) (by omega) (by omega) hOS8 hm8 hrelP8 hdB8 hbvrB htrNext happNext hBuBp
          hNextU fun _ =>
            ⟨Ap, Bp, uAp, by simpa [hi1Nat] using happPi, by simpa [hi1Nat] using haAp, hBuAp, hApU,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
    · rw [ite_eq_right hltN]
      have hiEq : i.toNat = nargs.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltN))
        omega
      have hnjSub : (nargs - j).toNat = nargs.toNat - j.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      have hndH := (hl.invH_wf hm).2.1
      have hfpCur : LiveFootprint H (withRootsC H S0 [fType]) :=
        liveFootprint_withRootsC hfp0 hOS.1 hndH fun x hx => by
          rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hdFt
      ecallM hext hl.instRev_ok H (withRootsC H S0 [fType]) Fr (allocMapAdd ext0 data nargs capB)
        head0 emp Δ lps k fType fTypeE data nargs nargs capB ptrs args j (nargs - j) m _ hfpCur hm
        hdFt hrelP (by omega) fun resRaw H1 m1 hb1 hm1 hres => ?_
      have hOS1b := ownedStateRetC_borrow hOS (fun _ => withRootsC_left)
        (fun _ hx => withRootsC_mem hx) (fun _ hc => by cases hc) hb1
      refine castBAdoptExpr hl hext hm1
        (fun ec H2 m2 hext2 hm2 =>
          hClean H2 fType (false, 0#64, ec, ()) none m2 (ownedStateRetC_heapExt hOS1b hext2)
            (fun hc => by cases hc) hm2 fun _ _ hc => by cases hc)
        fun hres0 => ?_
      obtain ⟨hfRes, hdRes1'⟩ := hres hres0
      have hdRes1 : LiveExprIn H1 resRaw (fTypeE.instantiatePure 0
          ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
        simpa [hiEq, hnjSub] using hdRes1'
      have hOS1 : OwnedStateRetC S0 H0 H1 [fType] (some resRaw) :=
        ownedStateC_to_ret hOS (fun _ => withRootsC_left) (fun _ hx => withRootsC_mem hx) hfRes
      have hresBvr : lkExprLC (fTypeE.instantiatePure 0
          ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
        refine Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (off := 0) ?_ ?_)
        · intro a ha; exact hargsBvr a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        · simp only [Nat.zero_add, List.length_take, List.length_drop]; omega
      have hneA : args ≠ [] := fun h => by
        subst h; rw [lkApps_nil] at hsp; exact hna fE aE hsp.symm
      have hneA' : args' ≠ [] := fun h =>
        hneA (List.eq_nil_of_length_eq_zero (by rw [hlenT, h]; rfl))
      obtain ⟨aInit, aLast, hspA⟩ := list_eq_snoc_of_ne_nilC args hneA
      obtain ⟨aInit', aLast', hspA'⟩ := list_eq_snoc_of_ne_nilC args' hneA'
      have hpos : nargs.toNat > 0 := by rw [hnargs, hspA]; simp
      have hsp' := hsp; rw [hspA, lkApps_snoc] at hsp'; injection hsp' with hfEq haEq
      have hinitLen' : aInit'.length = i.toNat - 1 := by
        have h1 : args'.length = aInit'.length + 1 := by simp [hspA']
        omega
      have hinitLen : aInit.length = aInit'.length := by
        have h1 : args.length = aInit.length + 1 := by simp [hspA]
        have h2 : args'.length = aInit'.length + 1 := by simp [hspA']
        omega
      have htakeLast : args'.take (i.toNat - 1) = aInit' := by
        rw [← hinitLen', hspA', List.take_left]
      have hgetLast : args'[i.toNat - 1]'(by omega) = aLast' := by
        simp [hspA', hinitLen']
      have htrF : TrExprCastB InBound bud env oc lkenv lps v Δ fE (VExpr.apps hd' aInit') := by
        rw [hfEq]; refine trExprCastB_lkApps_iff.mpr ⟨hd', aInit', htrHd, ?_, rfl⟩
        have h1 := listRel_takeC hrelT aInit.length
        have ht1 : args.take aInit.length = aInit := by rw [hspA, List.take_left]
        have ht2 : args'.take aInit.length = aInit' := by rw [hinitLen, hspA', List.take_left]
        rw [ht1, ht2] at h1; exact h1
      have htrA : TrExprCastB InBound bud env oc lkenv lps v Δ aE aLast' := by
        have h1 := listRel_getElem hrelT (i := aInit.length) (by simp [hspA])
          (by rw [hinitLen]; simp [hspA'])
        have h2 : args[aInit.length]'(by simp [hspA]) = aE := by rw [haEq]; simp [hspA]
        have h3 : args'[aInit.length]'(by rw [hinitLen]; simp [hspA']) = aLast' := by
          simp [hspA', hinitLen]
        rwa [h2, h3] at h1
      obtain ⟨Af, Bf, uAf, hfT, haT, hBuAf, huAf, hTiEq⟩ := hlast (by omega)
      rw [htakeLast] at hfT; rw [hgetLast] at haT hTiEq
      have happE : VExpr.apps hd' (args'.take i.toNat) = .app (VExpr.apps hd' aInit') aLast' := by
        have htAll : args'.take i.toNat = args' := by
          rw [hiEq, hnargs, hlenT]; exact List.take_length
        rw [htAll, hspA', vExpr_apps_snocC]
      rw [happE] at happT
      refine hClean H1 fType (true, resRaw, 0#32, ()) (some resRaw) m1 hOS1 (fun _ => rfl) hm1
        fun H2 hle2 _ => ?_
      have hdRes2 := liveExprIn_mono_on hle2 (withRootsC_closed H1 S0 [resRaw])
        (withRootsC_mem List.mem_cons_self) hdRes1
      exact ⟨_, .app (VExpr.apps hd' aInit') aLast', Ti, ui, hdRes2, hresBvr,
        .app htrF htrA hfT haT hBuAf huAf (hTiEq ▸ htrTi), .app htrF htrA, htrTi, happT, hBuI, hTiU⟩

public section

/-- **Pure 19-Rule Polymorphic-`Frame` `infer_app_io_realizes` (`SF-D4a`)**:
walks `leanTcInferAppSpec` (`io = true`), `collectAppArgsSpec`, and `leanTcInferAppLoop` directly
over 19-rule `IsDefEqCastB`, `TrExprCastB`, `TcCheckRuleCastB19`, `LkExprSortBound`, and
`SF-C2`-aligned RC ownership (`LiveFootprint`/`BorrowStepH`/`FreshOwnedH`). -/
theorem infer_app_io_castB_of_lower {Frame InBound bud env oc lkenv v rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv hl.domExpr)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H S Fr k Δ lps e fE aE m Q}
    (hfp : LiveFootprint H S) (hm : invH H Fr Δ lps k m)
    (hde : LiveExprIn H e (.app fE aE)) (hlc : lkExprLC (.app fE aE))
    (hpre : TcInferPreCastB19 InBound bud env oc lkenv lps v Δ true (.app fE aE))
    (hInferCore : TcCalleeInferCore19 Frame InBound bud env oc lkenv rt tc invH Γc k lps v
      (some true))
    (hEnsurePi : TcCalleeEnsurePi19 Frame InBound bud env oc lkenv tc invH Γc k Δ lps v)
    (hQ : ∀ ok r err H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ok = true → FreshOwnedH H H' S r ∧
        TcInferPostCastB19 InBound bud env oc lkenv lps v H' Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferAppSpec]; simp only [Bool.true_eq_false, ↓reduceIte]
  have ⟨_, hnd0, _⟩ := hl.invH_wf hm
  let S0 := withRootsC H S [e]
  have hfp0 : LiveFootprint H S0 := liveFootprint_withRootsC hfp (LkHeapLeOn.refl S H) hnd0
    fun x hx => by rw [List.mem_singleton.mp hx]; exact liveExprIn_liveObjAtH hde
  have hSe0 : S0 e := withRootsC_mem List.mem_cons_self
  refine castBCollectAppArgs hl hext (hl.invH_frUpd_id.mpr hm) hde (fun m1 hm1 => ?_)
    (fun data nargs capB hd ptrs hdE args m1 hnone hm1 hclP hsp hnargs hna hdHd hrelP => ?_)
  · simp only [↓reduceIte]
    refine castBFail hl hext hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H2 m2 hext2 hm2 => ?_
    ecallM hext hl.u64VecFree_ok H2 Fr (hl.extOf Fr) (hl.headOf Fr) emp Δ lps k
      0#64 0#64 0#64 0 [] m2 _ (fun h => (h rfl).elim) hm2 fun m3 hm3 =>
        hQ false 0#64 ec H2 m3 (borrowStepH_of_heapExt hext2) (hl.invH_frUpd_id.mp hm3)
          fun hc => by cases hc
  · by_cases hhd0 : hd = 0#64
    · rw [ite_eq_left hhd0]
      refine castBFail hl hext hm1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m2 hext2 hm2 => ?_
      ecallM hext hl.u64VecFree_ok H2 Fr (hl.extOf Fr) (hl.headOf Fr) emp Δ lps k
        data nargs nargs capB ptrs m2 _ hnone hm2 fun m3 hm3 =>
          hQ false 0#64 ec H2 m3 (borrowStepH_of_heapExt hext2) (hl.invH_frUpd_id.mp hm3)
            fun hc => by cases hc
    · rw [ite_eq_right hhd0]
      obtain ⟨hShd, hPtrsS0⟩ := hclP S0 hfp0.1 hSe0
      obtain ⟨⟨e', T, htrE, heT⟩, hSB⟩ := hpre.2 rfl
      have hbvr : (LkExpr.app fE aE).structLooseBVarRange = 0 := hlc
      rw [hsp] at htrE hbvr hSB
      have ⟨hhdBvr, hargsBvr⟩ := lkApps_bvr_zero.mp hbvr
      have hHdSB : LkExprSortBound InBound lps v hdE := (lkExprSortBound_lkApps_iff.mp hSB).1
      obtain ⟨hd', args', htrHd, hrelT, he'Eq⟩ := trExprCastB_lkApps_iff.mp htrE
      rw [he'Eq] at heT
      obtain ⟨⟨Thd, hhdT⟩, hpeel⟩ := vExpr_apps_hasType_peelC hmI args' heT
      refine cCall_intro (hInferCore (S0 := S0) (fun _ h => by cases h; rfl)
        hm1 hfp0 hShd hdHd (fun _ => hhdBvr)
        ⟨(fun hc => by cases hc), fun _ => ⟨⟨hd', Thd, htrHd, hhdT⟩, hHdSB⟩⟩
        fun okF fType errF H2 m2 hb2 hm2 hfType => ?_)
      have hrelP2 := listRel_liveExpr_mono_on hb2.1 hfp0.1 hPtrsS0 hrelP
      dsimp only
      by_cases hok : okF = false
      · rw [ite_eq_left hok]
        ecallM hext hl.u64VecFree_ok H2 Fr (hl.extOf Fr) (hl.headOf Fr) emp Δ lps k
          data nargs nargs capB ptrs m2 _ hnone hm2 fun m3 hm3 =>
            hQ false 0#64 errF H2 m3 (borrowStepH_anti (fun _ => withRootsC_left) hb2)
              (hl.invH_frUpd_id.mp hm3) fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨hfFt, ftE, hdChk, T0, u0, hdFt, hftBvr, _, htrHdChk, htrT0, hhdChkT0, hBu0, hT0U⟩ :=
          hfType (bool_ne_false hok)
        have hdeqHd := hmI.tr_defeq_castB htrHdChk htrHd hhdChkT0
        have hhd'T0 : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx hd' T0 :=
          IsDefEqCastB.refl_r hdeqHd
        exact ⟨nargs.toNat + 1,
          inferAppLoop_castB hl hmI hext hfp0 hSe0 hde hPtrsS0 hEnsurePi
            (fun ok r err H' m' hb' hm' hok' =>
              hQ ok r err H' m' (borrowStepH_anti (fun _ => withRootsC_left) hb') hm' fun h =>
                let ⟨hf, hp⟩ := hok' h; ⟨freshOwnedH_anti (fun _ => withRootsC_left) hf, hp⟩)
            hnone hsp hnargs hna hargsBvr hrelT htrHd hpeel (nargs.toNat + 1) H2 0#64 0#64 fType
            ftE T0 u0 m2 (by simp) (Nat.le_refl _) (Nat.zero_le _)
            (freshOwnedH_to_ownedStateC hfFt) hm2 hrelP2 hdFt
            (by simp [show ftE.structLooseBVarRange = 0 from hftBvr])
            (by simpa [lkExpr_instantiatePure_nil] using htrT0)
            (by simpa [VExpr.apps] using hhd'T0) hBu0 hT0U fun h0 => by cases h0⟩

/-! ## 4. Master `8/8` Wave-D Target (`tcLowerDeepInferCastB_of_lower`) -/

/-- **Master `8/8` Pure 19-Rule Polymorphic-`Frame` `Infer` + `instantiate1` Theorem (`SF-D4a`)**:
discharges ALL `8/8` `Infer` + `instantiate1` fields of `TcLowerDeepInferCastB` (`infer_const`,
`infer_lambda`, `infer_pi`, `infer_app_io`, `infer_let`, `infer_proj`, `inst1_app`, `inst1_let`)
directly on 19-rule `IsDefEqCastB` + `LkExprLevelsBound`/`LkExprSortBound` + `TcCastMeta` +
polymorphic `Frame : Type` + literal `LiveExprIn` (ZERO `SfCastB13Bridge`, ZERO
`Sf2b1ToSfC2Bridge`, ZERO `toLevelEquivHeapDen`!). -/
theorem tcLowerDeepInferCastB_of_lower
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hl : TcInferCastBLowerExt Frame InBound bud env oc lkenv v rt pool st tc invH Γext)
    (hmI : TcInferCastBMeta InBound bud env oc lkenv hl.domExpr)
    (heP : TcEnvProjCastBMeta InBound bud env oc lkenv) :
    TcLowerDeepInferCastB Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext where
  infer_const_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _} _ hm hfp _ =>
    infer_const_castB_of_lower hl hmI heP hext hfp hm
  infer_lambda_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hm hfp _ =>
    infer_lambda_castB_of_lower hl hmI hext hfp hm
  infer_pi_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hm hfp _ =>
    infer_pi_castB_of_lower hl hmI hext hfp hm
  infer_app_io_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _} _ hm hfp _ =>
    infer_app_io_castB_of_lower hl hmI hext hfp hm
  infer_let_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hm hfp _ =>
    infer_let_castB_of_lower hl hext hfp hm
  infer_proj_realizes := fun {_} hext {_ _ _ _ _ _ _ _ _ _ _ _ _} _ hm hfp _ =>
    infer_proj_castB_of_lower hl hmI heP hext hfp hm
  inst1_app_sound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hfp =>
    inst1_app_castB_of_lower hl hmI hfp hm
  inst1_let_sound := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm hfp =>
    inst1_let_castB_of_lower hl hmI hfp hm

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 inst1_app_castB_of_lower
#assert_std3 inst1_let_castB_of_lower
#assert_std3 infer_const_castB_of_lower
#assert_std3 infer_app_io_castB_of_lower
#assert_std3 tcLowerDeepInferCastB_of_lower

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWp
