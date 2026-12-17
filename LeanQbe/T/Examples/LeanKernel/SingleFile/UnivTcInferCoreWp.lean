/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpLet
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TcLowerDeepInv` `Infer` + `instantiate1` Discharge (`SingleFile/UnivTcInferCoreWp`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-B Worker `SF-2b1` top-level discharge of ALL `8`
`Infer` + `instantiate1` fields backed by `SingleFile/UnivHeapDen.lean` (`LkLiveHeapInvCore`,
`LkConcreteHeapDen`, `LkHeapLeOn S`) and `TypeChecker/EngineWpInfer.lean`:

1. **Direct `instantiate1` & `infer_const` Proofs**:
   - `inst1_app_sound_of_lower`, `inst1_let_sound_of_lower`,
   - `infer_const_realizes_of_lower` (`leanTcInferConstantSpec` + `leanTcCheckLevelsLoop`).
2. **Remaining Hardened Cyclic Loop Proofs**:
   - `infer_app_io_framed_of_lower` (`leanTcInferAppSpec` `io = true` + `collectAppArgsSpec` +
     `leanTcInferAppLoop`),
   - `infer_proj_framed_of_lower` (`leanTcInferProjSpec` + `leanTcInferProjAfterArgs` +
     `leanTcInferProjParamsLoop` + `leanTcInferProjFieldsLoop`).
3. **Master `8/8` Wave-C Target (`tcLowerDeepInferFramed_of_lower`)**:
   exposes `TcLowerDeepInferFramed` directly from `TcInferCicMeta` + `TcEnvProjMeta` +
   `TcInferLowerExt` (`[P0-1]`: no unframed bridge!).
4. **Formal Unframed-Callee Obstruction (`tcLowerDeepInv_unframed_vec_obstruction`)**:
   proves concretely why unframed `EngineWpFullCic2.TcLowerDeepInv` cyclic callees cannot preserve
   freshly allocated `ScopedU64Vec` buffers across `leanTcInferProjParamsLoop`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpLet

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWp leaked arch imports: {arch.toList}"

local macro "ecallI" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

private theorem bool_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

private theorem listRel_denExpr_mono_on {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    {ps : List (BitVec 64)} {es : List LkExpr}
    (hS : ∀ p ∈ ps, S p) (hr : ListRel (den.expr H) ps es) :
    ListRel (den.expr H') ps es := by
  induction hr with
  | nil => exact .nil
  | cons hd _ ih =>
    exact .cons (hl.denExpr_mono_on hle hcl (hS _ List.mem_cons_self) hd)
      (ih fun p hp => hS p (List.mem_cons_of_mem _ hp))

private theorem listRel_denExpr_liveAny {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    {H : LkHeapMap} {ps : List (BitVec 64)} {es : List LkExpr}
    (hr : ListRel (den.expr H) ps es) : ∀ p ∈ ps, LiveAnyIn H p := by
  induction hr with
  | nil => intro _ h; cases h
  | cons hd _ ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | htl
    · exact hl.denExpr_liveAny hd
    · exact ih p htl

/-! ## 1. `inst1_app_sound` & `inst1_let_sound` (`lk_expr_instantiate1`) -/

public section

/-- **Hardened Framed Proof (`inst1_app_sound`)**: discharges `lk_expr_instantiate1` for
dependent application typing with closedness `structLooseBVarRange = 0`. -/
theorem inst1_app_sound_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {H ext head Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m Q F}
    (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hfb : den.expr H fb bodyE) (harg : den.expr H arg aE)
    (hbvrPi : (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0)
    (hbvrA : aE.structLooseBVarRange = 0)
    (hpi : TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B'))
    (hf' : TrExprS env lkenv lps Δ fE f') (ha' : TrExprS env lkenv lps Δ aE a')
    (hfT : env.HasType lps.length Δ.toVCtx f' (.forallE A' B'))
    (haT : env.HasType lps.length Δ.toVCtx a' A2')
    (hconv : env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u))
    (hQ : ∀ res H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) res) →
      Q (res, ()) m') :
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False) := by
  cases hpi with | forallE _ htrBody =>
  have haA' : env.HasType lps.length Δ.toVCtx a' A' := VEnv.HasType.defeq hconv haT
  have hwf : env.CtxWF lps.length Δ.toVCtx := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact hl.invH_ctx_wf H ext head Δ lps k m1 h1
  have hH : hl.invHeap H := by
    obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact hl.invH_heap H ext head Δ lps k m1 h1
  obtain ⟨uR, hBRU⟩ := hmC.pi_app_type_isType hwf ⟨H, hH, hfb⟩ htrBody
    ⟨aE, ⟨H, hH, harg⟩, ha'⟩ hfT haA'
  have hbvrBody : bodyE.structLooseBVarRange ≤ 1 := by
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hbvrPi; omega
  have hbvrRes : (bodyE.instantiatePure 0 [aE] false).structLooseBVarRange = 0 :=
    Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [aE]) (rev := false)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hbvrA) (off := 0)
      (by simpa using hbvrBody))
  have htrInst : TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 [aE] false) (B'.inst a' 0) :=
    trExprS_instantiate1_lam hmC.closed htrBody ha' haA'
  have huA' : env.HasType lps.length Δ.toVCtx A' (.sort u) := hconv.symm.trans hconv
  exact hl.inst1_ok H ext head Δ lps k fb arg bodyE aE m F Q hm hfb harg
    fun res H' m' hle hm' hres => hQ res H' m' hle hm' fun hr0 =>
      ⟨_, .app f' a', B'.inst a' 0, uR, hres hr0, hbvrRes,
        .app hf' ha' hfT haA' huA' htrInst, .app hf' ha', htrInst, .app hfT haA', hBRU⟩

/-- **Hardened Framed Proof (`inst1_let_sound`)**: discharges `lk_expr_instantiate1` for
let-body ζ-reduction with closedness `structLooseBVarRange = 0`. -/
theorem inst1_let_sound_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {H ext head Δ lps k lb lv nm ty val body nd e' A m Q F}
    (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hlb : den.expr H lb body) (hlv : den.expr H lv val)
    (hbvr : (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0)
    (hlet : TrExprS env lkenv lps Δ (.letE nm ty val body nd) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ res H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → ∃ r', denVOfClosed env lkenv lps (den.expr H') Δ res r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (res, ()) m') :
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False) := by
  cases hlet with | letE _ htrVal _ _ htrBody =>
  have htrInst : TrExprS env lkenv lps Δ (body.instantiatePure 0 [val] false) e' :=
    trExprS_instantiate1_let hmC.closed htrBody htrVal
  have hbvrVal : val.structLooseBVarRange = 0 := by
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hbvr; exact hbvr.1.2
  have hbvrBody : body.structLooseBVarRange ≤ 1 := by
    simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hbvr; omega
  have hbvrRes : (body.instantiatePure 0 [val] false).structLooseBVarRange = 0 :=
    Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [val]) (rev := false)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hbvrVal) (off := 0)
      (by simpa using hbvrBody))
  exact hl.inst1_ok H ext head Δ lps k lb lv body val m F Q hm hlb hlv
    fun res H' m' hle hm' hres => hQ res H' m' hle hm' fun hr0 =>
      ⟨e', ⟨_, hres hr0, hbvrRes, htrInst⟩, heT⟩

end

/-! ## 2. `infer_const` (`leanTcInferConstantSpec` + `leanTcCheckLevelsLoop`) -/

private theorem checkLevelsLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onOk : Mem 64 → Prop} {Q : Post tExpE}
    (hcl : HeapClosed H S)
    (hFail : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      Q (false, 0#64, ec, ()) m') :
    ∀ (ls : List LkLevel) (cur : BitVec 64) (m : Mem 64),
      (invH H ext head Δ lps k ⋆ F) m → hl.denLvls H cur ls →
      (∀ us' m', (invH H ext head Δ lps k ⋆ F) m' → lkLevelsToVLevels lps ls = some us' →
        onOk m') →
      leanTcCheckLevelsLoop Γc tc onOk Q (ls.length + 1) cur m
  | [], cur, m, hm, hd, hok => by
    dsimp only [leanTcCheckLevelsLoop]
    have hnot : ¬ (cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64) := fun h => by
      obtain ⟨_, _, hcons⟩ := (hl.denLvls_cons_iff H cur [] hd).mp h; cases hcons
    rw [ite_eq_right hnot]; exact hok [] m hm rfl
  | u :: rest, cur, m, hm, hd, hok => by
    dsimp only [leanTcCheckLevelsLoop]
    have hcons : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 :=
      (hl.denLvls_cons_iff H cur (u :: rest) hd).mpr ⟨u, rest, rfl⟩
    rw [ite_eq_left hcons]
    ecallI hext hl.listHead_ok H ext head Δ lps k cur m F _ hm (Or.inl ⟨u, rest, hd⟩)
      fun hdP m1 hm1 hhd _ => ?_
    have hdu : den.level H hdP u := hhd u rest hd
    ecallI hext hl.checkLevel_ok H ext head Δ lps k hdP u m1 F _ hm1 hdu fun ok m2 hm2 hchk => ?_
    dsimp only
    by_cases h0 : ok = 0#32
    · rw [ite_eq_left h0]; exact framedErrCode hl hext hcl hm2 hFail
    · rw [ite_eq_right h0]
      obtain ⟨u', hu'⟩ := hchk h0
      ecallI hext hl.listTail_ok H ext head Δ lps k cur u rest m2 F _ hm2 hd
        fun tl m3 hm3 hdtl => ?_
      exact checkLevelsLoop_framed hl hext hcl hFail rest tl m3 hm3 hdtl
        fun rest' m' hm' hrest' =>
          hok (u' :: rest') m' hm' (by simp [lkLevelsToVLevels, hu', hrest'])

public section

/-- **Hardened Framed Proof (`infer_const_realizes`)**: walks `leanTcInferConstantSpec` and
`leanTcCheckLevelsLoop` end-to-end with `LkHeapLeOn`, `lkLevelsToVLevels`, `lkExprLevelsReduced`,
`lkExprLevelsDepthLt`, and `structLooseBVarRange = 0`! -/
theorem infer_const_realizes_of_lower {env lkenv tc rt invH den Γext}
    (heP : TcEnvProjMeta env lkenv) (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e nm ls io m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (_hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e (.const nm ls))
    (hpre : TcInferPre env lkenv lps Δ io (.const nm ls))
    (hQ : ∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferConstantSpec]
  refine framedTcStPool hl hm ?_
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.const nm ls) 0#32 m F _ hm hde
    fun nmP m1 hm1 _ hnm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdNm : den.name H nmP nm := hnm rfl nm ls rfl
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.const nm ls) 1#32 m1 F _ hm1 hde
    fun lsP m2 hm2 _ _ hls _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdLs : hl.denLvls H lsP ls := hls rfl nm ls rfl
  refine framedTcFindCinfo hl hext hm2 hdNm fun ci H3 m3 hle3 hm3 hci => ?_
  have hde3 := hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial hde
  have hdNm3 := hl.denName_mono_on hle3.to_on (heapClosed_true H) trivial hdNm
  have hdLs3 := hl.denLvls_mono_on hle3.to_on (heapClosed_true H) trivial hdLs
  have hcl3 : HeapClosed H3 (withRoots H3 S []) := withRoots_closed H3 S []
  have hFail3 : ∀ ec H' m', LkHeapLeOn (withRoots H3 S []) H3 H' →
      (invH H' ext head Δ lps k ⋆ F) m' → Q (false, 0#64, ec, ()) m' :=
    fun ec H' m' hle' hm' =>
      hQ false 0#64 ec H' m' (hle3.to_on.trans (leOn_of_withRoots hle')) hm' fun hc => by cases hc
  dsimp only [leanTcInferConstAfterCi]
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact framedFail hl hext hcl3 hm3 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
      (Or.inr (hl.denName_liveAny hdNm3)) hFail3
  · rw [ite_eq_right hci0]
    obtain ⟨cinfo, hdCi, hfind⟩ := hci hci0
    ecallI hext hl.cinfoLparams_ok H3 ext head Δ lps k ci cinfo m3 F _ hm3 hdCi
      fun psP m4 hm4 hdPs => ?_
    ecallI hext hl.listLen_ok H3 ext head Δ lps k psP m4 F _ hm4 (Or.inl ⟨_, hdPs⟩)
      fun np m5 hm5 hnp _ => ?_
    ecallI hext hl.listLen_ok H3 ext head Δ lps k lsP m5 F _ hm5 (Or.inr ⟨_, hdLs3⟩)
      fun nl m6 hm6 _ hnl => ?_
    dsimp only
    by_cases hlenNe : np ≠ nl
    · rw [ite_eq_left hlenNe]
      exact framedFail hl hext hcl3 hm6 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
        (Or.inr (hl.denName_liveAny hdNm3)) hFail3
    · rw [ite_eq_right hlenNe]
      have hlen : ls.length = cinfo.toConstantVal.levelParams.length := by
        have heq : np = nl := Decidable.of_not_not hlenNe
        rw [← hnl ls hdLs3, ← heq, hnp _ hdPs]
      have hinstTy : ∀ us' m7, (invH H3 ext head Δ lps k ⋆ F) m7 →
          lkLevelsToVLevels lps ls = some us' →
          cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
          cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, hl.pool, cty, psP, lsP, ())
            (fun res => mAdoptExpr Γc tc res (fun ec m' => Q (false, 0#64, ec, ()) m')
              (fun v m' => Q (true, v, 0#32, ()) m'))) m7 := fun us' m7 hm7 hus' => by
        obtain ⟨vc, hvc, _, hvcUv, htrTy, uTy, htyT⟩ := heP.trEnv.consts_tr nm cinfo hfind
        have ⟨husLen, hwfU⟩ := lkLevelsToVLevels_wf hus'
        have husUvars : us'.length = vc.uvars := husLen.trans (hlen.trans hvcUv.symm)
        have htrRaw : TrExprS env lkenv lps Δ
            (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
              cinfo.toConstantVal.levelParams ls) (vc.type.instL us') :=
          trExprS_instantiateLParamsRaw hlen hus' (heP.const_proj_instL hlen hus') htrTy
        have hleEquiv :=
          lkExpr_instantiateLParamsPure_levelEquiv_raw hlen hus' (trExprS_levelsValid htrTy)
        have hbvrRaw : (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
            cinfo.toConstantVal.levelParams ls).structLooseBVarRange = 0 := by
          rw [lkExprInstantiateLParamsRaw_bvr]; exact trExprS_empty_bvr_zero htrTy
        have htySort :
            env.HasType lps.length Δ.toVCtx (vc.type.instL us') (.sort (uTy.inst us')) := by
          simpa [VEnv.HasType, VExpr.instL] using
            vEnv_isDefEq_append_tail (Γtail := Δ.toVCtx) (htyT.instL hwfU)
        have hH3 : hl.invHeap H3 := by
          obtain ⟨m7a, _, _, _, h7a, _⟩ := sep_iff.mp hm7
          exact hl.invH_heap H3 ext head Δ lps k m7a h7a
        have ⟨hred, hdep⟩ := hl.denCInfo_levels_wf hH3 hdCi
        have hoff := hl.denLvls_offset_lt hH3 hdLs3
        ecallI hext hl.cinfoType_ok H3 ext head Δ lps k ci cinfo m7 F _ hm7 hdCi
          fun cty m8 hm8 hdCty => ?_
        ecallI hext hl.instLParams_ok H3 ext head Δ lps k cty psP lsP cinfo.toConstantVal.type
          cinfo.toConstantVal.levelParams ls us' m8 F _ hm8 hdCty hdPs hdLs3 hus' hred hdep hoff
          fun res H9 m9 hle9 hm9 hres => ?_
        refine framedAdoptExpr hl hext (S := withRoots H9 S []) (withRoots_closed H9 S []) hm9
          (fun ec H10 m10 hle10 hm10 =>
            hQ false 0#64 ec H10 m10
              ((hle3.to_on.trans hle9.to_on).trans (leOn_of_withRoots hle10)) hm10
              fun hc => by cases hc) fun hr0 => ?_
        have hH9 : hl.invHeap H9 := by
          obtain ⟨m9a, _, _, _, h9a, _⟩ := sep_iff.mp hm9
          exact hl.invH_heap H9 ext head Δ lps k m9a h9a
        have hlpsEq : lps = hl.lpsDecl := by
          obtain ⟨m9a, _, _, _, h9a, _⟩ := sep_iff.mp hm9
          exact hl.invH_lps H9 ext head Δ lps k m9a h9a
        have hdRaw : den.expr H9 res (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
            cinfo.toConstantVal.levelParams ls) :=
          hl.den_levelEquiv H9 res _ _ hH9 (hres hr0) (hlpsEq ▸ hleEquiv)
        exact hQ true res 0#32 H9 m9 (hle3.to_on.trans hle9.to_on) hm9 fun _ =>
          ⟨_, .const (lkNameToVName nm) us', vc.type.instL us', uTy.inst us', hdRaw, hbvrRaw,
            .const hfind hvc hus' husUvars htrRaw, .const hus', htrRaw,
            VEnv.HasType.const hvc husUvars hwfU, htySort⟩
      cases io
      · simp only [↓reduceIte]
        have hRunLvls : ∀ mx, (invH H3 ext head Δ lps k ⋆ F) mx →
            ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP mx := fun mx hmx =>
          ⟨ls.length + 1,
            checkLevelsLoop_framed hl hext hcl3 hFail3 ls lsP mx hmx hdLs3
              fun us' m' hm' hus' => hinstTy us' m' hm' hus'⟩
        have hChkDef : ∀ m7, (invH H3 ext head Δ lps k ⋆ F) m7 →
            cCall1 Γc "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m8 =>
              if isd ≠ 0#32 then cCall1 Γc "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                cCall1 Γc "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m9 =>
                  if dsf = 2#32 then mRd32 (tc + 32#64) (fun ds m10 =>
                    if ds = 1#32 then mTcFail Γc tc 13#32 e 0#64 nmP
                      (fun ec m' => Q (false, 0#64, ec, ()) m') m10
                    else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m10) m9
                  else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m9)) m8
              else ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP m8) m7 := fun m7 hm7 => by
          ecallI hext hl.cinfoIsDefn_ok H3 ext head Δ lps k ci cinfo m7 F _ hm7 hdCi
            fun isd m8 hm8 hisdOk => ?_; dsimp only
          by_cases hisd : isd ≠ 0#32
          · rw [ite_eq_left hisd]
            obtain ⟨dvVal, rfl⟩ := hisdOk hisd
            ecallI hext hl.cinfoVal_ok H3 ext head Δ lps k ci (.defnInfo dvVal) m8 F _ hm8 hdCi
              fun dv m9 hm9 _ hdvOk => ?_
            ecallI hext hl.defnValSafety_ok H3 ext head Δ lps k dv dvVal m9 F _ hm9
              (hdvOk dvVal rfl) fun dsf m10 hm10 => ?_; dsimp only
            by_cases hdsf : dsf = 2#32
            · rw [ite_eq_left hdsf]
              refine frame_ex_rd32 hm10
                (fun m0 h0 => (hl.inv_ptrs H3 ext head Δ lps k m0 h0).2.2.2.2.1)
                fun ds => ?_
              by_cases hds1 : ds = 1#32
              · rw [ite_eq_left hds1]
                exact framedFail hl hext hcl3 hm10 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
                  (Or.inr (hl.denName_liveAny hdNm3)) hFail3
              · rw [ite_eq_right hds1]; exact hRunLvls m10 hm10
            · rw [ite_eq_right hdsf]; exact hRunLvls m10 hm10
          · rw [ite_eq_right hisd]; exact hRunLvls m8 hm8
        ecallI hext hl.cinfoIsUnsafe_ok H3 ext head Δ lps k ci cinfo m6 F _ hm6 hdCi
          fun isu m7 hm7 => ?_; dsimp only
        by_cases hisu : isu ≠ 0#32
        · rw [ite_eq_left hisu]
          refine frame_ex_rd32 hm7 (fun m0 h0 => (hl.inv_ptrs H3 ext head Δ lps k m0 h0).2.2.2.2.1)
            fun ds => ?_
          by_cases hds0 : ds ≠ 0#32
          · rw [ite_eq_left hds0]
            exact framedFail hl hext hcl3 hm7 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
              (Or.inr (hl.denName_liveAny hdNm3)) hFail3
          · rw [ite_eq_right hds0]; exact hChkDef m7 hm7
        · rw [ite_eq_right hisu]; exact hChkDef m7 hm7
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨_, _, htrC, _⟩ := hpre rfl
        cases htrC with | const hus' => exact hinstTy _ m6 hm6 hus'

end

/-! ## 3. `infer_app_io` (`leanTcInferAppSpec` `io = true` + `leanTcInferAppLoop`) -/

private theorem vExpr_apps_append (hd : VExpr) (xs ys : List VExpr) :
    VExpr.apps hd (xs ++ ys) = VExpr.apps (VExpr.apps hd xs) ys := by
  induction xs generalizing hd with
  | nil => rfl
  | cons x rest ih => exact ih (.app hd x)

private theorem vExpr_apps_snoc (hd : VExpr) (xs : List VExpr) (a : VExpr) :
    VExpr.apps hd (xs ++ [a]) = .app (VExpr.apps hd xs) a := by
  rw [vExpr_apps_append]; rfl

private theorem list_eq_snoc_of_ne_nil {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, last, heq⟩ := list_eq_snoc_of_ne_nil (b :: rest) (by simp)
    ⟨a :: init, last, by simp [heq]⟩

private theorem listRel_take {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hr : ListRel R xs ys) : ∀ m : Nat, ListRel R (xs.take m) (ys.take m) := by
  induction hr with
  | nil => intro _; simp only [List.take_nil]; exact .nil
  | cons h1 _ ih => intro m; cases m with | zero => exact .nil | succ j => exact .cons h1 (ih j)

private theorem vExpr_apps_hasType_peel {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {H : LkHeapMap} {lps : List LkName} {Δ : VLCtx}
    (hH : hl.invHeap H) (hwf : env.CtxWF lps.length Δ.toVCtx)
    {hdE : LkExpr} {hd' : VExpr} (htrHd : TrExprS env lkenv lps Δ hdE hd') :
    ∀ (args : List LkExpr) (args' : List VExpr) {T},
      (∃ p, den.expr H p (lkApps hdE args)) →
      ListRel (TrExprS env lkenv lps Δ) args args' →
      env.HasType lps.length Δ.toVCtx (VExpr.apps hd' args') T →
      (∃ Thd, env.HasType lps.length Δ.toVCtx hd' Thd) ∧
      (∀ (k : Nat) (hk : k < args'.length), ∃ Ak Bk,
        env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (args'.take k)) (.forallE Ak Bk) ∧
        env.HasType lps.length Δ.toVCtx args'[k] Ak) := by
  intro args args'
  suffices h : ∀ (n : Nat) (xs : List LkExpr) (xs' : List VExpr) (_hlen : xs'.length = n) {T},
      (∃ p, den.expr H p (lkApps hdE xs)) →
      ListRel (TrExprS env lkenv lps Δ) xs xs' →
      env.HasType lps.length Δ.toVCtx (VExpr.apps hd' xs') T →
      (∃ Thd, env.HasType lps.length Δ.toVCtx hd' Thd) ∧
      (∀ (k : Nat) (hk : k < xs'.length), ∃ Ak Bk,
        env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (xs'.take k)) (.forallE Ak Bk) ∧
        env.HasType lps.length Δ.toVCtx xs'[k] Ak) from
    fun {T} => h args'.length args args' rfl
  intro n; induction n with
  | zero =>
    intro xs xs' hlen T _ _ hT
    cases xs' with
    | nil => exact ⟨⟨T, hT⟩, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | cons _ _ => cases hlen
  | succ m ih =>
    intro xs xs' hlen T ⟨p, hdp⟩ hrel hT
    have hne' : xs' ≠ [] := fun h => by subst h; cases hlen
    have hlenEq : xs.length = xs'.length := listRel_length hrel
    have hne : xs ≠ [] := fun h => by rw [h] at hlenEq; simp at hlenEq; omega
    obtain ⟨init, last, hsp⟩ := list_eq_snoc_of_ne_nil xs hne
    obtain ⟨init', last', hsp'⟩ := list_eq_snoc_of_ne_nil xs' hne'
    subst hsp; subst hsp'
    have hdlLen' : init'.length = m := by simp at hlen; omega
    have hdlLen : init.length = m := by simp at hlenEq; omega
    rw [lkApps_snoc] at hdp
    rw [vExpr_apps_snoc] at hT
    obtain ⟨pf, _, hdpf, _⟩ := hl.denExpr_app_children hdp
    have hrelInit : ListRel (TrExprS env lkenv lps Δ) init init' := by
      have h1 := listRel_take hrel m
      have ht1 : (init ++ [last]).take m = init := by rw [← hdlLen, List.take_left]
      have ht2 : (init' ++ [last']).take m = init' := by rw [← hdlLen', List.take_left]
      rwa [ht1, ht2] at h1
    have htrLast : TrExprS env lkenv lps Δ last last' := by
      have h1 := listRel_getElem hrel (i := m) (by simp [hdlLen]) (by simp [hdlLen'])
      have hg1 : (init ++ [last])[m]'(by simp [hdlLen]) = last := by simp [hdlLen]
      have hg2 : (init' ++ [last'])[m]'(by simp [hdlLen']) = last' := by simp [hdlLen']
      rwa [hg1, hg2] at h1
    have htrInit : TrExprS env lkenv lps Δ (lkApps hdE init) (VExpr.apps hd' init') :=
      trExprS_lkApps_iff.mpr ⟨hd', init', htrHd, hrelInit, rfl⟩
    have hdenApp : denVOf env lkenv lps (den.toUnion hl.invHeap).expr Δ p
        (.app (VExpr.apps hd' init') last') :=
      ⟨.app (lkApps hdE init) last, ⟨H, hH, hdp⟩, .app htrInit htrLast⟩
    obtain ⟨A, B, hfT, haT⟩ := hmC.app_inv hwf hdenApp hT
    obtain ⟨hHd, hPrev⟩ := ih init init' hdlLen' ⟨pf, hdpf⟩ hrelInit hfT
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

private theorem drop_take_snoc {α : Type} (xs : List α) {j i : Nat} (hji : j ≤ i)
    (hi : i < xs.length) :
    (xs.drop j).take (i - j) ++ [xs[i]] = (xs.drop j).take (i + 1 - j) := by
  have hlt : i - j < (xs.drop j).length := by simp; omega
  have h1 := List.take_succ_eq_append_getElem hlt
  have h2 : (xs.drop j)[i - j]'hlt = xs[i]'hi := by
    rw [List.getElem_drop]; congr 1; omega
  rw [show i + 1 - j = (i - j) + 1 by omega, h1, h2]

private theorem inferAppLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (hext : ExtSub Γext Γc)
    {H0 ext0 head k Δ lps e data nargs fE aE hdE args ptrs hd' args'}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hEnsurePi : TcEnsurePiHypH env lkenv tc invH den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext0 head Δ lps k ⋆ F0) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m')
    (hnone : nargs ≠ 0#64 → ext0 data = none)
    (hsp : .app fE aE = lkApps hdE args) (hnargs : nargs.toNat = args.length)
    (hna : ∀ f a, hdE ≠ .app f a)
    (hargsBvr : ∀ a ∈ args, a.structLooseBVarRange = 0)
    (hrelT : ListRel (TrExprS env lkenv lps Δ) args args')
    (htrHd : TrExprS env lkenv lps Δ hdE hd')
    (hpeel : ∀ (idx : Nat) (hidx : idx < args'.length), ∃ Ak Bk,
      env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (args'.take idx)) (.forallE Ak Bk) ∧
      env.HasType lps.length Δ.toVCtx args'[idx] Ak) :
    ∀ (n : Nat) (H : LkHeapMap) (i j fType : BitVec 64) (fTypeE : LkExpr) (Ti : VExpr)
      (ui : VLevel) (m : Mem 64),
      nargs.toNat - i.toNat < n → j.toNat ≤ i.toNat → (hleN : i.toNat ≤ nargs.toNat) →
      LkHeapLeOn S0 H0 H →
      (invH H (allocMapAdd ext0 data nargs) head Δ lps k ⋆
        u64VecMem data nargs nargs ptrs ⋆ F0) m →
      ListRel (den.expr H) ptrs args → den.expr H fType fTypeE →
      fTypeE.structLooseBVarRange ≤ i.toNat - j.toNat →
      TrExprS env lkenv lps Δ
        (fTypeE.instantiatePure 0 ((args.drop j.toNat).take (i.toNat - j.toNat)) true) Ti →
      env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (args'.take i.toNat)) Ti →
      env.HasType lps.length Δ.toVCtx Ti (.sort ui) →
      ((hpos : i.toNat > 0) → ∃ Af Bf uAf,
        env.HasType lps.length Δ.toVCtx
          (VExpr.apps hd' (args'.take (i.toNat - 1))) (.forallE Af Bf) ∧
        env.HasType lps.length Δ.toVCtx (args'[i.toNat - 1]'(by
          have := listRel_length hrelT; rw [← this, ← hnargs]; omega)) Af ∧
        env.HasType lps.length Δ.toVCtx Af (.sort uAf) ∧
        Ti = Bf.inst (args'[i.toNat - 1]'(by
          have := listRel_length hrelT; rw [← this, ← hnargs]; omega)) 0) →
      leanTcInferAppLoop Γc rt tc e data nargs Q n i j fType m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i j fType fTypeE Ti ui m hlt hji hle hle0 hm hrelP hdFt hbvrFt htrTi happT hTiU hlast
    dsimp only [leanTcInferAppLoop]
    have hClean : ∀ H' ft res m', LkHeapLeOn S0 H0 H' → LiveAnyIn H' ft →
        (invH H' (allocMapAdd ext0 data nargs) head Δ lps k ⋆
          u64VecMem data nargs nargs ptrs ⋆ F0) m' →
        (∀ H'', LkHeapLeOn (withRoots H' S0 (if res.1 then [res.2.1] else [])) H' H'' →
          res.1 = true → TcInferPostClosed env lkenv lps (den.expr H'') Δ (.app fE aE) res.2.1) →
        cDec Γc rt ft
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'')) m' :=
      fun H' ft ⟨ok, v, err, ⟨⟩⟩ m' hle' hftL hm' hok => by
        let R := if ok then [v] else []
        ecallI hext hl.dec_ok H' (allocMapAdd ext0 data nargs) head Δ lps k ft m'
          (withRoots H' S0 R) _ _ (withRoots_closed H' S0 R) (sep_reassoc_r hm') hftL
          fun _ H1 m1 hle1 hm1 => ?_
        ecallI hext hl.u64VecFree_ok H1 ext0 head Δ lps k data nargs nargs ptrs m1 F0 _ hnone
          (sep_reassoc_l hm1) fun m2 hm2 =>
            hQ ok v err H1 m2 (hle'.trans (leOn_of_withRoots hle1)) hm2 (hok H1 hle1)
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp (sep_reassoc_r hm)
      exact hl.invH_ctx_wf H _ head Δ lps k m1 h1
    have hH : hl.invHeap H := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp (sep_reassoc_r hm)
      exact hl.invH_heap H _ head Δ lps k m1 h1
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
      have htrArg : TrExprS env lkenv lps Δ args[i.toNat] args'[i.toNat] :=
        listRel_getElem hrelT hiLtA hiLtA'
      obtain ⟨Ai, Bi, hfAi, haAi⟩ := hpeel i.toNat hiLtA'
      ecallI hext hl.tag_ok H (allocMapAdd ext0 data nargs) head Δ lps k fType fTypeE m _ _
        (sep_reassoc_r hm) hdFt fun tag m1 hm1 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases ht7 : tag = 7#32
      · rw [ite_eq_left ht7]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 ht7
        rw [instP_forallE] at htrTi
        cases htrTi with | @forallE _ _ _ _ _ At Bt _ htrBody =>
        obtain ⟨_, hdeqA⟩ := hmC.pi_dom_eq hwf ⟨H, hH, hdFt⟩ happT hfAi
        have haAt : env.HasType lps.length Δ.toVCtx args'[i.toNat] At :=
          VEnv.HasType.defeq hdeqA.symm haAi
        obtain ⟨uAt, uBt, hAtU, hBtU⟩ := hmC.pi_inv_cod hwf ⟨H, hH, hdFt⟩ hTiU
        have hNextU : env.HasType lps.length Δ.toVCtx (Bt.inst args'[i.toNat] 0) (.sort uBt) := by
          have hb := VEnv.IsDefEq.beta hAtU hBtU haAt
          simpa [VEnv.HasType, VExpr.inst] using hb.symm.trans hb
        have htrNext : TrExprS env lkenv lps Δ
            (bodyE.instantiatePure 0 ((args.drop j.toNat).take ((i + 1#64).toNat - j.toNat)) true)
            (Bt.inst args'[i.toNat] 0) := by
          have h1 := trExprS_instantiate1_lam hmC.closed htrBody htrArg haAt
          rw [lkExpr_instantiatePure_rev_snoc, drop_take_snoc args hji hiLtA, ← hi1Nat] at h1
          exact h1
        have happNext : env.HasType lps.length Δ.toVCtx
            (VExpr.apps hd' (args'.take (i + 1#64).toNat)) (Bt.inst args'[i.toNat] 0) := by
          rw [hi1Nat, htake1, vExpr_apps_snoc]; exact VEnv.HasType.app happT haAt
        have hbvrB : bodyE.structLooseBVarRange ≤ (i + 1#64).toNat - j.toNat := by
          simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hbvrFt; omega
        ecallI hext hl.ctorGet_ok H (allocMapAdd ext0 data nargs) head Δ lps k fType
          (.forallE nm domE bodyE bi) 2#32 m1 _ _ hm1 hdFt
          fun bP m2 hm2 _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        have hdB : den.expr H bP bodyE := hbP rfl nm domE bodyE bi rfl
        ecallI hext hl.inc_ok H (allocMapAdd ext0 data nargs) head Δ lps k bP m2 _ _ hm2
          (hl.denExpr_liveAny hdB) fun H3 m3 hle3 hm3 => ?_
        have hdFt3 := hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial hdFt
        have hdB3 := hl.denExpr_mono_on hle3.to_on (heapClosed_true H) trivial hdB
        have hrelP3 := listRel_denExpr_mono_on hl hle3.to_on (heapClosed_true H)
          (fun _ _ => trivial) hrelP
        ecallI hext hl.dec_ok H3 (allocMapAdd ext0 data nargs) head Δ lps k fType m3
          (withRoots H3 S0 (bP :: ptrs)) _ _ (withRoots_closed H3 S0 _) hm3
          (hl.denExpr_liveAny hdFt3) fun _ H4 m4 hle4 hm4 => ?_
        have hdB4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 _)
          (withRoots_mem List.mem_cons_self) hdB3
        have hrelP4 := listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 _)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelP3
        exact ih H4 (i + 1#64) j bP bodyE (Bt.inst args'[i.toNat] 0) uBt m4
          (by omega) (by omega) (by omega)
          ((hle0.trans hle3.to_on).trans (leOn_of_withRoots hle4)) (sep_reassoc_l hm4) hrelP4
          hdB4 hbvrB htrNext happNext hNextU fun _ =>
            ⟨At, Bt, uAt, by simpa [hi1Nat] using happT, by simpa [hi1Nat] using haAt, hAtU,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
      · rw [ite_eq_right ht7]
        have hijSub : (i - j).toNat = i.toNat - j.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hji)
        ecallI hext hl.instRev_ok H (allocMapAdd ext0 data nargs) head Δ lps k fType fTypeE
          data nargs nargs ptrs args j (i - j) m1 F0 _ (sep_reassoc_l hm1) hdFt hrelP (by omega)
          fun instRaw H2 m2 hle2 hm2 hinst => ?_
        have hle02 : LkHeapLeOn S0 H0 H2 := hle0.trans hle2.to_on
        have hdFt2 := hl.denExpr_mono_on hle2.to_on (heapClosed_true H) trivial hdFt
        have hrelP2 := listRel_denExpr_mono_on hl hle2.to_on (heapClosed_true H)
          (fun _ _ => trivial) hrelP
        refine framedAdoptExpr hl hext (S := withRoots H2 S0 [fType]) (withRoots_closed H2 S0 _)
          (sep_reassoc_r hm2) (fun ec H3 m3 hle3 hm3 =>
            hClean H3 fType (false, 0#64, ec, ()) m3 (hle02.trans (leOn_of_withRoots hle3))
              (hl.denExpr_liveAny (hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 _)
                (withRoots_mem List.mem_cons_self) hdFt2))
              (sep_reassoc_l hm3) fun _ _ hc => by cases hc) fun hinst0 => ?_
        have hdInst2 : den.expr H2 instRaw (fTypeE.instantiatePure 0
            ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
          simpa [hijSub] using hinst hinst0
        have hinstBvr : (fTypeE.instantiatePure 0
            ((args.drop j.toNat).take (i.toNat - j.toNat)) true).structLooseBVarRange = 0 := by
          refine Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (off := 0) ?_ ?_)
          · intro a ha; exact hargsBvr a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
          · simp only [Nat.zero_add, List.length_take, List.length_drop]; omega
        ecallI hext hl.dec_ok H2 (allocMapAdd ext0 data nargs) head Δ lps k fType m2
          (withRoots H2 S0 (instRaw :: ptrs)) _ _ (withRoots_closed H2 S0 _) (sep_reassoc_r hm2)
          (hl.denExpr_liveAny hdFt2) fun _ H3 m3 hle3 hm3 => ?_
        have hle03 : LkHeapLeOn S0 H0 H3 := hle02.trans (leOn_of_withRoots hle3)
        have hdInst3 := hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 _)
          (withRoots_mem List.mem_cons_self) hdInst2
        have hrelP3 := listRel_denExpr_mono_on hl hle3 (withRoots_closed H2 S0 _)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelP2
        refine framedEnsurePi hl hext hEnsurePi (S := withRoots H3 S0 (instRaw :: ptrs))
          (withRoots_closed H3 S0 _) hm3 ⟨_, hdInst3, hinstBvr, htrTi⟩ hTiU
          (fun ec H4 m4 hle4 hm4 =>
            hClean H4 instRaw (false, 0#64, ec, ()) m4 (hle03.trans (leOn_of_withRoots hle4))
              (hl.denExpr_liveAny (hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 _)
                (withRoots_mem List.mem_cons_self) hdInst3))
              (sep_reassoc_l hm4) fun _ _ hc => by cases hc)
          (fun pi nm domE bodyE bi Ap Bp H4 m4 hle4 hm4 hdpi hbvrPi htrPi hdeq => ?_)
        have hle04 : LkHeapLeOn S0 H0 H4 := hle03.trans (leOn_of_withRoots hle4)
        have hdInst4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 _)
          (withRoots_mem List.mem_cons_self) hdInst3
        have hrelP4 := listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 _)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelP3
        have hH4 : hl.invHeap H4 := by
          obtain ⟨m4a, _, _, _, h4a, _⟩ := sep_iff.mp hm4
          exact hl.invH_heap H4 _ head Δ lps k m4a h4a
        have happPi : env.HasType lps.length Δ.toVCtx (VExpr.apps hd' (args'.take i.toNat))
            (.forallE Ap Bp) := VEnv.HasType.defeq hdeq happT
        obtain ⟨_, hdeqA⟩ := hmC.pi_dom_eq hwf ⟨H4, hH4, hdpi⟩ happPi hfAi
        have haAp : env.HasType lps.length Δ.toVCtx args'[i.toNat] Ap :=
          VEnv.HasType.defeq hdeqA.symm haAi
        obtain ⟨uAp, uBp, hApU, hBpU⟩ := hmC.pi_inv_cod hwf ⟨H4, hH4, hdpi⟩ (hdeq.symm.trans hdeq)
        have hNextU : env.HasType lps.length Δ.toVCtx (Bp.inst args'[i.toNat] 0) (.sort uBp) := by
          have hb := VEnv.IsDefEq.beta hApU hBpU haAp
          simpa [VEnv.HasType, VExpr.inst] using hb.symm.trans hb
        cases htrPi with | forallE _ htrBody =>
        have htrNext : TrExprS env lkenv lps Δ
            (bodyE.instantiatePure 0 ((args.drop i.toNat).take ((i + 1#64).toNat - i.toNat)) true)
            (Bp.inst args'[i.toNat] 0) := by
          have h1 := trExprS_instantiate1_lam hmC.closed htrBody htrArg haAp
          have htakeS :
              (args.drop i.toNat).take ((i + 1#64).toNat - i.toNat) = [args[i.toNat]] := by
            rw [hi1Nat, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons hiLtA]; rfl
          rw [htakeS, lkExpr_instantiatePure_singleton_rev]; exact h1
        have happNext : env.HasType lps.length Δ.toVCtx
            (VExpr.apps hd' (args'.take (i + 1#64).toNat)) (Bp.inst args'[i.toNat] 0) := by
          rw [hi1Nat, htake1, vExpr_apps_snoc]; exact VEnv.HasType.app happPi haAp
        have hbvrB : bodyE.structLooseBVarRange ≤ (i + 1#64).toNat - i.toNat := by
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hbvrPi; omega
        ecallI hext hl.dec_ok H4 (allocMapAdd ext0 data nargs) head Δ lps k instRaw m4
          (withRoots H4 S0 (pi :: ptrs)) _ _ (withRoots_closed H4 S0 _) hm4
          (hl.denExpr_liveAny hdInst4) fun _ H5 m5 hle5 hm5 => ?_
        have hdpi5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 _)
          (withRoots_mem List.mem_cons_self) hdpi
        have hrelP5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 _)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelP4
        ecallI hext hl.ctorGet_ok H5 (allocMapAdd ext0 data nargs) head Δ lps k pi
          (.forallE nm domE bodyE bi) 2#32 m5 _ _ hm5 hdpi5
          fun bP m6 hm6 _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        have hdB5 : den.expr H5 bP bodyE := hbP rfl nm domE bodyE bi rfl
        ecallI hext hl.inc_ok H5 (allocMapAdd ext0 data nargs) head Δ lps k bP m6 _ _ hm6
          (hl.denExpr_liveAny hdB5) fun H7 m7 hle7 hm7 => ?_
        have hdpi7 := hl.denExpr_mono_on hle7.to_on (heapClosed_true H5) trivial hdpi5
        have hdB7 := hl.denExpr_mono_on hle7.to_on (heapClosed_true H5) trivial hdB5
        have hrelP7 := listRel_denExpr_mono_on hl hle7.to_on (heapClosed_true H5)
          (fun _ _ => trivial) hrelP5
        ecallI hext hl.dec_ok H7 (allocMapAdd ext0 data nargs) head Δ lps k pi m7
          (withRoots H7 S0 (bP :: ptrs)) _ _ (withRoots_closed H7 S0 _) hm7
          (hl.denExpr_liveAny hdpi7) fun _ H8 m8 hle8 hm8 => ?_
        have hdB8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
          (withRoots_mem List.mem_cons_self) hdB7
        have hrelP8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 _)
          (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelP7
        exact ih H8 (i + 1#64) i bP bodyE (Bp.inst args'[i.toNat] 0) uBp m8
          (by omega) (by omega) (by omega)
          (((hle04.trans (leOn_of_withRoots hle5)).trans hle7.to_on).trans (leOn_of_withRoots hle8))
          (sep_reassoc_l hm8) hrelP8 hdB8 hbvrB htrNext happNext hNextU fun _ =>
            ⟨Ap, Bp, uAp, by simpa [hi1Nat] using happPi, by simpa [hi1Nat] using haAp, hApU,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
    · rw [ite_eq_right hltN]
      have hiEq : i.toNat = nargs.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltN))
        omega
      have hnjSub : (nargs - j).toNat = nargs.toNat - j.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      ecallI hext hl.instRev_ok H (allocMapAdd ext0 data nargs) head Δ lps k fType fTypeE data
        nargs nargs ptrs args j (nargs - j) m F0 _ hm hdFt hrelP (by omega)
        fun resRaw H1 m1 hle1 hm1 hres => ?_
      have hle01 : LkHeapLeOn S0 H0 H1 := hle0.trans hle1.to_on
      have hdFt1 := hl.denExpr_mono_on hle1.to_on (heapClosed_true H) trivial hdFt
      refine framedAdoptExpr hl hext (S := withRoots H1 S0 [fType]) (withRoots_closed H1 S0 _)
        (sep_reassoc_r hm1) (fun ec H2 m2 hle2 hm2 =>
          hClean H2 fType (false, 0#64, ec, ()) m2 (hle01.trans (leOn_of_withRoots hle2))
            (hl.denExpr_liveAny (hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _)
              (withRoots_mem List.mem_cons_self) hdFt1))
            (sep_reassoc_l hm2) fun _ _ hc => by cases hc) fun hres0 => ?_
      have hdRes1 : den.expr H1 resRaw (fTypeE.instantiatePure 0
          ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
        simpa [hiEq, hnjSub] using hres hres0
      have hresBvr : (fTypeE.instantiatePure 0
          ((args.drop j.toNat).take (i.toNat - j.toNat)) true).structLooseBVarRange = 0 := by
        refine Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (off := 0) ?_ ?_)
        · intro a ha; exact hargsBvr a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
        · simp only [Nat.zero_add, List.length_take, List.length_drop]; omega
      have hneA : args ≠ [] := fun h => by
        subst h; rw [lkApps_nil] at hsp; exact hna fE aE hsp.symm
      have hneA' : args' ≠ [] := fun h =>
        hneA (List.eq_nil_of_length_eq_zero (by rw [hlenT, h]; rfl))
      obtain ⟨aInit, aLast, hspA⟩ := list_eq_snoc_of_ne_nil args hneA
      obtain ⟨aInit', aLast', hspA'⟩ := list_eq_snoc_of_ne_nil args' hneA'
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
      have htrF : TrExprS env lkenv lps Δ fE (VExpr.apps hd' aInit') := by
        rw [hfEq]; refine trExprS_lkApps_iff.mpr ⟨hd', aInit', htrHd, ?_, rfl⟩
        have h1 := listRel_take hrelT aInit.length
        have ht1 : args.take aInit.length = aInit := by rw [hspA, List.take_left]
        have ht2 : args'.take aInit.length = aInit' := by rw [hinitLen, hspA', List.take_left]
        rw [ht1, ht2] at h1; exact h1
      have htrA : TrExprS env lkenv lps Δ aE aLast' := by
        have h1 := listRel_getElem hrelT (i := aInit.length) (by simp [hspA])
          (by rw [hinitLen]; simp [hspA'])
        have h2 : args[aInit.length]'(by simp [hspA]) = aE := by rw [haEq]; simp [hspA]
        have h3 : args'[aInit.length]'(by rw [hinitLen]; simp [hspA']) = aLast' := by
          simp [hspA', hinitLen]
        rwa [h2, h3] at h1
      obtain ⟨Af, Bf, uAf, hfT, haT, huAf, hTiEq⟩ := hlast (by omega)
      rw [htakeLast] at hfT; rw [hgetLast] at haT hTiEq
      have happE : VExpr.apps hd' (args'.take i.toNat) = .app (VExpr.apps hd' aInit') aLast' := by
        have htAll : args'.take i.toNat = args' := by
          rw [hiEq, hnargs, hlenT]; exact List.take_length
        rw [htAll, hspA', vExpr_apps_snoc]
      rw [happE] at happT
      refine hClean H1 fType (true, resRaw, 0#32, ()) m1 hle01 (hl.denExpr_liveAny hdFt1) hm1
        fun H2 hle2 _ => ?_
      have hdRes2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 [resRaw])
        (withRoots_mem List.mem_cons_self) hdRes1
      exact ⟨_, .app (VExpr.apps hd' aInit') aLast', Ti, ui, hdRes2, hresBvr,
        .app htrF htrA hfT haT huAf (hTiEq ▸ htrTi), .app htrF htrA, htrTi, happT, hTiU⟩

public section

/-- **Hardened Framed Proof (`infer_app_io_realizes`)**: walks `leanTcInferAppSpec` (`io = true`),
`collectAppArgsSpec`, and `leanTcInferAppLoop` end-to-end with `MultiHeapInv` `allocMapAdd`,
`LkHeapLeOn`, scoped `app_inv`/`pi_dom_eq`/`pi_inv_cod`, and `structLooseBVarRange = 0`! -/
theorem infer_app_io_framed_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e fE aE m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (_hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e (.app fE aE))
    (hbvr : (LkExpr.app fE aE).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ true (.app fE aE))
    (hInferCore : ∀ {H0 ext0 head0 e' eE' m' Q'} {S0 : BitVec 64 → Prop} {F' : Mem 64 → Prop},
      HeapClosed H0 S0 → (invH H0 ext0 head0 Δ lps k ⋆ F') m' → den.expr H0 e' eE' →
      eE'.structLooseBVarRange = 0 → TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err H' m'', LkHeapLeOn S0 H0 H' → (invH H' ext0 head0 Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ eE' r) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False))
    (hEnsurePi : TcEnsurePiHypH env lkenv tc invH den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferAppSpec]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine framedCollectAppArgs hl hext hm hde (fun m1 hm1 => ?_)
    (fun data nargs hd ptrs hdE args m1 hnone hm1 hsp hnargs hna hdHd hrelP => ?_)
  · simp only [↓reduceIte]
    refine framedFail hl hext (S := withRoots H S []) (withRoots_closed H S []) (sep_reassoc_r hm1)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hle2 hm2 => ?_
    ecallI hext hl.u64VecFree_ok H2 ext head Δ lps k 0#64 0#64 0#64 [] m2 F _
      (fun h => (h rfl).elim) (sep_reassoc_l hm2) fun m3 hm3 =>
        hQ false 0#64 ec H2 m3 (leOn_of_withRoots hle2) hm3 fun hc => by cases hc
  · by_cases hhd0 : hd = 0#64
    · rw [ite_eq_left hhd0]
      refine framedFail hl hext (S := withRoots H S []) (withRoots_closed H S [])
        (sep_reassoc_r hm1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H2 m2 hle2 hm2 => ?_
      ecallI hext hl.u64VecFree_ok H2 ext head Δ lps k data nargs nargs ptrs m2 F _ hnone
        (sep_reassoc_l hm2) fun m3 hm3 =>
          hQ false 0#64 ec H2 m3 (leOn_of_withRoots hle2) hm3 fun hc => by cases hc
    · rw [ite_eq_right hhd0]
      obtain ⟨e', T, htrE, heT⟩ := hpre rfl
      rw [hsp] at htrE hbvr
      have ⟨hhdBvr, hargsBvr⟩ := lkApps_bvr_zero.mp hbvr
      obtain ⟨hd', args', htrHd, hrelT, he'Eq⟩ := trExprS_lkApps_iff.mp htrE
      rw [he'Eq] at heT
      have hwf : env.CtxWF lps.length Δ.toVCtx := by
        obtain ⟨m1a, _, _, _, h1a, _⟩ := sep_iff.mp (sep_reassoc_r hm1)
        exact hl.invH_ctx_wf H _ head Δ lps k m1a h1a
      have hH : hl.invHeap H := by
        obtain ⟨m1a, _, _, _, h1a, _⟩ := sep_iff.mp (sep_reassoc_r hm1)
        exact hl.invH_heap H _ head Δ lps k m1a h1a
      obtain ⟨⟨Thd, hhdT⟩, hpeel⟩ :=
        vExpr_apps_hasType_peel hl hmC hH hwf htrHd args args' ⟨e, hsp ▸ hde⟩ hrelT heT
      let R1 := hd :: ptrs
      refine cCall_intro (hInferCore (S0 := withRoots H S R1) (withRoots_closed H S R1)
        (sep_reassoc_r hm1) hdHd hhdBvr (fun _ => ⟨hd', Thd, htrHd, hhdT⟩)
        fun okF fType errF H2 m2 hle2 hm2 hfType => ?_)
      have hle02 : LkHeapLeOn S H H2 := leOn_of_withRoots hle2
      have hdHd2 := hl.denExpr_mono_on hle2 (withRoots_closed H S R1)
        (withRoots_mem List.mem_cons_self) hdHd
      have hrelP2 := listRel_denExpr_mono_on hl hle2 (withRoots_closed H S R1)
        (fun _ hp => withRoots_mem (List.mem_cons_of_mem _ hp)) hrelP
      dsimp only
      by_cases hok : okF = false
      · rw [ite_eq_left hok]
        ecallI hext hl.u64VecFree_ok H2 ext head Δ lps k data nargs nargs ptrs m2 F _ hnone
          (sep_reassoc_l hm2) fun m3 hm3 =>
            hQ false 0#64 errF H2 m3 hle02 hm3 fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨ftE, hdChk, T0, u0, hdFt, hftBvr, _, htrHdChk, htrT0, hhdChkT0, hT0U⟩ :=
          hfType (bool_ne_false hok)
        have hH2 : hl.invHeap H2 := by
          obtain ⟨m2a, _, _, _, h2a, _⟩ := sep_iff.mp hm2
          exact hl.invH_heap H2 _ head Δ lps k m2a h2a
        have hdeqHd := hmC.tr_defeq hwf ⟨H2, hH2, hdHd2⟩ htrHdChk htrHd hhdChkT0
        have hhd'T0 : env.HasType lps.length Δ.toVCtx hd' T0 := hdeqHd.symm.trans hdeqHd
        exact ⟨nargs.toNat + 1,
          inferAppLoop_framed hl hmC hext (H0 := H) (S0 := S) hEnsurePi hQ hnone hsp hnargs hna
            hargsBvr hrelT htrHd hpeel (nargs.toNat + 1) H2 0#64 0#64 fType ftE T0 u0 m2
            (by simp) (Nat.le_refl _) (Nat.zero_le _) hle02 (sep_reassoc_l hm2) hrelP2 hdFt
            (by omega) (by simpa [lkExpr_instantiatePure_nil] using htrT0)
            (by simpa [VExpr.apps] using hhd'T0) hT0U fun h0 => by cases h0⟩

end

/-! ## 4. `infer_proj` (`leanTcInferProjSpec` + `ParamsLoop` + `FieldsLoop`) -/

private theorem isRecProjApp_hasType {env U Γ I ls params idxs e' isRec nfields curIdx s projE dom}
    (h : IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE dom) :
    env.HasType U Γ projE dom := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; exact hT

private theorem heapReach_mono {H : LkHeapMap} {R1 R2 : BitVec 64 → Prop}
    (hsub : ∀ p, R1 p → R2 p) {p : BitVec 64} (hr : HeapReach H R1 p) : HeapReach H R2 p := by
  induction hr with
  | root h => exact .root (hsub _ h)
  | step _ he ih => exact .step ih he

private theorem heapReach_mono_on {H1 H2 : LkHeapMap} {R : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H1 R) H1 H2) {p : BitVec 64} (hr : HeapReach H1 R p) :
    HeapReach H2 R p := by
  induction hr with
  | root h => exact .root h
  | step hr0 he ih =>
    refine .step ih ?_
    rcases he with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
    · exact Or.inl ⟨tag, objs, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hr0 hc, hmem⟩
    · exact Or.inr ⟨elems, lkArrayPtrs_monoOn hle.to_lkHeapMonoOn hr0 ha, hmem⟩

private theorem leOn_reach_of_withRoots {H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {v : BitVec 64}
    (h : LkHeapLeOn (withRoots H1 S [v]) H1 H2) :
    LkHeapLeOn (HeapReach H1 (fun p => p = v)) H1 H2 :=
  h.anti fun _ hp => heapReach_mono (fun _ heq => Or.inr (by simp [heq])) hp

private theorem leOn_reach_trans {H1 H2 H3 : LkHeapMap} {S1 S2 : BitVec 64 → Prop} {v : BitVec 64}
    (h1 : LkHeapLeOn (withRoots H1 S1 [v]) H1 H2)
    (h2 : LkHeapLeOn (withRoots H2 S2 [v]) H2 H3) :
    LkHeapLeOn (HeapReach H1 (fun p => p = v)) H1 H3 := by
  have hsub1 := leOn_reach_of_withRoots h1
  intro p o hp ho
  obtain ⟨o2, h2o, hp2, ht2, ho2, hc2⟩ := hsub1 p o hp ho
  have hp2r : withRoots H2 S2 [v] p :=
    heapReach_mono (fun _ heq => Or.inr (by simp [heq])) (heapReach_mono_on hsub1 hp)
  obtain ⟨o3, h3o, hp3, ht3, ho3, hc3⟩ := h2 p o2 hp2r h2o
  exact ⟨o3, h3o, hp3.trans hp2, ht3.trans ht2, ho3.trans ho2, hc3.trans hc2⟩

private theorem inferProjFieldsLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) (hext : ExtSub Γext Γc)
    {H0 ext head k Δ lps e sname pe idx sn peE iv cNm cv cci ls' params' pe' eTy uTy rFields}
    {S0 : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hWhnf : TcWhnfHypH env lkenv tc invH den Γc k Δ lps)
    (hClean : ∀ H' r res m', LkHeapLeOn S0 H0 H' → LiveAnyIn H' r →
      (invH H' ext head Δ lps k ⋆ F) m' →
      (∀ H'', LkHeapLeOn (HeapReach H' (fun p => p = res.2.1)) H' H'' →
        res.1 = true →
        TcInferPostClosed env lkenv lps (den.expr H'') Δ (.proj sn idx.toNat peE) res.2.1) →
      cleanR r res m')
    (hidxLt : idx.toNat < 2 ^ 63) (hpeBvr : peE.structLooseBVarRange = 0)
    (htrPe : TrExprS env lkenv lps Δ peE pe') (hpeT : env.HasType lps.length Δ.toVCtx pe' eTy)
    (hfindI : lkenv.find? sn = some (.inductInfo iv)) (hprojs : iv.hasProjections = true)
    (hctors : iv.ctors = [cNm]) (hidx0 : iv.numIndices = 0)
    (hfindC : lkenv.find? cNm = some (.ctorInfo cv)) (hcvInd : cv.induct = sn)
    (hcvNp : cv.numParams = iv.numParams) (hcci : env.constants (lkNameToVName cNm) = some cci)
    (hlsLen : ls'.length = cci.uvars) (hlsWf : ∀ l ∈ ls', l.WF lps.length)
    (hpLen : params'.length = iv.numParams)
    (heTyEq : env.IsDefEq lps.length Δ.toVCtx eTy
      (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy))
    (hpeel : TrProjPeelParams env lps.length Δ.toVCtx (cci.type.instL ls') params' rFields) :
    ∀ (n : Nat) (H : LkHeapMap) (i r : BitVec 64) (r' : VExpr) (uR : VLevel) (m : Mem 64),
      idx.toNat - i.toNat < n → i.toNat ≤ idx.toNat → LkHeapLeOn S0 H0 H →
      (invH H ext head Δ lps k ⋆ F) m →
      den.expr H e (.proj sn idx.toNat peE) → den.name H sname sn → den.expr H pe peE →
      denVOfClosed env lkenv lps (den.expr H) Δ r r' →
      env.HasType lps.length Δ.toVCtx r' (.sort uR) →
      TrProjFieldPrefix env lps.length Δ.toVCtx (lkNameToVName sn) ls' params' pe' iv.isRec
        cv.numFields uTy.IsZero rFields i.toNat r' →
      leanTcInferProjFieldsLoop Γc rt tc e sname pe idx cleanR n i r m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i r r' uR m hlt hle hle0 hm hde hdSn hdPe hdr hrU hpref
    dsimp only [leanTcInferProjFieldsLoop]
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact hl.invH_ctx_wf H _ head Δ lps k m1 h1
    have hrLive : LiveAnyIn H r := let ⟨_, hd, _, _⟩ := hdr; hl.denExpr_liveAny hd
    let R0 := e :: sname :: pe :: [r]
    by_cases hltI : i.ult idx = true
    · rw [ite_eq_left hltI]
      have hiLt : i.toNat < idx.toNat := BitVec.ult_iff_toNat_lt.mp hltI
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      refine framedWhnf hl hext hWhnf (S := withRoots H S0 R0) (withRoots_closed H S0 R0) hm
        hdr hrU
        (fun ec H1 m1 hle1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) m1 (hle0.trans (leOn_of_withRoots hle1))
            (liveAnyIn_mono_on hle1 (withRoots_mem (by simp [R0])) hrLive) hm1
            fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hle1 hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hle01 : LkHeapLeOn S0 H0 H1 := hle0.trans (leOn_of_withRoots hle1)
      have hde1 := hl.denExpr_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hde
      have hdSn1 := hl.denName_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hdSn
      have hdPe1 := hl.denExpr_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hdPe
      have hrLive1 := liveAnyIn_mono_on hle1 (withRoots_mem (by simp [R0])) hrLive
      let R1 := e :: sname :: pe :: [wr]
      ecallI hext hl.dec_ok H1 ext head Δ lps k r m1 (withRoots H1 S0 R1) F _
        (withRoots_closed H1 S0 R1) hm1 hrLive1 fun _ H2 m2 hle2 hm2 => ?_
      have hle02 : LkHeapLeOn S0 H0 H2 := hle01.trans (leOn_of_withRoots hle2)
      have hde2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hde1
      have hdSn2 := hl.denName_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdSn1
      have hdPe2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdPe1
      have hdWr2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdWr
      ecallI hext hl.tag_ok H2 ext head Δ lps k wr wrE m2 F _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext (S := withRoots H2 S0 [wr]) (withRoots_closed H2 S0 _) hm3
          (Or.inr (hl.denExpr_liveAny hde2)) (Or.inl rfl) (Or.inr (hl.denName_liveAny hdSn2))
          fun ec H4 m4 hle4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) m4 (hle02.trans (leOn_of_withRoots hle4))
              (hl.denExpr_liveAny (hl.denExpr_mono_on hle4 (withRoots_closed H2 S0 _)
                (withRoots_mem List.mem_cons_self) hdWr2)) hm4 fun _ _ hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt)
        cases htrWr with | @forallE _ _ _ _ _ dom' body' _ htrBody =>
        have hH2 : hl.invHeap H2 := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp hm3
          exact hl.invH_heap H2 ext head Δ lps k m3a h3a
        obtain ⟨hcurLt, s, projE, hdomS, hguard, hrec⟩ :=
          heP.hasProj_field_rec hwf hfindI hprojs hctors hfindC hcci hlsLen hlsWf hpLen
            hpeT heTyEq hpeel hpref hdeq
        have hprojT : env.HasType lps.length Δ.toVCtx projE dom' := isRecProjApp_hasType hrec
        have htrProjCur : TrProj env lkenv lps.length Δ.toVCtx sn i.toNat pe' eTy projE dom' :=
          ⟨iv, cNm, cv, cci, ls', params', [], uTy, rFields, hfindI, hctors, hfindC, hcvInd,
            hcvNp, hcurLt, hcci, hlsLen, hlsWf, hpLen, by simp [hidx0], by simpa using heTyEq,
            hpeel, by simpa using trProjFieldPrefix_to_fields hpref (.done hdeq hdomS hguard hrec)⟩
        have htrPE : TrExprS env lkenv lps Δ (.proj sn i.toNat peE) projE :=
          .proj htrPe hpeT htrProjCur
        obtain ⟨uD, uB, hdomU, hbodyU⟩ :=
          hmC.pi_inv_cod hwf ⟨H2, hH2, hdWr2⟩ (hdeq.symm.trans hdeq)
        have hinstU : env.HasType lps.length Δ.toVCtx (body'.inst projE 0) (.sort uB) := by
          have hb := VEnv.IsDefEq.beta hdomU hbodyU hprojT
          simpa [VEnv.HasType, VExpr.inst] using hb.symm.trans hb
        have hstep : ∃ nextV,
            (∀ (eNext : LkExpr), TrExprS env lkenv lps Δ eNext (body'.inst projE 0) →
              TrExprS env lkenv lps Δ eNext nextV) ∧
            env.HasType lps.length Δ.toVCtx nextV (.sort uB) ∧
            TrProjFieldPrefix env lps.length Δ.toVCtx (lkNameToVName sn) ls' params' pe' iv.isRec
              cv.numFields uTy.IsZero rFields (i.toNat + 1) nextV := by
          cases hb : body'.hasBVar 0
          · have heqI : body'.inst projE 0 = body'.inst (.sort .zero) 0 :=
              vExpr_inst_of_hasBVar_false projE (.sort .zero) hb
            exact ⟨body'.inst (.sort .zero) 0, fun _ h => heqI ▸ h, heqI ▸ hinstU,
              .stepNonDep hpref hdeq hb⟩
          · exact ⟨body'.inst projE 0, fun _ h => h, hinstU,
              .stepDep hpref hdeq hb hdomS hguard hrec⟩
        obtain ⟨nextV, hcast, hnextU, hpref'⟩ := hstep
        have hbvrB : bodyE.structLooseBVarRange ≤ 1 := by
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hwrBvr; omega
        ecallI hext hl.ctorGet_ok H2 ext head Δ lps k wr (.forallE nm domE bodyE bi) 2#32 m3 F _
          hm3 hdWr2 fun bodyP m4 hm4 _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        have hdBody2 : den.expr H2 bodyP bodyE := hbp rfl nm domE bodyE bi rfl
        ecallI hext hl.hasLooseBvars_ok H2 ext head Δ lps k bodyP bodyE m4 F _ hm4 hdBody2
          fun hlb m5 hm5 hlb0 => ?_
        dsimp only
        by_cases hne0 : hlb ≠ 0#32
        · rw [ite_eq_left hne0]
          ecallI hext hl.inc_ok H2 ext head Δ lps k sname m5 F _ hm5 (hl.denName_liveAny hdSn2)
            fun H6 m6 hle6 hm6 => ?_
          have hde6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hde2
          have hdSn6 := hl.denName_mono_on hle6.to_on (heapClosed_true H2) trivial hdSn2
          have hdPe6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hdPe2
          have hdWr6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hdWr2
          have hdBody6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hdBody2
          ecallI hext hl.box_ok H6 ext head Δ lps k i m6 F _ hm6 (by omega)
            fun biP m7 hm7 hbi => ?_
          ecallI hext hl.inc_ok H6 ext head Δ lps k pe m7 F _ hm7 (hl.denExpr_liveAny hdPe6)
            fun H8 m8 hle8 hm8 => ?_
          have hle28 : H2 ⊆_heap H8 := hle6.trans hle8
          have hde8 := hl.denExpr_mono_on hle28.to_on (heapClosed_true H2) trivial hde2
          have hdSn8 := hl.denName_mono_on hle28.to_on (heapClosed_true H2) trivial hdSn2
          have hdPe8 := hl.denExpr_mono_on hle28.to_on (heapClosed_true H2) trivial hdPe2
          have hdWr8 := hl.denExpr_mono_on hle28.to_on (heapClosed_true H2) trivial hdWr2
          have hdBody8 := hl.denExpr_mono_on hle28.to_on (heapClosed_true H2) trivial hdBody2
          have hbi8 := hl.denNat_mono_on (S := fun _ => True) hle8.to_on trivial hbi
          ecallI hext hl.mkProj_ok H8 ext head Δ lps k sname biP pe sn i.toNat peE m8 F _ hm8
            hdSn8 hbi8 hdPe8 fun prRaw H9 m9 hle9 hm9 hpr => ?_
          have hle29 : H2 ⊆_heap H9 := hle28.trans hle9
          have hde9 := hl.denExpr_mono_on hle29.to_on (heapClosed_true H2) trivial hde2
          have hdSn9 := hl.denName_mono_on hle29.to_on (heapClosed_true H2) trivial hdSn2
          have hdPe9 := hl.denExpr_mono_on hle29.to_on (heapClosed_true H2) trivial hdPe2
          have hdWr9 := hl.denExpr_mono_on hle29.to_on (heapClosed_true H2) trivial hdWr2
          have hdBody9 := hl.denExpr_mono_on hle29.to_on (heapClosed_true H2) trivial hdBody2
          refine framedAdoptExpr hl hext (S := withRoots H9 S0 [wr]) (withRoots_closed H9 S0 _)
            hm9 (fun ec H10 m10 hle10 hm10 =>
              hClean H10 wr (false, 0#64, ec, ()) m10
                ((hle02.trans hle29.to_on).trans (leOn_of_withRoots hle10))
                (hl.denExpr_liveAny (hl.denExpr_mono_on hle10 (withRoots_closed H9 S0 _)
                  (withRoots_mem List.mem_cons_self) hdWr9)) hm10 fun _ _ hc => by cases hc)
            fun hpr0 => ?_
          have hdPr9 := hpr hpr0
          ecallI hext hl.inst1_ok H9 ext head Δ lps k bodyP prRaw bodyE (.proj sn i.toNat peE) m9
            F _ hm9 hdBody9 hdPr9 fun nxtRaw H10 m10 hle10 hm10 hnxt => ?_
          have hle210 : H2 ⊆_heap H10 := hle29.trans hle10
          have hde10 := hl.denExpr_mono_on hle210.to_on (heapClosed_true H2) trivial hde2
          have hdSn10 := hl.denName_mono_on hle210.to_on (heapClosed_true H2) trivial hdSn2
          have hdPe10 := hl.denExpr_mono_on hle210.to_on (heapClosed_true H2) trivial hdPe2
          have hdWr10 := hl.denExpr_mono_on hle210.to_on (heapClosed_true H2) trivial hdWr2
          have hdPr10 := hl.denExpr_mono_on hle10.to_on (heapClosed_true H9) trivial hdPr9
          refine framedAdoptExpr hl hext (S := withRoots H10 S0 [prRaw, wr])
            (withRoots_closed H10 S0 _) hm10 (fun ec H11 m11 hle11 hm11 => by
              have hdPr11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
                (withRoots_mem List.mem_cons_self) hdPr10
              have hdWr11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
                (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdWr10
              ecallI hext hl.dec_ok H11 ext head Δ lps k prRaw m11 (withRoots H11 S0 [wr]) F _
                (withRoots_closed H11 S0 _) hm11 (hl.denExpr_liveAny hdPr11)
                fun _ H12 m12 hle12 hm12 =>
                  hClean H12 wr (false, 0#64, ec, ()) m12
                    (((hle02.trans hle210.to_on).trans (leOn_of_withRoots hle11)).trans
                      (leOn_of_withRoots hle12))
                    (hl.denExpr_liveAny (hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
                      (withRoots_mem List.mem_cons_self) hdWr11)) hm12
                    fun _ _ hc => by cases hc) fun hnxt0 => ?_
          have hdNxt10 := hnxt hnxt0
          let R2 := e :: sname :: pe :: prRaw :: [nxtRaw]
          ecallI hext hl.dec_ok H10 ext head Δ lps k wr m10 (withRoots H10 S0 R2) F _
            (withRoots_closed H10 S0 R2) hm10 (hl.denExpr_liveAny hdWr10)
            fun _ H11 m11 hle11 hm11 => ?_
          have hde11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hde10
          have hdSn11 := hl.denName_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hdSn10
          have hdPe11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hdPe10
          have hdPr11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hdPr10
          have hdNxt11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 R2)
            (withRoots_mem (by simp [R2])) hdNxt10
          let R3 := e :: sname :: pe :: [nxtRaw]
          ecallI hext hl.dec_ok H11 ext head Δ lps k prRaw m11 (withRoots H11 S0 R3) F _
            (withRoots_closed H11 S0 R3) hm11 (hl.denExpr_liveAny hdPr11)
            fun _ H12 m12 hle12 hm12 => ?_
          have hde12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R3)
            (withRoots_mem (by simp [R3])) hde11
          have hdSn12 := hl.denName_mono_on hle12 (withRoots_closed H11 S0 R3)
            (withRoots_mem (by simp [R3])) hdSn11
          have hdPe12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R3)
            (withRoots_mem (by simp [R3])) hdPe11
          have hdNxt12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 R3)
            (withRoots_mem (by simp [R3])) hdNxt11
          have hnxtBvr : (bodyE.instantiatePure 0 [.proj sn i.toNat peE] false).structLooseBVarRange
              = 0 :=
            Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [.proj sn i.toNat peE])
              (rev := false) (fun x hx => by
                rw [List.mem_singleton.mp hx]; exact hpeBvr) (off := 0) (by simpa using hbvrB))
          have htrNxt := hcast _ (trExprS_instantiate1_lam hmC.closed htrBody htrPE hprojT)
          exact ih H12 (i + 1#64) nxtRaw nextV uB m12 (by omega) (by omega)
            (((hle02.trans hle210.to_on).trans (leOn_of_withRoots hle11)).trans
              (leOn_of_withRoots hle12))
            hm12 hde12 hdSn12 hdPe12 ⟨_, hdNxt12, hnxtBvr, htrNxt⟩ hnextU (hi1 ▸ hpref')
        · rw [ite_eq_right hne0]
          have hbvr0 : bodyE.structLooseBVarRange = 0 := hlb0 (Decidable.of_not_not hne0)
          ecallI hext hl.inc_ok H2 ext head Δ lps k bodyP m5 F _ hm5 (hl.denExpr_liveAny hdBody2)
            fun H6 m6 hle6 hm6 => ?_
          have hde6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hde2
          have hdSn6 := hl.denName_mono_on hle6.to_on (heapClosed_true H2) trivial hdSn2
          have hdPe6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hdPe2
          have hdWr6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hdWr2
          have hdBody6 := hl.denExpr_mono_on hle6.to_on (heapClosed_true H2) trivial hdBody2
          let R2 := e :: sname :: pe :: [bodyP]
          ecallI hext hl.dec_ok H6 ext head Δ lps k wr m6 (withRoots H6 S0 R2) F _
            (withRoots_closed H6 S0 R2) hm6 (hl.denExpr_liveAny hdWr6)
            fun _ H7 m7 hle7 hm7 => ?_
          have hde7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
            (withRoots_mem (by simp [R2])) hde6
          have hdSn7 := hl.denName_mono_on hle7 (withRoots_closed H6 S0 R2)
            (withRoots_mem (by simp [R2])) hdSn6
          have hdPe7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
            (withRoots_mem (by simp [R2])) hdPe6
          have hdBody7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 R2)
            (withRoots_mem (by simp [R2])) hdBody6
          have htrNxt :=
            hcast _ (trExprS_noLooseBVar0_inst_eq hmC.closed hbvr0 htrBody htrPE hprojT)
          exact ih H7 (i + 1#64) bodyP nextV uB m7 (by omega) (by omega)
            ((hle02.trans hle6.to_on).trans (leOn_of_withRoots hle7))
            hm7 hde7 hdSn7 hdPe7 ⟨bodyE, hdBody7, hbvr0, htrNxt⟩ hnextU (hi1 ▸ hpref')
    · rw [ite_eq_right hltI]
      have hiEq : i.toNat = idx.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltI))
        omega
      refine framedWhnf hl hext hWhnf (S := withRoots H S0 R0) (withRoots_closed H S0 R0) hm
        hdr hrU
        (fun ec H1 m1 hle1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) m1 (hle0.trans (leOn_of_withRoots hle1))
            (liveAnyIn_mono_on hle1 (withRoots_mem (by simp [R0])) hrLive) hm1
            fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hle1 hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hle01 : LkHeapLeOn S0 H0 H1 := hle0.trans (leOn_of_withRoots hle1)
      have hde1 := hl.denExpr_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hde
      have hdSn1 := hl.denName_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hdSn
      have hrLive1 := liveAnyIn_mono_on hle1 (withRoots_mem (by simp [R0])) hrLive
      let R1 := e :: sname :: [wr]
      ecallI hext hl.dec_ok H1 ext head Δ lps k r m1 (withRoots H1 S0 R1) F _
        (withRoots_closed H1 S0 R1) hm1 hrLive1 fun _ H2 m2 hle2 hm2 => ?_
      have hle02 : LkHeapLeOn S0 H0 H2 := hle01.trans (leOn_of_withRoots hle2)
      have hde2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hde1
      have hdSn2 := hl.denName_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdSn1
      have hdWr2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdWr
      ecallI hext hl.tag_ok H2 ext head Δ lps k wr wrE m2 F _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext (S := withRoots H2 S0 [wr]) (withRoots_closed H2 S0 _) hm3
          (Or.inr (hl.denExpr_liveAny hde2)) (Or.inl rfl) (Or.inr (hl.denName_liveAny hdSn2))
          fun ec H4 m4 hle4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) m4 (hle02.trans (leOn_of_withRoots hle4))
              (hl.denExpr_liveAny (hl.denExpr_mono_on hle4 (withRoots_closed H2 S0 _)
                (withRoots_mem List.mem_cons_self) hdWr2)) hm4 fun _ _ hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt)
        cases htrWr with | @forallE _ _ _ _ _ dom' body' htrDom _ =>
        have hdomBvr : domE.structLooseBVarRange = 0 := by
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hwrBvr; exact hwrBvr.1
        obtain ⟨hcurLt, s, projE, hdomS, hguard, hrec⟩ :=
          heP.hasProj_field_rec hwf hfindI hprojs hctors hfindC hcci hlsLen hlsWf hpLen
            hpeT heTyEq hpeel hpref hdeq
        have hfields := trProjFieldPrefix_to_fields hpref (.done hdeq hdomS hguard hrec)
        have htrProjIdx : TrProj env lkenv lps.length Δ.toVCtx sn idx.toNat pe' eTy projE dom' :=
          ⟨iv, cNm, cv, cci, ls', params', [], uTy, rFields, hfindI, hctors, hfindC, hcvInd,
            hcvNp, hiEq ▸ hcurLt, hcci, hlsLen, hlsWf, hpLen, by simp [hidx0],
            by simpa using heTyEq, hpeel, by simpa [hiEq] using hfields⟩
        ecallI hext hl.ctorGet_ok H2 ext head Δ lps k wr (.forallE nm domE bodyE bi) 1#32 m3 F _
          hm3 hdWr2 fun domP m4 hm4 _ _ _ _ _ _ _ hdp _ _ _ _ _ _ _ _ => ?_
        have hdDom2 : den.expr H2 domP domE := hdp rfl nm domE bodyE bi rfl
        ecallI hext hl.inc_ok H2 ext head Δ lps k domP m4 F _ hm4 (hl.denExpr_liveAny hdDom2)
          fun H5 m5 hle5 hm5 => ?_
        have hdWr5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H2) trivial hdWr2
        have hdDom5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H2) trivial hdDom2
        exact hClean H5 wr (true, domP, 0#32, ()) m5 (hle02.trans hle5.to_on)
          (hl.denExpr_liveAny hdWr5) hm5 fun H6 hle6 _ =>
            ⟨domE, projE, dom', s,
              hl.denExpr_mono_on hle6 (heapClosed_reach H5 _) (TwoZoneReach.root rfl) hdDom5,
              hdomBvr, .proj htrPe hpeT htrProjIdx htrDom, .proj htrPe hpeT htrProjIdx, htrDom,
              isRecProjApp_hasType hrec, hdomS⟩

private theorem inferProjParamsLoop_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) (hext : ExtSub Γext Γc)
    {H0 ext0 head k Δ lps e sname pe data nparams idx sn peE iv cNm cv cci ls' paramsE params'
      ptrs pe' eTy uTy}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop}
    {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hWhnf : TcWhnfHypH env lkenv tc invH den Γc k Δ lps)
    (hClean : ∀ H' r res m', LkHeapLeOn S0 H0 H' → LiveAnyIn H' r →
      (invH H' (allocMapAdd ext0 data nparams) head Δ lps k ⋆
        u64VecMem data nparams nparams ptrs ⋆ F0) m' →
      (∀ H'', LkHeapLeOn (HeapReach H' (fun p => p = res.2.1)) H' H'' →
        res.1 = true →
        TcInferPostClosed env lkenv lps (den.expr H'') Δ (.proj sn idx.toNat peE) res.2.1) →
      cleanR r res m')
    (hidxLt : idx.toNat < 2 ^ 63) (hpeBvr : peE.structLooseBVarRange = 0)
    (hparamsBvr : ∀ p ∈ paramsE, p.structLooseBVarRange = 0)
    (htrPe : TrExprS env lkenv lps Δ peE pe') (hpeT : env.HasType lps.length Δ.toVCtx pe' eTy)
    (hfindI : lkenv.find? sn = some (.inductInfo iv)) (hprojs : iv.hasProjections = true)
    (hctors : iv.ctors = [cNm]) (hidx0 : iv.numIndices = 0)
    (hfindC : lkenv.find? cNm = some (.ctorInfo cv)) (hcvInd : cv.induct = sn)
    (hcvNp : cv.numParams = iv.numParams) (hcci : env.constants (lkNameToVName cNm) = some cci)
    (hlsLen : ls'.length = cci.uvars) (hlsWf : ∀ l ∈ ls', l.WF lps.length)
    (hnpEq : nparams.toNat = params'.length) (hpLen : params'.length = iv.numParams)
    (hrelT : ListRel (TrExprS env lkenv lps Δ) paramsE params')
    (heTyEq : env.IsDefEq lps.length Δ.toVCtx eTy
      (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy)) :
    ∀ (n : Nat) (H : LkHeapMap) (i r : BitVec 64) (r' : VExpr) (uR : VLevel) (m : Mem 64),
      nparams.toNat - i.toNat < n → i.toNat ≤ nparams.toNat → LkHeapLeOn S0 H0 H →
      (invH H (allocMapAdd ext0 data nparams) head Δ lps k ⋆
        u64VecMem data nparams nparams ptrs ⋆ F0) m →
      den.expr H e (.proj sn idx.toNat peE) → den.name H sname sn → den.expr H pe peE →
      ListRel (den.expr H) ptrs paramsE →
      denVOfClosed env lkenv lps (den.expr H) Δ r r' →
      env.HasType lps.length Δ.toVCtx r' (.sort uR) →
      TrProjPeelPrefix env lps.length Δ.toVCtx (cci.type.instL ls') (params'.take i.toNat) r' →
      leanTcInferProjParamsLoop Γc rt tc e sname pe data nparams idx cleanR n i r m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i r r' uR m hlt hle hle0 hm hde hdSn hdPe hrelP hdr hrU hpeel
    dsimp only [leanTcInferProjParamsLoop]
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp (sep_reassoc_r hm)
      exact hl.invH_ctx_wf H _ head Δ lps k m1 h1
    have hlenT : paramsE.length = params'.length := listRel_length hrelT
    have hlenP : ptrs.length = paramsE.length := listRel_length hrelP
    have hrLive : LiveAnyIn H r := let ⟨_, hd, _, _⟩ := hdr; hl.denExpr_liveAny hd
    by_cases hltP : i.ult nparams = true
    · rw [ite_eq_left hltP]
      have hiLt : i.toNat < nparams.toNat := BitVec.ult_iff_toNat_lt.mp hltP
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := nparams.isLt; omega)]
      let R0 := e :: sname :: pe :: r :: ptrs
      refine framedWhnf hl hext hWhnf (S := withRoots H S0 R0) (withRoots_closed H S0 R0)
        (sep_reassoc_r hm) hdr hrU
        (fun ec H1 m1 hle1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) m1 (hle0.trans (leOn_of_withRoots hle1))
            (liveAnyIn_mono_on hle1 (withRoots_mem (by simp [R0])) hrLive) (sep_reassoc_l hm1)
            fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hle1 hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hle01 : LkHeapLeOn S0 H0 H1 := hle0.trans (leOn_of_withRoots hle1)
      have hde1 := hl.denExpr_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hde
      have hdSn1 := hl.denName_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hdSn
      have hdPe1 := hl.denExpr_mono_on hle1 (withRoots_closed H S0 R0)
        (withRoots_mem (by simp [R0])) hdPe
      have hrelP1 := listRel_denExpr_mono_on hl hle1 (withRoots_closed H S0 R0)
        (fun _ hp => withRoots_mem (by simp [R0, hp])) hrelP
      have hrLive1 := liveAnyIn_mono_on hle1 (withRoots_mem (by simp [R0])) hrLive
      let R1 := e :: sname :: pe :: wr :: ptrs
      ecallI hext hl.dec_ok H1 (allocMapAdd ext0 data nparams) head Δ lps k r m1
        (withRoots H1 S0 R1) _ _ (withRoots_closed H1 S0 R1) hm1 hrLive1
        fun _ H2 m2 hle2 hm2 => ?_
      have hle02 : LkHeapLeOn S0 H0 H2 := hle01.trans (leOn_of_withRoots hle2)
      have hde2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hde1
      have hdSn2 := hl.denName_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdSn1
      have hdPe2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdPe1
      have hdWr2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 R1)
        (withRoots_mem (by simp [R1])) hdWr
      have hrelP2 := listRel_denExpr_mono_on hl hle2 (withRoots_closed H1 S0 R1)
        (fun _ hp => withRoots_mem (by simp [R1, hp])) hrelP1
      ecallI hext hl.tag_ok H2 (allocMapAdd ext0 data nparams) head Δ lps k wr wrE m2 _ _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext (S := withRoots H2 S0 [wr]) (withRoots_closed H2 S0 _) hm3
          (Or.inr (hl.denExpr_liveAny hde2)) (Or.inl rfl) (Or.inr (hl.denName_liveAny hdSn2))
          fun ec H4 m4 hle4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) m4 (hle02.trans (leOn_of_withRoots hle4))
              (hl.denExpr_liveAny (hl.denExpr_mono_on hle4 (withRoots_closed H2 S0 _)
                (withRoots_mem List.mem_cons_self) hdWr2))
              (sep_reassoc_l hm4) fun _ _ hc => by cases hc
      · rw [ite_eq_right hwt]
        obtain ⟨nm, domE, bodyE, bi, rfl⟩ := hT7 (Decidable.of_not_not hwt)
        cases htrWr with | @forallE _ _ _ _ _ dom' body' _ htrBody =>
        have hH2 : hl.invHeap H2 := by
          obtain ⟨m3a, _, _, _, h3a, _⟩ := sep_iff.mp hm3
          exact hl.invH_heap H2 _ head Δ lps k m3a h3a
        have happU : env.HasType lps.length Δ.toVCtx
            (VExpr.apps (.const (lkNameToVName sn) ls') params') (.sort uTy) :=
          heTyEq.symm.trans heTyEq
        have hpWT : env.HasType lps.length Δ.toVCtx (params'[i.toNat]'(by omega)) dom' :=
          heP.hasProj_param_wellTyped hwf hfindI hprojs hpLen happU hctors hfindC hcci hlsLen hlsWf
            i.toNat (by omega) r' dom' body' uR (trProjPeelPrefix_to_peelParams hpeel) hdeq
        obtain ⟨uD, uB, hdomU, hbodyU⟩ :=
          hmC.pi_inv_cod hwf ⟨H2, hH2, hdWr2⟩ (hdeq.symm.trans hdeq)
        have hinstU : env.HasType lps.length Δ.toVCtx
            (body'.inst (params'[i.toNat]'(by omega)) 0) (.sort uB) := by
          have hb := VEnv.IsDefEq.beta hdomU hbodyU hpWT
          simpa [VEnv.HasType, VExpr.inst] using hb.symm.trans hb
        have hdPi2 : den.expr H2 (ptrs[i.toNat]'(by omega)) (paramsE[i.toNat]'(by omega)) :=
          listRel_getElem hrelP2 (by omega) (by omega)
        have htrPi : TrExprS env lkenv lps Δ (paramsE[i.toNat]'(by omega))
            (params'[i.toNat]'(by omega)) := listRel_getElem hrelT (by omega) (by omega)
        have hbvrB : bodyE.structLooseBVarRange ≤ 1 := by
          simp only [LkExpr.structLooseBVarRange, Nat.max_eq_zero_iff] at hwrBvr; omega
        have hnxtBvr :
            (bodyE.instantiatePure 0 [paramsE[i.toNat]'(by omega)] false).structLooseBVarRange
            = 0 :=
          Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [paramsE[i.toNat]'(by omega)])
            (rev := false) (fun x hx => by
              rw [List.mem_singleton.mp hx]; exact hparamsBvr _ (List.getElem_mem _))
            (off := 0) (by simpa using hbvrB))
        ecallI hext hl.ctorGet_ok H2 (allocMapAdd ext0 data nparams) head Δ lps k wr
          (.forallE nm domE bodyE bi) 2#32 m3 _ _ hm3 hdWr2
          fun bodyP m4 hm4 _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        refine u64VecMem_rd64 (sep_reassoc_l hm4) (by omega) ?_
        ecallI hext hl.inst1_ok H2 (allocMapAdd ext0 data nparams) head Δ lps k bodyP
          (ptrs[i.toNat]'(by omega)) bodyE (paramsE[i.toNat]'(by omega)) m4 _ _ hm4
          (hbp rfl nm domE bodyE bi rfl) hdPi2 fun nxtRaw H5 m5 hle5 hm5 hnxt => ?_
        have hle05 : LkHeapLeOn S0 H0 H5 := hle02.trans hle5.to_on
        have hde5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H2) trivial hde2
        have hdSn5 := hl.denName_mono_on hle5.to_on (heapClosed_true H2) trivial hdSn2
        have hdPe5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H2) trivial hdPe2
        have hdWr5 := hl.denExpr_mono_on hle5.to_on (heapClosed_true H2) trivial hdWr2
        have hrelP5 := listRel_denExpr_mono_on hl hle5.to_on (heapClosed_true H2)
          (fun _ _ => trivial) hrelP2
        refine framedAdoptExpr hl hext (S := withRoots H5 S0 [wr]) (withRoots_closed H5 S0 _) hm5
          (fun ec H6 m6 hle6 hm6 =>
            hClean H6 wr (false, 0#64, ec, ()) m6 (hle05.trans (leOn_of_withRoots hle6))
              (hl.denExpr_liveAny (hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
                (withRoots_mem List.mem_cons_self) hdWr5))
              (sep_reassoc_l hm6) fun _ _ hc => by cases hc) fun hnxt0 => ?_
        have hdNxt5 := hnxt hnxt0
        let R2 := e :: sname :: pe :: nxtRaw :: ptrs
        ecallI hext hl.dec_ok H5 (allocMapAdd ext0 data nparams) head Δ lps k wr m5
          (withRoots H5 S0 R2) _ _ (withRoots_closed H5 S0 R2) hm5 (hl.denExpr_liveAny hdWr5)
          fun _ H6 m6 hle6 hm6 => ?_
        have hde6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R2)
          (withRoots_mem (by simp [R2])) hde5
        have hdSn6 := hl.denName_mono_on hle6 (withRoots_closed H5 S0 R2)
          (withRoots_mem (by simp [R2])) hdSn5
        have hdPe6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R2)
          (withRoots_mem (by simp [R2])) hdPe5
        have hdNxt6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 R2)
          (withRoots_mem (by simp [R2])) hdNxt5
        have hrelP6 := listRel_denExpr_mono_on hl hle6 (withRoots_closed H5 S0 R2)
          (fun _ hp => withRoots_mem (by simp [R2, hp])) hrelP5
        have hpeel' : TrProjPeelPrefix env lps.length Δ.toVCtx (cci.type.instL ls')
            (params'.take (i + 1#64).toNat) (body'.inst (params'[i.toNat]'(by omega)) 0) := by
          rw [hi1, List.take_succ_eq_append_getElem (by omega)]; exact .snoc hpeel hdeq hpWT
        exact ih H6 (i + 1#64) nxtRaw (body'.inst (params'[i.toNat]'(by omega)) 0) uB m6
          (by omega) (by omega) (hle05.trans (leOn_of_withRoots hle6)) (sep_reassoc_l hm6)
          hde6 hdSn6 hdPe6 hrelP6
          ⟨_, hdNxt6, hnxtBvr, trExprS_instantiate1_lam hmC.closed htrBody htrPi hpWT⟩ hinstU hpeel'
    · rw [ite_eq_right hltP]
      have hiEq : i.toNat = nparams.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltP))
        omega
      have htakeAll : params'.take i.toNat = params' := by
        rw [hiEq, hnpEq]; exact List.take_length
      rw [htakeAll] at hpeel
      exact ⟨idx.toNat + 1,
        inferProjFieldsLoop_framed hl hmC heP hext (H0 := H0) (S0 := S0) hWhnf
          (fun H' r' res m' hle' hrL' hm' hok =>
            hClean H' r' res m' hle' hrL' (sep_reassoc_l hm') hok)
          hidxLt hpeBvr htrPe hpeT hfindI hprojs hctors hidx0 hfindC hcvInd hcvNp hcci hlsLen hlsWf
          hpLen heTyEq (trProjPeelPrefix_to_peelParams hpeel) (idx.toNat + 1) H 0#64 r r' uR m
          (by simp) (Nat.zero_le _) hle0 (sep_reassoc_r hm) hde hdSn hdPe hdr hrU .zero⟩

private theorem inferProjAfterArgs_framed {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) (hext : ExtSub Γext Γc)
    {H0 H6 ext head k Δ lps e sname pe ty0 type idx data sz ind ptrs
      sn idxN peE ty0E typeE hdE args pe' ty0' type' uTy m7}
    {S0 : BitVec 64 → Prop} {F : Mem 64 → Prop} {Q : Post tExpE}
    (hWhnf : TcWhnfHypH env lkenv tc invH den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S0 H0 H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.proj sn idxN peE) r) →
      Q (ok, r, err, ()) m')
    (hle06 : LkHeapLeOn S0 H0 H6) (hnone : sz ≠ 0#64 → ext data = none)
    (hm7 : (invH H6 (allocMapAdd ext data sz) head Δ lps k ⋆ u64VecMem data sz sz ptrs ⋆ F) m7)
    (hde6 : den.expr H6 e (.proj sn idxN peE))
    (hdSn6 : den.name H6 sname sn) (hdPe6 : den.expr H6 pe peE)
    (hdTy06 : den.expr H6 ty0 ty0E) (hdType6 : den.expr H6 type typeE)
    (hdInd6 : den.expr H6 ind hdE) (hrelP6 : ListRel (den.expr H6) ptrs args)
    (hidxEq : idx.toNat = idxN) (hidxLt : idx.toNat < 2 ^ 63)
    (hpeBvr : peE.structLooseBVarRange = 0) (htypeBvr : typeE.structLooseBVarRange = 0)
    (hsp : typeE = lkApps hdE args) (hsz : sz.toNat = args.length)
    (htrPe : TrExprS env lkenv lps Δ peE pe') (hpeT : env.HasType lps.length Δ.toVCtx pe' ty0')
    (htrType : TrExprS env lkenv lps Δ typeE type')
    (hdeqTy : env.IsDefEq lps.length Δ.toVCtx ty0' type' (.sort uTy)) :
    leanTcInferProjAfterArgs Γc rt tc hl.pool e sname pe ty0 type idx data sz ind Q m7 := by
  dsimp only [leanTcInferProjAfterArgs]
  have hCleanA : ∀ H' res m', LkHeapLeOn S0 H0 H' →
      LiveAnyIn H' type → LiveAnyIn H' ty0 →
      (invH H' (allocMapAdd ext data sz) head Δ lps k ⋆ u64VecMem data sz sz ptrs ⋆ F) m' →
      (∀ H'', LkHeapLeOn (HeapReach H' (fun p => p = res.2.1)) H' H'' →
        res.1 = true →
        TcInferPostClosed env lkenv lps (den.expr H'') Δ (.proj sn idxN peE) res.2.1) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q res m''))) m' :=
    fun H' ⟨ok, v, err, ⟨⟩⟩ m' hle' htyL hty0L hm' hok => by
      ecallI hext hl.u64VecFree_ok H' ext head Δ lps k data sz sz ptrs m' F _ hnone hm'
        fun m8 hm8 => ?_
      ecallI hext hl.dec_ok H' ext head Δ lps k type m8 (withRoots H' S0 [ty0, v]) F _
        (withRoots_closed H' S0 _) hm8 htyL fun _ H9 m9 hle9 hm9 => ?_
      have hty0L9 := liveAnyIn_mono_on hle9 (withRoots_mem List.mem_cons_self) hty0L
      ecallI hext hl.dec_ok H9 ext head Δ lps k ty0 m9 (withRoots H9 S0 [v]) F _
        (withRoots_closed H9 S0 [v]) hm9 hty0L9 fun _ H10 m10 hle10 hm10 => ?_
      have hle9v : LkHeapLeOn (withRoots H' S0 [v]) H' H9 :=
        hle9.anti fun _ hp => heapReach_mono (fun _ hq => by
          rcases hq with hq | hq
          · exact Or.inl hq
          · exact Or.inr (List.mem_cons_of_mem _ hq)) hp
      exact hQ ok v err H10 m10 ((hle'.trans (leOn_of_withRoots hle9)).trans
        (leOn_of_withRoots hle10)) hm10 (hok H10 (leOn_reach_trans hle9v hle10))
  have hInvProj : ∀ H' m', LkHeapLeOn S0 H0 H' →
      den.expr H' e (.proj sn idxN peE) → den.name H' sname sn →
      LiveAnyIn H' type → LiveAnyIn H' ty0 →
      (invH H' (allocMapAdd ext data sz) head Δ lps k ⋆ (u64VecMem data sz sz ptrs ⋆ F)) m' →
      mTcFail Γc tc 11#32 e 0#64 sname (fun ec =>
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
          (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q (false, 0#64, ec, ()) m'')))) m' :=
    fun H' m' hle' hde' hdSn' htyL hty0L hm' =>
      framedFail hl hext (S := withRoots H' S0 [type, ty0]) (withRoots_closed H' S0 _) hm'
        (Or.inr (hl.denExpr_liveAny hde')) (Or.inl rfl) (Or.inr (hl.denName_liveAny hdSn'))
        fun ec H8 m8 hle8 hm8 =>
          hCleanA H8 (false, 0#64, ec, ()) m8 (hle'.trans (leOn_of_withRoots hle8))
            (liveAnyIn_mono_on hle8 (withRoots_mem List.mem_cons_self) htyL)
            (liveAnyIn_mono_on hle8 (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self))
              hty0L)
            (sep_reassoc_l hm8) fun _ _ hc => by cases hc
  by_cases hind0 : ind = 0#64
  · rw [ite_eq_left hind0]
    exact framedFail hl hext (S := withRoots H6 S0 [type, ty0]) (withRoots_closed H6 S0 _)
      (sep_reassoc_r hm7) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H8 m8 hle8 hm8 =>
        hCleanA H8 (false, 0#64, ec, ()) m8 (hle06.trans (leOn_of_withRoots hle8))
          (liveAnyIn_mono_on hle8 (withRoots_mem List.mem_cons_self) (hl.denExpr_liveAny hdType6))
          (liveAnyIn_mono_on hle8 (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self))
            (hl.denExpr_liveAny hdTy06))
          (sep_reassoc_l hm8) fun _ _ hc => by cases hc
  · rw [ite_eq_right hind0]
    ecallI hext hl.tag_ok H6 (allocMapAdd ext data sz) head Δ lps k ind hdE m7 _ _
      (sep_reassoc_r hm7) hdInd6 fun it m8 hm8 _ _ _ hT4 _ _ _ => ?_
    dsimp only
    by_cases hit : it ≠ 4#32
    · rw [ite_eq_left hit]
      exact hInvProj H6 m8 hle06 hde6 hdSn6 (hl.denExpr_liveAny hdType6)
        (hl.denExpr_liveAny hdTy06) hm8
    · rw [ite_eq_right hit]
      obtain ⟨indNmE, indLs, rfl⟩ := hT4 (Decidable.of_not_not hit)
      ecallI hext hl.ctorGet_ok H6 (allocMapAdd ext data sz) head Δ lps k ind (.const indNmE indLs)
        0#32 m8 _ _ hm8 hdInd6 fun indNm m9 hm9 _ hindNm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdIndNm : den.name H6 indNm indNmE := hindNm rfl indNmE indLs rfl
      refine framedNameEq hl hext hm9 hdIndNm hdSn6 fun eqN m10 hm10 heqN => ?_
      by_cases heqF : eqN = false
      · rw [ite_eq_left heqF]
        exact hInvProj H6 m10 hle06 hde6 hdSn6 (hl.denExpr_liveAny hdType6)
          (hl.denExpr_liveAny hdTy06) hm10
      · rw [ite_eq_right heqF]
        have hnmEq : indNmE = sn := heqN (bool_ne_false heqF)
        subst indNmE
        refine framedTcFindCinfo hl hext hm10 hdIndNm fun iInfo H11 m11 hle11 hm11 hiInfo => ?_
        have hle011 : LkHeapLeOn S0 H0 H11 := hle06.trans hle11.to_on
        have hde11 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H6) trivial hde6
        have hdSn11 := hl.denName_mono_on hle11.to_on (heapClosed_true H6) trivial hdSn6
        have hdPe11 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H6) trivial hdPe6
        have hdTy011 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H6) trivial hdTy06
        have hdType11 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H6) trivial hdType6
        have hdInd11 := hl.denExpr_mono_on hle11.to_on (heapClosed_true H6) trivial hdInd6
        have hrelP11 := listRel_denExpr_mono_on hl hle11.to_on (heapClosed_true H6)
          (fun _ _ => trivial) hrelP6
        dsimp only
        by_cases hi0 : iInfo = 0#64
        · rw [ite_eq_left hi0]
          exact framedFail hl hext (S := withRoots H11 S0 [type, ty0]) (withRoots_closed H11 S0 _)
            hm11 (Or.inr (hl.denExpr_liveAny hde11)) (Or.inl rfl)
            (Or.inr (hl.denName_liveAny (hl.denName_mono_on hle11.to_on (heapClosed_true H6)
              trivial hdIndNm))) fun ec H12 m12 hle12 hm12 =>
              hCleanA H12 (false, 0#64, ec, ()) m12 (hle011.trans (leOn_of_withRoots hle12))
                (liveAnyIn_mono_on hle12 (withRoots_mem List.mem_cons_self)
                  (hl.denExpr_liveAny hdType11))
                (liveAnyIn_mono_on hle12 (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self))
                  (hl.denExpr_liveAny hdTy011))
                (sep_reassoc_l hm12) fun _ _ hc => by cases hc
        · rw [ite_eq_right hi0]
          obtain ⟨iCinfo, hdICi, hfindI⟩ := hiInfo hi0
          ecallI hext hl.cinfoIsInduct_ok H11 (allocMapAdd ext data sz) head Δ lps k iInfo iCinfo
            m11 _ _ hm11 hdICi fun isi m12 hm12 hisi => ?_
          dsimp only
          by_cases hisi0 : isi = 0#32
          · rw [ite_eq_left hisi0]
            exact hInvProj H11 m12 hle011 hde11 hdSn11 (hl.denExpr_liveAny hdType11)
              (hl.denExpr_liveAny hdTy011) hm12
          · rw [ite_eq_right hisi0]
            obtain ⟨iv, rfl⟩ := hisi hisi0
            ecallI hext hl.cinfoVal_ok H11 (allocMapAdd ext data sz) head Δ lps k iInfo
              (.inductInfo iv) m12 _ _ hm12 hdICi fun iVal m13 hm13 hiVal _ => ?_
            have hdIv : hl.denIndVal H11 iVal iv := hiVal iv rfl
            ecallI hext hl.indHasProjs_ok H11 (allocMapAdd ext data sz) head Δ lps k iVal iv m13
              _ _ hm13 hdIv fun hp m14 hm14 hhp => ?_
            dsimp only
            by_cases hhp0 : hp = 0#32
            · rw [ite_eq_left hhp0]
              exact hInvProj H11 m14 hle011 hde11 hdSn11 (hl.denExpr_liveAny hdType11)
                (hl.denExpr_liveAny hdTy011) hm14
            · rw [ite_eq_right hhp0]
              have hprojs : iv.hasProjections = true := hhp hhp0
              obtain ⟨cNm, cv, cci, hctors, hidx0, hfindC, hcvInd, hcvNp, hcci, htrCv⟩ :=
                heP.hasProj_wf hfindI hprojs
              ecallI hext hl.indNparams_ok H11 (allocMapAdd ext data sz) head Δ lps k iVal iv m14
                _ _ hm14 hdIv fun npRaw m15 hm15 hnp => ?_
              dsimp only
              by_cases htag : (npRaw &&& 1#64) = 0#64
              · rw [ite_eq_left htag]
                exact hInvProj H11 m15 hle011 hde11 hdSn11 (hl.denExpr_liveAny hdType11)
                  (hl.denExpr_liveAny hdTy011) hm15
              · rw [ite_eq_right htag]
                have hnpVal : (npRaw >>> 1#64).toNat = iv.numParams := hnp htag
                by_cases hszNe : sz ≠ npRaw >>> 1#64
                · rw [ite_eq_left hszNe]
                  exact hInvProj H11 m15 hle011 hde11 hdSn11 (hl.denExpr_liveAny hdType11)
                    (hl.denExpr_liveAny hdTy011) hm15
                · rw [ite_eq_right hszNe]
                  have hszEqNp : sz = npRaw >>> 1#64 := Decidable.of_not_not hszNe
                  ecallI hext hl.indCtors_ok H11 (allocMapAdd ext data sz) head Δ lps k iVal iv m15
                    _ _ hm15 hdIv fun ctors m16 hm16 hdCtors => ?_
                  dsimp only
                  by_cases hctBad : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
                  · rw [ite_eq_left hctBad]
                    exact hInvProj H11 m16 hle011 hde11 hdSn11 (hl.denExpr_liveAny hdType11)
                      (hl.denExpr_liveAny hdTy011) hm16
                  · rw [ite_eq_right hctBad]
                    rw [hctors] at hdCtors
                    ecallI hext hl.listHead_ok H11 (allocMapAdd ext data sz) head Δ lps k ctors
                      m16 _ _ hm16 (Or.inr ⟨cNm, [], hdCtors⟩) fun ctorNm m17 hm17 _ hhdC => ?_
                    have hdCtorNm : den.name H11 ctorNm cNm := hhdC cNm [] hdCtors
                    refine framedTcFindCinfo hl hext hm17 hdCtorNm
                      fun cInfo H18 m18 hle18 hm18 hcInfo => ?_
                    have hle018 : LkHeapLeOn S0 H0 H18 := hle011.trans hle18.to_on
                    have hde18 := hl.denExpr_mono_on hle18.to_on (heapClosed_true H11) trivial hde11
                    have hdSn18 := hl.denName_mono_on hle18.to_on (heapClosed_true H11) trivial
                      hdSn11
                    have hdPe18 := hl.denExpr_mono_on hle18.to_on (heapClosed_true H11) trivial
                      hdPe11
                    have hdTy018 := hl.denExpr_mono_on hle18.to_on (heapClosed_true H11) trivial
                      hdTy011
                    have hdType18 := hl.denExpr_mono_on hle18.to_on (heapClosed_true H11) trivial
                      hdType11
                    have hdInd18 := hl.denExpr_mono_on hle18.to_on (heapClosed_true H11) trivial
                      hdInd11
                    have hrelP18 := listRel_denExpr_mono_on hl hle18.to_on (heapClosed_true H11)
                      (fun _ _ => trivial) hrelP11
                    dsimp only
                    by_cases hc0 : cInfo = 0#64
                    · rw [ite_eq_left hc0]
                      exact framedFail hl hext (S := withRoots H18 S0 [type, ty0])
                        (withRoots_closed H18 S0 _) hm18 (Or.inr (hl.denExpr_liveAny hde18))
                        (Or.inl rfl) (Or.inr (hl.denName_liveAny hdCtorNm |> fun _ =>
                          hl.denName_liveAny (hl.denName_mono_on hle18.to_on
                            (heapClosed_true H11) trivial hdCtorNm)))
                        fun ec H19 m19 hle19 hm19 =>
                          hCleanA H19 (false, 0#64, ec, ()) m19
                            (hle018.trans (leOn_of_withRoots hle19))
                            (liveAnyIn_mono_on hle19 (withRoots_mem List.mem_cons_self)
                              (hl.denExpr_liveAny hdType18))
                            (liveAnyIn_mono_on hle19
                              (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self))
                              (hl.denExpr_liveAny hdTy018))
                            (sep_reassoc_l hm19) fun _ _ hc => by cases hc
                    · rw [ite_eq_right hc0]
                      obtain ⟨cCinfo, hdCCi, hfindC'⟩ := hcInfo hc0
                      rw [hfindC] at hfindC'; injection hfindC' with hcEq; subst hcEq
                      ecallI hext hl.cinfoLparams_ok H18 (allocMapAdd ext data sz) head Δ lps k
                        cInfo (.ctorInfo cv) m18 _ _ hm18 hdCCi fun clp m19 hm19 hdClp => ?_
                      ecallI hext hl.listLen_ok H18 (allocMapAdd ext data sz) head Δ lps k clp m19
                        _ _ hm19 (Or.inl ⟨_, hdClp⟩) fun nclp m20 hm20 hnclp _ => ?_
                      ecallI hext hl.ctorGet_ok H18 (allocMapAdd ext data sz) head Δ lps k ind
                        (.const sn indLs) 1#32 m20 _ _ hm20 hdInd18
                        fun indLvls1 m21 hm21 _ _ hls1 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                      have hdLs1 : hl.denLvls H18 indLvls1 indLs := hls1 rfl sn indLs rfl
                      ecallI hext hl.listLen_ok H18 (allocMapAdd ext data sz) head Δ lps k indLvls1
                        m21 _ _ hm21 (Or.inr ⟨_, hdLs1⟩) fun nil m22 hm22 _ hnil => ?_
                      dsimp only
                      by_cases hlpNe : nclp ≠ nil
                      · rw [ite_eq_left hlpNe]
                        exact hInvProj H18 m22 hle018 hde18 hdSn18 (hl.denExpr_liveAny hdType18)
                          (hl.denExpr_liveAny hdTy018) hm22
                      · rw [ite_eq_right hlpNe]
                        have hlpLen : indLs.length = cv.toConstantVal.levelParams.length := by
                          have heq : nclp = nil := Decidable.of_not_not hlpNe
                          rw [← hnil indLs hdLs1, ← heq, hnclp _ hdClp]; rfl
                        rw [hsp] at htrType htypeBvr
                        have hparamsBvr : ∀ a ∈ args, a.structLooseBVarRange = 0 :=
                          (lkApps_bvr_zero.mp htypeBvr).2
                        obtain ⟨hd', params', htrHd, hrelT, htyEq'⟩ := trExprS_lkApps_iff.mp htrType
                        cases htrHd with | const hls' =>
                        rename_i ls'
                        rw [htyEq'] at hdeqTy
                        obtain ⟨_, hcciUv, htrCvTy, uCv, hcvTyT⟩ := htrCv
                        have ⟨hls'Len, hls'Wf⟩ := lkLevelsToVLevels_wf hls'
                        have hlsUvars : ls'.length = cci.uvars :=
                          hls'Len.trans (hlpLen.trans hcciUv.symm)
                        have htrRaw : TrExprS env lkenv lps Δ
                            (lkExprInstantiateLParamsRaw cv.toConstantVal.type
                              cv.toConstantVal.levelParams indLs) (cci.type.instL ls') :=
                          trExprS_instantiateLParamsRaw hlpLen hls'
                            (heP.const_proj_instL hlpLen hls') htrCvTy
                        have hleEquiv := lkExpr_instantiateLParamsPure_levelEquiv_raw hlpLen
                          hls' (trExprS_levelsValid htrCvTy)
                        have hrawBvr : (lkExprInstantiateLParamsRaw cv.toConstantVal.type
                            cv.toConstantVal.levelParams indLs).structLooseBVarRange = 0 := by
                          rw [lkExprInstantiateLParamsRaw_bvr]
                          exact trExprS_empty_bvr_zero htrCvTy
                        have hH18 : hl.invHeap H18 := by
                          obtain ⟨m22a, _, _, _, h22a, _⟩ := sep_iff.mp hm22
                          exact hl.invH_heap H18 _ head Δ lps k m22a h22a
                        have ⟨hred, hdep⟩ := hl.denCInfo_levels_wf hH18 hdCCi
                        ecallI hext hl.cinfoType_ok H18 (allocMapAdd ext data sz) head Δ lps k
                          cInfo (.ctorInfo cv) m22 _ _ hm22 hdCCi fun cTy m23 hm23 hdCTy => ?_
                        ecallI hext hl.cinfoLparams_ok H18 (allocMapAdd ext data sz) head Δ lps k
                          cInfo (.ctorInfo cv) m23 _ _ hm23 hdCCi fun clp2 m24 hm24 hdClp2 => ?_
                        ecallI hext hl.ctorGet_ok H18 (allocMapAdd ext data sz) head Δ lps k ind
                          (.const sn indLs) 1#32 m24 _ _ hm24 hdInd18
                          fun indLvls2 m25 hm25 _ _ hls2 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                        have hdLs2 : hl.denLvls H18 indLvls2 indLs := hls2 rfl sn indLs rfl
                        have hoff := hl.denLvls_offset_lt hH18 hdLs2
                        ecallI hext hl.instLParams_ok H18 (allocMapAdd ext data sz) head Δ lps k
                          cTy clp2 indLvls2 cv.toConstantVal.type cv.toConstantVal.levelParams
                          indLs ls' m25 _ _ hm25 hdCTy hdClp2 hdLs2 hls' hred hdep hoff
                          fun rRaw H26 m26 hle26 hm26 hrRaw => ?_
                        have hle026 : LkHeapLeOn S0 H0 H26 := hle018.trans hle26.to_on
                        have hde26 := hl.denExpr_mono_on hle26.to_on (heapClosed_true H18) trivial
                          hde18
                        have hdSn26 := hl.denName_mono_on hle26.to_on (heapClosed_true H18) trivial
                          hdSn18
                        have hdPe26 := hl.denExpr_mono_on hle26.to_on (heapClosed_true H18) trivial
                          hdPe18
                        have hdTy026 := hl.denExpr_mono_on hle26.to_on (heapClosed_true H18) trivial
                          hdTy018
                        have hdType26 := hl.denExpr_mono_on hle26.to_on (heapClosed_true H18)
                          trivial hdType18
                        have hrelP26 := listRel_denExpr_mono_on hl hle26.to_on (heapClosed_true H18)
                          (fun _ _ => trivial) hrelP18
                        refine framedAdoptExpr hl hext (S := withRoots H26 S0 [type, ty0])
                          (withRoots_closed H26 S0 _) hm26 (fun ec H27 m27 hle27 hm27 =>
                            hCleanA H27 (false, 0#64, ec, ()) m27
                              (hle026.trans (leOn_of_withRoots hle27))
                              (liveAnyIn_mono_on hle27 (withRoots_mem List.mem_cons_self)
                                (hl.denExpr_liveAny hdType26))
                              (liveAnyIn_mono_on hle27
                                (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self))
                                (hl.denExpr_liveAny hdTy026))
                              (sep_reassoc_l hm27) fun _ _ hc => by cases hc) fun hr0 => ?_
                        have hH26 : hl.invHeap H26 := by
                          obtain ⟨m26a, _, _, _, h26a, _⟩ := sep_iff.mp hm26
                          exact hl.invH_heap H26 _ head Δ lps k m26a h26a
                        have hlpsEq : lps = hl.lpsDecl := by
                          obtain ⟨m26a, _, _, _, h26a, _⟩ := sep_iff.mp hm26
                          exact hl.invH_lps H26 _ head Δ lps k m26a h26a
                        have hdRaw26 : den.expr H26 rRaw (lkExprInstantiateLParamsRaw
                            cv.toConstantVal.type cv.toConstantVal.levelParams indLs) :=
                          hl.den_levelEquiv H26 rRaw _ _ hH26 (hrRaw hr0) (hlpsEq ▸ hleEquiv)
                        have hcciSort : env.HasType lps.length Δ.toVCtx (cci.type.instL ls')
                            (.sort (uCv.inst ls')) := by
                          simpa [VEnv.HasType, VExpr.instL] using
                            vEnv_isDefEq_append_tail (Γtail := Δ.toVCtx) (hcvTyT.instL hls'Wf)
                        have hlenT : args.length = params'.length := listRel_length hrelT
                        have hpLen : params'.length = iv.numParams := by
                          rw [← hlenT, ← hsz, hszEqNp, hnpVal]
                        have hnpParams : (npRaw >>> 1#64).toNat = params'.length := by omega
                        have hm26L :
                            (invH H26 (allocMapAdd ext data (npRaw >>> 1#64)) head Δ lps k ⋆
                            u64VecMem data (npRaw >>> 1#64) (npRaw >>> 1#64) ptrs ⋆ F) m26 :=
                          hszEqNp ▸ sep_reassoc_l hm26
                        let Sloop := withRoots H26 S0 [type, ty0]
                        refine ⟨(npRaw >>> 1#64).toNat + 1,
                          inferProjParamsLoop_framed hl hmC heP hext (H0 := H26) (S0 := Sloop)
                            hWhnf (fun H' r' res m' hle' hrL' hm' hok => by
                              ecallI hext hl.dec_ok H' (allocMapAdd ext data (npRaw >>> 1#64)) head
                                Δ lps k r' m' (withRoots H' Sloop [res.2.1]) _ _
                                (withRoots_closed H' Sloop [res.2.1]) (sep_reassoc_r hm') hrL'
                                fun _ H'' m'' hle'' hm'' => by
                                  have hleT : LkHeapLeOn Sloop H26 H'' :=
                                    hle'.trans (leOn_of_withRoots hle'')
                                  have htyL'' := liveAnyIn_mono_on hleT
                                    (withRoots_mem List.mem_cons_self)
                                    (hl.denExpr_liveAny hdType26)
                                  have hty0L'' := liveAnyIn_mono_on hleT
                                    (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self))
                                    (hl.denExpr_liveAny hdTy026)
                                  exact hCleanA H'' res m''
                                    (hle026.trans (leOn_of_withRoots hleT)) htyL'' hty0L''
                                    (hszEqNp.symm ▸ sep_reassoc_l hm'') fun H3 hle3 hok1 => by
                                      have hleSub := leOn_reach_of_withRoots hle''
                                      have hleComb :
                                          LkHeapLeOn (HeapReach H' (fun p => p = res.2.1)) H' H3 :=
                                        fun p o hp ho => by
                                          obtain ⟨o2, h2o, hp2, ht2, ho2, hc2⟩ := hleSub p o hp ho
                                          obtain ⟨o3, h3o, hp3, ht3, ho3, hc3⟩ :=
                                            hle3 p o2 (heapReach_mono_on hleSub hp) h2o
                                          exact ⟨o3, h3o, hp3.trans hp2, ht3.trans ht2,
                                            ho3.trans ho2, hc3.trans hc2⟩
                                      exact hidxEq ▸ hok H3 hleComb hok1)
                            hidxLt hpeBvr hparamsBvr htrPe hpeT hfindI hprojs hctors hidx0 hfindC
                            hcvInd hcvNp hcci hlsUvars hls'Wf hnpParams hpLen hrelT hdeqTy
                            ((npRaw >>> 1#64).toNat + 1) H26 0#64 rRaw (cci.type.instL ls')
                            (uCv.inst ls') m26 (by simp) (Nat.zero_le _) (LkHeapLeOn.refl _ H26)
                            hm26L (hidxEq ▸ hde26) hdSn26 hdPe26 hrelP26
                            ⟨_, hdRaw26, hrawBvr, htrRaw⟩
                            hcciSort (by simpa using TrProjPeelPrefix.nil)⟩

public section

/-- **Hardened Framed Proof (`infer_proj_realizes`)**: walks `leanTcInferProjSpec`,
`leanTcInferProjAfterArgs`, `leanTcInferProjParamsLoop`, and `leanTcInferProjFieldsLoop`
end-to-end with `idx < 2 ^ 63`, `instLParams_ok` preconditions, `MultiHeapInv` `allocMapAdd`,
`LkHeapLeOn`, and `structLooseBVarRange = 0`! -/
theorem infer_proj_framed_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e io sn idxN peE m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (_hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e (.proj sn idxN peE))
    (hbvr : (LkExpr.proj sn idxN peE).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.proj sn idxN peE))
    (hInferCore : ∀ {H0 ext0 head0 e' io' eE' m' Q'} {S0 : BitVec 64 → Prop} {F' : Mem 64 → Prop},
      HeapClosed H0 S0 → (invH H0 ext0 head0 Δ lps k ⋆ F') m' → den.expr H0 e' eE' →
      eE'.structLooseBVarRange = 0 → TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err H' m'', LkHeapLeOn S0 H0 H' → (invH H' ext0 head0 Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ eE' r) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False))
    (hWhnf : TcWhnfHypH env lkenv tc invH den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.proj sn idxN peE) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferProjSpec]
  refine framedTcStPool hl hm ?_
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.proj sn idxN peE) 0#32 m F _ hm hde
    fun sname m1 hm1 _ _ _ _ _ _ _ _ _ _ _ _ _ hsn _ _ => ?_
  have hdSn : den.name H sname sn := hsn rfl sn idxN peE rfl
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.proj sn idxN peE) 1#32 m1 F _ hm1 hde
    fun idxNat m2 hm2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hix _ => ?_
  have hdIdx : den.nat H idxNat idxN := hix rfl sn idxN peE rfl
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.proj sn idxN peE) 2#32 m2 F _ hm2 hde
    fun pe m3 hm3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpe => ?_
  have hdPe : den.expr H pe peE := hpe rfl sn idxN peE rfl
  have hpeBvr : peE.structLooseBVarRange = 0 := hbvr
  have hprePe : TcInferPre env lkenv lps Δ io peE := fun hio => by
    obtain ⟨_, _, htrP, _⟩ := hpre hio
    cases htrP with | proj htrPe hpeT _ => exact ⟨_, _, htrPe, hpeT⟩
  let R1 := [e, sname, idxNat, pe]
  refine cCall_intro (hInferCore (S0 := withRoots H S R1) (withRoots_closed H S R1) hm3 hdPe
    hpeBvr hprePe fun ok0 ty0 err0 H4 m4 hle4 hm4 hty0 => ?_)
  have hle04 : LkHeapLeOn S H H4 := leOn_of_withRoots hle4
  have hde4 := hl.denExpr_mono_on hle4 (withRoots_closed H S R1)
    (withRoots_mem (by simp [R1])) hde
  have hdSn4 := hl.denName_mono_on hle4 (withRoots_closed H S R1)
    (withRoots_mem (by simp [R1])) hdSn
  have hdIdx4 := hl.denNat_mono_on hle4 (withRoots_mem (by simp [R1])) hdIdx
  have hdPe4 := hl.denExpr_mono_on hle4 (withRoots_closed H S R1)
    (withRoots_mem (by simp [R1])) hdPe
  dsimp only
  by_cases hok0 : ok0 = false
  · rw [ite_eq_left hok0]; exact hQ false 0#64 err0 H4 m4 hle04 hm4 fun hc => by cases hc
  · rw [ite_eq_right hok0]
    obtain ⟨ty0E, pe', ty0', uTy, hdTy0, hty0Bvr, _, htrPe, htrTy0, hpeT, hty0U⟩ :=
      hty0 (bool_ne_false hok0)
    let R2 := [e, sname, idxNat, pe, ty0]
    refine framedWhnf hl hext hWhnf (S := withRoots H4 S R2) (withRoots_closed H4 S R2) hm4
      ⟨ty0E, hdTy0, hty0Bvr, htrTy0⟩ hty0U
      (fun ec H5 m5 hle5 hm5 => by
        have hdTy05 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S R2)
          (withRoots_mem (by simp [R2])) hdTy0
        ecallI hext hl.dec_ok H5 ext head Δ lps k ty0 m5 (withRoots H5 S []) F _
          (withRoots_closed H5 S []) hm5 (hl.denExpr_liveAny hdTy05) fun _ H6 m6 hle6 hm6 =>
            hQ false 0#64 ec H6 m6 ((hle04.trans (leOn_of_withRoots hle5)).trans
              (leOn_of_withRoots hle6)) hm6 fun hc => by cases hc)
      (fun type type' H5 m5 hle5 hm5 ⟨typeE, hdType, htypeBvr, htrType⟩ hdeqTy => ?_)
    have hle05 : LkHeapLeOn S H H5 := hle04.trans (leOn_of_withRoots hle5)
    have hde5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S R2)
      (withRoots_mem (by simp [R2])) hde4
    have hdSn5 := hl.denName_mono_on hle5 (withRoots_closed H4 S R2)
      (withRoots_mem (by simp [R2])) hdSn4
    have hdIdx5 := hl.denNat_mono_on hle5 (withRoots_mem (by simp [R2])) hdIdx4
    have hdPe5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S R2)
      (withRoots_mem (by simp [R2])) hdPe4
    have hdTy05 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S R2)
      (withRoots_mem (by simp [R2])) hdTy0
    ecallI hext hl.toProjIdx_ok H5 ext head Δ lps k idxNat idxN m5 F _ hm5 hdIdx5
      fun idx m6 hm6 hidx => ?_
    dsimp only
    by_cases hbadIdx : idx = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hbadIdx]
      refine framedFail hl hext (S := withRoots H5 S [type, ty0]) (withRoots_closed H5 S _) hm6
        (Or.inr (hl.denExpr_liveAny hde5)) (Or.inl rfl) (Or.inr (hl.denName_liveAny hdSn5))
        fun ec H7 m7 hle7 hm7 => ?_
      have hdType7 := hl.denExpr_mono_on hle7 (withRoots_closed H5 S _)
        (withRoots_mem List.mem_cons_self) hdType
      have hdTy07 := hl.denExpr_mono_on hle7 (withRoots_closed H5 S _)
        (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdTy05
      ecallI hext hl.dec_ok H7 ext head Δ lps k type m7 (withRoots H7 S [ty0]) F _
        (withRoots_closed H7 S _) hm7 (hl.denExpr_liveAny hdType7) fun _ H8 m8 hle8 hm8 => ?_
      have hdTy08 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S _)
        (withRoots_mem List.mem_cons_self) hdTy07
      ecallI hext hl.dec_ok H8 ext head Δ lps k ty0 m8 (withRoots H8 S []) F _
        (withRoots_closed H8 S []) hm8 (hl.denExpr_liveAny hdTy08) fun _ H9 m9 hle9 hm9 =>
          hQ false 0#64 ec H9 m9
            (((hle05.trans (leOn_of_withRoots hle7)).trans (leOn_of_withRoots hle8)).trans
              (leOn_of_withRoots hle9)) hm9 fun hc => by cases hc
    · rw [ite_eq_right hbadIdx]
      obtain ⟨hidxEq, hidxLt⟩ := hidx hbadIdx
      refine framedCollectAppArgs hl hext hm6 hdType (fun m7 hm7 => ?_)
        (fun data sz ind ptrs hdE args m7 hnone hm7 hsp hsz _ hdInd hrelP => ?_)
      · dsimp only [leanTcInferProjAfterArgs]; rw [ite_eq_left rfl]
        refine framedFail hl hext (S := withRoots H5 S [type, ty0]) (withRoots_closed H5 S _)
          (sep_reassoc_r hm7) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun ec H8 m8 hle8 hm8 => ?_
        have hdType8 := hl.denExpr_mono_on hle8 (withRoots_closed H5 S _)
          (withRoots_mem List.mem_cons_self) hdType
        have hdTy08 := hl.denExpr_mono_on hle8 (withRoots_closed H5 S _)
          (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdTy05
        ecallI hext hl.u64VecFree_ok H8 ext head Δ lps k 0#64 0#64 0#64 [] m8 F _
          (fun h => (h rfl).elim) (sep_reassoc_l hm8) fun m9 hm9 => ?_
        ecallI hext hl.dec_ok H8 ext head Δ lps k type m9 (withRoots H8 S [ty0]) F _
          (withRoots_closed H8 S _) hm9 (hl.denExpr_liveAny hdType8) fun _ H10 m10 hle10 hm10 => ?_
        have hdTy010 := hl.denExpr_mono_on hle10 (withRoots_closed H8 S _)
          (withRoots_mem List.mem_cons_self) hdTy08
        ecallI hext hl.dec_ok H10 ext head Δ lps k ty0 m10 (withRoots H10 S []) F _
          (withRoots_closed H10 S []) hm10 (hl.denExpr_liveAny hdTy010) fun _ H11 m11 hle11 hm11 =>
            hQ false 0#64 ec H11 m11
              (((hle05.trans (leOn_of_withRoots hle8)).trans (leOn_of_withRoots hle10)).trans
                (leOn_of_withRoots hle11)) hm11 fun hc => by cases hc
      · exact inferProjAfterArgs_framed hl hmC heP hext (H0 := H) (S0 := S) hWhnf hQ hle05 hnone
          hm7 hde5 hdSn5 hdPe5 hdTy05 hdType hdInd hrelP hidxEq hidxLt hpeBvr htypeBvr hsp hsz
          htrPe hpeT htrType hdeqTy

/-! ## 5. Master `8/8` Wave-C Target (`tcLowerDeepInferFramed_of_lower`) -/

/-- **Master `8/8` Hardened Framed `Infer` + `instantiate1` Theorem**: discharges ALL `8` fields
of `TcLowerDeepInferFramed` (`infer_const`, `infer_lambda`, `infer_pi`, `infer_app_io`,
`infer_let`, `infer_proj`, `inst1_app`, `inst1_let`) directly from `TcInferCicMeta` +
`TcEnvProjMeta` + `TcInferLowerExt` (`[P0-1]`: zero unframed bridge!). -/
theorem tcLowerDeepInferFramed_of_lower {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) :
    TcLowerDeepInferFramed env lkenv tc rt invH den Γext where
  infer_const_realizes  := infer_const_realizes_of_lower heP hl
  infer_lambda_realizes := infer_lambda_framed_of_lower hl hmC
  infer_pi_realizes     := infer_pi_framed_of_lower hl hmC
  infer_app_io_realizes := infer_app_io_framed_of_lower hl hmC
  infer_let_realizes    := infer_let_framed_of_lower hl
  infer_proj_realizes   := infer_proj_framed_of_lower hl hmC heP
  inst1_app_sound       := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    inst1_app_sound_of_lower hl hmC
  inst1_let_sound       := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    inst1_let_sound_of_lower hl hmC

/-! ## 6. Formal Unframed-Callee Obstruction (`tcLowerDeepInv_unframed_vec_obstruction`) -/

/-- **Candid Obstruction Theorem (`tcLowerDeepInv_unframed_vec_obstruction`)**:
In read-only `EngineWpFullCic2.TcLowerDeepInv`, cyclic callee hypotheses (`hWhnf`, `hInferCore`,
`hEnsureSort`, `hEnsurePi`, `hIsDefEq`) only preserve unframed `inv Δ' lps k m' → inv Δ' lps k m''`
with NO separation-logic frame `F`. Thus an adversarial valid `Γc` for `lk_tc_whnf` may return a
pre-allocation memory `m0` (satisfying `inv Δ lps k m0` with `m0[data]? = none`), making the
immediate post-`whnf` stack-buffer read `mRd64 (data + 0#64)` in `leanTcInferProjParamsLoop`
provably uninhabited (`False`)! This proves mathematically why `TcLowerDeepInferFramed` is
strictly necessary for all `5` `ScopedObjVec`/`ScopedU64Vec` loop proofs. -/
theorem tcLowerDeepInv_unframed_vec_obstruction
    {env lkenv tc inv den} {k Δ lps} {data : BitVec 64} {m0 : Mem 64}
    (hm0 : inv Δ lps k m0) (habsent : m0[data]? = none) :
    let Γadv : Env := fun nm _ bs _ _ Q' _ =>
      if nm = "lk_tc_whnf" then
        if h : bs = [i64] then (h ▸ Q') (0#64, ()) m0 else False
      else False
    TcWhnfHyp env lkenv tc inv den Γadv k Δ lps ∧
    (∀ (cont : BitVec 64 → Mem 64 → Prop), ¬ mRd64 (data + 0#64) cont m0) := by
  refine ⟨fun _ _ _ hQ => ?_, fun cont ⟨v, R, hcell, _⟩ => ?_⟩
  · simp only [↓reduceIte, ↓reduceDIte]; exact hQ 0#64 m0 hm0 fun h0 => (h0 rfl).elim
  · rw [BitVec.add_zero] at hcell
    obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hcell
    have hmem : data ∈ m1 := by
      have h1' : m1 = (scalarToBytes i64 v).At data := h1.symm
      rw [h1', mem_At_iff, scalarToBytes_length]
      exact ⟨0, by decide, by simp⟩
    have hnm2 : data ∉ m2 := fun h2 =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd data)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem, h2⟩)
    have hget : m0[data]? = some (m1[data]'hmem) := by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hnm2, Std.ExtHashMap.getElem?_eq_some_getElem hmem]; rfl
    rw [habsent] at hget; cases hget

end


/-! ## 7. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 inst1_app_sound_of_lower
#assert_std3 inst1_let_sound_of_lower
#assert_std3 infer_const_realizes_of_lower
#assert_std3 infer_app_io_framed_of_lower
#assert_std3 infer_proj_framed_of_lower
#assert_std3 tcLowerDeepInferFramed_of_lower
#assert_std3 tcLowerDeepInv_unframed_vec_obstruction

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWp
