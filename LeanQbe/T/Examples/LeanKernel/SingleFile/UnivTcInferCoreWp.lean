/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpPi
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
   - `infer_const_realizes_of_lower` (`leanTcInferConstantSpec` + `leanTcCheckLevelsLoop`,
     with `LkHeapExt`-advancing `checkLevel_ok` and concrete `LiveExprIn` for `instLParams_ok`).
2. **Remaining Hardened Cyclic Loop Proofs**:
   - `infer_app_io_framed_of_lower` (`leanTcInferAppSpec` `io = true` + `collectAppArgsSpec` +
     `leanTcInferAppLoop`),
   - `infer_proj_framed_of_lower` (`leanTcInferProjSpec` + `leanTcInferProjAfterArgs` +
     `leanTcInferProjParamsLoop` + `leanTcInferProjFieldsLoop`, with `ConsumeToOwnedH` `mkProj_ok`).
3. **Master `8/8` Wave-C Target (`tcLowerDeepInferFramed_of_lower`)**:
   exposes `TcLowerDeepInferFramed` directly from `TcInferCicMeta` + `TcEnvProjMeta` +
   `TcInferLowerExt` with exact `LkWorklistDropOomSafe` RC ownership (`BorrowStepH`/`FreshOwnedH`),
   byte-capacity `capB`-tracked `u64VecMem`, and `CtorGetValid`!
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBinders
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpPi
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

private theorem liveFootprintH_roots {H0 H : LkHeapMap} {S0 : BitVec 64 → Prop}
    {xs : List (BitVec 64)} (hlf0 : LiveFootprintH H0 S0) (hle : LkHeapLeOn S0 H0 H)
    (hnd : LkHeapNoDanglingH H) (hxs : ∀ x ∈ xs, LiveAnyIn H x) :
    LiveFootprintH H (withRoots H S0 xs) :=
  withRoots_live hnd (liveFootprintH_of_leOn hle (fun _ hp => hp) hlf0).2 hxs

private theorem freshOwnedH_of_ext_left {invBase : LkHeapMap → BitVec 64 → Prop}
    {H0 H1 H2 : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hext : LkHeapExt H0 H1) (hf : FreshOwnedH invBase H1 H2 S r) :
    FreshOwnedH invBase H0 H2 S r :=
  ⟨borrowStepH_trans (borrowStepH_of_heapExt hext) hf.1, hf.2.1,
   fun Sc hs1 hs2 hlf hSc hhs hSafe =>
     hf.2.2 Sc hs1 hs2 (liveFootprintH_of_leOn hext.1.to_on (fun _ _ => trivial) hlf) hSc hhs
       (lkHandlesSafeR_mono_ext hext hSafe)⟩

private theorem listRel_denExpr_mono_on {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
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

/-! ## 1. `inst1_app_sound` & `inst1_let_sound` (`lk_expr_instantiate1`) -/

public section

/-- **Hardened Framed Proof (`inst1_app_sound`)**: discharges `lk_expr_instantiate1` for
dependent application typing with `BorrowStepH`/`FreshOwnedH` and `structLooseBVarRange = 0`. -/
theorem inst1_app_sound_of_lower {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {H ext head Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m S Q F}
    (hlf : LiveFootprintH H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hfb : den.expr H fb bodyE) (harg : den.expr H arg aE)
    (hbvrPi : (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0)
    (hbvrA : aE.structLooseBVarRange = 0)
    (hpi : TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B'))
    (hf' : TrExprS env lkenv lps Δ fE f') (ha' : TrExprS env lkenv lps Δ aE a')
    (hfT : env.HasType lps.length Δ.toVCtx f' (.forallE A' B'))
    (haT : env.HasType lps.length Δ.toVCtx a' A2')
    (hconv : env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u))
    (hQ : ∀ res H' m', BorrowStepH invBase S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → FreshOwnedH invBase H H' S res ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) res) →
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
  exact hl.inst1_ok H ext head Δ lps k fb arg bodyE aE m S F Q hlf hm hfb harg
    fun res H' m' hb hm' hres => hQ res H' m' hb hm' fun hr0 =>
      let ⟨hf, hd⟩ := hres hr0
      ⟨hf, _, .app f' a', B'.inst a' 0, uR, hd, hbvrRes,
        .app hf' ha' hfT haA' huA' htrInst, .app hf' ha', htrInst, .app hfT haA', hBRU⟩

/-- **Hardened Framed Proof (`inst1_let_sound`)**: discharges `lk_expr_instantiate1` for
let-body ζ-reduction with `BorrowStepH`/`FreshOwnedH` and `structLooseBVarRange = 0`. -/
theorem inst1_let_sound_of_lower {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {H ext head Δ lps k lb lv nm ty val body nd e' A m S Q F}
    (hlf : LiveFootprintH H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hlb : den.expr H lb body) (hlv : den.expr H lv val)
    (hbvr : (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0)
    (hlet : TrExprS env lkenv lps Δ (.letE nm ty val body nd) e')
    (heT : env.HasType lps.length Δ.toVCtx e' A)
    (hQ : ∀ res H' m', BorrowStepH invBase S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → FreshOwnedH invBase H H' S res ∧
        ∃ r', denVOfClosed env lkenv lps (den.expr H') Δ res r' ∧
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
  exact hl.inst1_ok H ext head Δ lps k lb lv body val m S F Q hlf hm hlb hlv
    fun res H' m' hb hm' hres => hQ res H' m' hb hm' fun hr0 =>
      let ⟨hf, hd⟩ := hres hr0
      ⟨hf, e', ⟨_, hd, hbvrRes, htrInst⟩, heT⟩

end

/-! ## 2. `infer_const` (`leanTcInferConstantSpec` + `leanTcCheckLevelsLoop`) -/

private theorem checkLevelsLoop_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext) (hext : ExtSub Γext Γc)
    {H0 ext head k Δ lps} {F : Mem 64 → Prop} {onOk : Mem 64 → Prop} {Q : Post tExpE}
    (hFail : ∀ ec H' m', LkHeapExt H0 H' → (invH H' ext head Δ lps k ⋆ F) m' →
      Q (false, 0#64, ec, ()) m') :
    ∀ (ls : List LkLevel) (cur : BitVec 64) (H : LkHeapMap) (m : Mem 64),
      LkHeapExt H0 H → (invH H ext head Δ lps k ⋆ F) m → hl.denLvls H cur ls →
      (∀ H' us' m', LkHeapExt H H' → (invH H' ext head Δ lps k ⋆ F) m' →
        lkLevelsToVLevels lps ls = some us' → onOk m') →
      leanTcCheckLevelsLoop Γc tc onOk Q (ls.length + 1) cur m
  | [], cur, H, m, _, hm, hd, hok => by
    dsimp only [leanTcCheckLevelsLoop]
    have hnot : ¬ (cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64) := fun h => by
      obtain ⟨_, _, hcons⟩ := (hl.denLvls_cons_iff H cur [] hd).mp h; cases hcons
    rw [ite_eq_right hnot]; exact hok H [] m (LkHeapExt.refl H) hm rfl
  | u :: rest, cur, H, m, hext0, hm, hd, hok => by
    dsimp only [leanTcCheckLevelsLoop]
    have hcons : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64 :=
      (hl.denLvls_cons_iff H cur (u :: rest) hd).mpr ⟨u, rest, rfl⟩
    rw [ite_eq_left hcons]
    ecallI hext hl.listHead_ok H ext head Δ lps k cur m F _ hm (Or.inl ⟨u, rest, hd⟩)
      fun hdP m1 hm1 hhd _ => ?_
    have hdu : den.level H hdP u := hhd u rest hd
    ecallI hext hl.checkLevel_ok H ext head Δ lps k hdP u m1 F _ hm1 hdu
      fun ok H2 m2 hext2 hm2 hchk => ?_
    have hext02 : LkHeapExt H0 H2 := LkHeapExt.trans hext0 hext2
    dsimp only
    by_cases h0 : ok = 0#32
    · rw [ite_eq_left h0]
      exact framedErrCode hl hext hm2 fun ec H3 m3 hext3 hm3 =>
        hFail ec H3 m3 (LkHeapExt.trans hext02 hext3) hm3
    · rw [ite_eq_right h0]
      obtain ⟨u', hu'⟩ := hchk h0
      have hd2 := hl.denLvls_mono_on hext2.1.to_on (heapClosed_true H) trivial hd
      ecallI hext hl.listTail_ok H2 ext head Δ lps k cur u rest m2 F _ hm2 hd2
        fun tl m3 hm3 hdtl => ?_
      exact checkLevelsLoop_framed hl hext hFail rest tl H2 m3 hext02 hm3 hdtl
        fun H' rest' m' hext' hm' hrest' =>
          hok H' (u' :: rest') m' (LkHeapExt.trans hext2 hext') hm'
            (by simp [lkLevelsToVLevels, hu', hrest'])

public section

/-- **Hardened Framed Proof (`infer_const_realizes`)**: walks `leanTcInferConstantSpec` and
`leanTcCheckLevelsLoop` end-to-end with `BorrowStepH`/`FreshOwnedH`, `LkHeapExt`-advancing
`checkLevel_ok` (`[R2-P0-5]`), concrete `LiveExprIn` on `instLParams_ok` (`[R2-P1-1]`),
`CtorGetValid`, and `structLooseBVarRange = 0`! -/
theorem infer_const_realizes_of_lower {env lkenv tc rt invH invBase den Γext}
    (heP : TcEnvProjMeta env lkenv)
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e nm ls io m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (hlf : LiveFootprintH H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e (.const nm ls))
    (hpre : TcInferPre env lkenv lps Δ io (.const nm ls))
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → FreshOwnedH invBase H H' S r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferConstantSpec]
  refine framedTcStPool hl hm ?_
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.const nm ls) 0#32 m F _ hm hde (Or.inl rfl)
    fun nmP m1 hm1 _ _ hnm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdNm : den.name H nmP nm := hnm rfl nm ls rfl
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.const nm ls) 1#32 m1 F _ hm1 hde (Or.inr rfl)
    fun lsP m2 hm2 _ _ _ hls _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hdLs : hl.denLvls H lsP ls := hls rfl nm ls rfl
  refine framedTcFindCinfo hl hext hm2 hdNm fun ci H3 m3 hext3 hm3 hci => ?_
  have hde3 := hl.denExpr_mono_on hext3.1.to_on (heapClosed_true H) trivial hde
  have hdNm3 := hl.denName_mono_on hext3.1.to_on (heapClosed_true H) trivial hdNm
  have hdLs3 := hl.denLvls_mono_on hext3.1.to_on (heapClosed_true H) trivial hdLs
  have hFail3 : ∀ ec H' m', LkHeapExt H3 H' → (invH H' ext head Δ lps k ⋆ F) m' →
      Q (false, 0#64, ec, ()) m' := fun ec H' m' hext' hm' =>
    hQ false 0#64 ec H' m' (borrowStepH_of_heapExt (LkHeapExt.trans hext3 hext')) hm'
      fun hc => by cases hc
  dsimp only [leanTcInferConstAfterCi]
  by_cases hci0 : ci = 0#64
  · rw [ite_eq_left hci0]
    exact framedFail hl hext hm3 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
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
      exact framedFail hl hext hm6 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
        (Or.inr (hl.denName_liveAny hdNm3)) hFail3
    · rw [ite_eq_right hlenNe]
      have hlen : ls.length = cinfo.toConstantVal.levelParams.length := by
        have heq : np = nl := Decidable.of_not_not hlenNe
        rw [← hnl ls hdLs3, ← heq, hnp _ hdPs]
      have hinstTy : ∀ H7 us' m7, LkHeapExt H3 H7 → (invH H7 ext head Δ lps k ⋆ F) m7 →
          lkLevelsToVLevels lps ls = some us' →
          cCall1 Γc "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
          cCall1 Γc "lk_expr_instantiate_lparams" t5 i64 (rt, hl.pool, cty, psP, lsP, ())
            (fun res => mAdoptExpr Γc tc res (fun ec m' => Q (false, 0#64, ec, ()) m')
              (fun v m' => Q (true, v, 0#32, ()) m'))) m7 := fun H7 us' m7 hext37 hm7 hus' => by
        have hext07 : LkHeapExt H H7 := LkHeapExt.trans hext3 hext37
        have hdCi7 := hl.denCInfo_mono_on hext37.1.to_on (heapClosed_true H3) trivial hdCi
        have hdPs7 := hl.denLps_mono_on hext37.1.to_on (heapClosed_true H3) trivial hdPs
        have hdLs7 := hl.denLvls_mono_on hext37.1.to_on (heapClosed_true H3) trivial hdLs3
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
        have hH7 : hl.invHeap H7 := by
          obtain ⟨m7a, _, _, _, h7a, _⟩ := sep_iff.mp hm7
          exact hl.invH_heap H7 ext head Δ lps k m7a h7a
        have ⟨hred, hdep⟩ := hl.denCInfo_levels_wf hH7 hdCi7
        have hoff := hl.denLvls_offset_lt hH7 hdLs7
        have hlf7 : LiveFootprintH H7 S :=
          liveFootprintH_of_leOn hext07.1.to_on (fun _ _ => trivial) hlf
        ecallI hext hl.cinfoType_ok H7 ext head Δ lps k ci cinfo m7 F _ hm7 hdCi7
          fun cty m8 hm8 hdCty => ?_
        ecallI hext hl.instLParams_ok H7 ext head Δ lps k cty psP lsP cinfo.toConstantVal.type
          cinfo.toConstantVal.levelParams ls us' m8 S F _ hlf7 hm8 hdCty hdPs7 hdLs7 hus' hred
          hdep hoff fun res H9 m9 hb9 hm9 hres => ?_
        refine framedAdoptExpr hl hext hm9
          (fun ec H10 m10 hext10 hm10 =>
            hQ false 0#64 ec H10 m10
              (borrowStepH_trans (borrowStepH_of_heapExt hext07)
                (borrowStepH_trans hb9 (borrowStepH_of_heapExt hext10))) hm10
              fun hc => by cases hc) fun hr0 => ?_
        obtain ⟨hf9, hdRes9⟩ := hres hr0
        have hH9 : hl.invHeap H9 := by
          obtain ⟨m9a, _, _, _, h9a, _⟩ := sep_iff.mp hm9
          exact hl.invH_heap H9 ext head Δ lps k m9a h9a
        have hlpsEq : lps = hl.lpsDecl := by
          obtain ⟨m9a, _, _, _, h9a, _⟩ := sep_iff.mp hm9
          exact hl.invH_lps H9 ext head Δ lps k m9a h9a
        have hdRaw : den.expr H9 res (lkExprInstantiateLParamsRaw cinfo.toConstantVal.type
            cinfo.toConstantVal.levelParams ls) :=
          hl.den_levelEquiv H9 res _ _ hH9 hdRes9 (hlpsEq ▸ hleEquiv)
        have hf09 := freshOwnedH_of_ext_left hext07 hf9
        exact hQ true res 0#32 H9 m9 hf09.1 hm9 fun _ =>
          ⟨hf09, _, .const (lkNameToVName nm) us', vc.type.instL us', uTy.inst us', hdRaw, hbvrRaw,
            .const hfind hvc hus' husUvars htrRaw, .const hus', htrRaw,
            VEnv.HasType.const hvc husUvars hwfU, htySort⟩
      cases io
      · simp only [↓reduceIte]
        have hRunLvls : ∀ mx, (invH H3 ext head Δ lps k ⋆ F) mx →
            ∃ n, leanTcCheckLevelsLoop Γc tc _ Q n lsP mx := fun mx hmx =>
          ⟨ls.length + 1,
            checkLevelsLoop_framed hl hext hFail3 ls lsP H3 mx (LkHeapExt.refl H3) hmx hdLs3
              fun H7 us' m' hext37 hm' hus' => hinstTy H7 us' m' hext37 hm' hus'⟩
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
                exact framedFail hl hext hm10 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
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
            exact framedFail hl hext hm7 (Or.inr (hl.denExpr_liveAny hde3)) (Or.inl rfl)
              (Or.inr (hl.denName_liveAny hdNm3)) hFail3
          · rw [ite_eq_right hds0]; exact hChkDef m7 hm7
        · rw [ite_eq_right hisu]; exact hChkDef m7 hm7
      · simp only [Bool.true_eq_false, ↓reduceIte]
        obtain ⟨_, _, htrC, _⟩ := hpre rfl
        cases htrC with | const hus' => exact hinstTy H3 _ m6 (LkHeapExt.refl H3) hm6 hus'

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

private theorem vExpr_apps_hasType_peel {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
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

private theorem inferAppLoop_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (hext : ExtSub Γext Γc)
    {H0 ext0 head k Δ lps e data nargs fE aE hdE args ptrs hd' args'} {capB : Nat}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop} {Q : Post tExpE}
    (hlf0 : LiveFootprintH H0 S0) (hHead0 : S0 head) (hPtrsS0 : ∀ p ∈ ptrs, S0 p)
    (hEnsurePi : TcEnsurePiHypH env lkenv tc invH invBase den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext0 head Δ lps k ⋆ F0) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) r) →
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
      OwnedStateH invBase S0 H0 H [fType] →
      (invH H (allocMapAdd ext0 data nargs capB) head Δ lps k ⋆
        u64VecMem data nargs nargs capB ptrs ⋆ F0) m →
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
    intro H i j fType fTypeE Ti ui m hlt hji hle hOS hm hrelP hdFt hbvrFt htrTi happT hTiU hlast
    dsimp only [leanTcInferAppLoop]
    have hClean : ∀ H' ft res (ret : Option (BitVec 64)) m',
        OwnedStateRetH invBase S0 H0 H' [ft] ret → (res.1 = true → ret = some res.2.1) →
        (invH H' (allocMapAdd ext0 data nargs capB) head Δ lps k ⋆
          u64VecMem data nargs nargs capB ptrs ⋆ F0) m' →
        (∀ H'', LkHeapLeOn (withRoots H' S0 ret.toList) H' H'' →
          res.1 = true → TcInferPostClosed env lkenv lps (den.expr H'') Δ (.app fE aE) res.2.1) →
        cDec Γc rt ft
          (cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q res m'')) m' :=
      fun H' ft ⟨ok, v, err, ⟨⟩⟩ ret m' hOS' hretEq hm' hok => by
        refine framedDecOwned hl hext hlf0 (Or.inr hHead0) (sep_reassoc_r hm') hOS'
          fun H1 m1 hle1 hOS1 hm1 => ?_
        ecallI hext hl.u64VecFree_ok H1 ext0 head Δ lps k data nargs nargs capB ptrs m1 F0 _ hnone
          (sep_reassoc_l hm1) fun m2 hm2 => ?_
        refine hQ ok v err H1 m2 ⟨hOS1.1, hOS1.2.1⟩ hm2 fun hokT => ?_
        have ⟨hwf1, hnd1, _⟩ := invH_wf_sep hl hm2
        have hretSome := hretEq hokT
        subst hretSome
        exact ⟨ownedStateRetH_finish hlf0 hwf1 hnd1 hOS1, hok H1 hle1 hokT⟩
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
      ecallI hext hl.tag_ok H (allocMapAdd ext0 data nargs capB) head Δ lps k fType fTypeE m _ _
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
        ecallI hext hl.ctorGet_ok H (allocMapAdd ext0 data nargs capB) head Δ lps k fType
          (.forallE nm domE bodyE bi) 2#32 m1 _ _ hm1 hdFt (Or.inr (Or.inr rfl))
          fun bP m2 hm2 _ _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        have hdB : den.expr H bP bodyE := hbP rfl nm domE bodyE bi rfl
        ecallI hext hl.inc_ok H (allocMapAdd ext0 data nargs capB) head Δ lps k bP m2 _ _ hm2
          (hl.denExpr_liveAny hdB) fun H3 m3 hext3 hfrB hm3 => ?_
        have hdB3 := hl.denExpr_mono_on hext3.1.to_on (heapClosed_true H) trivial hdB
        have hrelP3 := listRel_denExpr_mono_on hl hext3.1.to_on (heapClosed_true H)
          (fun _ _ => trivial) hrelP
        have hOS3 : OwnedStateH invBase S0 H0 H3 [fType, bP] :=
          ownedStateH_push_fresh (loc1 := [fType]) (loc2 := []) hOS (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) (hfrB (withRoots H S0 [fType]))
        refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm3 hOS3
          fun H4 m4 hle4 hOS4 hm4 => ?_
        have hdB4 := hl.denExpr_mono_on hle4 (withRoots_closed H3 S0 _)
          (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdB3
        have hrelP4 := listRel_denExpr_mono_on hl hle4 (withRoots_closed H3 S0 _)
          (fun _ hp => withRoots_left (hPtrsS0 _ hp)) hrelP3
        exact ih H4 (i + 1#64) j bP bodyE (Bt.inst args'[i.toNat] 0) uBt m4
          (by omega) (by omega) (by omega) hOS4 (sep_reassoc_l hm4) hrelP4
          hdB4 hbvrB htrNext happNext hNextU fun _ =>
            ⟨At, Bt, uAt, by simpa [hi1Nat] using happT, by simpa [hi1Nat] using haAt, hAtU,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
      · rw [ite_eq_right ht7]
        have hijSub : (i - j).toNat = i.toNat - j.toNat :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr hji)
        have ⟨_, hndH, _⟩ := invH_wf_sep hl hm1
        have hlfCur : LiveFootprintH H (withRoots H S0 [fType]) :=
          liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
            rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hdFt
        ecallI hext hl.instRev_ok H (allocMapAdd ext0 data nargs capB) head Δ lps k fType fTypeE
          data nargs nargs capB ptrs args j (i - j) m1 (withRoots H S0 [fType]) F0 _ hlfCur
          (sep_reassoc_l hm1) hdFt hrelP (by omega) fun instRaw H2 m2 hb2 hm2 hinst => ?_
        have hOS2b := ownedStateRetH_borrow hOS (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb2
        have hrelP2 := listRel_denExpr_mono_on hl hb2.1 (withRoots_closed H S0 [fType])
          (fun _ hp => withRoots_left (hPtrsS0 _ hp)) hrelP
        refine framedAdoptExpr hl hext (sep_reassoc_r hm2)
          (fun ec H3 m3 hext3 hm3 =>
            hClean H3 fType (false, 0#64, ec, ()) none m3 (ownedStateRetH_heapExt hOS2b hext3)
              (fun hc => by cases hc) (sep_reassoc_l hm3) fun _ _ hc => by cases hc)
          fun hinst0 => ?_
        obtain ⟨hfInst, hdInst2'⟩ := hinst hinst0
        have hdInst2 : den.expr H2 instRaw (fTypeE.instantiatePure 0
            ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
          simpa [hijSub] using hdInst2'
        have hOS2 : OwnedStateH invBase S0 H0 H2 [fType, instRaw] :=
          ownedStateH_push_fresh (loc1 := [fType]) (loc2 := []) hOS (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) hfInst
        have hinstBvr : (fTypeE.instantiatePure 0
            ((args.drop j.toNat).take (i.toNat - j.toNat)) true).structLooseBVarRange = 0 := by
          refine Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (off := 0) ?_ ?_)
          · intro a ha; exact hargsBvr a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
          · simp only [Nat.zero_add, List.length_take, List.length_drop]; omega
        refine framedDecOwned hl hext hlf0 (Or.inr hHead0) (sep_reassoc_r hm2) hOS2
          fun H3 m3 hle3 hOS3 hm3 => ?_
        have hdInst3 := hl.denExpr_mono_on hle3 (withRoots_closed H2 S0 _)
          (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdInst2
        have hrelP3 := listRel_denExpr_mono_on hl hle3 (withRoots_closed H2 S0 _)
          (fun _ hp => withRoots_left (hPtrsS0 _ hp)) hrelP2
        have ⟨_, hnd3, _⟩ := invH_wf_sep hl hm3
        have hlfCur3 : LiveFootprintH H3 (withRoots H3 S0 [instRaw]) :=
          liveFootprintH_roots hlf0 hOS3.1 hnd3 fun x hx => by
            rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hdInst3
        refine framedEnsurePi hl hext hEnsurePi (S := withRoots H3 S0 [instRaw]) hlfCur3
          (withRoots_left hHead0) hm3 ⟨_, hdInst3, hinstBvr, htrTi⟩ hTiU
          (fun ec H4 m4 hb4 hm4 =>
            hClean H4 instRaw (false, 0#64, ec, ()) none m4
              (ownedStateRetH_borrow hOS3 (fun _ => withRoots_left)
                (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb4)
              (fun hc => by cases hc) (sep_reassoc_l hm4) fun _ _ hc => by cases hc)
          (fun pi nm domE bodyE bi Ap Bp H4 m4 hfPi hm4 hdpi hbvrPi htrPi hdeq => ?_)
        have hOS4 : OwnedStateH invBase S0 H0 H4 [instRaw, pi] :=
          ownedStateH_push_fresh (loc1 := [instRaw]) (loc2 := []) hOS3 (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) hfPi
        have hrelP4 := listRel_denExpr_mono_on hl hfPi.1.1 (withRoots_closed H3 S0 [instRaw])
          (fun _ hp => withRoots_left (hPtrsS0 _ hp)) hrelP3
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
        refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm4 hOS4
          fun H5 m5 hle5 hOS5 hm5 => ?_
        have hdpi5 := hl.denExpr_mono_on hle5 (withRoots_closed H4 S0 _)
          (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdpi
        have hrelP5 := listRel_denExpr_mono_on hl hle5 (withRoots_closed H4 S0 _)
          (fun _ hp => withRoots_left (hPtrsS0 _ hp)) hrelP4
        ecallI hext hl.ctorGet_ok H5 (allocMapAdd ext0 data nargs capB) head Δ lps k pi
          (.forallE nm domE bodyE bi) 2#32 m5 _ _ hm5 hdpi5 (Or.inr (Or.inr rfl))
          fun bP m6 hm6 _ _ _ _ _ _ _ _ _ hbP _ _ _ _ _ _ _ => ?_
        have hdB5 : den.expr H5 bP bodyE := hbP rfl nm domE bodyE bi rfl
        ecallI hext hl.inc_ok H5 (allocMapAdd ext0 data nargs capB) head Δ lps k bP m6 _ _ hm6
          (hl.denExpr_liveAny hdB5) fun H7 m7 hext7 hfrB hm7 => ?_
        have hdB7 := hl.denExpr_mono_on hext7.1.to_on (heapClosed_true H5) trivial hdB5
        have hrelP7 := listRel_denExpr_mono_on hl hext7.1.to_on (heapClosed_true H5)
          (fun _ _ => trivial) hrelP5
        have hOS7 : OwnedStateH invBase S0 H0 H7 [pi, bP] :=
          ownedStateH_push_fresh (loc1 := [pi]) (loc2 := []) hOS5 (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) (hfrB (withRoots H5 S0 [pi]))
        refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm7 hOS7
          fun H8 m8 hle8 hOS8 hm8 => ?_
        have hdB8 := hl.denExpr_mono_on hle8 (withRoots_closed H7 S0 _)
          (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdB7
        have hrelP8 := listRel_denExpr_mono_on hl hle8 (withRoots_closed H7 S0 _)
          (fun _ hp => withRoots_left (hPtrsS0 _ hp)) hrelP7
        exact ih H8 (i + 1#64) i bP bodyE (Bp.inst args'[i.toNat] 0) uBp m8
          (by omega) (by omega) (by omega) hOS8 (sep_reassoc_l hm8) hrelP8 hdB8 hbvrB htrNext
          happNext hNextU fun _ =>
            ⟨Ap, Bp, uAp, by simpa [hi1Nat] using happPi, by simpa [hi1Nat] using haAp, hApU,
              by simp only [hi1Nat, Nat.add_sub_cancel]⟩
    · rw [ite_eq_right hltN]
      have hiEq : i.toNat = nargs.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltN))
        omega
      have hnjSub : (nargs - j).toNat = nargs.toNat - j.toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
      have ⟨_, hndH, _⟩ := invH_wf_sep hl (sep_reassoc_r hm)
      have hlfCur : LiveFootprintH H (withRoots H S0 [fType]) :=
        liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
          rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hdFt
      ecallI hext hl.instRev_ok H (allocMapAdd ext0 data nargs capB) head Δ lps k fType fTypeE data
        nargs nargs capB ptrs args j (nargs - j) m (withRoots H S0 [fType]) F0 _ hlfCur hm hdFt
        hrelP (by omega) fun resRaw H1 m1 hb1 hm1 hres => ?_
      have hOS1b := ownedStateRetH_borrow hOS (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb1
      refine framedAdoptExpr hl hext (sep_reassoc_r hm1)
        (fun ec H2 m2 hext2 hm2 =>
          hClean H2 fType (false, 0#64, ec, ()) none m2 (ownedStateRetH_heapExt hOS1b hext2)
            (fun hc => by cases hc) (sep_reassoc_l hm2) fun _ _ hc => by cases hc)
        fun hres0 => ?_
      obtain ⟨hfRes, hdRes1'⟩ := hres hres0
      have hdRes1 : den.expr H1 resRaw (fTypeE.instantiatePure 0
          ((args.drop j.toNat).take (i.toNat - j.toNat)) true) := by
        simpa [hiEq, hnjSub] using hdRes1'
      have hOS1 : OwnedStateRetH invBase S0 H0 H1 [fType] (some resRaw) :=
        ownedStateH_to_ret hOS (fun _ => withRoots_left) (fun _ hx => withRoots_mem hx) hfRes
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
      refine hClean H1 fType (true, resRaw, 0#32, ()) (some resRaw) m1 hOS1 (fun _ => rfl) hm1
        fun H2 hle2 _ => ?_
      have hdRes2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 [resRaw])
        (withRoots_mem List.mem_cons_self) hdRes1
      exact ⟨_, .app (VExpr.apps hd' aInit') aLast', Ti, ui, hdRes2, hresBvr,
        .app htrF htrA hfT haT huAf (hTiEq ▸ htrTi), .app htrF htrA, htrTi, happT, hTiU⟩

public section

/-- **Hardened Framed Proof (`infer_app_io_realizes`)**: walks `leanTcInferAppSpec` (`io = true`),
`collectAppArgsSpec`, and `leanTcInferAppLoop` end-to-end with exact `LkWorklistDropOomSafe` RC
ownership (`BorrowStepH`/`FreshOwnedH`), byte-capacity `capB`-tracked `u64VecMem`, `CtorGetValid`,
and `structLooseBVarRange = 0`! -/
theorem infer_app_io_framed_of_lower {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e fE aE m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (hlf : LiveFootprintH H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e (.app fE aE))
    (hbvr : (LkExpr.app fE aE).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ true (.app fE aE))
    (hInferCore : ∀ {H0 ext0 head0 e' eE' m' Q'} {S0 : BitVec 64 → Prop} {F' : Mem 64 → Prop},
      LiveFootprintH H0 S0 → (invH H0 ext0 head0 Δ lps k ⋆ F') m' → den.expr H0 e' eE' →
      eE'.structLooseBVarRange = 0 → TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err H' m'', BorrowStepH invBase S0 H0 H' → (invH H' ext0 head0 Δ lps k ⋆ F') m'' →
        (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
          TcInferPostClosed env lkenv lps (den.expr H') Δ eE' r) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False))
    (hEnsurePi : TcEnsurePiHypH env lkenv tc invH invBase den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → FreshOwnedH invBase H H' S r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferAppSpec]; simp only [Bool.true_eq_false, ↓reduceIte]
  have ⟨_, hnd0, hheadL⟩ := invH_wf_sep hl hm
  let S0 := withRoots H S [head, e]
  have hlf0 : LiveFootprintH H S0 := withRoots_live hnd0 hlf.2 fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hheadL
    · rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hde
  have hHead0 : S0 head := withRoots_mem List.mem_cons_self
  have hSe0 : S0 e := withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  refine framedCollectAppArgs hl hext hm hde (fun m1 hm1 => ?_)
    (fun data nargs capB hd ptrs hdE args m1 hnone hm1 hclP hsp hnargs hna hdHd hrelP => ?_)
  · simp only [↓reduceIte]
    refine framedFail hl hext (sep_reassoc_r hm1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H2 m2 hext2 hm2 => ?_
    ecallI hext hl.u64VecFree_ok H2 ext head Δ lps k 0#64 0#64 0#64 0 [] m2 F _
      (fun h => (h rfl).elim) (sep_reassoc_l hm2) fun m3 hm3 =>
        hQ false 0#64 ec H2 m3 (borrowStepH_of_heapExt hext2) hm3 fun hc => by cases hc
  · by_cases hhd0 : hd = 0#64
    · rw [ite_eq_left hhd0]
      refine framedFail hl hext (sep_reassoc_r hm1) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        fun ec H2 m2 hext2 hm2 => ?_
      ecallI hext hl.u64VecFree_ok H2 ext head Δ lps k data nargs nargs capB ptrs m2 F _ hnone
        (sep_reassoc_l hm2) fun m3 hm3 =>
          hQ false 0#64 ec H2 m3 (borrowStepH_of_heapExt hext2) hm3 fun hc => by cases hc
    · rw [ite_eq_right hhd0]
      obtain ⟨hShd, hPtrsS0⟩ := hclP S0 hlf0.1 hSe0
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
      refine cCall_intro (hInferCore (S0 := S0) hlf0
        (sep_reassoc_r hm1) hdHd hhdBvr (fun _ => ⟨hd', Thd, htrHd, hhdT⟩)
        fun okF fType errF H2 m2 hb2 hm2 hfType => ?_)
      have hdHd2 := hl.denExpr_mono_on hb2.1 hlf0.1 hShd hdHd
      have hrelP2 := listRel_denExpr_mono_on hl hb2.1 hlf0.1 hPtrsS0 hrelP
      dsimp only
      by_cases hok : okF = false
      · rw [ite_eq_left hok]
        ecallI hext hl.u64VecFree_ok H2 ext head Δ lps k data nargs nargs capB ptrs m2 F _ hnone
          (sep_reassoc_l hm2) fun m3 hm3 =>
            hQ false 0#64 errF H2 m3 (borrowStepH_anti (fun _ => withRoots_left) hb2) hm3
              fun hc => by cases hc
      · rw [ite_eq_right hok]
        obtain ⟨hfFt, ftE, hdChk, T0, u0, hdFt, hftBvr, _, htrHdChk, htrT0, hhdChkT0, hT0U⟩ :=
          hfType (bool_ne_false hok)
        have hH2 : hl.invHeap H2 := by
          obtain ⟨m2a, _, _, _, h2a, _⟩ := sep_iff.mp hm2
          exact hl.invH_heap H2 _ head Δ lps k m2a h2a
        have hdeqHd := hmC.tr_defeq hwf ⟨H2, hH2, hdHd2⟩ htrHdChk htrHd hhdChkT0
        have hhd'T0 : env.HasType lps.length Δ.toVCtx hd' T0 := hdeqHd.symm.trans hdeqHd
        exact ⟨nargs.toNat + 1,
          inferAppLoop_framed hl hmC hext hlf0 hHead0 hPtrsS0 hEnsurePi
            (fun ok r err H' m' hb' hm' hok' =>
              hQ ok r err H' m' (borrowStepH_anti (fun _ => withRoots_left) hb') hm' fun h =>
                let ⟨hf, hp⟩ := hok' h; ⟨freshOwnedH_anti (fun _ => withRoots_left) hf, hp⟩)
            hnone hsp hnargs hna hargsBvr hrelT htrHd hpeel (nargs.toNat + 1) H2 0#64 0#64 fType
            ftE T0 u0 m2 (by simp) (Nat.le_refl _) (Nat.zero_le _)
            (freshOwnedH_to_ownedStateH hfFt) (sep_reassoc_l hm2) hrelP2 hdFt
            (by omega) (by simpa [lkExpr_instantiatePure_nil] using htrT0)
            (by simpa [VExpr.apps] using hhd'T0) hT0U fun h0 => by cases h0⟩

end

/-! ## 4. `infer_proj` (`leanTcInferProjSpec` + `ParamsLoop` + `FieldsLoop`) -/

private theorem isRecProjApp_hasType {env U Γ I ls params idxs e' isRec nfields curIdx s projE dom}
    (h : IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE dom) :
    env.HasType U Γ projE dom := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩; exact hT

private theorem inferProjFieldsLoop_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) (hext : ExtSub Γext Γc)
    {H0 ext head k Δ lps e sname pe idx sn peE iv cNm cv cci ls' params' pe' eTy uTy rFields tail}
    {S0 : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hlf0 : LiveFootprintH H0 S0) (hHead0 : S0 head) (hSe : S0 e) (hSsn : S0 sname) (hSpe : S0 pe)
    (hWhnf : TcWhnfHypH env lkenv tc invH invBase den Γc k Δ lps)
    (hClean : ∀ H' r res (ret : Option (BitVec 64)) m',
      OwnedStateRetH invBase S0 H0 H' (r :: tail) ret → (res.1 = true → ret = some res.2.1) →
      (invH H' ext head Δ lps k ⋆ F) m' →
      (∀ H'', LkHeapLeOn (withRoots H' S0 ret.toList) H' H'' →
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
      idx.toNat - i.toNat < n → i.toNat ≤ idx.toNat →
      OwnedStateH invBase S0 H0 H (r :: tail) → (∀ x ∈ tail, LiveAnyIn H x) →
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
    intro H i r r' uR m hlt hle hOS htailL hm hde hdSn hdPe hdr hrU hpref
    dsimp only [leanTcInferProjFieldsLoop]
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact hl.invH_ctx_wf H _ head Δ lps k m1 h1
    have hrLive : LiveAnyIn H r := let ⟨_, hd, _, _⟩ := hdr; hl.denExpr_liveAny hd
    have ⟨_, hndH, _⟩ := invH_wf_sep hl hm
    have hlfCur : LiveFootprintH H (withRoots H S0 (r :: tail)) :=
      liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrLive
        · exact htailL x hx
    by_cases hltI : i.ult idx = true
    · rw [ite_eq_left hltI]
      have hiLt : i.toNat < idx.toNat := BitVec.ult_iff_toNat_lt.mp hltI
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := idx.isLt; omega)]
      refine framedWhnf hl hext hWhnf (S := withRoots H S0 (r :: tail)) hlfCur
        (withRoots_left hHead0) hm hdr hrU
        (fun ec H1 m1 hb1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) none m1
            (ownedStateRetH_borrow hOS (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb1)
            (fun hc => by cases hc) hm1 fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hfWr hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hOS1 : OwnedStateH invBase S0 H0 H1 (r :: wr :: tail) :=
        ownedStateH_push_fresh (loc1 := [r]) (loc2 := tail) hOS (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfWr
      have hde1 := hl.denExpr_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSe) hde
      have hdSn1 := hl.denName_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSsn) hdSn
      have hdPe1 := hl.denExpr_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSpe) hdPe
      have htailL1 : ∀ x ∈ tail, LiveAnyIn H1 x := fun x hx =>
        liveAnyIn_mono_on hfWr.1.1 (withRoots_mem (List.mem_cons_of_mem _ hx)) (htailL x hx)
      refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm1 hOS1 fun H2 m2 hle2 hOS2 hm2 => ?_
      have hde2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSe) hde1
      have hdSn2 := hl.denName_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSsn) hdSn1
      have hdPe2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSpe) hdPe1
      have hdWr2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _)
        (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdWr
      have htailL2 : ∀ x ∈ tail, LiveAnyIn H2 x := fun x hx =>
        liveAnyIn_mono_on hle2
          (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) (htailL1 x hx)
      ecallI hext hl.tag_ok H2 ext head Δ lps k wr wrE m2 F _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext hm3 (Or.inr (hl.denExpr_liveAny hde2)) (Or.inl rfl)
          (Or.inr (hl.denName_liveAny hdSn2)) fun ec H4 m4 hext4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) none m4 (ownedStateRetH_heapExt hOS2 hext4)
              (fun hc => by cases hc) hm4 fun _ _ hc => by cases hc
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
          hm3 hdWr2 (Or.inr (Or.inr rfl))
          fun bodyP m4 hm4 hclBody _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        have hdBody2 : den.expr H2 bodyP bodyE := hbp rfl nm domE bodyE bi rfl
        have hBodyIn2 : withRoots H2 S0 (wr :: tail) bodyP :=
          hclBody (withRoots H2 S0 (wr :: tail)) (withRoots_closed H2 S0 _)
            (withRoots_mem List.mem_cons_self)
        ecallI hext hl.hasLooseBvars_ok H2 ext head Δ lps k bodyP bodyE m4 F _ hm4 hdBody2
          fun hlb m5 hm5 hlb0 => ?_
        dsimp only
        by_cases hne0 : hlb ≠ 0#32
        · rw [ite_eq_left hne0]
          ecallI hext hl.inc_ok H2 ext head Δ lps k sname m5 F _ hm5 (hl.denName_liveAny hdSn2)
            fun H6 m6 hext6 hfrSn hm6 => ?_
          have hOS6 : OwnedStateH invBase S0 H0 H6 (sname :: wr :: tail) :=
            ownedStateH_push_fresh (loc1 := []) (loc2 := wr :: tail) hOS2 (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) (hfrSn (withRoots H2 S0 (wr :: tail)))
          have hdPe6 := hl.denExpr_mono_on hext6.1.to_on (heapClosed_true H2) trivial hdPe2
          ecallI hext hl.box_ok H6 ext head Δ lps k i m6 F _ hm6 (by omega)
            fun biP m7 hm7 hbi hbiSc => ?_
          have hOS6b : OwnedStateH invBase S0 H0 H6 (sname :: biP :: wr :: tail) :=
            ownedStateH_push_scalar (loc1 := [sname]) (loc2 := wr :: tail) (o := biP)
              (Or.inr hbiSc) hOS6
          ecallI hext hl.inc_ok H6 ext head Δ lps k pe m7 F _ hm7 (hl.denExpr_liveAny hdPe6)
            fun H8 m8 hext8 hfrPe hm8 => ?_
          have hext28 : LkHeapExt H2 H8 := LkHeapExt.trans hext6 hext8
          have hde8 := hl.denExpr_mono_on hext28.1.to_on (heapClosed_true H2) trivial hde2
          have hdSn8 := hl.denName_mono_on hext28.1.to_on (heapClosed_true H2) trivial hdSn2
          have hdPe8 := hl.denExpr_mono_on hext28.1.to_on (heapClosed_true H2) trivial hdPe2
          have hdWr8 := hl.denExpr_mono_on hext28.1.to_on (heapClosed_true H2) trivial hdWr2
          have hdBody8 := hl.denExpr_mono_on hext28.1.to_on (heapClosed_true H2) trivial hdBody2
          have hbi8 := hl.denNat_mono_on (S := fun _ => True) hext8.1.to_on trivial hbi
          have htailL8 : ∀ x ∈ tail, LiveAnyIn H8 x := fun x hx =>
            liveAnyIn_mono_on (S := fun _ => True) hext28.1.to_on trivial (htailL2 x hx)
          have hBodyIn8 : withRoots H8 S0 (wr :: tail) bodyP :=
            heapReach_mono_on hext28.1.to_on hBodyIn2
          have hOS8 : OwnedStateH invBase S0 H0 H8 ([sname, biP, pe] ++ wr :: tail) :=
            ownedStateH_push_fresh (loc1 := [sname, biP]) (loc2 := wr :: tail) hOS6b
              (fun _ => withRoots_left) (fun _ hx => withRoots_mem hx)
              (hfrPe (withRoots H6 S0 (sname :: biP :: wr :: tail)))
          let S_proj := fun p => S0 p ∨ p ∈ wr :: tail
          have hEqProj : (fun p => S_proj p ∨ p = head) = S_proj := by
            funext p; apply propext
            exact ⟨fun h => by rcases h with h | rfl; exact h; exact Or.inl hHead0, Or.inl⟩
          have hSafeProj : LkHandlesSafeR invBase H8 (fun p => S_proj p ∨ p = head)
              [sname, biP, pe] := by
            rw [hEqProj]; simpa [S_proj] using ownedStateRetH_prefix_safe hlf0 hOS8
          ecallI hext hl.mkProj_ok H8 ext head Δ lps k sname biP pe sn i.toNat peE m8 S_proj F _
            hm8 hdSn8 hbi8 hdPe8 hSafeProj fun prRaw H9 m9 hm9 hoom9 hpr9 => ?_
          dsimp only [mAdoptExpr]
          by_cases hpr0 : prRaw = 0#64
          · rw [ite_eq_left hpr0]
            have hst9 := hoom9 hpr0
            rw [hEqProj] at hst9
            have hOS9 := ownedStateRetH_pop_prefix hOS8 (by simpa [S_proj] using hst9)
            exact framedFail hl hext hm9 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              fun ec H10 m10 hext10 hm10 =>
                hClean H10 wr (false, 0#64, ec, ()) none m10 (ownedStateRetH_heapExt hOS9 hext10)
                  (fun hc => by cases hc) hm10 fun _ _ hc => by cases hc
          · rw [ite_eq_right hpr0]
            obtain ⟨hc9, hdPr9⟩ := hpr9 hpr0
            have hOS9_pr_wr : OwnedStateH invBase S0 H0 H9 (prRaw :: wr :: tail) :=
              ownedStateH_consume_to_push_at (rest1 := []) (rest2 := wr :: tail)
                (by simpa [List.append_assoc] using hOS8)
                (fun _ hp => withInvRoots_left (Or.inl hp))
                (fun _ hx => withInvRoots_left (Or.inr hx)) hc9
            have hOS9_wr_pr : OwnedStateH invBase S0 H0 H9 (wr :: prRaw :: tail) :=
              ownedStateH_consume_to_push_at (rest1 := [wr]) (rest2 := tail)
                (by simpa [List.append_assoc] using hOS8)
                (fun _ hp => withInvRoots_left (Or.inl hp))
                (fun _ hx => withInvRoots_left (Or.inr hx)) hc9
            have hle89 : LkHeapLeOn (withRoots H8 S0 (wr :: tail)) H8 H9 :=
              hc9.1.anti fun _ hp => heapReach_mono (fun _ hr => by
                rcases hr with h1 | h2; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2)) hp
            have hde9 := hl.denExpr_mono_on hle89 (withRoots_closed H8 S0 _)
              (withRoots_left hSe) hde8
            have hdSn9 := hl.denName_mono_on hle89 (withRoots_closed H8 S0 _)
              (withRoots_left hSsn) hdSn8
            have hdPe9 := hl.denExpr_mono_on hle89 (withRoots_closed H8 S0 _)
              (withRoots_left hSpe) hdPe8
            have hdWr9 := hl.denExpr_mono_on hle89 (withRoots_closed H8 S0 _)
              (withRoots_mem List.mem_cons_self) hdWr8
            have hdBody9 := hl.denExpr_mono_on hle89 (withRoots_closed H8 S0 _) hBodyIn8 hdBody8
            have htailL9 : ∀ x ∈ tail, LiveAnyIn H9 x := fun x hx =>
              liveAnyIn_mono_on hle89 (withRoots_mem (List.mem_cons_of_mem _ hx)) (htailL8 x hx)
            have ⟨_, hnd9, _⟩ := invH_wf_sep hl hm9
            have hlfCur9 : LiveFootprintH H9 (withRoots H9 S0 (prRaw :: wr :: tail)) :=
              liveFootprintH_roots hlf0 hOS9_pr_wr.1 hnd9 fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hl.denExpr_liveAny hdPr9
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact hl.denExpr_liveAny hdWr9
                  · exact htailL9 x hx
            ecallI hext hl.inst1_ok H9 ext head Δ lps k bodyP prRaw bodyE (.proj sn i.toNat peE) m9
              (withRoots H9 S0 (prRaw :: wr :: tail)) F _ hlfCur9 hm9 hdBody9 hdPr9
              fun nxtRaw H10 m10 hb10 hm10 hnxt => ?_
            have hOS10b := ownedStateRetH_borrow hOS9_pr_wr (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb10
            have hde10 := hl.denExpr_mono_on hb10.1 (withRoots_closed H9 S0 _)
              (withRoots_left hSe) hde9
            have hdSn10 := hl.denName_mono_on hb10.1 (withRoots_closed H9 S0 _)
              (withRoots_left hSsn) hdSn9
            have hdPe10 := hl.denExpr_mono_on hb10.1 (withRoots_closed H9 S0 _)
              (withRoots_left hSpe) hdPe9
            have htailL10 : ∀ x ∈ tail, LiveAnyIn H10 x := fun x hx =>
              liveAnyIn_mono_on hb10.1
                (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (htailL9 x hx)
            refine framedAdoptExpr hl hext hm10
              (fun ec H11 m11 hext11 hm11 =>
                framedDecOwned hl hext hlf0 (Or.inr hHead0) hm11
                  (ownedStateRetH_heapExt hOS10b hext11) fun H12 m12 _ hOS12 hm12 =>
                    hClean H12 wr (false, 0#64, ec, ()) none m12 hOS12 (fun hc => by cases hc)
                      hm12 fun _ _ hc => by cases hc) fun hnxt0 => ?_
            obtain ⟨hfNxt, hdNxt10⟩ := hnxt hnxt0
            have hOS10 : OwnedStateH invBase S0 H0 H10 (wr :: prRaw :: nxtRaw :: tail) :=
              ownedStateH_push_fresh (loc1 := [wr, prRaw]) (loc2 := tail) hOS9_wr_pr
                (fun _ => withRoots_left) (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact withRoots_mem List.mem_cons_self
                    · exact withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                hfNxt
            refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm10 hOS10
              fun H11 m11 hle11 hOS11 hm11 => ?_
            have hde11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
              (withRoots_left hSe) hde10
            have hdSn11 := hl.denName_mono_on hle11 (withRoots_closed H10 S0 _)
              (withRoots_left hSsn) hdSn10
            have hdPe11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
              (withRoots_left hSpe) hdPe10
            have hdNxt11 := hl.denExpr_mono_on hle11 (withRoots_closed H10 S0 _)
              (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              hdNxt10
            have htailL11 : ∀ x ∈ tail, LiveAnyIn H11 x := fun x hx =>
              liveAnyIn_mono_on hle11 (withRoots_mem (List.mem_append_left _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))) (htailL10 x hx)
            refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm11 hOS11
              fun H12 m12 hle12 hOS12 hm12 => ?_
            have hde12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
              (withRoots_left hSe) hde11
            have hdSn12 := hl.denName_mono_on hle12 (withRoots_closed H11 S0 _)
              (withRoots_left hSsn) hdSn11
            have hdPe12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
              (withRoots_left hSpe) hdPe11
            have hdNxt12 := hl.denExpr_mono_on hle12 (withRoots_closed H11 S0 _)
              (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdNxt11
            have htailL12 : ∀ x ∈ tail, LiveAnyIn H12 x := fun x hx =>
              liveAnyIn_mono_on hle12 (withRoots_mem (List.mem_append_left _
                (List.mem_cons_of_mem _ hx))) (htailL11 x hx)
            have hnxtBvr :
                (bodyE.instantiatePure 0 [.proj sn i.toNat peE] false).structLooseBVarRange = 0 :=
              Nat.le_zero.mp (lkExpr_instantiatePure_bvr_le (subst := [.proj sn i.toNat peE])
                (rev := false) (fun x hx => by
                  rw [List.mem_singleton.mp hx]; exact hpeBvr) (off := 0) (by simpa using hbvrB))
            have htrNxt := hcast _ (trExprS_instantiate1_lam hmC.closed htrBody htrPE hprojT)
            exact ih H12 (i + 1#64) nxtRaw nextV uB m12 (by omega) (by omega) hOS12 htailL12
              hm12 hde12 hdSn12 hdPe12 ⟨_, hdNxt12, hnxtBvr, htrNxt⟩ hnextU (hi1 ▸ hpref')
        · rw [ite_eq_right hne0]
          have hbvr0 : bodyE.structLooseBVarRange = 0 := hlb0 (Decidable.of_not_not hne0)
          ecallI hext hl.inc_ok H2 ext head Δ lps k bodyP m5 F _ hm5 (hl.denExpr_liveAny hdBody2)
            fun H6 m6 hext6 hfrB hm6 => ?_
          have hde6 := hl.denExpr_mono_on hext6.1.to_on (heapClosed_true H2) trivial hde2
          have hdSn6 := hl.denName_mono_on hext6.1.to_on (heapClosed_true H2) trivial hdSn2
          have hdPe6 := hl.denExpr_mono_on hext6.1.to_on (heapClosed_true H2) trivial hdPe2
          have hdBody6 := hl.denExpr_mono_on hext6.1.to_on (heapClosed_true H2) trivial hdBody2
          have htailL6 : ∀ x ∈ tail, LiveAnyIn H6 x := fun x hx =>
            liveAnyIn_mono_on (S := fun _ => True) hext6.1.to_on trivial (htailL2 x hx)
          have hOS6 : OwnedStateH invBase S0 H0 H6 (wr :: bodyP :: tail) :=
            ownedStateH_push_fresh (loc1 := [wr]) (loc2 := tail) hOS2 (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) (hfrB (withRoots H2 S0 (wr :: tail)))
          refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm6 hOS6
            fun H7 m7 hle7 hOS7 hm7 => ?_
          have hde7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 _) (withRoots_left hSe) hde6
          have hdSn7 := hl.denName_mono_on hle7 (withRoots_closed H6 S0 _)
            (withRoots_left hSsn) hdSn6
          have hdPe7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 _)
            (withRoots_left hSpe) hdPe6
          have hdBody7 := hl.denExpr_mono_on hle7 (withRoots_closed H6 S0 _)
            (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdBody6
          have htailL7 : ∀ x ∈ tail, LiveAnyIn H7 x := fun x hx =>
            liveAnyIn_mono_on hle7
              (withRoots_mem (List.mem_append_left _ (List.mem_cons_of_mem _ hx))) (htailL6 x hx)
          have htrNxt :=
            hcast _ (trExprS_noLooseBVar0_inst_eq hmC.closed hbvr0 htrBody htrPE hprojT)
          exact ih H7 (i + 1#64) bodyP nextV uB m7 (by omega) (by omega) hOS7 htailL7
            hm7 hde7 hdSn7 hdPe7 ⟨bodyE, hdBody7, hbvr0, htrNxt⟩ hnextU (hi1 ▸ hpref')
    · rw [ite_eq_right hltI]
      have hiEq : i.toNat = idx.toNat := by
        have h := mt BitVec.ult_iff_toNat_lt.mpr
          (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hltI))
        omega
      refine framedWhnf hl hext hWhnf (S := withRoots H S0 (r :: tail)) hlfCur
        (withRoots_left hHead0) hm hdr hrU
        (fun ec H1 m1 hb1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) none m1
            (ownedStateRetH_borrow hOS (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb1)
            (fun hc => by cases hc) hm1 fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hfWr hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hOS1 : OwnedStateH invBase S0 H0 H1 (r :: wr :: tail) :=
        ownedStateH_push_fresh (loc1 := [r]) (loc2 := tail) hOS (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfWr
      have hde1 := hl.denExpr_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSe) hde
      have hdSn1 := hl.denName_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSsn) hdSn
      refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm1 hOS1 fun H2 m2 hle2 hOS2 hm2 => ?_
      have hde2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSe) hde1
      have hdSn2 := hl.denName_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSsn) hdSn1
      have hdWr2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _)
        (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdWr
      ecallI hext hl.tag_ok H2 ext head Δ lps k wr wrE m2 F _ hm2 hdWr2
        fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext hm3 (Or.inr (hl.denExpr_liveAny hde2)) (Or.inl rfl)
          (Or.inr (hl.denName_liveAny hdSn2)) fun ec H4 m4 hext4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) none m4 (ownedStateRetH_heapExt hOS2 hext4)
              (fun hc => by cases hc) hm4 fun _ _ hc => by cases hc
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
          hm3 hdWr2 (Or.inr (Or.inl rfl)) fun domP m4 hm4 _ _ _ _ _ _ _ _ hdp _ _ _ _ _ _ _ _ => ?_
        have hdDom2 : den.expr H2 domP domE := hdp rfl nm domE bodyE bi rfl
        ecallI hext hl.inc_ok H2 ext head Δ lps k domP m4 F _ hm4 (hl.denExpr_liveAny hdDom2)
          fun H5 m5 hext5 hfrDom hm5 => ?_
        have hdDom5 := hl.denExpr_mono_on hext5.1.to_on (heapClosed_true H2) trivial hdDom2
        have hOS5 : OwnedStateRetH invBase S0 H0 H5 (wr :: tail) (some domP) :=
          ownedStateH_to_ret hOS2 (fun _ => withRoots_left) (fun _ hx => withRoots_mem hx)
            (hfrDom (withRoots H2 S0 (wr :: tail)))
        exact hClean H5 wr (true, domP, 0#32, ()) (some domP) m5 hOS5 (fun _ => rfl) hm5
          fun H6 hle6 _ =>
            ⟨domE, projE, dom', s,
              hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 [domP])
                (withRoots_mem List.mem_cons_self) hdDom5,
              hdomBvr, .proj htrPe hpeT htrProjIdx htrDom, .proj htrPe hpeT htrProjIdx, htrDom,
              isRecProjApp_hasType hrec, hdomS⟩

private theorem inferProjParamsLoop_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) (hext : ExtSub Γext Γc)
    {H0 ext0 head k Δ lps e sname pe data nparams idx sn peE iv cNm cv cci ls' paramsE params'
      ptrs pe' eTy uTy type ty0} {capB : Nat}
    {S0 : BitVec 64 → Prop} {F0 : Mem 64 → Prop}
    {cleanR : BitVec 64 → Tup Val tExpE → Mem 64 → Prop}
    (hlf0 : LiveFootprintH H0 S0) (hHead0 : S0 head) (hSe : S0 e) (hSsn : S0 sname) (hSpe : S0 pe)
    (hWhnf : TcWhnfHypH env lkenv tc invH invBase den Γc k Δ lps)
    (hClean : ∀ H' r res (ret : Option (BitVec 64)) m',
      OwnedStateRetH invBase S0 H0 H' [r, type, ty0] ret → (res.1 = true → ret = some res.2.1) →
      (invH H' (allocMapAdd ext0 data nparams capB) head Δ lps k ⋆
        u64VecMem data nparams nparams capB ptrs ⋆ F0) m' →
      (∀ H'', LkHeapLeOn (withRoots H' S0 ret.toList) H' H'' →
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
      nparams.toNat - i.toNat < n → i.toNat ≤ nparams.toNat →
      OwnedStateH invBase S0 H0 H [r, type, ty0] →
      LiveAnyIn H type → LiveAnyIn H ty0 →
      (∀ p ∈ ptrs, withRoots H S0 [type, ty0] p) →
      (invH H (allocMapAdd ext0 data nparams capB) head Δ lps k ⋆
        u64VecMem data nparams nparams capB ptrs ⋆ F0) m →
      den.expr H e (.proj sn idx.toNat peE) → den.name H sname sn → den.expr H pe peE →
      ListRel (den.expr H) ptrs paramsE →
      denVOfClosed env lkenv lps (den.expr H) Δ r r' →
      env.HasType lps.length Δ.toVCtx r' (.sort uR) →
      TrProjPeelPrefix env lps.length Δ.toVCtx (cci.type.instL ls') (params'.take i.toNat) r' →
      leanTcInferProjParamsLoop Γc rt tc e sname pe data nparams idx cleanR n i r m := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro H i r r' uR m hlt hle hOS htyL hty0L hptrsIn hm hde hdSn hdPe hrelP hdr hrU hpeel
    dsimp only [leanTcInferProjParamsLoop]
    have hwf : env.CtxWF lps.length Δ.toVCtx := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp (sep_reassoc_r hm)
      exact hl.invH_ctx_wf H _ head Δ lps k m1 h1
    have hlenT : paramsE.length = params'.length := listRel_length hrelT
    have hlenP : ptrs.length = paramsE.length := listRel_length hrelP
    have hrLive : LiveAnyIn H r := let ⟨_, hd, _, _⟩ := hdr; hl.denExpr_liveAny hd
    have htailL : ∀ x ∈ ([type, ty0] : List (BitVec 64)), LiveAnyIn H x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact htyL
      · rw [List.mem_singleton.mp hx]; exact hty0L
    by_cases hltP : i.ult nparams = true
    · rw [ite_eq_left hltP]
      have hiLt : i.toNat < nparams.toNat := BitVec.ult_iff_toNat_lt.mp hltP
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := nparams.isLt; omega)]
      have ⟨_, hndH, _⟩ := invH_wf_sep hl (sep_reassoc_r hm)
      have hlfCur : LiveFootprintH H (withRoots H S0 [r, type, ty0]) :=
        liveFootprintH_roots hlf0 hOS.1 hndH fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hrLive
          · exact htailL x hx
      have hptrsSub : ∀ p ∈ ptrs, withRoots H S0 [r, type, ty0] p := fun p hp =>
        heapReach_mono (fun _ hr => by
          rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2))
          (hptrsIn p hp)
      refine framedWhnf hl hext hWhnf (S := withRoots H S0 [r, type, ty0]) hlfCur
        (withRoots_left hHead0) (sep_reassoc_r hm) hdr hrU
        (fun ec H1 m1 hb1 hm1 =>
          hClean H1 r (false, 0#64, ec, ()) none m1
            (ownedStateRetH_borrow hOS (fun _ => withRoots_left)
              (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb1)
            (fun hc => by cases hc) (sep_reassoc_l hm1) fun _ _ hc => by cases hc)
        (fun wr wr' H1 m1 hfWr hm1 ⟨wrE, hdWr, hwrBvr, htrWr⟩ hdeq => ?_)
      have hOS1 : OwnedStateH invBase S0 H0 H1 [r, wr, type, ty0] :=
        ownedStateH_push_fresh (loc1 := [r]) (loc2 := [type, ty0]) hOS (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) hfWr
      have hle01 : LkHeapLeOn (withRoots H S0 [type, ty0]) H H1 :=
        hfWr.1.1.anti fun _ hp => heapReach_mono (fun _ hr => by
          rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2)) hp
      have hde1 := hl.denExpr_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSe) hde
      have hdSn1 := hl.denName_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSsn) hdSn
      have hdPe1 := hl.denExpr_mono_on hfWr.1.1 (withRoots_closed H S0 _) (withRoots_left hSpe) hdPe
      have hrelP1 := listRel_denExpr_mono_on hl hfWr.1.1 (withRoots_closed H S0 _) hptrsSub hrelP
      have htyL1 := liveAnyIn_mono_on hfWr.1.1
        (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) htyL
      have hty0L1 := liveAnyIn_mono_on hfWr.1.1
        (withRoots_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hty0L
      have hptrsIn1 : ∀ p ∈ ptrs, withRoots H1 S0 [type, ty0] p := fun p hp =>
        heapReach_mono_on hle01 (hptrsIn p hp)
      refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm1 hOS1 fun H2 m2 hle2 hOS2 hm2 => ?_
      have hle12 : LkHeapLeOn (withRoots H1 S0 [type, ty0]) H1 H2 :=
        hle2.anti fun _ hp => heapReach_mono (fun _ hr => by
          rcases hr with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))) hp
      have hde2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSe) hde1
      have hdSn2 := hl.denName_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSsn) hdSn1
      have hdPe2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _) (withRoots_left hSpe) hdPe1
      have hdWr2 := hl.denExpr_mono_on hle2 (withRoots_closed H1 S0 _)
        (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdWr
      have hrelP2 := listRel_denExpr_mono_on hl hle12 (withRoots_closed H1 S0 _) hptrsIn1 hrelP1
      have htyL2 := liveAnyIn_mono_on hle12 (withRoots_mem List.mem_cons_self) htyL1
      have hty0L2 := liveAnyIn_mono_on hle12
        (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hty0L1
      have hptrsIn2 : ∀ p ∈ ptrs, withRoots H2 S0 [type, ty0] p := fun p hp =>
        heapReach_mono_on hle12 (hptrsIn1 p hp)
      ecallI hext hl.tag_ok H2 (allocMapAdd ext0 data nparams capB) head Δ lps k wr wrE m2 _ _ hm2
        hdWr2 fun wt m3 hm3 _ hT7 _ _ _ _ _ => ?_
      dsimp only
      by_cases hwt : wt ≠ 7#32
      · rw [ite_eq_left hwt]
        exact framedFail hl hext hm3 (Or.inr (hl.denExpr_liveAny hde2)) (Or.inl rfl)
          (Or.inr (hl.denName_liveAny hdSn2)) fun ec H4 m4 hext4 hm4 =>
            hClean H4 wr (false, 0#64, ec, ()) none m4 (ownedStateRetH_heapExt hOS2 hext4)
              (fun hc => by cases hc) (sep_reassoc_l hm4) fun _ _ hc => by cases hc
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
        ecallI hext hl.ctorGet_ok H2 (allocMapAdd ext0 data nparams capB) head Δ lps k wr
          (.forallE nm domE bodyE bi) 2#32 m3 _ _ hm3 hdWr2 (Or.inr (Or.inr rfl))
          fun bodyP m4 hm4 _ _ _ _ _ _ _ _ _ hbp _ _ _ _ _ _ _ => ?_
        refine u64VecMem_rd64 (sep_reassoc_l hm4) (by omega) ?_
        have ⟨_, hnd2, _⟩ := invH_wf_sep hl hm4
        have hlfCur2 : LiveFootprintH H2 (withRoots H2 S0 [wr, type, ty0]) :=
          liveFootprintH_roots hlf0 hOS2.1 hnd2 fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hl.denExpr_liveAny hdWr2
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact htyL2
              · rw [List.mem_singleton.mp hx]; exact hty0L2
        ecallI hext hl.inst1_ok H2 (allocMapAdd ext0 data nparams capB) head Δ lps k bodyP
          (ptrs[i.toNat]'(by omega)) bodyE (paramsE[i.toNat]'(by omega)) m4
          (withRoots H2 S0 [wr, type, ty0]) _ _ hlfCur2 hm4 (hbp rfl nm domE bodyE bi rfl) hdPi2
          fun nxtRaw H5 m5 hb5 hm5 hnxt => ?_
        have hOS5b := ownedStateRetH_borrow hOS2 (fun _ => withRoots_left)
          (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb5
        have hle25 : LkHeapLeOn (withRoots H2 S0 [type, ty0]) H2 H5 :=
          hb5.1.anti fun _ hp => heapReach_mono (fun _ hr => by
            rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_cons_of_mem _ h2)) hp
        have hde5 := hl.denExpr_mono_on hb5.1 (withRoots_closed H2 S0 _) (withRoots_left hSe) hde2
        have hdSn5 := hl.denName_mono_on hb5.1 (withRoots_closed H2 S0 _)
          (withRoots_left hSsn) hdSn2
        have hdPe5 := hl.denExpr_mono_on hb5.1 (withRoots_closed H2 S0 _)
          (withRoots_left hSpe) hdPe2
        have hrelP5 := listRel_denExpr_mono_on hl hle25 (withRoots_closed H2 S0 _) hptrsIn2 hrelP2
        have htyL5 := liveAnyIn_mono_on hle25 (withRoots_mem List.mem_cons_self) htyL2
        have hty0L5 := liveAnyIn_mono_on hle25
          (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hty0L2
        have hptrsIn5 : ∀ p ∈ ptrs, withRoots H5 S0 [type, ty0] p := fun p hp =>
          heapReach_mono_on hle25 (hptrsIn2 p hp)
        refine framedAdoptExpr hl hext hm5
          (fun ec H6 m6 hext6 hm6 =>
            hClean H6 wr (false, 0#64, ec, ()) none m6 (ownedStateRetH_heapExt hOS5b hext6)
              (fun hc => by cases hc) (sep_reassoc_l hm6) fun _ _ hc => by cases hc)
          fun hnxt0 => ?_
        obtain ⟨hfNxt, hdNxt5⟩ := hnxt hnxt0
        have hOS5 : OwnedStateH invBase S0 H0 H5 [wr, nxtRaw, type, ty0] :=
          ownedStateH_push_fresh (loc1 := [wr]) (loc2 := [type, ty0]) hOS2
            (fun _ => withRoots_left) (fun _ hx => withRoots_mem hx) hfNxt
        refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm5 hOS5 fun H6 m6 hle6 hOS6 hm6 => ?_
        have hle56 : LkHeapLeOn (withRoots H5 S0 [type, ty0]) H5 H6 :=
          hle6.anti fun _ hp => heapReach_mono (fun _ hr => by
            rcases hr with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))) hp
        have hde6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _) (withRoots_left hSe) hde5
        have hdSn6 := hl.denName_mono_on hle6 (withRoots_closed H5 S0 _) (withRoots_left hSsn) hdSn5
        have hdPe6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _) (withRoots_left hSpe) hdPe5
        have hdNxt6 := hl.denExpr_mono_on hle6 (withRoots_closed H5 S0 _)
          (withRoots_mem (List.mem_append_left _ List.mem_cons_self)) hdNxt5
        have hrelP6 := listRel_denExpr_mono_on hl hle56 (withRoots_closed H5 S0 _) hptrsIn5 hrelP5
        have htyL6 := liveAnyIn_mono_on hle56 (withRoots_mem List.mem_cons_self) htyL5
        have hty0L6 := liveAnyIn_mono_on hle56
          (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hty0L5
        have hptrsIn6 : ∀ p ∈ ptrs, withRoots H6 S0 [type, ty0] p := fun p hp =>
          heapReach_mono_on hle56 (hptrsIn5 p hp)
        have hpeel' : TrProjPeelPrefix env lps.length Δ.toVCtx (cci.type.instL ls')
            (params'.take (i + 1#64).toNat) (body'.inst (params'[i.toNat]'(by omega)) 0) := by
          rw [hi1, List.take_succ_eq_append_getElem (by omega)]; exact .snoc hpeel hdeq hpWT
        exact ih H6 (i + 1#64) nxtRaw (body'.inst (params'[i.toNat]'(by omega)) 0) uB m6
          (by omega) (by omega) hOS6 htyL6 hty0L6 hptrsIn6 (sep_reassoc_l hm6)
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
        inferProjFieldsLoop_framed hl hmC heP hext hlf0 hHead0 hSe hSsn hSpe hWhnf
          (fun H' r' res ret m' hOS' hretEq hm' hok =>
            hClean H' r' res ret m' hOS' hretEq (sep_reassoc_l hm') hok)
          hidxLt hpeBvr htrPe hpeT hfindI hprojs hctors hidx0 hfindC hcvInd hcvNp hcci hlsLen hlsWf
          hpLen heTyEq (trProjPeelPrefix_to_peelParams hpeel) (idx.toNat + 1) H 0#64 r r' uR m
          (by simp) (Nat.zero_le _) hOS htailL (sep_reassoc_r hm) hde hdSn hdPe hdr hrU .zero⟩

private theorem inferProjAfterArgs_framed {env lkenv tc rt invH invBase den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) (hext : ExtSub Γext Γc)
    {H0 H6 ext head k Δ lps e sname pe ty0 type idx data sz ind ptrs
      sn idxN peE ty0E typeE hdE args pe' ty0' type' uTy m7} {capB : Nat}
    {S0 : BitVec 64 → Prop} {F : Mem 64 → Prop} {Q : Post tExpE}
    (hlf0 : LiveFootprintH H0 S0) (hHead0 : S0 head) (hSe : S0 e) (hSsn : S0 sname) (hSpe : S0 pe)
    (hWhnf : TcWhnfHypH env lkenv tc invH invBase den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S0 H0 H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.proj sn idxN peE) r) →
      Q (ok, r, err, ()) m')
    (hOS6 : OwnedStateH invBase S0 H0 H6 [type, ty0])
    (hnone : sz ≠ 0#64 → ext data = none)
    (hm7 : (invH H6 (allocMapAdd ext data sz capB) head Δ lps k ⋆
      u64VecMem data sz sz capB ptrs ⋆ F) m7)
    (hclP : ∀ S', HeapClosed H6 S' → S' type → S' ind ∧ ∀ p ∈ ptrs, S' p)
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
  have hCleanA : ∀ H' res (ret : Option (BitVec 64)) m',
      OwnedStateRetH invBase S0 H0 H' [type, ty0] ret → (res.1 = true → ret = some res.2.1) →
      (invH H' (allocMapAdd ext data sz capB) head Δ lps k ⋆
        u64VecMem data sz sz capB ptrs ⋆ F) m' →
      (∀ H'', LkHeapLeOn (withRoots H' S0 ret.toList) H' H'' →
        res.1 = true →
        TcInferPostClosed env lkenv lps (den.expr H'') Δ (.proj sn idxN peE) res.2.1) →
      cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
        (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q res m''))) m' :=
    fun H' ⟨ok, v, err, ⟨⟩⟩ ret m' hOS' hretEq hm' hok => by
      ecallI hext hl.u64VecFree_ok H' ext head Δ lps k data sz sz capB ptrs m' F _ hnone hm'
        fun m8 hm8 => ?_
      refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm8 hOS' fun H9 m9 hle9 hOS9 hm9 => ?_
      refine framedDecOwned hl hext hlf0 (Or.inr hHead0) hm9 hOS9 fun H10 m10 hle10 hOS10 hm10 => ?_
      have hle9r : LkHeapLeOn (withRoots H' S0 ret.toList) H' H9 :=
        hle9.anti fun _ hp => heapReach_mono (fun _ hr => by
          rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (List.mem_append_right _ h2)) hp
      have hleAll : LkHeapLeOn (withRoots H' S0 ret.toList) H' H10 :=
        hle9r.trans (hle10.anti fun _ hp => heapReach_mono_on hle9r hp)
      refine hQ ok v err H10 m10 ⟨hOS10.1, hOS10.2.1⟩ hm10 fun hokT => ?_
      have ⟨hwf10, hnd10, _⟩ := invH_wf_sep hl hm10
      have hretSome := hretEq hokT
      subst hretSome
      exact ⟨ownedStateRetH_finish hlf0 hwf10 hnd10 hOS10, hok H10 hleAll hokT⟩
  have hInvProj : ∀ H' m', OwnedStateH invBase S0 H0 H' [type, ty0] →
      den.expr H' e (.proj sn idxN peE) → den.name H' sname sn →
      (invH H' (allocMapAdd ext data sz capB) head Δ lps k ⋆
        (u64VecMem data sz sz capB ptrs ⋆ F)) m' →
      mTcFail Γc tc 11#32 e 0#64 sname (fun ec =>
        cCall0 Γc "lk_tc_u64_vec_free" t2 (rt, data, ())
          (cDec Γc rt type (cDec Γc rt ty0 (fun m'' => Q (false, 0#64, ec, ()) m'')))) m' :=
    fun H' m' hOS' hde' hdSn' hm' =>
      framedFail hl hext hm' (Or.inr (hl.denExpr_liveAny hde')) (Or.inl rfl)
        (Or.inr (hl.denName_liveAny hdSn')) fun ec H8 m8 hext8 hm8 =>
          hCleanA H8 (false, 0#64, ec, ()) none m8 (ownedStateRetH_heapExt hOS' hext8)
            (fun hc => by cases hc) (sep_reassoc_l hm8) fun _ _ hc => by cases hc
  by_cases hind0 : ind = 0#64
  · rw [ite_eq_left hind0]
    exact framedFail hl hext (sep_reassoc_r hm7) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun ec H8 m8 hext8 hm8 =>
        hCleanA H8 (false, 0#64, ec, ()) none m8 (ownedStateRetH_heapExt hOS6 hext8)
          (fun hc => by cases hc) (sep_reassoc_l hm8) fun _ _ hc => by cases hc
  · rw [ite_eq_right hind0]
    ecallI hext hl.tag_ok H6 (allocMapAdd ext data sz capB) head Δ lps k ind hdE m7 _ _
      (sep_reassoc_r hm7) hdInd6 fun it m8 hm8 _ _ _ hT4 _ _ _ => ?_
    dsimp only
    by_cases hit : it ≠ 4#32
    · rw [ite_eq_left hit]; exact hInvProj H6 m8 hOS6 hde6 hdSn6 hm8
    · rw [ite_eq_right hit]
      obtain ⟨indNmE, indLs, rfl⟩ := hT4 (Decidable.of_not_not hit)
      ecallI hext hl.ctorGet_ok H6 (allocMapAdd ext data sz capB) head Δ lps k ind
        (.const indNmE indLs) 0#32 m8 _ _ hm8 hdInd6 (Or.inl rfl)
        fun indNm m9 hm9 _ _ hindNm _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
      have hdIndNm : den.name H6 indNm indNmE := hindNm rfl indNmE indLs rfl
      refine framedNameEq hl hext hm9 hdIndNm hdSn6 fun eqN m10 hm10 heqN => ?_
      by_cases heqF : eqN = false
      · rw [ite_eq_left heqF]; exact hInvProj H6 m10 hOS6 hde6 hdSn6 hm10
      · rw [ite_eq_right heqF]
        have hnmEq : indNmE = sn := heqN (bool_ne_false heqF)
        subst indNmE
        refine framedTcFindCinfo hl hext hm10 hdIndNm fun iInfo H11 m11 hext11 hm11 hiInfo => ?_
        have hOS11 := ownedStateRetH_heapExt hOS6 hext11
        have hde11 := hl.denExpr_mono_on hext11.1.to_on (heapClosed_true H6) trivial hde6
        have hdSn11 := hl.denName_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdSn6
        have hdPe11 := hl.denExpr_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdPe6
        have hdTy011 := hl.denExpr_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdTy06
        have hdType11 := hl.denExpr_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdType6
        have hdInd11 := hl.denExpr_mono_on hext11.1.to_on (heapClosed_true H6) trivial hdInd6
        have hrelP11 := listRel_denExpr_mono_on hl hext11.1.to_on (heapClosed_true H6)
          (fun _ _ => trivial) hrelP6
        dsimp only
        by_cases hi0 : iInfo = 0#64
        · rw [ite_eq_left hi0]
          exact framedFail hl hext hm11 (Or.inr (hl.denExpr_liveAny hde11)) (Or.inl rfl)
            (Or.inr (hl.denName_liveAny (hl.denName_mono_on hext11.1.to_on (heapClosed_true H6)
              trivial hdIndNm))) fun ec H12 m12 hext12 hm12 =>
              hCleanA H12 (false, 0#64, ec, ()) none m12 (ownedStateRetH_heapExt hOS11 hext12)
                (fun hc => by cases hc) (sep_reassoc_l hm12) fun _ _ hc => by cases hc
        · rw [ite_eq_right hi0]
          obtain ⟨iCinfo, hdICi, hfindI⟩ := hiInfo hi0
          ecallI hext hl.cinfoIsInduct_ok H11 (allocMapAdd ext data sz capB) head Δ lps k iInfo
            iCinfo m11 _ _ hm11 hdICi fun isi m12 hm12 hisi => ?_
          dsimp only
          by_cases hisi0 : isi = 0#32
          · rw [ite_eq_left hisi0]; exact hInvProj H11 m12 hOS11 hde11 hdSn11 hm12
          · rw [ite_eq_right hisi0]
            obtain ⟨iv, rfl⟩ := hisi hisi0
            ecallI hext hl.cinfoVal_ok H11 (allocMapAdd ext data sz capB) head Δ lps k iInfo
              (.inductInfo iv) m12 _ _ hm12 hdICi fun iVal m13 hm13 hiVal _ => ?_
            have hdIv : hl.denIndVal H11 iVal iv := hiVal iv rfl
            ecallI hext hl.indHasProjs_ok H11 (allocMapAdd ext data sz capB) head Δ lps k iVal iv
              m13 _ _ hm13 hdIv fun hp m14 hm14 hhp => ?_
            dsimp only
            by_cases hhp0 : hp = 0#32
            · rw [ite_eq_left hhp0]; exact hInvProj H11 m14 hOS11 hde11 hdSn11 hm14
            · rw [ite_eq_right hhp0]
              have hprojs : iv.hasProjections = true := hhp hhp0
              obtain ⟨cNm, cv, cci, hctors, hidx0, hfindC, hcvInd, hcvNp, hcci, htrCv⟩ :=
                heP.hasProj_wf hfindI hprojs
              ecallI hext hl.indNparams_ok H11 (allocMapAdd ext data sz capB) head Δ lps k iVal iv
                m14 _ _ hm14 hdIv fun npRaw m15 hm15 hnp => ?_
              dsimp only
              by_cases htag : (npRaw &&& 1#64) = 0#64
              · rw [ite_eq_left htag]; exact hInvProj H11 m15 hOS11 hde11 hdSn11 hm15
              · rw [ite_eq_right htag]
                have hnpVal : (npRaw >>> 1#64).toNat = iv.numParams := hnp htag
                by_cases hszNe : sz ≠ npRaw >>> 1#64
                · rw [ite_eq_left hszNe]; exact hInvProj H11 m15 hOS11 hde11 hdSn11 hm15
                · rw [ite_eq_right hszNe]
                  have hszEqNp : sz = npRaw >>> 1#64 := Decidable.of_not_not hszNe
                  ecallI hext hl.indCtors_ok H11 (allocMapAdd ext data sz capB) head Δ lps k iVal
                    iv m15 _ _ hm15 hdIv fun ctors m16 hm16 hdCtors => ?_
                  dsimp only
                  by_cases hctBad : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
                  · rw [ite_eq_left hctBad]; exact hInvProj H11 m16 hOS11 hde11 hdSn11 hm16
                  · rw [ite_eq_right hctBad]
                    rw [hctors] at hdCtors
                    ecallI hext hl.listHead_ok H11 (allocMapAdd ext data sz capB) head Δ lps k
                      ctors m16 _ _ hm16 (Or.inr ⟨cNm, [], hdCtors⟩)
                      fun ctorNm m17 hm17 _ hhdC => ?_
                    have hdCtorNm : den.name H11 ctorNm cNm := hhdC cNm [] hdCtors
                    refine framedTcFindCinfo hl hext hm17 hdCtorNm
                      fun cInfo H18 m18 hext18 hm18 hcInfo => ?_
                    have hext618 : LkHeapExt H6 H18 := LkHeapExt.trans hext11 hext18
                    have hOS18 := ownedStateRetH_heapExt hOS11 hext18
                    have hde18 := hl.denExpr_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hde11
                    have hdSn18 := hl.denName_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdSn11
                    have hdPe18 := hl.denExpr_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdPe11
                    have hdTy018 := hl.denExpr_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdTy011
                    have hdType18 := hl.denExpr_mono_on hext18.1.to_on (heapClosed_true H11)
                      trivial hdType11
                    have hdInd18 := hl.denExpr_mono_on hext18.1.to_on (heapClosed_true H11) trivial
                      hdInd11
                    have hrelP18 := listRel_denExpr_mono_on hl hext18.1.to_on (heapClosed_true H11)
                      (fun _ _ => trivial) hrelP11
                    dsimp only
                    by_cases hc0 : cInfo = 0#64
                    · rw [ite_eq_left hc0]
                      exact framedFail hl hext hm18 (Or.inr (hl.denExpr_liveAny hde18)) (Or.inl rfl)
                        (Or.inr (hl.denName_liveAny (hl.denName_mono_on hext18.1.to_on
                          (heapClosed_true H11) trivial hdCtorNm)))
                        fun ec H19 m19 hext19 hm19 =>
                          hCleanA H19 (false, 0#64, ec, ()) none m19
                            (ownedStateRetH_heapExt hOS18 hext19) (fun hc => by cases hc)
                            (sep_reassoc_l hm19) fun _ _ hc => by cases hc
                    · rw [ite_eq_right hc0]
                      obtain ⟨cCinfo, hdCCi, hfindC'⟩ := hcInfo hc0
                      rw [hfindC] at hfindC'; injection hfindC' with hcEq; subst hcEq
                      ecallI hext hl.cinfoLparams_ok H18 (allocMapAdd ext data sz capB) head Δ lps
                        k cInfo (.ctorInfo cv) m18 _ _ hm18 hdCCi fun clp m19 hm19 hdClp => ?_
                      ecallI hext hl.listLen_ok H18 (allocMapAdd ext data sz capB) head Δ lps k clp
                        m19 _ _ hm19 (Or.inl ⟨_, hdClp⟩) fun nclp m20 hm20 hnclp _ => ?_
                      ecallI hext hl.ctorGet_ok H18 (allocMapAdd ext data sz capB) head Δ lps k ind
                        (.const sn indLs) 1#32 m20 _ _ hm20 hdInd18 (Or.inr rfl)
                        fun indLvls1 m21 hm21 _ _ _ hls1 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                      have hdLs1 : hl.denLvls H18 indLvls1 indLs := hls1 rfl sn indLs rfl
                      ecallI hext hl.listLen_ok H18 (allocMapAdd ext data sz capB) head Δ lps k
                        indLvls1 m21 _ _ hm21 (Or.inr ⟨_, hdLs1⟩) fun nil m22 hm22 _ hnil => ?_
                      dsimp only
                      by_cases hlpNe : nclp ≠ nil
                      · rw [ite_eq_left hlpNe]; exact hInvProj H18 m22 hOS18 hde18 hdSn18 hm22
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
                        ecallI hext hl.cinfoType_ok H18 (allocMapAdd ext data sz capB) head Δ lps k
                          cInfo (.ctorInfo cv) m22 _ _ hm22 hdCCi fun cTy m23 hm23 hdCTy => ?_
                        ecallI hext hl.cinfoLparams_ok H18 (allocMapAdd ext data sz capB) head Δ lps
                          k cInfo (.ctorInfo cv) m23 _ _ hm23 hdCCi fun clp2 m24 hm24 hdClp2 => ?_
                        ecallI hext hl.ctorGet_ok H18 (allocMapAdd ext data sz capB) head Δ lps k
                          ind (.const sn indLs) 1#32 m24 _ _ hm24 hdInd18 (Or.inr rfl)
                          fun indLvls2 m25 hm25 _ _ _ hls2 _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
                        have hdLs2 : hl.denLvls H18 indLvls2 indLs := hls2 rfl sn indLs rfl
                        have hoff := hl.denLvls_offset_lt hH18 hdLs2
                        have ⟨_, hnd18, _⟩ := invH_wf_sep hl hm25
                        have hlfCur18 : LiveFootprintH H18 (withRoots H18 S0 [type, ty0]) :=
                          liveFootprintH_roots hlf0 hOS18.1 hnd18 fun x hx => by
                            rcases List.mem_cons.mp hx with rfl | hx
                            · exact hl.denExpr_liveAny hdType18
                            · rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hdTy018
                        have hptrsIn18 : ∀ p ∈ ptrs, withRoots H18 S0 [type, ty0] p := fun p hp =>
                          heapReach_mono_on hext618.1.to_on
                            ((hclP (withRoots H6 S0 [type, ty0]) (withRoots_closed H6 S0 _)
                              (withRoots_mem List.mem_cons_self)).2 p hp)
                        ecallI hext hl.instLParams_ok H18 (allocMapAdd ext data sz capB) head Δ lps
                          k cTy clp2 indLvls2 cv.toConstantVal.type cv.toConstantVal.levelParams
                          indLs ls' m25 (withRoots H18 S0 [type, ty0]) _ _ hlfCur18 hm25 hdCTy
                          hdClp2 hdLs2 hls' hred hdep hoff fun rRaw H26 m26 hb26 hm26 hrRaw => ?_
                        have hOS26b := ownedStateRetH_borrow hOS18 (fun _ => withRoots_left)
                          (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb26
                        have hde26 := hl.denExpr_mono_on hb26.1 (withRoots_closed H18 S0 _)
                          (withRoots_left hSe) hde18
                        have hdSn26 := hl.denName_mono_on hb26.1 (withRoots_closed H18 S0 _)
                          (withRoots_left hSsn) hdSn18
                        have hdPe26 := hl.denExpr_mono_on hb26.1 (withRoots_closed H18 S0 _)
                          (withRoots_left hSpe) hdPe18
                        have hdTy026 := hl.denExpr_mono_on hb26.1 (withRoots_closed H18 S0 _)
                          (withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)) hdTy018
                        have hdType26 := hl.denExpr_mono_on hb26.1 (withRoots_closed H18 S0 _)
                          (withRoots_mem List.mem_cons_self) hdType18
                        have hrelP26 := listRel_denExpr_mono_on hl hb26.1
                          (withRoots_closed H18 S0 _) hptrsIn18 hrelP18
                        have hptrsIn26 : ∀ p ∈ ptrs, withRoots H26 S0 [type, ty0] p := fun p hp =>
                          heapReach_mono_on hb26.1 (hptrsIn18 p hp)
                        refine framedAdoptExpr hl hext hm26
                          (fun ec H27 m27 hext27 hm27 =>
                            hCleanA H27 (false, 0#64, ec, ()) none m27
                              (ownedStateRetH_heapExt hOS26b hext27) (fun hc => by cases hc)
                              (sep_reassoc_l hm27) fun _ _ hc => by cases hc) fun hr0 => ?_
                        obtain ⟨hfRaw, hdRaw26'⟩ := hrRaw hr0
                        have hOS26 : OwnedStateH invBase S0 H0 H26 [rRaw, type, ty0] :=
                          ownedStateH_push_fresh (loc1 := []) (loc2 := [type, ty0]) hOS18
                            (fun _ => withRoots_left) (fun _ hx => withRoots_mem hx) hfRaw
                        have hH26 : hl.invHeap H26 := by
                          obtain ⟨m26a, _, _, _, h26a, _⟩ := sep_iff.mp hm26
                          exact hl.invH_heap H26 _ head Δ lps k m26a h26a
                        have hlpsEq : lps = hl.lpsDecl := by
                          obtain ⟨m26a, _, _, _, h26a, _⟩ := sep_iff.mp hm26
                          exact hl.invH_lps H26 _ head Δ lps k m26a h26a
                        have hdRaw26 : den.expr H26 rRaw (lkExprInstantiateLParamsRaw
                            cv.toConstantVal.type cv.toConstantVal.levelParams indLs) :=
                          hl.den_levelEquiv H26 rRaw _ _ hH26 hdRaw26' (hlpsEq ▸ hleEquiv)
                        have hcciSort : env.HasType lps.length Δ.toVCtx (cci.type.instL ls')
                            (.sort (uCv.inst ls')) := by
                          simpa [VEnv.HasType, VExpr.instL] using
                            vEnv_isDefEq_append_tail (Γtail := Δ.toVCtx) (hcvTyT.instL hls'Wf)
                        have hlenT : args.length = params'.length := listRel_length hrelT
                        have hpLen : params'.length = iv.numParams := by
                          rw [← hlenT, ← hsz, hszEqNp, hnpVal]
                        have hnpParams : (npRaw >>> 1#64).toNat = params'.length := by omega
                        have hm26L :
                            (invH H26 (allocMapAdd ext data (npRaw >>> 1#64) capB) head Δ lps k ⋆
                            u64VecMem data (npRaw >>> 1#64) (npRaw >>> 1#64) capB ptrs ⋆ F) m26 :=
                          hszEqNp ▸ sep_reassoc_l hm26
                        refine ⟨(npRaw >>> 1#64).toNat + 1,
                          inferProjParamsLoop_framed hl hmC heP hext hlf0 hHead0 hSe hSsn hSpe
                            hWhnf (fun H' r' res ret m' hOS' hretEq hm' hok =>
                              framedDecOwned hl hext hlf0 (Or.inr hHead0) (sep_reassoc_r hm') hOS'
                                fun H'' m'' hle'' hOS'' hm'' =>
                                  hCleanA H'' res ret m'' hOS'' hretEq
                                    (hszEqNp.symm ▸ sep_reassoc_l hm'')
                                    fun H3 hle3 hok1 => by
                                      have hleSub :
                                          LkHeapLeOn (withRoots H' S0 ret.toList) H' H'' :=
                                        hle''.anti fun _ hp => heapReach_mono (fun _ hr => by
                                          rcases hr with h1 | h2
                                          · exact Or.inl h1
                                          · exact Or.inr (List.mem_append_right _ h2)) hp
                                      have hleComb :
                                          LkHeapLeOn (withRoots H' S0 ret.toList) H' H3 :=
                                        hleSub.trans
                                          (hle3.anti fun _ hp => heapReach_mono_on hleSub hp)
                                      exact hidxEq ▸ hok H3 hleComb hok1)
                            hidxLt hpeBvr hparamsBvr htrPe hpeT hfindI hprojs hctors hidx0 hfindC
                            hcvInd hcvNp hcci hlsUvars hls'Wf hnpParams hpLen hrelT hdeqTy
                            ((npRaw >>> 1#64).toNat + 1) H26 0#64 rRaw (cci.type.instL ls')
                            (uCv.inst ls') m26 (by simp) (Nat.zero_le _) hOS26
                            (hl.denExpr_liveAny hdType26) (hl.denExpr_liveAny hdTy026) hptrsIn26
                            hm26L (hidxEq ▸ hde26) hdSn26 hdPe26 hrelP26
                            ⟨_, hdRaw26, hrawBvr, htrRaw⟩
                            hcciSort (by simpa using TrProjPeelPrefix.nil)⟩

public section

/-- **Hardened Framed Proof (`infer_proj_realizes`)**: walks `leanTcInferProjSpec`,
`leanTcInferProjAfterArgs`, `leanTcInferProjParamsLoop`, and `leanTcInferProjFieldsLoop`
end-to-end with exact `LkWorklistDropOomSafe` RC ownership (`BorrowStepH`/`FreshOwnedH`/
`ConsumeToOwnedH`), byte-capacity `capB`-tracked `u64VecMem`, `CtorGetValid`, concrete
`LiveExprIn` on `instLParams_ok`, and `structLooseBVarRange = 0`! -/
theorem infer_proj_framed_of_lower {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv)
    {Γc : Env} (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e io sn idxN peE m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    (hlf : LiveFootprintH H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hde : den.expr H e (.proj sn idxN peE))
    (hbvr : (LkExpr.proj sn idxN peE).structLooseBVarRange = 0)
    (hpre : TcInferPre env lkenv lps Δ io (.proj sn idxN peE))
    (hInferCore : ∀ {H0 ext0 head0 e' io' eE' m' Q'} {S0 : BitVec 64 → Prop} {F' : Mem 64 → Prop},
      LiveFootprintH H0 S0 → (invH H0 ext0 head0 Δ lps k ⋆ F') m' → den.expr H0 e' eE' →
      eE'.structLooseBVarRange = 0 → TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err H' m'', BorrowStepH invBase S0 H0 H' → (invH H' ext0 head0 Δ lps k ⋆ F') m'' →
        (ok = true → FreshOwnedH invBase H0 H' S0 r ∧
          TcInferPostClosed env lkenv lps (den.expr H') Δ eE' r) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False))
    (hWhnf : TcWhnfHypH env lkenv tc invH invBase den Γc k Δ lps)
    (hQ : ∀ ok r err H' m', BorrowStepH invBase S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → FreshOwnedH invBase H H' S r ∧
        TcInferPostClosed env lkenv lps (den.expr H') Δ (.proj sn idxN peE) r) →
      Q (ok, r, err, ()) m') :
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [leanTcInferProjSpec]
  have ⟨_, hnd0, hheadL⟩ := invH_wf_sep hl hm
  let S0 := withRoots H S [head, e]
  have hlf0 : LiveFootprintH H S0 := withRoots_live hnd0 hlf.2 fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hheadL
    · rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hde
  have hHead0 : S0 head := withRoots_mem List.mem_cons_self
  have hSe0 : S0 e := withRoots_mem (List.mem_cons_of_mem _ List.mem_cons_self)
  refine framedTcStPool hl hm ?_
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.proj sn idxN peE) 0#32 m F _ hm hde (Or.inl rfl)
    fun sname m1 hm1 hclSn _ _ _ _ _ _ _ _ _ _ _ _ _ hsn _ _ => ?_
  have hdSn : den.name H sname sn := hsn rfl sn idxN peE rfl
  have hSsn : S0 sname := hclSn S0 hlf0.1 hSe0
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.proj sn idxN peE) 1#32 m1 F _ hm1 hde
    (Or.inr (Or.inl rfl)) fun idxNat m2 hm2 hclIdx _ _ _ _ _ _ _ _ _ _ _ _ _ _ hix _ => ?_
  have hdIdx : den.nat H idxNat idxN := hix rfl sn idxN peE rfl
  have hSidx : S0 idxNat := hclIdx S0 hlf0.1 hSe0
  ecallI hext hl.ctorGet_ok H ext head Δ lps k e (.proj sn idxN peE) 2#32 m2 F _ hm2 hde
    (Or.inr (Or.inr rfl)) fun pe m3 hm3 hclPe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpe => ?_
  have hdPe : den.expr H pe peE := hpe rfl sn idxN peE rfl
  have hSpe : S0 pe := hclPe S0 hlf0.1 hSe0
  have hpeBvr : peE.structLooseBVarRange = 0 := hbvr
  have hprePe : TcInferPre env lkenv lps Δ io peE := fun hio => by
    obtain ⟨_, _, htrP, _⟩ := hpre hio
    cases htrP with | proj htrPe hpeT _ => exact ⟨_, _, htrPe, hpeT⟩
  refine cCall_intro (hInferCore (S0 := S0) hlf0 hm3 hdPe hpeBvr hprePe
    fun ok0 ty0 err0 H4 m4 hb4 hm4 hty0 => ?_)
  have hde4 := hl.denExpr_mono_on hb4.1 hlf0.1 hSe0 hde
  have hdSn4 := hl.denName_mono_on hb4.1 hlf0.1 hSsn hdSn
  have hdIdx4 := hl.denNat_mono_on hb4.1 hSidx hdIdx
  have hdPe4 := hl.denExpr_mono_on hb4.1 hlf0.1 hSpe hdPe
  dsimp only
  by_cases hok0 : ok0 = false
  · rw [ite_eq_left hok0]
    exact hQ false 0#64 err0 H4 m4 (borrowStepH_anti (fun _ => withRoots_left) hb4) hm4
      fun hc => by cases hc
  · rw [ite_eq_right hok0]
    obtain ⟨hfTy0, ty0E, pe', ty0', uTy, hdTy0, hty0Bvr, _, htrPe, htrTy0, hpeT, hty0U⟩ :=
      hty0 (bool_ne_false hok0)
    have hOS4 : OwnedStateH invBase S0 H H4 [ty0] := freshOwnedH_to_ownedStateH hfTy0
    have ⟨_, hnd4, _⟩ := invH_wf_sep hl hm4
    have hlfCur4 : LiveFootprintH H4 (withRoots H4 S0 [ty0]) :=
      liveFootprintH_roots hlf0 hOS4.1 hnd4 fun x hx => by
        rw [List.mem_singleton.mp hx]; exact hl.denExpr_liveAny hdTy0
    refine framedWhnf hl hext hWhnf (S := withRoots H4 S0 [ty0]) hlfCur4
      (withRoots_left hHead0) hm4 ⟨ty0E, hdTy0, hty0Bvr, htrTy0⟩ hty0U
      (fun ec H5 m5 hb5 hm5 =>
        framedDecOwned hl hext hlf0 (Or.inr hHead0) hm5
          (ownedStateRetH_borrow hOS4 (fun _ => withRoots_left)
            (fun _ hx => withRoots_mem hx) (fun _ hc => by cases hc) hb5)
          fun H6 m6 _ hOS6 hm6 =>
            hQ false 0#64 ec H6 m6
              (borrowStepH_anti (fun _ => withRoots_left) (ownedStateH_to_borrow hOS6)) hm6
              fun hc => by cases hc)
      (fun type type' H5 m5 hfType hm5 ⟨typeE, hdType, htypeBvr, htrType⟩ hdeqTy => ?_)
    have hOS5 : OwnedStateH invBase S0 H H5 [type, ty0] :=
      ownedStateH_push_fresh (loc1 := []) (loc2 := [ty0]) hOS4 (fun _ => withRoots_left)
        (fun _ hx => withRoots_mem hx) hfType
    have hde5 := hl.denExpr_mono_on hfType.1.1 (withRoots_closed H4 S0 _) (withRoots_left hSe0) hde4
    have hdSn5 := hl.denName_mono_on hfType.1.1 (withRoots_closed H4 S0 _)
      (withRoots_left hSsn) hdSn4
    have hdIdx5 := hl.denNat_mono_on hfType.1.1 (withRoots_left hSidx) hdIdx4
    have hdPe5 := hl.denExpr_mono_on hfType.1.1 (withRoots_closed H4 S0 _)
      (withRoots_left hSpe) hdPe4
    have hdTy05 := hl.denExpr_mono_on hfType.1.1 (withRoots_closed H4 S0 _)
      (withRoots_mem List.mem_cons_self) hdTy0
    ecallI hext hl.toProjIdx_ok H5 ext head Δ lps k idxNat idxN m5 F _ hm5 hdIdx5
      fun idx m6 hm6 hidx => ?_
    dsimp only
    by_cases hbadIdx : idx = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hbadIdx]
      refine framedFail hl hext hm6 (Or.inr (hl.denExpr_liveAny hde5)) (Or.inl rfl)
        (Or.inr (hl.denName_liveAny hdSn5)) fun ec H7 m7 hext7 hm7 =>
          framedDecOwned hl hext hlf0 (Or.inr hHead0) hm7 (ownedStateRetH_heapExt hOS5 hext7)
            fun H8 m8 _ hOS8 hm8 =>
              framedDecOwned hl hext hlf0 (Or.inr hHead0) hm8 hOS8 fun H9 m9 _ hOS9 hm9 =>
                hQ false 0#64 ec H9 m9
                  (borrowStepH_anti (fun _ => withRoots_left) (ownedStateH_to_borrow hOS9)) hm9
                  fun hc => by cases hc
    · rw [ite_eq_right hbadIdx]
      obtain ⟨hidxEq, hidxLt⟩ := hidx hbadIdx
      refine framedCollectAppArgs hl hext hm6 hdType (fun m7 hm7 => ?_)
        (fun data sz capB ind ptrs hdE args m7 hnone hm7 hclP hsp hsz _ hdInd hrelP => ?_)
      · dsimp only [leanTcInferProjAfterArgs]; rw [ite_eq_left rfl]
        refine framedFail hl hext (sep_reassoc_r hm7) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          fun ec H8 m8 hext8 hm8 => ?_
        ecallI hext hl.u64VecFree_ok H8 ext head Δ lps k 0#64 0#64 0#64 0 [] m8 F _
          (fun h => (h rfl).elim) (sep_reassoc_l hm8) fun m9 hm9 =>
            framedDecOwned hl hext hlf0 (Or.inr hHead0) hm9 (ownedStateRetH_heapExt hOS5 hext8)
              fun H10 m10 _ hOS10 hm10 =>
                framedDecOwned hl hext hlf0 (Or.inr hHead0) hm10 hOS10 fun H11 m11 _ hOS11 hm11 =>
                  hQ false 0#64 ec H11 m11
                    (borrowStepH_anti (fun _ => withRoots_left) (ownedStateH_to_borrow hOS11)) hm11
                    fun hc => by cases hc
      · exact inferProjAfterArgs_framed hl hmC heP hext hlf0 hHead0 hSe0 hSsn hSpe hWhnf
          (fun ok r err H' m' hb' hm' hok' =>
            hQ ok r err H' m' (borrowStepH_anti (fun _ => withRoots_left) hb') hm' fun h =>
              let ⟨hf, hp⟩ := hok' h; ⟨freshOwnedH_anti (fun _ => withRoots_left) hf, hp⟩)
          hOS5 hnone hm7 hclP hde5 hdSn5 hdPe5 hdTy05 hdType hdInd hrelP hidxEq hidxLt hpeBvr
          htypeBvr hsp hsz htrPe hpeT htrType hdeqTy

/-! ## 5. Master `8/8` Wave-C Target (`tcLowerDeepInferFramed_of_lower`) -/

/-- **Master `8/8` Hardened Framed `Infer` + `instantiate1` Theorem**: discharges ALL `8` fields
of `TcLowerDeepInferFramed` (`infer_const`, `infer_lambda`, `infer_pi`, `infer_app_io`,
`infer_let`, `infer_proj`, `inst1_app`, `inst1_let`) directly from `TcInferCicMeta` +
`TcEnvProjMeta` + `TcInferLowerExt` with exact `LkWorklistDropOomSafe` RC ownership,
byte-capacity `capB`-tracked `u64VecMem`, `CtorGetValid`, and concrete `LiveExprIn`! -/
theorem tcLowerDeepInferFramed_of_lower {env lkenv tc rt invH invBase den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH invBase den Γext)
    (hmC : TcInferCicMeta env lkenv (den.toUnion hl.invHeap).expr)
    (heP : TcEnvProjMeta env lkenv) :
    TcLowerDeepInferFramed env lkenv tc rt invH invBase den Γext where
  infer_const_realizes  := infer_const_realizes_of_lower heP hl
  infer_lambda_realizes := infer_lambda_framed_of_lower hl hmC
  infer_pi_realizes     := infer_pi_framed_of_lower hl hmC
  infer_app_io_realizes := infer_app_io_framed_of_lower hl hmC
  infer_let_realizes    := infer_let_framed_of_lower hl
  infer_proj_realizes   := infer_proj_framed_of_lower hl hmC heP
  inst1_app_sound       := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    inst1_app_sound_of_lower hl hmC
  inst1_let_sound       := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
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
