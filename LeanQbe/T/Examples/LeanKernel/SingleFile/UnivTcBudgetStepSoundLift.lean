/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundL1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.InlineLemmas
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase

/-!
# Wave-E6 Budget-Stepped TypeChecker Extern & Lifecycle Lifting
(`SingleFile/UnivTcBudgetStepSoundLift`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
unconditional `115/115` extern + `6/6` callback-lifecycle lift from `sfTcCompiledExtEnv Ψ` into
`semAt (sfCanonΓ1b ...) (minFloor + sfTcNonRecDepth * stepCost)` and `sfCanonΓ2`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Spec TypeChecker.Engine TypeChecker.EngineWpCore
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic TypeChecker.EngineWpState
open SingleFile.Kernel SingleFile.Wp SingleFile.NativeBinCb SingleFile.FullWpCanon
open SingleFile.FullWpEmbed SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivLeafQuotSafeBase
open SingleFile.UnivLeafQuotSafeWitness SingleFile.UnivTcCicEnvWpCompiled
open SingleFile.UnivTcZeroAlgBase SingleFile.UnivTcBudgetStepSoundBase
open SingleFile.UnivTcBudgetStepSoundL1 SingleFile.UnivTcBudgetStepSoundScc
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepSoundLift leaked arch imports: {arch.toList}"
private def sfTcL1bNames : List String :=
  by_elab return Lean.toExpr (lkSfAccHookMod.fns.map Fn.name)
private def sfTcL2Names : List String :=
  by_elab return Lean.toExpr (lkSfTcEngineSccMod.fns.map Fn.name)
private def sfTcDeadCompNames : List String :=
  by_elab
    let comp := (sfFullCompiledTcMod.fns.map Fn.name).eraseDups
    let l1b := lkSfAccHookMod.fns.map Fn.name; let l2 := lkSfTcEngineSccMod.fns.map Fn.name
    return Lean.toExpr (comp.filter fun n =>
      !lkSfRtLiveNames.contains n && !l1b.contains n && !l2.contains n &&
      n != "lk_sf_tc_unfold_definition")
private theorem sfEq_of_mem_nodup {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {f g : Fn} (hf : f ∈ fs) (hg : g ∈ fs) (hnm : f.name = g.name) : f = g := by
  induction fs with | nil => cases hf | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hg')).elim
    · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem hf')).elim
    · exact ih hnd.2 hf' hg'
private theorem sfMem_consH (hd : Fn) (tl : List Fn) : hd ∈ hd :: tl := List.mem_cons_self
private theorem sfMem_consT (hd e : Fn) (tl : List Fn) (h : e ∈ tl) : e ∈ hd :: tl :=
  List.mem_cons_of_mem hd h
private theorem sfMem_appL (e : Fn) (l r : List Fn) (h : e ∈ l) : e ∈ l ++ r :=
  List.mem_append_left r h
private theorem sfMem_appR (e : Fn) (l r : List Fn) (h : e ∈ r) : e ∈ l ++ r :=
  List.mem_append_right l h
private theorem sfForall_mem_nil {P : Fn → Prop} : ∀ f ∈ ([] : List Fn), P f := fun _ h => nomatch h
private theorem sfForall_mem_cons {P : Fn → Prop} {a : Fn} {as : List Fn} (ha : P a)
    (has : ∀ f ∈ as, P f) : ∀ f ∈ a :: as, P f :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (has _)
private theorem sfForall_mem_append {P : Fn → Prop} {l r : List Fn} (hl : ∀ f ∈ l, P f)
    (hr : ∀ f ∈ r, P f) : ∀ f ∈ l ++ r, P f :=
  fun f h => (List.mem_append.mp h).elim (hl f) (hr f)
private def sfPoolSpec (f : Fn) : Prop :=
  (lkSfRtLiveNames.contains f.name = true → sfTcBadUpstreamNames.contains f.name = false →
    f ∈ lkSfRtLiveMod.fns) ∧ (sfTcL1bNames.contains f.name = true → f ∈ lkSfAccHookMod.fns) ∧
  (sfTcL2Names.contains f.name = true → f.name ≠ "lk_tc_unfold_definition" →
    f ∈ lkSfTcEngineSccMod.fns) ∧
  (f.name = "lk_sf_tc_unfold_definition" → f = lk_sf_tc_unfold_definition)
private def sfTcRtPool_fns : List Fn :=
  Core.Abstract.lkCoreFullMod.fns ++ Env.Decl.lkDecl_fns ++ Env.WhnfCore.lkWhnfCore_fns ++
  Env.C0pp1Prelude.lkC0pp1Util_fns ++ Runtime.RbMap.lkRbMap_fns ++ Core.ExprMap.lkExprMap_fns ++
  TypeChecker.LocalCtx.lkLocalCtx_fns
private theorem sfTcRtPool_sub_rtCore {f : Fn} (h : f ∈ sfTcRtPool_fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [sfTcRtPool_fns] at h; dsimp only [lkSfRtCoreEnv_fns]
  simp only [List.mem_append] at h ⊢
  rcases h with (((((h | h) | h) | h) | h) | h) | h <;> simp [h]
private theorem not_mem_of_tree_false {xs : List String} {t : SfStrTree}
    (hc : (xs.all fun s => t.mem s) = true) {s : String} (h : t.mem s = false) :
    xs.contains s = false := by
  cases hm : xs.contains s
  · rfl
  · have ht := List.all_eq_true.mp hc s (List.contains_iff_mem.mp hm); rw [h] at ht; cases ht
private theorem sfLiveTree_complete : (lkSfRtLiveNames.all fun s => sfLiveTree.mem s) = true := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  exact hD.1.1.1.1.1.1.1
private theorem sfL2Tree_complete : (sfTcL2Names.all fun s => sfL2Tree.mem s) = true := by
  t_kernel_rfl
private theorem sfPool_disj_all_b :
    ((sfTcRtPool_fns.all fun f => !sfTcL1bNames.contains f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (lkSfAccHookMod.fns.all fun f => !sfLiveTree.mem f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (lkTcEngineOwn_fns.all fun f => f.name == "lk_tc_set_err" ||
        (!sfLiveTree.mem f.name && !sfTcL1bNames.contains f.name &&
         (f.name != "lk_sf_tc_unfold_definition"))) &&
     (Env.CertSegs.lkEnvUpstreamCert_fns.all fun f => !sfLiveTree.mem f.name &&
        !sfTcL1bNames.contains f.name && !sfL2Tree.mem f.name &&
        (f.name != "lk_sf_tc_unfold_definition")) &&
     (sfTcDeadCompNames.all fun nm => !sfLiveTree.mem nm && !sfTcL1bNames.contains nm &&
        !sfL2Tree.mem nm && (nm != "lk_sf_tc_unfold_definition")) &&
     (Env.Environment.lkEnv_fns.all fun g => !sfTcL1bNames.contains g.name &&
        !sfL2Tree.mem g.name && (g.name != "lk_sf_tc_unfold_definition") &&
        (!sfLiveTree.mem g.name || (g.name != "lk_env_attach_upstream" &&
          g.name != "lk_env_detach_upstream"))) &&
     (Env.Environment.lkEnvRt_fns.all fun g => !sfTcL1bNames.contains g.name &&
        !sfL2Tree.mem g.name && (g.name != "lk_sf_tc_unfold_definition"))) = true := by t_kernel_rfl
private theorem sfFalse_of_eq {b : Bool} (h1 : b = false) (h2 : b = true) : False := by
  rw [h1] at h2; cases h2
private theorem sfNotLive_of_f {nm : String} (hf : sfIsLiveName nm = false)
    (hl : lkSfRtLiveNames.contains nm = true) : False := by
  rw [← sfIsLiveName_eq, hf] at hl; cases hl
private theorem sfNLv {s} (h : sfLiveTree.mem s = false) (hl : lkSfRtLiveNames.contains s = true) :
    False := sfFalse_of_eq (not_mem_of_tree_false sfLiveTree_complete h) hl
private theorem sfNL2 {s} (h : sfL2Tree.mem s = false) (hl : sfTcL2Names.contains s = true) :
    False := sfFalse_of_eq (not_mem_of_tree_false sfL2Tree_complete h) hl
private theorem sfPoolSpec_of_rtCore {f : Fn} (h : f ∈ sfTcRtPool_fns) : sfPoolSpec f := by
  have ha := sfPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.1.1 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun hl _ => List.mem_filter.mpr ⟨sfTcRtPool_sub_rtCore h, hl⟩,
    fun h' => (sfFalse_of_eq hd.1.1 h').elim, fun h' _ => (sfNL2 hd.1.2 h').elim,
    fun heq => (hd.2 heq).elim⟩
private theorem sfPoolSpec_of_l1b {f : Fn} (h : f ∈ lkSfAccHookMod.fns) : sfPoolSpec f := by
  have ha := sfPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.1.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun h' _ => (sfNLv hd.1.1 h').elim, fun _ => h,
    fun h' _ => (sfNL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩
private theorem sfPoolSpec_of_engineOwn {f : Fn} (h : f ∈ lkTcEngineOwn_fns)
    (hneSet : f.name ≠ "lk_tc_set_err") : sfPoolSpec f := by
  have ha := sfPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.1.1.1.2 f h
  have hns : (f.name == "lk_tc_set_err") = false := beq_false_of_ne hneSet
  simp only [hns, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun h' _ => (sfNLv hd.1.1 h').elim, fun h' => (sfFalse_of_eq hd.1.2 h').elim,
    fun _ hneUnf => ?_, fun heq => (hd.2 heq).elim⟩
  dsimp only [lkSfTcEngineSccMod, lkSfTcEngine_fns]; apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨h, by simp [bne, hns]⟩,
    by simp [beq_false_of_ne hneUnf]⟩
private theorem sfPoolSpec_of_lkEnv {f : Fn} (h : f ∈ Env.Environment.lkEnv_fns) :
    sfPoolSpec f := by
  have ha := sfPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.1.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun hl hnb => ?_, fun h' => (sfFalse_of_eq hd.1.1.1 h').elim,
    fun h' _ => (sfNL2 hd.1.1.2 h').elim, fun heq => (hd.1.2 heq).elim⟩
  have hNotUp :
      (f.name != "lk_env_attach_upstream" && f.name != "lk_env_detach_upstream") = true := by
    have hg := hd.2; have hlt := List.all_eq_true.mp sfLiveTree_complete f.name
      (List.contains_iff_mem.mp hl); simp only [hlt, Bool.not_true, Bool.false_or] at hg; exact hg
  dsimp only [sfTcBadUpstreamNames] at hnb
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at hnb
  have hInLoc : f ∈ lkSfEnvLocalCore_fns := by
    dsimp only [lkSfEnvLocalCore_fns]; apply List.mem_append_right
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨h, hNotUp⟩,
      by simp [hnb.1, hnb.2.1, hnb.2.2.1, hnb.2.2.2.2.1]⟩
  exact List.mem_filter.mpr ⟨by dsimp only [lkSfRtCoreEnv_fns]; simp [hInLoc], hl⟩
private theorem sfPoolSpec_of_lkEnvRt {f : Fn} (h : f ∈ Env.Environment.lkEnvRt_fns)
    (h1 : (f.name == "lk_env_find_rt") = false) (h2 : (f.name == "lk_env_contains_rt") = false) :
    sfPoolSpec f := by
  have ha := sfPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  have hd := List.all_eq_true.mp ha.2 f h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  refine ⟨fun hl _ => ?_, fun h' => (sfFalse_of_eq hd.1.1 h').elim,
    fun h' _ => (sfNL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩
  have hInLoc : f ∈ lkSfEnvLocalRt_fns := List.mem_map.mpr ⟨f, h, by simp [h1, h2]⟩
  exact List.mem_filter.mpr ⟨by dsimp only [lkSfRtCoreEnv_fns]; simp [hInLoc], hl⟩
private theorem sfPoolSpec_of_disj {f : Fn} (hd : (!sfLiveTree.mem f.name &&
    !sfTcL1bNames.contains f.name && !sfL2Tree.mem f.name &&
    (f.name != "lk_sf_tc_unfold_definition")) = true) : sfPoolSpec f := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hd
  exact ⟨fun h' _ => (sfNLv hd.1.1.1 h').elim, fun h' => (sfFalse_of_eq hd.1.1.2 h').elim,
    fun h' _ => (sfNL2 hd.1.2 h').elim, fun heq => (hd.2 heq).elim⟩
private theorem sfPoolSpec_of_upstream {f : Fn} (h : f ∈ Env.CertSegs.lkEnvUpstreamCert_fns) :
    sfPoolSpec f := by
  have ha := sfPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  exact sfPoolSpec_of_disj (List.all_eq_true.mp ha.1.1.1.2 f h)
private theorem sfPoolSpec_of_dead {f : Fn} (h : sfTcDeadCompNames.contains f.name = true) :
    sfPoolSpec f := by
  have ha := sfPool_disj_all_b; simp only [Bool.and_eq_true] at ha
  exact sfPoolSpec_of_disj (List.all_eq_true.mp ha.1.1.2 f.name (List.mem_of_elem_eq_true h))
private theorem sfPoolSpec_sfEnvFindLocal : sfPoolSpec lk_sf_env_find_local :=
  ⟨fun hl _ => List.mem_filter.mpr
      ⟨by dsimp only [lkSfRtCoreEnv_fns, lkSfEnvLocalCore_fns]; simp, hl⟩,
   fun h => (sfFalse_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (sfFalse_of_eq (by t_kernel_rfl) h).elim, fun heq => by cases heq⟩
private theorem sfPoolSpec_sfEnvFindRtFn : sfPoolSpec sfEnvFindRtFn :=
  ⟨fun hl _ => List.mem_filter.mpr ⟨by
      have hIn : sfEnvFindRtFn ∈ lkSfEnvLocalRt_fns :=
        List.mem_map.mpr ⟨Env.Environment.lk_env_find_rt, List.mem_cons_self, rfl⟩
      dsimp only [lkSfRtCoreEnv_fns]; simp [hIn], hl⟩,
   fun h => (sfFalse_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (sfFalse_of_eq (by t_kernel_rfl) h).elim, fun heq => by cases heq⟩
private theorem sfPoolSpec_sfUnfoldAppSpine : sfPoolSpec lk_sf_tc_unfold_app_spine :=
  ⟨fun h _ => (sfNotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (sfFalse_of_eq (by t_kernel_rfl) h).elim,
   fun _ _ => List.mem_cons_self, fun heq => by cases heq⟩
private theorem sfPoolSpec_tcUnfoldDef : sfPoolSpec TypeChecker.State.lk_tc_unfold_definition :=
  ⟨fun h _ => (sfNotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (sfFalse_of_eq (by t_kernel_rfl) h).elim, fun _ hne => (hne rfl).elim,
   fun heq => by cases heq⟩
private theorem sfPoolSpec_tcSetErr : sfPoolSpec TypeChecker.State.lk_tc_set_err :=
  sfPoolSpec_of_l1b List.mem_cons_self
private theorem sfPoolSpec_sfTcUnfoldDef : sfPoolSpec lk_sf_tc_unfold_definition :=
  ⟨fun h _ => (sfNotLive_of_f (by t_kernel_rfl) h).elim,
   fun h => (sfFalse_of_eq (by t_kernel_rfl) h).elim,
   fun h _ => (sfFalse_of_eq (by t_kernel_rfl) h).elim, fun _ => rfl⟩
meta abbrev SfExprMap := Std.HashMap Lean.Expr Lean.Expr
meta abbrev SfPoolMaps := SfExprMap × SfExprMap × SfExprMap × SfExprMap × SfExprMap
meta partial def indexMemTreeFn (e : Lean.Expr) (w : Lean.Expr → Lean.Expr → Lean.Expr)
    (acc : SfExprMap) : Lean.MetaM SfExprMap := do
  if let .letE _ _ v b _ := e then return ← indexMemTreeFn (b.instantiate1 v) w acc
  if let some e' ← unwrapModFnsL1? e then return ← indexMemTreeFn e' w acc
  if let some (l, r) := splitAppendL1? e then
    let acc ← indexMemTreeFn l (fun x p => w x (Lean.mkApp4 (.const ``sfMem_appL []) x l r p)) acc
    return ← indexMemTreeFn r (fun x p => w x (Lean.mkApp4 (.const ``sfMem_appR []) x l r p)) acc
  match e.getAppFnArgs with
  | (``List.nil, _) => return acc
  | (``List.cons, #[_, hd, tl]) =>
    let acc := if acc.contains hd then acc
      else acc.insert hd (w hd (Lean.mkApp2 (.const ``sfMem_consH []) hd tl))
    indexMemTreeFn tl (fun x p => w x (Lean.mkApp4 (.const ``sfMem_consT []) hd x tl p)) acc
  | _ => match ← Lean.Meta.unfoldDefinition? e with
    | some e' => indexMemTreeFn e' w acc | none => return acc
meta partial def buildPoolSpecForList (e : Lean.Expr) (m : SfPoolMaps) : Lean.MetaM Lean.Expr := do
  let pFn := Lean.mkConst ``sfPoolSpec; let (rt, l1b, eng, env, envRt) := m
  if let .letE _ _ v b _ := e then return ← buildPoolSpecForList (b.instantiate1 v) m
  if let some e' ← unwrapModFnsL1? e then return ← buildPoolSpecForList e' m
  if let some (l, r) := splitAppendL1? e then
    return Lean.mkApp5 (.const ``sfForall_mem_append []) pFn l r
      (← buildPoolSpecForList l m) (← buildPoolSpecForList r m)
  match e.getAppFnArgs with
  | (``List.nil, _) => return Lean.mkApp (.const ``sfForall_mem_nil []) pFn
  | (``List.cons, #[_, hd, tl]) =>
    let rflB b := Lean.mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Bool []) (.const b [])
    let k1 n := pure (Lean.mkConst n); let k2 n p := pure (Lean.mkApp2 (.const n []) hd p)
    let elem ←
      if hd.isConstOf ``sfEnvFindRtFn then k1 ``sfPoolSpec_sfEnvFindRtFn
      else if hd.isConstOf ``lk_sf_env_find_local then k1 ``sfPoolSpec_sfEnvFindLocal
      else if hd.isConstOf ``lk_sf_tc_unfold_app_spine then k1 ``sfPoolSpec_sfUnfoldAppSpine
      else if hd.isConstOf ``TypeChecker.State.lk_tc_unfold_definition then
        k1 ``sfPoolSpec_tcUnfoldDef
      else if hd.isConstOf ``TypeChecker.State.lk_tc_set_err then k1 ``sfPoolSpec_tcSetErr
      else if hd.isConstOf ``lk_sf_tc_unfold_definition then k1 ``sfPoolSpec_sfTcUnfoldDef
      else if let some p := rt.get? hd then k2 ``sfPoolSpec_of_rtCore p
      else if let some p := env.get? hd then k2 ``sfPoolSpec_of_lkEnv p
      else if let some p := envRt.get? hd then
        pure (Lean.mkApp4 (.const ``sfPoolSpec_of_lkEnvRt []) hd p
          (rflB ``Bool.false) (rflB ``Bool.false))
      else if let some p := l1b.get? hd then k2 ``sfPoolSpec_of_l1b p
      else if let some p := eng.get? hd then
        let ne ← Lean.Meta.mkDecideProof (Lean.mkApp3 (.const ``Ne [.succ .zero])
          (.const ``String []) (Lean.mkApp (.const ``Fn.name []) hd) (Lean.toExpr "lk_tc_set_err"))
        pure (Lean.mkApp3 (.const ``sfPoolSpec_of_engineOwn []) hd p ne)
      else k2 ``sfPoolSpec_of_dead (rflB ``Bool.true)
    return Lean.mkApp5 (.const ``sfForall_mem_cons []) pFn hd tl elem (← buildPoolSpecForList tl m)
  | (c, _) =>
    if c == ``Env.Environment.lkEnv_fns || c == ``Env.CertSegs.lkEnvTableFull_fns then
      return Lean.mkConst ``sfPoolSpec_of_lkEnv
    else if c == ``Env.CertSegs.lkEnvUpstreamCert_fns then
      return Lean.mkConst ``sfPoolSpec_of_upstream
    else match ← Lean.Meta.unfoldDefinition? e with
      | some e' => buildPoolSpecForList e' m
      | none => throwError "buildPoolSpecForList: cannot unfold {e}"
private theorem sfFullCompiledTcMod_sub_sfPool : ∀ f ∈ sfFullCompiledTcMod.fns, sfPoolSpec f :=
  by_elab do
    let ix e := indexMemTreeFn e (fun _ p => p) {}
    let modFns c := Lean.mkApp (.const ``LeanQbe.T.Module.fns []) (.const c [])
    let ms : SfPoolMaps := (← ix (.const ``sfTcRtPool_fns []), ← ix (modFns ``lkSfAccHookMod),
      ← ix (.const ``lkTcEngineOwn_fns []), ← ix (.const ``Env.Environment.lkEnv_fns []),
      ← ix (.const ``Env.Environment.lkEnvRt_fns []))
    buildPoolSpecForList (modFns ``sfFullCompiledTcMod) ms
private theorem filter_split_at_getElem {fs : List Fn} {sb : Sym → Bool}
    {i : Nat} (hi : i < fs.length) (hsi : sb fs[i].name = true) :
    ∃ post, fs.filter (fun g => sb g.name) =
      ((fs.take i).filter fun g => sb g.name) ++ fs[i] :: post := by
  have hsp : fs = fs.take i ++ fs[i] :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  refine ⟨(fs.drop (i + 1)).filter fun g => sb g.name, ?_⟩
  have h2 := congrArg (List.filter fun g => sb g.name) hsp
  rw [List.filter_append, List.filter_cons, ite_eq_left hsi] at h2; exact h2
private theorem sfUnfoldDef_mem_l2 :
    { lk_sf_tc_unfold_definition with name := "lk_tc_unfold_definition" } ∈
      lkSfTcEngineSccMod.fns := by
  dsimp only [lkSfTcEngineSccMod, lkSfTcEngine_fns]; apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨TypeChecker.State.lk_tc_unfold_definition,
    List.mem_filter.mpr ⟨by simp [lkTcEngineOwn_fns, TypeChecker.State.lkTcState_fns,
      TypeChecker.State.lkTcStateSrc_fns], rfl⟩, rfl⟩
private theorem sfCleanL1bNames_sub_l1b_b :
    (sfTcCleanL1bNames.all fun n => sfTcL1bNames.contains n) = true := by t_kernel_rfl
private theorem not_mem_of_contains_false_s {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = false) : x ∉ xs := fun hm => by
  have ht := List.contains_iff_mem.mpr hm; rw [h] at ht; cases ht
private theorem sfReachL1_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hlive : lkSfRtLiveNames.contains f.name = true := by
    rw [← sfIsLiveName_eq]; exact List.all_eq_true.mp sfL1L2_checks_all.2.1 f hf
  have hnobad : sfTcBadUpstreamNames.contains f.name = false := by
    simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.1 f hf
  have hgf := sfEq_of_mem_nodup lkSfRtLiveMod_fns_nodup
    ((sfFullCompiledTcMod_sub_sfPool g hg).1 (hgnm ▸ hlive) (hgnm ▸ hnobad))
    (sfL1L2_checks_all.2.2.2.2.1.subset hf) hgnm
  subst hgf; exact hwp
private theorem sfCleanL1b_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) (hc : sfTcCleanL1bName f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  have hok := List.all_eq_true.mp sfCleanL1bNames_sub_l1b_b f.name (List.mem_of_elem_eq_true hc)
  have hgf := sfEq_of_mem_nodup (listNodup_nodup hD.1.1.1.1.1.2)
    ((sfFullCompiledTcMod_sub_sfPool g hg).2.1 (hgnm ▸ hok)) hf hgnm
  subst hgf; exact hwp
private theorem sfCleanL2_wp_sound (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns) (hc : sfTcCleanL2Name f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q X) :
    Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f.body xs m Q X := by
  obtain ⟨g, hg, hgnm, _, _, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM _ _ _ xs m Q X h
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  have hneU : f.name ≠ "lk_tc_unfold_definition" := fun heq => by
    have h0 : sfTcCleanL2D1Names.contains "lk_tc_unfold_definition" = false := by t_kernel_rfl
    simp only [sfTcCleanL2Name, sfTcL2Depth, heq, h0] at hc; cases hc
  have hIn2 : sfTcL2Names.contains f.name = true := List.all_eq_true.mp (by t_kernel_rfl :
    (lkSfTcEngineSccMod.fns.all fun x => sfTcL2Names.contains x.name) = true) f hf
  have hgf := sfEq_of_mem_nodup (listNodup_nodup hS.2)
    ((sfFullCompiledTcMod_sub_sfPool g hg).2.2.1 (hgnm ▸ hIn2) (hgnm ▸ hneU)) hf hgnm
  subst hgf; exact hwp
private theorem sfCleanGuard_of_mem_l2All {g : Sym} {a b : List Ty}
    (hmem : (g, a, b) ∈ sfTcCleanL2Sigs ++ sfTcCleanL2ExtSigs) :
    sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true := by
  rcases List.mem_append.mp hmem with h2 | he
  · obtain ⟨fg, hfg, hsig⟩ := List.mem_map.mp h2
    have hnm : fg.name = g := congrArg Prod.fst hsig
    exact Or.inr (Or.inr (hnm ▸ (List.mem_filter.mp hfg).2))
  · obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp he
    have hnm : ex.name = g := congrArg Prod.fst hsig
    have hor := Bool.or_eq_true_iff.mp (List.mem_filter.mp hex).2
    exact hor.elim (fun h1 => Or.inl (hnm ▸ h1)) (fun h1b => Or.inr (Or.inl (hnm ▸ h1b)))
private theorem func_wp_botX_env_xFree {Γ : Env} {fn : Fn} (hwf : fn.Wf)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (h : Func.wp Γ fn.body xs m Q (fun _ _ _ _ => False)) :
    Func.wp (fun g a b y m0 P _ => Γ g a b y m0 P (fun _ _ _ _ => False))
      fn.body xs m Q (fun _ _ _ _ => False) :=
  (wp_iff_wpRoInd_empty _ m).mpr (func_wpRoInd_botX_env_xFree hwf ((wp_iff_wpRoInd_empty _ m).mp h))
private theorem allFns_of_forall_s {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, allFns_of_forall_s fun g hg => h g (List.mem_cons_of_mem _ hg)⟩
private theorem sfFullCompiledTcEnv_reachL1_le_sfCanonΓL1 (ro : RoState) {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) {f : Fn} (hf : f ∈ sfTcReachL1Fns)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False)) :
    sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q X := by
  have hwfAll : AllFns Fn.Wf sfTcReachL1Mod.fns :=
    allFns_of_forall_s fun g hg => lkSfRtCoreEnv_fns_wf g (sfTcReachL1Fns_sublist_rtCore.subset hg)
  have hndReach := (sfL1L2_checks_all.2.2.2.2.1.map Fn.name).nodup lkSfRtLiveMod_fns_nodup
  have hModOk : ModuleOk (sfFullCompiledTcEnv Ψ) sfTcReachL1Mod :=
    { nodup := by change (sfTcReachL1Fns.map Fn.name ++ ([] : List Extern).map Extern.name).Nodup
                  rw [List.map_nil, List.append_nil]; exact hndReach
      fnsOk := fun pre g post hsp => by
        have htr := module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.1 hwfAll pre g post hsp
        have hgMem : g ∈ sfTcReachL1Fns := by
          change g ∈ sfTcReachL1Mod.fns; rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
        have hNoInd := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.1 g hgMem
        exact ⟨htr.1, by simpa [sfTcReachL1Mod] using htr.2, fun y m0 P E hG =>
          (wp_iff_wpRoInd_empty _ m0).mpr (func_wpRoInd_callsOk_conseq
            (Ψ₂ := fun _ _ _ _ _ _ _ => False) htr.1 htr.2 (fun _ _ _ _ _ _ _ _ hg0 => hg0)
            (fun hnf => by rw [hNoInd] at hnf; cases hnf)
            (sfReachL1_wp_sound RoState.empty hΨM hgMem hG))⟩ }
  have hnd := lkSfRtLiveMod_fns_nodup; have hSub := sfL1L2_checks_all.2.2.2.2.1
  dsimp only [sfCanonΓL1]; generalize lkSfRtLiveMod.fns = fnsL at hnd hSub ⊢
  exact foldFnEnv_embeds_moduleOk_sublist (Ψ := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ hx => hx.elim) hnd hSub hModOk rfl rfl f hf xs m Q _ X h
attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb
private theorem fnSig_env {Γ₁ Γ₂ : Env} {fs : List Fn} {g a b}
    (hm : (g, a, b) ∈ fs.map Fn.sig)
    (h : ∀ f ∈ fs, ∀ xs m Q X,
      Γ₁ f.name f.as f.rs xs m Q (fun _ _ _ _ => False) → Γ₂ f.name f.as f.rs xs m Q X)
    {xs m Q X} (h1 : Γ₁ g a b xs m Q (fun _ _ _ _ => False)) : Γ₂ g a b xs m Q X := by
  obtain ⟨fg, hfgM, hfgS⟩ := List.mem_map.mp hm
  have h1' : fg.name = g := congrArg Prod.fst hfgS
  have h2 : fg.as = a := congrArg (fun t => t.2.1) hfgS
  have h3 : fg.rs = b := congrArg (fun t => t.2.2) hfgS
  subst h1' h2 h3; exact h fg hfgM xs m Q X h1
section
variable {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
  {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
private theorem sfFullCompiledTcEnv_cleanL1b_le_sfCanonΓ1b (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E →
      sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro p a b x m0 P E)
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) (hc : sfTcCleanL1bName f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False)) :
    sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro f.name f.as f.rs xs m Q X := by
  have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
  unfold sfCanonΓ1b
  refine env_le_foldFnEnv_of_topo (ro := ro) (Ψ := Ψ)
    (Ψ' := sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro)
    (Γ_src := sfFullCompiledTcEnv Ψ) (Γ_base := sfCanonΓL1 L1Mod ro)
    (extAllowed := sfCleanL1bMod.externs.map Extern.sig) (sb := sfTcCleanL1bName)
    (by unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _)
    (listNodup_nodup hD.1.1.1.1.1.2) lkSfAccHook_fns_wf
    (fun g _ _ hmem => by
      obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
      have hnm : ex.name = g := congrArg Prod.fst hsig; subst hnm
      have hok := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.1 ex hex
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact not_mem_of_contains_false_s hok.2)
    (fun _ _ _ hmem x m0 P hsrc => by
      obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
      have hok := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.1 ex hex
      simp only [Bool.and_eq_true] at hok
      exact hL1Le _ _ _ x m0 P _ (fnSig_env (hsig ▸ List.mem_of_elem_eq_true hok.1)
        (fun _ hf' _ _ _ _ h' => sfFullCompiledTcEnv_reachL1_le_sfCanonΓL1 ro hΨM hf' h') hsrc))
    (fun _ hg hgc _ _ _ hsrc => sfCleanL1b_wp_sound ro hΨM hg hgc hsrc) ?_ f hf hc xs m Q X h
  intro i hi hci; obtain ⟨post, hsp⟩ := filter_split_at_getElem hi hci
  have hwfAll : AllFns Fn.Wf sfCleanL1bMod.fns :=
    allFns_of_forall_s fun g hg => lkSfAccHook_fns_wf g (List.mem_filter.mp hg).1
  have hCalls := (module_callsOk_of_checkAcyclicTrie sfL1L2_checks_all.2.2.2.2.2.1 hwfAll _ _ post
    hsp).2
  exact ⟨by simpa [sfCleanL1bMod] using hCalls, fun _ p a b x m0 P E hp => hΨLe p a b x m0 P E hp⟩
section
variable (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
    stepCost minFloor maxB semAt)
  (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
  (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E →
    sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro p a b x m0 P E)
include deps api modeV ro hL1Le hΨM hΨLe
omit api in
private theorem sfGuardExt_to_Γ1b {g a b}
    (hmem : (g, a, b) ∈ lkSfTcEngineSccMod.externs.map Extern.sig)
    (hGuard : sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true)
    {xs m Q X} (hComp : sfFullCompiledTcEnv Ψ g a b xs m Q (fun _ _ _ _ => False)) :
    sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro g a b xs m Q X := by
  have hExtB := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.1 (g, a, b) hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hExtB
  rcases hGuard with h1 | h1b | h2
  · have ht := hExtB.1.1; simp only [h1, ↓reduceIte] at ht
    exact sfCanonΓ1b_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X (fnSig_env
      (List.mem_of_elem_eq_true ht) (fun _ hf' _ _ _ _ h' =>
        sfFullCompiledTcEnv_reachL1_le_sfCanonΓL1 ro hΨM hf' h') hComp)
  · have ht := hExtB.1.2; simp only [h1b, ↓reduceIte] at ht
    exact fnSig_env (List.mem_of_elem_eq_true ht) (fun _ hf' _ _ _ _ h' =>
      let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
      sfFullCompiledTcEnv_cleanL1b_le_sfCanonΓ1b modeV ro hL1Le hΨM hΨLe hm' hc' h') hComp
  · rw [hExtB.2] at h2; cases h2
private theorem sfFullCompiledTcEnv_l2Depth4_le_semAt (hB4 : minFloor + 4 * stepCost ≤ maxB)
    {f : Fn} (hf : f ∈ lkSfTcEngineSccMod.fns) (hc : sfTcCleanL2Name f.name = true)
    {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ f.name f.as f.rs xs m Q (fun _ _ _ _ => False)) :
    semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) (minFloor + 4 * stepCost)
      f.name f.as f.rs xs m Q X := by
  let Γsrc : Env := fun g a b x m0 P _ =>
    (sfTcReachL1Name g = true ∨ sfTcCleanL1bName g = true ∨ sfTcCleanL2Name g = true) ∧
    sfFullCompiledTcEnv Ψ g a b x m0 P (fun _ _ _ _ => False)
  have h1le4 : 1 ≤ sfTcL2Depth f.name ∧ sfTcL2Depth f.name ≤ 4 := by
    dsimp only [sfTcCleanL2Name] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc
  refine env_le_semAt_of_l2Depth api (Γ₀ := sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro)
    (Γ_src := Γsrc) (Ψ := sfBotCodeSpec) (depth := sfTcL2Depth) (D := 4) hB4 ?_ ?_ ?_ ?_ 4
    (Nat.le_refl 4) f hf h1le4.1 h1le4.2 xs m Q X ⟨Or.inr (Or.inr hc), h⟩
  · intro g _ _ hmem; obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hmem
    have hnm : ex.name = g := congrArg Prod.fst hsig; subst hnm
    exact not_mem_of_contains_false_s
      (by simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.1 ex hex)
  · intro _ _ _ hmem _ _ _ _ ⟨hG, hC⟩
    exact sfGuardExt_to_Γ1b deps modeV ro hL1Le hΨM hΨLe hmem hG hC
  · intro g hg h1g h4g x m0 P _ ⟨_, hComp⟩
    have hcg : sfTcCleanL2Name g.name = true := by dsimp only [sfTcCleanL2Name]; simp [h1g, h4g]
    have hSt := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.1 g hg
    simp only [hcg, ↓reduceIte, Bool.and_eq_true] at hSt
    have hCC := Fn.callsOk_of_checkCallsOk hSt.2
    have hwpE := (wp_iff_wpRoInd_empty _ m0).mpr (func_wpRoInd_callsOk_conseq
      (Ψ₂ := fun _ _ _ _ _ _ _ => False) (lkSfTcEngine_fns_wf g hg) hCC
      (fun _ _ _ _ _ _ _ _ hg0 => hg0) (fun hnf => by rw [hSt.1.1] at hnf; cases hnf)
      (sfCleanL2_wp_sound RoState.empty hΨM hg hcg hComp))
    exact (wp_iff_wpRoInd_empty _ m0).mp (wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hf => hf.elim)
      _ m0 (func_wp_callsOk_noExit_conseq (lkSfTcEngine_fns_wf g hg) hCC
        (fun _ _ _ hm _ _ _ _ hG => ⟨sfCleanGuard_of_mem_l2All hm, hG⟩)
        (func_wp_botX_env_xFree (lkSfTcEngine_fns_wf g hg) hwpE)))
  · intro g hg h1g h4g
    have hcg : sfTcCleanL2Name g.name = true := by dsimp only [sfTcCleanL2Name]; simp [h1g, h4g]
    have hSt := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.1 g hg
    simp only [hcg, ↓reduceIte, Bool.and_eq_true] at hSt
    exact ⟨lkSfTcEngine_fns_wf g hg, hSt.1.1, Fn.callsOk_of_checkCallsOk hSt.1.2⟩
private theorem sfSemAt_has_sf_unfold_definition_p
    (hB5 : minFloor + sfTcNonRecDepth * stepCost ≤ maxB)
    {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" [i64, i64] [i64] xs m Q
      (fun _ _ _ _ => False)) :
    semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro)
      (minFloor + sfTcNonRecDepth * stepCost)
      "lk_tc_unfold_definition" [i64, i64] [i64] xs m Q X := by
  have h5 : sfTcNonRecDepth * stepCost = 4 * stepCost + stepCost := by
    unfold sfTcNonRecDepth; exact Nat.succ_mul 4 stepCost
  have hB4 : minFloor + 4 * stepCost ≤ maxB := by omega
  have hsc : stepCost ≤ minFloor + sfTcNonRecDepth * stepCost := by omega
  have hsub : minFloor + sfTcNonRecDepth * stepCost - stepCost = minFloor + 4 * stepCost := by omega
  obtain ⟨g, hg, hgnm, _, _, hwp0⟩ := sfFullCompiledTcEnv_sound RoState.empty Ψ hΨM _ _ _ xs m Q _ h
  have hgeq := (sfFullCompiledTcMod_sub_sfPool g hg).2.2.2 hgnm; subst hgeq
  have hChk := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.1; simp only [Bool.and_eq_true] at hChk
  have hWf : lk_sf_tc_unfold_definition.Wf := lk_sf_tc_unfold_definition_wf
  have hCC := Fn.callsOk_of_checkCallsOk hChk.2
  have hwpE : Func.wp (sfFullCompiledTcEnv Ψ) lk_sf_tc_unfold_definition.body xs m Q
      (fun _ _ _ _ => False) := (wp_iff_wpRoInd_empty _ m).mpr (func_wpRoInd_callsOk_conseq
    (Ψ₂ := fun _ _ _ _ _ _ _ => False) hWf hCC
    (fun _ _ _ _ _ _ _ _ hg0 => hg0) (fun hnf => by rw [hChk.1.1] at hnf; cases hnf) hwp0)
  have hwpG : Func.wp (fun nm a b y m1 P1 _ => (sfTcReachL1Name nm = true ∨
      sfTcCleanL1bName nm = true ∨ sfTcCleanL2Name nm = true) ∧
      sfFullCompiledTcEnv Ψ nm a b y m1 P1 (fun _ _ _ _ => False))
      lk_sf_tc_unfold_definition.body xs m Q (fun _ _ _ _ => False) :=
    func_wp_callsOk_noExit_conseq hWf hCC
      (fun _ _ _ hm _ _ _ _ hG => ⟨sfCleanGuard_of_mem_l2All hm, hG⟩)
      (func_wp_botX_env_xFree hWf hwpE)
  refine api.step sfUnfoldDef_mem_l2 (Nat.le_add_right _ _) hsc hB5 ?_; rw [hsub]
  refine wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hf => hf.elim) _ m (func_wp_callsOk_noExit_conseq
    hWf (Fn.callsOk_of_checkCallsOk hChk.1.2) ?_ hwpG)
  intro nm a b hmem y m1 P1 _ ⟨hGuard, hG⟩; rcases List.mem_append.mp hmem with hL2 | hExt
  · exact fnSig_env hL2 (fun _ hf' _ _ _ _ h' => let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
      sfFullCompiledTcEnv_l2Depth4_le_semAt deps api modeV ro hL1Le hΨM hΨLe hB4 hm' hc' h') hG
  · obtain ⟨ex, hex, hsig⟩ := List.mem_map.mp hExt
    have hNotL2 : nm ∉ lkSfTcEngineSccMod.fns.map Fn.name := by
      have hnm : ex.name = nm := congrArg Prod.fst hsig; subst hnm
      exact not_mem_of_contains_false_s
        (by simpa using List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.1 ex hex)
    exact api.hext _ _ nm a b hExt hNotL2 y m1 P1 _
      (sfGuardExt_to_Γ1b deps modeV ro hL1Le hΨM hΨLe hExt hGuard hG)
end
end
public section
/-- Closed real-compiled SingleFile external callee environment (`0` mocks, `0` open structures):
uses real `lk_sf_env_is_quot_init` on `"lk_env_is_quot_init"`, real `lk_sf_tc_unfold_definition`
on `"lk_tc_unfold_definition"` (Plain + Live Mode-V!), and `sfFullCompiledTcEnv Ψ` on all other
`113/115` `lkTcFullRecMod.externs`! -/
@[expose] def sfTcCompiledExtEnv (Ψ : CodeSpecEnv) : Env :=
  fun g a b xs m Q _ =>
    if g = "lk_env_is_quot_init" then
      ∃ (ha : a = [i64]) (hb : b = [i32]),
        Wp.lkSfEnvIsQuotInitSpec (ha ▸ xs) m (hb ▸ Q) (fun _ _ _ _ => False)
    else if g = "lk_tc_unfold_definition" then
      ∃ (ha : a = [i64, i64]) (hb : b = [i64]),
        sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" [i64, i64] [i64]
          (ha ▸ xs) m (hb ▸ Q) (fun _ _ _ _ => False)
    else sfFullCompiledTcEnv Ψ g a b xs m Q (fun _ _ _ _ => False)
/-- **Unified `115/115` Compiled Layer-1/1b/2 Extern & Lifecycle Lift (`sfTcCompiledLiftCore`):**
discharges `lk_env_is_quot_init`, depth-5 `lk_tc_unfold_definition`, all `115/115`
`lkTcFullRecMod.externs` into `semAt (sfCanonΓ1b ...) (minFloor + sfTcNonRecDepth * stepCost)`,
and all `6` callback lifecycle callees into `sfCanonΓ2`! -/
theorem sfTcCompiledLiftCore {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : ∀ p a b x m0 P E, Ψ p a b x m0 P E →
      sfCanonΨ1b L1Mod L2PlainMod semL2Plain modeV ro p a b x m0 P E) :
    let Γ1b := sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro
    let Γ2 := sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro
    (∀ B, (semAt Γ1b B).Has "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec) ∧
    (minFloor + sfTcNonRecDepth * stepCost ≤ maxB →
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" [i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False) →
        semAt Γ1b (minFloor + sfTcNonRecDepth * stepCost)
          "lk_tc_unfold_definition" [i64, i64] [i64] xs m Q X) ∧
      (∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X1 X2,
        sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q X1 →
        semAt Γ1b (minFloor + sfTcNonRecDepth * stepCost) ex.name ex.as ex.rs xs m Q X2)) ∧
    (minFloor + 4 * stepCost ≤ maxB →
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_tc_state_clear_caches" [i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_tc_state_clear_caches" [i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "c0_mheap_malloc" [i64, i64] [i64] xs m Q
        (fun _ _ _ _ => False) → Γ2 "c0_mheap_malloc" [i64, i64] [i64] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_tc_init" [i64, i64, i32, i64, i64, i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_tc_init" [i64, i64, i32, i64, i64, i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_tc_destroy" [i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_tc_destroy" [i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "c0_mheap_free" [i64, i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "c0_mheap_free" [i64, i64] [] xs m Q X) ∧
      (∀ xs m Q X, sfFullCompiledTcEnv Ψ "lk_inc" [i64] [] xs m Q
        (fun _ _ _ _ => False) → Γ2 "lk_inc" [i64] [] xs m Q X)) := by
  have hL2Γ2 : ∀ (hB4 : minFloor + 4 * stepCost ≤ maxB) {g a b}, (g, a, b) ∈ sfTcCleanL2Sigs →
      ∀ xs m Q X, sfFullCompiledTcEnv Ψ g a b xs m Q (fun _ _ _ _ => False) →
      sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro g a b xs m Q X :=
    fun hB4 {_ _ _} hm _ _ _ _ h => fnSig_env hm (fun _ hf' _ _ _ _ h' =>
      let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
      sfCanonΓ2_of_l2Api api hL2Sub modeV ro hm' (api.hbmono _ _ _ hB4 _ _ _ _ _ _ _
        (sfFullCompiledTcEnv_l2Depth4_le_semAt deps api modeV ro hL1Le hΨM hΨLe hB4 hm' hc' h'))) h
  have hL1Γ2 : ∀ {g a b}, (g, a, b) ∈ sfTcReachL1Fns.map Fn.sig → ∀ xs m Q X,
      sfFullCompiledTcEnv Ψ g a b xs m Q (fun _ _ _ _ => False) →
      sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro g a b xs m Q X :=
    fun hm _ _ _ _ h => sfCanonΓ2_of_L1 deps modeV ro hL1Le _ _ _ _ _ _ _ (fnSig_env hm
      (fun _ hf' _ _ _ _ h' => sfFullCompiledTcEnv_reachL1_le_sfCanonΓL1 ro hΨM hf' h') h)
  have hQI : ∀ B, (semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) B).Has
      "lk_env_is_quot_init" Wp.lkSfEnvIsQuotInitSpec := fun B => by
    have hC := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
    exact api.has_ext (List.mem_of_elem_eq_true hC.1) (not_mem_of_contains_false_s hC.2)
      fun xs m Q X hs => sfCanonΓ1b_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X
        (sfCanonΓL1_has_env_is_quot_init ro lkSfRtLiveMod_fns_nodup xs m Q X hs)
  refine ⟨hQI, fun hB5 => ⟨fun _ _ _ _ h =>
      sfSemAt_has_sf_unfold_definition_p deps api modeV ro hL1Le hΨM hΨLe hB5 h,
    fun ⟨nm, as, rs⟩ hex xs m Q _ X2 h => by
      dsimp only [sfTcCompiledExtEnv] at h ⊢
      by_cases hQ : nm = "lk_env_is_quot_init"
      · rw [ite_eq_left hQ] at h; obtain ⟨ha, hb, hs⟩ := h; subst hQ ha hb; exact hQI _ xs m Q X2 hs
      · rw [ite_eq_right hQ] at h
        by_cases hU : nm = "lk_tc_unfold_definition"
        · rw [ite_eq_left hU] at h; obtain ⟨ha, hb, hs⟩ := h; subst hU ha hb
          exact sfSemAt_has_sf_unfold_definition_p deps api modeV ro hL1Le hΨM hΨLe hB5 hs
        · rw [ite_eq_right hU] at h
          have h45 := Nat.mul_le_mul_right stepCost (by decide : 4 ≤ sfTcNonRecDepth)
          have hC := List.all_eq_true.mp sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.2.1
            ⟨nm, as, rs⟩ hex
          simp only [beq_false_of_ne hQ, beq_false_of_ne hU, Bool.false_or, Bool.or_eq_true,
            Bool.and_eq_true, Bool.not_eq_true'] at hC
          rcases hC with ((⟨⟨h1S, hExt⟩, hNotL2⟩ | ⟨⟨h1bS, hExt⟩, hNotL2⟩) | h2S)
          · exact api.hext _ _ nm as rs (List.mem_of_elem_eq_true hExt)
              (not_mem_of_contains_false_s hNotL2) xs m Q X2
              (sfCanonΓ1b_of_L1 deps modeV ro hL1Le _ _ _ xs m Q X2 (fnSig_env
                (List.mem_of_elem_eq_true h1S) (fun _ hf' _ _ _ _ h' =>
                  sfFullCompiledTcEnv_reachL1_le_sfCanonΓL1 ro hΨM hf' h') h))
          · exact api.hext _ _ nm as rs (List.mem_of_elem_eq_true hExt)
              (not_mem_of_contains_false_s hNotL2) xs m Q X2 (fnSig_env
                (List.mem_of_elem_eq_true h1bS) (fun _ hf' _ _ _ _ h' =>
                  let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
                  sfFullCompiledTcEnv_cleanL1b_le_sfCanonΓ1b modeV ro hL1Le hΨM hΨLe hm' hc' h') h)
          · exact api.hbmono _ _ _ (by omega) _ _ _ xs m Q X2 (fnSig_env
              (List.mem_of_elem_eq_true h2S) (fun _ hf' _ _ _ _ h' =>
                let ⟨hm', hc'⟩ := List.mem_filter.mp hf'
                sfFullCompiledTcEnv_l2Depth4_le_semAt deps api modeV ro hL1Le hΨM hΨLe
                  (by omega) hm' hc' h') h)⟩,
    fun hB4 => by
      have hS := sfL1L2_checks_all.2.2.2.2.2.2.2.2.2.2.2.2.2; simp only [Bool.and_eq_true] at hS
      exact ⟨hL2Γ2 hB4 (List.mem_of_elem_eq_true hS.1.1.2),
        hL1Γ2 (List.mem_of_elem_eq_true hS.1.1.1.1.1), hL2Γ2 hB4 (List.mem_of_elem_eq_true hS.1.2),
        hL2Γ2 hB4 (List.mem_of_elem_eq_true hS.2), hL1Γ2 (List.mem_of_elem_eq_true hS.1.1.1.1.2),
        hL1Γ2 (List.mem_of_elem_eq_true hS.1.1.1.2)⟩⟩
end
#assert_std3 sfTcCompiledExtEnv
#assert_std3 sfTcCompiledLiftCore
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundLift
