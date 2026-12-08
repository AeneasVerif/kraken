module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound2d
public import LeanQbe.T.LeanLCNF.Sem.LowerSound2e
public import LeanQbe.T.LeanLCNF.Sem.LowerSound2f
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.LeanLCNF.Sem.SpecNormEnv
meta import Lean.Elab.Tactic

/-!
# Tier-H Extended `Array.*`, `objTagNat`, and Unified `externPrim_sound` (`LowerSound2g`)

Completes Stage 2 primitive lowering soundness across the full Phase-1 non-float `isPhase1Prim` set:
* `arrayPrimExt_sound`: `mk`, `toList`, `replicate`, `getInternal`, `getInternalBorrowed`,
  `uget`, `ugetBorrowed`, `uset`, `pop`, `swap`, `swapIfInBounds`.
* `objTagNat_wp`: object runtime tag extraction.
* Top-level `externPrim_sound` dispatching across `String.*`/`String.Pos.Raw.*`, `Nat.*`,
  `Array.*`, `ByteArray.*`, `Char.*`, `Int.*`, `Int64.*`, `UIntN.*`/`USize.*` (including
  `.repr`), `getObjTagNat`, and `System.Platform.getNumBits`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec Runtime.Spec.Rt Runtime.Spec.BigNum Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings Runtime.Proofs.Full Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open LeanQbe.T.Frontend.C0
open Std.ExtHashMap

section G2OptMatch

open Lean Meta Elab Tactic

private meta def g2Whnf (e : Lean.Expr) : MetaM Lean.Expr :=
  withConfig (fun c => { c with beta := true, zeta := true, iota := true, proj := .no })
    (whnfCore e)

private meta def g2UnfoldHead? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  let env ← getEnv
  let some ci := env.find? nm | return none
  let some val := ci.value? | return none
  let val' := val.instantiateLevelParams ci.levelParams fn.constLevels!
  return some (val'.betaRev e.getAppRevArgs)

private meta partial def g2ReduceOptStep (e : Lean.Expr) : MetaM Lean.Expr := do
  if (e.isApp && e.getAppFn.isLambda) || e.isLet then
    return ← g2Whnf e
  let fn := e.getAppFn
  let some nm := fn.constName? | return e
  if nm == ``Option.casesOn || nm == ``Option.rec ||
      nm == ``List.casesOn || nm == ``List.rec ||
      nm == ``Eq.ndrec || nm == ``Eq.ndrec_symm then
    return ← g2Whnf e
  if nm == ``Option.bind && e.getAppNumArgs >= 4 then
    let optArg ← g2Whnf (e.getArg! 2)
    if optArg.isAppOf ``Option.none || optArg.isAppOf ``Option.some then
      if let some u ← g2UnfoldHead? e then
        return ← g2Whnf u
  if nm.toString.contains ".match_" || nm.toString.contains "_sparseCasesOn_" then
    let hasCtor ← e.getAppArgs.anyM fun a => do
      let a' ← g2Whnf a
      return a'.isAppOf ``Option.none || a'.isAppOf ``Option.some ||
        a'.isAppOf ``List.nil || a'.isAppOf ``List.cons ||
        a'.isAppOf ``Bool.true || a'.isAppOf ``Bool.false
    if hasCtor then
      if let some u ← g2UnfoldHead? e then
        return ← g2Whnf u
  return e

private meta partial def g2ReduceOptExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let mut cur := e
  for _ in [:24] do
    let next ← Meta.transform cur (post := fun sub => do
      return .done (← g2ReduceOptStep sub))
    if next == cur then
      return cur
    cur := next
  return cur

private meta def g2ReduceOptTactic (loc : Option Lean.Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let reduceHyp (fvarId : FVarId) (gCur : MVarId) : MetaM MVarId :=
    gCur.withContext do
      let ld ← fvarId.getDecl
      let ty ← instantiateMVars ld.type
      let ty' ← g2ReduceOptExpr ty
      if ty' == ty then return gCur
      else
        let g1 ← gCur.assert ld.userName ty' (mkFVar fvarId)
        let (_, g2) ← g1.intro1P
        g2.tryClear fvarId
  let mut gCur := g
  let mut doGoal := true
  if let some locStx := loc then
    let expanded := expandLocation locStx
    match expanded with
    | .targets hyps type =>
      doGoal := type
      let hypIds ← gCur.withContext do
        hyps.filterMapM fun h => return (← getLCtx).findFromUserName? h.getId |>.map (·.fvarId)
      for fvarId in hypIds do
        gCur ← reduceHyp fvarId gCur
    | .wildcard =>
      let fvarIds ← gCur.withContext do
        let mut out := #[]
        for ld in ← getLCtx do
          if !ld.isImplementationDetail then
            out := out.push ld.fvarId
        return out
      for fvarId in fvarIds do
        gCur ← reduceHyp fvarId gCur
  if doGoal then
    gCur ← gCur.withContext do
      let tgt ← instantiateMVars (← gCur.getType)
      let tgt' ← g2ReduceOptExpr tgt
      if tgt' != tgt then gCur.replaceTargetDefEq tgt' else pure gCur
  replaceMainGoal [gCur]

end G2OptMatch

local elab "g2_reduce_opt_match" loc:(Lean.Parser.Tactic.location)? : tactic =>
  g2ReduceOptTactic loc

private theorem dite_bool_false {c : Prop} [Decidable c] {t : c → Bool} {e : ¬c → Bool}
    (ht : ∀ hc : c, t hc = true → False) (he : ∀ hnc : ¬c, e hnc = true → False)
    (h : dite c t e = true) : False := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

local macro "g2_step_str" h:ident : tactic =>
  `(tactic| (
    g2_reduce_opt_match at $h:ident
    repeat (first
      | rw [dite_eq_left rfl] at $h:ident
      | rw [dite_eq_right (by decide)] at $h:ident)
    g2_reduce_opt_match at $h:ident))

private theorem argIdsBelow_list2_g {a0 a1 : LArg} {n : Nat}
    (h0 : argIdsBelow a0 n) (h1 : argIdsBelow a1 n) :
    ∀ a ∈ [a0, a1], argIdsBelow a n := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> assumption

private theorem argIdsBelow_list4_g {a0 a1 a2 a3 : LArg} {n : Nat}
    (h0 : argIdsBelow a0 n) (h1 : argIdsBelow a1 n)
    (h2 : argIdsBelow a2 n) (h3 : argIdsBelow a3 n) :
    ∀ a ∈ [a0, a1, a2, a3], argIdsBelow a n := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> assumption

/-! ## 1. Extended `Array.*` Runtime Bridges (`arrayPrimExt_sound`) -/

private theorem arrayMk_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg listArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt list : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_mk" [listArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hlId : argIdsBelow listArg n) (hlEv : EvalRtArg ρ listArg list)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ elems, IsListInHeap σ.objs list elems ∧
      (∀ o ∈ σ.objs, o.Wf) ∧
      (∀ v ∈ elems, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v) ∧
      if arrMaxCap < elems.length then X panicCapCode σ
      else
        let objs1 := incElemsList elems σ.objs
        (list ≠ 1#64 →
          ∃ o ∈ objs1, o.addr = list ∧
            (o.rc = 1#32 → objs1.length ≤ σ.st.workCap ∧
              lcnfHeapClosed objs1 ∧ RcSound list objs1)) ∧
        canAllocBytes σ.st (arrAllocBytes elems.length) ∧
        ∀ arr st' objs',
          arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let arrObj := mkArrObj arr 1#32 elems.length elems
          ArrCanon arrObj → DecObjRel list objs1 objs' →
          K (Word.i64 arr) { σ with st := st', objs := arrObj :: objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨elems, hl, hwf, hel, hbody⟩
  dsimp only at hbody
  have hm' := hm_rt_heap (R := R) hm
  let P : Post [i64] := fun (arr, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 arr) σ'
  have hspec : lcnfArrayMkSpec (rt, list, ()) mem P XT := by
    refine ⟨σ.st, elems, σ.objs, rtScrFrame rt σ R, hl, hwf, hel, hm', ?_⟩
    dsimp only
    by_cases hcap : arrMaxCap < elems.length
    · rw [ite_eq_left hcap] at hbody ⊢; exact hX panicCapCode σ hbody mem hm
    · rw [ite_eq_right hcap] at hbody ⊢
      rcases hbody with ⟨h1, h2, hpost⟩
      refine ⟨h1, h2, fun arr st' objs' m' c1 c2 c3 c4 hcan hdec hmObj => ?_⟩
      exact ⟨_, hinv_of_preservesMeta hinv c3, hmPost_push hmObj,
        hpost arr st' objs' c1 c2 c3 c4 hcan hdec⟩
  have hsig : ("lcnf_array_mk", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt (by simp [hlId])
    (evalRtArgs_cons hlEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig (Runtime.Spec.Strings.has_lcnf_array_mk rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

private theorem arrayToList_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_to_list" [arrArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (haId : argIdsBelow arrArg n) (haEv : EvalRtArg ρ arrArg arr)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
      (∀ o ∈ σ.objs, o.Wf) ∧
      (∀ v ∈ arrObj.fields, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = v) ∧
      let objs1 := incElemsList arrObj.fields.reverse σ.objs
      (∃ o ∈ objs1, o.addr = arr ∧
        (o.rc = 1#32 → objs1.length ≤ σ.st.workCap ∧
          lcnfHeapClosed objs1 ∧ RcSound arr objs1)) ∧
      24 * arrObj.fields.length ≤ σ.st.rem ∧
      ∀ res st' resObjs objs',
        st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        ExclListMem res arrObj.fields resObjs → DecObjRel arr objs1 objs' →
        K (Word.i64 res) { σ with st := st', objs := resObjs ++ objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨arrObj, hmA, haA, hcA, hwf, hel, hinc, hrem, hpost⟩
  have hm' := hm_rt_heap (R := R) hm
  let P : Post [i64] := fun (res, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 res) σ'
  have hspec : lcnfArrayToListSpec (rt, arr, ()) mem P (fun _ _ _ _ => False) := by
    refine ⟨σ.st, arrObj, σ.objs, rtScrFrame rt σ R, hmA, haA, hcA, hwf, hel, hinc, hrem, hm',
      fun res st' resObjs objs' m' h1 h2 h3 h4 hmObj =>
        ⟨_, hinv_of_preservesMeta hinv h1, hmPost_append hmObj,
          hpost res st' resObjs objs' h1 h2 h3 h4⟩⟩
  have hsig : ("lcnf_array_to_list", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt (by simp [haId])
    (evalRtArgs_cons haEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig (Runtime.Spec.Strings.has_lcnf_array_to_list rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) (rtCall1_h64_cont hk)

private theorem arrayReplicate_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg nArg vArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt nv vv : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_replicate" [nArg, vArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hnId : argIdsBelow nArg n) (hnEv : EvalRtArg ρ nArg nv)
    (hvId : argIdsBelow vArg n) (hvEv : EvalRtArg ρ vArg vv)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre :
      if (nv &&& 1#64) = 0#64 ∨ arrMaxCap < (nv >>> 1).toNat then X panicCapCode σ
      else
        let cnt := (nv >>> 1).toNat
        canAllocBytes σ.st (arrAllocBytes cnt) ∧ (∀ o ∈ σ.objs, o.Wf) ∧
        (cnt = 0 ∧ vv ≠ 0#64 ∧ (vv &&& 1#64) = 0#64 →
          ∃ o ∈ σ.objs, o.addr = vv ∧
            (o.rc = 1#32 → σ.objs.length ≤ σ.st.workCap ∧
              lcnfHeapClosed σ.objs ∧ RcSound vv σ.objs)) ∧
        (1 < cnt ∧ vv ≠ 0#64 ∧ (vv &&& 1#64) = 0#64 →
          ∃ o ∈ σ.objs, o.addr = vv ∧
            (o.rc ≠ 0#32 ∧ 2147483647 - o.rc.toNat < cnt - 1 →
              σ.objs.length ≤ σ.st.workCap ∧ lcnfHeapClosed σ.objs)) ∧
        ∀ arr st' objs',
          arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let arrObj := mkArrObj arr 1#32 cnt (List.replicate cnt vv)
          ArrCanon arrObj →
          (cnt = 0 → DecObjRel vv σ.objs objs') →
          (cnt = 1 → objs' = σ.objs) →
          (1 < cnt →
            if vv = 0#64 ∨ (vv &&& 1#64) ≠ 0#64 then objs' = σ.objs
            else ∃ o ∈ σ.objs, o.addr = vv ∧
              if o.rc = 0#32 ∨ o.rc.toNat + (cnt - 1) ≤ 2147483647 then
                objs' = addRcObjList vv (cnt - 1) σ.objs
              else MarkPersistRel vv σ.objs objs') →
          K (Word.i64 arr) { σ with st := st', objs := arrObj :: objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  have hm' := hm_rt_heap (R := R) hm
  let P : Post [i64] := fun (arr, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 arr) σ'
  have hspec : lcnfArrayReplicateSpec (rt, nv, vv, ()) mem P XT := by
    dsimp only [lcnfArrayReplicateSpec]
    by_cases hbad : (nv &&& 1#64) = 0#64 ∨ arrMaxCap < (nv >>> 1).toNat
    · rw [ite_eq_left hbad] at hpre ⊢; exact hX panicCapCode σ hpre mem hm
    · rw [ite_eq_right hbad] at hpre ⊢
      rcases hpre with ⟨h1, h2, h3, h4, hpost⟩
      refine ⟨σ.st, σ.objs, rtScrFrame rt σ R, h1, h2, h3, h4, hm',
        fun arr st' objs' m' c1 c2 c3 c4 c5 c6 c7 c8 hmObj =>
          ⟨_, hinv_of_preservesMeta hinv c3, hmPost_push hmObj,
            hpost arr st' objs' c1 c2 c3 c4 c5 c6 c7 c8⟩⟩
  have hsig : ("lcnf_array_replicate", [i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt (argIdsBelow_list2_g hnId hvId)
    (evalRtArgs_cons hnEv (evalRtArgs_cons hvEv (evalRtArgs_nil ρ)))
    (hΓ.rt hsig
      (Runtime.Spec.Strings.has_lcnf_array_replicate rtC0CoreEnv_sat_strings _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

private theorem arrayGetUnboxed_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg idxArg : LArg} {mode : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr idx : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ) (hmode : mode = 2 ∨ mode = 3)
    (hrun : (rtCall1 rtArg "lcnf_array_get" [imm64 1, arrArg, idxArg, imm64 mode] 64 k).run n =
      .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (harrId : argIdsBelow arrArg n) (harrEv : EvalRtArg ρ arrArg arr)
    (hidxId : argIdsBelow idxArg n) (hidxEv : EvalRtArg ρ idxArg idx)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      if h : idx.toNat < arrObj.fields.length then
        let ret := arrObj.fields[idx.toNat]'h
        (mode = 2 →
          ((ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64) → ∃ o ∈ σ.objs, o.addr = ret) ∧
          let objs' :=
            if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
            else σ.objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
          K (Word.i64 ret) { σ with objs := objs' }) ∧
        (mode = 3 → K (Word.i64 ret) σ)
      else X panicOobCode σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨arrObj, hmArr, haArr, hcArr, hwf, hbody⟩
  let scrFrame : Mem 64 → Prop := rtC0Inv rt σ.st ⋆ rtScrFrame rt σ R
  have hm' : (lcnfHeap σ.objs ⋆ scrFrame) mem := by
    rw [hstate_mem_unfold] at hm
    exact sep_cast hm (by dsimp only [scrFrame, rtScrFrame]; ac_rfl)
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hunb : (BitVec.ofNat 64 mode &&& 2#64) ≠ 0#64 := by
    rcases hmode with rfl | rfl <;> decide
  have hspec : lcnfArrayGetSpec (rt, 1#64, arr, idx, BitVec.ofNat 64 mode, ()) mem P XT := by
    refine ⟨arrObj, σ.objs, scrFrame, hmArr, haArr, hcArr, hwf, hm', ?_⟩
    dsimp only at hbody ⊢
    by_cases hlt : idx.toNat < arrObj.fields.length
    · have hnotPan : ¬ ((BitVec.ofNat 64 mode &&& 2#64) ≠ 0#64 ∧
          arrObj.fields.length ≤ idx.toNat) := fun h => absurd hlt (Nat.not_lt.mpr h.2)
      rw [dite_eq_left hlt] at hbody
      rw [ite_eq_right hnotPan]
      simp only [eq_true hunb, eq_true hlt, ↓reduceIte, dite_true]
      rcases hmode with rfl | rfl
      · have hnb : ¬ ((BitVec.ofNat 64 2 &&& 1#64) ≠ 0#64) := by decide
        simp only [hnb, false_or, not_false_eq_true, true_and]
        rcases hbody.1 rfl with ⟨hretMem, hK⟩
        refine ⟨hretMem, fun m' _ hmObj => ?_⟩
        let ret := arrObj.fields[idx.toNat]'hlt
        let objs' :=
          if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
          else σ.objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
        let σ' : HState := { σ with objs := objs' }
        have hmPost : (σ'.mem rt ⋆ R) m' := by
          rw [hstate_mem_unfold]; dsimp only [σ', objs', ret]
          exact sep_cast hmObj (by dsimp only [scrFrame, rtScrFrame]; ac_rfl)
        exact ⟨σ', hinv, hmPost, hK⟩
      · have hb3 : (BitVec.ofNat 64 3 &&& 1#64) ≠ 0#64 := by decide
        refine ⟨fun h => absurd hb3 h.1, fun m' hbmem _ => ?_⟩
        rw [hbmem hb3]
        exact ⟨σ, hinv, hm, hbody.2 rfl⟩
    · have hpan : (BitVec.ofNat 64 mode &&& 2#64) ≠ 0#64 ∧ arrObj.fields.length ≤ idx.toNat :=
        ⟨hunb, Nat.le_of_not_lt hlt⟩
      rw [dite_eq_right hlt] at hbody
      rw [ite_eq_left hpan]
      exact hX panicOobCode σ hbody mem hm
  have hsig : ("lcnf_array_get", [i64, i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt
    (argIdsBelow_list4_g (argIdsBelow_imm _ _ _) harrId hidxId (argIdsBelow_imm _ _ _))
    (evalRtArgs_cons (evalRtArg_imm64 ρ 1) (evalRtArgs_cons harrEv
      (evalRtArgs_cons hidxEv (evalRtArgs_cons (evalRtArg_imm64 ρ mode) (evalRtArgs_nil ρ)))))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_get rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

private theorem arrayUset_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg idxArg vArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr idx v : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_set" [arrArg, idxArg, vArg, imm64 1] 64 k).run n =
      .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (harrId : argIdsBelow arrArg n) (harrEv : EvalRtArg ρ arrArg arr)
    (hidxId : argIdsBelow idxArg n) (hidxEv : EvalRtArg ρ idxArg idx)
    (hvId : argIdsBelow vArg n) (hvEv : EvalRtArg ρ vArg v)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : HArrayUsetWp arr idx v K σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idxObj, hidx, ha, hc, hnotIn, hwf, hcl, hbody⟩
  have hm' := hm_rt_heap (R := R) hm
  have hmPost : ∀ {st' objs'} {m' : Mem 64},
      (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ rtScrFrame rt σ R) m' →
      ({ σ with st := st', objs := objs' }.mem rt ⋆ R) m' := by
    intro st' objs' m' hmObj
    rw [hstate_mem_unfold]; exact sep_cast hmObj (by dsimp only [rtScrFrame]; ac_rfl)
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfArraySetSpec (rt, arr, idx, v, 1#64, ()) mem P (fun _ _ _ _ => False) := by
    refine ⟨σ.st, σ.objs, idxObj, hidx, rtScrFrame rt σ R, ha, hc, hnotIn, hwf, hcl, hm', ?_⟩
    simp only [ne_eq, show (1#64 = 0#64) = False by decide, not_false_eq_true, ↓reduceIte]
    dsimp only at hbody ⊢
    by_cases hlt : idx.toNat < σ.objs[idxObj].fields.length
    · rw [dite_eq_left hlt] at hbody ⊢
      rcases hbody with ⟨h1, h2, h3, hpost⟩
      refine ⟨h1, h2, h3, fun r st' objs' m' hr0 hr8 hpm hrem hIn rObj mid1 mid2 hro hm1 hm2
          hm2eq hdec hmObj =>
        ⟨_, hinv_of_preservesMeta hinv hpm, hmPost hmObj,
          hpost r st' objs' hr0 hr8 hpm hrem hIn rObj mid1 mid2 hro hm1 hm2 hm2eq hdec⟩⟩
    · rw [dite_eq_right hlt] at hbody ⊢
      rcases hbody with ⟨hvOk, hpost⟩
      refine ⟨hvOk, fun st' objs' m' hpm hrem hdec hmObj =>
        ⟨_, hinv_of_preservesMeta hinv hpm, hmPost hmObj, hpost st' objs' hpm hrem hdec⟩⟩
  have hsig : ("lcnf_array_set", [i64, i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt
    (argIdsBelow_list4_g harrId hidxId hvId (argIdsBelow_imm _ _ _))
    (evalRtArgs_cons harrEv (evalRtArgs_cons hidxEv
      (evalRtArgs_cons hvEv (evalRtArgs_cons (evalRtArg_imm64 ρ 1) (evalRtArgs_nil ρ)))))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_set rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) (rtCall1_h64_cont hk)

private theorem arrayPop_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_pop" [arrArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (haId : argIdsBelow arrArg n) (haEv : EvalRtArg ρ arrArg arr)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : ∃ (k : Nat) (hk : k < σ.objs.length),
      let arrObj := σ.objs[k]'hk
      arrObj.addr = arr ∧ ArrCanon arrObj ∧ arrObj.addr ∉ arrObj.fields ∧
      (∀ o ∈ σ.objs, o.Wf) ∧ lcnfHeapClosed σ.objs ∧
      (arrObj.rc ≠ 1#32 →
        canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
        (∀ y ∈ σ.objs.eraseIdx k, 0 < y.rc.toInt →
          y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
      (∀ hpos : 0 < arrObj.fields.length,
        let old := arrObj.fields[arrObj.fields.length - 1]
        arrObj.rc = 1#32 → old ≠ 0#64 → (old &&& 1#64) = 0#64 →
          let mid2 := mkArrObj arr 1#32 arrObj.cap arrObj.fields.dropLast :: σ.objs.eraseIdx k
          ∀ o2 ∈ mid2, o2.addr = old → o2.rc = 1#32 →
            mid2.length ≤ σ.st.workCap ∧ lcnfHeapClosed mid2 ∧ RcSound old mid2) ∧
      ∀ r st' objs',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        (arrObj.rc = 1#32 → r = arr) →
        ∀ (rObj : LcnfObj) (mid1 mid2 : List LcnfObj),
          rObj = mkArrObj r 1#32 arrObj.cap arrObj.fields.dropLast →
          (arrObj.rc = 1#32 → mid1 = σ.objs.eraseIdx k) →
          (arrObj.rc ≠ 1#32 →
            mid1 = (incChildrenObjs arrObj.fields (σ.objs.eraseIdx k)).insertIdx k
              (arrObj.withRc (decNonExclRc arrObj.rc))) →
          mid2 = rObj :: mid1 →
          (if _ : 0 < arrObj.fields.length then
            DecObjRel (arrObj.fields[arrObj.fields.length - 1]) mid2 objs'
          else objs' = mid2) →
          K (Word.i64 r) { σ with st := st', objs := objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idxObj, hidx, ha, hc, hnotIn, hwf, hcl, h1, h2, hpost⟩
  have hm' := hm_rt_heap (R := R) hm
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfArrayPopSpec (rt, arr, ()) mem P (fun _ _ _ _ => False) := by
    refine ⟨σ.st, σ.objs, idxObj, hidx, rtScrFrame rt σ R, ha, hc, hnotIn, hwf, hcl, hm', h1, h2,
      fun r st' objs' m' hr0 hr8 hpm hrem hIn rObj mid1 mid2 hro hm1 hm2 hm2eq hdec hmObj => ?_⟩
    have hmPost : ({ σ with st := st', objs := objs' }.mem rt ⋆ R) m' := by
      rw [hstate_mem_unfold]; exact sep_cast hmObj (by dsimp only [rtScrFrame]; ac_rfl)
    exact ⟨_, hinv_of_preservesMeta hinv hpm, hmPost,
      hpost r st' objs' hr0 hr8 hpm hrem hIn rObj mid1 mid2 hro hm1 hm2 hm2eq hdec⟩
  have hsig : ("lcnf_array_pop", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt (by simp [haId])
    (evalRtArgs_cons haEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_pop rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) (rtCall1_h64_cont hk)

private theorem arraySwap_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg iArg jArg : LArg} {checkBounds : Bool}
    {cb : Nat} {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr vi vj : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ) (hcb : cb = if checkBounds then 1 else 0)
    (hrun : (rtCall1 rtArg "lcnf_array_swap" [arrArg, iArg, jArg, imm64 cb] 64 k).run n =
      .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (harrId : argIdsBelow arrArg n) (harrEv : EvalRtArg ρ arrArg arr)
    (hiId : argIdsBelow iArg n) (hiEv : EvalRtArg ρ iArg vi)
    (hjId : argIdsBelow jArg n) (hjEv : EvalRtArg ρ jArg vj)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ (idx : Nat) (hk : idx < σ.objs.length),
      let arrObj := σ.objs[idx]'hk
      let childObjs := σ.objs.eraseIdx idx
      arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
      let ui := (vi >>> 1).toNat
      let uj := (vj >>> 1).toNat
      if hi : (vi &&& 1#64) ≠ 0#64 ∧ (vj &&& 1#64) ≠ 0#64 ∧
          ui < arrObj.fields.length ∧ uj < arrObj.fields.length then
        (arrObj.rc ≠ 1#32 →
          canAllocBytes σ.st (arrAllocBytes arrObj.cap) ∧
          (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
          (∀ y ∈ childObjs, 0 < y.rc.toInt →
            y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
        ∀ r st' childObjs',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (arrObj.rc = 1#32 → r = arr ∧ st' = σ.st) →
          let elemI := arrObj.fields[ui]'hi.2.2.1
          let elemJ := arrObj.fields[uj]'hi.2.2.2
          let rObj := mkArrObj r 1#32 arrObj.cap ((arrObj.fields.set ui elemJ).set uj elemI)
          ArrCanon rObj →
          (arrObj.rc = 1#32 → childObjs' = childObjs) →
          (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
          let objs' :=
            if arrObj.rc = 1#32 then rObj :: childObjs'
            else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
          K (Word.i64 r) { σ with st := st', objs := objs' }
      else if checkBounds then K (Word.i64 arr) σ
      else X panicOobCode σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idx, hidx, ha, hc, hch, hbody⟩
  dsimp only at hbody
  let arrObj := σ.objs[idx]'hidx
  let childObjs := σ.objs.eraseIdx idx
  have hm' := hm_rt_erase (R := R) hidx hm
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfArraySwapSpec (rt, arr, vi, vj, BitVec.ofNat 64 cb, ()) mem P XT := by
    refine ⟨σ.st, arrObj, childObjs, rtScrFrame rt σ R, ha, hc, hch, hm', ?_⟩
    dsimp only
    by_cases hbounds : (vi &&& 1#64) ≠ 0#64 ∧ (vj &&& 1#64) ≠ 0#64 ∧
        (vi >>> 1).toNat < arrObj.fields.length ∧ (vj >>> 1).toNat < arrObj.fields.length
    · rw [dite_eq_left hbounds] at hbody ⊢
      rcases hbody with ⟨hneed, hpost⟩
      refine ⟨hneed, fun r st' childObjs' m' hr0 hr8 hpm hrem hIn hcan hC1 hCn hmObj => ?_⟩
      let rObj := mkArrObj r 1#32 arrObj.cap
        ((arrObj.fields.set (vi >>> 1).toNat (arrObj.fields[(vj >>> 1).toNat]'hbounds.2.2.2)).set
          (vj >>> 1).toNat (arrObj.fields[(vi >>> 1).toNat]'hbounds.2.2.1))
      let objs' :=
        if arrObj.rc = 1#32 then rObj :: childObjs'
        else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
      let σ' : HState := { σ with st := st', objs := objs' }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]; dsimp only [σ', objs']
        by_cases hrc1 : arrObj.rc = 1#32
        · simp only [hrc1, ↓reduceIte] at hmObj ⊢; rw [lcnfHeap.eq_2]
          exact sep_cast hmObj (by dsimp only [rtScrFrame, rObj]; ac_rfl)
        · simp only [hrc1, ↓reduceIte] at hmObj ⊢; rw [lcnfHeap.eq_2, lcnfHeap.eq_2]
          exact sep_cast hmObj (by dsimp only [rtScrFrame, rObj, arrObj]; ac_rfl)
      exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost,
        hpost r st' childObjs' hr0 hr8 hpm hrem hIn hcan hC1 hCn⟩
    · rw [dite_eq_right hbounds] at hbody ⊢
      cases checkBounds <;> subst hcb
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbody
        rw [ite_eq_right (by decide)]
        exact hX panicOobCode σ hbody mem hm
      · simp only [↓reduceIte] at hbody
        rw [ite_eq_left (by decide)]
        exact ⟨σ, hinv, hm, hbody⟩
  have hsig : ("lcnf_array_swap", [i64, i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt
    (argIdsBelow_list4_g harrId hiId hjId (argIdsBelow_imm _ _ _))
    (evalRtArgs_cons harrEv (evalRtArgs_cons hiEv
      (evalRtArgs_cons hjEv (evalRtArgs_cons (evalRtArg_imm64 ρ cb) (evalRtArgs_nil ρ)))))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_swap rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ h => h) (rtCall1_h64_cont hk)

public theorem arrayPrimExt_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {op : String} {args : List LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (arrayPrim rtArg op args k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hwp : HArrayPrimExtWp op ws K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  let hk64 : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
      (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m' :=
    fun r ek ρ' nr res σ' m' hnr hek hr hagr hrEv hinv' hm' hK =>
      hk r ek ρ' J nr n' 64 res σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl n J) hrEv hinv' hm' hK
  unfold HArrayPrimExtWp at hwp
  by_cases h1 : op = "mk"
  · subst h1
    rcases ws with _ | ⟨w0, _ | ⟨wlist, _ | _⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨listArg, _ | _⟩⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have hlId := hargsIds listArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hlW := hargsEv.2 (listArg, wlist) (List.mem_cons_of_mem _ List.mem_cons_self)
    g2_step_str hwp
    cases hw : wlist.toBV64? with
    | none => rw [hw] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
    | some list =>
      rw [hw] at hwp; g2_reduce_opt_match at hwp
      unfold arrayPrim at hrun
      exact arrayMk_rtCall1_wp hΓ hrun hrt hnrt hlId (hlW.toRtArgBV64 hw) hinv hm hX hwp hk64
  by_cases h2 : op = "toList"
  · subst h2
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | _⟩⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have haW := hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)
    g2_step_str hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
    | some arr =>
      rw [hwa] at hwp; g2_reduce_opt_match at hwp
      unfold arrayPrim at hrun
      exact arrayToList_rtCall1_wp hΓ hrun hrt hnrt haId (haW.toRtArgBV64 hwa) hinv hm hwp hk64
  by_cases h3 : op = "replicate"
  · subst h3
    rcases ws with _ | ⟨w0, _ | ⟨wn, _ | ⟨wv, _ | _⟩⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨nArg, _ | ⟨vArg, _ | _⟩⟩⟩
      <;> try (have hl := hargsEv.1; simp at hl; done)
    have hnId := hargsIds nArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hvId := hargsIds vArg
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnW := hargsEv.2 (nArg, wn) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hvW := hargsEv.2 (vArg, wv)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    g2_step_str hwp
    cases hwn : wn.toBV64? with
    | none => rw [hwn] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
    | some nv =>
      cases hwv : wv.toBV64? with
      | none => rw [hwn, hwv] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
      | some vv =>
        rw [hwn, hwv] at hwp; g2_reduce_opt_match at hwp
        unfold arrayPrim at hrun
        exact arrayReplicate_rtCall1_wp hΓ hrun hrt hnrt hnId (hnW.toRtArgBV64 hwn)
          hvId (hvW.toRtArgBV64 hwv) hinv hm hX hwp hk64
  by_cases h4 : op = "getInternal" ∨ op = "getInternalBorrowed"
  · rcases h4 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wi, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨iArg, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      g2_step_str hwp
      unfold HArrayPrimWp at hwp
      g2_step_str hwp
      cases hwa : wa.toBV64?; { rw [hwa] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp }
      cases hwi : wi.toBV64?;
        { rw [hwa, hwi] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp }
      rw [hwa, hwi] at hwp; g2_reduce_opt_match at hwp
      rcases hwp with ⟨arrObj, hmArr, haArr, hcArr, hwf, hrest⟩
      unfold arrayPrim at hrun)
    · exact arrayGet_rtCall1_wp hΓ (Or.inl rfl) hrun hrt hnrt (argIdsBelow_imm _ _ _)
        (evalRtArg_imm64 ρ 1) (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwa)
        (hargsIds iArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        ((hargsEv.2 (iArg, wi)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwi)
        hinv hm ⟨arrObj, hmArr, haArr, hcArr, hwf, ⟨fun _ => hrest, fun h => by cases h⟩⟩ hk64
    · exact arrayGet_rtCall1_wp hΓ (Or.inr rfl) hrun hrt hnrt (argIdsBelow_imm _ _ _)
        (evalRtArg_imm64 ρ 1) (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwa)
        (hargsIds iArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        ((hargsEv.2 (iArg, wi)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwi)
        hinv hm ⟨arrObj, hmArr, haArr, hcArr, hwf, ⟨(fun h => by cases h), fun _ => hrest⟩⟩ hk64
  by_cases h6 : op = "uget" ∨ op = "ugetBorrowed"
  · rcases h6 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wi, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨iArg, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      g2_step_str hwp
      cases hwa : wa.toBV64?; { rw [hwa] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp }
      cases hwi : wi.toBV64?;
        { rw [hwa, hwi] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp }
      rename_i arr idx
      rw [hwa, hwi] at hwp; g2_reduce_opt_match at hwp
      rcases hwp with ⟨arrObj, hmArr, haArr, hcArr, hwf, hbody⟩
      unfold arrayPrim at hrun)
    · refine arrayGetUnboxed_rtCall1_wp hΓ (Or.inl rfl) hrun hrt hnrt
        (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwa)
        (hargsIds iArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        ((hargsEv.2 (iArg, wi)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwi)
        hinv hm hX ⟨arrObj, hmArr, haArr, hcArr, hwf, ?_⟩ hk64
      by_cases hlt : idx.toNat < arrObj.fields.length
      · rw [dite_eq_left hlt] at hbody ⊢; exact ⟨fun _ => hbody, fun h => by cases h⟩
      · rw [dite_eq_right hlt] at hbody ⊢; exact hbody
    · refine arrayGetUnboxed_rtCall1_wp hΓ (Or.inr rfl) hrun hrt hnrt
        (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwa)
        (hargsIds iArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        ((hargsEv.2 (iArg, wi)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwi)
        hinv hm hX ⟨arrObj, hmArr, haArr, hcArr, hwf, ?_⟩ hk64
      by_cases hlt : idx.toNat < arrObj.fields.length
      · rw [dite_eq_left hlt] at hbody ⊢; exact ⟨(fun h => by cases h), fun _ => hbody⟩
      · rw [dite_eq_right hlt] at hbody ⊢; exact hbody
  by_cases h8 : op = "uset"
  · subst h8
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wi, _ | ⟨wv, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩
      <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨iArg, _ | ⟨vArg, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hiId := hargsIds iArg
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hvId := hargsIds vArg (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have haW := hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hiW := hargsEv.2 (iArg, wi)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hvW := hargsEv.2 (vArg, wv) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    g2_step_str hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
    | some arr =>
      cases hwi : wi.toBV64? with
      | none => rw [hwa, hwi] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
      | some idx =>
        cases hwv : wv.toBV64? with
        | none => rw [hwa, hwi, hwv] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
        | some v =>
          rw [hwa, hwi, hwv] at hwp; g2_reduce_opt_match at hwp
          unfold arrayPrim at hrun
          exact arrayUset_rtCall1_wp hΓ hrun hrt hnrt haId (haW.toRtArgBV64 hwa)
            hiId (hiW.toRtArgBV64 hwi) hvId (hvW.toRtArgBV64 hwv) hinv hm hwp hk64
  by_cases h9 : op = "pop"
  · subst h9
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | _⟩⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have haW := hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)
    g2_step_str hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
    | some arr =>
      rw [hwa] at hwp; g2_reduce_opt_match at hwp
      unfold arrayPrim at hrun
      exact arrayPop_rtCall1_wp hΓ hrun hrt hnrt haId (haW.toRtArgBV64 hwa) hinv hm hwp hk64
  by_cases h10 : op = "swap"
  · subst h10
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wi, _ | ⟨wj, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨iArg, _ | ⟨jArg, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hiId := hargsIds iArg
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hjId := hargsIds jArg (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have haW := hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hiW := hargsEv.2 (iArg, wi)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hjW := hargsEv.2 (jArg, wj) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    g2_step_str hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
    | some arr =>
      cases hwi : wi.toBV64? with
      | none => rw [hwa, hwi] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
      | some vi =>
        cases hwj : wj.toBV64? with
        | none => rw [hwa, hwi, hwj] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
        | some vj =>
          rw [hwa, hwi, hwj] at hwp; g2_reduce_opt_match at hwp
          unfold arrayPrim at hrun
          exact arraySwap_rtCall1_wp (checkBounds := false) hΓ rfl hrun hrt hnrt haId
            (haW.toRtArgBV64 hwa) hiId (hiW.toRtArgBV64 hwi) hjId (hjW.toRtArgBV64 hwj) hinv hm hX
            hwp hk64
  by_cases h11 : op = "swapIfInBounds"
  · subst h11
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wi, _ | ⟨wj, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨iArg, _ | ⟨jArg, _ | _⟩⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    have haId := hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self)
    have hiId := hargsIds iArg
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hjId := hargsIds jArg (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have haW := hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hiW := hargsEv.2 (iArg, wi)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hjW := hargsEv.2 (jArg, wj) (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    g2_step_str hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
    | some arr =>
      cases hwi : wi.toBV64? with
      | none => rw [hwa, hwi] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
      | some vi =>
        cases hwj : wj.toBV64? with
        | none => rw [hwa, hwi, hwj] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
        | some vj =>
          rw [hwa, hwi, hwj] at hwp; g2_reduce_opt_match at hwp
          unfold arrayPrim at hrun
          exact arraySwap_rtCall1_wp (checkBounds := true) hΓ rfl hrun hrt hnrt haId
            (haW.toRtArgBV64 hwa) hiId (hiW.toRtArgBV64 hwi) hjId (hjW.toRtArgBV64 hwj) hinv hm hX
            hwp hk64
  simp only [not_or] at h4 h6
  unfold HArrayPrimExtWp.match_3 at hwp
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4.1,
    dite_eq_right h4.2, dite_eq_right h6.1, dite_eq_right h6.2, dite_eq_right h8,
    dite_eq_right h9, dite_eq_right h10, dite_eq_right h11] at hwp
  exact False.elim hwp

/-! ## 2. `objTagNat_wp` and Top-Level Unified `externPrim_sound` -/

private theorem objTagNat_wp {Γ : Env} {rs : List Ty} {QT : Post rs} {XT : XPost}
    {xArg : LArg} {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt vx : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hrun : (objTagNat xArg k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hxId : argIdsBelow xArg n) (hxEv : LArg.eval ρ i64 xArg = some vx)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : if (vx &&& 1#64) ≠ 0#64 then K (Word.i64 vx) σ
      else ∃ o ∈ σ.objs, o.addr = vx ∧ o.Wf ∧
        K (Word.i64 ((BitVec.ofNat 64 o.tag <<< 1) ||| 1#64)) σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  unfold objTagNat at hrun
  refine isScalarObj_wp hrun hxEv ?_
  intro sArg ek1 ρ1 hek1 _ hagr1 hsEv
  let Inv : Val i64 → Mem 64 → Prop := fun v m1 =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m1 ∧ K (Word.i64 v) σ'
  refine withJoin1_wp (Inv := Inv) hek1 (hkMono _) ?_ ?_
  · intro r blk n2 J' hblk hr hJagr v m1 ⟨σ', hinv', hm', hK⟩ hagr rEv
    exact hk r blk _ J' (n + 4) n2 64 v σ' m1 (by omega) hblk hr
      ((hagr.mono (by omega : n ≤ n + 2)).trans hagr1)
      (hJagr.mono (by omega : n ≤ n + 2)) rEv hinv' hm' hK
  · intro j body n2 J' hn2 hbody _ hjok
    rw [lm_bind_run] at hbody
    rcases hbody with ⟨ePtr, _, hePtr, hpure⟩
    rw [lm_pure_run] at hpure
    injection hpure with hpr
    have hbod : LExpr.jnz sArg (j xArg) ePtr = body := congrArg Prod.fst hpr
    subst hbod
    refine wp_jnz hsEv ?_ ?_
    · intro htrue
      have hsc : (vx &&& 1#64) ≠ 0#64 := of_decide_eq_true htrue
      rw [ite_eq_left hsc] at hwp
      exact hjok J' xArg ρ1 mem vx (JEnvAgreeBelow.refl _ J')
        ((hagr1.eval hxId).trans hxEv) ⟨σ, hinv, hm, hwp⟩
    · intro hfalse
      have hsc : ¬ ((vx &&& 1#64) ≠ 0#64) := of_decide_eq_false hfalse
      rw [ite_eq_right hsc] at hwp
      rcases hwp with ⟨o, hmO, haO, hwf, hK⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmO
      obtain ⟨_, hmObj⟩ := hmem_focus_obj hidx hm
      have hload : loadVal mem i8 (vx + 7#64) = some (BitVec.ofNat 8 σ.objs[idx].tag) := by
        rw [← haO]; exact lcnfObjMem_load_i8_tag hwf hmObj
      have hx1 : LArg.eval ρ1 i64 xArg = some vx := (hagr1.eval hxId).trans hxEv
      refine lm_loadAt_wp hePtr hx1 (argIdsBelow_mono (by omega) hxId) hload ?_
      intro t8Arg ek2 ρ2 n3 hn3 hek2 ht8Id hagr2 ht8Ev
      refine convW_wp hek2 ht8Ev ht8Id ?_
      intro t64Arg ek3 ρ3 n4 hn4 hek3 ht64Id hagr3 ht64Ev
      have htagLt : σ.objs[idx].tag < 256 := hwf.2.2.2.2.2.1
      have hw8Eq : (BitVec.ofNat 8 σ.objs[idx].tag).setWidth 64 =
          BitVec.ofNat 64 σ.objs[idx].tag := by
        bv_omega
      rw [hw8Eq] at ht64Ev
      refine boxSmall_wp hek3 ht64Ev ?_
      intro rArg ek4 ρ4 hek4 _ _ hrEv
      rw [lm_pure_run] at hek4
      injection hek4 with hp4
      have he4 : j rArg = ek4 := congrArg Prod.fst hp4
      subst he4
      exact hjok J' rArg ρ4 mem _ (JEnvAgreeBelow.refl _ J') hrEv ⟨σ, hinv, hm, hK⟩

private theorem uintWidth?_tags_g {ty : String} {w : Nat} (h : uintWidth? ty = some w) :
    ty = "UInt8" ∨ ty = "UInt16" ∨ ty = "UInt32" ∨ ty = "UInt64" ∨ ty = "USize" := by
  unfold uintWidth? uintWidth?.match_1 at h
  try dsimp only at h
  revert h
  have step : ∀ {c : Prop} [Decidable c] {t : c → Option Nat} {e : ¬c → Option Nat}
      {P : Prop}, (∀ hc : c, t hc = some w → P) → (∀ hnc : ¬c, e hnc = some w → P) →
      dite c t e = some w → P := by
    intro c _ t e P ht he h
    by_cases hc : c
    · rw [dite_eq_left hc] at h; exact ht hc h
    · rw [dite_eq_right hc] at h; exact he hc h
  exact step (fun h _ => Or.inl h) (fun _ =>
    step (fun h _ => Or.inr (Or.inl h)) (fun _ =>
    step (fun h _ => Or.inr (Or.inr (Or.inl h))) (fun _ =>
    step (fun h _ => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ =>
    step (fun h _ => Or.inr (Or.inr (Or.inr (Or.inr h)))) (fun _ h => by cases h)))))

private theorem externPrim_uint_reduce_ext {rtArg : LArg} {name p0 p1 : String}
    {args : List LArg} {retTy : LcTy} {k : LArg → LM LExpr} {w : Nat}
    {rt : BitVec 64} {ws : List Word} {K : HPost} {X : HXPost} {σ : HState}
    (hsp : splitDot name = [p0, p1]) (hu : uintWidth? p0 = some w) :
    isPhase1Prim name args.length retTy = isPhase1UintPrim w p1 args.length retTy ∧
    externPrim rtArg name args k = uintPrim rtArg w p1 args k ∧
    (HPrim.wp rt name ws K X σ ↔
      (if p1 = "repr" then
        match ws with
        | [wa] =>
          HUintPrimWp rt w "toNat" [wa]
            (fun nw σ1 =>
              match nw.toBV64? with | some n => HNatReprFastWp n K X σ1 | none => False) σ
        | _ => False
      else HUintPrimWp rt w p1 ws K σ)) := by
  rcases uintWidth?_tags_g hu with rfl | rfl | rfl | rfl | rfl <;> (
    cases hu
    refine ⟨?_, ?_, ?_⟩
    · unfold isPhase1Prim; rw [hsp]; g2_reduce_opt_match
      repeat rw [dite_eq_right (by decide)]
      g2_reduce_opt_match; rfl
    · unfold externPrim; rw [hsp]; g2_reduce_opt_match
      repeat rw [dite_eq_right (by decide)]
      g2_reduce_opt_match; rfl
    · unfold HPrim.wp; rw [hsp]; g2_reduce_opt_match
      repeat rw [dite_eq_right (by decide)]
      rw [show uintWidth? _ = some _ from rfl]
      g2_reduce_opt_match
      by_cases hrepr : p1 = "repr"
      · subst hrepr
        rw [ite_eq_left (beq_iff_eq.mpr rfl), ite_eq_left rfl]
        rcases ws with _ | ⟨wa, _ | _⟩ <;> exact Iff.rfl
      · rw [ite_eq_right (by rw [beq_iff_eq]; exact hrepr), ite_eq_right hrepr])

private theorem lcnfOob_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg dvArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt dv : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_oob" [dvArg] 64 k).run n = .ok (e, n'))
    (_hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hdvId : argIdsBelow dvArg n) (hdvEv : EvalRtArg ρ dvArg dv)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (_hX : HXPostRel rt R X XT)
    (hwp : (dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ σ.objs, o.addr = dv ∧ o.Wf) ∧
      K (Word.i64 dv) { σ with
        objs := if dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64 then σ.objs
          else σ.objs.map fun o => if o.addr = dv then o.withRc (incRcVal o.rc) else o })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  let scrFrame : Mem 64 → Prop :=
    cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆ R
  let P : Post [i64] := fun (res, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 res) σ'
  have hspec : lcnfOobSpec (rt, dv, ()) mem P XT := by
    dsimp only [lcnfOobSpec]
    by_cases hc : dv = 0#64 ∨ (dv &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hc]
      refine ⟨σ, hinv, hm, ?_⟩
      simpa [hc] using hwp.2
    · rw [ite_eq_right hc]
      have hmemObj : ∃ o ∈ σ.objs, o.addr = dv ∧ o.Wf := by
        rcases hwp.1 with h0 | hodd | hex
        · exact False.elim (hc (Or.inl h0))
        · exact False.elim (hc (Or.inr hodd))
        · exact hex
      rcases hmemObj with ⟨o, ho, haddr, hwf⟩
      obtain ⟨idx, hidx, hget_idx⟩ := List.getElem_of_mem ho
      have hm_sep : (lcnfHeap σ.objs ⋆ (rtC0Inv rt σ.st ⋆ scrFrame)) mem := by
        rw [hstate_mem_unfold] at hm; exact sep_cast hm (by dsimp only [scrFrame]; ac_rfl)
      have hnd : (σ.objs.map LcnfObj.addr).Nodup := lcnfHeap_nodup_addrs hm_sep
      have hm_focus :
          (lcnfObjMem o ⋆ (rtC0Inv rt σ.st ⋆ lcnfHeap (σ.objs.eraseIdx idx) ⋆ scrFrame)) mem := by
        rw [lcnfHeap_eraseIdx σ.objs hidx, hget_idx] at hm_sep
        exact sep_cast hm_sep (by ac_rfl)
      refine ⟨o, rtC0Inv rt σ.st ⋆ lcnfHeap (σ.objs.eraseIdx idx) ⋆ scrFrame,
        haddr, hwf, hm_focus, fun m' hm' => ?_⟩
      let objs' := σ.objs.map fun q => if q.addr = dv then q.withRc (incRcVal q.rc) else q
      let σ' : HState := { σ with objs := objs' }
      have hset_eq : σ.objs.set idx (o.withRc (incRcVal o.rc)) = objs' := by
        dsimp only [objs']
        rw [← haddr, ← hget_idx]
        exact Runtime.Proofs.Containers.list_set_eq_map_of_nodup hnd hidx
          (fun q => q.withRc (incRcVal q.rc))
      have hidxSet : idx < (σ.objs.set idx (o.withRc (incRcVal o.rc))).length := by simp [hidx]
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]; dsimp only [σ']
        rw [← hset_eq, lcnfHeap_eraseIdx _ hidxSet, List.getElem_set_self,
          Runtime.Proofs.Containers.eraseIdx_set_eq_self]
        exact sep_cast hm' (by dsimp only [scrFrame]; ac_rfl)
      refine ⟨σ', hinv, hmPost, ?_⟩
      simpa [hc, objs', σ'] using hwp.2
  have hsig : ("lcnf_oob", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt (by simp [hdvId])
    (evalRtArgs_cons hdvEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig (Runtime.Spec.Containers.has_lcnf_oob rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ h => h) ?_
  intro ret m' ⟨σ', hinv', hm'', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  have hrEv' : LArg.eval ρ' i64 r = some ret := by simpa [BitVec.setWidth_eq] using hrEv
  exact hk r ek ρ' J nr n' 64 ret σ' m' hnr hek hr hagr (JEnvAgreeBelow.refl _ J)
    hrEv' hinv' hm'' hK

public theorem externPrim_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {name : String} {args : List LArg}
    {retTy : LcTy} {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hprim : isPhase1Prim name args.length retTy = true)
    (hrun : (externPrim rtArg name args k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hwp : HPrim.wp rt name ws K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv) (nr nk rw : Nat)
        (vr : BitVec rw) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρ → JEnvAgreeBelow n J' J →
      LArg.eval ρ' (.bits rw) r = some vr → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K ⟨.bits rw, vr⟩ σ' → LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  by_cases hsplit : ∃ rest, splitDot name = "String" :: rest
  · rcases hsplit with ⟨rest, hsp⟩
    unfold isPhase1Prim at hprim
    unfold externPrim at hrun
    unfold HPrim.wp at hwp
    rw [hsp] at hprim hrun hwp
    dsimp only at hprim hrun hwp
    rcases hwp with hwpCore | hwpExt
    · exact stringPrim_sound hΓ hprim hrun hkMono hrt hnrt hargsIds hargsEv hinv hm hX hwpCore hk
    · exact stringPrimExt_sound hΓ hrun hrt hnrt hargsIds hargsEv hinv hm hX hwpExt hk
  · have hnoStr : ∀ rest, splitDot name ≠ "String" :: rest := fun rest h => hsplit ⟨rest, h⟩
    cases hsp : splitDot name with
    | nil =>
      unfold isPhase1Prim at hprim; rw [hsp] at hprim; cases hprim
    | cons p0 rest =>
      have hstr : p0 ≠ "String" := fun he => hnoStr rest (by rw [hsp, he])
      rcases rest with _ | ⟨p1, rest2⟩
      · unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
        rw [hsp] at hprim hrun hwp
        by_cases hg : p0 = "getObjTagNat"
        · subst hg
          g2_step_str hprim; g2_step_str hrun; g2_step_str hwp
          rcases args with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩
          · cases hprim
          · rcases ws with _ | ⟨wx, _ | _⟩
            · exact absurd hargsEv.1 (by simp)
            · have hxId := hargsIds x0 List.mem_cons_self
              have hxW := hargsEv.2 (x0, wx) List.mem_cons_self
              g2_reduce_opt_match at hwp
              cases hwx : wx.toBV64? with
              | none => rw [hwx] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
              | some vx =>
                rw [hwx] at hwp; g2_reduce_opt_match at hwp
                exact objTagNat_wp hrun hkMono hxId (hxW.toBV64? hwx) hinv hm hwp hk
            · exact absurd hargsEv.1 (by simp)
          · rcases ws with _ | ⟨w0, _ | ⟨wx, _ | _⟩⟩
            · exact absurd hargsEv.1 (by simp)
            · exact absurd hargsEv.1 (by simp)
            · have hxId := hargsIds x1 (List.mem_cons_of_mem _ List.mem_cons_self)
              have hxW := hargsEv.2 (x1, wx) (List.mem_cons_of_mem _ List.mem_cons_self)
              g2_reduce_opt_match at hwp
              cases hwx : wx.toBV64? with
              | none => rw [hwx] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
              | some vx =>
                rw [hwx] at hwp; g2_reduce_opt_match at hwp
                exact objTagNat_wp hrun hkMono hxId (hxW.toBV64? hwx) hinv hm hwp hk
            · exact absurd hargsEv.1 (by simp)
          · cases hprim
        · exfalso
          g2_reduce_opt_match at hprim
          revert hprim
          repeat (first
            | refine dite_bool_false ?_ ?_
            | (intro htmp hprim
               first
               | (subst htmp; exact absurd rfl hstr)
               | (subst htmp; exact absurd rfl hg)
               | (try subst htmp; g2_reduce_opt_match at hprim;
                  first | cases hprim | revert hprim)))
      · rcases rest2 with _ | ⟨p2, rest3⟩
        · by_cases hnat : p0 = "Nat"
          · subst hnat
            unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
            rw [hsp] at hprim hrun hwp; dsimp only at hprim hrun hwp
            exact natPrim_sound hΓ hprim hrun hkMono hrt hnrt hargsIds hargsEv hinv hm hX hwp hk
          by_cases harr : p0 = "Array"
          · subst harr
            unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
            rw [hsp] at hprim hrun hwp; dsimp only at hprim hrun hwp
            rcases hwp with hwpCore | hwpExt
            · exact arrayPrim_sound hΓ hprim hrun hkMono hrt hnrt hargsIds hargsEv hinv hm hX
                hwpCore hk
            · exact arrayPrimExt_sound hΓ hrun hrt hnrt hargsIds hargsEv hinv hm hX hwpExt hk
          by_cases hba : p0 = "ByteArray"
          · subst hba
            unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
            rw [hsp] at hprim hrun hwp; dsimp only at hprim hrun hwp
            rcases hwp with hwpCore | hwpExt
            · exact byteArrayPrim_sound hΓ hprim hrun hkMono hrt hnrt hargsIds hargsEv hinv hm
                hX hwpCore hk
            · exact byteArrayPrimExt_sound hΓ hrun hrt hnrt hargsIds hargsEv hinv hm hX hwpExt hk
          by_cases hch : p0 = "Char"
          · subst hch
            unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
            rw [hsp] at hprim hrun hwp; dsimp only at hprim hrun hwp
            exact charPrim_sound hΓ hrun hkMono hrt hnrt hargsIds hargsEv hinv hm hwp hk
          by_cases hi : p0 = "Int"
          · subst hi
            unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
            rw [hsp] at hprim hrun hwp; dsimp only at hprim hrun hwp
            exact intPrim_sound hΓ hrun hkMono hrt hnrt hargsIds hargsEv hinv hm hwp hk
          by_cases hi64 : p0 = "Int64"
          · subst hi64
            unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
            rw [hsp] at hprim hrun hwp; dsimp only at hprim hrun hwp
            exact int64Prim_sound hΓ hprim hrun hkMono hrt hnrt hargsIds hargsEv hinv hm hwp hk
          by_cases hoob : p0 = "outOfBounds"
          · subst hoob
            unfold isPhase1Prim at hprim; unfold externPrim at hrun; unfold HPrim.wp at hwp
            rw [hsp] at hprim hrun hwp; g2_reduce_opt_match at hprim hrun hwp
            repeat rw [dite_eq_right (by decide)] at hprim hrun hwp
            by_cases hoob2 : p1 = "_redArg"
            · subst hoob2
              rw [dite_eq_left rfl] at hprim hrun hwp
              g2_reduce_opt_match at hprim hrun hwp
              rw [dite_eq_left rfl] at hprim hrun hwp
              g2_reduce_opt_match at hprim hrun hwp
              have hlen : args.length = 1 := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hprim; exact hprim.1
              rcases args with _ | ⟨dvArg, _ | _⟩ <;> simp at hlen
              rcases ws with _ | ⟨w0, _ | _⟩
              · exact absurd hargsEv.1 (by simp)
              · have hdvId := hargsIds dvArg List.mem_cons_self
                have hdvW := hargsEv.2 (dvArg, w0) List.mem_cons_self
                g2_reduce_opt_match at hwp
                cases hdv : w0.toBV64? with
                | none => rw [hdv] at hwp; g2_reduce_opt_match at hwp; exact False.elim hwp
                | some dv =>
                  rw [hdv] at hwp; g2_reduce_opt_match at hwp
                  have hw0 : w0 = Word.i64 dv := by
                    rcases w0 with ⟨t, val⟩
                    cases t with
                    | bits mw =>
                      delta Word.toBV64? Word.toBV64?.match_1 at hdv
                      dsimp only [Word.toBV64?._sparseCasesOn_1] at hdv
                      by_cases hm64 : mw = 64
                      · subst hm64; rw [dite_eq_left rfl] at hdv
                        injection hdv with hval; subst hval; rfl
                      · rw [dite_eq_right hm64] at hdv; cases hdv
                    | bool | float _ | pair _ _ =>
                      delta Word.toBV64? Word.toBV64?.match_1 at hdv
                      dsimp only [Word.toBV64?._sparseCasesOn_1] at hdv; cases hdv
                  rw [hw0] at hwp
                  exact lcnfOob_rtCall1_wp hΓ hrun hkMono hrt hnrt hdvId (hdvW.toRtArgBV64 hdv)
                    hinv hm hX hwp hk
              · exact absurd hargsEv.1 (by simp)
            · rw [dite_eq_left rfl] at hprim; g2_reduce_opt_match at hprim
              rw [dite_eq_right hoob2] at hprim; g2_reduce_opt_match at hprim
              rw [show uintWidth? "outOfBounds" = none from rfl] at hprim
              cases hprim
          cases hu : uintWidth? p0 with
          | none =>
            unfold isPhase1Prim at hprim; rw [hsp] at hprim; g2_reduce_opt_match at hprim
            rw [dite_eq_right hnat, dite_eq_right harr, dite_eq_right hstr, dite_eq_right hba,
              dite_eq_right hch, dite_eq_right hi, dite_eq_right hi64] at hprim
            by_cases hsys : p0 = "System"
            · subst hsys; rw [dite_eq_left rfl] at hprim; g2_reduce_opt_match at hprim
              by_cases hp1 : p1 = "Platform"
              · subst hp1; rw [dite_eq_left rfl] at hprim; g2_reduce_opt_match at hprim
                rw [show uintWidth? "System" = none from rfl] at hprim; cases hprim
              · rw [dite_eq_right hp1] at hprim; g2_reduce_opt_match at hprim
                rw [show uintWidth? "System" = none from rfl] at hprim; cases hprim
            · rw [dite_eq_right hsys] at hprim
              by_cases hgot : p0 = "getObjTagNat"
              · subst hgot; rw [dite_eq_left rfl] at hprim; g2_reduce_opt_match at hprim
                rw [show uintWidth? "getObjTagNat" = none from rfl] at hprim; cases hprim
              · rw [dite_eq_right hgot, dite_eq_right hoob] at hprim
                g2_reduce_opt_match at hprim; rw [hu] at hprim; cases hprim
          | some w =>
            have ⟨hp', hr', hw'⟩ := externPrim_uint_reduce_ext
              (rtArg := rtArg) (args := args) (retTy := retTy) (k := k)
              (rt := rt) (ws := ws) (K := K) (X := X) (σ := σ) hsp hu
            rw [hp'] at hprim
            rw [hr'] at hrun
            rw [hw'] at hwp
            by_cases hrepr : p1 = "repr"
            · subst hrepr
              rw [ite_eq_left rfl] at hwp
              rcases ws with _ | ⟨wa, _ | _⟩ <;> try exact False.elim hwp
              rcases args with _ | ⟨aArg, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
              have haId := hargsIds aArg List.mem_cons_self
              have haW := hargsEv.2 (aArg, wa) List.mem_cons_self
              exact uintPrimRepr_wp hΓ hrun hkMono hrt hnrt haId haW hinv hm hX hwp hk
            · rw [ite_eq_right hrepr] at hwp
              exact uintPrim_sound hΓ (uintWidth?_cases hu) hprim hrepr hrun hkMono hrt hnrt
                hargsIds hargsEv hinv hm hwp hk
        · rcases rest3 with _ | ⟨p3, rest4⟩
          · by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
            · rcases hsys with ⟨rfl, rfl, rfl⟩
              unfold externPrim at hrun; unfold HPrim.wp at hwp
              rw [hsp] at hrun hwp; dsimp only at hrun hwp
              exact hk (imm64 (2 * 64 + 1)) e ρ J n n' 64 (BitVec.ofNat 64 (2 * 64 + 1)) σ mem
                (Nat.le_refl n) hrun (argIdsBelow_imm i64 _ n) (VEnvAgreeBelow.refl n ρ)
                (JEnvAgreeBelow.refl n J) (LArg.eval_imm_self ρ i64 _) hinv hm hwp
            · exfalso
              unfold isPhase1Prim at hprim; rw [hsp] at hprim; g2_reduce_opt_match at hprim
              revert hprim
              repeat (first
                | refine dite_bool_false ?_ ?_
                | (intro htmp hprim
                   first
                   | (subst htmp; exact absurd rfl hstr)
                   | (try subst htmp; g2_reduce_opt_match at hprim;
                      first | cases hprim | exact absurd ⟨rfl, rfl, rfl⟩ hsys | revert hprim)))
          · exfalso
            unfold isPhase1Prim at hprim; rw [hsp] at hprim; g2_reduce_opt_match at hprim
            revert hprim
            repeat (first
              | refine dite_bool_false ?_ ?_
              | (intro htmp hprim
                 first
                 | (subst htmp; exact absurd rfl hstr)
                 | (try subst htmp; g2_reduce_opt_match at hprim;
                    first | cases hprim | revert hprim)))

end LeanQbe.T.LeanLCNF.Sem
