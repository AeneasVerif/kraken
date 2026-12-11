module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound2a
public import LeanQbe.T.LeanLCNF.Sem.LowerSound2b
public import LeanQbe.T.LeanLCNF.Sem.LowerSound2c
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.LeanLCNF.Sem.SpecNormEnv

/-!
# Tier-H `Array.*`, Miscellaneous `LMMono`, `objTagNat`, and `externPrim` Soundness (`LowerSound2d`)

Part 2 of the container / external-primitive Stage 2 proofs on top of `LowerSound2c`:
1. `Array.*` monotonicity and simulation (`arrayPrim_mono`, `arrayPrim_sound`).
2. `LMMono` monotonicity lemmas for `floatPrim`, `charPrim`, `intPrim`, `int64Prim`,
   `objTagNat`, and `externPrim`.
3. `objTagNat_wp` and top-level `externPrim_sound` covering every `isPhase1Prim` operation.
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

/-! ## 1. `Array.*` Monotonicity & Simulation (`arrayPrim_sound`) -/

public theorem arrayPrim_mono {rt : LArg} {op : String} {args : List LArg} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (arrayPrim rt op args k) := by
  unfold arrayPrim arrayPrim.match_1
  dsimp only
  repeat (
    first
    | exact lfail_mono
    | refine lmMono_dite (fun h => ?_) (fun _ => ?_)
    | (subst h
       rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
       dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2] <;>
       first
       | exact lfail_mono
       | exact hk _
       | exact loadAt_mono fun _ => boxSmall_mono hk
       | exact loadAt_mono hk
       | exact rtCall1_mono hk))

public theorem arrayMkEmpty_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg capArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt cap : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_mk_empty" [capArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hcapId : argIdsBelow capArg n) (hcapEv : EvalRtArg ρ capArg cap)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre :
      let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
      if c ≤ arrMaxCap then
        canAllocBytes σ.st (arrAllocBytes c) ∧
        ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          let arrObj := mkArrObj p 1#32 c []
          ArrCanon arrObj → K (Word.i64 p) { σ with st := st', objs := arrObj :: σ.objs }
      else X panicCapCode σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  let scrFrame : Mem 64 → Prop :=
    cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R
  have hm' : (rtC0Inv rt σ.st ⋆ scrFrame) mem := by
    rw [hstate_mem_unfold] at hm; exact sep_cast hm (by dsimp only [scrFrame]; ac_rfl)
  let P : Post [i64] := fun (p, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 p) σ'
  have hspec : lcnfArrayMkEmptySpec (rt, cap, ()) mem P XT := by
    dsimp only [lcnfArrayMkEmptySpec] at hpre ⊢
    by_cases hc : (if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0) ≤ arrMaxCap
    · rw [ite_eq_left hc] at hpre ⊢
      refine ⟨σ.st, scrFrame, hpre.1, hm', fun p st' m' hp0 hp8 hpm hrem hcan hmObj => ?_⟩
      let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
      let arrObj := mkArrObj p 1#32 c []
      let σ' : HState := { σ with st := st', objs := arrObj :: σ.objs }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]; dsimp only [σ']; rw [lcnfHeap.eq_2]
        exact sep_cast hmObj (by dsimp only [scrFrame]; ac_rfl)
      exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost, hpre.2 p st' hp0 hp8 hpm hrem hcan⟩
    · rw [ite_eq_right hc] at hpre ⊢
      exact hX panicCapCode σ hpre mem hm
  have hsig : ("lcnf_array_mk_empty", [i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt (by simp [hcapId])
    (evalRtArgs_cons hcapEv (evalRtArgs_nil ρ))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_mk_empty rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ h => h) ?_
  intro ret m' ⟨σ', hinv', hm'', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  have hrEv' : LArg.eval ρ' i64 r = some ret := by simpa [BitVec.setWidth_eq] using hrEv
  exact hk r ek ρ' nr ret σ' m' hnr hek hr hagr hrEv' hinv' hm'' hK

public theorem arrayPush_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg vArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr v : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_push" [arrArg, vArg] 64 k).run n = .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (harrId : argIdsBelow arrArg n) (harrEv : EvalRtArg ρ arrArg arr)
    (hvId : argIdsBelow vArg n) (hvEv : EvalRtArg ρ vArg v)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hpre : ∃ (idx : Nat) (hidx : idx < σ.objs.length),
      let arrObj := σ.objs[idx]'hidx
      let childObjs := σ.objs.eraseIdx idx
      arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
      (arrObj.rc ≠ 1#32 →
        (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
        (∀ y ∈ childObjs, 0 < y.rc.toInt →
          y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
      if arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap then X panicCapCode σ
      else
        let newCap := arrEnsureCap arrObj.fields.length arrObj.cap 1#64
        let needAlloc := arrObj.rc ≠ 1#32 ∨ arrObj.fields.length ≥ arrObj.cap
        (needAlloc → canAllocBytes σ.st (arrAllocBytes newCap)) ∧
        ∀ r st' childObjs',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
          (arrObj.rc = 1#32 → arrObj.fields.length < arrObj.cap → r = arr ∧ st' = σ.st) →
          let rObj := mkArrObj r 1#32 newCap (arrObj.fields ++ [v])
          ArrCanon rObj →
          (arrObj.rc = 1#32 → childObjs' = childObjs) →
          (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
          let objs' :=
            if arrObj.rc = 1#32 then rObj :: childObjs'
            else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
          K (Word.i64 r) { σ with st := st', objs := objs' })
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idx, hidx, ha, hc, hch, hrc, hbody⟩
  let arrObj := σ.objs[idx]'hidx
  let childObjs := σ.objs.eraseIdx idx
  let scrFrame : Mem 64 → Prop :=
    cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆ R
  have hm' : (rtC0Inv rt σ.st ⋆ lcnfObjMem arrObj ⋆ lcnfHeap childObjs ⋆ scrFrame) mem := by
    rw [hstate_mem_unfold, lcnfHeap_eraseIdx σ.objs hidx] at hm
    exact sep_cast hm (by dsimp only [scrFrame, arrObj, childObjs]; ac_rfl)
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfArrayPushSpec (rt, arr, v, ()) mem P XT := by
    refine ⟨σ.st, arrObj, childObjs, scrFrame, ha, hc, hch, hm', hrc, ?_⟩
    dsimp only at hbody ⊢
    by_cases hp : arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap
    · rw [ite_eq_left hp] at hbody ⊢; exact hX panicCapCode σ hbody mem hm
    · rw [ite_eq_right hp] at hbody ⊢
      rcases hbody with ⟨hneed, hpost⟩
      refine ⟨hneed, fun r st' childObjs' m' hr0 hr8 hpm hrem hIn hcan hC1 hCn hmObj => ?_⟩
      let newCap := arrEnsureCap arrObj.fields.length arrObj.cap 1#64
      let rObj := mkArrObj r 1#32 newCap (arrObj.fields ++ [v])
      let objs' :=
        if arrObj.rc = 1#32 then rObj :: childObjs'
        else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
      let σ' : HState := { σ with st := st', objs := objs' }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]
        dsimp only [σ', objs']
        by_cases hrc1 : arrObj.rc = 1#32
        · simp only [hrc1, ↓reduceIte] at hmObj ⊢
          rw [lcnfHeap.eq_2]
          exact sep_cast hmObj (by dsimp only [scrFrame, newCap, rObj]; ac_rfl)
        · simp only [hrc1, ↓reduceIte] at hmObj ⊢
          rw [lcnfHeap.eq_2, lcnfHeap.eq_2]
          exact sep_cast hmObj (by dsimp only [scrFrame, newCap, rObj, arrObj]; ac_rfl)
      exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost,
        hpost r st' childObjs' hr0 hr8 hpm hrem hIn hcan hC1 hCn⟩
  have hsig : ("lcnf_array_push", [i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  refine rtCall1_wp hrun hrt hnrt (by simp [harrId, hvId])
    (evalRtArgs_cons harrEv (evalRtArgs_cons hvEv (evalRtArgs_nil ρ)))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_push rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ h => h) ?_
  intro ret m' ⟨σ', hinv', hm'', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  have hrEv' : LArg.eval ρ' i64 r = some ret := by simpa [BitVec.setWidth_eq] using hrEv
  exact hk r ek ρ' nr ret σ' m' hnr hek hr hagr hrEv' hinv' hm'' hK

public theorem arrayGet_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg dvArg arrArg idxArg : LArg} {mode : Nat}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt dv arr idx : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ) (hmode : mode = 0 ∨ mode = 1)
    (hrun : (rtCall1 rtArg "lcnf_array_get" [dvArg, arrArg, idxArg, imm64 mode] 64 k).run n =
      .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hdvId : argIdsBelow dvArg n) (hdvEv : EvalRtArg ρ dvArg dv)
    (harrId : argIdsBelow arrArg n) (harrEv : EvalRtArg ρ arrArg arr)
    (hidxId : argIdsBelow idxArg n) (hidxEv : EvalRtArg ρ idxArg idx)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      let ret :=
        if (idx &&& 1#64) ≠ 0#64 then
          if h : (idx >>> 1).toNat < arrObj.fields.length then arrObj.fields[(idx >>> 1).toNat]
          else dv
        else dv
      (mode = 0 →
        ((ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64) → ∃ o ∈ σ.objs, o.addr = ret) ∧
        let objs' :=
          if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
          else σ.objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
        K (Word.i64 ret) { σ with objs := objs' }) ∧
      (mode = 1 → K (Word.i64 ret) σ))
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨arrObj, hmArr, haArr, hcArr, hwf, hbody⟩
  let scrFrame : Mem 64 → Prop :=
    rtC0Inv rt σ.st ⋆ cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆ R
  have hm' : (lcnfHeap σ.objs ⋆ scrFrame) mem := by
    rw [hstate_mem_unfold] at hm; exact sep_cast hm (by dsimp only [scrFrame]; ac_rfl)
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfArrayGetSpec (rt, dv, arr, idx, BitVec.ofNat 64 mode, ()) mem P
      (fun _ _ _ _ => False) := by
    refine ⟨arrObj, σ.objs, scrFrame, hmArr, haArr, hcArr, hwf, hm', ?_⟩
    dsimp only at hbody ⊢
    have hnunb : ¬ ((BitVec.ofNat 64 mode &&& 2#64) ≠ 0#64) := by
      rcases hmode with rfl | rfl <;> decide
    have hnotPan : ¬ ((BitVec.ofNat 64 mode &&& 2#64) ≠ 0#64 ∧
        arrObj.fields.length ≤ idx.toNat) := fun h => hnunb h.1
    rw [ite_eq_right hnotPan]
    simp only [hnunb, ↓reduceIte]
    rcases hmode with rfl | rfl
    · have hnb : ¬ ((BitVec.ofNat 64 0 &&& 1#64) ≠ 0#64) := by decide
      simp only [hnb, false_or, not_false_eq_true, true_and]
      rcases hbody.1 rfl with ⟨hretMem, hK⟩
      refine ⟨hretMem, fun m' hbmem hmObj => ?_⟩
      let ret :=
        if (idx &&& 1#64) ≠ 0#64 then
          if h : (idx >>> 1).toNat < arrObj.fields.length then arrObj.fields[(idx >>> 1).toNat]
          else dv
        else dv
      let objs' :=
        if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
        else σ.objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
      let σ' : HState := { σ with objs := objs' }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]
        dsimp only [σ', objs', ret]
        exact sep_cast hmObj (by dsimp only [scrFrame]; ac_rfl)
      exact ⟨σ', hinv, hmPost, hK⟩
    · refine ⟨fun h => absurd (by decide : (1#64 &&& 1#64) ≠ 0#64) h.1, fun m' hbmem _ => ?_⟩
      have hmEq : m' = mem := hbmem (by decide)
      rw [hmEq]
      exact ⟨σ, hinv, hm, hbody.2 rfl⟩
  have hsig : ("lcnf_array_get", [i64, i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  have hids : ∀ a ∈ [dvArg, arrArg, idxArg, imm64 mode], argIdsBelow a n := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hdvId
    · exact harrId
    · exact hidxId
    · exact argIdsBelow_imm _ _ _
  refine rtCall1_wp hrun hrt hnrt hids
    (evalRtArgs_cons hdvEv (evalRtArgs_cons harrEv
      (evalRtArgs_cons hidxEv (evalRtArgs_cons (evalRtArg_imm64 ρ mode) (evalRtArgs_nil ρ)))))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_get rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) ?_
  intro ret m' ⟨σ', hinv', hm'', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  have hrEv' : LArg.eval ρ' i64 r = some ret := by simpa [BitVec.setWidth_eq] using hrEv
  exact hk r ek ρ' nr ret σ' m' hnr hek hr hagr hrEv' hinv' hm'' hK

public theorem arraySet_rtCall1_wp {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg arrArg idxArg vArg : LArg}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt arr idx v : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {K : HPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (rtCall1 rtArg "lcnf_array_set" [arrArg, idxArg, vArg, imm64 0] 64 k).run n =
      .ok (e, n'))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (harrId : argIdsBelow arrArg n) (harrEv : EvalRtArg ρ arrArg arr)
    (hidxId : argIdsBelow idxArg n) (hidxEv : EvalRtArg ρ idxArg idx)
    (hvId : argIdsBelow vArg n) (hvEv : EvalRtArg ρ vArg v)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hpre : HArraySetWp arr idx v K σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat)
        (res : BitVec 64) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, n') → argIdsBelow r nr → VEnvAgreeBelow n ρ' ρ →
      LArg.eval ρ' i64 r = some res → HInv rt σ' → (σ'.mem rt ⋆ R) m' →
      K (Word.i64 res) σ' → LExpr.wp Γ QT XT ek ρ' J m') :
    LExpr.wp Γ QT XT e ρ J mem := by
  rcases hpre with ⟨idxObj, hidx, ha, hc, hnotIn, hwf, hcl, hbody⟩
  let scrFrame : Mem 64 → Prop :=
    cell64 (rt + 33672#64) σ.scr ⋆
    cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
    array64 σ.scr σ.scrLimbs ⋆ R
  have hm' : (rtC0Inv rt σ.st ⋆ lcnfHeap σ.objs ⋆ scrFrame) mem := by
    rw [hstate_mem_unfold] at hm; exact sep_cast hm (by dsimp only [scrFrame]; ac_rfl)
  let P : Post [i64] := fun (r, ()) m' =>
    ∃ σ' : HState, HInv rt σ' ∧ (σ'.mem rt ⋆ R) m' ∧ K (Word.i64 r) σ'
  have hspec : lcnfArraySetSpec (rt, arr, idx, v, 0#64, ()) mem P (fun _ _ _ _ => False) := by
    refine ⟨σ.st, σ.objs, idxObj, hidx, scrFrame, ha, hc, hnotIn, hwf, hcl, hm', ?_⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    dsimp only at hbody ⊢
    by_cases hlt : (if ¬(idx &&& 1#64 = 0#64) then (idx >>> 1).toNat
        else σ.objs[idxObj].fields.length) < σ.objs[idxObj].fields.length
    · rw [dite_eq_left hlt]
      have hlt' : (if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
          else σ.objs[idxObj].fields.length) < σ.objs[idxObj].fields.length := hlt
      rw [dite_eq_left hlt'] at hbody
      rcases hbody with ⟨h1, h2, h3, hpost⟩
      refine ⟨h1, h2, h3, fun r st' objs' m' hr0 hr8 hpm hrem hIn rObj mid1 mid2 hro hm1 hm2
          hm2eq hdec hmObj => ?_⟩
      let σ' : HState := { σ with st := st', objs := objs' }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]; exact sep_cast hmObj (by dsimp only [scrFrame, σ']; ac_rfl)
      exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost,
        hpost r st' objs' hr0 hr8 hpm hrem hIn rObj mid1 mid2 hro hm1 hm2 hm2eq hdec⟩
    · rw [dite_eq_right hlt]
      have hlt' : ¬((if (idx &&& 1#64) ≠ 0#64 then (idx >>> 1).toNat
          else σ.objs[idxObj].fields.length) < σ.objs[idxObj].fields.length) := hlt
      rw [dite_eq_right hlt'] at hbody
      rcases hbody with ⟨hvOk, hpost⟩
      refine ⟨hvOk, fun st' objs' m' hpm hrem hdec hmObj => ?_⟩
      let σ' : HState := { σ with st := st', objs := objs' }
      have hmPost : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]; exact sep_cast hmObj (by dsimp only [scrFrame, σ']; ac_rfl)
      exact ⟨σ', hinv_of_preservesMeta hinv hpm, hmPost, hpost st' objs' hpm hrem hdec⟩
  have hsig : ("lcnf_array_set", [i64, i64, i64, i64, i64], [i64]) ∈ rtCoreCallSigs := by decide
  have hids : ∀ a ∈ [arrArg, idxArg, vArg, imm64 0], argIdsBelow a n := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact harrId
    · exact hidxId
    · exact hvId
    · exact argIdsBelow_imm _ _ _
  refine rtCall1_wp hrun hrt hnrt hids
    (evalRtArgs_cons harrEv (evalRtArgs_cons hidxEv
      (evalRtArgs_cons hvEv (evalRtArgs_cons (evalRtArg_imm64 ρ 0) (evalRtArgs_nil ρ)))))
    (hΓ.rt hsig
      (Runtime.Spec.Containers.has_lcnf_array_set rtC0CoreEnv_sat_containers _ _ _ _ hspec))
    (fun _ _ _ _ hf => False.elim hf) ?_
  intro ret m' ⟨σ', hinv', hm'', hK⟩ r ek ρ' nr hnr hek hr hagr hrEv
  have hrEv' : LArg.eval ρ' i64 r = some ret := by simpa [BitVec.setWidth_eq] using hrEv
  exact hk r ek ρ' nr ret σ' m' hnr hek hr hagr hrEv' hinv' hm'' hK

private theorem dite_true_false {c : Prop} [Decidable c] {t : c → Prop} {e : ¬c → Prop}
    (ht : ∀ hc : c, t hc → False) (he : ∀ hnc : ¬c, e hnc → False) (h : dite c t e) : False := by
  by_cases hc : c
  · rw [dite_eq_left hc] at h; exact ht hc h
  · rw [dite_eq_right hc] at h; exact he hc h

private theorem hArrayPrimWp_other_false {op : String} {ws : List Word}
    {K : HPost} {X : HXPost} {σ : HState}
    (h1 : op ≠ "empty") (h2a : op ≠ "size") (h2b : op ≠ "usize")
    (h3a : op ≠ "mkEmpty") (h3b : op ≠ "emptyWithCapacity") (h4 : op ≠ "push")
    (h5a : op ≠ "get!Internal") (h5b : op ≠ "get!InternalBorrowed")
    (h6 : op ≠ "propagateMark") (h7 : op ≠ "set!") (h8 : op ≠ "set")
    (hwp : HArrayPrimWp op ws K X σ) : False := by
  unfold HArrayPrimWp HArrayPrimWp.match_3 at hwp
  dsimp only at hwp
  revert hwp
  repeat (first
    | exact False.elim
    | refine dite_true_false (fun hc h => by
        subst hc
        first
        | exact h1 rfl | exact h2a rfl | exact h2b rfl | exact h3a rfl | exact h3b rfl
        | exact h4 rfl | exact h5a rfl | exact h5b rfl | exact h6 rfl | exact h7 rfl
        | exact h8 rfl | exact h) (fun _ => ?_))

public theorem arrayPrim_sound {m : LcModule} {Δ : HEnv} {Γ : Env} {rs : List Ty}
    {QT : Post rs} {XT : XPost} {rtArg : LArg} {op : String} {args : List LArg}
    {retTy : LcTy} {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {ρ : Frontend.C0.VEnv} {J : JEnv} {mem : Mem 64} {rt : BitVec 64} {σ : HState}
    {R : Mem 64 → Prop} {ws : List Word} {K : HPost} {X : HXPost}
    (hΓ : HCallEnvOk m Δ Γ)
    (_hprim : isPhase1ArrayPrim op args.length retTy = true)
    (hrun : (arrayPrim rtArg op args k).run n = .ok (e, n'))
    (_hkMono : ∀ r, LMMono (k r))
    (hrt : LArg.eval ρ i64 rtArg = some rt) (hnrt : argIdsBelow rtArg n)
    (hargsIds : ∀ a ∈ args, argIdsBelow a n) (hargsEv : EvalWordArgs ρ args ws)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem) (hX : HXPostRel rt R X XT)
    (hwp : HArrayPrimWp op ws K X σ)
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
  by_cases h1 : op = "empty"
  · subst h1
    rcases ws with _ | ⟨w0, _ | _⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | _⟩ <;> try (have hl := hargsEv.1; simp at hl; done)
    change canAllocBytes σ.st (arrAllocBytes 0) ∧
      ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let arrObj := mkArrObj p 1#32 0 []
        ArrCanon arrObj → K (Word.i64 p) { σ with st := st', objs := arrObj :: σ.objs } at hwp
    unfold arrayPrim at hrun
    refine arrayMkEmpty_rtCall1_wp hΓ hrun hrt hnrt (argIdsBelow_imm i64 1#64 n)
      (evalRtArg_imm64 ρ 1) hinv hm hX ?_ hk64
    have hc0 : (if (1#64 &&& 1#64) ≠ 0#64 then (1#64 >>> 1).toNat else 0) = 0 := by decide
    have hle : 0 ≤ arrMaxCap := by decide
    simpa [hc0, hle] using hwp
  by_cases h2 : op = "size" ∨ op = "usize"
  · rcases h2 with rfl | rfl
    · rcases ws with _ | ⟨w0, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | _⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      change (match wa.toBV64? with
        | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
            K (Word.i64 ((BitVec.ofNat 64 arrObj.fields.length <<< 1) ||| 1#64)) σ
        | none => False) at hwp
      cases hwa : wa.toBV64? with
      | none => rw [hwa] at hwp; exact False.elim hwp
      | some arr =>
      rw [hwa] at hwp; dsimp only at hwp
      rcases hwp with ⟨arrObj, hmArr, haArr, hcArr, hK⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmArr
      obtain ⟨_, hmObj⟩ := hmem_focus_obj hidx hm
      have hload : loadVal mem i64 (arr + BitVec.ofNat 64 8) =
          some (BitVec.ofNat 64 σ.objs[idx].fields.length) := by
        rw [← haArr]; exact lcnfObjMem_load_fieldsLen_array hcArr hmObj
      unfold arrayPrim at hrun
      refine lm_loadAt_wp hrun ((hargsEv.2 (arrArg, wa)
          (List.mem_cons_of_mem _ List.mem_cons_self)).toBV64? hwa)
        (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self)) hload ?_
      intro szArg ek1 ρ1 n1 hn1 hek1 _ hagr1 hszEv
      refine boxSmall_wp hek1 hszEv ?_
      intro rArg ek2 ρ2 hek2 hrId hagr2 hrEv
      exact hk rArg ek2 ρ2 J (n1 + 2) n' 64 _ σ mem (by omega) hek2 hrId
        ((hagr2.mono (by omega : n ≤ n1)).trans hagr1) (JEnvAgreeBelow.refl n J) hrEv hinv hm hK
    · rcases ws with _ | ⟨w0, _ | ⟨wa, _ | _⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | _⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      change (match wa.toBV64? with
        | some arr => ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧
            K (Word.i64 (BitVec.ofNat 64 arrObj.fields.length)) σ
        | none => False) at hwp
      cases hwa : wa.toBV64? with
      | none => rw [hwa] at hwp; exact False.elim hwp
      | some arr =>
      rw [hwa] at hwp; dsimp only at hwp
      rcases hwp with ⟨arrObj, hmArr, haArr, hcArr, hK⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmArr
      obtain ⟨_, hmObj⟩ := hmem_focus_obj hidx hm
      have hload : loadVal mem i64 (arr + BitVec.ofNat 64 8) =
          some (BitVec.ofNat 64 σ.objs[idx].fields.length) := by
        rw [← haArr]; exact lcnfObjMem_load_fieldsLen_array hcArr hmObj
      unfold arrayPrim at hrun
      refine lm_loadAt_wp hrun ((hargsEv.2 (arrArg, wa)
          (List.mem_cons_of_mem _ List.mem_cons_self)).toBV64? hwa)
        (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self)) hload ?_
      intro szArg ek1 ρ1 n1 hn1 hek1 hszId hagr1 hszEv
      exact hk szArg ek1 ρ1 J n1 n' 64 _ σ mem (by omega) hek1 hszId hagr1
        (JEnvAgreeBelow.refl n J) hszEv hinv hm hK
  by_cases h3 : op = "mkEmpty" ∨ op = "emptyWithCapacity"
  · rcases h3 with rfl | rfl <;> (
      rcases ws with _ | ⟨w0, _ | ⟨wc, _ | _⟩⟩ <;> try exact False.elim hwp
      rcases args with _ | ⟨a0, _ | ⟨capArg, _ | _⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      change (match wc.toBV64? with
        | none => False
        | some cap =>
          let c := if (cap &&& 1#64) ≠ 0#64 then (cap >>> 1).toNat else 0
          if c ≤ arrMaxCap then
            canAllocBytes σ.st (arrAllocBytes c) ∧
            ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              let arrObj := mkArrObj p 1#32 c []
              ArrCanon arrObj → K (Word.i64 p) { σ with st := st', objs := arrObj :: σ.objs }
          else X panicCapCode σ) at hwp
      cases hwc : wc.toBV64? with
      | none => rw [hwc] at hwp; exact False.elim hwp
      | some cap =>
      rw [hwc] at hwp; dsimp only at hwp
      unfold arrayPrim at hrun
      exact arrayMkEmpty_rtCall1_wp hΓ hrun hrt hnrt
        (hargsIds capArg (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hargsEv.2 (capArg, wc) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwc)
        hinv hm hX hwp hk64)
  by_cases h4 : op = "push"
  · subst h4
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wv, _ | _⟩⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨vArg, _ | _⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    change (match wa.toBV64?, wv.toBV64? with
      | some arr, some v =>
        ∃ (k : Nat) (hk : k < σ.objs.length),
          let arrObj := σ.objs[k]'hk
          let childObjs := σ.objs.eraseIdx k
          arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ y ∈ childObjs, y.Wf) ∧
          (arrObj.rc ≠ 1#32 →
            (∀ f ∈ arrObj.fields, (f &&& 1#64) = 0#64 → ∃ y ∈ childObjs, y.addr = f) ∧
            (∀ y ∈ childObjs, 0 < y.rc.toInt →
              y.rc.toInt + (arrObj.fields.count y.addr : Int) < 2147483648)) ∧
          if arrObj.cap ≤ arrObj.fields.length ∧ arrMaxCap ≤ arrObj.cap then X panicCapCode σ
          else
            let newCap := arrEnsureCap arrObj.fields.length arrObj.cap 1#64
            let needAlloc := arrObj.rc ≠ 1#32 ∨ arrObj.fields.length ≥ arrObj.cap
            (needAlloc → canAllocBytes σ.st (arrAllocBytes newCap)) ∧
            ∀ r st' childObjs',
              r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
              (arrObj.rc = 1#32 → arrObj.fields.length < arrObj.cap → r = arr ∧ st' = σ.st) →
              let rObj := mkArrObj r 1#32 newCap (arrObj.fields ++ [v])
              ArrCanon rObj →
              (arrObj.rc = 1#32 → childObjs' = childObjs) →
              (arrObj.rc ≠ 1#32 → childObjs' = incChildrenObjs arrObj.fields childObjs) →
              let objs' :=
                if arrObj.rc = 1#32 then rObj :: childObjs'
                else rObj :: arrObj.withRc (decNonExclRc arrObj.rc) :: childObjs'
              K (Word.i64 r) { σ with st := st', objs := objs' }
      | _, _ => False) at hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; exact False.elim hwp
    | some arr =>
    cases hwv : wv.toBV64? with
    | none => rw [hwa, hwv] at hwp; exact False.elim hwp
    | some v =>
    rw [hwa, hwv] at hwp; dsimp only at hwp
    unfold arrayPrim at hrun
    exact arrayPush_rtCall1_wp hΓ hrun hrt hnrt
      (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self))
      ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwa)
      (hargsIds vArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      ((hargsEv.2 (vArg, wv) (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwv)
      hinv hm hX hwp hk64
  by_cases h5 : op = "get!Internal" ∨ op = "get!InternalBorrowed"
  · rcases h5 with rfl | rfl
    · rcases ws with _ | ⟨w0, _ | ⟨wdv, _ | ⟨wa, _ | ⟨wi, _ | _⟩⟩⟩⟩ <;>
        try exact False.elim hwp
      rcases args with _ | ⟨a0, _ | ⟨dvArg, _ | ⟨arrArg, _ | ⟨idxArg, _ | _⟩⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      change (match wdv.toBV64?, wa.toBV64?, wi.toBV64? with
        | some dv, some arr, some idx =>
          ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
            let ret :=
              if (idx &&& 1#64) ≠ 0#64 then
                if h : (idx >>> 1).toNat < arrObj.fields.length then
                  arrObj.fields[(idx >>> 1).toNat]
                else dv
              else dv
            ((ret ≠ 0#64 ∧ (ret &&& 1#64) = 0#64) → ∃ o ∈ σ.objs, o.addr = ret) ∧
            let objs' :=
              if ret = 0#64 ∨ (ret &&& 1#64) ≠ 0#64 then σ.objs
              else σ.objs.map fun o => if o.addr = ret then o.withRc (incRcVal o.rc) else o
            K (Word.i64 ret) { σ with objs := objs' }
        | _, _, _ => False) at hwp
      cases hwdv : wdv.toBV64? with
      | none => rw [hwdv] at hwp; exact False.elim hwp
      | some dv =>
      cases hwa : wa.toBV64? with
      | none => rw [hwdv, hwa] at hwp; exact False.elim hwp
      | some arr =>
      cases hwi : wi.toBV64? with
      | none => rw [hwdv, hwa, hwi] at hwp; exact False.elim hwp
      | some idx =>
      rw [hwdv, hwa, hwi] at hwp; dsimp only at hwp
      rcases hwp with ⟨arrObj, hmArr, haArr, hcArr, hwf, hrest⟩
      unfold arrayPrim at hrun
      exact arrayGet_rtCall1_wp hΓ (Or.inl rfl) hrun hrt hnrt
        (hargsIds dvArg (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hargsEv.2 (dvArg, wdv) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwdv)
        (hargsIds arrArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwa)
        (hargsIds idxArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
        ((hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))).toRtArgBV64 hwi)
        hinv hm ⟨arrObj, hmArr, haArr, hcArr, hwf, ⟨fun _ => hrest, fun h => by cases h⟩⟩ hk64
    · rcases ws with _ | ⟨w0, _ | ⟨wdv, _ | ⟨wa, _ | ⟨wi, _ | _⟩⟩⟩⟩ <;>
        try exact False.elim hwp
      rcases args with _ | ⟨a0, _ | ⟨dvArg, _ | ⟨arrArg, _ | ⟨idxArg, _ | _⟩⟩⟩⟩ <;>
        try (have hl := hargsEv.1; simp at hl; done)
      change (match wdv.toBV64?, wa.toBV64?, wi.toBV64? with
        | some dv, some arr, some idx =>
          ∃ arrObj ∈ σ.objs, arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
            let ret :=
              if (idx &&& 1#64) ≠ 0#64 then
                if h : (idx >>> 1).toNat < arrObj.fields.length then
                  arrObj.fields[(idx >>> 1).toNat]
                else dv
              else dv
            K (Word.i64 ret) σ
        | _, _, _ => False) at hwp
      cases hwdv : wdv.toBV64? with
      | none => rw [hwdv] at hwp; exact False.elim hwp
      | some dv =>
      cases hwa : wa.toBV64? with
      | none => rw [hwdv, hwa] at hwp; exact False.elim hwp
      | some arr =>
      cases hwi : wi.toBV64? with
      | none => rw [hwdv, hwa, hwi] at hwp; exact False.elim hwp
      | some idx =>
      rw [hwdv, hwa, hwi] at hwp; dsimp only at hwp
      rcases hwp with ⟨arrObj, hmArr, haArr, hcArr, hwf, hrest⟩
      unfold arrayPrim at hrun
      exact arrayGet_rtCall1_wp hΓ (Or.inr rfl) hrun hrt hnrt
        (hargsIds dvArg (List.mem_cons_of_mem _ List.mem_cons_self))
        ((hargsEv.2 (dvArg, wdv) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwdv)
        (hargsIds arrArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwa)
        (hargsIds idxArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
        ((hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))).toRtArgBV64 hwi)
        hinv hm ⟨arrObj, hmArr, haArr, hcArr, hwf, ⟨(fun h => by cases h), fun _ => hrest⟩⟩
        hk64
  by_cases h6 : op = "propagateMark"
  · subst h6
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨wys, _ | _⟩⟩⟩⟩ <;>
      try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨ysArg, _ | _⟩⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    change wys.1 = i64 ∧ K wys σ at hwp
    rcases hargsEv.2 (ysArg, wys) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) with ⟨bw, bv, _, rfl, hysEv⟩
    unfold arrayPrim at hrun
    exact hk ysArg e ρ J n n' bw bv σ mem (Nat.le_refl n) hrun
      (hargsIds ysArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      (VEnvAgreeBelow.refl n ρ) (JEnvAgreeBelow.refl n J) hysEv hinv hm hwp.2
  by_cases h7 : op = "set!"
  · subst h7
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wi, _ | ⟨wv, _ | _⟩⟩⟩⟩ <;> try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨idxArg, _ | ⟨vArg, _ | _⟩⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    change (match wa.toBV64?, wi.toBV64?, wv.toBV64? with
      | some arr, some idx, some v => HArraySetWp arr idx v K σ | _, _, _ => False) at hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; exact False.elim hwp
    | some arr =>
    cases hwi : wi.toBV64? with
    | none => rw [hwa, hwi] at hwp; exact False.elim hwp
    | some idx =>
    cases hwv : wv.toBV64? with
    | none => rw [hwa, hwi, hwv] at hwp; exact False.elim hwp
    | some v =>
    rw [hwa, hwi, hwv] at hwp; dsimp only at hwp
    unfold arrayPrim at hrun
    exact arraySet_rtCall1_wp hΓ hrun hrt hnrt
      (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self))
      ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwa)
      (hargsIds idxArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      ((hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwi)
      (hargsIds vArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      ((hargsEv.2 (vArg, wv) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))).toRtArgBV64 hwv)
      hinv hm hwp hk64
  by_cases h8 : op = "set"
  · subst h8
    rcases ws with _ | ⟨w0, _ | ⟨wa, _ | ⟨wi, _ | ⟨wv, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩ <;>
      try exact False.elim hwp
    rcases args with _ | ⟨a0, _ | ⟨arrArg, _ | ⟨idxArg, _ | ⟨vArg, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;>
      try (have hl := hargsEv.1; simp at hl; done)
    change (match wa.toBV64?, wi.toBV64?, wv.toBV64? with
      | some arr, some idx, some v => HArraySetWp arr idx v K σ | _, _, _ => False) at hwp
    cases hwa : wa.toBV64? with
    | none => rw [hwa] at hwp; exact False.elim hwp
    | some arr =>
    cases hwi : wi.toBV64? with
    | none => rw [hwa, hwi] at hwp; exact False.elim hwp
    | some idx =>
    cases hwv : wv.toBV64? with
    | none => rw [hwa, hwi, hwv] at hwp; exact False.elim hwp
    | some v =>
    rw [hwa, hwi, hwv] at hwp; dsimp only at hwp
    unfold arrayPrim at hrun
    exact arraySet_rtCall1_wp hΓ hrun hrt hnrt
      (hargsIds arrArg (List.mem_cons_of_mem _ List.mem_cons_self))
      ((hargsEv.2 (arrArg, wa) (List.mem_cons_of_mem _ List.mem_cons_self)).toRtArgBV64 hwa)
      (hargsIds idxArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      ((hargsEv.2 (idxArg, wi) (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))).toRtArgBV64 hwi)
      (hargsIds vArg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      ((hargsEv.2 (vArg, wv) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))).toRtArgBV64 hwv)
      hinv hm hwp hk64
  simp only [not_or] at h2 h3 h5
  exact False.elim (hArrayPrimWp_other_false h1 h2.1 h2.2 h3.1 h3.2 h4 h5.1 h5.2 h6 h7 h8 hwp)

/-! ## 2. Miscellaneous `LMMono` Lemmas -/

private theorem floatPrim_mono {rt : LArg} {op : String} {args : List LArg} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (floatPrim rt op args k) := by
  unfold floatPrim floatPrim.match_3
  dsimp only
  repeat (
    first
    | exact lfail_mono
    | exact hk _
    | exact rtCall1_mono hk
    | (cases floatUnCode op with | none => exact lfail_mono | some _ => exact rtCall1_mono hk)
    | (cases floatBinCode op with | none => exact lfail_mono | some _ => exact rtCall1_mono hk)
    | refine lmMono_dite (fun _ => ?_) (fun _ => ?_)
    | (subst ‹_›; rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;>
       dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2] <;>
       first | exact hk _ | exact rtCall1_mono hk | exact lfail_mono)
    | (rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;>
       dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2] <;>
       first
       | exact lfail_mono
       | (cases floatUnCode op with | none => exact lfail_mono | some _ => exact rtCall1_mono hk)
       | (cases floatBinCode op with | none => exact lfail_mono | some _ => exact rtCall1_mono hk)))

private theorem charPrim_mono {rt : LArg} {op : String} {args : List LArg} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (charPrim rt op args k) := by
  unfold charPrim charPrim.match_1
  dsimp only
  repeat (
    first
    | exact lfail_mono
    | refine lmMono_dite (fun h => ?_) (fun _ => ?_)
    | (subst h; rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;>
       dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2] <;>
       first | exact rtCall1_mono hk | exact uintPrim_mono (fun _ => convW_mono hk) |
         exact lfail_mono))

private theorem intPrim_mono {rt : LArg} {op : String} {args : List LArg} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (intPrim rt op args k) := by
  unfold intPrim intPrim.match_1
  simp only [intCall]
  repeat (
    first
    | exact lfail_mono
    | refine lmMono_dite (fun h => ?_) (fun _ => ?_)
    | (subst h; rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;>
       dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2] <;>
       first
       | with_reducible exact lfail_mono
       | with_reducible exact rtCall1_mono hk
       | (with_reducible refine tagBin_mono (fun _ _ hslow => ?_) hk
          first
          | with_reducible exact cmpOp_mono fun _ => boolToU8_mono fun _ => pure_mono _
          | exact op1_mono fun _ => op1_mono fun _ => op1_mono fun _ =>
              add64_mono fun _ => cmpOp_mono fun _ =>
                bind_mono (boxSmall_mono fun _ => pure_mono _) fun _ =>
                  bind_mono hslow fun _ => pure_mono _)
       | (with_reducible refine isScalarObj_mono fun _ => withJoin1_mono hk fun _ => ?_
          exact bind_mono (lshr64_mono fun _ => cmpOp_mono fun _ =>
            bind_mono (rtCall1_mono fun _ => pure_mono _) fun _ => pure_mono _) fun _ =>
            bind_mono (rtCall1_mono fun _ => pure_mono _) fun _ => pure_mono _)))

private theorem int64Prim_mono {rt : LArg} {op : String} {args : List LArg} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (int64Prim rt op args k) := by
  unfold int64Prim int64Prim.match_1
  dsimp only
  repeat (
    first
    | exact runExtPrim_mono hk
    | exact lfail_mono
    | exact uintPrim_mono hk
    | refine lmMono_dite (fun h => ?_) (fun _ => ?_)
    | (subst h; rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;>
       dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2] <;>
       first
       | exact uintOfNat_mono hk
       | exact uintPrim_mono hk
       | exact cmpOp_mono fun _ => boolToU8_mono hk
       | exact runExtPrim_mono hk
       | exact lfail_mono
       | (refine convW_mono fun _ => withJoin1_mono hk fun _ => ?_
          unfold intCall intFitsSmall
          refine bind_mono (rtCall1_mono fun _ => pure_mono _) fun _ =>
            bind_mono (boxSmall_mono fun _ => pure_mono _) fun _ =>
              add64_mono fun _ => cmpOp_mono fun _ => pure_mono _)))

private theorem objTagNat_mono {x : LArg} {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (objTagNat x k) := by
  unfold objTagNat
  refine isScalarObj_mono fun _ => withJoin1_mono hk fun _ => ?_
  exact bind_mono (loadAt_mono fun _ => convW_mono fun _ => boxSmall_mono fun _ => pure_mono _)
    fun _ => pure_mono _

public theorem externPrim_mono {rt : LArg} {name : String} {args : List LArg} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) : LMMono (externPrim rt name args k) := by
  unfold externPrim externPrim.match_5
  rcases splitDot name with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
  · exact runExtPrim_mono hk
  all_goals
    repeat (
      first
      | exact runExtPrim_mono hk
      | exact lfail_mono
      | exact natPrim_mono hk
      | exact arrayPrim_mono hk
      | exact stringPrim_mono hk
      | exact byteArrayPrim_mono hk
      | exact floatPrim_mono hk
      | exact charPrim_mono hk
      | exact intPrim_mono hk
      | exact int64Prim_mono hk
      | exact hk _
      | (cases uintWidth? p0 with
         | none => exact runExtPrim_mono hk
         | some _ => exact uintPrim_mono hk)
      | (rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;>
         dsimp only [call1._sparseCasesOn_2] <;>
         first | exact objTagNat_mono hk | exact rtCall1_mono hk | exact lfail_mono)
      | (refine lmMono_dite (fun h => ?_) (fun _ => ?_); subst h; dsimp only))

end LeanQbe.T.LeanLCNF.Sem
