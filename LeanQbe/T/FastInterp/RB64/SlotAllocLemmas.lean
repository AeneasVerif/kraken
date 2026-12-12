/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.SlotAllocBaseLemmas

/-!
# Soundness Proofs for Native RB64 `SlotAlloc` + `CopyProp` (`RB64.SlotAllocLemmas`)

Direct-fast total-correctness soundness (`<= std3`, `0` `FastInterp.Instr`/`CallBank` imports,
`< 2.0 MB` pub `.olean`) for `RB64.slotAlloc` and `RB64.slotAllocPar` via `RB64.ProgPassSim`.
Re-exports `RB64.SlotAllocBaseLemmas` (`slotAlloc_{wf,closed,fn_spec,findFn,callTables,roBase,
sameStackMeta}`, `SACtx`, `step_sim_{skip,call,callTable,callInd,ret}`) and closes
`step_sim_kept`, `slotAlloc_sound`, and `slotAllocPar_*`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

private theorem SACtx.step_sim_kept {P : Prog} (ctx : SACtx P)
    {idx k j0 jA fuel' : Nat} (hidx : idx < P.fns.size)
    {s s' s'A : AVM.State} {ins ins' : Instr}
    {vc : Array (Option UInt64)} {dfPre : Array Bool}
    {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {res : List UInt64} {m' : Mem 64} {sp : UInt64}
    (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hpcA : s'A.pc = (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + jA)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc'A : s'A.retCount = P.fns[idx].retCount.toNat)
    (hmemA : s.mem = s'A.mem)
    (hsA : s'A.stk = s'.stk)
    (hpfxRun : runSteps ctx.P' (jA - j0) s' = some s'A)
    (hstep_s : step P s = execIns P.fns ins s P.callTables sp P.roBase)
    (hsp'A : ctx.P'.evalSp s'A.pc (s'A.stk.map (·.pc)) = sp)
    (hcode'A : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ins'))
    (hrun : run P (fuel' + 1) s = .done res m')
    (hcall : instrCallInfo? ins = none)
    (hct : instrCallTableInfo? ins = none)
    (hci : instrCallIndInfo? ins = none)
    (hnr : ∀ rb, ins ≠ .core (.bret rb))
    (hins_wf : ins.wf P.fns P.fns[idx] = true)
    (hins'_wf : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (huseL : forEachUse P.fns P.fns[idx] ins
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true)
    (hlback : ∀ sOff, sOff ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD sOff #[]).getD v false = true →
        isDefSlot P.fns ins v = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hclosed_nt : ins.isTerminator = false → k + 1 < (ctx.slice hidx).size)
    (hlive : checkFnLive P.fns P.fns[idx] (ctx.slice hidx) (ctx.liveIn hidx) = true)
    (halloc : checkFnSlotAlloc P.fns P.fns[idx] (ctx.b hidx).newNumSlots (ctx.slice hidx)
      (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pre (ctx.b hidx).pcMap = true)
    (hcmAll : ∀ k', k' < (ctx.slice hidx).size →
      (ctx.b hidx).pcMap.getD k' 0 < (ctx.b hidx).pre.size ∧
      ((ctx.cmap hidx).getD k' #[]).size = P.fns[idx].numSlots.toNat ∧
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD k' #[]).getD v false = true →
        (((ctx.cmap hidx).getD k' #[]).getD v 0).toNat < (ctx.b hidx).newNumSlots.toNat)
    (hcp_fast : checkCopyPropCertFast P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
      (ctx.cert hidx) = true)
    (hliveIdx_get : ∀ sOff, sOff < (ctx.slice hidx).size →
      (((ctx.liveIn hidx).map fun lrow =>
        buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[]).getD sOff #[]) =
      buildLiveListAux ((ctx.liveIn hidx).getD sOff #[]) 0 P.fns[idx].numSlots.toNat #[])
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      vc dfPre pcA peA s.frame s'A.frame)
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun sl => vc.getD sl.toNat none)
      (fun sl => !(dfPre.getD sl.toNat false)) ((ctx.cmap hidx).getD k #[])
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
      (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins')
      ins ins' = true)
    (htgt'Chk : (match instrTgt? ins' with
      | none => true
      | some tgt => decide (P.fns[idx].entry.toNat ≤ tgt.toNat) &&
          decide (tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size)) = true)
    (hfallChk : (if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == jA + 1) else isTerm ins') = true)
    (hsuccsChk : checkSuccsFast P.fns (ctx.slice hidx).size P.fns[idx].numSlots.toNat
      (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).map fun lrow => buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
      (ctx.cmap hidx) (ctx.cert hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVCFast P.fns P.fns[idx].numSlots.toNat vc ins)
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').1
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').2
      (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
        ins' == .core (.jmp ((instrTgt? ins).getD 0)))
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0) (instrCallBases ins').2
      (if constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
          ins' == .core (.jmp ((instrTgt? ins).getD 0)) then
        match instrTgt? ins with
        | some tgt => [tgt.toNat - P.fns[idx].entry.toNat]
        | none => []
       else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins) = true) :
    StepResult ctx.fns_size (LocalCert ctx) (SavedCert ctx) idx hidx s s' (fuel' + 1) res m' := by
  let d0 := (instrDef0? ins').getD 0
  let d1 := (instrDef1? ins').getD 0
  let argB := (instrCallBases ins').1
  let retB := (instrCallBases ins').2
  let resB := instrRetBase ins'
  have htgt' : ∀ tgt, ins'.tgt? = some tgt →
      P.fns[idx].entry.toNat ≤ tgt.toNat ∧
      tgt.toNat - P.fns[idx].entry.toNat < (ctx.slice hidx).size ∧
      (ctx.b hidx).pcMap.getD (tgt.toNat - P.fns[idx].entry.toNat) 0 < (ctx.b hidx).pre.size := by
    intro tgt ht
    dsimp only [instrTgt?] at htgt'Chk
    rw [ht] at htgt'Chk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htgt'Chk
    exact ⟨htgt'Chk.1, htgt'Chk.2, (hcmAll (tgt.toNat - P.fns[idx].entry.toNat) htgt'Chk.2).1⟩
  have hsim := step_spec_noncall_sim (fns' := ctx.P'.fns)
    (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
    (fn' := { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots })
    hpc hmemA hfrA hins_wf huseL hspec hcall hct hci hnr rfl (ctx.entry_add_pre_lt hidx) htgt'
  rcases hsim with htrap | ⟨f1, f1', m1, nextOff, taken, hexS, hexS', hntk, htk, hfrCase⟩
  · exfalso
    dsimp only [run] at hrun; rw [hstep_s, htrap] at hrun; cases hrun
  · have hs1 : step P s = .next
        { s with pc := P.fns[idx].entry.toNat + nextOff, frame := f1, mem := m1 } := by
      rw [hstep_s, hexS]
    have hs1' : step ctx.P' s'A = .next
        { s'A with
          pc := if taken then (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
              (ctx.b hidx).pcMap.getD nextOff 0 else s'A.pc + 1
          frame := f1', mem := m1 } := by
      dsimp only [step]; rw [hcode'A, ctx.callTables_eq, hsp'A, ctx.roBase_eq]; exact hexS'
    let isFoldBr := constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
      ins' == .core (.jmp ((instrTgt? ins).getD 0))
    have hnext_mem : nextOff ∈
        (if isFoldBr then
          match instrTgt? ins with
          | some tgt => [tgt.toNat - P.fns[idx].entry.toNat] | none => []
         else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins) := by
      by_cases hfb : isFoldBr = true
      · simp only [hfb, ↓reduceIte]
        have hbr : constBranchDir (fun sl => vc.getD sl.toNat none) ins = some true :=
          beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hfb).1
        obtain ⟨tgt, htq, _, _, _, _, _, _, _, _, hexBr⟩ :=
          constBranchDir_sound (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
            hins_wf hfrA.vc_ok hbr
        rw [htq]; simp only [List.mem_singleton]
        have hpcEq := congrArg AVM.State.pc (AVM.StepResult.next.inj (hexS.symm.trans hexBr))
        dsimp only at hpcEq; simp only [↓reduceIte] at hpcEq
        omega
      · have hfbF : isFoldBr = false := Bool.eq_false_iff.mpr hfb
        simp only [hfbF, Bool.false_eq_true, ↓reduceIte]
        cases taken with
        | false =>
          obtain ⟨rfl, hnt'⟩ := hntk rfl
          have hnt : ins.isTerminator = false := by
            cases hti : ins.isTerminator with
            | false => rfl
            | true =>
              cases hinsC : ins with
              | core c =>
                cases c with
                | jmp tgt =>
                  unfold checkSpecWithUses at hspec; dsimp only at hspec
                  by_cases hrem :
                      (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
                        ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
                        (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) =
                        true
                  · have := instr_eq_of_beq hrem; rw [hinsC] at this
                    rw [this] at hnt'; cases hnt'
                  · have hremF :
                        (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
                          ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
                          (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) =
                          false := Bool.eq_false_iff.mpr hrem
                    simp only [hremF, Bool.false_eq_true, ↓reduceIte] at hspec
                    rw [hinsC] at hspec
                    dsimp only [evalConstInstr, CoreOp.evalConst] at hspec
                    cases hj : isJmp? ins' with
                    | some _ =>
                      cases ins' with
                      | core c' => cases c' <;> cases hj; cases hnt'
                      | opt _ | amode _ | fbr _ => cases hj
                    | none => rw [hj] at hspec; dsimp only [checkCoreSpec] at hspec; cases hspec
                | bret rb => exact absurd hinsC (hnr rb)
                | trap => rw [hinsC] at hexS; cases hexS
                | _ => rw [hinsC] at hti; cases hti
              | opt _ | amode _ | fbr _ => rw [hinsC] at hti; cases hti
          have hk1 := hclosed_nt hnt
          exact mem_instrSuccs_fallthrough hnt hk1
        | true =>
          obtain ⟨tgt, htq, rfl⟩ := htk rfl
          cases hti : ins.isTerminator <;>
            (unfold instrSuccs; rw [hti, htq]
             by_cases hlt : k + 1 < (ctx.slice hidx).size <;> simp [hlt])
    obtain ⟨hnext_lt, hedge1⟩ := checkSuccsFast_spec _ _ _ _ _ _ _ _ _ _ _ _ _ isFoldBr
      d0 d1 retB _ hsuccsChk nextOff hnext_mem
    rw [hliveIdx_get nextOff hnext_lt] at hedge1
    have hj'_next :
        (if taken then (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
            (ctx.b hidx).pcMap.getD nextOff 0 else s'A.pc + 1) =
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
          (ctx.b hidx).pcMap.getD nextOff 0 := by
      cases taken with
      | true => rfl
      | false =>
        obtain ⟨rfl, hnt'⟩ := hntk rfl
        have hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = jA + 1 := by
          simpa [hnext_lt, isTerm, hnt'] using hfallChk
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hpm1, hpcA]; omega
    have hnc' : instrCallInfo? ins' = none := by
      cases hci' : instrCallInfo? ins' with
      | none => rfl
      | some ct =>
        exfalso; rcases ct with ⟨f', ab', rb'⟩
        have hi' : ins' = .core (.bcall f' ab' rb') := instrCallInfo?_inv hci'
        rw [hi'] at hexS'
        dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore] at hexS'
        cases hg : ctx.P'.fns[f'.toNat]? with
        | none => rw [hg] at hexS'; cases hexS'
        | some cal =>
          rw [hg] at hexS'
          have hstkEq := congrArg AVM.State.stk (AVM.StepResult.next.inj hexS')
          dsimp only at hstkEq
          have hlen := congrArg List.length hstkEq
          simp at hlen
    have hnct' : instrCallTableInfo? ins' = none := by
      cases hcti' : instrCallTableInfo? ins' with
      | none => rfl
      | some ct =>
        exfalso; rcases ct with ⟨ti', ix', ab', rb', ar', rc'⟩
        have hi' : ins' = .core (.bcallt ti' ix' ab' rb' ar' rc') := instrCallTableInfo?_inv hcti'
        rw [hi'] at hexS'
        dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore] at hexS'
        by_cases hlt32 : (AVM.frameGet s'A.frame ix').toNat < 2 ^ 32
        · simp only [hlt32, ↓reduceIte] at hexS'
          cases h1 : P.callTables[ti'.toNat]? with
          | none => rw [h1] at hexS'; cases hexS'
          | some tbl =>
            rw [h1] at hexS'; dsimp only at hexS'
            cases h2 : tbl[(AVM.frameGet s'A.frame ix').toNat]? with
            | none => rw [h2] at hexS'; cases hexS'
            | some fi =>
              rw [h2] at hexS'; dsimp only at hexS'
              cases h3 : ctx.P'.fns[fi.toNat]? with
              | none => rw [h3] at hexS'; cases hexS'
              | some cal =>
                rw [h3] at hexS'; dsimp only at hexS'
                by_cases hsig : (cal.arity == ar' && cal.retCount == rc') = true
                · simp only [hsig, ↓reduceIte] at hexS'
                  have hstkEq := congrArg AVM.State.stk (AVM.StepResult.next.inj hexS')
                  dsimp only at hstkEq
                  have hlen := congrArg List.length hstkEq
                  simp at hlen
                · simp only [hsig] at hexS'; cases hexS'
        · simp only [hlt32, ↓reduceIte] at hexS'; cases hexS'
    have hnci' : instrCallIndInfo? ins' = none := by
      cases hcii' : instrCallIndInfo? ins' with
      | none => rfl
      | some ci =>
        exfalso; rcases ci with ⟨ptr', ab', rb', ar', rc'⟩
        have hi' : ins' = .core (.bcalli ptr' ab' rb' ar' rc') := instrCallIndInfo?_inv hcii'
        rw [hi'] at hexS'
        dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore] at hexS'
        cases h1 : decodeFnHandle? (AVM.frameGet s'A.frame ptr') with
        | none => rw [h1] at hexS'; cases hexS'
        | some fi =>
          rw [h1] at hexS'; dsimp only at hexS'
          cases h2 : ctx.P'.fns[fi.toNat]? with
          | none => rw [h2] at hexS'; cases hexS'
          | some cal =>
            rw [h2] at hexS'; dsimp only at hexS'
            by_cases hsig : (cal.arity == ar' && cal.retCount == rc') = true
            · simp only [hsig, ↓reduceIte] at hexS'
              have hstkEq := congrArg AVM.State.stk (AVM.StepResult.next.inj hexS')
              dsimp only at hstkEq
              have hlen := congrArg List.length hstkEq
              simp at hlen
            · simp only [hsig] at hexS'; cases hexS'
    have hnext_in_live :
        nextOff ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
      by_cases hfb : isFoldBr = true
      · have hbr : constBranchDir (fun sl => vc.getD sl.toNat none) ins = some true :=
          beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hfb).1
        obtain ⟨tgt, htq, hnt, _, _, _, _, _, _, _, _⟩ :=
          constBranchDir_sound (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
            hins_wf hfrA.vc_ok hbr
        simp only [hfb, ↓reduceIte, htq, List.mem_singleton] at hnext_mem
        subst hnext_mem
        unfold instrSuccs; rw [hnt]; dsimp only [instrTgt?] at htq; rw [htq]
        by_cases hlt : k + 1 < (ctx.slice hidx).size <;> simp [hlt]
      · have hfbF : isFoldBr = false := Bool.eq_false_iff.mpr hfb
        simpa [hfbF] using hnext_mem
    have hf1_len : f1.length = P.fns[idx].numSlots.toNat := by
      rcases hfrCase with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩
      · exact hfrA.f_len
      · rw [frameSet_length]; exact hfrA.f_len
      · rw [frameSet_length, frameSet_length]; exact hfrA.f_len
    have hf1'_len : f1'.length = (ctx.b hidx).newNumSlots.toNat := by
      rcases hfrCase with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      · exact hfrA.f'_len
      · rw [frameSet_length]; exact hfrA.f'_len
      · rw [frameSet_length, frameSet_length]; exact hfrA.f'_len
    have houtVC : ∀ v, v < P.fns[idx].numSlots.toNat → ∀ c,
        (nextOutVCFast P.fns P.fns[idx].numSlots.toNat vc ins).getD v none = some c →
        f1.getD v 0 = c := by
      rcases hfrCase with ⟨rfl, _, hd0, hd1, _, _⟩ | ⟨sd0, val, hd0, hd1, _, _, rfl, _⟩ |
          ⟨sd0, sd1, v0, v1, hd0, hd1, _, _, _, rfl, _⟩
      · exact nextOutVCFast_ok (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
          hins_wf hfrA.f_len hfrA.vc_sz hfrA.vc_ok hcall hct hci
          (Or.inl ⟨rfl, hd0, hd1⟩)
      · cases hinc : isIncjlt? ins with
        | some i =>
          have hi_eq : i = sd0 := by
            cases ins with
            | fbr f => cases f <;> cases hinc; exact Option.some.inj hd0
            | core _ | opt _ | amode _ => cases hinc
          subst i
          exact nextOutVCFast_ok (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
            hins_wf hfrA.f_len hfrA.vc_sz hfrA.vc_ok hcall hct hci
            (Or.inr (Or.inr (Or.inl ⟨sd0, val, hinc, hd0, hd1, rfl⟩)))
        | none =>
          have hntk_eq : P.fns[idx].entry.toNat + nextOff = s.pc + 1 := by
            cases taken with
            | false => obtain ⟨rfl, _⟩ := hntk rfl; omega
            | true =>
              exfalso
              obtain ⟨tgt, htq, _⟩ := htk rfl
              exact tgt_some_def0_none htq hd0 hinc
          cases hev : evalConstInstr (fun sl => vc.getD sl.toNat none) ins with
          | none =>
            intro v hv c hc
            unfold nextOutVCFast at hc; dsimp only at hc
            rw [hinc, hcall, hct, hci, hd1, hd0, hev] at hc
            dsimp only at hc
            split at hc
            · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc; cases hc
            · next hne =>
              have hvcsz := hfrA.vc_sz.resolve_left hne
              by_cases hvs : v = sd0.toNat
              · subst hvs
                rw [array_getD_setIfInBounds_self vc sd0.toNat none none (hvcsz ▸ hv)] at hc
                cases hc
              · rw [array_getD_setIfInBounds_ne vc sd0.toNat v none none (Ne.symm hvs)] at hc
                dsimp only [AVM.frameSet]; rw [list_getD_set_ne s.frame val 0 (Ne.symm hvs)]
                exact hfrA.vc_ok v hv c hc
          | some ev =>
            obtain ⟨_, _, _, _, _, _, _, _, hex'⟩ :=
              evalConstInstr_sound (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
                hins_wf hfrA.vc_ok hev
            have hmem1 : m1 = s.mem :=
              congrArg AVM.State.mem (AVM.StepResult.next.inj (hexS.symm.trans hex'))
            have hexS2 : execIns P.fns ins s P.callTables sp P.roBase =
                .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame sd0 val } := by
              rw [hexS, hntk_eq, hmem1]
            exact nextOutVCFast_ok (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
              hins_wf hfrA.f_len hfrA.vc_sz hfrA.vc_ok hcall hct hci
              (Or.inr (Or.inl ⟨sd0, val, hd0, hd1, rfl, hexS2⟩))
      · exact nextOutVCFast_ok (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
          hins_wf hfrA.f_len hfrA.vc_sz hfrA.vc_ok hcall hct hci
          (Or.inr (Or.inr (Or.inr ⟨sd0, sd1, v0, v1, hd0, hd1, rfl⟩)))
    have houtPhys :
        (∀ p, p < (ctx.b hidx).newNumSlots.toNat → ∀ c,
          (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').1.getD p none =
            some c → f1'.getD p 0 = c) ∧
        (∀ p, p < (ctx.b hidx).newNumSlots.toNat → ∀ q,
          (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').2.getD p none =
            some q →
          q.toNat < (ctx.b hidx).newNumSlots.toNat ∧ f1'.getD p 0 = f1'.getD q.toNat 0) := by
      refine nextOutPhysFast_ok hins'_wf hfrA.f'_len hfrA.pc_sz hfrA.pe_sz hfrA.pc_ok
        (fun p hp q hq => ⟨hfrA.pe_lt p hp q hq, hfrA.pe_ok p hp q hq⟩) hnc' hnct' hnci' ?_
      rcases hfrCase with ⟨_, rfl, _, _, hdef0', hdef1'⟩ |
          ⟨sd0, val, _, _, hdef0', hdef1', _, rfl⟩ |
          ⟨sd0, sd1, v0, v1, _, _, hdef0', hdef1', _, _, rfl⟩
      · exact Or.inl ⟨rfl, hdef0', hdef1'⟩
      · refine Or.inr (Or.inl ⟨d0, val, hdef0', hdef1', rfl, ?_, ?_⟩)
        · intro d imm hmi
          subst hmi
          have hfrEq : AVM.frameSet s'A.frame d0 val = AVM.frameSet s'A.frame d imm :=
            (congrArg AVM.State.frame (AVM.StepResult.next.inj hexS')).symm
          have hd_lt : d.toNat < (ctx.b hidx).newNumSlots.toNat := of_decide_eq_true hins'_wf
          have hv := congrArg (fun fl => fl.getD d.toNat 0) hfrEq
          dsimp only [AVM.frameSet, d0, instrDef0?, CoreOp.def0?, Option.getD] at hv
          rw [list_getD_set_self _ val 0 (hfrA.f'_len ▸ hd_lt),
            list_getD_set_self _ imm 0 (hfrA.f'_len ▸ hd_lt)] at hv
          exact ⟨rfl, hv⟩
        · intro d a hmv
          subst hmv
          have hfrEq : AVM.frameSet s'A.frame d0 val =
              AVM.frameSet s'A.frame d (AVM.frameGet s'A.frame a) :=
            (congrArg AVM.State.frame (AVM.StepResult.next.inj hexS')).symm
          have hd_lt : d.toNat < (ctx.b hidx).newNumSlots.toNat :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp hins'_wf).1
          have hv := congrArg (fun fl => fl.getD d.toNat 0) hfrEq
          dsimp only [AVM.frameSet, d0, instrDef0?, CoreOp.def0?, Option.getD] at hv
          rw [list_getD_set_self _ val 0 (hfrA.f'_len ▸ hd_lt),
            list_getD_set_self _ _ 0 (hfrA.f'_len ▸ hd_lt)] at hv
          exact ⟨rfl, hv⟩
      · exact Or.inr (Or.inr ⟨d0, d1, v0, v1, hdef0', hdef1', rfl⟩)
    have hstep_edge :
        (false = false ∧ isFoldBr = true ∧ f1 = s.frame ∧ f1' = s'A.frame ∧
          instrDef0? ins = none ∧ instrDef1? ins = none) ∨
        (false = false ∧ isFoldBr = false ∧
          ((f1 = s.frame ∧ f1' = s'A.frame ∧ instrDef0? ins = none ∧ instrDef1? ins = none) ∨
           (∃ sd0 v, instrDef0? ins = some sd0 ∧ instrDef1? ins = none ∧
             f1 = AVM.frameSet s.frame sd0 v ∧ f1' = AVM.frameSet s'A.frame d0 v) ∨
           (∃ sd0 sd1 v0 v1, instrDef0? ins = some sd0 ∧ instrDef1? ins = some sd1 ∧
             (sd0 ≠ sd1 → d0 ≠ d1) ∧
             f1 = AVM.frameSet (AVM.frameSet s.frame sd0 v0) sd1 v1 ∧
             f1' = AVM.frameSet (AVM.frameSet s'A.frame d0 v0) d1 v1))) := by
      by_cases hfb : isFoldBr = true
      · have hins'_jmp : ins' = .core (.jmp ((instrTgt? ins).getD 0)) :=
          instr_eq_of_beq ((Bool.and_eq_true _ _).mp hfb).2
        rcases hfrCase with ⟨rfl, rfl, hd0, hd1, _, _⟩ |
            ⟨_, _, _, _, hd0', _, _, _⟩ | ⟨_, _, _, _, _, _, hd0', _, _, _, _⟩
        · exact Or.inl ⟨rfl, hfb, rfl, rfl, hd0, hd1⟩
        · rw [hins'_jmp] at hd0'; cases hd0'
        · rw [hins'_jmp] at hd0'; cases hd0'
      · have hfbF : isFoldBr = false := Bool.eq_false_iff.mpr hfb
        refine Or.inr ⟨rfl, hfbF, ?_⟩
        rcases hfrCase with ⟨rfl, rfl, hd0, hd1, _, _⟩ |
            ⟨sd0, val, hd0, hd1, _, _, rfl, rfl⟩ |
            ⟨sd0, sd1, v0, v1, hd0, hd1, _, _, hd01, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, hd0, hd1⟩
        · exact Or.inr (Or.inl ⟨sd0, val, hd0, hd1, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨sd0, sd1, v0, v1, hd0, hd1, hd01, rfl, rfl⟩)
    obtain ⟨hreach1, hfr1⟩ := edge_cert_transfer
      (fn' := { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots })
      halloc hlive hcp_fast hnext_lt
      (hlback nextOff hnext_in_live) (Or.inr ⟨hfrA.f_len, hfrA.f'_len, hfrA.agree⟩)
      hf1_len hf1'_len houtVC houtPhys.1 houtPhys.2 hedge1 hcall hct hci (Or.inr hstep_edge)
    have hnext_len : nextOff < P.fns[idx].codeLen.toNat := by
      have hsz : (ctx.slice hidx).size = P.fns[idx].codeLen.toNat :=
        extractSlice_size P.code P.fns[idx]
      omega
    have hj_next_len :
        (ctx.b hidx).pcMap.getD nextOff 0 <
          (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat := by
      rw [ctx.fn'_codeLen hidx]; exact (hcmAll nextOff hnext_lt).1
    exact StepResult.localStep 1 ((jA - j0) + 1) (Nat.zero_lt_one)
      (Nat.succ_le_succ (Nat.zero_le _))
      { s with pc := P.fns[idx].entry.toNat + nextOff, frame := f1, mem := m1 }
      { s'A with
        pc := if taken then (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
            (ctx.b hidx).pcMap.getD nextOff 0 else s'A.pc + 1
        frame := f1', mem := m1 }
      (runSteps_one hs1) (runSteps_add hpfxRun (runSteps_one hs1'))
      rfl hsA rfl hrc hrc'A nextOff ((ctx.b hidx).pcMap.getD nextOff 0)
      hnext_len hj_next_len rfl hj'_next ⟨hnext_lt, rfl, hreach1, hfr1⟩

private theorem checkCertStepFast_kept_unpack {fns : Array FnInfo} {fn fn' : FnInfo}
    {slice pre : Array Instr} {liveIn : Array (Array Bool)} {liveIdx : Array (Array Nat)}
    {cmap : Array (Array Slot)} {pcMap : Array Nat} {cert : CopyPropCert} {k : Nat}
    (hstep : checkCertStepFast fns fn fn' slice pre liveIn liveIdx cmap pcMap cert k = true)
    (hnskip : (k + 1 < slice.size && pcMap.getD (k + 1) 0 == pcMap.getD k 0) = false) :
    let ins := slice.getD k .trap
    let j0 := pcMap.getD k 0
    let vc := cert.vConst.getD k #[]
    let df := cert.defd.getD k #[]
    let pc := cert.pConst.getD k #[]
    let pe := cert.pEq.getD k #[]
    let row := cmap.getD k #[]
    let hasMovIPfx := !(evalConstInstr (fun sl => vc.getD sl.toNat none) ins).isSome &&
      constBranchDir (fun sl => vc.getD sl.toNat none) ins != some true &&
      isMovIOpt pre[j0]?
    ∃ jA pcA peA touched hasTouched ins',
      ((hasMovIPfx = true ∧
          let r := stepMovIPrefixFast pre fn'.numSlots.toNat j0 (pre.size - j0) pc pe
            (Array.replicate fn'.numSlots.toNat false)
          jA = r.1 ∧ pcA = r.2.1 ∧ peA = r.2.2.1 ∧ touched = r.2.2.2 ∧ hasTouched = true) ∨
       (hasMovIPfx = false ∧
          jA = j0 ∧ pcA = pc ∧ peA = pe ∧ touched = #[] ∧ hasTouched = false)) ∧
      pre[jA]? = some ins' ∧
      let dfPre := if df.isEmpty then df else dfPreClearAux fn.numSlots.toNat vc pcA row 0 df
      (!hasTouched || checkTouchedAux (liveIdx.getD k #[]) df touched row 0) = true ∧
      ins'.wf fns fn' = true ∧
      checkSpecWithUses fns fn (fun sl => vc.getD sl.toNat none)
        (fun sl => !(dfPre.getD sl.toNat false)) row
        ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
        (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins ins' = true ∧
      (match instrTgt? ins' with
        | none => true
        | some tgt => fn.entry.toNat ≤ tgt.toNat && tgt.toNat - fn.entry.toNat < slice.size) =
        true ∧
      (if k + 1 < slice.size then (isTerm ins' || pcMap.getD (k + 1) 0 == jA + 1)
       else isTerm ins') = true ∧
      checkSuccsFast fns slice.size fn.numSlots.toNat fn'.numSlots.toNat liveIdx cmap cert ins row
        dfPre
        (nextOutVCFast fns fn.numSlots.toNat vc ins)
        (nextOutPhysFast fns fn'.numSlots.toNat pcA peA ins').1
        (nextOutPhysFast fns fn'.numSlots.toNat pcA peA ins').2
        (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
          ins' == .core (.jmp ((instrTgt? ins).getD 0)))
        ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0) (instrCallBases ins').2
        (if constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
            ins' == .core (.jmp ((instrTgt? ins).getD 0)) then
          match instrTgt? ins with | some tgt => [tgt.toNat - fn.entry.toNat] | none => []
         else instrSuccs fn.entry.toNat slice.size k ins) = true := by
  unfold checkCertStepFast at hstep
  dsimp only at hstep
  have hbody := ((Bool.and_eq_true _ _).mp hstep).2
  simp only [hnskip, Bool.false_eq_true, ↓reduceIte] at hbody
  by_cases hm :
      (!(evalConstInstr (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none)
          (slice.getD k .trap)).isSome &&
        constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none)
          (slice.getD k .trap) != some true &&
        isMovIOpt pre[pcMap.getD k 0]?) = true
  · simp only [hm, ↓reduceIte] at hbody
    let r := stepMovIPrefixFast pre fn'.numSlots.toNat (pcMap.getD k 0)
      (pre.size - pcMap.getD k 0) (cert.pConst.getD k #[]) (cert.pEq.getD k #[])
      (Array.replicate fn'.numSlots.toNat false)
    cases hpreJ : pre[r.1]? with
    | none => rw [hpreJ] at hbody; cases hbody
    | some ins' =>
      rw [hpreJ] at hbody; dsimp only at hbody
      have ⟨ht, h1⟩ := (Bool.and_eq_true _ _).mp hbody
      have ⟨h2, hsc⟩ := (Bool.and_eq_true _ _).mp h1
      have ⟨h3, hfl⟩ := (Bool.and_eq_true _ _).mp h2
      have ⟨h4, htgt⟩ := (Bool.and_eq_true _ _).mp h3
      have ⟨hwf', hsp⟩ := (Bool.and_eq_true _ _).mp h4
      refine ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, true, ins',
        Or.inl ⟨hm, rfl, rfl, rfl, rfl, rfl⟩, hpreJ, ht, hwf', hsp, htgt, hfl, ?_⟩
      cases hnp : nextOutPhysFast fns fn'.numSlots.toNat r.2.1 r.2.2.1 ins' with
      | mk outPC outPE => rw [hnp] at hsc; exact hsc
  · have hmF :
        (!(evalConstInstr (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none)
            (slice.getD k .trap)).isSome &&
          constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none)
            (slice.getD k .trap) != some true &&
          isMovIOpt pre[pcMap.getD k 0]?) = false := Bool.eq_false_iff.mpr hm
    simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hbody
    cases hpreJ : pre[pcMap.getD k 0]? with
    | none => rw [hpreJ] at hbody; cases hbody
    | some ins' =>
      rw [hpreJ] at hbody; dsimp only at hbody
      have ⟨ht, h1⟩ := (Bool.and_eq_true _ _).mp hbody
      have ⟨h2, hsc⟩ := (Bool.and_eq_true _ _).mp h1
      have ⟨h3, hfl⟩ := (Bool.and_eq_true _ _).mp h2
      have ⟨h4, htgt⟩ := (Bool.and_eq_true _ _).mp h3
      have ⟨hwf', hsp⟩ := (Bool.and_eq_true _ _).mp h4
      refine ⟨pcMap.getD k 0, cert.pConst.getD k #[], cert.pEq.getD k #[], #[], false, ins',
        Or.inr ⟨hmF, rfl, rfl, rfl, rfl, rfl⟩, hpreJ, ht, hwf', hsp, htgt, hfl, ?_⟩
      cases hnp : nextOutPhysFast fns fn'.numSlots.toNat
          (cert.pConst.getD k #[]) (cert.pEq.getD k #[]) ins' with
      | mk outPC outPE => rw [hnp] at hsc; exact hsc

private theorem SACtx.step_sim {P : Prog} (ctx : SACtx P)
    (idx : Nat) (hidx : idx < P.fns.size) (k j : Nat)
    (s s' : AVM.State) (fuel : Nat) (res : List UInt64) (m' : Mem 64)
    (_hk_cl : k < P.fns[idx].codeLen.toNat)
    (hj_cl : j < (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hpc' : s'.pc = (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + j)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hsp_fn : ∀ pc₁ pc₂,
      P.fns[idx].entry.toNat ≤ pc₁ → pc₁ < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat →
      (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ≤ pc₂ →
      pc₂ < (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat →
      ctx.P'.evalSp pc₂ (s'.stk.map (·.pc)) = P.evalSp pc₁ (s.stk.map (·.pc)))
    (hloc : LocalCert ctx idx hidx k j s.frame s'.frame)
    (hrun : run P fuel s = .done res m') :
    StepResult ctx.fns_size (LocalCert ctx) (SavedCert ctx) idx hidx s s' fuel res m' := by
  cases fuel with
  | zero => cases hrun
  | succ fuel' =>
    rcases hloc with ⟨hk, rfl, hreach, hfr⟩
    obtain ⟨_, _, _, _, hfnProps⟩ := prog_wf_props ctx.hwf
    obtain ⟨hposLen, hfitP, _, hwfRange⟩ := hfnProps idx hidx
    have hslice_sz : (ctx.slice hidx).size = P.fns[idx].codeLen.toNat :=
      extractSlice_size P.code P.fns[idx]
    have hk_len : k < P.fns[idx].codeLen.toNat := hslice_sz ▸ hk
    obtain ⟨ins0, hins0_get, hins0_wf⟩ := (wfRange_iff _ _ _ _ _).mp hwfRange k hk_len
    have hcode_s : P.code[s.pc]? = some ((ctx.slice hidx).getD k .trap) := by
      rw [hpc]; exact extractSlice_getElem? P.code P.fns[idx] hk_len hfitP
    let ins := (ctx.slice hidx).getD k .trap
    have hins_eq : ins = ins0 := Option.some.inj (hcode_s.symm.trans (hpc ▸ hins0_get))
    have hins_wf : ins.wf P.fns P.fns[idx] = true := hins_eq ▸ hins0_wf
    let sp := P.evalSp s.pc (s.stk.map (·.pc))
    have hstep_s : step P s = execIns P.fns ins s P.callTables sp P.roBase := by
      dsimp only [step, sp]; rw [hcode_s]
    obtain ⟨hlive, halloc⟩ := ctx.build_ok hidx
    obtain ⟨_, _, _, _, _, _, _, hcmAll, _, hpreAll, hcp⟩ := checkFnSlotAlloc_props halloc
    have hliveK : checkInstLive P.fns P.fns[idx] (ctx.slice hidx) (ctx.liveIn hidx) k = true := by
      unfold checkFnLive at hlive; simp only [Bool.and_eq_true] at hlive
      exact (allBelow_iff _ _).mp hlive.2 k hk
    unfold checkInstLive at hliveK
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hliveK
    rcases hliveK with ⟨⟨_, huseL⟩, hsuccL⟩
    have hlback : ∀ sOff, sOff ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
        ∀ v, v < P.fns[idx].numSlots.toNat →
          ((ctx.liveIn hidx).getD sOff #[]).getD v false = true →
          isDefSlot P.fns ins v = false →
          ((ctx.liveIn hidx).getD k #[]).getD v false = true := by
      intro sOff hsOff v hv hlS hnd
      have h2 := (allBelow_iff _ _).mp (hsuccL sOff hsOff).2 v hv
      have hnd' : isDefSlot P.fns ((ctx.slice hidx).getD k .trap) v = false := hnd
      simp only [hlS, hnd', Bool.not_false] at h2
      exact h2
    have hcp_fast : checkCopyPropCertFast P.fns P.fns[idx]
        { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
        (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
        (ctx.cert hidx) = true := hcp
    have hstepK : checkCertStepFast P.fns P.fns[idx]
        { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
        (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx)
        ((ctx.liveIn hidx).map fun lrow =>
          buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
        (ctx.cmap hidx) (ctx.b hidx).pcMap (ctx.cert hidx) k = true := by
      unfold checkFnCopyProp checkCopyPropCertFast at hcp
      simp only [Bool.and_eq_true] at hcp
      exact checkAllStepsFast_spec _ _ _ _ _ _ _ _ _ _ 0 (ctx.slice hidx).size hcp.2 k
        (Nat.zero_le _) hk hreach
    have hliveIdx_get : ∀ sOff, sOff < (ctx.slice hidx).size →
        (((ctx.liveIn hidx).map fun lrow =>
          buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[]).getD sOff #[]) =
        buildLiveListAux ((ctx.liveIn hidx).getD sOff #[]) 0 P.fns[idx].numSlots.toNat #[] := by
      intro sOff hsOff
      have hlsz : (ctx.liveIn hidx).size = (ctx.slice hidx).size := by
        unfold checkFnLive at hlive; exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hlive).1
      rw [array_getD_of_lt _ sOff #[] (by simp [hlsz, hsOff]), Array.getElem_map,
        array_getD_of_lt _ sOff #[] (hlsz ▸ hsOff)]
    have hclosed_nt : ins.isTerminator = false → k + 1 < (ctx.slice hidx).size := by
      intro hnt
      by_cases hlt : k + 1 < (ctx.slice hidx).size
      · exact hlt
      · exfalso
        have hkeq : k = P.fns[idx].codeLen.toNat - 1 := by omega
        have hclFn := prog_closed_fn_of ctx.hcl hidx
        unfold FnInfo.closed at hclFn
        have hpc_last : P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat - 1 = s.pc := by omega
        rw [hpc_last, hcode_s] at hclFn
        exact Bool.false_ne_true (hnt.symm.trans hclFn)
    by_cases hskip :
        (k + 1 < (ctx.slice hidx).size &&
          (ctx.b hidx).pcMap.getD (k + 1) 0 == (ctx.b hidx).pcMap.getD k 0) = true
    · unfold checkCertStepFast at hstepK
      dsimp only at hstepK
      have hstepK_body := ((Bool.and_eq_true _ _).mp hstepK).2
      simp only [hskip, ↓reduceIte, Bool.and_eq_true] at hstepK_body
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hskip
      rcases hskip with ⟨hk1, hpm1⟩
      rcases hstepK_body with ⟨hcanSkip, hedge⟩
      rw [hliveIdx_get (k + 1) hk1] at hedge
      exact ctx.step_sim_skip hidx rfl hpc hpc' hj_cl hrc hrc' hmem hfr hins_wf hstep_s
        hlive halloc hcp_fast huseL hlback hk1 hpm1 hcanSkip hedge
    · have hskipF :
          (k + 1 < (ctx.slice hidx).size &&
            (ctx.b hidx).pcMap.getD (k + 1) 0 == (ctx.b hidx).pcMap.getD k 0) = false :=
        Bool.eq_false_iff.mpr hskip
      let j0 := (ctx.b hidx).pcMap.getD k 0
      let vc := (ctx.cert hidx).vConst.getD k #[]
      let df := (ctx.cert hidx).defd.getD k #[]
      let pc := (ctx.cert hidx).pConst.getD k #[]
      let pe := (ctx.cert hidx).pEq.getD k #[]
      obtain ⟨jA, pcA, peA, touched, hasTouched, ins', hpfxCase, hpreJ,
        htouchChk, hins'_wf, hspec, htgt'Chk, hfallChk, hsuccsChk⟩ :=
        checkCertStepFast_kept_unpack hstepK hskipF
      have hpfxCode : ∀ pIdx (hpIdx : pIdx < (ctx.b hidx).pre.size),
          ∀ dst imm, (ctx.b hidx).pre[pIdx] = .core (.movi dst imm) →
            ctx.P'.code[(ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + pIdx]? =
              some (.core (.movi dst imm)) ∧ dst.toNat < (ctx.b hidx).newNumSlots.toNat := by
        intro pIdx hpIdx dst imm heq
        have hc := ctx.code'_get hidx hpIdx
        rw [heq] at hc
        have hwfP := (hpreAll pIdx hpIdx).1
        rw [array_getD_of_lt _ pIdx .trap hpIdx, heq] at hwfP
        exact ⟨hc, of_decide_eq_true hwfP⟩
      have hpfxSim : ∃ s'A,
          j0 ≤ jA ∧
          runSteps ctx.P' (jA - j0) s' = some s'A ∧
          s'A.pc = (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + jA ∧
          s'A.frame.length = (ctx.b hidx).newNumSlots.toNat ∧
          s'A.retCount = s'.retCount ∧
          s'A.mem = s'.mem ∧
          s'A.stk = s'.stk ∧
          (pcA.isEmpty = true ∨ pcA.size = (ctx.b hidx).newNumSlots.toNat) ∧
          (peA.isEmpty = true ∨ peA.size = (ctx.b hidx).newNumSlots.toNat) ∧
          (∀ p, p < (ctx.b hidx).newNumSlots.toNat → ∀ c, pcA.getD p none = some c →
            s'A.frame.getD p 0 = c) ∧
          (∀ p, p < (ctx.b hidx).newNumSlots.toNat → ∀ q, peA.getD p none = some q →
            q.toNat < (ctx.b hidx).newNumSlots.toNat ∧
            s'A.frame.getD p 0 = s'A.frame.getD q.toNat 0) ∧
          (hasTouched = false → s'A.frame = s'.frame) ∧
          (hasTouched = true → ∀ p, p < (ctx.b hidx).newNumSlots.toNat →
            touched.getD p false = false → s'A.frame.getD p 0 = s'.frame.getD p 0) := by
        rcases hpfxCase with ⟨_, rfl, rfl, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨s'A, hle, hst, hpcA, hlenA, hrcA, hmA, hsA, hpcSz, hpeSz, _, hpcOk, hpeOk,
              htOk⟩ :=
            stepMovIPrefixFast_sound hpfxCode ((ctx.b hidx).pre.size - j0) j0 pc pe
              (Array.replicate (ctx.b hidx).newNumSlots.toNat false) s' hpc' hfr.f'_len
              hfr.pc_sz hfr.pe_sz (by simp) hfr.pc_ok
              (fun p hp q hq => ⟨hfr.pe_lt p hp q hq, hfr.pe_ok p hp q hq⟩)
          exact ⟨s'A, hle, hst, hpcA, hlenA, hrcA, hmA, hsA, hpcSz, hpeSz, hpcOk, hpeOk,
            (fun h => by cases h), (fun _ p hp ht => (htOk p hp ht).2)⟩
        · exact ⟨s', Nat.le_refl _, by rw [Nat.sub_self]; rfl, hpc', hfr.f'_len, rfl, rfl, rfl,
            hfr.pc_sz, hfr.pe_sz, hfr.pc_ok,
            (fun p hp q hq => ⟨hfr.pe_lt p hp q hq, hfr.pe_ok p hp q hq⟩),
            (fun _ => rfl), (fun h => by cases h)⟩
      obtain ⟨s'A, _, hpfxRun, hpcA, hlenA, hrcA, hmA, hsA, hpcA_sz, hpeA_sz,
        hpcA_ok, hpeA_ok, htF, htT⟩ := hpfxSim
      have hjA_lt : jA < (ctx.b hidx).pre.size := by
        rcases Nat.lt_or_ge jA (ctx.b hidx).pre.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hpreJ; cases hpreJ
      have hpreJ_eq : (ctx.b hidx).pre[jA] = ins' := by
        rw [Array.getElem?_eq_getElem hjA_lt] at hpreJ; exact Option.some.inj hpreJ
      have hcode'A : ctx.P'.code[s'A.pc]? =
          some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
            (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ins') := by
        rw [hpcA, ctx.code'_get hidx hjA_lt, hpreJ_eq]
      let dfPre := if df.isEmpty then df
        else dfPreClearAux P.fns[idx].numSlots.toNat vc pcA ((ctx.cmap hidx).getD k #[]) 0 df
      have hdfPre_sz : dfPre.isEmpty = true ∨ dfPre.size = P.fns[idx].numSlots.toNat := by
        dsimp only [dfPre]
        split
        · next hem => exact Or.inl hem
        · next hne =>
          have hdsz := hfr.df_sz.resolve_left hne
          exact Or.inr (dfPreClearAux_spec _ vc pcA _ df hdsz).1
      have hdfPre_get : ∀ v, v < P.fns[idx].numSlots.toNat →
          dfPre.getD v false =
            (df.getD v false &&
              match vc.getD v none,
                pcA.getD (((ctx.cmap hidx).getD k #[]).getD v 0).toNat none with
              | some c1, some c2 => c1 != c2
              | _, _ => true) := by
        intro v hv
        dsimp only [dfPre]
        split
        · next hem => rw [array_getD_of_isEmpty df false v hem]; rfl
        · next hne =>
          have hdsz := hfr.df_sz.resolve_left hne
          exact (dfPreClearAux_spec _ vc pcA _ df hdsz).2 v hv
      have hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
          ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
          vc dfPre pcA peA s.frame s'A.frame := by
        refine ⟨hfr.f_len, hlenA, hfr.lrow_sz, hfr.row_sz, hfr.vc_sz, hdfPre_sz,
          hpcA_sz, hpeA_sz, ?_, fun p hp q hq => (hpeA_ok p hp q hq).1, hfr.vc_ok, ?_,
          hpcA_ok, fun p hp q hq => (hpeA_ok p hp q hq).2⟩
        · intro v hv hdfP
          rw [hdfPre_get v hv] at hdfP
          exact hfr.df_wf v hv ((Bool.and_eq_true _ _).mp hdfP).1
        · intro v hv hlK hndP
          have hcv_lt : (((ctx.cmap hidx).getD k #[]).getD v 0).toNat <
              (ctx.b hidx).newNumSlots.toNat := (hcmAll k hk).2.2 v hv hlK
          refine ⟨hcv_lt, ?_⟩
          cases hdf0 : df.getD v false with
          | false =>
            have hagree0 := (hfr.agree v hv hlK hdf0).2
            by_cases hht : hasTouched = true
            · simp only [hht, Bool.not_true, Bool.false_or] at htouchChk
              rw [hliveIdx_get k hk] at htouchChk
              obtain ⟨idxL, hidxL, hvEq⟩ :=
                buildLiveListAux_mem ((ctx.liveIn hidx).getD k #[]) P.fns[idx].numSlots.toNat
                  hv hlK
              have hnt := checkTouchedAux_spec _ df touched ((ctx.cmap hidx).getD k #[]) 0
                htouchChk idxL hidxL (Nat.zero_le _) (hvEq ▸ hdf0)
              rw [hvEq] at hnt
              rw [htT hht _ hcv_lt hnt]; exact hagree0
            · rw [htF (Bool.eq_false_iff.mpr hht)]; exact hagree0
          | true =>
            rw [hdfPre_get v hv, hdf0, Bool.true_and] at hndP
            cases h1 : vc.getD v none with
            | none => rw [h1] at hndP; cases hndP
            | some c1 =>
              rw [h1] at hndP
              cases h2 : pcA.getD (((ctx.cmap hidx).getD k #[]).getD v 0).toNat none with
              | none => rw [h2] at hndP; cases hndP
              | some c2 =>
                rw [h2] at hndP; dsimp only at hndP
                have hceq : c1 = c2 := by
                  by_cases hEq : c1 = c2
                  · exact hEq
                  · exfalso
                    have : (c1 != c2) = true := bne_iff_ne.mpr hEq
                    rw [this] at hndP; cases hndP
                rw [hfr.vc_ok v hv c1 h1, hpcA_ok _ hcv_lt c2 h2, hceq]
      have hrc'A : s'A.retCount = P.fns[idx].retCount.toNat := hrcA.trans hrc'
      have hmemA : s.mem = s'A.mem := hmem.trans hmA.symm
      have hsp'A : ctx.P'.evalSp s'A.pc (s'A.stk.map (·.pc)) = sp := by
        rw [hsA]
        have hjA_cl : jA < (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat := by
          rw [ctx.fn'_codeLen hidx]; exact hjA_lt
        exact hsp_fn s.pc s'A.pc (by omega) (by omega) (by omega) (by omega)
      cases hcall : instrCallInfo? ins with
      | some callTriple =>
        rcases callTriple with ⟨fnIdx, argBase, retBase⟩
        have hins_call : ins = .core (.bcall fnIdx argBase retBase) := instrCallInfo?_inv hcall
        exact ctx.step_sim_call hidx hpc hpcA hrc hrc'A hmemA hsA hpfxRun hstep_s hcode'A
          hins_call hins_wf hins'_wf huseL hlback hclosed_nt hcmAll hcp_fast hliveIdx_get
          hfrA hspec hfallChk hsuccsChk
      | none =>
        cases hct : instrCallTableInfo? ins with
        | some ctTuple =>
          rcases ctTuple with ⟨tblIdx, idxSlot, argBase, retBase, arity, retCount⟩
          have hins_ct : ins = .core (.bcallt tblIdx idxSlot argBase retBase arity retCount) :=
            instrCallTableInfo?_inv hct
          exact ctx.step_sim_callTable hidx hpc hpcA hrc hrc'A hmemA hsA hpfxRun hstep_s hrun
            hcode'A hins_ct hins_wf hins'_wf huseL hlback hclosed_nt hcmAll hcp_fast hliveIdx_get
            hfrA hspec hfallChk hsuccsChk
        | none =>
          cases hci : instrCallIndInfo? ins with
          | some ciTuple =>
            rcases ciTuple with ⟨ptrSlot, argBase, retBase, arity, retCount⟩
            have hins_ci : ins = .core (.bcalli ptrSlot argBase retBase arity retCount) :=
              instrCallIndInfo?_inv hci
            exact ctx.step_sim_callInd hidx hpc hpcA hrc hrc'A hmemA hsA hpfxRun hstep_s hrun
              hcode'A hins_ci hins_wf hins'_wf huseL hlback hclosed_nt hcmAll hcp_fast hliveIdx_get
              hfrA hspec hfallChk hsuccsChk
          | none =>
            by_cases hret : ∃ resBase, ins = .core (.bret resBase)
            · rcases hret with ⟨resBase, hins_ret⟩
              exact ctx.step_sim_ret hidx hrc hrc'A hmemA hsA hpfxRun hcode_s hcode'A
                hins_ret hins_wf huseL hfrA hspec
            · have hnr : ∀ rb, ins ≠ .core (.bret rb) := fun rb h => hret ⟨rb, h⟩
              exact ctx.step_sim_kept hidx hpc hpcA hrc hrc'A hmemA hsA hpfxRun hstep_s hsp'A
                hcode'A hrun hcall hct hci hnr hins_wf hins'_wf huseL hlback hclosed_nt hlive
                halloc hcmAll hcp_fast hliveIdx_get hfrA hspec htgt'Chk hfallChk hsuccsChk

/-- Instantiated `ProgSimSpec` for `RB64.slotAlloc`. -/
private def SACtx.simSpec {P : Prog} (ctx : SACtx P) : ProgSimSpec P ctx.P' where
  LocalInv := LocalCert ctx
  SavedInv := SavedCert ctx
  fns_size := ctx.fns_size
  fnNames_eq := ctx.fnNames_eq
  stackMeta := ctx.sameStackMeta
  codeLen_pos := fun idx h =>
    ⟨((prog_wf_props ctx.hwf).2.2.2.2 idx h).1,
      by rw [ctx.fn'_codeLen h]; exact (checkFnSlotAlloc_props (ctx.build_ok h).2).2.1⟩
  fn_sig := fun idx h => by rw [ctx.fn'_eq h]; exact ⟨rfl, rfl⟩
  init_ok := ctx.init_ok
  ret_restore := ctx.ret_restore
  step_sim := ctx.step_sim

/-- **Top-level soundness of `RB64.slotAlloc` (`<= std3`, zero `FastInterp.Instr`/`CallBank`):**
Every terminating `RB64.run` on a well-formed, closed `P : RB64.Prog` terminates with identical
return words and memory on `RB64.slotAlloc P`. -/
public theorem slotAlloc_sound {P : Prog} (hwf : P.wf = true) (hcl : P.closed = true)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : run P fuel (init P entry args m) = .done res m') :
    ∃ steps, run (slotAlloc P) steps (init (slotAlloc P) entry args m) = .done res m' := by
  unfold slotAlloc
  split
  · exact ⟨fuel, hrun⟩
  · next hng =>
    have hpos : 0 < P.fns.size := by
      have hf : (!P.wf || !P.closed || P.fns.size == 0) = false := Bool.eq_false_iff.mpr hng
      simp only [hwf, hcl, Bool.not_true, Bool.false_or, beq_eq_false_iff_ne] at hf
      exact Nat.pos_of_ne_zero hf
    cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact ⟨fuel, hrun⟩
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      let ctx : SACtx P := ⟨builds, tot, hwf, hcl, hpos, hb⟩
      exact ctx.simSpec.sim_init hrun

/-! ## 4. Parallel Equivalence (`slotAllocPar_eq`) & Derived Soundness -/

private theorem foldSlotBuilds_eq_buildAllSlotFns (P : Prog)
    (res : Array (Option (FnSliceBuild × Bool))) (hRes : res.size = P.fns.size)
    (hSpec : ∀ (i : Nat) (hi : i < P.fns.size),
      res[i]'(Nat.lt_of_lt_of_eq hi hRes.symm) =
        slotFnStep P.fns P.fns[i] (extractSlice P.code P.fns[i])) :
    ∀ (i : Nat) (builds : Array FnSliceBuild) (tot : Nat) (anyChg : Bool),
      foldSlotBuilds P res hRes i builds tot anyChg =
        buildAllSlotFns P i builds tot anyChg := by
  intro i
  induction hInd : P.fns.size - i generalizing i with
  | zero =>
    intro builds tot anyChg
    have hGe : ¬ i < P.fns.size := by omega
    rw [foldSlotBuilds, buildAllSlotFns]
    simp only [hGe, ↓reduceDIte]
  | succ k ih =>
    intro builds tot anyChg
    by_cases hLt : i < P.fns.size
    · rw [foldSlotBuilds, buildAllSlotFns]
      simp only [hLt, ↓reduceDIte]
      rw [hSpec i hLt]
      dsimp only [slotFnStep]
      cases hLive : checkFnLive P.fns P.fns[i] (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hCh : chooseSlotFn P.fns P.fns[i] (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) with
        | none => rfl
        | some outChg =>
          rcases outChg with ⟨out, chg⟩
          exact ih (i + 1) (by omega) _ _ _
    · rw [foldSlotBuilds, buildAllSlotFns]
      simp only [hLt, ↓reduceDIte]

/-- `RB64.slotAllocPar` returns the exact bit-identical `RB64.Prog` as `RB64.slotAlloc P`. -/
public theorem slotAllocPar_eq (P : Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    slotAllocPar P workers threshold = slotAlloc P := by
  dsimp only [slotAllocPar]
  split
  · next h => simp [slotAlloc, h]
  · next h =>
    split
    · rfl
    · have hF : (!P.wf || !P.closed || P.fns.size == 0) = false := Bool.eq_false_iff.mpr h
      simp only [slotAlloc, hF, Bool.false_eq_true, ↓reduceIte]
      let slices := P.fns.map (extractSlice P.code)
      have hSlices : slices.size = P.fns.size := Array.size_map
      let g : Fin P.fns.size → Option (FnSliceBuild × Bool) := fun i =>
        slotFnStep P.fns P.fns[i.1] (slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm))
      let mkItem : Fin P.fns.size → ParFnItemRB64 := fun i =>
        ⟨cloneFnInfo P.fns[i.1], slices[i.1]'(Nat.lt_of_lt_of_eq i.2 hSlices.symm)⟩
      let costs := P.fns.map fun fn => fn.codeLen.toNat * (fn.numSlots.toNat + 1)
      let res := parEvalFinLptRB64 workers threshold costs P.fns.size g mkItem
        (slotAllocWorker P.fns slices hSlices)
      have hRes : res.1.size = P.fns.size := by rw [res.2, Array.size_ofFn]
      have hSpec : ∀ (i : Nat) (hi : i < P.fns.size),
          res.1[i]'(Nat.lt_of_lt_of_eq hi hRes.symm) =
            slotFnStep P.fns P.fns[i] (extractSlice P.code P.fns[i]) := by
        intro i hi
        have hEq := res.2
        simp [hEq, g, slices]
      have hEmpty : (Array.mkEmpty P.fns.size : Array FnSliceBuild) = #[] := by
        apply Array.ext'; rfl
      change (match foldSlotBuilds P res.1 hRes 0 (Array.mkEmpty P.fns.size) 0 false with
        | none => P
        | some (builds, _) =>
          Prog.copyStackMeta P (emitAllSlices P.fnNames builds 0 0 #[] #[] P.callTables)) = _
      rw [hEmpty, foldSlotBuilds_eq_buildAllSlotFns P res.1 hRes hSpec 0 #[] 0 false]
      cases buildAllSlotFns P 0 #[] 0 false <;> rfl

/-- `RB64.slotAllocPar` preserves `Prog.callTables`. -/
public theorem slotAllocPar_callTables (P : Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    (slotAllocPar P workers threshold).callTables = P.callTables := by
  rw [slotAllocPar_eq P workers threshold]; exact slotAlloc_callTables P

/-- `RB64.slotAllocPar` preserves `Prog.roBase`. -/
public theorem slotAllocPar_roBase (P : Prog) (workers : Nat := 24) (threshold : Nat := 16) :
    (slotAllocPar P workers threshold).roBase = P.roBase := by
  rw [slotAllocPar_eq P workers threshold]; exact slotAlloc_roBase P

/-- `RB64.slotAllocPar` preserves `SameStackMeta`. -/
public theorem slotAllocPar_sameStackMeta (P : Prog) (workers : Nat := 24)
    (threshold : Nat := 16) :
    SameStackMeta P (slotAllocPar P workers threshold) := by
  rw [slotAllocPar_eq P workers threshold]; exact slotAlloc_sameStackMeta P

/-- `RB64.slotAllocPar` preserves `Prog.wf`. -/
public theorem slotAllocPar_wf (P : Prog) (hwf : P.wf = true)
    (workers : Nat := 24) (threshold : Nat := 16) :
    (slotAllocPar P workers threshold).wf = true := by
  rw [slotAllocPar_eq P workers threshold]; exact slotAlloc_wf P hwf

/-- `RB64.slotAllocPar` preserves `Prog.closed`. -/
public theorem slotAllocPar_closed (P : Prog) (hcl : P.closed = true)
    (workers : Nat := 24) (threshold : Nat := 16) :
    (slotAllocPar P workers threshold).closed = true := by
  rw [slotAllocPar_eq P workers threshold]; exact slotAlloc_closed P hcl

/-- `RB64.slotAllocPar` preserves `RB64.run` forward simulation (`<= std3`). -/
public theorem slotAllocPar_sound {P : Prog} (hwf : P.wf = true) (hcl : P.closed = true)
    (workers : Nat := 24) (threshold : Nat := 16)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : run P fuel (init P entry args m) = .done res m') :
    ∃ steps, run (slotAllocPar P workers threshold) steps
      (init (slotAllocPar P workers threshold) entry args m) = .done res m' := by
  rw [slotAllocPar_eq P workers threshold]; exact slotAlloc_sound hwf hcl hrun

end LeanQbe.T.FastInterp.RB64
