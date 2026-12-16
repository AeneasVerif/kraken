/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.FiveCoreBoot0AvEnginePartA
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Parametric Pure-Crypto Avoidance Engine — Summary & Checkpoint Soundness (`FiveCoreBoot0AvEngine`)

Re-exports `FiveCoreBoot0AvEnginePartA` and proves summary dispatch (`avTrySummary_sound`),
multi-step execution (`avRun_sound`), checkpoint chaining (`avRun_checkpoint_step`,
`avRun_checkpoint_trans`, `avRun_finish_trans`), and summary certification (`av_prove_summary`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

private theorem av_findSummary_mem {summs : List AvSummary} {pc : BitVec 32} {sm : AvSummary}
    (h : avFindSummary summs pc = some sm) : sm ∈ summs ∧ sm.entryPc = pc := by
  induction summs with
  | nil => cases h
  | cons hd tl ih =>
    unfold avFindSummary at h; split at h
    · rename_i heq; have hEq := Option.some.inj h; subst hEq; exact ⟨by simp, beq_iff_eq.mp heq⟩
    · obtain ⟨hMem, hPc⟩ := ih h; exact ⟨by simp [hMem], hPc⟩

private def avArgSpec (spCal : BitVec 32) (stkNeed mode sz : Nat) (v : BitVec 32) : Prop :=
  match mode with
  | 0 => True
  | 1 => v.toNat % 4 = 0 ∧ (InSramSpan v sz ∨ InBoot0RomSpan v sz)
  | 2 => InSramSpan v sz ∨ InBoot0RomSpan v sz
  | 3 => v.toNat % 4 = 0 ∧ InSramSpan v sz ∧ SpansDisj v sz spCal stkNeed
  | 4 => InSramSpan v sz ∧ SpansDisj v sz spCal stkNeed
  | 5 => 0 < v.toNat
  | _ => False

private def avClearSpec (e : AvEnv) (spCur sz : Nat) (v : BitVec 32)
    (c0 : Option (Nat × Nat)) : Prop :=
  match c0 with
  | none =>
    ∃ tag < 4, e.argWritable tag = true ∧ 0 < e.argSize tag ∧
      (e.argBase tag).toNat ≤ v.toNat ∧ v.toNat + sz ≤ (e.argBase tag).toNat + e.argSize tag ∧
      SpansDisj v sz e.spBase e.stkBytes
  | some (loW, hiW) =>
    ∃ off, off + sz ≤ e.stkBytes ∧ spCur ≤ off ∧ v = e.spBase + BitVec.ofNat 32 off ∧
      loW = off / 4 ∧ hiW = (off + sz + 3) / 4
private theorem avCheckArg_sound {e : AvEnv} (hE : AvEnvValid e)
    {spCur stkNeed mode sz : Nat} {av : AvVal} {v : BitVec 32} {c0 : Option (Nat × Nat)}
    (hNeedLe : stkNeed ≤ spCur) (hSpCurLe : spCur ≤ e.stkBytes)
    (hm : av.Matches e v) (hChk : avCheckArg (AvCfg.ofEnv e) spCur mode sz av = some c0) :
    avArgSpec (e.spBase + BitVec.ofNat 32 (spCur - stkNeed)) stkNeed mode sz v ∧
    (mode = 3 ∨ mode = 4 → avClearSpec e spCur sz v c0) := by
  let spCal := e.spBase + BitVec.ofNat 32 (spCur - stkNeed)
  have hSpNw := av_inSram_lt hE.2.2.2.1
  have hSpCalTo : (e.spBase + BitVec.ofNat 32 (spCur - stkNeed)).toNat =
      e.spBase.toNat + (spCur - stkNeed) := av_bv32_add_ofNat (by omega)
  rcases mode with _ | _ | _ | _ | _ | _ | mode <;>
    unfold avCheckArg AvCfg.ofEnv at hChk <;> dsimp only at hChk
  · exact ⟨trivial, fun h => by omega⟩
  · refine ⟨?_, fun h => by omega⟩
    cases av with
    | spOff off =>
      simp only at hChk; split at hChk
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hm with ⟨_, hv⟩
        have hVTo : v.toNat = e.spBase.toNat + off := by rw [hv, av_bv32_add_ofNat (by omega)]
        exact ⟨by have := hE.1; omega,
          Or.inl ⟨by have := hE.2.2.2.1.1; omega, by have := hE.2.2.2.1.2; omega⟩⟩
      · cases hChk
    | argPtr tag off =>
      simp only at hChk; split at hChk
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hm with ⟨hT, _, hv⟩
        have hArg := hE.2.2.2.2.2 tag hT hc.1.1.1.2
        have hNw := av_arg_lt hE hT hc.1.1.1.2
        have hVTo : v.toNat = (e.argBase tag).toNat + off := by
          rw [hv, av_bv32_add_ofNat (by omega)]
        have hAl := hArg.1 hc.1.2
        refine ⟨by omega, ?_⟩
        cases hw : e.argWritable tag with
        | true =>
          have h2 := hArg.2; rw [hw] at h2
          exact Or.inl ⟨by have := h2.1.1; omega, by have := h2.1.2; omega⟩
        | false =>
          have h2 := hArg.2; rw [hw] at h2
          rcases h2 with hS | hR
          · exact Or.inl ⟨by have := hS.1; omega, by have := hS.2; omega⟩
          · exact Or.inr ⟨by have := hR.1; omega, by have := hR.2; omega⟩
      · cases hChk
    | lit a =>
      simp only at hChk; split at hChk
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rw [hm]; exact ⟨hc.2, Or.inr ⟨hc.1.1, hc.1.2⟩⟩
      · cases hChk
    | _ => cases hChk
  · refine ⟨?_, fun h => by omega⟩
    cases av with
    | spOff off =>
      simp only at hChk; split at hChk
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hm with ⟨_, hv⟩
        have hVTo : v.toNat = e.spBase.toNat + off := by rw [hv, av_bv32_add_ofNat (by omega)]
        exact Or.inl ⟨by have := hE.2.2.2.1.1; omega, by have := hE.2.2.2.1.2; omega⟩
      · cases hChk
    | argPtr tag off =>
      simp only at hChk; split at hChk
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hm with ⟨hT, _, hv⟩
        have hArg := (hE.2.2.2.2.2 tag hT hc.1.2).2
        have hNw := av_arg_lt hE hT hc.1.2
        have hVTo : v.toNat = (e.argBase tag).toNat + off := by
          rw [hv, av_bv32_add_ofNat (by omega)]
        cases hw : e.argWritable tag with
        | true =>
            rw [hw] at hArg; exact Or.inl ⟨by have := hArg.1.1; omega, by have := hArg.1.2; omega⟩
        | false =>
          rw [hw] at hArg
          rcases hArg with hS | hR
          · exact Or.inl ⟨by have := hS.1; omega, by have := hS.2; omega⟩
          · exact Or.inr ⟨by have := hR.1; omega, by have := hR.2; omega⟩
      · cases hChk
    | lit a =>
      simp only at hChk; split at hChk
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [hm]; exact Or.inr ⟨hc.1, hc.2⟩
      · cases hChk
    | _ => cases hChk
  · cases av with
    | spOff off =>
      simp only at hChk; split at hChk
      · rename_i hc; have hEq := Option.some.inj hChk; subst hEq
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hm with ⟨_, hv⟩
        have hVTo : v.toNat = e.spBase.toNat + off := by rw [hv, av_bv32_add_ofNat (by omega)]
        exact ⟨⟨by have := hE.1; omega,
          ⟨by have := hE.2.2.2.1.1; omega, by have := hE.2.2.2.1.2; omega⟩, Or.inr (by omega)⟩,
          fun _ => ⟨off, hc.1.2, hc.1.1, hv, rfl, rfl⟩⟩
      · cases hChk
    | argPtr tag off =>
      simp only at hChk; split at hChk
      · rename_i hc; have hEq := Option.some.inj hChk; subst hEq
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases hm with ⟨hT, _, hv⟩
        have hArg := hE.2.2.2.2.2 tag hT hc.1.1.1.1.2
        have hWr := hc.1.1.1.2
        have h2 := hArg.2; rw [hWr] at h2
        have hNw := av_inSram_lt h2.1
        have hVTo : v.toNat = (e.argBase tag).toNat + off := by
          rw [hv, av_bv32_add_ofNat (by omega)]
        have hAl := hArg.1 hc.1.1.2
        exact ⟨⟨by omega, ⟨by have := h2.1.1; omega, by have := h2.1.2; omega⟩,
          by rcases h2.2 with hD | hD; exact Or.inl (by omega); exact Or.inr (by omega)⟩,
          fun _ => ⟨tag, hT, hWr, hc.1.1.1.1.2, by omega, by omega,
            by rcases h2.2 with hD | hD; exact Or.inl (by omega); exact Or.inr (by omega)⟩⟩
      · cases hChk
    | _ => cases hChk
  · cases av with
    | spOff off =>
      simp only at hChk; split at hChk
      · rename_i hc; have hEq := Option.some.inj hChk; subst hEq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hm with ⟨_, hv⟩
        have hVTo : v.toNat = e.spBase.toNat + off := by rw [hv, av_bv32_add_ofNat (by omega)]
        exact ⟨⟨⟨by have := hE.2.2.2.1.1; omega, by have := hE.2.2.2.1.2; omega⟩,
          Or.inr (by omega)⟩,
          fun _ => ⟨off, hc.2, hc.1, hv, rfl, rfl⟩⟩
      · cases hChk
    | argPtr tag off =>
      simp only at hChk; split at hChk
      · rename_i hc; have hEq := Option.some.inj hChk; subst hEq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hm with ⟨hT, _, hv⟩
        have hArg := hE.2.2.2.2.2 tag hT hc.1.1.2
        have hWr := hc.1.2
        have h2 := hArg.2; rw [hWr] at h2
        have hNw := av_inSram_lt h2.1
        have hVTo : v.toNat = (e.argBase tag).toNat + off := by
          rw [hv, av_bv32_add_ofNat (by omega)]
        exact ⟨⟨⟨by have := h2.1.1; omega, by have := h2.1.2; omega⟩,
          by rcases h2.2 with hD | hD; exact Or.inl (by omega); exact Or.inr (by omega)⟩,
          fun _ => ⟨tag, hT, hWr, hc.1.1.2, by omega, by omega,
            by rcases h2.2 with hD | hD; exact Or.inl (by omega); exact Or.inr (by omega)⟩⟩
      · cases hChk
    | _ => cases hChk
  · refine ⟨?_, fun h => by omega⟩
    cases av with
    | lit c => simp only at hChk; split at hChk; rename_i hc; rw [hm]; exact hc; cases hChk
    | _ => cases hChk
  · cases hChk
private theorem avRegsForgetCallerSaved_agrees {e : AvEnv} {fr : AvRegs} {rf rf' : RegFile 32}
    (hA : AvRegsAgrees e fr rf) (hSp : rf'.get .sp = rf.get .sp)
    (hCal : ∀ r ∈ rvCalleeSaved, rf'.get r = rf.get r) :
    AvRegsAgrees e (avRegsForgetCallerSaved fr) rf' := by
  intro r
  have hMem : ∀ r', r' ∈ rvCalleeSaved → (fr.get r').Matches e (rf'.get r') := fun r' hr' => by
    rw [hCal r' hr']; exact hA r'
  cases r with
  | x0 => exact regFile_get_x0 _
  | x2 => change (fr.get .sp).Matches e (rf'.get .sp); rw [hSp]; exact hA .sp
  | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 =>
    exact hMem _ (by simp [rvCalleeSaved])
  | _ => trivial

private def avApplyClear (spCur stkNeed : Nat) (c0 : Option (Nat × Nat)) (stk : AvStk) : AvStk :=
  let stk1 := avStkClearRange ((spCur - stkNeed) / 4) (spCur / 4) stk
  match c0 with
  | none => stk1
  | some (loW, hiW) => avStkClearRange loW hiW stk1

private def avDstClearSpec (e : AvEnv) (spCur : Nat) (c0 : Option (Nat × Nat))
    (dstOpt : Option (BitVec 32 × Nat)) : Prop :=
  match dstOpt with
  | none => c0 = none
  | some (db, dl) => avClearSpec e spCur dl db c0
private theorem avTrySummary_sound {env : MmioEnv 32} {e : AvEnv} {x : BitVec 32}
    {summs : List AvSummary} {avoidP : BitVec 32 → Prop}
    {s s' : AvState} {st : MmioState 32}
    (hE : AvEnvValid e) (hSumms : ∀ sm ∈ summs, AvSummarySound env x avoidP sm)
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : AvStateMatches e s st) (hNotDone : s.done = false)
    (hTry : avTrySummary (AvCfg.ofEnv e) summs s = some s') :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env avoidP n st st' ∧ st'.mmioLog = st.mmioLog ∧
      FiveCoreRealMemInv x st'.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st' := by
  have hPc : st.mach.pc = pc64 s.pc := by have h := hM.1; rw [hNotDone] at h; exact h
  unfold avTrySummary at hTry
  cases hF : avFindSummary summs s.pc with
  | none => rw [hF] at hTry; cases hTry
  | some sm =>
    rw [hF] at hTry; dsimp only at hTry
    obtain ⟨hMemSm, hEntryPc⟩ := av_findSummary_mem hF
    have hSoundSm := hSumms sm hMemSm; have hSpM := hM.2.1 .sp
    cases hSpR : s.regs.get .sp with
    | spOff spCur =>
      rw [hSpR] at hTry hSpM; dsimp only at hTry
      split at hTry
      · cases hTry
      · rename_i hCondNot
        have hCond : sm.stkNeed ≤ spCur ∧ spCur % 4 = 0 ∧ sm.stkNeed % 4 = 0 := by
          cases hc : (sm.stkNeed ≤ spCur && spCur % 4 == 0 && sm.stkNeed % 4 == 0)
          · rw [hc] at hCondNot; simp at hCondNot
          · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            exact ⟨hc.1.1, hc.1.2, hc.2⟩
        rcases hSpM with ⟨hSpCurLe, hSpVal⟩; have hSpNw := av_inSram_lt hE.2.2.2.1
        let spCal := e.spBase + BitVec.ofNat 32 (spCur - sm.stkNeed)
        have hSpCalTo : spCal.toNat = e.spBase.toNat + (spCur - sm.stkNeed) :=
          av_bv32_add_ofNat (by omega)
        have hSpCalAl : spCal.toNat % 4 = 0 := by have := hE.1; omega
        have hSpCalSram : InSramSpan spCal sm.stkNeed :=
          ⟨by have := hE.2.2.2.1.1; omega, by have := hE.2.2.2.1.2; omega⟩
        have hSpEqCal : st.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 sm.stkNeed := by
          rw [hSpVal]; dsimp only [spCal]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [show spCur - sm.stkNeed + sm.stkNeed = spCur by omega]
        have hRunCal : ∀ (c0 : Option (Nat × Nat)) (dstOpt : Option (BitVec 32 × Nat)),
            (match s.regs.get .ra with
              | .lit retPc =>
                if retPc.toNat % 2 == 0 then
                  some ⟨retPc, false, avRegsForgetCallerSaved s.regs,
                    avApplyClear spCur sm.stkNeed c0 s.stk⟩
                else none
              | .symRa =>
                some ⟨s.pc, true, avRegsForgetCallerSaved s.regs,
                  avApplyClear spCur sm.stkNeed c0 s.stk⟩
              | _ => none) = some s' →
            avDstClearSpec e spCur c0 dstOpt →
            (∀ ra, st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
              ∃ (n : Nat) (st' : MmioState 32),
                Boot0StepsAvoids env avoidP n st st' ∧ st'.mmioLog = st.mmioLog ∧
                FiveCoreRealMemInv x st'.mach.data.dmem ∧
                NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧ st'.mach.pc = pc64 ra ∧
                st'.mach.data.regs.get .sp = spCal + BitVec.ofNat 32 sm.stkNeed ∧
                (∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r) ∧
                (∀ a : BitVec 32,
                  (a.toNat < spCal.toNat ∨ spCal.toNat + sm.stkNeed ≤ a.toNat) →
                  (match dstOpt with
                   | none => True | some (db, dl) => a.toNat < db.toNat ∨ db.toNat + dl ≤ a.toNat) →
                  st'.mach.data.dmem.get? a = st.mach.data.dmem.get? a)) →
            ∃ (n : Nat) (st' : MmioState 32),
              Boot0StepsAvoids env avoidP n st st' ∧ st'.mmioLog = st.mmioLog ∧
              FiveCoreRealMemInv x st'.mach.data.dmem ∧
                NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
              AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st' := by
          intro c0 dstOpt hRun hC0Out hCall
          have hFinish : ∀ ra, st.mach.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
              ∀ (pc' : BitVec 32) (done' : Bool),
              (if done' then pc64 ra = pc64 e.ra else pc64 ra = pc64 pc') →
              s' = ⟨pc', done', avRegsForgetCallerSaved s.regs,
                avApplyClear spCur sm.stkNeed c0 s.stk⟩ →
              ∃ (n : Nat) (st' : MmioState 32),
                Boot0StepsAvoids env avoidP n st st' ∧ st'.mmioLog = st.mmioLog ∧
                FiveCoreRealMemInv x st'.mach.data.dmem ∧
                NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
                AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st' :=
                  by
            intro ra hRa hRaAl pc' done' hPc' hSEq
            obtain ⟨n, st', hB, hL, hInv', hNs, hPcSt', hSpSt', hCalSt', hPres⟩ :=
              hCall ra hRa hRaAl
            have hAvPres : AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem := by
              intro a hOutSp hOutArg; apply hPres a (by omega)
              cases dstOpt with
              | none => trivial
              | some p =>
                rcases p with ⟨db, dl⟩; unfold avDstClearSpec avClearSpec at hC0Out
                cases c0 with
                | none =>
                  rcases hC0Out with ⟨tag, hT, hWr, hPos, h1, h2, _⟩
                  have hOut := hOutArg tag hT hWr hPos; omega
                | some q =>
                  rcases q with ⟨loW, hiW⟩
                  rcases hC0Out with ⟨off, hOffLe, _, hDbEq, _, _⟩
                  have hDbTo : db.toNat = e.spBase.toNat + off := by
                    rw [hDbEq, av_bv32_add_ofNat (by omega)]
                  omega
            rw [hSEq]
            refine ⟨n, st', hB, hL, hInv', hNs, hAvPres,
              by dsimp only; cases done' <;> simpa [hPcSt'] using hPc',
              avRegsForgetCallerSaved_agrees hM.2.1 (hSpSt'.trans hSpEqCal.symm) hCalSt', ?_⟩
            intro wIdx hwIdx hNeUnk
            have hWIdxLt : wIdx < 4 ^ 6 := by have := hE.2.2.1; omega
            dsimp only at hNeUnk ⊢
            have hNotInCal : ¬((spCur - sm.stkNeed) / 4 ≤ wIdx ∧ wIdx < spCur / 4) := by
              unfold avApplyClear at hNeUnk; dsimp only at hNeUnk
              cases c0 with
              | none =>
                rw [avStkClearRange_get _ _ _ _ hWIdxLt] at hNeUnk
                intro hIn; rw [ite_eq_left hIn] at hNeUnk; exact hNeUnk rfl
              | some q =>
                rcases q with ⟨loW, hiW⟩
                rw [avStkClearRange_get _ _ _ _ hWIdxLt] at hNeUnk
                split at hNeUnk
                · exact absurd rfl hNeUnk
                · rw [avStkClearRange_get _ _ _ _ hWIdxLt] at hNeUnk
                  intro hIn; rw [ite_eq_left hIn] at hNeUnk; exact hNeUnk rfl
            have hStkGetEq : (avApplyClear spCur sm.stkNeed c0 s.stk).get 6 wIdx =
                s.stk.get 6 wIdx := by
              unfold avApplyClear at hNeUnk ⊢; dsimp only at hNeUnk ⊢
              cases c0 with
              | none => rw [avStkClearRange_get _ _ _ _ hWIdxLt, ite_eq_right hNotInCal]
              | some q =>
                rcases q with ⟨loW, hiW⟩
                rw [avStkClearRange_get _ _ _ _ hWIdxLt] at hNeUnk ⊢
                by_cases hIn2 : loW ≤ wIdx ∧ wIdx < hiW
                · rw [ite_eq_left hIn2] at hNeUnk; exact absurd rfl hNeUnk
                · rw [ite_eq_right hIn2, avStkClearRange_get _ _ _ _ hWIdxLt,
                    ite_eq_right hNotInCal]
            rw [hStkGetEq] at hNeUnk ⊢
            obtain ⟨w, hLd, hWM⟩ := hM.2.2 wIdx hwIdx hNeUnk
            refine ⟨w, ?_, hWM⟩
            rw [av_loadInt_of_agree (d1 := st.mach.data.dmem) (fun i hi => by
              apply hPres
              · rw [BitVec.add_assoc, ← BitVec.ofNat_add, av_bv32_add_ofNat (by omega)]; omega
              · cases dstOpt with
                | none => trivial
                | some p =>
                  rcases p with ⟨db, dl⟩; unfold avDstClearSpec avClearSpec at hC0Out
                  cases c0 with
                  | none =>
                    rcases hC0Out with ⟨_, _, _, _, _, _, hDisj⟩
                    rw [BitVec.add_assoc, ← BitVec.ofNat_add, av_bv32_add_ofNat (by omega)]
                    rcases hDisj with hD | hD <;> omega
                  | some q =>
                    rcases q with ⟨loW, hiW⟩
                    rcases hC0Out with ⟨off, hOffLe, _, hDbEq, rfl, rfl⟩
                    have hNotIn2 : ¬(off / 4 ≤ wIdx ∧ wIdx < (off + dl + 3) / 4) := by
                      intro hIn2
                      have hG : (avApplyClear spCur sm.stkNeed (some (off / 4, (off + dl + 3) / 4))
                          s.stk).get 6 wIdx = .unk := by
                        unfold avApplyClear; dsimp only
                        rw [avStkClearRange_get _ _ _ _ hWIdxLt, ite_eq_left hIn2]
                      exact hNeUnk (by rw [← hStkGetEq, hG])
                    have hDbTo : db.toNat = e.spBase.toNat + off := by
                      rw [hDbEq, av_bv32_add_ofNat (by omega)]
                    rw [BitVec.add_assoc, ← BitVec.ofNat_add, av_bv32_add_ofNat (by omega)]; omega)]
            exact hLd
          have hRaM := hM.2.1 .ra
          cases hRaR : s.regs.get .ra with
          | lit retPc =>
            rw [hRaR] at hRun hRaM; dsimp only at hRun
            split at hRun
            · rename_i hEv
              exact hFinish retPc hRaM (beq_iff_eq.mp hEv) retPc false rfl
                (Option.some.inj hRun).symm
            · cases hRun
          | symRa =>
            rw [hRaR] at hRun hRaM; dsimp only at hRun
            exact hFinish e.ra hRaM hE.2.2.2.2.1 s.pc true rfl (Option.some.inj hRun).symm
          | _ => rw [hRaR] at hRun; cases hRun
        by_cases hMc : sm.isMemcpyAl = true
        · simp only [hMc, ↓reduceIte] at hTry; have hA2M := hM.2.1 .a2
          cases hA2R : s.regs.get .a2 with
          | lit lenBv =>
            rw [hA2R] at hTry hA2M; simp only at hTry
            by_cases hLenC : (16 ≤ lenBv.toNat && lenBv.toNat % 4 == 0) = true
            · rw [ite_eq_left hLenC] at hTry
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLenC
              cases h0 : avCheckArg (AvCfg.ofEnv e) spCur 3 lenBv.toNat (s.regs.get .a0) with
              | none => rw [h0] at hTry; cases hTry
              | some c0 =>
                cases h1 : avCheckArg (AvCfg.ofEnv e) spCur 1 lenBv.toNat (s.regs.get .a1) with
                | none => rw [h0, h1] at hTry; cases hTry
                | some c1 =>
                  rw [h0, h1] at hTry; dsimp only at hTry
                  obtain ⟨h0S, h0Out⟩ := avCheckArg_sound hE hCond.1 hSpCurLe (hM.2.1 .a0) h0
                  obtain ⟨h1S, _⟩ := avCheckArg_sound hE hCond.1 hSpCurLe (hM.2.1 .a1) h1
                  refine hRunCal c0 (some (st.mach.data.regs.get .a0, lenBv.toNat)) hTry
                    (h0Out (Or.inl rfl)) (fun ra hRa hRaAl => ?_)
                  apply hSoundSm st spCal ra (some (st.mach.data.regs.get .a0, lenBv.toNat)) hInv
                    (hEntryPc ▸ hPc) hSpEqCal hSpCalAl hCond.2.2 hSpCalSram hRa hRaAl
                  simp only [hMc, ↓reduceIte]
                  exact ⟨lenBv.toNat, hLenC.1, hLenC.2,
                    hA2M.trans (BitVec.eq_of_toNat_eq (by simp)),
                    rfl, h0S.1, h0S.2.1, h0S.2.2, h1S.1, h1S.2⟩
            · rw [ite_eq_right hLenC] at hTry; cases hTry
          | _ => rw [hA2R] at hTry; cases hTry
        · have hMcF : sm.isMemcpyAl = false := Bool.eq_false_iff.mpr hMc
          simp only [hMcF, Bool.false_eq_true, ↓reduceIte] at hTry
          by_cases hMs : sm.isMemsetAl = true
          · simp only [hMs, ↓reduceIte] at hTry; have hA2M := hM.2.1 .a2
            cases hA2R : s.regs.get .a2 with
            | lit lenBv =>
              rw [hA2R] at hTry hA2M; simp only at hTry
              by_cases hLenC : (4 ≤ lenBv.toNat && lenBv.toNat % 4 == 0) = true
              · rw [ite_eq_left hLenC] at hTry
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hLenC
                cases h0 : avCheckArg (AvCfg.ofEnv e) spCur 3 lenBv.toNat (s.regs.get .a0) with
                | none => rw [h0] at hTry; cases hTry
                | some c0 =>
                  rw [h0] at hTry; dsimp only at hTry
                  obtain ⟨h0S, h0Out⟩ := avCheckArg_sound hE hCond.1 hSpCurLe (hM.2.1 .a0) h0
                  refine hRunCal c0 (some (st.mach.data.regs.get .a0, lenBv.toNat)) hTry
                    (h0Out (Or.inl rfl)) (fun ra hRa hRaAl => ?_)
                  apply hSoundSm st spCal ra (some (st.mach.data.regs.get .a0, lenBv.toNat)) hInv
                    (hEntryPc ▸ hPc) hSpEqCal hSpCalAl hCond.2.2 hSpCalSram hRa hRaAl
                  simp only [hMcF, hMs, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨lenBv.toNat, hLenC.1, hLenC.2,
                    hA2M.trans (BitVec.eq_of_toNat_eq (by simp)),
                    rfl, h0S.1, h0S.2.1, h0S.2.2⟩
              · rw [ite_eq_right hLenC] at hTry; cases hTry
            | _ => rw [hA2R] at hTry; cases hTry
          · have hMsF : sm.isMemsetAl = false := Bool.eq_false_iff.mpr hMs
            simp only [hMsF, Bool.false_eq_true, ↓reduceIte] at hTry
            cases h0 : avCheckArg (AvCfg.ofEnv e) spCur sm.a0Mode sm.sz0 (s.regs.get .a0) with
            | none => rw [h0] at hTry; cases hTry
            | some c0 =>
              cases h1 : avCheckArg (AvCfg.ofEnv e) spCur sm.a1Mode sm.sz1 (s.regs.get .a1) with
              | none => rw [h0, h1] at hTry; cases hTry
              | some c1 =>
                cases h2 : avCheckArg (AvCfg.ofEnv e) spCur sm.a2Mode sm.sz2 (s.regs.get .a2) with
                | none => rw [h0, h1, h2] at hTry; cases hTry
                | some c2 =>
                  rw [h0, h1, h2] at hTry; dsimp only at hTry
                  obtain ⟨h0S, h0Out⟩ := avCheckArg_sound hE hCond.1 hSpCurLe (hM.2.1 .a0) h0
                  obtain ⟨h1S, _⟩ := avCheckArg_sound hE hCond.1 hSpCurLe (hM.2.1 .a1) h1
                  obtain ⟨h2S, _⟩ := avCheckArg_sound hE hCond.1 hSpCurLe (hM.2.1 .a2) h2
                  let dstOpt := if sm.a0Mode == 3 || sm.a0Mode == 4 then
                    some (st.mach.data.regs.get .a0, sm.sz0) else none
                  have hC0 : avDstClearSpec e spCur c0 dstOpt := by
                    unfold avDstClearSpec; dsimp only [dstOpt]
                    by_cases hW : (sm.a0Mode == 3 || sm.a0Mode == 4) = true
                    · rw [ite_eq_left hW]; simp only [Bool.or_eq_true, beq_iff_eq] at hW
                      exact h0Out hW
                    · rw [ite_eq_right (by rw [Bool.eq_false_iff.mpr hW]; decide)]
                      have hN34 : sm.a0Mode ≠ 3 ∧ sm.a0Mode ≠ 4 := by
                        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hW; exact hW
                      have hC0None : ∀ m : Nat, m ≠ 3 → m ≠ 4 →
                          avCheckArg (AvCfg.ofEnv e) spCur m sm.sz0 (s.regs.get .a0) = some c0 →
                          c0 = none := by
                        intro m hm3 hm4 hmChk
                        rcases m with _ | _ | _ | _ | _ | _ | m'
                        · unfold avCheckArg at hmChk; exact (Option.some.inj hmChk).symm
                        · unfold avCheckArg at hmChk
                          cases hA0 : s.regs.get .a0 <;> rw [hA0] at hmChk <;> try (cases hmChk)
                          all_goals
                            (simp only at hmChk; split at hmChk; exact (Option.some.inj hmChk).symm;
                             cases hmChk)
                        · unfold avCheckArg at hmChk
                          cases hA0 : s.regs.get .a0 <;> rw [hA0] at hmChk <;> try (cases hmChk)
                          all_goals
                            (simp only at hmChk; split at hmChk; exact (Option.some.inj hmChk).symm;
                             cases hmChk)
                        · exact absurd rfl hm3
                        · exact absurd rfl hm4
                        · unfold avCheckArg at hmChk
                          cases hA0 : s.regs.get .a0 <;> rw [hA0] at hmChk <;> try (cases hmChk)
                          simp only at hmChk; split at hmChk; exact (Option.some.inj hmChk).symm
                          cases hmChk
                        · unfold avCheckArg at hmChk; cases hmChk
                      exact hC0None sm.a0Mode hN34.1 hN34.2 h0
                  refine hRunCal c0 dstOpt hTry hC0 (fun ra hRa hRaAl => ?_)
                  apply hSoundSm st spCal ra dstOpt hInv
                    (hEntryPc ▸ hPc) hSpEqCal hSpCalAl hCond.2.2 hSpCalSram hRa hRaAl
                  simp only [hMcF, hMsF, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨h0S, h1S, h2S, rfl⟩
    | _ => rw [hSpR] at hTry; cases hTry

public theorem avRun_sound (env : MmioEnv 32) {e : AvEnv} {x : BitVec 32}
    {summs : List AvSummary} {avoidB : BitVec 32 → Bool}
    (hE : AvEnvValid e)
    (hSumms : ∀ sm ∈ summs, AvSummarySound env x (fun p => avoidB p = true) sm) :
    ∀ (steps : Nat) {s s' : AvState} {st : MmioState 32},
      FiveCoreRealMemInv x st.mach.data.dmem →
      AvStateMatches e s st →
      avRun (AvCfg.ofEnv e) summs avoidB steps s = some s' →
      ∃ (n : Nat) (st' : MmioState 32),
        Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧ AvStateMatches e s' st'
  | 0, s, s', st, hInv, hM, hRun => by
    unfold avRun at hRun; have hEq := Option.some.inj hRun; subst hEq
    exact ⟨0, st, ⟨.refl (cfg := bao1xCfg) st, fun _ hj => by omega⟩, rfl, hInv,
      nonSramEq_refl _, fun _ _ _ => rfl, hM⟩
  | k + 1, s, s', st, hInv, hM, hRun => by
    unfold avRun at hRun
    cases hStep : avStep (AvCfg.ofEnv e) summs avoidB s with
    | none => rw [hStep] at hRun; cases hRun
    | some s1 =>
      rw [hStep] at hRun
      have hOne : ∃ (n1 : Nat) (st1 : MmioState 32),
          Boot0StepsAvoids env (fun p => avoidB p = true) n1 st st1 ∧ st1.mmioLog = st.mmioLog ∧
          FiveCoreRealMemInv x st1.mach.data.dmem ∧ NonSramEq st.mach.data.dmem st1.mach.data.dmem ∧
          AvMemPreserved e st.mach.data.dmem st1.mach.data.dmem ∧ AvStateMatches e s1 st1 := by
        unfold avStep at hStep
        cases hD : s.done with
        | true =>
          rw [hD] at hStep; simp only [↓reduceIte, Option.some.injEq] at hStep; subst hStep
          exact ⟨0, st, ⟨.refl (cfg := bao1xCfg) st, fun _ hj => by omega⟩, rfl, hInv,
            nonSramEq_refl _, fun _ _ _ => rfl, hM⟩
        | false =>
          rw [hD] at hStep; simp only [Bool.false_eq_true, ↓reduceIte] at hStep
          cases hTry : avTrySummary (AvCfg.ofEnv e) summs s with
          | some sTry =>
            rw [hTry] at hStep; have hEq := Option.some.inj hStep; subst hEq
            exact avTrySummary_sound hE hSumms hInv hM hD hTry
          | none =>
            rw [hTry] at hStep; dsimp only at hStep; split at hStep
            · cases hStep
            · rename_i hCond
              have hC : (avoidB s.pc && 0x6000_0000 ≤ s.pc.toNat &&
                  s.pc.toNat < 0x6000_0000 + 0x14004 && s.pc.toNat % 2 == 0) = true := by
                cases hc : (avoidB s.pc && _ && _ && _)
                · rw [hc] at hCond; simp at hCond
                · rfl
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hC
              rcases hC with ⟨⟨⟨hAv, hLo⟩, hHi⟩, hEv⟩
              cases hF : boot0FetchDecodeFast s.pc with
              | none => rw [hF] at hStep; cases hStep
              | some p =>
                rcases p with ⟨sz, ⟨op⟩⟩; rw [hF] at hStep
                have hB0 : BOOT0_START.toNat = 0x6000_0000 := by decide
                have hd := boot0FetchDecode_of_fast (by omega) (by omega) hEv hF
                obtain ⟨st1, hSt1, hL1, hInv1, hNs1, hPres1, hM1⟩ :=
                  avExecOp_sound hE hInv hM hD hd hStep
                refine ⟨1, st1, ⟨.step hSt1 (.refl (cfg := bao1xCfg) st1), fun j hj sj hsj => ?_⟩,
                  hL1, hInv1, hNs1, hPres1, hM1⟩
                have hj0 : j = 0 := by omega
                subst hj0
                have hEq := MmioByteSteps.deterministic hsj (.refl (cfg := bao1xCfg) st)
                subst hEq; unfold pc32; have hP :=
                  hM.1; rw [hD] at hP; rw [hP, pc32_pc64]; exact hAv
      obtain ⟨n1, st1, hB1, hL1, hInv1, hNs1, hPres1, hM1⟩ := hOne
      obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hPres2, hM2⟩ :=
        avRun_sound env hE hSumms k hInv1 hM1 hRun
      exact ⟨n1 + n2, st2, boot0StepsAvoids_trans hB1 hB2, hL2.trans hL1, hInv2,
        nonSramEq_trans hNs1 hNs2, fun a h1 h2 => (hPres2 a h1 h2).trans (hPres1 a h1 h2), hM2⟩

@[expose] public section

def avMkRegs (entries : List (Reg × AvVal)) : AvRegs :=
  entries.foldl (fun r p => r.set p.1 p.2) (.leaf .unk)

def avMkStk (entries : List (Nat × AvVal)) : AvStk :=
  entries.foldl (fun t p => t.set 6 p.1 p.2) (.leaf .unk)

def avStateCovers (s1 : AvState) (pc : BitVec 32) (done : Bool)
    (regs : List (Reg × AvVal)) (stk : List (Nat × AvVal)) : Bool :=
  (s1.done == done) && (s1.pc == pc) &&
  (regs.all fun p => s1.regs.get p.1 == p.2) &&
  (stk.all fun p => p.1 < 4096 && s1.stk.get 6 p.1 == p.2)

end -- @[expose] public section

private theorem avRegs_set_agrees_same {e : AvEnv} {fr : AvRegs} {rf : RegFile 32}
    (hA : AvRegsAgrees e fr rf) (r : Reg) (av : AvVal)
    (hv : av.Matches e (rf.get r)) :
    AvRegsAgrees e (fr.set r av) rf := by
  intro r'; unfold AvRegs.get AvRegs.set; dsimp only
  by_cases h0 : r' = .x0
  · subst h0; have hz : (Reg.x0.toFin.val == 0) = true := rfl
    simp only [hz, ↓reduceIte]; exact regFile_get_x0 _
  · have h0b : (r'.toFin.val == 0) = false :=
      beq_false_of_ne (fun h => h0 (av_reg_toFin_inj h))
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hr0 : r = .x0
    · subst hr0; have hrz : (Reg.x0.toFin.val == 0) = true := rfl
      simp only [hrz, ↓reduceIte]
      have hOld := hA r'; unfold AvRegs.get at hOld; dsimp only at hOld; rw [h0b] at hOld
      simp only [Bool.false_eq_true, ↓reduceIte] at hOld; exact hOld
    · have hrb : (r.toFin.val == 0) = false :=
        beq_false_of_ne (fun h => hr0 (av_reg_toFin_inj h))
      simp only [hrb, Bool.false_eq_true, ↓reduceIte]
      by_cases he : r' = r
      · subst he; rw [Tree4.get_set_same]; exact hv
      · rw [Tree4.get_set_ne 3 fr r.toFin.val r'.toFin.val av (av_reg_toFin_lt r)
          (av_reg_toFin_lt r') (fun h => he (av_reg_toFin_inj h).symm)]
        have hOld := hA r'; unfold AvRegs.get at hOld; dsimp only at hOld; rw [h0b] at hOld
        simp only [Bool.false_eq_true, ↓reduceIte] at hOld; exact hOld

private theorem avRegs_foldl_agrees {e : AvEnv} {rf : RegFile 32} :
    ∀ (l : List (Reg × AvVal)) (fr : AvRegs),
      AvRegsAgrees e fr rf →
      (∀ p ∈ l, p.2.Matches e (rf.get p.1)) →
      AvRegsAgrees e (l.foldl (fun acc p => acc.set p.1 p.2) fr) rf
  | [], _, hFr, _ => hFr
  | p :: tl, fr, hFr, hL =>
    avRegs_foldl_agrees tl (fr.set p.1 p.2)
      (avRegs_set_agrees_same hFr p.1 p.2 (hL p (by simp)))
      (fun q hq => hL q (by simp [hq]))

private theorem av_tree4_get_leaf {α : Type} (v : α) :
    ∀ (d i : Nat), (Tree4.leaf v).get d i = v
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem avStk_foldl_agrees {e : AvEnv} (hStkLe : e.stkBytes ≤ 16384)
    {dmem : Mem 32} :
    ∀ (l : List (Nat × AvVal)) (stk : AvStk),
      AvStkAgrees e stk dmem →
      (∀ p ∈ l, p.1 < 4096 ∧
        (4 * p.1 + 4 ≤ e.stkBytes → p.2 ≠ .unk →
          ∃ w : BitVec 32,
            Mem.loadInt dmem (e.spBase + BitVec.ofNat 32 (4 * p.1)) 4 = some (w.toNat : Int) ∧
            p.2.Matches e w)) →
      AvStkAgrees e (l.foldl (fun acc p => acc.set 6 p.1 p.2) stk) dmem
  | [], _, hS, _ => hS
  | p :: tl, stk, hS, hL => by
    have hp := hL p (by simp)
    refine avStk_foldl_agrees hStkLe tl (stk.set 6 p.1 p.2) ?_ (fun q hq => hL q (by simp [hq]))
    intro wIdx hW hNe
    have hWlt : wIdx < 4 ^ 6 := by omega
    by_cases he : wIdx = p.1
    · subst he; rw [Tree4.get_set_same] at hNe ⊢; exact hp.2 hW hNe
    · rw [Tree4.get_set_ne 6 stk p.1 wIdx p.2 hp.1 hWlt (Ne.symm he)] at hNe ⊢
      exact hS wIdx hW hNe

public theorem avStateMatches_of_covers {e : AvEnv} (hE : AvEnvValid e)
    {s1 : AvState} {st : MmioState 32} {pc : BitVec 32} {done : Bool}
    {regs : List (Reg × AvVal)} {stk : List (Nat × AvVal)}
    (hM : AvStateMatches e s1 st)
    (hCov : avStateCovers s1 pc done regs stk = true) :
    AvStateMatches e ⟨pc, done, avMkRegs regs, avMkStk stk⟩ st := by
  unfold avStateCovers at hCov
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hCov
  rcases hCov with ⟨⟨⟨hD, hPc⟩, hRegs⟩, hStk⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [← hD, ← hPc]; exact hM.1
  · refine avRegs_foldl_agrees regs (.leaf .unk) ?_ ?_
    · intro r; unfold AvRegs.get; dsimp only
      by_cases h0 : r = .x0
      · subst h0; have hz : (Reg.x0.toFin.val == 0) = true := rfl
        simp only [hz, ↓reduceIte]; exact regFile_get_x0 _
      · have h0b : (r.toFin.val == 0) = false :=
          beq_false_of_ne (fun h => h0 (av_reg_toFin_inj h))
        simp only [h0b, Bool.false_eq_true, ↓reduceIte, av_tree4_get_leaf]; trivial
    · intro p hp; rw [← hRegs p hp]; exact hM.2.1 p.1
  · refine avStk_foldl_agrees hE.2.2.1 stk (.leaf .unk)
      (fun w _ hNe => absurd (av_tree4_get_leaf AvVal.unk 6 w) hNe) ?_
    intro p hp
    have ⟨hLt, hEq⟩ := hStk p hp
    refine ⟨hLt, fun hW hNe => ?_⟩
    rw [← hEq] at hNe ⊢
    exact hM.2.2 p.1 hW hNe

public theorem avRun_checkpoint_step (env : MmioEnv 32) {e : AvEnv} {x : BitVec 32}
    {summs : List AvSummary} {avoidB : BitVec 32 → Bool}
    (hE : AvEnvValid e)
    (hSumms : ∀ sm ∈ summs, AvSummarySound env x (fun p => avoidB p = true) sm)
    {steps : Nat} {s0 : AvState} {pc : BitVec 32} {done : Bool}
    {regs : List (Reg × AvVal)} {stk : List (Nat × AvVal)} {st : MmioState 32}
    (hInv : FiveCoreRealMemInv x st.mach.data.dmem)
    (hM : AvStateMatches e s0 st)
    (hRun : (avRun (AvCfg.ofEnv e) summs avoidB steps s0).map
      (fun s1 => avStateCovers s1 pc done regs stk) = some true) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧
      AvStateMatches e ⟨pc, done, avMkRegs regs, avMkStk stk⟩ st' := by
  cases hRes : avRun (AvCfg.ofEnv e) summs avoidB steps s0 with
  | none => rw [hRes] at hRun; cases hRun
  | some s1 =>
    rw [hRes] at hRun; simp only [Option.map_some, Option.some.injEq] at hRun
    obtain ⟨n, st', hB, hL, hInv', hNs, hP, hM'⟩ :=
      avRun_sound env hE hSumms steps hInv hM hRes
    exact ⟨n, st', hB, hL, hInv', hNs, hP, avStateMatches_of_covers hE hM' hRun⟩

public theorem avRun_checkpoint_trans (env : MmioEnv 32) {e : AvEnv} {x : BitVec 32}
    {summs : List AvSummary} {avoidB : BitVec 32 → Bool}
    (hE : AvEnvValid e)
    (hSumms : ∀ sm ∈ summs, AvSummarySound env x (fun p => avoidB p = true) sm)
    {n1 steps : Nat} {s0 : AvState} {pc : BitVec 32} {done : Bool}
    {regs : List (Reg × AvVal)} {stk : List (Nat × AvVal)} {st st1 : MmioState 32}
    (hB1 : Boot0StepsAvoids env (fun p => avoidB p = true) n1 st st1)
    (hL1 : st1.mmioLog = st.mmioLog) (hInv1 : FiveCoreRealMemInv x st1.mach.data.dmem)
    (hNs1 : NonSramEq st.mach.data.dmem st1.mach.data.dmem)
    (hP1 : AvMemPreserved e st.mach.data.dmem st1.mach.data.dmem)
    (hM1 : AvStateMatches e s0 st1)
    (hRun : (avRun (AvCfg.ofEnv e) summs avoidB steps s0).map
      (fun s1 => avStateCovers s1 pc done regs stk) = some true) :
    ∃ (n : Nat) (st' : MmioState 32),
      Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧
      AvStateMatches e ⟨pc, done, avMkRegs regs, avMkStk stk⟩ st' := by
  obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hP2, hM2⟩ :=
    avRun_checkpoint_step env hE hSumms hInv1 hM1 hRun
  exact ⟨n1 + n2, st2, boot0StepsAvoids_trans hB1 hB2, hL2.trans hL1, hInv2,
    nonSramEq_trans hNs1 hNs2, fun a h1 h2 => (hP2 a h1 h2).trans (hP1 a h1 h2), hM2⟩

public theorem avRun_finish_trans (env : MmioEnv 32) {e : AvEnv} {x : BitVec 32}
    {summs : List AvSummary} {avoidB : BitVec 32 → Bool}
    (hE : AvEnvValid e)
    (hSumms : ∀ sm ∈ summs, AvSummarySound env x (fun p => avoidB p = true) sm)
    {n1 steps : Nat} {s0 : AvState} {pred : AvState → Bool} {st st1 : MmioState 32}
    (hB1 : Boot0StepsAvoids env (fun p => avoidB p = true) n1 st st1)
    (hL1 : st1.mmioLog = st.mmioLog) (hInv1 : FiveCoreRealMemInv x st1.mach.data.dmem)
    (hNs1 : NonSramEq st.mach.data.dmem st1.mach.data.dmem)
    (hP1 : AvMemPreserved e st.mach.data.dmem st1.mach.data.dmem)
    (hM1 : AvStateMatches e s0 st1)
    (hRun : (avRun (AvCfg.ofEnv e) summs avoidB steps s0).map pred = some true) :
    ∃ (n : Nat) (st' : MmioState 32) (fin : AvState),
      Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
      st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
      NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
      AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧
      AvStateMatches e fin st' ∧ pred fin = true := by
  cases hRes : avRun (AvCfg.ofEnv e) summs avoidB steps s0 with
  | none => rw [hRes] at hRun; cases hRun
  | some fin =>
    rw [hRes] at hRun; simp only [Option.map_some, Option.some.injEq] at hRun
    obtain ⟨n2, st2, hB2, hL2, hInv2, hNs2, hP2, hM2⟩ :=
      avRun_sound env hE hSumms steps hInv1 hM1 hRes
    exact ⟨n1 + n2, st2, fin, boot0StepsAvoids_trans hB1 hB2, hL2.trans hL1, hInv2,
      nonSramEq_trans hNs1 hNs2, fun a h1 h2 => (hP2 a h1 h2).trans (hP1 a h1 h2), hM2, hRun⟩

public theorem av_prove_summary_cont (env : MmioEnv 32) {x : BitVec 32}
    {avoidB : BitVec 32 → Bool} (sm : AvSummary)
    (hNoMc : sm.isMemcpyAl = false) (hNoMs : sm.isMemsetAl = false)
    (hStkLe : sm.stkNeed ≤ 16384)
    (hModes : sm.a0Mode ≤ 4 ∧ sm.a1Mode ≤ 2 ∧ sm.a2Mode ≤ 2)
    (hExec : ∀ {e : AvEnv} {st : MmioState 32},
      AvEnvValid e → AvCfg.ofEnv e = avCfgOfSummary sm →
      FiveCoreRealMemInv x st.mach.data.dmem →
      AvStateMatches e (avInitOfSummary sm) st →
      ∃ (n : Nat) (st' : MmioState 32) (fin : AvState),
        Boot0StepsAvoids env (fun p => avoidB p = true) n st st' ∧
        st'.mmioLog = st.mmioLog ∧ FiveCoreRealMemInv x st'.mach.data.dmem ∧
        NonSramEq st.mach.data.dmem st'.mach.data.dmem ∧
        AvMemPreserved e st.mach.data.dmem st'.mach.data.dmem ∧
        AvStateMatches e fin st' ∧ avCheckReturn sm.stkNeed fin = true) :
    AvSummarySound env x (fun p => avoidB p = true) sm := by
  intro st spBase ra dstOpt hInv hPc hSp hSpAl hNeedAl hSpSram hRa hRaAl hArgs
  simp only [hNoMc, hNoMs, Bool.false_eq_true, ↓reduceIte] at hArgs
  rcases hArgs with ⟨hA0, hA1, hA2, hDstEq⟩
  let e : AvEnv :=
    { spBase := spBase, stkBytes := sm.stkNeed, ra := ra, rf0 := st.mach.data.regs
    , argBase := fun t => if t == 0 then st.mach.data.regs.get .a0
        else if t == 1 then st.mach.data.regs.get .a1 else st.mach.data.regs.get .a2
    , argSize := (avCfgOfSummary sm).argSize
    , argWritable := (avCfgOfSummary sm).argWritable
    , argAlign4 := (avCfgOfSummary sm).argAlign4 }
  have hCfgEq : AvCfg.ofEnv e = avCfgOfSummary sm := rfl
  have hE : AvEnvValid e := by
    refine ⟨hSpAl, hNeedAl, hStkLe, hSpSram, hRaAl, fun tag hTag hPos => ?_⟩
    match tag, hTag with
    | 0, _ =>
      have h0A : ∀ (m : Nat), m ≤ 4 →
          avArgSpec spBase sm.stkNeed m sm.sz0 (st.mach.data.regs.get .a0) →
          (if m == 0 then 0 else sm.sz0) > 0 →
          (((m == 1 || m == 3) = true → (st.mach.data.regs.get .a0).toNat % 4 = 0) ∧
           (if (m == 3 || m == 4) = true then
              InSramSpan (st.mach.data.regs.get .a0) (if m == 0 then 0 else sm.sz0) ∧
              SpansDisj (st.mach.data.regs.get .a0) (if m == 0 then 0 else sm.sz0) spBase sm.stkNeed
            else
              InSramSpan (st.mach.data.regs.get .a0) (if m == 0 then 0 else sm.sz0) ∨
              InBoot0RomSpan (st.mach.data.regs.get .a0) (if m == 0 then 0 else sm.sz0))) := by
        intro m hm hA hp
        rcases m with _ | _ | _ | _ | _ | m'
        · simp at hp
        · exact ⟨fun _ => hA.1, hA.2⟩
        · exact ⟨(fun h => by cases h), hA⟩
        · exact ⟨fun _ => hA.1, hA.2.1, hA.2.2⟩
        · exact ⟨(fun h => by cases h), hA.1, hA.2⟩
        · omega
      exact h0A sm.a0Mode hModes.1 hA0 hPos
    | 1, _ =>
      have h1A : ∀ (m : Nat), m ≤ 2 →
          avArgSpec spBase sm.stkNeed m sm.sz1 (st.mach.data.regs.get .a1) →
          (if m == 0 then 0 else sm.sz1) > 0 →
          (((m == 1) = true → (st.mach.data.regs.get .a1).toNat % 4 = 0) ∧
           (InSramSpan (st.mach.data.regs.get .a1) (if m == 0 then 0 else sm.sz1) ∨
            InBoot0RomSpan (st.mach.data.regs.get .a1) (if m == 0 then 0 else sm.sz1))) := by
        intro m hm hA hp
        rcases m with _ | _ | _ | m'
        · simp at hp
        · exact ⟨fun _ => hA.1, hA.2⟩
        · exact ⟨(fun h => by cases h), hA⟩
        · omega
      exact h1A sm.a1Mode hModes.2.1 hA1 hPos
    | 2, _ =>
      have h2A : ∀ (m : Nat), m ≤ 2 →
          avArgSpec spBase sm.stkNeed m sm.sz2 (st.mach.data.regs.get .a2) →
          (if m == 0 then 0 else sm.sz2) > 0 →
          (((m == 1) = true → (st.mach.data.regs.get .a2).toNat % 4 = 0) ∧
           (InSramSpan (st.mach.data.regs.get .a2) (if m == 0 then 0 else sm.sz2) ∨
            InBoot0RomSpan (st.mach.data.regs.get .a2) (if m == 0 then 0 else sm.sz2))) := by
        intro m hm hA hp
        rcases m with _ | _ | _ | m'
        · simp at hp
        · exact ⟨fun _ => hA.1, hA.2⟩
        · exact ⟨(fun h => by cases h), hA⟩
        · omega
      exact h2A sm.a2Mode hModes.2.2 hA2 hPos
    | 3, _ => simp [e, avCfgOfSummary] at hPos
  have hInitM : AvStateMatches e (avInitOfSummary sm) st := by
    refine ⟨hPc, ?_, fun _ _ h => absurd rfl h⟩
    intro r
    cases r with
    | x0 => exact regFile_get_x0 _ | x1 => exact hRa | x2 => exact ⟨Nat.le_refl _, hSp⟩
    | x8 | x9 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27 => rfl
    | x10 =>
      change (avArgInit sm.a0Mode 0).Matches e (st.mach.data.regs.get .a0)
      match hm : sm.a0Mode with
      | 0 => trivial
      | 1 | 2 | 3 | 4 => exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      | _ + 5 => omega
    | x11 =>
      change (avArgInit sm.a1Mode 1).Matches e (st.mach.data.regs.get .a1)
      match hm : sm.a1Mode with
      | 0 => trivial
      | 1 | 2 => exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      | _ + 3 => omega
    | x12 =>
      change (avArgInit sm.a2Mode 2).Matches e (st.mach.data.regs.get .a2)
      match hm : sm.a2Mode with
      | 0 => trivial
      | 1 | 2 => exact ⟨by decide, Nat.zero_le _, (BitVec.add_zero _).symm⟩
      | _ + 3 => omega
    | _ => trivial
  obtain ⟨n, st', fin, hB, hL, hInv', hNs, hPres, hM', hRun⟩ := hExec hE hCfgEq hInv hInitM
  unfold avCheckReturn at hRun; simp only [Bool.and_eq_true, beq_iff_eq] at hRun
  rcases hRun with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDone, hSpF⟩, hS0⟩, hS1⟩, hS2⟩, hS3⟩, hS4⟩, hS5⟩,
    hS6⟩, hS7⟩, hS8⟩, hS9⟩, hS10⟩, hS11⟩
  have hPc' : st'.mach.pc = pc64 ra := by have h := hM'.1; rw [hDone] at h; exact h
  have hSp' : st'.mach.data.regs.get .sp = spBase + BitVec.ofNat 32 sm.stkNeed := by
    have h := hM'.2.1 .sp; rw [hSpF] at h; exact h.2
  have hCal' : ∀ r ∈ rvCalleeSaved, st'.mach.data.regs.get r = st.mach.data.regs.get r := by
    intro r hr
    simp only [rvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | (have h := hM'.2.1 .s0; rw [hS0] at h; exact h)
      | (have h := hM'.2.1 .s1; rw [hS1] at h; exact h)
      | (have h := hM'.2.1 .s2; rw [hS2] at h; exact h)
      | (have h := hM'.2.1 .s3; rw [hS3] at h; exact h)
      | (have h := hM'.2.1 .s4; rw [hS4] at h; exact h)
      | (have h := hM'.2.1 .s5; rw [hS5] at h; exact h)
      | (have h := hM'.2.1 .s6; rw [hS6] at h; exact h)
      | (have h := hM'.2.1 .s7; rw [hS7] at h; exact h)
      | (have h := hM'.2.1 .s8; rw [hS8] at h; exact h)
      | (have h := hM'.2.1 .s9; rw [hS9] at h; exact h)
      | (have h := hM'.2.1 .s10; rw [hS10] at h; exact h)
      | (have h := hM'.2.1 .s11; rw [hS11] at h; exact h)
  refine ⟨n, st', hB, hL, hInv', hNs, hPc', hSp', hCal', fun a hOutSp hOutDst => ?_⟩
  apply hPres a hOutSp
  intro tag hTag hWr hPos
  match tag, hTag with
  | 0, _ =>
    dsimp only [e, avCfgOfSummary] at hWr hPos ⊢
    simp only [beq_self_eq_true, ↓reduceIte] at hWr hPos ⊢
    have hNz : (sm.a0Mode == 0) = false := by
      cases h0 : (sm.a0Mode == 0)
      · rfl
      · have : sm.a0Mode = 0 := beq_iff_eq.mp h0; simp [this] at hWr
    simp only [hNz, Bool.false_eq_true, ↓reduceIte]
    rw [hDstEq, hWr] at hOutDst; exact hOutDst
  | 1, _ | 2, _ | 3, _ => simp [e, avCfgOfSummary] at hWr

public theorem av_prove_summary (env : MmioEnv 32) {x : BitVec 32}
    {summs : List AvSummary} {avoidB : BitVec 32 → Bool}
    (sm : AvSummary) (steps : Nat)
    (hNoMc : sm.isMemcpyAl = false) (hNoMs : sm.isMemsetAl = false)
    (hStkLe : sm.stkNeed ≤ 16384)
    (hModes : sm.a0Mode ≤ 4 ∧ sm.a1Mode ≤ 2 ∧ sm.a2Mode ≤ 2)
    (hSumms : ∀ s ∈ summs, AvSummarySound env x (fun p => avoidB p = true) s)
    (hRun : (avRun (avCfgOfSummary sm) summs avoidB steps (avInitOfSummary sm)).map
      (avCheckReturn sm.stkNeed) = some true) :
    AvSummarySound env x (fun p => avoidB p = true) sm :=
  av_prove_summary_cont env sm hNoMc hNoMs hStkLe hModes fun hE hCfg hInv hM0 => by
    cases hRes : avRun (avCfgOfSummary sm) summs avoidB steps (avInitOfSummary sm) with
    | none => rw [hRes] at hRun; cases hRun
    | some fin =>
      rw [hRes] at hRun; simp only [Option.map_some, Option.some.injEq] at hRun
      obtain ⟨n, st', hB, hL, hInv', hNs, hPres, hM'⟩ :=
        avRun_sound env hE hSumms steps hInv hM0 (hCfg.symm ▸ hRes)
      exact ⟨n, st', fin, hB, hL, hInv', hNs, hPres, hM', hRun⟩

/-! ## 3. Tier-0 Axiom Hygiene Guards (`<= std3`) -/

/-- info:
'LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore.av_prove_summary'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms av_prove_summary

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.FiveCore
