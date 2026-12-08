/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.NatDivKernelLemmas2
public import LeanQbe.T.FastInterp.NatDivKernelLemmas3
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.InterpArenaBytes

/-!
# `NatDivKernel` Proofs Part 4: `VMStepRel`, `natDivModStep_sound` & `CallBank` Refinement
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open NatDivImpl

/-! ## 5. `VMStepRel`, `natDivModStep_sound` & `natDivModBankStep_refines` -/

/-- Multi-step `VM.stepSafe` transition relation (`≥ 1` concrete VM steps) over pool-free
`VM.State` (`VM.runSafeSlow` / `VM.runSafe`). -/
public inductive VMStepRel (P : Prog) : VM.State → VM.StepOut → Prop where
  | one {s : VM.State} (hs : VM.SafeStep P s) (out : VM.StepOut) :
      VM.stepSafe P s hs = out → VMStepRel P s out
  | trans {s s1 : VM.State} (hs : VM.SafeStep P s)
      (h1 : VM.stepSafe P s hs = .next s1) (out : VM.StepOut) :
      VMStepRel P s1 out → VMStepRel P s out

/-- `VMStepRel` ending in `.done` determines `VM.runSafe` exactly. -/
public theorem VMStepRel.runSafe_done {P : Prog} {s : VM.State} {out : VM.StepOut}
    (hrel : VMStepRel P s out) :
    ∀ {rs : List UInt64} {mem' : ByteArray},
      out = .done rs mem' →
      ∀ (hs : VM.SafeHalts P s),
        VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount hs = (rs, mem') := by
  induction hrel with
  | one hstep _ hEq =>
    intro rs mem' hout hs
    have hd : VM.stepSafe P _ hs.safeStep = .done rs mem' := hEq.trans hout
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hd; rfl
    · next pc1 hi1 mem1 stk1 rc1 heq => cases heq.symm.trans hd
  | trans hstep h1 _ _ ih =>
    intro rs mem' hout hs
    have hn : VM.stepSafe P _ hs.safeStep = .next _ := h1
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hn
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next _ := heq.symm.trans hn
      cases heq'
      rw [← VM.runSafe_eq_slow (lo := ())]
      exact ih hout (hs.next heq)

/-- `VMStepRel` ending in `.next s'` preserves `VM.SafeHalts` and `VM.runSafe` exactly. -/
public theorem VMStepRel.runSafe_next {P : Prog} {s : VM.State} {out : VM.StepOut}
    (hrel : VMStepRel P s out) :
    ∀ {s' : VM.State}, out = .next s' →
      ∀ (hs : VM.SafeHalts P s),
        ∃ hs' : VM.SafeHalts P s',
          VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount hs =
          VM.runSafe P s'.pc s'.lo s'.hi s'.mem s'.stk s'.retCount hs' := by
  induction hrel with
  | one hstep _ hEq =>
    intro s' hout hs
    have hn : VM.stepSafe P _ hs.safeStep = .next s' := hEq.trans hout
    refine ⟨hs.next hn, ?_⟩
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hn
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next s' := heq.symm.trans hn
      cases heq'
      rw [← VM.runSafe_eq_slow (lo := ())]
  | trans hstep h1 _ _ ih =>
    intro s' hout hs
    have hn : VM.stepSafe P _ hs.safeStep = .next _ := h1
    obtain ⟨hs', hrun⟩ := ih hout (hs.next hn)
    refine ⟨hs', ?_⟩
    rw [VM.runSafe_eq_slow, VM.runSafeSlow]
    split
    · next rs1 mem1 heq => cases heq.symm.trans hn
    · next pc1 hi1 mem1 stk1 rc1 heq =>
      have heq' : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next _ := heq.symm.trans hn
      cases heq'
      rw [← VM.runSafe_eq_slow (lo := ())]
      exact (runSafe_irrel _ _).trans hrun

/-- `VMStepRel` descends strictly in `SafeHaltsIn` step count (for `Pack64Lemmas` well-founded
termination). -/
public theorem VMStepRel.safeHaltsIn_pred {P : Prog} {s : VM.State} {out : VM.StepOut}
    (hrel : VMStepRel P s out) :
    ∀ {n : Nat}, VM.SafeHaltsIn P n s →
      ∀ {s' : VM.State}, out = .next s' →
        ∃ m, m < n ∧ VM.SafeHaltsIn P m s' := by
  induction hrel with
  | one hs _ hstep =>
    intro n hn s' hout
    obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs (hstep.trans hout)
    exact ⟨m, Nat.lt_succ_self m, hm⟩
  | trans hs h1 _ _ ih =>
    intro n hn s' hout
    obtain ⟨k, rfl, hk⟩ := safeHaltsIn_step_pred hn hs h1
    obtain ⟨m, hmk, hm⟩ := ih hk hout
    exact ⟨m, Nat.lt_trans hmk (Nat.lt_succ_self k), hm⟩

private theorem vmStepRel_of_avm_done {P : Prog} (hwf : Prog.wf P = true) :
    ∀ (steps : Nat) (a : AVM.State) (c : VM.State) {rs : List UInt64} {m' : Mem 64},
      StateRel P a c →
      AVM.run P steps a = .done rs m' →
      ∃ mem', mem'.size = c.mem.size ∧ MemRefines mem' m' ∧ VMStepRel P c (.done rs mem') := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ h; cases h
  | succ k ih =>
    intro a c rs m' hrel hrun
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => rw [hstep] at hrun; cases hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => rw [hvm] at hmatch; exact False.elim hmatch
      | done rs' mem' =>
        rw [hvm] at hmatch
        have hsz := VM.stepSafe_mem_size P c hs
        rw [hvm] at hsz
        exact ⟨mem', hsz, hmatch.2, hmatch.1 ▸ VMStepRel.one hs _ hvm⟩
    | next a1 =>
      rw [hstep] at hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
      | next c1 =>
        rw [hvm] at hmatch
        have hsz1 := VM.stepSafe_mem_size P c hs
        rw [hvm] at hsz1
        obtain ⟨mem', hsz2, href', hrel'⟩ := ih a1 c1 hmatch hrun
        exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hs hvm _ hrel'⟩

private theorem frame_get_eq_of_frameRel {ns : UInt16} {af : List UInt64} {hi : ByteArray}
    (hfr : FrameRel ns af hi) {i : Slot} (hiLt : i.toNat < ns.toNat)
    (hok : Frame.SlotOk hi i) (hhi : hi.size < USize.size) :
    Frame.get hi i hok hhi = AVM.frameGet af i :=
  hfr.get hiLt hok hhi

private theorem initFrame_getElem_lt6 (ns : Nat) (a na b nb q r : UInt64) (hns : 6 ≤ ns) :
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 0 = a ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 1 = na ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 2 = b ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 3 = nb ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 4 = q ∧
    AVM.frameGet (AVM.initFrame ns [a, na, b, nb, q, r]) 5 = r := by
  have hlen : ([a, na, b, nb, q, r] : List UInt64).length = 6 := rfl
  have hget : ∀ (k : Nat) (hk : k < 6),
      (AVM.initFrame ns [a, na, b, nb, q, r]).getD k 0 = [a, na, b, nb, q, r][k]'hk := by
    intro k hk
    unfold AVM.initFrame
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by simp; omega)]
    rfl
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide),
    hget 3 (by decide), hget 4 (by decide), hget 5 (by decide)⟩

private theorem vmStepRel_reachIn_caller_fields {P : Prog} (hwf : Prog.wf P = true) :
    ∀ (steps : Nat) (a : AVM.State) (c : VM.State)
      (savedA : AVM.SavedFrame) (restA : List AVM.SavedFrame)
      (savedC : VM.SavedFrame) (restC : List VM.SavedFrame)
      (m' : Mem 64),
      0 < steps →
      StateRel P a c →
      (∃ s0 : AVM.State, a = { s0 with stk := s0.stk ++ (savedA :: restA) } ∧
        AVM.run P steps s0 = .done [] m') →
      (∃ prefC : List VM.SavedFrame, c.stk = prefC ++ (savedC :: restC) ∧
        prefC.length = (a.stk.length - (savedA :: restA).length)) →
      ∃ mem', mem'.size = c.mem.size ∧ MemRefines mem' m' ∧
        VMStepRel P c (.next ⟨savedC.pc, savedC.hi, mem', restC, savedC.retCount⟩) := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ _ hpos; omega
  | succ k ih =>
    intro a c savedA restA savedC restC m' _ hrel ⟨s0, haEq, hrun0⟩ ⟨prefC, hcStk, hprefLen⟩
    unfold AVM.run at hrun0
    cases hcode : P.code[s0.pc]? with
    | none => simp [AVM.step, hcode] at hrun0
    | some ins =>
      have hpcEq : a.pc = s0.pc := by rw [haEq]
      have hstepS0 : AVM.step P s0 = AVM.dstep P ins.sem s0 := by simp [AVM.step, hcode]
      have hstepA : AVM.step P a = AVM.dstep P ins.sem a := by simp [AVM.step, hpcEq, hcode]
      rw [hstepS0] at hrun0
      by_cases hcr : isCallOrRet ins = false
      · have ⟨hnc, hnr⟩ := instr_nonCallRet_sem hcr
        have hm0 := dstep_nonCallRet_stk_append P ins.sem s0 (savedA :: restA) hnc hnr
        cases hd : AVM.dstep P ins.sem s0 with
        | trap => rw [hd] at hrun0; cases hrun0
        | done _ _ => rw [hd] at hm0; exact False.elim hm0
        | next s1 =>
          rw [hd] at hrun0 hm0
          have hStepA_val : AVM.step P a = .next { s1 with stk := s1.stk ++ savedA :: restA } := by
            rw [hstepA, haEq]; exact hm0.1
          obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
          rw [hStepA_val] at hmatch
          cases hvm : VM.stepSafe P c hsC with
          | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
          | next c1 =>
            rw [hvm] at hmatch
            have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
            have hcodeC : P.code.uget c.pc hsC.hpc = ins := by
              have h1 : P.code[c.pc.toNat]? = some ins := by rw [hpcC]; exact hcode
              have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                Array.getElem?_eq_getElem hsC.hpc
              exact Option.some.inj (h2.symm.trans h1)
            have hc1Stk : c1.stk = c.stk := by
              rw [stepSafe_at hcodeC] at hvm
              obtain ⟨_, _, _, h1, _⟩ := stepSafeAux_nonCallRet_next c.pc c.hi c.mem
                ⟨c.stk, [], c.retCount, 0⟩ ⟨[], [], 0, 0⟩ hsC.hmem hsC.hhi
                (fun _ hx => by cases hx) (fun _ hx => by cases hx) ins hcr
                (hcodeC ▸ hsC.hins) (instrSafe_nonCallRet_irrel hcr (hcodeC ▸ hsC.hins))
              rw [h1] at hvm; cases hvm; rfl
            have hsz1 := VM.stepSafe_mem_size P c hsC
            rw [hvm] at hsz1
            obtain ⟨mem', hsz2, href', htr⟩ := ih _ c1 savedA restA savedC restC m'
              (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
              hmatch ⟨s1, rfl, hrun0⟩
              ⟨prefC, hc1Stk.trans hcStk, by
                rw [haEq] at hprefLen; simp [hm0.2] at hprefLen ⊢; exact hprefLen⟩
            exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
      · cases ins with
        | ret resBase =>
          cases hs0Stk : s0.stk with
          | nil =>
            have hpref0 : prefC = [] := by
              have h1 : a.stk.length = (savedA :: restA).length := by rw [haEq, hs0Stk]; simp
              have h2 : prefC.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero h2
            subst hpref0
            simp only [List.nil_append] at hcStk
            dsimp only [Instr.sem, AVM.dstep] at hrun0
            rw [hs0Stk] at hrun0
            dsimp only at hrun0
            simp only [AVM.RunResult.done.injEq] at hrun0
            rcases hrun0 with ⟨hrs0, hm'Eq⟩
            have hrc0 : s0.retCount = 0 := by
              have hlenRS : ∀ (f : List UInt64) (b n : Nat), (AVM.readSlice f b n).length = n := by
                intro f b n
                induction n generalizing b with
                | zero => rfl
                | succ m ih => simp [AVM.readSlice, ih]
              have hl := congrArg List.length hrs0
              rw [hlenRS] at hl
              exact hl
            have hStepA_val : AVM.step P a = .next
                { pc := savedA.pc, frame := savedA.frame, retCount := savedA.retCount,
                  mem := s0.mem, stk := restA } := by
              rw [hstepA, haEq, hs0Stk]
              dsimp only [Instr.sem, AVM.dstep]
              simp only [List.nil_append]
              rw [hrs0]
              rfl
            obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
            have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
            have hcodeC : P.code.uget c.pc hsC.hpc = .ret resBase := by
              have h1 : P.code[c.pc.toNat]? = some (.ret resBase) := by rw [hpcC]; exact hcode
              have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                Array.getElem?_eq_getElem hsC.hpc
              exact Option.some.inj (h2.symm.trans h1)
            have hrcC0 : c.retCount = 0 := by
              apply UInt16.toNat.inj
              have := hrel.2.2.2.2.1
              rw [haEq, hrc0] at this
              change c.retCount.toNat = 0
              omega
            have hvmRet : VM.stepSafe P c hsC =
                .next ⟨savedC.pc, savedC.hi, c.mem, restC, savedC.retCount⟩ := by
              rw [stepSafe_at hcodeC]
              dsimp only [VM.stepSafeAux]
              unfold VM.execRet
              cases c with
              | mk cpc chi cmem cstk crc =>
                dsimp only at hcStk hrcC0 ⊢
                subst hcStk; subst hrcC0
                dsimp only [VM.LoopOut.toStepOut]
                rfl
            rw [hStepA_val, hvmRet] at hmatch
            exact ⟨c.mem, rfl, hm'Eq ▸ hmatch.2.2.2.1, VMStepRel.one hsC _ hvmRet⟩
          | cons svA srA =>
            have hprefPos : 0 < prefC.length := by
              rw [hprefLen, haEq, hs0Stk]; simp; omega
            cases prefC with
            | nil => simp at hprefPos
            | cons svC srC =>
              simp only [List.cons_append] at hcStk
              dsimp only [Instr.sem, AVM.dstep] at hrun0
              rw [hs0Stk] at hrun0
              have hStepA_val : AVM.step P a = .next
                  { pc := svA.pc,
                    frame := AVM.writeSlice svA.frame svA.retBase.toNat
                      (AVM.readSlice s0.frame resBase.toNat s0.retCount),
                    retCount := svA.retCount, mem := s0.mem,
                    stk := srA ++ savedA :: restA } := by
                rw [hstepA, haEq, hs0Stk]
                simp only [Instr.sem, AVM.dstep, List.cons_append]
              obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
              rw [hStepA_val] at hmatch
              cases hvm : VM.stepSafe P c hsC with
              | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
              | next c1 =>
                rw [hvm] at hmatch
                have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
                have hcodeC : P.code.uget c.pc hsC.hpc = .ret resBase := by
                  have h1 : P.code[c.pc.toNat]? = some (.ret resBase) := by rw [hpcC]; exact hcode
                  have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                    Array.getElem?_eq_getElem hsC.hpc
                  exact Option.some.inj (h2.symm.trans h1)
                have hc1Stk : c1.stk = srC ++ savedC :: restC := by
                  rw [stepSafe_at hcodeC] at hvm
                  dsimp only [VM.stepSafeAux] at hvm
                  unfold VM.execRet at hvm
                  cases c with
                  | mk cpc chi cmem cstk crc =>
                    dsimp only at hcStk hvm
                    subst hcStk
                    dsimp only [VM.LoopOut.toStepOut] at hvm
                    cases hvm; rfl
                have hsz1 := VM.stepSafe_mem_size P c hsC
                rw [hvm] at hsz1
                obtain ⟨mem', hsz2, href', htr⟩ := ih _ c1 savedA restA savedC restC m'
                  (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
                  hmatch ⟨_, rfl, hrun0⟩
                  ⟨srC, hc1Stk, by
                    rw [haEq, hs0Stk] at hprefLen; simp [List.length_append] at hprefLen ⊢; omega⟩
                exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
        | call fnIdx ab rb =>
          dsimp only [Instr.sem, AVM.dstep] at hrun0
          cases hf : P.fns[fnIdx.toNat]? with
          | none => rw [hf] at hrun0; cases hrun0
          | some callee =>
            rw [hf] at hrun0
            have hStepA_val : AVM.step P a = .next
                { pc := callee.entry.toNat,
                  frame := AVM.initFrame callee.numSlots.toNat
                    (AVM.readSlice s0.frame ab.toNat callee.arity.toNat),
                  retCount := callee.retCount.toNat, mem := s0.mem,
                  stk := ⟨s0.pc + 1, s0.frame, s0.retCount, rb⟩ ::
                    (s0.stk ++ savedA :: restA) } := by
              rw [hstepA, haEq]
              simp only [Instr.sem, AVM.dstep, hf]
            obtain ⟨hsC, hmatch⟩ := stepSafe_sim hwf hrel (by rw [hStepA_val]; simp)
            rw [hStepA_val] at hmatch
            cases hvm : VM.stepSafe P c hsC with
            | done _ _ => rw [hvm] at hmatch; exact False.elim hmatch
            | next c1 =>
              rw [hvm] at hmatch
              have hpcC : c.pc.toNat = s0.pc := by rw [← hpcEq, hrel.2.1]
              have hcodeC : P.code.uget c.pc hsC.hpc = .call fnIdx ab rb := by
                have h1 : P.code[c.pc.toNat]? = some (.call fnIdx ab rb) := by
                  rw [hpcC]; exact hcode
                have h2 : P.code[c.pc.toNat]? = some (P.code[c.pc.toNat]'hsC.hpc) :=
                  Array.getElem?_eq_getElem hsC.hpc
                exact Option.some.inj (h2.symm.trans h1)
              have hc1Stk : ∃ svNew, c1.stk = svNew :: (prefC ++ savedC :: restC) := by
                rw [stepSafe_at hcodeC] at hvm
                dsimp only [VM.stepSafeAux] at hvm
                unfold VM.execCall at hvm
                dsimp only at hvm
                have hfin : ∀ (callee : FnInfo)
                    (harg : Frame.SliceOk c.hi ab callee.arity)
                    (har : callee.arity.toNat ≤ callee.numSlots.toNat)
                    (res : Frame.AllocRes)
                    (hbp : Frame.BytePrefix (Frame.initRegs callee.numSlots) res.buf),
                    (VM.finishAlloc callee c.pc c.hi c.mem c.stk ab rb c.retCount 0 hsC.hhi
                      harg har res hbp).toStepOut = .next c1 →
                    ∃ svNew, c1.stk = svNew :: (prefC ++ savedC :: restC) := by
                  intro callee harg har res hbp hEq
                  cases res <;>
                    (simp only [VM.finishAlloc, VM.LoopOut.toStepOut, VM.StepOut.next.injEq] at hEq
                     rw [← hEq]
                     exact ⟨⟨c.pc + 1, c.hi, rb, c.retCount⟩, by dsimp only; rw [hcStk]⟩)
                exact hfin _ _ _ _ _ hvm
              obtain ⟨svNew, hstk1⟩ := hc1Stk
              have hsz1 := VM.stepSafe_mem_size P c hsC
              rw [hvm] at hsz1
              obtain ⟨mem', hsz2, href', htr⟩ := ih _ c1 savedA restA savedC restC m'
                (by cases k with | zero => simp [AVM.run] at hrun0 | succ _ => omega)
                hmatch ⟨_, rfl, hrun0⟩
                ⟨svNew :: prefC, hstk1, by rw [haEq] at hprefLen; simp at hprefLen ⊢; omega⟩
              exact ⟨mem', hsz2.trans hsz1, href', VMStepRel.trans hsC hvm _ htr⟩
        | _ => simp [isCallOrRet] at hcr

/-- **Main `VM.State` Refinement Theorem (`natDivModStep_sound`):**
When `P` has verified `bn_divmod` at `fnIdx` (`BnDivModAt P fnIdx info`) and VM state `s0` is
at `bn_divmod`'s entry with valid initialized frame (`FrameRel` to `AVM.initFrame`) and valid call
stack (`StackRel P 0 aStk s0.stk`), any fast-path transition `natDivModStep s0 hhi hmem = some out`
is **bit-for-bit identical** to a multi-step `VM.stepSafe` execution (`VMStepRel P s0 out`) — for
both top-level calls (`.done [] mem'`) and callee returns (`.next ⟨saved.pc, saved.hi, mem', rest,
saved.retCount⟩`). -/
public theorem natDivModStep_sound {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {s0 : VM.State} {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hhi : s0.hi.size < USize.size) (hmem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize)
    (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    {out : VM.StepOut}
    (hstep : natDivModStep s0 hhi hmem = some out) :
    VMStepRel P s0 out := by
  have hfn_mem : info ∈ P.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp hbn.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, _, harLe, _⟩ := prog_wf_fn_props hbn.wf hfn_mem
  have hns6 : 6 ≤ info.numSlots.toNat := by rw [hbn.harity] at harLe; exact harLe
  have h48 : 48 ≤ s0.hi.size := by have := hfr.2.1; omega
  have hargs := initFrame_getElem_lt6 info.numSlots.toNat a na b nb q r hns6
  unfold natDivModStep at hstep
  have hd48 : ∀ {α : Type} (P : 48 ≤ s0.hi.size → α) (Q : ¬ 48 ≤ s0.hi.size → α),
      @dite α (48 ≤ s0.hi.size) (decHiGe48 s0.hi hhi) P Q = P h48 := fun P Q => by
    cases decHiGe48 s0.hi hhi with
    | isTrue h => rfl
    | isFalse h => exact absurd h48 h
  rw [hd48] at hstep
  simp only [hrc, beq_self_eq_true, ↓reduceIte, natDivModMemFastUSize_eq] at hstep
  have fg := fun (i : Slot) (hi6 : i.toNat < 6) =>
    frame_get_eq_of_frameRel hfr (i := i) (by omega) (natDiv_slot_lt6_ok h48 i hi6) hhi
  rw [fg 0 (by decide), fg 1 (by decide), fg 2 (by decide),
      fg 3 (by decide), fg 4 (by decide), fg 5 (by decide),
      hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
      hargs.2.2.2.2.1, hargs.2.2.2.2.2] at hstep
  cases hfast : natDivModMemFast s0.mem hmem a na b nb q r with
  | none => rw [hfast] at hstep; cases hstep
  | some memFast =>
    rw [hfast] at hstep
    obtain ⟨hfastSz, hcore, hbPos, _, _, _, _, _⟩ := natDivModMemFast_spec hmem hfast
    obtain ⟨mRest, hm0Split, hRestBytes⟩ :=
      mem_At_split_4_array64 s0.mem hmem a na b nb q r hcore
    have hrg := natDivModRangesOk_unpack hmem hcore
    have hnaGe := hrg.naGe; have hnbGe := hrg.nbGe
    have htopNz : (baLimbs s0.mem b.toNat nb.toNat)[nb.toNat - 1]! ≠ 0#64 := by
      have hbang : (baLimbs s0.mem b.toNat nb.toNat)[nb.toNat - 1]! =
          (baLimbs s0.mem b.toNat nb.toNat)[nb.toNat - 1]'(by rw [baLimbs_length]; omega) :=
        getElem!_pos _ _ (by rw [baLimbs_length]; omega)
      rw [hbang]
      unfold natDivModMemFast at hfast
      simp only [hcore, ↓reduceDIte] at hfast
      split at hfast
      · next htop => exact natDivMod_topLimb_nz hmem hcore htop
      · cases hfast
    obtain ⟨steps, qXs', rXs', m', hrunAVM, hql', hrl', hqv, hrv, hm'⟩ :=
      hbn.hspec a.toBitVec na.toBitVec b.toBitVec nb.toBitVec q.toBitVec r.toBitVec
        (baLimbs s0.mem a.toNat na.toNat) (baLimbs s0.mem b.toNat nb.toNat)
        (baLimbs s0.mem q.toNat na.toNat) (baLimbs s0.mem r.toNat nb.toNat)
        (Eq mRest) (s0.mem.data.toList.At 0#64)
        (by change 0 < na.toNat; omega) (by change 0 < nb.toNat; omega)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        (by rw [baLimbs_length]; exact Nat.le_refl _)
        htopNz hm0Split
    have hql : qXs'.length = na.toNat := hql'.trans (baLimbs_length s0.mem q.toNat na.toNat)
    have hrl : rXs'.length = nb.toNat := hrl'.trans (baLimbs_length s0.mem r.toNat nb.toNat)
    have haT : (baLimbs s0.mem a.toNat na.toNat).take na.toBitVec.toNat =
        baLimbs s0.mem a.toNat na.toNat :=
      List.take_of_length_le (by rw [baLimbs_length]; exact Nat.le_refl _)
    have hbT : (baLimbs s0.mem b.toNat nb.toNat).take nb.toBitVec.toNat =
        baLimbs s0.mem b.toNat nb.toNat :=
      List.take_of_length_le (by rw [baLimbs_length]; exact Nat.le_refl _)
    have hqVal' : limbsVal qXs' = limbsVal (baLimbs s0.mem a.toNat na.toNat) /
        limbsVal (baLimbs s0.mem b.toNat nb.toNat) := by
      rwa [haT, hbT, List.take_of_length_le (by rw [hql]; exact Nat.le_refl _)] at hqv
    have hrVal' : limbsVal rXs' = limbsVal (baLimbs s0.mem a.toNat na.toNat) %
        limbsVal (baLimbs s0.mem b.toNat nb.toNat) := by
      rwa [haT, hbT, List.take_of_length_le (by rw [hrl]; exact Nat.le_refl _)] at hrv
    have href0 : MemRefines s0.mem (s0.mem.data.toList.At 0#64) := by
      intro p b0 hget
      have hmemP : p ∈ s0.mem.data.toList.At 0#64 := by
        rw [ExtHashMap.get?_eq_getElem?] at hget
        exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hget]; rfl)
      have hlt : p.toNat < s0.mem.size := (mem_At_mem_iff s0.mem hmem p).mp hmemP
      have hbyte := mem_At_getElem_byte s0.mem hmem p.toNat hlt
      have hpEq : BitVec.ofNat 64 p.toNat = p := BitVec.eq_of_toNat_eq (by simp)
      rw [hpEq] at hbyte
      exact ⟨hlt, Option.some.inj (hbyte.symm.trans hget)⟩
    have hstateRel : StateRel P
        { pc := info.entry.toNat,
          frame := AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r],
          retCount := 0,
          mem := s0.mem.data.toList.At 0#64,
          stk := aStk } s0 := by
      refine ⟨hbn.closed, ?_, hmem, href0, ?_, ?_, hstk⟩
      · rw [hpc, UInt32.toNat_toUSize]
      · rw [hrc]; rfl
      · exact ⟨info, hfn_mem, hfr, Nat.le_refl _, Nat.lt_add_of_pos_right hlenPos,
          by rw [hbn.hret]; rfl⟩
    cases hstkC : s0.stk with
    | nil =>
      rw [hstkC] at hstep hstk
      cases aStk with
      | cons _ _ => cases hstk
      | nil =>
        cases hstep
        obtain ⟨memVM, hvmSz, hrefVM, hvmRel⟩ :=
          vmStepRel_of_avm_done hbn.wf steps _ s0 hstateRel hrunAVM
        have hmemEq := natDivModMemFast_eq_of_bnDivModPost hmem hfast hRestBytes
          hql hrl hqVal' hrVal' hm' hvmSz hrefVM
        rwa [hmemEq]
    | cons savedC restC =>
      rw [hstkC] at hstep hstk
      cases aStk with
      | nil => cases hstk
      | cons savedA restA =>
        cases hstep
        have hstepsPos : 0 < steps := by
          cases steps with
          | zero => cases hrunAVM
          | succ _ => omega
        obtain ⟨memVM, hvmSz, hrefVM, hvmRel⟩ :=
          vmStepRel_reachIn_caller_fields hbn.wf steps _ s0 savedA restA savedC restC m'
            hstepsPos hstateRel
            ⟨{ pc := info.entry.toNat,
               frame := AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r],
               retCount := 0, mem := s0.mem.data.toList.At 0#64, stk := [] }, rfl, hrunAVM⟩
            ⟨[], by simp [hstkC], by simp⟩
        have hmemEq := natDivModMemFast_eq_of_bnDivModPost hmem hfast hRestBytes
          hql hrl hqVal' hrVal' hm' hvmSz hrefVM
        rwa [hmemEq]

/-- Direct `VM.runSafe` observational equality corollary for `natDivModStep`. -/
public theorem natDivModStep_runSafe_eq {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {s0 : VM.State} {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hhi : s0.hi.size < USize.size) (hmem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    (hs0 : VM.SafeHalts P s0)
    {out : VM.StepOut}
    (hstep : natDivModStep s0 hhi hmem = some out) :
    match out with
    | .done rs mem' =>
      VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs0 = (rs, mem')
    | .next s1 =>
      ∃ hs1 : VM.SafeHalts P s1,
        VM.runSafe P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs0 =
        VM.runSafe P s1.pc s1.lo s1.hi s1.mem s1.stk s1.retCount hs1 := by
  have hrel := natDivModStep_sound hbn hhi hmem hpc hrc hfr hstk hstep
  cases out with
  | done rs mem' => exact hrel.runSafe_done rfl hs0
  | next s1 => exact hrel.runSafe_next rfl hs0

private theorem checkEntryArgsLive_unique {P : Prog} {fnIdx arity : Nat}
    {info : FnInfo} (hinfo : P.fns[fnIdx]? = some info)
    (hchk : checkEntryArgsLive P fnIdx arity = true) :
    ∀ {j : Nat} (hj : j < P.fns.size),
      P.fns[j].entry.toNat ≤ info.entry.toNat →
      info.entry.toNat < P.fns[j].entry.toNat + P.fns[j].codeLen.toNat →
      j = fnIdx := by
  unfold checkEntryArgsLive at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true] at hchk
  have huniq := hchk.1
  unfold checkFnEntryUnique at huniq
  intro j hj hle hlt
  have hall := (rangeAll_iff 0 P.fns.size _).mp huniq j (Nat.zero_le _) (by omega)
  by_cases heq : j = fnIdx
  · exact heq
  · have hbeq : (j == fnIdx) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Array.getElem?_eq_getElem hj] at hall
    simp [hle, hlt] at hall

private theorem checkEntryArgsLive_get {P : Prog} {fnIdx arity : Nat}
    {info : FnInfo} (hinfo : P.fns[fnIdx]? = some info)
    (hchk : checkEntryArgsLive P fnIdx arity = true)
    (hlt : arity ≤ info.numSlots.toNat)
    (hpos : 0 < (computeLiveHintsBits P.fns info (extractSlice P.code info)).size) :
    ∀ u, u < arity → (fnLiveRow P fnIdx 0).getD u false = true := by
  unfold checkEntryArgsLive at hchk
  rw [hinfo] at hchk
  simp only [Bool.and_eq_true] at hchk
  intro u hu
  have hall := (rangeAll_iff 0 arity _).mp hchk.2 u (Nat.zero_le _) (by omega)
  unfold fnLiveRow fnLiveTable
  rw [hinfo]
  dsimp only
  have hrow0 : ((computeLiveHintsBits P.fns info (extractSlice P.code info)).map
      (bitsToRow info.numSlots.toNat)).getD 0 #[] =
      bitsToRow info.numSlots.toNat
        ((computeLiveHintsBits P.fns info (extractSlice P.code info))[0]'hpos) := by
    simp [Array.getD, hpos]
  rw [hrow0]
  unfold bitsToRow
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; omega),
    Option.getD_some, Array.getElem_ofFn]
  have h0 : (computeLiveHintsBits P.fns info (extractSlice P.code info)).getD 0 #[] =
      (computeLiveHintsBits P.fns info (extractSlice P.code info))[0]'hpos := by
    simp [Array.getD, hpos]
  rwa [h0] at hall

/-- **Wave-2 `CallBank` / `PackStateRel` Refinement Theorem (`natDivModBankStep_sound`):**
When `P` has verified `bn_divmod` at `fnIdx` (`BnDivModAt P fnIdx info`), concrete `CallBank`
configuration `c0` refines entry state `s0` via `PackStateRel P s0 c0` (either clean
`dirtyOk = false` or dirty `dirtyOk = true` with `checkEntryArgsLive P fnIdx 6 = true`), any
fast-path transition `natDivModBankStep ... = some out` matches a multi-step `VM.stepSafe`
transition (`VMStepRel`) and preserves `PackStateRel` verbatim — with **zero** live-slot
weakening needed on `VM.State`! -/
public theorem natDivModBankStep_sound {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {s0 : VM.State} {c0 : BankCfg} {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    (hpsr : PackStateRel P s0 c0)
    (hliveArgs : c0.bank.dirtyOk = true → checkEntryArgsLive P fnIdx 6 = true)
    (hc_hi : c0.hi.size < USize.size) (hc_mem : c0.mem.size < USize.size)
    (hc_bank : CallBankOk c0.bank)
    (hc_stk : match c0.bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase c0.bank.retCount)
    {out : BankOut}
    (hbstep : natDivModBankStep c0.hi c0.mem c0.bank hc_hi hc_mem hc_bank hc_stk = some out) :
    match out with
    | .done rs mem' => VMStepRel P s0 (.done rs mem')
    | .next pc' hi' mem' bank' =>
      ∃ s1, VMStepRel P s0 (.next s1) ∧ PackStateRel P s1 ⟨pc', hi', mem', bank'⟩ := by
  have hfn_mem : info ∈ P.fns.toList := by
    have h := Array.getElem?_eq_some_iff.mp hbn.hinfo
    exact Array.mem_toList_iff.mpr (h.2 ▸ Array.getElem_mem h.1)
  have ⟨_, hlenPos, _, harLe, _⟩ := prog_wf_fn_props hbn.wf hfn_mem
  have hns6 : 6 ≤ info.numSlots.toNat := by rw [hbn.harity] at harLe; exact harLe
  have h48_s0 : 48 ≤ s0.hi.size := by have := hfr.2.1; omega
  have hargs := initFrame_getElem_lt6 info.numSlots.toNat a na b nb q r hns6
  unfold natDivModBankStep at hbstep
  split at hbstep
  · next h48_c =>
    split at hbstep
    · next hrc_c =>
      have hslotsEq : ∀ (i : Slot) (hi6 : i.toNat < 6),
          Frame.get c0.hi i (natDiv_slot_lt6_ok h48_c i hi6) hc_hi =
          Frame.get s0.hi i (natDiv_slot_lt6_ok h48_s0 i hi6) hs0_hi := by
        intro i hi6
        unfold PackStateRel at hpsr
        by_cases hdir : c0.bank.dirtyOk = true
        · simp only [hdir, ↓reduceIte] at hpsr
          obtain ⟨hg, hlive⟩ := hpsr
          rcases hlive with ⟨_, _, _, _, _, idx', hidx', hge', hlt', _, hag⟩
          have hfn_lt : fnIdx < P.fns.size := (Array.getElem?_eq_some_iff.mp hbn.hinfo).1
          have hfn_eq : P.fns[fnIdx]'hfn_lt = info :=
            Option.some.inj ((Array.getElem?_eq_getElem hfn_lt).symm.trans hbn.hinfo)
          have hpc_nat : s0.pc.toNat = info.entry.toNat := by
            rw [hpc, UInt32.toNat_toUSize]
          have hidxEq : idx' = fnIdx :=
            checkEntryArgsLive_unique hbn.hinfo (hliveArgs hdir) hidx'
              (hpc_nat ▸ hge') (hpc_nat ▸ hlt')
          subst idx'
          have hoff0 : s0.pc.toNat - P.fns[fnIdx].entry.toNat = 0 := by rw [hpc_nat, hfn_eq]; omega
          rw [hoff0] at hag
          have hposBits :
              0 < (computeLiveHintsBits P.fns info (extractSlice P.code info)).size := by
            have hsz := hg.row_sz hfn_lt (by rw [hfn_eq]; exact hlenPos)
            unfold fnLiveRow fnLiveTable at hsz
            rw [hbn.hinfo] at hsz
            dsimp only at hsz
            cases hbits : (computeLiveHintsBits P.fns info (extractSlice P.code info)).size with
            | zero =>
              have hgetD : ((computeLiveHintsBits P.fns info (extractSlice P.code info)).map
                  (bitsToRow info.numSlots.toNat)).getD 0 #[] = #[] := by
                simp [Array.getD, hbits]
              rw [hgetD, hfn_eq] at hsz
              simp at hsz; omega
            | succ _ => exact Nat.succ_pos _
          have hlive_i :=
            checkEntryArgsLive_get hbn.hinfo (hliveArgs hdir) hns6 hposBits i.toNat hi6
          exact hag.2.2.2.2.2 i (by rw [hfn_eq]; omega) hlive_i
            (natDiv_slot_lt6_ok h48_s0 i hi6) (natDiv_slot_lt6_ok h48_c i hi6) hs0_hi hc_hi
        · simp only [hdir] at hpsr
          exact hpsr.2.1.get_eq (natDiv_slot_lt6_ok h48_s0 i hi6) (natDiv_slot_lt6_ok h48_c i hi6)
            hs0_hi hc_hi
      have hmemEqC : c0.mem = s0.mem := by
        unfold PackStateRel at hpsr
        by_cases hdir : c0.bank.dirtyOk = true
        · simp only [hdir, ↓reduceIte] at hpsr; exact hpsr.2.2.1
        · simp only [hdir] at hpsr; exact hpsr.2.2.1
      have hgS := fun (i : Slot) (hi6 : i.toNat < 6) =>
        (hslotsEq i hi6).trans (frame_get_eq_of_frameRel hfr (by omega) _ hs0_hi)
      dsimp only at hbstep
      rw [hgS 0 (by decide), hgS 1 (by decide), hgS 2 (by decide),
          hgS 3 (by decide), hgS 4 (by decide), hgS 5 (by decide),
          hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
          hargs.2.2.2.2.1, hargs.2.2.2.2.2] at hbstep
      have hfastCongr : natDivModMemFast c0.mem hc_mem a na b nb q r =
          natDivModMemFast s0.mem hs0_mem a na b nb q r := by
        have hc : ∀ (m1 m2 : ByteArray) (heq : m1 = m2) (h1 : m1.size < USize.size)
            (h2 : m2.size < USize.size),
            natDivModMemFast m1 h1 a na b nb q r = natDivModMemFast m2 h2 a na b nb q r := by
          intro _ _ heq; subst heq; intros; rfl
        exact hc c0.mem s0.mem hmemEqC hc_mem hs0_mem
      rw [hfastCongr] at hbstep
      cases hfast : natDivModMemFast s0.mem hs0_mem a na b nb q r with
      | none => rw [hfast] at hbstep; cases hbstep
      | some memFast =>
        rw [hfast] at hbstep
        simp only [Option.some.injEq] at hbstep
        have hvmStep : natDivModStep s0 hs0_hi hs0_mem =
            some (match s0.stk with
              | [] => .done [] memFast
              | saved :: rest => .next ⟨saved.pc, saved.hi, memFast, rest, saved.retCount⟩) := by
          unfold natDivModStep
          have hd48 : ∀ {α : Type} (P : 48 ≤ s0.hi.size → α) (Q : ¬ 48 ≤ s0.hi.size → α),
              @dite α (48 ≤ s0.hi.size) (decHiGe48 s0.hi hs0_hi) P Q = P h48_s0 := fun P Q => by
            cases decHiGe48 s0.hi hs0_hi with
            | isTrue h => rfl
            | isFalse h => exact absurd h48_s0 h
          rw [hd48]
          simp only [hrc, beq_self_eq_true, ↓reduceIte, natDivModMemFastUSize_eq]
          have fg := fun (i : Slot) (hi6 : i.toNat < 6) =>
            frame_get_eq_of_frameRel hfr (i := i) (by omega)
              (natDiv_slot_lt6_ok h48_s0 i hi6) hs0_hi
          rw [fg 0 (by decide), fg 1 (by decide), fg 2 (by decide),
              fg 3 (by decide), fg 4 (by decide), fg 5 (by decide),
              hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
              hargs.2.2.2.2.1, hargs.2.2.2.2.2, hfast]
          cases s0.stk <;> rfl
        have hvmRel := natDivModStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk hvmStep
        have hres0 : Frame.SliceOk c0.hi 0 c0.bank.retCount := by
          rw [hrc_c]; exact ⟨by decide, fun i hi0 => by cases hi0⟩
        have hread0 : Frame.readSlice c0.hi 0 c0.bank.retCount hres0 hc_hi = [] := by
          have h0 : ∀ (rc : UInt16) (hr : rc = 0) (h1 : Frame.SliceOk c0.hi 0 rc),
              Frame.readSlice c0.hi 0 rc h1 hc_hi = [] := by
            intro rc hr _; subst hr
            unfold Frame.readSlice Frame.readSliceAux; simp
          exact h0 c0.bank.retCount hrc_c hres0
        have hcopySlice0 : ∀ (dstHi : ByteArray) (dstBase : Slot)
            (h2 : Frame.SliceOk dstHi dstBase c0.bank.retCount) (hdst : dstHi.size < USize.size),
            Frame.copySlice c0.hi 0 dstHi dstBase c0.bank.retCount hres0 h2 hc_hi hdst = dstHi := by
          intro dstHi dstBase h2 hdst
          have h0 : ∀ (rc : UInt16) (hr : rc = 0)
              (h1 : Frame.SliceOk c0.hi 0 rc) (h2' : Frame.SliceOk dstHi dstBase rc),
              Frame.copySlice c0.hi 0 dstHi dstBase rc h1 h2' hc_hi hdst = dstHi := by
            intro rc hr _ _; subst hr
            unfold Frame.copySlice Frame.copySliceAux; simp
          exact h0 c0.bank.retCount hrc_c hres0 h2
        -- Case-split on `c0.bank.dirtyOk` and `s0.stk` to discharge `CallBank.execRet`!
        unfold PackStateRel at hpsr
        by_cases hdir : c0.bank.dirtyOk = true
        · simp only [hdir, ↓reduceIte] at hpsr
          obtain ⟨hg, hlive⟩ := hpsr
          rcases hlive with ⟨_, _, _, _, hstkL, _, _, _, _, _, _⟩
          generalize hts : c0.bank.toStack = ts at hstkL
          generalize hss : s0.stk = ss at hstkL hvmRel
          cases hstkL with
          | nil =>
            have hretNil :=
              CallBank.execRet_nil c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
            rw [hretNil, hread0] at hbstep
            subst hbstep
            exact hvmRel
          | cons cidx hcidx ck hck1 hspc hspc_eq hsrb hsrc hcfn_rc hcrb_le hsag hcpost hrest =>
            rename_i sa sb ra rb
            obtain ⟨bank', hretCons, hok', hdk', hrc', hts'⟩ :=
              CallBank.execRet_cons c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
            rw [hretCons, hcopySlice0 sb.hi sb.retBase (hts ▸ hc_stk).2 (hts ▸ hc_stk).1] at hbstep
            subst hbstep
            refine ⟨⟨sa.pc, sa.hi, memFast, ra, sa.retCount⟩, hvmRel, ?_⟩
            unfold PackStateRel
            have hdir' : bank'.dirtyOk = true := hdk'.trans hdir
            simp only [hdir', ↓reduceIte]
            have hoff_c : sa.pc.toNat - P.fns[cidx].entry.toNat = ck + 1 := by omega
            refine ⟨hg, hspc.symm, rfl, hrc'.trans hsrc.symm, hok',
              hts'.symm ▸ (hcfn_rc.symm ▸ hrest), cidx, hcidx, by dsimp only; omega,
              by dsimp only; omega, hcfn_rc, ?_⟩
            dsimp only
            rw [hoff_c]
            refine ⟨hg.row_sz hcidx hck1, hsag.2.1, hsag.2.2.1, hsag.2.2.2.1, hsag.2.2.2.2.1,
              fun v hv hliveV hA hB => hsag.2.2.2.2.2 v hv (hcpost v.toNat hv hliveV (by
                rw [hrc]
                change ¬(sa.retBase.toNat ≤ v.toNat ∧ v.toNat < sa.retBase.toNat + 0)
                omega)) hA hB⟩
        · simp only [hdir] at hpsr
          rcases hpsr with ⟨_, _, _, hstkP, _, _⟩
          generalize hts : c0.bank.toStack = ts at hstkP
          cases hstk0 : s0.stk with
          | nil =>
            rw [hstk0] at hstkP hvmRel
            cases ts with
            | cons _ _ => cases hstkP
            | nil =>
              have hretNil :=
                CallBank.execRet_nil c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
              rw [hretNil, hread0] at hbstep
              subst hbstep
              exact hvmRel
          | cons sa ra =>
            rw [hstk0] at hstkP hvmRel
            cases ts with
            | nil => cases hstkP
            | cons sb rb =>
              cases hstkP with
              | cons hspc hsbp hsrb hsrc hrestP =>
                obtain ⟨bank', hretCons, hok', hdk', hrc', hts'⟩ :=
                  CallBank.execRet_cons c0.hi memFast c0.bank 0 hc_hi hc_bank hres0 hc_stk hts
                rw [hretCons, hcopySlice0 sb.hi sb.retBase
                  (hts ▸ hc_stk).2 (hts ▸ hc_stk).1] at hbstep
                subst hbstep
                refine ⟨⟨sa.pc, sa.hi, memFast, ra, sa.retCount⟩, hvmRel, ?_⟩
                unfold PackStateRel
                have hdir' : ¬bank'.dirtyOk = true := by rw [hdk']; exact hdir
                simp only [hdir']
                exact ⟨hspc.symm, hsbp, rfl, hts'.symm ▸ hrestP, hrc'.trans hsrc.symm, hok',
                  Bool.eq_false_iff.mpr hdir'⟩
    · cases hbstep
  · cases hbstep

/-- **One-Stop Pure-Bytecode `Pack64VM` Loop Refinement Theorem (`natDivModBankStep_refines`):**
Matches the exact `packedStepRel_refines_done` + `packedStepRel_refines_next` contract of
`Pack64Lemmas.runPackedLoop_refines_runSafeSlow`:
* On `.done rs mem'`: `VM.runSafeSlow` from `s0` equals `(rs, mem')`.
* On `.next pc' hi' mem' bank'`: there exists `s'` with strictly smaller `VM.SafeHaltsIn` step
  count `m < n`, `PackStateRel P s' ⟨pc', hi', mem', bank'⟩`, `BankHalts P ⟨pc', hi', mem', bank'⟩`,
  and exact `VM.runSafeSlow` equality between `s0` and `s'`. -/
public theorem natDivModBankStep_refines {P : Prog} {fnIdx : Nat} {info : FnInfo}
    (hbn : BnDivModAt P fnIdx info)
    {n : Nat} {s0 : VM.State} {c0 : BankCfg}
    {a na b nb q r : UInt64} {aStk : List AVM.SavedFrame}
    (hn : VM.SafeHaltsIn P n s0)
    (hs0_hi : s0.hi.size < USize.size) (hs0_mem : s0.mem.size < USize.size)
    (hpc : s0.pc = info.entry.toUSize) (hrc : s0.retCount = 0)
    (hfr : FrameRel info.numSlots
      (AVM.initFrame info.numSlots.toNat [a, na, b, nb, q, r]) s0.hi)
    (hstk : StackRel P 0 aStk s0.stk)
    (hpsr : PackStateRel P s0 c0)
    (hliveArgs : c0.bank.dirtyOk = true → checkEntryArgsLive P fnIdx 6 = true)
    (hc_hi : c0.hi.size < USize.size) (hc_mem : c0.mem.size < USize.size)
    (hc_bank : CallBankOk c0.bank)
    (hc_stk : match c0.bank.toStack with
      | [] => True
      | s :: _ => s.hi.size < USize.size ∧ Frame.SliceOk s.hi s.retBase c0.bank.retCount)
    {out : BankOut}
    (hbstep : natDivModBankStep c0.hi c0.mem c0.bank hc_hi hc_mem hc_bank hc_stk = some out) :
    match out with
    | .done rs mem' =>
      ∀ (hsh : VM.SafeHalts P s0),
        VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh = (rs, mem')
    | .next pc' hi' mem' bank' =>
      ∃ (m : Nat) (s' : VM.State),
        m < n ∧ VM.SafeHaltsIn P m s' ∧
        PackStateRel P s' ⟨pc', hi', mem', bank'⟩ ∧
        BankHalts P ⟨pc', hi', mem', bank'⟩ ∧
        ∀ (hsh : VM.SafeHalts P s0) (hsh' : VM.SafeHalts P s'),
          VM.runSafeSlow P s0.pc s0.hi s0.mem s0.stk s0.retCount hsh =
          VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount hsh' := by
  have hsound := natDivModBankStep_sound hbn hs0_hi hs0_mem hpc hrc hfr hstk hpsr hliveArgs
    hc_hi hc_mem hc_bank hc_stk hbstep
  cases out with
  | done rs mem' =>
    intro hsh
    rw [← VM.runSafe_eq_slow (lo := ())]
    exact hsound.runSafe_done rfl hsh
  | next pc' hi' mem' bank' =>
    obtain ⟨s', hvmRel, hpsr'⟩ := hsound
    obtain ⟨m, hmn, hm⟩ := hvmRel.safeHaltsIn_pred hn rfl
    have hbh' : BankHalts P ⟨pc', hi', mem', bank'⟩ := by
      have hpsr0 := hpsr'
      unfold PackStateRel at hpsr0
      by_cases hdir : bank'.dirtyOk = true
      · simp only [hdir, ↓reduceIte] at hpsr0
        exact ⟨m, bankHaltsIn_of_safeHaltsIn_live hpsr0.1 hm hpsr0.2⟩
      · simp only [hdir] at hpsr0
        exact ⟨m, bankHaltsIn_of_safeHaltsIn_prefix P hm hpsr0⟩
    refine ⟨m, s', hmn, hm, hpsr', hbh', fun hsh hsh' => ?_⟩
    obtain ⟨hsh1, hrun⟩ := hvmRel.runSafe_next rfl hsh
    rw [← VM.runSafe_eq_slow (lo := ()), ← VM.runSafe_eq_slow (lo := ())]
    exact hrun.trans (runSafe_irrel hsh1 hsh')

end LeanQbe.T.FastInterp
