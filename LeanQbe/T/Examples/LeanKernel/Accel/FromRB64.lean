/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Base
public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.Cert
public import LeanQbe.T.FastInterp.RB64.E2ELemmas
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Lemmas
import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64CoreSim
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified Pre-`OptPasses` `RB64 -> Accel.FlatMod0` Bridge (`Examples/LeanKernel/Accel/FromRB64`)

Top-level forward-simulation and end-to-end soundness theorems connecting:
1. LeanQbe `Module` (`interpFn`) -> `QbeToRB64.compileModule` -> `RB64.Prog`
   (`QbeToRB64.compileModule_sound` / `compileModule_wf`).
2. `RB64.Prog` -> `lowerRB64` -> `Accel.FlatMod0` -> `encodeMod0` -> `InterpSpec.runSafeLqb0`
   (`lowerRB64_sound_bounded_fuel`, `lowerRB64_sound_acyclic_fuel`, and `2^e` corollaries
   `lowerRB64_sound_bounded`, `lowerRB64_sound_acyclic` via `runSafeLqb0_pow2_of_fuel`).
3. End-to-end `compileQbeToLqb0` -> `runSafeLqb0` -> `EvalFuelFree.evalFuelFree` and direct
   `FromRB64 -> CoreVM` composition (`lowerRB64_sfiWrap_encodable`, `lowerRB64_coreVm_compose`)
   with `#assert_std3`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.FromRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.Examples.LeanKernel.Accel

/-! ## 1. Bundled Function-Code, Call-Stack & Whole-State Relations -/

private def FnLoweredAt (P : RB64.Prog) (entryIdx : Nat) (m0 : FlatMod0)
    (srcIdx : Nat) (fn : RB64.FnInfo) (fn0 : FlatFn0) (pcOff : List Nat) : Prop :=
  P.fns[srcIdx]? = some fn ∧
  getFn? m0.fns (swapPerm entryIdx srcIdx) = some fn0 ∧
  lowerFn P (swapPerm entryIdx) fn = some fn0 ∧
  pcOff.length = fn.codeLen.toNat + 1 ∧
  ∀ k, k < fn.codeLen.toNat →
    ∃ ins chunk,
      P.code[fn.entry.toNat + k]? = some ins ∧
      lowerInstr P.fns (swapPerm entryIdx) (fun t => nthNat pcOff (t.toNat - fn.entry.toNat))
        fn.numSlots.toNat fn.retCount.toNat ins = some chunk ∧
      LqbSliceAt fn0.code (nthNat pcOff k) chunk ∧
      nthNat pcOff (k + 1) = nthNat pcOff k + chunk.length ∧
      nthNat pcOff k < fn0.code.length

private def FrameRel (P : RB64.Prog) (entryIdx : Nat) (m0 : FlatMod0) (calleeRet : Nat)
    (sf : AVM.SavedFrame) (fr : Frame) : Prop :=
  ∃ (srcIdx : Nat) (fn : RB64.FnInfo) (fn0 : FlatFn0) (pcOff : List Nat),
    FnLoweredAt P entryIdx m0 srcIdx fn fn0 pcOff ∧
    fr.fnIdx = swapPerm entryIdx srcIdx ∧
    sf.retCount = fn.retCount.toNat ∧
    fn.entry.toNat ≤ sf.pc ∧ sf.pc < fn.entry.toNat + fn.codeLen.toNat ∧
    fr.pc = nthNat pcOff (sf.pc - fn.entry.toNat) ∧
    RegsRel fn.numSlots.toNat sf.frame fr.regs ∧
    (calleeRet = 1 → fr.dstReg = sf.retBase.toNat ∧ sf.retBase.toNat < fn.numSlots.toNat) ∧
    (calleeRet = 0 → fr.dstReg = fn.numSlots.toNat)

private def StackRel (P : RB64.Prog) (entryIdx : Nat) (m0 : FlatMod0) :
    Nat → List AVM.SavedFrame → List Frame → Prop
  | calleeRet, [], [] => calleeRet = 1
  | calleeRet, sf :: sfs, fr :: frs =>
    FrameRel P entryIdx m0 calleeRet sf fr ∧ StackRel P entryIdx m0 sf.retCount sfs frs
  | _, _, _ => False

private def StateRel (P : RB64.Prog) (entryIdx maxDepth : Nat) (m0 : FlatMod0)
    (s : AVM.State) (st : ExecState) : Prop :=
  ∃ (srcIdx : Nat) (fn : RB64.FnInfo) (fn0 : FlatFn0) (pcOff : List Nat),
    FnLoweredAt P entryIdx m0 srcIdx fn fn0 pcOff ∧
    st.fnIdx = swapPerm entryIdx srcIdx ∧
    s.retCount = fn.retCount.toNat ∧
    fn.entry.toNat ≤ s.pc ∧ s.pc < fn.entry.toNat + fn.codeLen.toNat ∧
    st.pc = nthNat pcOff (s.pc - fn.entry.toNat) ∧
    RegsRel fn.numSlots.toNat s.frame st.regs ∧
    MemRel st.mem s.mem ∧
    StackRel P entryIdx m0 fn.retCount.toNat s.stk st.frames ∧
    s.stk.length + st.remDepth = maxDepth

/-! ## 2. Single-Step & Multi-Step Forward Simulation (`0` Split Bombs) -/

private def isNoCall4 (ci : CoreOp) : Prop :=
  match ci with
  | .bcall .. | .bret _ | .bcallt .. | .bcalli .. => False
  | _ => True

private theorem ite_pc_step {P : Prop} [Decidable P] {t p e l : Nat} (ht : e ≤ t ∧ t < e + l)
    {nt : Bool} (hnt : nt = false) :
    ((if P then t else p) = p ∧ nt = false) ∨
    (e ≤ (if P then t else p) ∧ (if P then t else p) < e + l) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact .inr ht
  · exact .inl ⟨by simp [h], hnt⟩

private theorem execCore_noncall_step {fns : Array RB64.FnInfo} {fn : RB64.FnInfo} {ci : CoreOp}
    {s : AVM.State} {ct : Array (Array UInt32)} {sp ro : UInt64}
    (hwf : ci.wf fns fn = true) (hno : isNoCall4 ci) :
    execCore fns ci s ct sp ro = .trap ∨
    ∃ s', execCore fns ci s ct sp ro = .next s' ∧ s'.stk = s.stk ∧
      ((s'.pc = s.pc + 1 ∧ ci.isTerminator = false) ∨
       (fn.entry.toNat ≤ s'.pc ∧ s'.pc < fn.entry.toNat + fn.codeLen.toNat)) := by
  cases ci with
  | bcall _ _ _ | bret _ | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ => exact False.elim hno
  | trap => exact .inl rfl
  | udivt _ _ b | uremt _ _ b =>
    dsimp only [execCore]
    cases (AVM.frameGet s.frame b == 0) <;>
      first | exact .inl rfl | exact .inr ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | sdivt _ _ _ _ =>
    dsimp only [execCore]
    cases evalSdiv _ _ _ _ <;> first | exact .inl rfl | exact .inr ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | sremt _ _ _ _ =>
    dsimp only [execCore]
    cases evalSrem _ _ _ _ <;> first | exact .inl rfl | exact .inr ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | lbu _ _ _ | lhu _ _ _ | lwu _ _ _ | ld _ _ _ =>
    dsimp only [execCore]
    cases AVM.memLoad s.mem _ _ _ _ <;>
      first | exact .inl rfl | exact .inr ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
    dsimp only [execCore]
    cases AVM.memStore s.mem _ _ _ <;>
      first | exact .inl rfl | exact .inr ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | jmp _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact .inr ⟨_, rfl, rfl, .inr ⟨hwf.1, hwf.2⟩⟩
  | beqz _ _ | bnez _ _ | beq _ _ _ | bne _ _ _ | bltu _ _ _ | bgeu _ _ _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact .inr ⟨_, rfl, rfl, ite_pc_step ⟨hwf.2.1, hwf.2.2⟩ rfl⟩
  | _ => exact .inr ⟨_, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

private theorem lowerStep_sim {P : RB64.Prog} {maxDepth : Nat}
    {m0 : FlatMod0} {entryIdx : Nat}
    (hwf : P.wf = true) (hclosed : P.closed = true) (heidx : entryIdx < P.fns.size)
    (hfn_all : ∀ k, k < P.fns.size →
      ∃ fn fn0, P.fns[swapPerm entryIdx k]? = some fn ∧ getFn? m0.fns k = some fn0 ∧
        lowerFn P (swapPerm entryIdx) fn = some fn0)
    {s : AVM.State} {st : ExecState} (hrel : StateRel P entryIdx maxDepth m0 s st) :
    match RB64.step P s with
    | .next s' =>
      s'.stk.length ≤ maxDepth →
      ∃ k st', k ≤ 9 ∧ LqbReachIn m0 k st st' ∧ StateRel P entryIdx maxDepth m0 s' st'
    | .done res m' =>
      ∃ rc k mem', k ≤ 9 ∧ res = [rc] ∧ MemRel mem' m' ∧
        ∀ f, 1 ≤ f → runSteps m0 (k + f) st = .ok (rc.toNat, mem')
    | .trap => True := by
  obtain ⟨srcIdx, fn, fn0, pcOff, hlowAt, hfnIdx, hrc, hlo, hhi, hstpc, hregs, hmem, hstk, hdep⟩ :=
    hrel
  have ⟨hfn, hgetFn0, hlowFn, hpolen, hcodeAt⟩ := hlowAt
  have hgetFn : getFn? m0.fns st.fnIdx = some fn0 := hfnIdx ▸ hgetFn0
  have hk_lt : s.pc - fn.entry.toNat < fn.codeLen.toNat := by omega
  obtain ⟨ins, chunk, hcodeIns, hlowIns, hslice, hnextOff, _⟩ :=
    hcodeAt (s.pc - fn.entry.toNat) hk_lt
  rw [Nat.add_sub_of_le hlo] at hcodeIns
  have hfnWf := progWf_fn hwf hfn
  obtain ⟨ins', hcodeIns', hinsWf⟩ := wfRange_get hfnWf.2.2.2 (s.pc - fn.entry.toNat) hk_lt
  rw [Nat.add_sub_of_le hlo, hcodeIns] at hcodeIns'; cases hcodeIns'
  have hfnSpec := lowerFn_spec hlowFn
  have htgt_lt : ∀ t : UInt32, fn.entry.toNat ≤ t.toNat →
      t.toNat < fn.entry.toNat + fn.codeLen.toNat →
      nthNat pcOff (t.toNat - fn.entry.toNat) < fn0.code.length := by
    intro t _ ht2
    obtain ⟨_, _, _, _, _, _, hlt⟩ := hcodeAt (t.toNat - fn.entry.toNat) (by omega)
    exact hlt
  have hcle9 := lowerInstr_length_le hlowIns
  rw [RB64.step_eq_execIns, hcodeIns]
  cases ins with
  | amode _ | fbr _ => cases hlowIns
  | opt oi =>
    unfold execIns; dsimp only
    cases hex : execOpt oi s with
    | trap => trivial
    | done _ _ => cases oi <;> cases hex
    | next s' =>
      intro _
      obtain ⟨lr', hreach, hregs', hpc', hmem', hstk', hrc'⟩ :=
        lowerPreOpt_sim hgetFn hfnSpec.2.2.2.2.1 hinsWf hlowIns (hstpc ▸ hslice) hregs hex
      have hhi' := progClosed_fallthrough hclosed hfn hlo hhi hcodeIns rfl
      refine ⟨chunk.length, { st with pc := st.pc + chunk.length, regs := lr' }, hcle9, hreach,
        srcIdx, fn, fn0, pcOff, hlowAt, hfnIdx, by omega, by omega, by omega, ?_, hregs',
        by rwa [hmem'], by rwa [hstk'], by dsimp only; rw [hstk']; exact hdep⟩
      rw [hpc', show s.pc + 1 - fn.entry.toNat = (s.pc - fn.entry.toNat) + 1 by omega,
        hnextOff, hstpc]
  | core ci =>
    have hci_split : (∃ fnIdx argBase retBase, ci = .bcall fnIdx argBase retBase) ∨
        (∃ resBase, ci = .bret resBase) ∨ isNoCall4 ci := by
      cases ci with
      | bcall a b c => exact .inl ⟨a, b, c, rfl⟩
      | bret r => exact .inr (.inl ⟨r, rfl⟩)
      | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ => cases hlowIns
      | _ => exact .inr (.inr trivial)
    rcases hci_split with ⟨fnIdx, argBase, retBase, rfl⟩ | ⟨resBase, rfl⟩ | hno4
    · dsimp only [RB64.Instr.wf, CoreOp.wf] at hinsWf
      unfold execIns; dsimp only [execCore]
      cases hcget : P.fns[fnIdx.toNat]? with
      | none => trivial
      | some callee =>
        rw [hcget] at hinsWf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hinsWf
        obtain ⟨hargFit, hretFit⟩ := hinsWf
        intro hdep'
        have hrem_pos : 1 ≤ st.remDepth := by simp at hdep'; omega
        have hfnIdx_lt : fnIdx.toNat < P.fns.size :=
          Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hcget; cases hcget
        obtain ⟨callee', callee0, hcget', hgetCallee0, hlowCallee⟩ :=
          hfn_all (swapPerm entryIdx fnIdx.toNat) (swapPerm_lt heidx hfnIdx_lt)
        rw [swapPerm_invol, hcget] at hcget'; cases hcget'
        have hcalleeSpec := lowerFn_spec hlowCallee
        have hcalleeWf := progWf_fn hwf hcget
        obtain ⟨cpcOff, hcpolen, hcpo0, _, hccodeAt⟩ := hcalleeSpec.2.2.2.2.2
        change (match P.fns[fnIdx.toNat]? with
          | none => none
          | some c =>
            if c.retCount.toNat == 1 then
              some [mkCall retBase.toNat argBase.toNat c.arity.toNat
                (swapPerm entryIdx fnIdx.toNat)]
            else if c.retCount.toNat == 0 then
              some [mkCall fn.numSlots.toNat argBase.toNat c.arity.toNat
                (swapPerm entryIdx fnIdx.toNat)]
            else none) = some chunk at hlowIns
        rw [hcget] at hlowIns; dsimp only at hlowIns
        have hhi' := progClosed_fallthrough hclosed hfn hlo hhi hcodeIns rfl
        have hdst_cases : ∃ dstReg,
            chunk = [mkCall dstReg argBase.toNat callee.arity.toNat
              (swapPerm entryIdx fnIdx.toNat)] ∧
            dstReg < fn0.numRegs ∧
            (callee.retCount.toNat = 1 →
              dstReg = retBase.toNat ∧ retBase.toNat < fn.numSlots.toNat) ∧
            (callee.retCount.toNat = 0 → dstReg = fn.numSlots.toNat) := by
          by_cases hc1 : (callee.retCount.toNat == 1) = true
          · simp only [hc1, ↓reduceIte, Option.some.injEq] at hlowIns; subst hlowIns
            have := beq_iff_eq.mp hc1
            exact ⟨retBase.toNat, rfl, by omega, fun _ => ⟨rfl, by omega⟩, fun _ => by omega⟩
          · by_cases hc0 : (callee.retCount.toNat == 0) = true
            · simp only [hc1, hc0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlowIns
              subst hlowIns; have := beq_iff_eq.mp hc0
              exact ⟨fn.numSlots.toNat, rfl, by omega, fun _ => by omega, fun _ => rfl⟩
            · simp only [hc1, hc0, Bool.false_eq_true, ↓reduceIte] at hlowIns; cases hlowIns
        obtain ⟨dstReg, rfl, hdstLt, hdst1, hdst0⟩ := hdst_cases
        have hi0 : getInstr? fn0.code st.pc =
            some (mkCall dstReg argBase.toNat callee.arity.toNat
              (swapPerm entryIdx fnIdx.toNat)) := by
          simpa using (hstpc ▸ hslice) 0 (by simp)
        have hstep : stepMod0 m0 st =
            .cont { fnIdx := swapPerm entryIdx fnIdx.toNat, pc := 0,
                    regs := sliceRegs st.regs argBase.toNat callee.arity.toNat ++
                      List.replicate (callee0.numRegs - callee0.numArgs) 0,
                    mem := st.mem,
                    frames := { fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := dstReg,
                                regs := st.regs } :: st.frames,
                    remDepth := st.remDepth - 1 } := by
          rw [step_single_instr hgetFn hi0]
          simp [stepInstr, mkCall, mkInstr0, show opKind opCall = .call from rfl,
            hgetCallee0, hcalleeSpec.2.2.2.1,
            Nat.ble_eq.mpr (by omega : dstReg + 1 ≤ fn0.numRegs),
            Nat.ble_eq.mpr (by omega : argBase.toNat + callee.arity.toNat ≤ fn0.numRegs),
            Nat.ble_eq.mpr hrem_pos]
        have hregs_callee : RegsRel callee.numSlots.toNat
            (AVM.initFrame callee.numSlots.toNat
              (AVM.readSlice s.frame argBase.toNat callee.arity.toNat))
            (sliceRegs st.regs argBase.toNat callee.arity.toNat ++
              List.replicate (callee0.numRegs - callee0.numArgs) 0) := by
          rw [sliceRegs_eq_readSlice hregs argBase.toNat callee.arity.toNat hargFit]
          have hreadLen :
              (AVM.readSlice s.frame argBase.toNat callee.arity.toNat).length =
                callee.arity.toNat := by
            clear hstep hi0 hcodeAt hccodeAt hstk hfn_all
            generalize argBase.toNat = b
            induction callee.arity.toNat generalizing b with
            | zero => rfl
            | succ _ ih => simp [AVM.readSlice, ih]
          simpa [hcalleeSpec.2.2.2.1, hreadLen] using
            regsRel_initFrame (nr := callee0.numRegs)
              (AVM.readSlice s.frame argBase.toNat callee.arity.toNat)
              hcalleeSpec.2.2.2.2.1 (by rw [hreadLen]; exact hcalleeWf.2.2.1)
        have hstk' : StackRel P entryIdx m0 callee.retCount.toNat
            (⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk)
            ({ fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := dstReg,
               regs := st.regs } :: st.frames) :=
          ⟨⟨srcIdx, fn, fn0, pcOff, hlowAt, hfnIdx, hrc, by dsimp only; omega, hhi',
            by rw [show s.pc + 1 - fn.entry.toNat = (s.pc - fn.entry.toNat) + 1 by omega,
                 hnextOff, List.length_singleton, hstpc],
            hregs, hdst1, hdst0⟩, by rwa [hrc]⟩
        exact ⟨1, _, by decide, LqbReachIn.single hstep, fnIdx.toNat, callee, callee0, cpcOff,
          ⟨hcget, hgetCallee0, hlowCallee, hcpolen, hccodeAt⟩, rfl, rfl, Nat.le_refl _,
          by dsimp only; omega, by simp [hcpo0], hregs_callee, hmem, hstk', by simp; omega⟩
    · dsimp only [RB64.Instr.wf, CoreOp.wf] at hinsWf
      simp only [decide_eq_true_eq] at hinsWf
      unfold execIns; dsimp only [execCore]
      change (if fn.retCount.toNat == 1 then some [mkRet resBase.toNat]
        else if fn.retCount.toNat == 0 then
          some [mkConstLo fn.numSlots.toNat 0, mkRet fn.numSlots.toNat]
        else none) = some chunk at hlowIns
      cases hstk_eq : s.stk with
      | nil =>
        cases hfr_eq : st.frames with
        | cons _ _ => rw [hstk_eq, hfr_eq] at hstk; exact False.elim hstk
        | nil =>
          rw [hstk_eq, hfr_eq] at hstk
          have hrc_eq : fn.retCount.toNat = 1 := hstk
          simp only [beq_iff_eq.mpr hrc_eq, ↓reduceIte, Option.some.injEq] at hlowIns; subst hlowIns
          have hi0 : getInstr? fn0.code st.pc = some (mkRet resBase.toNat) := by
            simpa using (hstpc ▸ hslice) 0 (by simp)
          have hstep : stepMod0 m0 st = .halt (AVM.frameGet s.frame resBase).toNat st.mem := by
            rw [step_single_instr hgetFn hi0]
            simp [stepInstr, mkRet, mkInstr0, show opKind opRet = .ret from rfl, hfr_eq,
              Nat.ble_eq.mpr (by omega : resBase.toNat + 1 ≤ fn0.numRegs),
              hregs.2.2 resBase.toNat (by omega), AVM.frameGet]
          refine ⟨AVM.frameGet s.frame resBase, 0, st.mem, by decide,
            by simp [hrc, hrc_eq, AVM.readSlice, AVM.frameGet], hmem, fun f hf => ?_⟩
          cases f with | zero => omega | succ _ => simp [runSteps, hstep]
      | cons sf sfs =>
        cases hfr_eq : st.frames with
        | nil => rw [hstk_eq, hfr_eq] at hstk; exact False.elim hstk
        | cons fr frs =>
          rw [hstk_eq, hfr_eq] at hstk
          obtain ⟨⟨cSrc, cFn, cFn0, cPcOff, hcLowAt, hcFnIdx, hcRc, hcLo, hcHi, hcPc, hcRegs,
            hcDst1, hcDst0⟩, hstkRest⟩ := hstk
          intro _
          by_cases hrc1 : (fn.retCount.toNat == 1) = true
          · simp only [hrc1, ↓reduceIte, Option.some.injEq] at hlowIns; subst hlowIns
            have hrc_eq := beq_iff_eq.mp hrc1
            obtain ⟨hdstEq, hdstLt⟩ := hcDst1 hrc_eq
            have hi0 : getInstr? fn0.code st.pc = some (mkRet resBase.toNat) := by
              simpa using (hstpc ▸ hslice) 0 (by simp)
            have hstep : stepMod0 m0 st =
                .cont { fnIdx := fr.fnIdx, pc := fr.pc,
                        regs := setNat fr.regs fr.dstReg (AVM.frameGet s.frame resBase).toNat,
                        mem := st.mem, frames := frs, remDepth := st.remDepth + 1 } := by
              rw [step_single_instr hgetFn hi0]
              simp [stepInstr, mkRet, mkInstr0, show opKind opRet = .ret from rfl, hfr_eq,
                Nat.ble_eq.mpr (by omega : resBase.toNat + 1 ≤ fn0.numRegs),
                hregs.2.2 resBase.toNat (by omega), AVM.frameGet]
            have hregs' : RegsRel cFn.numSlots.toNat
                (AVM.writeSlice sf.frame sf.retBase.toNat
                  (AVM.readSlice s.frame resBase.toNat s.retCount))
                (setNat fr.regs fr.dstReg (AVM.frameGet s.frame resBase).toNat) := by
              rw [hrc, hrc_eq, hdstEq]
              simpa [AVM.readSlice, AVM.writeSlice, AVM.frameGet, AVM.frameSet] using
                regsRel_set_slot hcRegs hdstLt (AVM.frameGet s.frame resBase)
            exact ⟨1, _, by decide, LqbReachIn.single hstep, cSrc, cFn, cFn0, cPcOff, hcLowAt,
              hcFnIdx, hcRc, hcLo, hcHi, hcPc, hregs', hmem, hcRc ▸ hstkRest,
              by dsimp only; simp [hstk_eq] at hdep; omega⟩
          · by_cases hrc0 : (fn.retCount.toNat == 0) = true
            · simp only [hrc1, hrc0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlowIns
              subst hlowIns
              have hrc_eq := beq_iff_eq.mp hrc0
              have hdstEq := hcDst0 hrc_eq
              have hi0 : getInstr? fn0.code st.pc = some (mkConstLo fn.numSlots.toNat 0) := by
                simpa using (hstpc ▸ hslice) 0 (by simp)
              have hi1 : getInstr? fn0.code (st.pc + 1) = some (mkRet fn.numSlots.toNat) := by
                simpa using (hstpc ▸ hslice) 1 (by simp)
              have s0 : LqbReachIn m0 1 st
                  { st with pc := st.pc + 1, regs := setNat st.regs fn.numSlots.toNat 0 } := by
                simpa [u32Mod] using reach_constLo hgetFn hi0 (by omega)
              have hstep : stepMod0 m0
                  { st with pc := st.pc + 1, regs := setNat st.regs fn.numSlots.toNat 0 } =
                  .cont { fnIdx := fr.fnIdx, pc := fr.pc,
                          regs := setNat fr.regs fr.dstReg 0,
                          mem := st.mem, frames := frs, remDepth := st.remDepth + 1 } := by
                rw [step_single_instr
                  (st := { st with pc := st.pc + 1, regs := setNat st.regs fn.numSlots.toNat 0 })
                  hgetFn hi1]
                simp [stepInstr, mkRet, mkInstr0, show opKind opRet = .ret from rfl, hfr_eq,
                  Nat.ble_eq.mpr (by omega : fn.numSlots.toNat + 1 ≤ fn0.numRegs),
                  nthNat_setNat_eq st.regs fn.numSlots.toNat 0 (by rw [hregs.2.1]; omega)]
              have hregs' : RegsRel cFn.numSlots.toNat
                  (AVM.writeSlice sf.frame sf.retBase.toNat
                    (AVM.readSlice s.frame resBase.toNat s.retCount))
                  (setNat fr.regs fr.dstReg 0) := by
                rw [hrc, hrc_eq, hdstEq]
                simpa [AVM.readSlice, AVM.writeSlice] using
                  regsRel_set_scratch hcRegs (Nat.le_refl _) (v := 0)
              exact ⟨2, _, by decide, s0.trans (LqbReachIn.single hstep), cSrc, cFn, cFn0, cPcOff,
                hcLowAt, hcFnIdx, hcRc, hcLo, hcHi, hcPc, hregs', hmem, hcRc ▸ hstkRest,
                by dsimp only; simp [hstk_eq] at hdep; omega⟩
            · simp only [hrc1, hrc0, Bool.false_eq_true, ↓reduceIte] at hlowIns; cases hlowIns
    · unfold execIns; dsimp only
      have hcstep := execCore_noncall_step (s := s) (ct := P.callTables)
        (sp := P.evalSp s.pc (s.stk.map (·.pc))) (ro := P.roBase) hinsWf hno4
      cases hex : execCore P.fns ci s P.callTables
          (P.evalSp s.pc (s.stk.map (·.pc))) P.roBase with
      | trap => trivial
      | done _ _ =>
        rcases hcstep with htr | ⟨_, hnx, _⟩ <;> rw [hex] at * <;> first | cases htr | cases hnx
      | next s' =>
        intro _
        obtain ⟨lr', mem', pc', hreach, hregs', hmem', hstk', hrc', hpcCase⟩ :=
          lowerCoreOp_noncall_sim hgetFn hfnSpec.2.2.2.2.1 hinsWf hlowIns (hstpc ▸ hslice)
            htgt_lt hregs hmem (by cases ci <;> first | trivial | exact hno4) hex
        rcases hpcCase with ⟨hpc1, hpc1', hnt⟩ | ⟨hlo', hhi', hpc'⟩
        · have hhi' := progClosed_fallthrough hclosed hfn hlo hhi hcodeIns hnt
          refine ⟨chunk.length, { st with pc := pc', regs := lr', mem := mem' }, hcle9, hreach,
            srcIdx, fn, fn0, pcOff, hlowAt, hfnIdx, by omega, by omega, by omega, ?_, hregs', hmem',
            by rwa [hstk'], by dsimp only; rw [hstk']; exact hdep⟩
          dsimp only
          rw [hpc1', hpc1, show s.pc + 1 - fn.entry.toNat = (s.pc - fn.entry.toNat) + 1 by omega,
            hnextOff, hstpc]
        · exact ⟨chunk.length, { st with pc := pc', regs := lr', mem := mem' }, hcle9, hreach,
            srcIdx, fn, fn0, pcOff, hlowAt, hfnIdx, by omega, hlo', hhi', hpc', hregs', hmem',
            by rwa [hstk'], by dsimp only; rw [hstk']; exact hdep⟩

private theorem lowerRun_sim {P : RB64.Prog} {maxDepth : Nat}
    {m0 : FlatMod0} {entryIdx : Nat}
    (hwf : P.wf = true) (hclosed : P.closed = true) (heidx : entryIdx < P.fns.size)
    (hfn_all : ∀ k, k < P.fns.size →
      ∃ fn fn0, P.fns[swapPerm entryIdx k]? = some fn ∧ getFn? m0.fns k = some fn0 ∧
        lowerFn P (swapPerm entryIdx) fn = some fn0) :
    ∀ steps {s : AVM.State} {st : ExecState} {res : List UInt64} {m' : Mem 64},
      StateRel P entryIdx maxDepth m0 s st →
      RB64DepthBound P maxDepth steps s →
      RB64.run P steps s = .done res m' →
      ∃ rc k mem', k ≤ 9 * steps ∧ res = [rc] ∧ MemRel mem' m' ∧
        ∀ f, 1 ≤ f → runSteps m0 (k + f) st = .ok (rc.toNat, mem') := by
  intro steps; induction steps with
  | zero => intro _ _ _ _ _ _ hrun; simp [RB64.run] at hrun
  | succ n ih =>
    intro s st res m' hrel hdb hrun
    unfold RB64.run at hrun; unfold RB64DepthBound at hdb
    have hstep := lowerStep_sim hwf hclosed heidx hfn_all hrel
    cases hst : RB64.step P s with
    | trap => rw [hst] at hrun; cases hrun
    | done _ _ =>
      rw [hst] at hrun hstep; cases hrun
      obtain ⟨rc, k, mem', hk, hres, hmem', hrun'⟩ := hstep
      exact ⟨rc, k, mem', by omega, hres, hmem', hrun'⟩
    | next s' =>
      rw [hst] at hrun hdb hstep
      have hdep' : s'.stk.length ≤ maxDepth := by
        cases n with | zero => exact hdb.2 | succ _ => exact hdb.2.1
      obtain ⟨k1, st', hk1, hreach, hrel'⟩ := hstep hdep'
      obtain ⟨rc, k2, mem', hk2, hres, hmem', hrun'⟩ := ih hrel' hdb.2 hrun
      exact ⟨rc, k1 + k2, mem', by omega, hres, hmem', fun f hf => by
        rw [Nat.add_assoc, hreach.runSteps_eq]; exact hrun' f hf⟩

/-! ## 3. Initial State & Static Acyclic Call-Depth Bound Soundness -/

private theorem decodeBytesNatAux_length (n k : Nat) : (decodeBytesNatAux n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ _ ih => simp [decodeBytesNatAux, ih]

private theorem initArena_memRel {inBuf inLen outLen scrLen : Nat}
    (hlen : inLen + outLen + scrLen ≤ maxArenaLen) :
    MemRel (decodeBytesNatAux inBuf inLen ++ List.replicate (outLen + scrLen) 0)
      (initArenaMem inBuf inLen outLen scrLen) := by
  let inB := decodeBytesNatAux inBuf inLen
  let mem0 := inB ++ List.replicate (outLen + scrLen) 0
  let bs := inB.map UInt8.ofNat ++ List.replicate (outLen + scrLen) (0 : UInt8)
  have hinLen : inB.length = inLen := decodeBytesNatAux_length inBuf inLen
  have hbsLen : bs.length = inLen + outLen + scrLen := by simp [bs, hinLen]; omega
  refine ⟨by change mem0.length ≤ maxArenaLen; simp [mem0, hinLen]; omega, fun p b hget => ?_⟩
  have hget' : (bs.At 0#64)[p]? = some b := by
    simpa [initArenaMem, bs, inB, Std.ExtHashMap.get?_eq_getElem?] using hget
  rw [get?_At bs 0#64 p (by unfold maxArenaLen at hlen; omega),
    show (p - 0#64).toNat = p.toNat by simp] at hget'
  have hplt : p.toNat < bs.length :=
    Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at hget'; cases hget'
  refine ⟨by change p.toNat < mem0.length; simp [mem0, hinLen]; omega, ?_⟩
  by_cases hpi : p.toNat < inLen
  · rw [List.getElem?_append_left (by simp [hinLen]; omega), List.getElem?_map,
      List.getElem?_eq_getElem (by omega : p.toNat < inB.length)] at hget'
    simp only [Option.map_some, Option.some.injEq] at hget'; subst hget'
    rw [nthNat_append_left _ _ _ (by change p.toNat < inB.length; omega), nthNat_eq_getD,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p.toNat < inB.length),
      Option.getD_some, UInt8.toNat_ofNat']
  · rw [List.getElem?_append_right (by simp [hinLen]; omega)] at hget'
    simp only [List.length_map, hinLen, List.getElem?_replicate,
      show p.toNat - inLen < outLen + scrLen by omega, ↓reduceIte, Option.some.injEq] at hget'
    subst hget'
    rw [nthNat_append_right _ _ _ (by change inB.length ≤ p.toNat; omega), nthNat_replicate_zero]
    rfl

private theorem initState_rel {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} {inBuf inLen scrLen : Nat}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen) :
    ∃ entryIdx st0,
      P.wf = true ∧ P.closed = true ∧
      P.findFn entry = some entryIdx ∧ entryIdx < P.fns.size ∧
      m0.outLen = outLen ∧ m0.maxDepth = maxDepth ∧
      (∀ k, k < P.fns.size →
        ∃ fn fn0, P.fns[swapPerm entryIdx k]? = some fn ∧ getFn? m0.fns k = some fn0 ∧
          lowerFn P (swapPerm entryIdx) fn = some fn0) ∧
      initState m0 inBuf scrLen = some (st0, inLen) ∧
      StateRel P entryIdx maxDepth m0
        (RB64.init P entry (abiArgs6 inLen outLen scrLen)
          (initArenaMem inBuf inLen outLen scrLen)) st0 := by
  obtain ⟨ei, efn, fns, hwf, hclosed, hfind, hefn, har1, har2, hlf, rfl, hhok, _⟩ :=
    lowerRB64_inv hlow
  have hei_lt : ei < P.fns.size :=
    Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hefn; cases hefn
  have hfnAll' : ∀ k, k < P.fns.size →
      ∃ fn fn0, P.fns[swapPerm ei k]? = some fn ∧ getFn? fns k = some fn0 ∧
        lowerFn P (swapPerm ei) fn = some fn0 :=
    fun k hk => by simpa using (lowerFnsAux_spec hlf).2 k hk
  obtain ⟨efn', efn0, hefn', hget0, hlow0⟩ := hfnAll' 0 (by omega)
  rw [show swapPerm ei 0 = ei by simp [swapPerm], hefn] at hefn'; cases hefn'
  obtain ⟨rest, hfcons⟩ : ∃ rest, fns = efn0 :: rest := by
    cases fns with | nil => cases hget0 | cons f0 rest => cases hget0; exact ⟨rest, rfl⟩
  have hinit : initState { outLen, maxDepth, fns } inBuf scrLen =
      some ({ fnIdx := 0, pc := 0,
              regs := [0, inLen, inLen, outLen, inLen + outLen, scrLen] ++
                List.replicate (efn0.numRegs - abiNumArgs) 0,
              mem := decodeBytesNatAux inBuf inLen ++ List.replicate (outLen + scrLen) 0,
              frames := [], remDepth := maxDepth }, inLen) := by
    unfold initState; rw [hhok]; dsimp only
    simp [hfcons, hsz, Nat.ble_eq.mpr hin, Nat.ble_eq.mpr harena]
  have hefnSpec := lowerFn_spec hlow0
  have hefnWf := progWf_fn hwf hefn
  obtain ⟨pcOff, hpolen, hpo0, _, hcodeAt⟩ := hefnSpec.2.2.2.2.2
  have hu64lt : ∀ x, x ≤ maxArenaLen → (UInt64.ofNat x).toNat = x := fun x hx => by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold maxArenaLen at hx; omega)
  have hmapArgs : (abiArgs6 inLen outLen scrLen).map UInt64.toNat =
      [0, inLen, inLen, outLen, inLen + outLen, scrLen] := by
    simp [abiArgs6, -UInt64.ofNat_add, hu64lt inLen (by omega), hu64lt outLen (by omega),
      hu64lt scrLen (by omega), hu64lt (inLen + outLen) (by omega)]
  have hregs0 : RegsRel efn.numSlots.toNat
      (AVM.initFrame efn.numSlots.toNat (abiArgs6 inLen outLen scrLen))
      ([0, inLen, inLen, outLen, inLen + outLen, scrLen] ++
        List.replicate (efn0.numRegs - abiNumArgs) 0) := by
    have hslot := hefnSpec.2.2.1; unfold abiNumArgs at har1
    have hlenArgs : (abiArgs6 inLen outLen scrLen).length = abiNumArgs := rfl
    have hr := regsRel_initFrame (nr := efn0.numRegs) (abiArgs6 inLen outLen scrLen)
      hefnSpec.2.2.2.2.1 (by rw [hlenArgs]; unfold abiNumArgs; omega)
    rwa [hmapArgs, hlenArgs] at hr
  refine ⟨ei, _, hwf, hclosed, hfind, hei_lt, rfl, rfl, hfnAll', hinit, ?_⟩
  have hsp_ei : swapPerm ei ei = 0 := by unfold swapPerm; split <;> simp_all
  unfold RB64.init; rw [hfind]; dsimp only; rw [hefn]
  exact ⟨ei, efn, efn0, pcOff, ⟨hefn, by simpa [hsp_ei] using hget0, hlow0, hpolen, hcodeAt⟩,
    hsp_ei.symm, rfl, Nat.le_refl _, by dsimp only; omega, by simp [hpo0], hregs0,
    initArena_memRel harena, har2, by simp⟩

private theorem fnCallDepthOkAux_spec {code : Array RB64.Instr} {depths : Array Nat}
    {myDepth : Nat} :
    ∀ rem idx k,
      fnCallDepthOkAux code depths myDepth idx rem = true →
      k < rem →
      ∀ ci, code[idx + k]? = some (.core ci) →
        (∀ callee a r, ci = .bcall callee a r →
          ∃ cd, depths[callee.toNat]? = some cd ∧ cd < myDepth) ∧
        (match ci with | .bcallt .. | .bcalli .. => False | _ => True) := by
  intro rem; induction rem with
  | zero => intro _ _ _ hk; omega
  | succ m ih =>
    intro idx k hok hk ci hget
    unfold fnCallDepthOkAux at hok
    cases hc : code[idx]? with
    | none => rw [hc] at hok; cases hok
    | some ins =>
      rw [hc] at hok
      cases k with
      | zero =>
        simp only [Nat.add_zero, hc, Option.some.injEq] at hget; subst hget
        refine ⟨fun callee a r hci => ?_, by cases ci <;> first | trivial | cases hok⟩
        subst hci; dsimp only at hok
        cases hcd : depths[callee.toNat]? with
        | none => rw [hcd] at hok; cases hok
        | some cd =>
          rw [hcd] at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact ⟨cd, rfl, hok.1⟩
      | succ k' =>
        have hrest : fnCallDepthOkAux code depths myDepth (idx + 1) m = true := by
          cases ins with
          | core ci0 =>
            cases ci0 with
            | bcall c _ _ =>
              dsimp only at hok
              cases hcd : depths[c.toNat]? with
              | none => rw [hcd] at hok; cases hok
              | some cd => rw [hcd] at hok; exact (Bool.and_eq_true _ _).mp hok |>.2
            | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ => cases hok
            | _ => exact hok
          | opt _ | amode _ | fbr _ => exact hok
        exact ih (idx + 1) k' hrest (by omega) ci
          (by rw [show idx + 1 + k' = idx + (k' + 1) by omega]; exact hget)

private def DepthInv (P : RB64.Prog) (depths : Array Nat) (maxDepth : Nat)
    (s : AVM.State) : Prop :=
  ∃ (fi : Nat) (fn : RB64.FnInfo) (d : Nat),
    P.fns[fi]? = some fn ∧ depths[fi]? = some d ∧
    fn.entry.toNat ≤ s.pc ∧ s.pc < fn.entry.toNat + fn.codeLen.toNat ∧
    s.stk.length + d ≤ maxDepth ∧
    (∀ (k : Nat) (sf : AVM.SavedFrame), s.stk[k]? = some sf →
      ∃ (ci : Nat) (cfn : RB64.FnInfo) (cd : Nat),
        P.fns[ci]? = some cfn ∧ depths[ci]? = some cd ∧
        cfn.entry.toNat ≤ sf.pc ∧ sf.pc < cfn.entry.toNat + cfn.codeLen.toNat ∧
        (s.stk.length - (k + 1)) + cd ≤ maxDepth)

private theorem depthInv_step {P : RB64.Prog} {entryIdx maxDepth : Nat} {depths : Array Nat}
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (hcok : callDepthOk P entryIdx maxDepth depths = true)
    {s s' : AVM.State} (hinv : DepthInv P depths maxDepth s)
    (hstep : RB64.step P s = .next s') :
    DepthInv P depths maxDepth s' := by
  unfold callDepthOk at hcok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcok
  obtain ⟨_, hall⟩ := hcok
  obtain ⟨fi, fn, d, hfn, hd, hlo, hhi, hsum, hstkInv⟩ := hinv
  have hfi_lt : fi < P.fns.size :=
    Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hfn; cases hfn
  have hfnOk := hall fi hfi_lt; rw [hfn, hd] at hfnOk
  have hfnWf := progWf_fn hwf hfn
  obtain ⟨ins, hcode, hinsWf⟩ := wfRange_get hfnWf.2.2.2 (s.pc - fn.entry.toNat) (by omega)
  rw [Nat.add_sub_of_le hlo] at hcode
  rw [RB64.step_eq_execIns, hcode] at hstep
  dsimp only [execIns] at hstep
  have hfall : ∀ s1 : AVM.State, s1.pc = s.pc + 1 → s1.stk = s.stk →
      ins.isTerminator = false → DepthInv P depths maxDepth s1 := fun s1 hpc1 hstk1 hnt =>
    ⟨fi, fn, d, hfn, hd, by omega,
      by rw [hpc1]; exact progClosed_fallthrough hclosed hfn hlo hhi hcode hnt,
      by rw [hstk1]; exact hsum, by simpa [hstk1] using hstkInv⟩
  cases ins with
  | opt oi =>
    have hoi : ∃ s1, execOpt oi s = .next s1 ∧ s1.pc = s.pc + 1 ∧ s1.stk = s.stk := by
      cases oi <;> exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨s1, hs1, hpc1, hstk1⟩ := hoi
    dsimp only at hstep; rw [hs1] at hstep; injection hstep with hstep; subst hstep
    exact hfall _ hpc1 hstk1 rfl
  | amode ai =>
    have hai : execAmode ai s = .trap ∨
        ∃ s1, execAmode ai s = .next s1 ∧ s1.pc = s.pc + 1 ∧ s1.stk = s.stk := by
      cases ai with
      | ld1x _ _ _ _ | ld4x _ _ _ _ | ld8x _ _ _ _ =>
        dsimp only [execAmode]
        cases AVM.memLoad s.mem _ _ _ _ <;> first | exact .inl rfl | exact .inr ⟨_, rfl, rfl, rfl⟩
      | st1x _ _ _ _ | st4x _ _ _ _ | st8x _ _ _ _ =>
        dsimp only [execAmode]
        cases AVM.memStore s.mem _ _ _ <;> first | exact .inl rfl | exact .inr ⟨_, rfl, rfl, rfl⟩
    dsimp only at hstep
    rcases hai with htr | ⟨s1, hs1, hpc1, hstk1⟩
    · rw [htr] at hstep; cases hstep
    · rw [hs1] at hstep; injection hstep with hstep; subst hstep; exact hfall _ hpc1 hstk1 rfl
  | fbr fi' =>
    have hfi : execFbr fi' s = .trap ∨
        ∃ s1, execFbr fi' s = .next s1 ∧ s1.stk = s.stk ∧
          ((s1.pc = s.pc + 1 ∧ (Instr.fbr fi').isTerminator = false) ∨
           (fn.entry.toNat ≤ s1.pc ∧ s1.pc < fn.entry.toNat + fn.codeLen.toNat)) := by
      dsimp only [RB64.Instr.wf] at hinsWf
      cases fi' with
      | jvgt _ _ _ | jvge _ _ _ =>
        dsimp only [FbrOp.wf] at hinsWf
        simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
        dsimp only [execFbr]
        cases AVM.memLoad s.mem _ _ _ _ <;> first
          | exact .inl rfl
          | exact .inr ⟨_, rfl, rfl, ite_pc_step ⟨hinsWf.2.1, hinsWf.2.2⟩ rfl⟩
      | jeqi _ _ _ | jnei _ _ _ | jtst _ _ _ | jntst _ _ _
      | jsgt8 _ _ | jslt8 _ _ | incjlt _ _ _ =>
        dsimp only [FbrOp.wf] at hinsWf
        simp only [FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
        exact .inr ⟨_, rfl, rfl, ite_pc_step ⟨hinsWf.2.1, hinsWf.2.2⟩ rfl⟩
    dsimp only at hstep
    rcases hfi with htr | ⟨s1, hs1, hstk1, hpcCase⟩
    · rw [htr] at hstep; cases hstep
    · rw [hs1] at hstep; injection hstep with hstep; subst hstep
      rcases hpcCase with ⟨hpc1, hnt⟩ | ⟨hlo', hhi'⟩
      · exact hfall s1 hpc1 hstk1 hnt
      · exact ⟨fi, fn, d, hfn, hd, hlo', hhi', by rw [hstk1]; exact hsum,
          by simpa [hstk1] using hstkInv⟩
  | core ci =>
    obtain ⟨hbcallSpec, hnoind⟩ :=
      fnCallDepthOkAux_spec fn.codeLen.toNat fn.entry.toNat (s.pc - fn.entry.toNat)
        hfnOk (by omega) ci (by rw [Nat.add_sub_of_le hlo]; exact hcode)
    have hci_split : (∃ callee argBase retBase, ci = .bcall callee argBase retBase) ∨
        (∃ resBase, ci = .bret resBase) ∨ isNoCall4 ci := by
      cases ci with
      | bcall a b c => exact .inl ⟨a, b, c, rfl⟩
      | bret r => exact .inr (.inl ⟨r, rfl⟩)
      | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ => exact False.elim hnoind
      | _ => exact .inr (.inr trivial)
    rcases hci_split with ⟨callee, argBase, retBase, rfl⟩ | ⟨resBase, rfl⟩ | hno4
    · dsimp only [execCore] at hstep
      cases hcget : P.fns[callee.toNat]? with
      | none => rw [hcget] at hstep; cases hstep
      | some cfn =>
        rw [hcget] at hstep; injection hstep with hstep; subst hstep
        obtain ⟨cd, hcd, hlt⟩ := hbcallSpec callee argBase retBase rfl
        obtain ⟨hcfnPos, _⟩ := progWf_fn hwf hcget
        have hhi' := progClosed_fallthrough hclosed hfn hlo hhi hcode rfl
        refine ⟨callee.toNat, cfn, cd, hcget, hcd, Nat.le_refl _, by dsimp only; omega,
          by dsimp only; simp; omega, fun k sf hk => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
          exact ⟨fi, fn, d, hfn, hd, by dsimp only; omega, hhi', by simp [hsum]⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          obtain ⟨ci', fn', cd', h1, h2, h3, h4, h5⟩ := hstkInv k' sf hk
          exact ⟨ci', fn', cd', h1, h2, h3, h4, by simp at h5 ⊢; omega⟩
    · dsimp only [execCore] at hstep
      cases hstkeq : s.stk with
      | nil => rw [hstkeq] at hstep; cases hstep
      | cons sf sfs =>
        rw [hstkeq] at hstep; injection hstep with hstep; subst hstep
        obtain ⟨ci', cfn, cd, h1, h2, h3, h4, h5⟩ := hstkInv 0 sf (by simp [hstkeq])
        refine ⟨ci', cfn, cd, h1, h2, h3, h4, by simpa [hstkeq] using h5, fun k sf' hk => ?_⟩
        obtain ⟨ci'', cfn', cd', h1', h2', h3', h4', h5'⟩ :=
          hstkInv (k + 1) sf' (by simp [hstkeq, hk])
        exact ⟨ci'', cfn', cd', h1', h2', h3', h4', by simp [hstkeq] at h5' ⊢; omega⟩
    · rcases execCore_noncall_step (s := s) (ct := P.callTables)
          (sp := P.evalSp s.pc (s.stk.map (·.pc))) (ro := P.roBase) hinsWf hno4 with
        htr | ⟨s1, hs1, hstk', hpc'⟩
      · dsimp only at hstep; rw [htr] at hstep; cases hstep
      · dsimp only at hstep; rw [hs1] at hstep; injection hstep with hstep; subst hstep
        rcases hpc' with ⟨hpc1, hnt⟩ | ⟨hlo', hhi'⟩
        · exact hfall s1 hpc1 hstk' hnt
        · exact ⟨fi, fn, d, hfn, hd, hlo', hhi', by rw [hstk']; exact hsum,
            by simpa [hstk'] using hstkInv⟩

public theorem callDepthOk_implies_bounded {P : RB64.Prog} {entry : String}
    {entryIdx maxDepth : Nat} {depths : Array Nat} {args : List UInt64} {m : Mem 64}
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true) :
    ∀ steps, RB64DepthBound P maxDepth steps (RB64.init P entry args m) := by
  have hinv_all : ∀ steps s, DepthInv P depths maxDepth s → RB64DepthBound P maxDepth steps s := by
    intro steps; induction steps with
    | zero => intro s ⟨_, _, _, _, _, _, _, hsum, _⟩; unfold RB64DepthBound; omega
    | succ _ ih =>
      intro s hinv
      refine ⟨by rcases hinv with ⟨_, _, _, _, _, _, _, hsum, _⟩; omega, ?_⟩
      cases hst : RB64.step P s with
      | done _ _ | trap => trivial
      | next s' => exact ih s' (depthInv_step hwf hclosed hcok hinv hst)
  intro steps; apply hinv_all steps
  have hcok' := hcok; unfold callDepthOk at hcok'
  simp only [Bool.and_eq_true, beq_iff_eq] at hcok'
  obtain ⟨⟨hdsz, hde⟩, _⟩ := hcok'
  cases hd0 : depths[entryIdx]? with
  | none => rw [hd0] at hde; cases hde
  | some d0 =>
    rw [hd0] at hde
    have hdle : d0 ≤ maxDepth := of_decide_eq_true hde
    have hei_lt : entryIdx < P.fns.size := by
      have : entryIdx < depths.size :=
        Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hd0; cases hd0
      omega
    cases hfn : P.fns[entryIdx]? with
    | none => rw [Array.getElem?_eq_none_iff] at hfn; omega
    | some efn =>
      obtain ⟨hefnPos, _⟩ := progWf_fn hwf hfn
      unfold RB64.init; rw [hfind]; dsimp only; rw [hfn]; dsimp only
      exact ⟨entryIdx, efn, d0, hfn, hd0, Nat.le_refl _, by dsimp only; omega,
        by dsimp only; simp; omega, fun _ _ hk => by cases hk⟩

/-! ## 4. Top-Level Soundness, `2^e` Corollaries & `CoreVM` Composition (`#assert_std3`) -/

private theorem exists_pow2_ge (n : Nat) : ∃ e, n < 2 ^ e := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ _ ih => obtain ⟨e, he⟩ := ih; exact ⟨e + 1, by rw [Nat.pow_succ]; omega⟩

public section

/-- Monotone lifting from any linear fuel `fuel` to a power-of-2 fuel `2 ^ e` simultaneously for
`runSafeMod0` and `runSafeLqb0`. -/
theorem runSafeLqb0_pow2_of_fuel {m0 : FlatMod0} {inBuf scrLen fuel : Nat} {out : Nat × Nat}
    (hmod : runSafeMod0 m0 inBuf scrLen fuel = .ok out)
    (hlqb : runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel = .ok out) :
    ∃ e, runSafeMod0 m0 inBuf scrLen (2 ^ e) = .ok out ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) = .ok out := by
  obtain ⟨e, he⟩ := exists_pow2_ge fuel
  have hle : fuel ≤ 2 ^ e := Nat.le_of_lt he
  have hm := runSafeMod0_mono m0 inBuf scrLen hle
  have hl := runSafeLqb0_mono (encodeMod0 m0) inBuf scrLen hle
  rw [hmod] at hm; rw [hlqb] at hl
  exact ⟨e, hm.eq_ok, hl.eq_ok⟩

/-- Any memory satisfying `MemRel mem' m'` preserves every output byte written into `m'` at
`[inLen .. inLen + outLen)`. -/
theorem memRel_outBytes_eq {mem' : List Nat} {m' : Mem 64} {inLen outLen : Nat}
    {outBytes : List UInt8}
    (hmem : MemRel mem' m') (hlen : outBytes.length = outLen)
    (hin : inLen + outLen ≤ mem'.length)
    (hget : ∀ i, i < outLen → m'.get? (BitVec.ofNat 64 (inLen + i)) = outBytes[i]?) :
    encodeBytesNat ((mem'.drop inLen).take outLen) =
      encodeBytesNat (outBytes.map UInt8.toNat) := by
  have hlen1 : ((mem'.drop inLen).take outLen).length = outLen := by
    rw [List.length_take, List.length_drop]; omega
  have hle_eq : ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ i, i < xs.length → nthNat xs i % 256 = nthNat ys i % 256) →
      littleEndianNat xs = littleEndianNat ys := by
    intro xs; induction xs with
    | nil => intro ys hl _; cases ys; rfl; simp at hl
    | cons _ xs ih =>
      intro ys hl hpt
      cases ys with
      | nil => simp at hl
      | cons _ ys =>
        simp only [littleEndianNat]
        have h0 : _ = _ := hpt 0 (by simp)
        simp only [nthNat] at h0
        rw [h0, ih ys (by simp at hl; omega) (fun i hi => by
          simpa [nthNat] using hpt (i + 1) (by simp; omega))]
  unfold encodeBytesNat
  rw [hlen1, List.length_map, hlen]
  congr 1
  apply hle_eq _ _ (by rw [hlen1, List.length_map, hlen])
  intro i hi; rw [hlen1] at hi
  have hgi := hget i hi
  rw [List.getElem?_eq_getElem (by omega : i < outBytes.length)] at hgi
  obtain ⟨_, hbyte⟩ := hmem.2 (BitVec.ofNat 64 (inLen + i)) outBytes[i] hgi
  have hlt64 : inLen + i < 2 ^ 64 := by
    have := hmem.1; unfold maxArenaLen at this
    have : 268435456 < 2 ^ 64 := by decide
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hbyte
  have hnthL : nthNat ((mem'.drop inLen).take outLen) i = nthNat mem' (inLen + i) := by
    rw [nthNat_eq_getD, nthNat_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi, List.getElem?_drop]
  have hnthR : nthNat (outBytes.map UInt8.toNat) i = outBytes[i].toNat := by
    rw [nthNat_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < outBytes.length), Option.map_some, Option.getD_some]
  rw [hnthL, hnthR, hbyte]
  exact (Nat.mod_eq_of_lt outBytes[i].toBitVec.isLt).symm

/-- **Linear-Fuel Depth-Bounded `RB64 -> LQB0` Forward Soundness** (`fuel' ≤ 9 * steps + 1`). -/
theorem lowerRB64_sound_bounded_fuel {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hdb : RB64DepthBound P maxDepth steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen) (initArenaMem inBuf inLen outLen scrLen)))
    (hrun : RB64.run P steps (RB64.init P entry (abiArgs6 inLen outLen scrLen)
      (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' fuel', fuel' ≤ 9 * steps + 1 ∧ res = [rc] ∧ MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨ei, st0, hwf, hclosed, _, hei_lt, houtEq, _, hfnAll, hinit, hrel0⟩ :=
    initState_rel hlow hsz hin harena
  obtain ⟨rc, k, mem', hk, hres, hmem', hsteps⟩ :=
    lowerRun_sim hwf hclosed hei_lt hfnAll steps hrel0 hdb hrun
  have hmod : runSafeMod0 m0 inBuf scrLen (k + 1) =
      .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
    unfold runSafeMod0; rw [hinit]; dsimp only; rw [hsteps 1 (Nat.le_refl 1), houtEq]
  have hlqb : runSafeLqb0 (encodeMod0 m0) inBuf scrLen (k + 1) =
      .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
    unfold runSafeLqb0; rw [lowerRB64_roundtrip hlow]; exact hmod
  exact ⟨rc, mem', k + 1, by omega, hres, hmem', hmod, hlqb⟩

/-- **Linear-Fuel Acyclic `RB64 -> LQB0` Soundness** (`fuel' ≤ 9 * steps + 1`). -/
theorem lowerRB64_sound_acyclic_fuel {P : RB64.Prog} {entry : String}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0) (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hrun : RB64.run P steps (RB64.init P entry (abiArgs6 inLen outLen scrLen)
      (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' fuel', fuel' ≤ 9 * steps + 1 ∧ res = [rc] ∧ MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨ei', _, hwf, hclosed, hfind', _, _, _, _, _, _⟩ := initState_rel hlow hsz hin harena
  rw [hfind] at hfind'; cases hfind'
  exact lowerRB64_sound_bounded_fuel hlow hsz hin harena
    (callDepthOk_implies_bounded hwf hclosed hfind hcok steps) hrun

/-- **Linear-Fuel `CoreVmDom` Discharge for `lowerRB64`**. -/
theorem lowerRB64_coreVmDom_of_acyclic {P : RB64.Prog} {entry : String}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0) (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hsteps64 : 9 * steps + 1 < u64Mod)
    (hrun : RB64.run P steps (RB64.init P entry (abiArgs6 inLen outLen scrLen)
      (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ fuel, fuel < u64Mod ∧ (runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel).isOk = true := by
  obtain ⟨_, _, fuel', hfle, _, _, _, hlqb⟩ :=
    lowerRB64_sound_acyclic_fuel hlow hfind hcok hsz hin harena hrun
  exact ⟨fuel', Nat.lt_of_le_of_lt hfle hsteps64, by rw [hlqb]; rfl⟩

/-- **Depth-Bounded `RB64 -> LQB0` Forward Soundness** (`2^e` corollary of `*_bounded_fuel`). -/
theorem lowerRB64_sound_bounded {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hdb : RB64DepthBound P maxDepth steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen) (initArenaMem inBuf inLen outLen scrLen)))
    (hrun : RB64.run P steps (RB64.init P entry (abiArgs6 inLen outLen scrLen)
      (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' e, res = [rc] ∧ MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨rc, mem', _, _, hres, hmem', hmod, hlqb⟩ :=
    lowerRB64_sound_bounded_fuel hlow hsz hin harena hdb hrun
  obtain ⟨e, hmodE, hlqbE⟩ := runSafeLqb0_pow2_of_fuel hmod hlqb
  exact ⟨rc, mem', e, hres, hmem', hmodE, hlqbE⟩

/-- **Acyclic `RB64 -> LQB0` Soundness** (`2^e` corollary of `lowerRB64_sound_acyclic_fuel`). -/
theorem lowerRB64_sound_acyclic {P : RB64.Prog} {entry : String} {entryIdx outLen maxDepth : Nat}
    {depths : Array Nat} {m0 : FlatMod0} {inBuf inLen scrLen steps : Nat}
    {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0) (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hrun : RB64.run P steps (RB64.init P entry (abiArgs6 inLen outLen scrLen)
      (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' e, res = [rc] ∧ MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨rc, mem', _, _, hres, hmem', hmod, hlqb⟩ :=
    lowerRB64_sound_acyclic_fuel hlow hfind hcok hsz hin harena hrun
  obtain ⟨e, hmodE, hlqbE⟩ := runSafeLqb0_pow2_of_fuel hmod hlqb
  exact ⟨rc, mem', e, hres, hmem', hmodE, hlqbE⟩

/-- **Linear-Fuel End-to-End `LeanQbe Module -> QbeToRB64 -> Accel.FlatMod0 -> runSafeLqb0`
Soundness**. -/
theorem compileQbeToLqb0_sound_acyclic_fuel {M : LeanQbe.T.Module} {R : RB64.Prog} {g : Fn}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen fuel : Nat} {args : Tup Val g.as} {res : Tup Val g.rs} {m' : Mem 64}
    (hcomp : QbeToRB64.compileModule M = .ok R)
    (hlow : lowerRB64 R g.name outLen maxDepth = some m0)
    (hfind : R.findFn g.name = some entryIdx) (hcok : callDepthOk R entryIdx maxDepth depths = true)
    (hg : g ∈ M.fns) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hargs : encTup args = abiArgs6 inLen outLen scrLen)
    (hinterp : interpFn M fuel g args (initArenaMem inBuf inLen outLen scrLen) = .ok res m') :
    ∃ rc mem' fuel', encTup res = [rc] ∧ MemRel mem' m' ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨steps, hrb⟩ := compileModule_sound hcomp hg hinterp; rw [hargs] at hrb
  obtain ⟨rc, mem', fuel', _, hres, hmem', _, hlqb⟩ :=
    lowerRB64_sound_acyclic_fuel hlow hfind hcok hsz hin harena hrb
  exact ⟨rc, mem', fuel', hres, hmem', hlqb⟩

/-- **End-to-End `LeanQbe Module -> QbeToRB64 -> Accel.FlatMod0 -> runSafeLqb0` Soundness**
(`2^e` corollary of `compileQbeToLqb0_sound_acyclic_fuel`). -/
theorem compileQbeToLqb0_sound_acyclic {M : LeanQbe.T.Module} {R : RB64.Prog} {g : Fn}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen fuel : Nat} {args : Tup Val g.as} {res : Tup Val g.rs} {m' : Mem 64}
    (hcomp : QbeToRB64.compileModule M = .ok R)
    (hlow : lowerRB64 R g.name outLen maxDepth = some m0)
    (hfind : R.findFn g.name = some entryIdx) (hcok : callDepthOk R entryIdx maxDepth depths = true)
    (hg : g ∈ M.fns) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hargs : encTup args = abiArgs6 inLen outLen scrLen)
    (hinterp : interpFn M fuel g args (initArenaMem inBuf inLen outLen scrLen) = .ok res m') :
    ∃ rc mem' e, encTup res = [rc] ∧ MemRel mem' m' ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨rc, mem', fuel', hres, hmem', hlqb⟩ :=
    compileQbeToLqb0_sound_acyclic_fuel hcomp hlow hfind hcok hg hsz hin harena hargs hinterp
  obtain ⟨e, he⟩ := exists_pow2_ge fuel'
  have hl := runSafeLqb0_mono (encodeMod0 m0) inBuf scrLen (Nat.le_of_lt he); rw [hlqb] at hl
  exact ⟨rc, mem', e, hres, hmem', hl.eq_ok⟩

/-- **End-to-End `LeanQbe Module -> evalFuelFree` Soundness (Proof-Irrelevant)**. -/
theorem compileQbeToLqb0_evalFuelFree_acyclic {M : LeanQbe.T.Module} {R : RB64.Prog} {g : Fn}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen fuel : Nat} {args : Tup Val g.as} {res : Tup Val g.rs} {m' : Mem 64}
    (hcomp : QbeToRB64.compileModule M = .ok R)
    (hlow : lowerRB64 R g.name outLen maxDepth = some m0)
    (hfind : R.findFn g.name = some entryIdx) (hcok : callDepthOk R entryIdx maxDepth depths = true)
    (hg : g ∈ M.fns) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hargs : encTup args = abiArgs6 inLen outLen scrLen)
    (hinterp : interpFn M fuel g args (initArenaMem inBuf inLen outLen scrLen) = .ok res m') :
    ∃ rc mem', (∃ e, (runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e)).isOk) ∧
      encTup res = [rc] ∧ MemRel mem' m' ∧
      ∀ h', evalFuelFree (encodeMod0 m0) inBuf scrLen h' =
        (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨rc, mem', e, hres, hmem', hlqb⟩ :=
    compileQbeToLqb0_sound_acyclic hcomp hlow hfind hcok hg hsz hin harena hargs hinterp
  exact ⟨rc, mem', ⟨e, by rw [hlqb]; rfl⟩, hres, hmem',
    fun h' => evalFuelFree_eq_of_runSafe hlqb h'⟩

/-- **Direct `FromRB64 -> CoreVM` End-to-End Composition**: for any acyclic `RB64` checker
terminating in `steps` with `9 * steps + 1 < 2 ^ 64`, the lowered `LQB0` module `encodeMod0 m0`
satisfies `CallSafe` and `CoreVM.CoreVmDom`, and both `CoreVM.coreVmQbeInterp` and every native
`CoreVM.coreVmRealizedInterp R hexp` (x86-64 or AArch64) return the exact `(rc, outBuf)`. -/
theorem lowerRB64_coreVm_compose {P : RB64.Prog} {entry : String}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0) (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true) (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hsteps64 : 9 * steps + 1 < u64Mod)
    (hrun : RB64.run P steps (RB64.init P entry (abiArgs6 inLen outLen scrLen)
      (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ (rc : UInt64) (mem' : List Nat)
      (hsafe : CallSafe (encodeMod0 m0) inBuf scrLen)
      (hdom : CoreVM.CoreVmDom (encodeMod0 m0) inBuf scrLen),
      res = [rc] ∧ MemRel mem' m' ∧
      CoreVM.coreVmQbeInterp.run (encodeMod0 m0) inBuf scrLen hsafe hdom =
        (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      ∀ {sem : Native.NativeSem} (R : Native.Realization sem CoreVM.coreVmUnit)
        (hexp : "lqb0_exec" ∈ R.exports),
        (CoreVM.coreVmRealizedInterp R hexp).run (encodeMod0 m0) inBuf scrLen hsafe hdom =
          (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨rc, mem', fuel', hfle, hres, hmem', hmod, hlqb⟩ :=
    lowerRB64_sound_acyclic_fuel hlow hfind hcok hsz hin harena hrun
  obtain ⟨e, _, hlqbE⟩ := runSafeLqb0_pow2_of_fuel hmod hlqb
  have hpowOk : ∃ e, (runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e)).isOk :=
    ⟨e, by rw [hlqbE]; rfl⟩
  have hsafe : CallSafe (encodeMod0 m0) inBuf scrLen :=
    (callSafe_iff_exists_pow2_ok (encodeMod0 m0) inBuf scrLen).mpr hpowOk
  have hdom : CoreVM.CoreVmDom (encodeMod0 m0) inBuf scrLen :=
    ⟨fuel', Nat.lt_of_le_of_lt hfle hsteps64, by rw [hlqb]; rfl⟩
  have heff := evalFuelFree_eq_of_runSafe hlqbE
    ((callSafe_iff_exists_pow2_ok (encodeMod0 m0) inBuf scrLen).mp hsafe)
  refine ⟨rc, mem', hsafe, hdom, hres, hmem', ?_, fun R hexp => ?_⟩
  · rw [← CoreVM.coreVmQbeInterp_eq_evalFuelFree, heff]
  · rw [← CoreVM.coreVmRealizedInterp_eq_evalFuelFree R hexp, heff]

end

/-! ## 5. Axiom Hygiene Guards (`<= std3`) -/

#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_headerOk
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_encodable
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sfiWrap_encodable
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_roundtrip
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.callDepthOk_implies_bounded
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.runSafeLqb0_pow2_of_fuel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.memRel_outBytes_eq
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_bounded_fuel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_acyclic_fuel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_coreVmDom_of_acyclic
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_bounded
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_acyclic
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.compileQbeToLqb0_sound_acyclic_fuel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.compileQbeToLqb0_sound_acyclic
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.compileQbeToLqb0_evalFuelFree_acyclic
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_coreVm_compose

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
