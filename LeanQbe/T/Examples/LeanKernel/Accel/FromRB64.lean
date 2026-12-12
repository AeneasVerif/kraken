/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Base
public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64Lemmas
public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64OptSim
public import LeanQbe.T.Examples.LeanKernel.Accel.FromRB64CoreSim
public import LeanQbe.T.Examples.LeanKernel.Accel.EvalFuelFree
public import LeanQbe.T.FastInterp.RB64.E2ELemmas
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified `RB64 -> Accel.FlatMod0` Bridge (`Examples/LeanKernel/Accel/FromRB64`)

Top-level forward-simulation and end-to-end soundness theorems connecting:
1. LeanQbe `Module` (`interpFn`) -> `QbeToRB64.compileModule` -> `RB64.Prog`
   (`QbeToRB64.compileModule_sound` / `compileModule_wf`).
2. `RB64.Prog` -> `lowerRB64` -> `Accel.FlatMod0` -> `encodeMod0` -> `InterpSpec.runSafeLqb0`
   (`lowerRB64_sound_bounded`, `lowerRB64_sound_acyclic`).
3. End-to-end `compileQbeToLqb0` -> `InterpSpec.runSafeLqb0` -> `EvalFuelFree.evalFuelFree`
   (`compileQbeToLqb0_sound_acyclic`, `compileQbeToLqb0_evalFuelFree_acyclic`) with `#assert_std3`.

All helper definitions, bytecode lowering, and per-instruction simulation proofs live in
`FromRB64Base`, `FromRB64Lemmas`, `FromRB64OptSim`, and `FromRB64CoreSim`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.FromRB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.Examples.LeanKernel.Accel

/-! ## 1. Call-Stack & Whole-State Forward Simulation Relations -/

private theorem nthNat_eq_getD (xs : List Nat) (i : Nat) : nthNat xs i = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' => simpa [nthNat, List.getD_eq_getElem?_getD] using ih i'

private def FrameRel (P : RB64.Prog) (entryIdx : Nat) (m0 : FlatMod0) (calleeRet : Nat)
    (sf : AVM.SavedFrame) (fr : Frame) : Prop :=
  ∃ (srcIdx : Nat) (fn : RB64.FnInfo) (fn0 : FlatFn0) (pcOff : List Nat),
    P.fns[srcIdx]? = some fn ∧
    fr.fnIdx = swapPerm entryIdx srcIdx ∧
    getFn? m0.fns fr.fnIdx = some fn0 ∧
    lowerFn P (swapPerm entryIdx) fn = some fn0 ∧
    sf.retCount = fn.retCount.toNat ∧
    fn.entry.toNat ≤ sf.pc ∧ sf.pc < fn.entry.toNat + fn.codeLen.toNat ∧
    pcOff.length = fn.codeLen.toNat + 1 ∧
    (∀ k, k < fn.codeLen.toNat →
      ∃ ins chunk,
        P.code[fn.entry.toNat + k]? = some ins ∧
        lowerInstr P.fns (swapPerm entryIdx) (fun t => nthNat pcOff (t.toNat - fn.entry.toNat))
          fn.numSlots.toNat fn.retCount.toNat ins = some chunk ∧
        LqbSliceAt fn0.code (nthNat pcOff k) chunk ∧
        nthNat pcOff (k + 1) = nthNat pcOff k + chunk.length ∧
        nthNat pcOff k < fn0.code.length) ∧
    fr.pc = nthNat pcOff (sf.pc - fn.entry.toNat) ∧
    RegsRel fn.numSlots.toNat sf.frame fr.regs ∧
    (calleeRet = 1 → fr.dstReg = sf.retBase.toNat ∧ sf.retBase.toNat < fn.numSlots.toNat) ∧
    (calleeRet = 0 → fr.dstReg = fn.numSlots.toNat)

/-- Call-stack relation carrying the base-frame invariant (`[] / []` forces `calleeRet = 1`,
matching `entryFn.retCount = 1`). -/
private def StackRel (P : RB64.Prog) (entryIdx : Nat) (m0 : FlatMod0) :
    Nat → List AVM.SavedFrame → List Frame → Prop
  | calleeRet, [], [] => calleeRet = 1
  | calleeRet, sf :: sfs, fr :: frs =>
    FrameRel P entryIdx m0 calleeRet sf fr ∧ StackRel P entryIdx m0 sf.retCount sfs frs
  | _, _, _ => False

private def StateRel (P : RB64.Prog) (entryIdx maxDepth : Nat) (m0 : FlatMod0)
    (s : AVM.State) (st : ExecState) : Prop :=
  ∃ (srcIdx : Nat) (fn : RB64.FnInfo) (fn0 : FlatFn0) (pcOff : List Nat),
    P.fns[srcIdx]? = some fn ∧
    st.fnIdx = swapPerm entryIdx srcIdx ∧
    getFn? m0.fns st.fnIdx = some fn0 ∧
    lowerFn P (swapPerm entryIdx) fn = some fn0 ∧
    s.retCount = fn.retCount.toNat ∧
    fn.entry.toNat ≤ s.pc ∧ s.pc < fn.entry.toNat + fn.codeLen.toNat ∧
    pcOff.length = fn.codeLen.toNat + 1 ∧
    (∀ k, k < fn.codeLen.toNat →
      ∃ ins chunk,
        P.code[fn.entry.toNat + k]? = some ins ∧
        lowerInstr P.fns (swapPerm entryIdx) (fun t => nthNat pcOff (t.toNat - fn.entry.toNat))
          fn.numSlots.toNat fn.retCount.toNat ins = some chunk ∧
        LqbSliceAt fn0.code (nthNat pcOff k) chunk ∧
        nthNat pcOff (k + 1) = nthNat pcOff k + chunk.length ∧
        nthNat pcOff k < fn0.code.length) ∧
    st.pc = nthNat pcOff (s.pc - fn.entry.toNat) ∧
    RegsRel fn.numSlots.toNat s.frame st.regs ∧
    MemRel st.mem s.mem ∧
    StackRel P entryIdx m0 fn.retCount.toNat s.stk st.frames ∧
    s.stk.length + st.remDepth = maxDepth

/-! ## 2. Single-Step & Multi-Step Forward Simulation (`lowerStep_sim`, `lowerRun_sim`) -/

private def isNoRet (ci : CoreOp) : Prop :=
  match ci with | .bret _ => False | _ => True

private def isNoCall4 (ci : CoreOp) : Prop :=
  match ci with
  | .bcall _ _ _ | .bret _ | .bcallt _ _ _ _ _ _ | .bcalli _ _ _ _ _ => False
  | _ => True

private def isNoInd (ci : CoreOp) : Prop :=
  match ci with
  | .bcallt _ _ _ _ _ _ | .bcalli _ _ _ _ _ => False
  | _ => True

private theorem execCore_nonret_ne_done {fns : Array RB64.FnInfo} {ci : CoreOp}
    {s : AVM.State} {ct : Array (Array UInt32)} {sp ro : UInt64}
    {res : List UInt64} {m' : Mem 64}
    (hnoret : isNoRet ci)
    (h : execCore fns ci s ct sp ro = .done res m') : False := by
  cases ci <;> simp only [execCore] at h
  all_goals first
    | exact hnoret
    | cases h
    | (split at h <;> cases h)
    | (repeat (first | split at h | cases h))

private theorem lowerStep_sim {P : RB64.Prog} {maxDepth : Nat}
    {m0 : FlatMod0} {entryIdx : Nat}
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (heidx : entryIdx < P.fns.size)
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
  obtain ⟨srcIdx, fn, fn0, pcOff, hfn, hfnIdx, hgetFn, hlowFn, hrc, hlo, hhi, hpolen,
    hcodeAt, hstpc, hregs, hmem, hstk, hdep⟩ := hrel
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
    intro t ht1 ht2
    obtain ⟨_, _, _, _, _, _, hlt⟩ := hcodeAt (t.toNat - fn.entry.toNat) (by omega)
    exact hlt
  rw [RB64.step_eq_execIns, hcodeIns]
  cases ins with
  | opt oi =>
    unfold execIns; dsimp only
    cases hex : execOpt oi s with
    | trap => trivial
    | done _ _ => cases oi <;> simp [execOpt] at hex
    | next s' =>
      intro hdep'
      obtain ⟨lr', hreach, hregs', hpc', hmem', hstk', hrc'⟩ :=
        lowerOptOp_sim hgetFn hfnSpec.2.2.2.2.1 hinsWf hlowIns (hstpc ▸ hslice) hregs hex
      have hhi' := progClosed_fallthrough hclosed hfn hlo hhi hcodeIns rfl
      refine ⟨chunk.length, { st with pc := st.pc + chunk.length, regs := lr' },
        lowerOptOp_length_le hlowIns, hreach,
        srcIdx, fn, fn0, pcOff, hfn, hfnIdx, hgetFn, hlowFn, by omega, by omega, by omega,
        hpolen, hcodeAt, ?_, hregs', by rwa [hmem'], by rwa [hstk'],
        by dsimp only; rw [hstk']; exact hdep⟩
      rw [hpc', show s.pc + 1 - fn.entry.toNat = (s.pc - fn.entry.toNat) + 1 by omega,
        hnextOff, hstpc]
  | amode _ => cases hlowIns
  | fbr _ => cases hlowIns
  | core ci =>
    have hci_split : (∃ fnIdx argBase retBase, ci = .bcall fnIdx argBase retBase) ∨
        (∃ resBase, ci = .bret resBase) ∨
        (match ci with | .bcall _ _ _ | .bret _ => False | _ => True) := by
      cases ci <;> simp
    rcases hci_split with ⟨fnIdx, argBase, retBase, rfl⟩ | ⟨resBase, rfl⟩ | hnocall
    · simp only [RB64.Instr.wf, CoreOp.wf] at hinsWf
      unfold execIns execCore; dsimp only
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
        have hperm_lt := swapPerm_lt heidx hfnIdx_lt
        obtain ⟨callee', callee0, hcget', hgetCallee0, hlowCallee⟩ :=
          hfn_all (swapPerm entryIdx fnIdx.toNat) hperm_lt
        rw [swapPerm_invol, hcget] at hcget'; cases hcget'
        have hcalleeSpec := lowerFn_spec hlowCallee
        have hcalleeWf := progWf_fn hwf hcget
        obtain ⟨cpcOff, hcpolen, hcpo0, _, hccodeAt⟩ := hcalleeSpec.2.2.2.2.2
        unfold lowerInstr lowerCoreOp at hlowIns; dsimp only at hlowIns; rw [hcget] at hlowIns
        have hhi' := progClosed_fallthrough hclosed hfn hlo hhi hcodeIns rfl
        have hdst_cases : ∃ dstReg,
            chunk = [mkCall dstReg argBase.toNat callee.arity.toNat
              (swapPerm entryIdx fnIdx.toNat)] ∧
            dstReg < fn0.numRegs ∧
            (callee.retCount.toNat = 1 →
              dstReg = retBase.toNat ∧ retBase.toNat < fn.numSlots.toNat) ∧
            (callee.retCount.toNat = 0 → dstReg = fn.numSlots.toNat) := by
          by_cases hc1 : (callee.retCount.toNat == 1) = true
          · simp only [hc1, ↓reduceIte] at hlowIns; cases hlowIns
            have hrc1 : callee.retCount.toNat = 1 := beq_iff_eq.mp hc1
            exact ⟨retBase.toNat, rfl, by omega, fun _ => ⟨rfl, by omega⟩, fun h0 => by omega⟩
          · have hc1F : (callee.retCount.toNat == 1) = false := Bool.eq_false_iff.mpr hc1
            simp only [hc1F, Bool.false_eq_true, ↓reduceIte] at hlowIns
            by_cases hc0 : (callee.retCount.toNat == 0) = true
            · simp only [hc0, ↓reduceIte] at hlowIns; cases hlowIns
              have hrc0 : callee.retCount.toNat = 0 := beq_iff_eq.mp hc0
              exact ⟨fn.numSlots.toNat, rfl, by omega, fun h1 => by omega, fun _ => rfl⟩
            · have hc0F : (callee.retCount.toNat == 0) = false := Bool.eq_false_iff.mpr hc0
              simp only [hc0F, Bool.false_eq_true, ↓reduceIte] at hlowIns; cases hlowIns
        obtain ⟨dstReg, hcheq, hdstLt, hdst1, hdst0⟩ := hdst_cases
        have hi0 : getInstr? fn0.code st.pc =
            some (mkCall dstReg argBase.toNat callee.arity.toNat
              (swapPerm entryIdx fnIdx.toNat)) := by
          have := (hstpc ▸ hslice) 0 (by simp [hcheq])
          simpa [hcheq] using this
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
            clear hstep hi0 hcheq hlowIns hcodeAt hccodeAt hstk hfn_all
            generalize argBase.toNat = b
            induction callee.arity.toNat generalizing b with
            | zero => rfl
            | succ k ih => simp [AVM.readSlice, ih]
          have htake : (AVM.readSlice s.frame argBase.toNat callee.arity.toNat).take
              callee.numSlots.toNat = AVM.readSlice s.frame argBase.toNat callee.arity.toNat :=
            List.take_of_length_le (by omega)
          refine ⟨by simp [AVM.initFrame, hreadLen]; omega,
            by simp [hreadLen, hcalleeSpec.2.2.2.1, hcalleeSpec.2.2.2.2.1]; omega, fun i hi => ?_⟩
          by_cases hia : i < callee.arity.toNat
          · rw [nthNat_append_left _ _ _ (by simp [hreadLen]; omega), nthNat_eq_getD_map_toNat]
            simp only [AVM.initFrame, htake, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by rw [hreadLen]; exact hia)]
          · rw [nthNat_append_right _ _ _ (by simp [hreadLen]; omega), nthNat_replicate_zero]
            have hrep : (AVM.initFrame callee.numSlots.toNat
                (AVM.readSlice s.frame argBase.toNat callee.arity.toNat)).getD i 0 = 0 := by
              simp only [AVM.initFrame, htake, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by rw [hreadLen]; omega)]
              simp [show i - (AVM.readSlice s.frame argBase.toNat callee.arity.toNat).length <
                callee.numSlots.toNat -
                  (AVM.readSlice s.frame argBase.toNat callee.arity.toNat).length by
                rw [hreadLen]; omega]
            rw [hrep]; rfl
        have hstk' : StackRel P entryIdx m0 callee.retCount.toNat
            (⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk)
            ({ fnIdx := st.fnIdx, pc := st.pc + 1, dstReg := dstReg,
               regs := st.regs } :: st.frames) := by
          refine ⟨⟨srcIdx, fn, fn0, pcOff, hfn, hfnIdx, hgetFn, hlowFn, hrc, by dsimp only; omega,
            hhi', hpolen, hcodeAt, ?_, hregs, hdst1, hdst0⟩, by rwa [hrc]⟩
          rw [show s.pc + 1 - fn.entry.toNat = (s.pc - fn.entry.toNat) + 1 by omega,
            hnextOff, hcheq, List.length_singleton, hstpc]
        exact ⟨1, _, by decide, LqbReachIn.single hstep, fnIdx.toNat, callee, callee0, cpcOff,
          hcget, rfl, hgetCallee0, hlowCallee, rfl, Nat.le_refl _, by dsimp only; omega, hcpolen,
          hccodeAt, by simp [hcpo0], hregs_callee, hmem, hstk', by simp; omega⟩
    · simp only [RB64.Instr.wf, CoreOp.wf, decide_eq_true_eq] at hinsWf
      unfold execIns execCore; dsimp only
      unfold lowerInstr lowerCoreOp at hlowIns
      cases hstk_eq : s.stk with
      | nil =>
        cases hfr_eq : st.frames with
        | cons _ _ => rw [hstk_eq, hfr_eq] at hstk; exact False.elim hstk
        | nil =>
          rw [hstk_eq, hfr_eq] at hstk
          have hrc_eq : fn.retCount.toNat = 1 := hstk
          have hrc1 : (fn.retCount.toNat == 1) = true := beq_iff_eq.mpr hrc_eq
          simp only [hrc1, ↓reduceIte] at hlowIns; cases hlowIns
          have hi0 : getInstr? fn0.code st.pc = some (mkRet resBase.toNat) := by
            simpa using (hstpc ▸ hslice) 0 (by simp)
          have hstep : stepMod0 m0 st = .halt (AVM.frameGet s.frame resBase).toNat st.mem := by
            rw [step_single_instr hgetFn hi0]
            simp [stepInstr, mkRet, mkInstr0, show opKind opRet = .ret from rfl, hfr_eq,
              Nat.ble_eq.mpr (by omega : resBase.toNat + 1 ≤ fn0.numRegs),
              hregs.2.2 resBase.toNat (by omega), AVM.frameGet]
          refine ⟨AVM.frameGet s.frame resBase, 0, st.mem, by decide, ?_, hmem, fun f hf => ?_⟩
          · simp [hrc, hrc_eq, AVM.readSlice, AVM.frameGet]
          · cases f with
            | zero => omega
            | succ f' => simp [runSteps, hstep]
      | cons sf sfs =>
        cases hfr_eq : st.frames with
        | nil => rw [hstk_eq, hfr_eq] at hstk; exact False.elim hstk
        | cons fr frs =>
          rw [hstk_eq, hfr_eq] at hstk
          obtain ⟨⟨cSrc, cFn, cFn0, cPcOff, hcFn, hcFnIdx, hcGet, hcLow, hcRc, hcLo, hcHi,
            hcPolen, hcCodeAt, hcPc, hcRegs, hcDst1, hcDst0⟩, hstkRest⟩ := hstk
          intro hdep'
          by_cases hrc1 : (fn.retCount.toNat == 1) = true
          · simp only [hrc1, ↓reduceIte] at hlowIns; cases hlowIns
            have hrc_eq : fn.retCount.toNat = 1 := beq_iff_eq.mp hrc1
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
            exact ⟨1, _, by decide, LqbReachIn.single hstep, cSrc, cFn, cFn0, cPcOff, hcFn,
              hcFnIdx, hcGet, hcLow, hcRc, hcLo, hcHi, hcPolen, hcCodeAt, hcPc, hregs', hmem,
              hcRc ▸ hstkRest, by dsimp only; simp [hstk_eq] at hdep; omega⟩
          · have hrc1F : (fn.retCount.toNat == 1) = false := Bool.eq_false_iff.mpr hrc1
            simp only [hrc1F, Bool.false_eq_true, ↓reduceIte] at hlowIns
            by_cases hrc0 : (fn.retCount.toNat == 0) = true
            · simp only [hrc0, ↓reduceIte] at hlowIns; cases hlowIns
              have hrc_eq : fn.retCount.toNat = 0 := beq_iff_eq.mp hrc0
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
                hcFn, hcFnIdx, hcGet, hcLow, hcRc, hcLo, hcHi, hcPolen, hcCodeAt, hcPc, hregs',
                hmem, hcRc ▸ hstkRest, by dsimp only; simp [hstk_eq] at hdep; omega⟩
            · have hrc0F : (fn.retCount.toNat == 0) = false := Bool.eq_false_iff.mpr hrc0
              simp only [hrc0F, Bool.false_eq_true, ↓reduceIte] at hlowIns; cases hlowIns
    · unfold execIns; dsimp only
      cases hex : execCore P.fns ci s P.callTables
          (P.evalSp s.pc (s.stk.map (·.pc))) P.roBase with
      | trap => trivial
      | done res m' =>
        have hnoret : isNoRet ci := by
          cases ci <;> first | trivial | exact hnocall
        exact False.elim (execCore_nonret_ne_done hnoret hex)
      | next s' =>
        intro hdep'
        obtain ⟨lr', mem', pc', hreach, hregs', hmem', hstk', hrc', hpcCase⟩ :=
          lowerCoreOp_noncall_sim hgetFn hfnSpec.2.2.2.2.1 hinsWf hlowIns (hstpc ▸ hslice)
            htgt_lt hregs hmem (by cases ci <;> first | trivial | exact hnocall) hex
        have hcle9 : chunk.length ≤ 9 := Nat.le_trans (lowerCoreOp_length_le hlowIns) (by decide)
        rcases hpcCase with ⟨hpc1, hpc1', hnt⟩ | ⟨hlo', hhi', hpc'⟩
        · have hhi' := progClosed_fallthrough hclosed hfn hlo hhi hcodeIns hnt
          refine ⟨chunk.length, { st with pc := pc', regs := lr', mem := mem' }, hcle9, hreach,
            srcIdx, fn, fn0, pcOff, hfn, hfnIdx, hgetFn, hlowFn, by omega, by omega, by omega,
            hpolen, hcodeAt, ?_, hregs', hmem', by rwa [hstk'],
            by dsimp only; rw [hstk']; exact hdep⟩
          dsimp only
          rw [hpc1', hpc1, show s.pc + 1 - fn.entry.toNat = (s.pc - fn.entry.toNat) + 1 by omega,
            hnextOff, hstpc]
        · exact ⟨chunk.length, { st with pc := pc', regs := lr', mem := mem' }, hcle9, hreach,
            srcIdx, fn, fn0, pcOff, hfn, hfnIdx, hgetFn, hlowFn, by omega, hlo', hhi',
            hpolen, hcodeAt, hpc', hregs', hmem', by rwa [hstk'],
            by dsimp only; rw [hstk']; exact hdep⟩

private theorem lowerRun_sim {P : RB64.Prog} {maxDepth : Nat}
    {m0 : FlatMod0} {entryIdx : Nat}
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (heidx : entryIdx < P.fns.size)
    (hfn_all : ∀ k, k < P.fns.size →
      ∃ fn fn0, P.fns[swapPerm entryIdx k]? = some fn ∧ getFn? m0.fns k = some fn0 ∧
        lowerFn P (swapPerm entryIdx) fn = some fn0) :
    ∀ steps {s : AVM.State} {st : ExecState} {res : List UInt64} {m' : Mem 64},
      StateRel P entryIdx maxDepth m0 s st →
      RB64DepthBound P maxDepth steps s →
      RB64.run P steps s = .done res m' →
      ∃ rc k mem', k ≤ 9 * steps ∧ res = [rc] ∧ MemRel mem' m' ∧
        ∀ f, 1 ≤ f → runSteps m0 (k + f) st = .ok (rc.toNat, mem') := by
  intro steps
  induction steps with
  | zero => intro _ _ _ _ _ _ hrun; simp [RB64.run] at hrun
  | succ n ih =>
    intro s st res m' hrel hdb hrun
    unfold RB64.run at hrun
    unfold RB64DepthBound at hdb
    have hstep := lowerStep_sim hwf hclosed heidx hfn_all hrel
    cases hst : RB64.step P s with
    | trap => rw [hst] at hrun; cases hrun
    | done r1 m1 =>
      rw [hst] at hrun hstep; cases hrun
      obtain ⟨rc, k, mem', hk, hres, hmem', hrun'⟩ := hstep
      exact ⟨rc, k, mem', by omega, hres, hmem', hrun'⟩
    | next s' =>
      rw [hst] at hrun hdb hstep
      have hdep' : s'.stk.length ≤ maxDepth := by
        cases n with
        | zero => exact hdb.2
        | succ _ => exact hdb.2.1
      obtain ⟨k1, st', hk1, hreach, hrel'⟩ := hstep hdep'
      obtain ⟨rc, k2, mem', hk2, hres, hmem', hrun'⟩ := ih hrel' hdb.2 hrun
      refine ⟨rc, k1 + k2, mem', by omega, hres, hmem', fun f hf => ?_⟩
      rw [Nat.add_assoc, hreach.runSteps_eq]
      exact hrun' f hf

/-! ## 3. Module Lowering Inversion, Initial State, & Output Bytes -/

private theorem lowerFnsAux_spec {P : RB64.Prog} {entryIdx : Nat} :
    ∀ rem idx fns,
      lowerFnsAux P entryIdx idx rem = some fns →
      fns.length = rem ∧
      ∀ j, j < rem →
        ∃ fn fn0, P.fns[swapPerm entryIdx (idx + j)]? = some fn ∧
          getFn? fns j = some fn0 ∧ lowerFn P (swapPerm entryIdx) fn = some fn0 := by
  intro rem
  induction rem with
  | zero =>
    intro idx fns h; cases h
    exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro idx fns h
    unfold lowerFnsAux at h; dsimp only at h
    cases hf : P.fns[swapPerm entryIdx idx]? with
    | none => rw [hf] at h; cases h
    | some fn =>
      rw [hf] at h; dsimp only at h
      cases hl : lowerFn P (swapPerm entryIdx) fn with
      | none => rw [hl] at h; cases h
      | some fn0 =>
        rw [hl] at h; dsimp only at h
        cases hr : lowerFnsAux P entryIdx (idx + 1) k with
        | none => rw [hr] at h; cases h
        | some rest =>
          rw [hr] at h; dsimp only at h; cases h
          obtain ⟨hlen, hall⟩ := ih (idx + 1) rest hr
          refine ⟨by simp [hlen], fun j hj => ?_⟩
          cases j with
          | zero => exact ⟨fn, fn0, by simpa using hf, rfl, hl⟩
          | succ j' =>
            obtain ⟨fn', fn0', h1, h2, h3⟩ := hall j' (by omega)
            rw [show idx + 1 + j' = idx + (j' + 1) by omega] at h1
            exact ⟨fn', fn0', h1, h2, h3⟩

private theorem decodeBytesNatAux_length (n k : Nat) : (decodeBytesNatAux n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [decodeBytesNatAux, ih]

private theorem decodeBytesNatAux_lt_256 (n k : Nat) :
    ∀ i, i < k → nthNat (decodeBytesNatAux n k) i < 256 := by
  induction k generalizing n with
  | zero => intro _ hi; omega
  | succ k ih =>
    intro i hi
    cases i with
    | zero => exact Nat.mod_lt n (by decide)
    | succ i' => exact ih (n / 256) i' (by omega)

private theorem initArena_memRel {inBuf inLen outLen scrLen : Nat}
    (hlen : inLen + outLen + scrLen ≤ maxArenaLen) :
    MemRel (decodeBytesNatAux inBuf inLen ++ List.replicate (outLen + scrLen) 0)
      (initArenaMem inBuf inLen outLen scrLen) := by
  let inB := decodeBytesNatAux inBuf inLen
  let mem0 := inB ++ List.replicate (outLen + scrLen) 0
  let bs := inB.map UInt8.ofNat ++ List.replicate (outLen + scrLen) (0 : UInt8)
  have hinLen : inB.length = inLen := decodeBytesNatAux_length inBuf inLen
  have hbsLen : bs.length = inLen + outLen + scrLen := by
    simp [bs, hinLen]; omega
  have hmemLen : mem0.length = inLen + outLen + scrLen := by
    simp [mem0, hinLen]; omega
  refine ⟨by change mem0.length ≤ maxArenaLen; omega, fun p b hget => ?_⟩
  have hget' : (bs.At 0#64)[p]? = some b := by
    simpa [initArenaMem, bs, inB, Std.ExtHashMap.get?_eq_getElem?] using hget
  rw [get?_At bs 0#64 p (by unfold maxArenaLen at hlen; omega)] at hget'
  have hpsub : (p - 0#64).toNat = p.toNat := by simp
  rw [hpsub] at hget'
  have hplt : p.toNat < bs.length :=
    Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at hget'; cases hget'
  refine ⟨by change p.toNat < mem0.length; omega, ?_⟩
  by_cases hpi : p.toNat < inLen
  · rw [List.getElem?_append_left (by simp [hinLen]; omega)] at hget'
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : p.toNat < inB.length)] at hget'
    simp only [Option.map_some, Option.some.injEq] at hget'
    subst hget'
    rw [nthNat_append_left _ _ _ (by change p.toNat < inB.length; omega), nthNat_eq_getD,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : p.toNat < inB.length), Option.getD_some]
    rw [UInt8.toNat_ofNat']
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
  have hhok := lowerRB64_headerOk hlow
  unfold lowerRB64 at hlow
  split at hlow; · cases hlow
  rename_i hpre
  have hpre' : (P.wf && P.closed && decide (outLen ≤ maxBufLen) &&
      decide (maxDepth ≤ maxAllowedDepth) && decide (P.fns.size < u32Mod)) = true := by
    cases hb : (P.wf && P.closed && decide (outLen ≤ maxBufLen) &&
      decide (maxDepth ≤ maxAllowedDepth) && decide (P.fns.size < u32Mod))
    · simp [hb] at hpre
    · rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre'
  obtain ⟨⟨⟨⟨hwf, hclosed⟩, hout⟩, hdep⟩, hfsz⟩ := hpre'
  cases hfind : P.findFn entry with
  | none => rw [hfind] at hlow; cases hlow
  | some ei =>
    simp only [hfind] at hlow
    cases hefn : P.fns[ei]? with
    | none => simp only [hefn] at hlow; cases hlow
    | some efn =>
      simp only [hefn] at hlow
      split at hlow; · cases hlow
      rename_i har
      have har' : efn.arity.toNat = abiNumArgs ∧ efn.retCount.toNat = 1 := by
        cases hb : (efn.arity.toNat == abiNumArgs && efn.retCount.toNat == 1)
        · simp [hb] at har
        · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb
      cases hlf : lowerFnsAux P ei 0 P.fns.size with
      | none => simp only [hlf] at hlow; cases hlow
      | some fns =>
        simp only [hlf] at hlow
        split at hlow
        rotate_left
        · cases hlow
        cases hlow
        have hei_lt : ei < P.fns.size :=
          Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hefn; cases hefn
        obtain ⟨hfnsLen, hfnAll⟩ := lowerFnsAux_spec P.fns.size 0 fns hlf
        have hfnAll' : ∀ k, k < P.fns.size →
            ∃ fn fn0, P.fns[swapPerm ei k]? = some fn ∧ getFn? fns k = some fn0 ∧
              lowerFn P (swapPerm ei) fn = some fn0 := fun k hk => by
          simpa using hfnAll k hk
        obtain ⟨efn', efn0, hefn', hget0, hlow0⟩ := hfnAll' 0 (by omega)
        have hsp0 : swapPerm ei 0 = ei := by simp [swapPerm]
        rw [hsp0, hefn] at hefn'; cases hefn'
        have hfns_cons : ∃ rest, fns = efn0 :: rest := by
          cases fns with
          | nil => cases hget0
          | cons f0 rest => cases hget0; exact ⟨rest, rfl⟩
        obtain ⟨rest, hfcons⟩ := hfns_cons
        have hinit : initState { outLen, maxDepth, fns } inBuf scrLen =
            some ({ fnIdx := 0, pc := 0,
                    regs := [0, inLen, inLen, outLen, inLen + outLen, scrLen] ++
                      List.replicate (efn0.numRegs - abiNumArgs) 0,
                    mem := decodeBytesNatAux inBuf inLen ++ List.replicate (outLen + scrLen) 0,
                    frames := [], remDepth := maxDepth }, inLen) := by
          unfold initState
          rw [hhok]; dsimp only
          simp only [hfcons, hsz, Nat.ble_eq.mpr hin, Nat.ble_eq.mpr harena, Bool.and_self,
            ↓reduceIte]
        have hefnSpec := lowerFn_spec hlow0
        have hefnWf := progWf_fn hwf hefn
        obtain ⟨pcOff, hpolen, hpo0, _, hcodeAt⟩ := hefnSpec.2.2.2.2.2
        have hrbInit : RB64.init P entry (abiArgs6 inLen outLen scrLen)
            (initArenaMem inBuf inLen outLen scrLen) =
            { pc := efn.entry.toNat
              frame := AVM.initFrame efn.numSlots.toNat (abiArgs6 inLen outLen scrLen)
              retCount := efn.retCount.toNat
              mem := initArenaMem inBuf inLen outLen scrLen
              stk := [] } := by
          unfold RB64.init; rw [hfind]; dsimp only; rw [hefn]
        have hregs0 : RegsRel efn.numSlots.toNat
            (AVM.initFrame efn.numSlots.toNat (abiArgs6 inLen outLen scrLen))
            ([0, inLen, inLen, outLen, inLen + outLen, scrLen] ++
              List.replicate (efn0.numRegs - abiNumArgs) 0) := by
          have hns6 : 6 ≤ efn.numSlots.toNat := by
            have := hefnSpec.2.2.1; unfold abiNumArgs at har'; omega
          have htake : (abiArgs6 inLen outLen scrLen).take efn.numSlots.toNat =
              abiArgs6 inLen outLen scrLen :=
            List.take_of_length_le (by simp [abiArgs6]; omega)
          have hu64lt : ∀ x, x ≤ maxArenaLen → (UInt64.ofNat x).toNat = x := fun x hx => by
            rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold maxArenaLen at hx; omega)
          have hadd4 : (UInt64.ofNat inLen + UInt64.ofNat outLen).toNat = inLen + outLen := by
            rw [UInt64.toNat_add, hu64lt inLen (by omega), hu64lt outLen (by omega)]
            exact Nat.mod_eq_of_lt (by unfold maxArenaLen at harena; omega)
          refine ⟨by simp [AVM.initFrame, abiArgs6]; omega,
            by simp [hefnSpec.2.2.2.2.1, abiNumArgs]; omega, fun i hi => ?_⟩
          by_cases hi6 : i < 6
          · rw [nthNat_append_left _ _ _ (by simp; omega)]
            simp only [AVM.initFrame, htake]
            have h6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
            rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
            · simp [abiArgs6, nthNat]
            · simp [abiArgs6, nthNat, hu64lt inLen (by omega)]
            · simp [abiArgs6, nthNat, hu64lt inLen (by omega)]
            · simp [abiArgs6, nthNat, hu64lt outLen (by omega)]
            · simp [abiArgs6, nthNat, hadd4]
            · simp [abiArgs6, nthNat, hu64lt scrLen (by omega)]
          · rw [nthNat_append_right _ _ _ (by simp; omega), nthNat_replicate_zero]
            have hrep : (AVM.initFrame efn.numSlots.toNat
                (abiArgs6 inLen outLen scrLen)).getD i 0 = 0 := by
              simp only [AVM.initFrame, htake, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by simp [abiArgs6]; omega)]
              simp [abiArgs6, show i - 6 < efn.numSlots.toNat - 6 by omega]
            rw [hrep]; rfl
        refine ⟨ei, _, hwf, hclosed, rfl, hei_lt, rfl, rfl, hfnAll', hinit, ?_⟩
        rw [hrbInit]
        exact ⟨ei, efn, efn0, pcOff, hefn, by unfold swapPerm; split <;> simp_all, hget0, hlow0,
          rfl, Nat.le_refl _, by dsimp only; omega, hpolen, hcodeAt, by simp [hpo0], hregs0,
          initArena_memRel harena, har'.2, by simp⟩

/-! ## 4. Static Acyclic Call-Depth Bound Soundness (`callDepthOk_implies_bounded`) -/

private theorem fnCallDepthOkAux_get {code : Array RB64.Instr} {depths : Array Nat}
    {myDepth : Nat} :
    ∀ rem idx k,
      fnCallDepthOkAux code depths myDepth idx rem = true →
      k < rem →
      ∀ callee a r, code[idx + k]? = some (.core (.bcall callee a r)) →
        ∃ cd, depths[callee.toNat]? = some cd ∧ cd < myDepth := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hk; omega
  | succ m ih =>
    intro idx k hok hk callee a r hget
    unfold fnCallDepthOkAux at hok
    cases hc : code[idx]? with
    | none => rw [hc] at hok; cases hok
    | some ins =>
      rw [hc] at hok
      cases k with
      | zero =>
        simp only [Nat.add_zero, hc, Option.some.injEq] at hget
        subst hget; dsimp only at hok
        cases hcd : depths[callee.toNat]? with
        | none => rw [hcd] at hok; cases hok
        | some cd =>
          rw [hcd] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          exact ⟨cd, rfl, hok.1⟩
      | succ k' =>
        have hrest : fnCallDepthOkAux code depths myDepth (idx + 1) m = true := by
          cases ins with
          | core ci =>
            cases ci with
            | bcall c _ _ =>
              dsimp only at hok
              cases hcd : depths[c.toNat]? with
              | none => rw [hcd] at hok; cases hok
              | some cd =>
                rw [hcd] at hok
                exact (Bool.and_eq_true _ _).mp hok |>.2
            | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ => cases hok
            | _ => exact hok
          | opt _ | amode _ | fbr _ => exact hok
        have hget' : code[idx + 1 + k']? = some (.core (.bcall callee a r)) := by
          rw [show idx + 1 + k' = idx + (k' + 1) by omega]; exact hget
        exact ih (idx + 1) k' hrest (by omega) callee a r hget'

private theorem fnCallDepthOkAux_no_ind {code : Array RB64.Instr} {depths : Array Nat}
    {myDepth : Nat} :
    ∀ rem idx k,
      fnCallDepthOkAux code depths myDepth idx rem = true →
      k < rem →
      ∀ ci, code[idx + k]? = some (.core ci) → isNoInd ci := by
  intro rem
  induction rem with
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
        simp only [Nat.add_zero, hc, Option.some.injEq] at hget
        subst hget
        cases ci <;> first | trivial | cases hok
      | succ k' =>
        have hrest : fnCallDepthOkAux code depths myDepth (idx + 1) m = true := by
          cases ins with
          | core ci0 =>
            cases ci0 with
            | bcall c _ _ =>
              dsimp only at hok
              cases hcd : depths[c.toNat]? with
              | none => rw [hcd] at hok; cases hok
              | some cd =>
                rw [hcd] at hok
                exact (Bool.and_eq_true _ _).mp hok |>.2
            | bcallt _ _ _ _ _ _ | bcalli _ _ _ _ _ => cases hok
            | _ => exact hok
          | opt _ | amode _ | fbr _ => exact hok
        have hget' : code[idx + 1 + k']? = some (.core ci) := by
          rw [show idx + 1 + k' = idx + (k' + 1) by omega]; exact hget
        exact ih (idx + 1) k' hrest (by omega) ci hget'

private theorem execCore_noncall_next {fns : Array RB64.FnInfo} {fn : RB64.FnInfo} {ci : CoreOp}
    {s s' : AVM.State} {ct : Array (Array UInt32)} {sp ro : UInt64}
    (hwf : ci.wf fns fn = true)
    (hno : isNoCall4 ci)
    (h : execCore fns ci s ct sp ro = .next s') :
    s'.stk = s.stk ∧
    ((s'.pc = s.pc + 1 ∧ ci.isTerminator = false) ∨
     (fn.entry.toNat ≤ s'.pc ∧ s'.pc < fn.entry.toNat + fn.codeLen.toNat)) := by
  cases ci <;> simp only [execCore] at h
  all_goals first
    | exact False.elim hno
    | (cases h; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩)
    | (simp only [CoreOp.wf, FastInterp.tgtInRange, Bool.and_eq_true, decide_eq_true_eq] at hwf
       cases h; dsimp only
       first
         | exact ⟨rfl, .inr ⟨hwf.1, hwf.2⟩⟩
         | (refine ⟨rfl, ?_⟩
            split
            · first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨by omega, by omega⟩
            · first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨by omega, by omega⟩))
    | (repeat (first | split at h | cases h)
       all_goals exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩)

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
  obtain ⟨⟨hdsz, _⟩, hall⟩ := hcok
  obtain ⟨fi, fn, d, hfn, hd, hlo, hhi, hsum, hstkInv⟩ := hinv
  have hfi_lt : fi < P.fns.size :=
    Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hfn; cases hfn
  have hfnOk := hall fi hfi_lt
  rw [hfn, hd] at hfnOk
  have hfnWf := progWf_fn hwf hfn
  obtain ⟨ins, hcode, hinsWf⟩ := wfRange_get hfnWf.2.2.2 (s.pc - fn.entry.toNat) (by omega)
  rw [Nat.add_sub_of_le hlo] at hcode
  rw [RB64.step_eq_execIns, hcode] at hstep
  have hfall : ∀ s1 : AVM.State, s1.pc = s.pc + 1 → s1.stk = s.stk →
      ins.isTerminator = false → DepthInv P depths maxDepth s1 := fun s1 hpc1 hstk1 hnt =>
    ⟨fi, fn, d, hfn, hd, by omega,
      by rw [hpc1]; exact progClosed_fallthrough hclosed hfn hlo hhi hcode hnt,
      by rw [hstk1]; exact hsum, by simpa [hstk1] using hstkInv⟩
  cases ins with
  | opt oi =>
    cases oi <;> simp only [execIns, execOpt, AVM.StepResult.next.injEq] at hstep <;>
      (subst hstep; exact hfall _ rfl rfl rfl)
  | amode ai =>
    cases ai <;> simp only [execIns, execAmode] at hstep <;> (split at hstep <;> cases hstep)
    all_goals exact hfall _ rfl rfl rfl
  | fbr fi' =>
    cases fi' <;> simp only [execIns, execFbr] at hstep <;>
      simp only [RB64.Instr.wf, FbrOp.wf, RB64.tgtInRange, FastInterp.tgtInRange,
        Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    all_goals
      try (split at hstep; · cases hstep)
    all_goals cases hstep
    all_goals
      refine ⟨fi, fn, d, hfn, hd, ?_, ?_, hsum, hstkInv⟩
      · dsimp only; split <;> omega
      · dsimp only; split
        · omega
        · exact progClosed_fallthrough hclosed hfn hlo hhi hcode rfl
  | core ci =>
    have hci_split : (∃ callee argBase retBase, ci = .bcall callee argBase retBase) ∨
        (∃ resBase, ci = .bret resBase) ∨
        (match ci with | .bcall _ _ _ | .bret _ => False | _ => True) := by
      cases ci <;> simp
    rcases hci_split with ⟨callee, argBase, retBase, rfl⟩ | ⟨resBase, rfl⟩ | hnocall
    · simp only [execIns, execCore] at hstep
      cases hcget : P.fns[callee.toNat]? with
      | none => rw [hcget] at hstep; cases hstep
      | some cfn =>
        rw [hcget] at hstep; cases hstep
        have hcode' : P.code[fn.entry.toNat + (s.pc - fn.entry.toNat)]? =
            some (.core (.bcall callee argBase retBase)) := by
          rw [Nat.add_sub_of_le hlo]; exact hcode
        obtain ⟨cd, hcd, hlt⟩ :=
          fnCallDepthOkAux_get fn.codeLen.toNat fn.entry.toNat (s.pc - fn.entry.toNat)
            hfnOk (by omega) callee argBase retBase hcode'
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
          obtain ⟨ci, fn', cd', h1, h2, h3, h4, h5⟩ := hstkInv k' sf hk
          exact ⟨ci, fn', cd', h1, h2, h3, h4, by simp at h5 ⊢; omega⟩
    · simp only [execIns, execCore] at hstep
      cases hstkeq : s.stk with
      | nil => rw [hstkeq] at hstep; cases hstep
      | cons sf sfs =>
        rw [hstkeq] at hstep; cases hstep
        obtain ⟨ci, cfn, cd, h1, h2, h3, h4, h5⟩ := hstkInv 0 sf (by simp [hstkeq])
        refine ⟨ci, cfn, cd, h1, h2, h3, h4, by simp [hstkeq] at h5; exact h5, fun k sf' hk => ?_⟩
        obtain ⟨ci', cfn', cd', h1', h2', h3', h4', h5'⟩ :=
          hstkInv (k + 1) sf' (by simp [hstkeq, hk])
        exact ⟨ci', cfn', cd', h1', h2', h3', h4', by simp [hstkeq] at h5' ⊢; omega⟩
    · have hnoind := fnCallDepthOkAux_no_ind fn.codeLen.toNat fn.entry.toNat
        (s.pc - fn.entry.toNat) hfnOk (by omega) ci
        (by rw [Nat.add_sub_of_le hlo]; exact hcode)
      have hno4 : isNoCall4 ci := by
        cases ci <;> first | trivial | exact hnocall | exact hnoind
      obtain ⟨hstk', hpc'⟩ := execCore_noncall_next hinsWf hno4 hstep
      rcases hpc' with ⟨hpc1, hnt⟩ | ⟨hlo', hhi'⟩
      · exact hfall s' hpc1 hstk' hnt
      · exact ⟨fi, fn, d, hfn, hd, hlo', hhi', by rw [hstk']; exact hsum,
          by simpa [hstk'] using hstkInv⟩

public theorem callDepthOk_implies_bounded {P : RB64.Prog} {entry : String}
    {entryIdx maxDepth : Nat} {depths : Array Nat} {args : List UInt64} {m : Mem 64}
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true) :
    ∀ steps, RB64DepthBound P maxDepth steps (RB64.init P entry args m) := by
  have hinv_all : ∀ steps s, DepthInv P depths maxDepth s → RB64DepthBound P maxDepth steps s := by
    intro steps
    induction steps with
    | zero =>
      intro s ⟨_, _, _, _, _, _, _, hsum, _⟩
      unfold RB64DepthBound; omega
    | succ k ih =>
      intro s hinv
      have hlen_le : s.stk.length ≤ maxDepth := by
        rcases hinv with ⟨_, _, _, _, _, _, _, hsum, _⟩; omega
      refine ⟨hlen_le, ?_⟩
      cases hst : RB64.step P s with
      | done _ _ => trivial
      | trap => trivial
      | next s' => exact ih s' (depthInv_step hwf hclosed hcok hinv hst)
  intro steps
  apply hinv_all steps
  have hcok' := hcok
  unfold callDepthOk at hcok'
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

/-! ## 5. Top-Level Soundness & `evalFuelFree` Composition (`#assert_std3`) -/

private theorem exists_pow2_ge (n : Nat) : ∃ e, n < 2 ^ e := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e + 1, ?_⟩
    rw [Nat.pow_succ]; omega

public section

/-- Any memory satisfying `MemRel mem' m'` preserves every output byte written into `m'` at
`[inLen .. inLen + outLen)`. -/
theorem memRel_outBytes_eq {mem' : List Nat} {m' : Mem 64} {inLen outLen : Nat}
    {outBytes : List UInt8}
    (hmem : MemRel mem' m')
    (hlen : outBytes.length = outLen)
    (hin : inLen + outLen ≤ mem'.length)
    (hget : ∀ i, i < outLen → m'.get? (BitVec.ofNat 64 (inLen + i)) = outBytes[i]?) :
    encodeBytesNat ((mem'.drop inLen).take outLen) =
      encodeBytesNat (outBytes.map UInt8.toNat) := by
  have hlen1 : ((mem'.drop inLen).take outLen).length = outLen := by
    rw [List.length_take, List.length_drop]; omega
  have hle_eq : ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ i, i < xs.length → nthNat xs i % 256 = nthNat ys i % 256) →
      littleEndianNat xs = littleEndianNat ys := by
    intro xs
    induction xs with
    | nil => intro ys hl _; cases ys; rfl; simp at hl
    | cons x xs ih =>
      intro ys hl hpt
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        simp only [littleEndianNat]
        have h0 := hpt 0 (by simp)
        simp only [nthNat] at h0
        rw [h0, ih ys (by simp at hl; omega) (fun i hi => by
          have := hpt (i + 1) (by simp; omega); simpa [nthNat] using this)]
  unfold encodeBytesNat
  rw [hlen1, List.length_map, hlen]
  congr 1
  apply hle_eq
  · rw [hlen1, List.length_map, hlen]
  · intro i hi
    rw [hlen1] at hi
    have hgi := hget i hi
    rw [List.getElem?_eq_getElem (by omega : i < outBytes.length)] at hgi
    obtain ⟨_, hbyte⟩ := hmem.2 (BitVec.ofNat 64 (inLen + i)) outBytes[i] hgi
    have hlt64 : inLen + i < 2 ^ 64 := by
      have := hmem.1; unfold maxArenaLen at this; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hbyte
    have hnthL : nthNat ((mem'.drop inLen).take outLen) i = nthNat mem' (inLen + i) := by
      rw [nthNat_eq_getD, nthNat_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hi, List.getElem?_drop]
    have hnthR : nthNat (outBytes.map UInt8.toNat) i = outBytes[i].toNat := by
      rw [nthNat_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < outBytes.length), Option.map_some,
        Option.getD_some]
    rw [hnthL, hnthR, hbyte]
    exact (Nat.mod_eq_of_lt outBytes[i].toBitVec.isLt).symm

/-- **Linear-Fuel Depth-Bounded `RB64 -> LQB0` Forward Soundness**: exports the exact linear
`LQB0` fuel bound (`fuel' ≤ 9 * steps + 1`) directly, without inflating to `2 ^ e`, so callers
with `9 * steps + 1 < 2 ^ 64` can immediately discharge `CoreVmDom` (`fuel' < u64Mod`). -/
theorem lowerRB64_sound_bounded_fuel {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hdb : RB64DepthBound P maxDepth steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen)
        (initArenaMem inBuf inLen outLen scrLen)))
    (hrun : RB64.run P steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen)
        (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' fuel',
      fuel' ≤ 9 * steps + 1 ∧
      res = [rc] ∧
      MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨ei, st0, hwf, hclosed, _, hei_lt, houtEq, _, hfnAll, hinit, hrel0⟩ :=
    initState_rel hlow hsz hin harena
  obtain ⟨rc, k, mem', hk, hres, hmem', hsteps⟩ :=
    lowerRun_sim hwf hclosed hei_lt hfnAll steps hrel0 hdb hrun
  have hrunK : runSteps m0 (k + 1) st0 = .ok (rc.toNat, mem') := hsteps 1 (Nat.le_refl 1)
  have hmod : runSafeMod0 m0 inBuf scrLen (k + 1) =
      .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
    unfold runSafeMod0
    rw [hinit]; dsimp only; rw [hrunK, houtEq]
  have hlqb : runSafeLqb0 (encodeMod0 m0) inBuf scrLen (k + 1) =
      .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
    unfold runSafeLqb0
    rw [lowerRB64_roundtrip hlow]
    exact hmod
  exact ⟨rc, mem', k + 1, by omega, hres, hmem', hmod, hlqb⟩

/-- **Linear-Fuel Acyclic `RB64 -> LQB0` Soundness**: discharges `RB64DepthBound` statically via
`callDepthOk` while preserving the exact linear `fuel' ≤ 9 * steps + 1` bound. -/
theorem lowerRB64_sound_acyclic_fuel {P : RB64.Prog} {entry : String}
    {entryIdx outLen maxDepth : Nat}
    {depths : Array Nat} {m0 : FlatMod0} {inBuf inLen scrLen steps : Nat}
    {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0)
    (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hrun : RB64.run P steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen)
        (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' fuel',
      fuel' ≤ 9 * steps + 1 ∧
      res = [rc] ∧
      MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨ei', _, hwf, hclosed, hfind', _, _, _, _, _, _⟩ := initState_rel hlow hsz hin harena
  rw [hfind] at hfind'; cases hfind'
  exact lowerRB64_sound_bounded_fuel hlow hsz hin harena
    (callDepthOk_implies_bounded hwf hclosed hfind hcok steps) hrun

/-- **Linear-Fuel `CoreVmDom` Discharge for `lowerRB64`**: whenever `RB64.run` terminates in
`steps` with `9 * steps + 1 < 2 ^ 64`, the compiled `LQB0` module satisfies `CoreVM`'s 64-bit
fuel domain (`∃ fuel < u64Mod, (runSafeLqb0 ... fuel).isOk = true`). -/
theorem lowerRB64_coreVmDom_of_acyclic {P : RB64.Prog} {entry : String}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0)
    (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hsteps64 : 9 * steps + 1 < u64Mod)
    (hrun : RB64.run P steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen)
        (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ fuel, fuel < u64Mod ∧ (runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel).isOk = true := by
  obtain ⟨_, _, fuel', hfle, _, _, _, hlqb⟩ :=
    lowerRB64_sound_acyclic_fuel hlow hfind hcok hsz hin harena hrun
  exact ⟨fuel', Nat.lt_of_le_of_lt hfle hsteps64, by rw [hlqb]; rfl⟩

/-- **Depth-Bounded `RB64 -> LQB0` Forward Soundness**: if `lowerRB64` succeeds and `RB64.run`
terminates within `maxDepth` call depth, then `runSafeMod0` and `runSafeLqb0 (encodeMod0 m0)`
return the exact same `(rc, outBuf)` at some power-of-2 fuel `2 ^ e`. -/
theorem lowerRB64_sound_bounded {P : RB64.Prog} {entry : String} {outLen maxDepth : Nat}
    {m0 : FlatMod0} {inBuf inLen scrLen steps : Nat} {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hdb : RB64DepthBound P maxDepth steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen)
        (initArenaMem inBuf inLen outLen scrLen)))
    (hrun : RB64.run P steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen)
        (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' e,
      res = [rc] ∧
      MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨ei, st0, hwf, hclosed, _, hei_lt, houtEq, _, hfnAll, hinit, hrel0⟩ :=
    initState_rel hlow hsz hin harena
  obtain ⟨rc, k, mem', _, hres, hmem', hsteps⟩ :=
    lowerRun_sim hwf hclosed hei_lt hfnAll steps hrel0 hdb hrun
  obtain ⟨e, he⟩ := exists_pow2_ge k
  have hrunE : runSteps m0 (2 ^ e) st0 = .ok (rc.toNat, mem') := by
    have h1 : 1 ≤ 2 ^ e - k := by omega
    have h2 : k + (2 ^ e - k) = 2 ^ e := by omega
    simpa [h2] using hsteps (2 ^ e - k) h1
  have hmod : runSafeMod0 m0 inBuf scrLen (2 ^ e) =
      .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
    unfold runSafeMod0
    rw [hinit]; dsimp only; rw [hrunE, houtEq]
  have hlqb : runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) =
      .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
    unfold runSafeLqb0
    rw [lowerRB64_roundtrip hlow]
    exact hmod
  exact ⟨rc, mem', e, hres, hmem', hmod, hlqb⟩

/-- **Acyclic `RB64 -> LQB0` Soundness**: discharges `RB64DepthBound` statically via
`callDepthOk`. -/
theorem lowerRB64_sound_acyclic {P : RB64.Prog} {entry : String} {entryIdx outLen maxDepth : Nat}
    {depths : Array Nat} {m0 : FlatMod0} {inBuf inLen scrLen steps : Nat}
    {res : List UInt64} {m' : Mem 64}
    (hlow : lowerRB64 P entry outLen maxDepth = some m0)
    (hfind : P.findFn entry = some entryIdx)
    (hcok : callDepthOk P entryIdx maxDepth depths = true)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hrun : RB64.run P steps
      (RB64.init P entry (abiArgs6 inLen outLen scrLen)
        (initArenaMem inBuf inLen outLen scrLen)) = .done res m') :
    ∃ rc mem' e,
      res = [rc] ∧
      MemRel mem' m' ∧
      runSafeMod0 m0 inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨ei', _, hwf, hclosed, hfind', _, _, _, _, _, _⟩ := initState_rel hlow hsz hin harena
  rw [hfind] at hfind'; cases hfind'
  exact lowerRB64_sound_bounded hlow hsz hin harena
    (callDepthOk_implies_bounded hwf hclosed hfind hcok steps) hrun

/-- **End-to-End `LeanQbe Module -> QbeToRB64 -> Accel.FlatMod0 -> runSafeLqb0` Soundness**:
any acyclic LeanQbe 6-register linear-memory checker compiled via `QbeToRB64.compileModule` and
`lowerRB64` agrees bit-for-bit with `InterpSpec.runSafeLqb0`. -/
theorem compileQbeToLqb0_sound_acyclic {M : LeanQbe.T.Module} {R : RB64.Prog} {g : Fn}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen fuel : Nat} {args : Tup Val g.as} {res : Tup Val g.rs} {m' : Mem 64}
    (hcomp : QbeToRB64.compileModule M = .ok R)
    (hlow : lowerRB64 R g.name outLen maxDepth = some m0)
    (hfind : R.findFn g.name = some entryIdx)
    (hcok : callDepthOk R entryIdx maxDepth depths = true)
    (hg : g ∈ M.fns)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hargs : encTup args = abiArgs6 inLen outLen scrLen)
    (hinterp : interpFn M fuel g args (initArenaMem inBuf inLen outLen scrLen) = .ok res m') :
    ∃ rc mem' e,
      encTup res = [rc] ∧
      MemRel mem' m' ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e) =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨steps, hrb⟩ := compileModule_sound hcomp hg hinterp
  rw [hargs] at hrb
  obtain ⟨rc, mem', e, hres, hmem', _, hlqb⟩ :=
    lowerRB64_sound_acyclic hlow hfind hcok hsz hin harena hrb
  exact ⟨rc, mem', e, hres, hmem', hlqb⟩

/-- **Linear-Fuel End-to-End `LeanQbe Module -> QbeToRB64 -> Accel.FlatMod0 -> runSafeLqb0`
Soundness**: avoids power-of-2 inflation and exports exact `fuel'` directly. -/
theorem compileQbeToLqb0_sound_acyclic_fuel {M : LeanQbe.T.Module} {R : RB64.Prog} {g : Fn}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen fuel : Nat} {args : Tup Val g.as} {res : Tup Val g.rs} {m' : Mem 64}
    (hcomp : QbeToRB64.compileModule M = .ok R)
    (hlow : lowerRB64 R g.name outLen maxDepth = some m0)
    (hfind : R.findFn g.name = some entryIdx)
    (hcok : callDepthOk R entryIdx maxDepth depths = true)
    (hg : g ∈ M.fns)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hargs : encTup args = abiArgs6 inLen outLen scrLen)
    (hinterp : interpFn M fuel g args (initArenaMem inBuf inLen outLen scrLen) = .ok res m') :
    ∃ rc mem' fuel',
      encTup res = [rc] ∧
      MemRel mem' m' ∧
      runSafeLqb0 (encodeMod0 m0) inBuf scrLen fuel' =
        .ok (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨steps, hrb⟩ := compileModule_sound hcomp hg hinterp
  rw [hargs] at hrb
  obtain ⟨rc, mem', fuel', _, hres, hmem', _, hlqb⟩ :=
    lowerRB64_sound_acyclic_fuel hlow hfind hcok hsz hin harena hrb
  exact ⟨rc, mem', fuel', hres, hmem', hlqb⟩

/-- **End-to-End `LeanQbe Module -> evalFuelFree` Soundness (Proof-Irrelevant)**:
composes `compileQbeToLqb0_sound_acyclic` with `EvalFuelFree.evalFuelFree_eq_of_runSafe`,
yielding exact equality for ANY fuel-termination proof `h`. -/
theorem compileQbeToLqb0_evalFuelFree_acyclic {M : LeanQbe.T.Module} {R : RB64.Prog} {g : Fn}
    {entryIdx outLen maxDepth : Nat} {depths : Array Nat} {m0 : FlatMod0}
    {inBuf inLen scrLen fuel : Nat} {args : Tup Val g.as} {res : Tup Val g.rs} {m' : Mem 64}
    (hcomp : QbeToRB64.compileModule M = .ok R)
    (hlow : lowerRB64 R g.name outLen maxDepth = some m0)
    (hfind : R.findFn g.name = some entryIdx)
    (hcok : callDepthOk R entryIdx maxDepth depths = true)
    (hg : g ∈ M.fns)
    (hsz : sizedBytesLen? inBuf = some inLen)
    (hin : inLen ≤ maxBufLen) (harena : inLen + outLen + scrLen ≤ maxArenaLen)
    (hargs : encTup args = abiArgs6 inLen outLen scrLen)
    (hinterp : interpFn M fuel g args (initArenaMem inBuf inLen outLen scrLen) = .ok res m') :
    ∃ rc mem',
      (∃ e, (runSafeLqb0 (encodeMod0 m0) inBuf scrLen (2 ^ e)).isOk) ∧
      encTup res = [rc] ∧
      MemRel mem' m' ∧
      ∀ h', evalFuelFree (encodeMod0 m0) inBuf scrLen h' =
        (rc.toNat, encodeBytesNat ((mem'.drop inLen).take outLen)) := by
  obtain ⟨rc, mem', e, hres, hmem', hlqb⟩ :=
    compileQbeToLqb0_sound_acyclic hcomp hlow hfind hcok hg hsz hin harena hargs hinterp
  refine ⟨rc, mem', ⟨e, by rw [hlqb]; rfl⟩, hres, hmem', fun h' => ?_⟩
  exact evalFuelFree_eq_of_runSafe hlqb h'

end

/-! ## 6. Axiom Hygiene Guards (`<= std3`) -/

#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_headerOk
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_encodable
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_roundtrip
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.callDepthOk_implies_bounded
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.memRel_outBytes_eq
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_bounded_fuel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_acyclic_fuel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_coreVmDom_of_acyclic
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_bounded
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.lowerRB64_sound_acyclic
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.compileQbeToLqb0_sound_acyclic_fuel
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.compileQbeToLqb0_sound_acyclic
#assert_std3 LeanQbe.T.Examples.LeanKernel.Accel.FromRB64.compileQbeToLqb0_evalFuelFree_acyclic

end LeanQbe.T.Examples.LeanKernel.Accel.FromRB64
