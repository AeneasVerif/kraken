/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64VM
public import LeanQbe.T.FastInterp.VM

/-!
# Pack64 Verified Live Refinement & Kernel VM Wire Soundness (`LeanQbe.T.FastInterp.Pack64Lemmas`)

Establishes multi-step functional refinement (`≤ std3`, zero `unsafe`, zero kernel unfolding)
between the packed 8-byte `ByteArray` VM (`runPackedLoop` / `runPackedSafe` with pre-scaled
`pcByte = pc * 8`, single-bundle 6-arg `CallBank`, dirty-frame reuse gated by
`Fuse.checkProgLiveEntry`, STLF-free `K=32` superinstructions, and macro-kernel opcodes
`128 = LimbKernel` and `129 = NatDivKernel`) and the reference semantics (`VM.runSafeSlow` /
`VM.runSafe` / `AVM` via `PackStateRel` + `FrameLiveRel`).

Also re-exports the flat-`ByteArray` `LimbKernel` VM wire soundness theorems
(`execLimbKernelHi_refines_frame`, `limbKernel_hi_avm_equiv`, `stepPackLimb_sound`) and
`NatDivKernel` soundness (`stepPackNatDiv_sound`) via `Pack64VM`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Translation-Validator & Side-Table Re-Exports -/

/-- Re-export of translation-validator soundness: every `pc < P.code.size` decodes back to
`P.code[pc]`, and `checkMeta P pp = true` (including `pp.fns = P.fns`, validated `pp.limbs`, and
the unconditional uninit-entry liveness gate). -/
public theorem pack_checkPacked_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) :
    checkMeta P pp = true ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size),
        decodePacked pp pc = some (P.code[pc]'hpc) :=
  checkPacked_sound hchk

/-! ## 2. `PackStateRel` / `FrameLiveRel` Multi-Step Refinement Against `VM.runSafeSlow` -/

/-- Liveness-gated refinement between abstract `AVM.State` `a` and concrete `CallBank` config `c`,
connecting `LiveStateRel` (`FrameLiveAgree`) and `FrameRel` into `FrameLiveRel` for dirty frames. -/
@[expose] public def AVMStateLiveRel (P : Prog) (a : AVM.State) (c : BankCfg) : Prop :=
  ∃ s : VM.State,
    LiveStateRel P s c ∧
    a.pc = s.pc.toNat ∧
    MemRefines s.mem a.mem ∧
    a.retCount = s.retCount.toNat ∧
    ∃ (idx : Nat) (hidx : idx < P.fns.size),
      P.fns[idx].entry.toNat ≤ s.pc.toNat ∧
      s.pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ∧
      FrameRel P.fns[idx].numSlots a.frame s.hi ∧
      FrameLiveRel P.fns[idx].numSlots
        (fnLiveRow P idx (s.pc.toNat - P.fns[idx].entry.toNat)) a.frame c.hi

/-- Lift `LiveStateRel P s c` + `FrameRel` directly to `AVMStateLiveRel` via
`FrameLiveRel.of_frameRel_agree`. -/
public theorem AVMStateLiveRel.of_liveStateRel {P : Prog} {a : AVM.State} {s : VM.State}
    {c : BankCfg} (hlive : LiveStateRel P s c)
    (hpc : a.pc = s.pc.toNat) (hmem : MemRefines s.mem a.mem)
    (hrc : a.retCount = s.retCount.toNat)
    (hfrel : ∀ (idx : Nat) (hidx : idx < P.fns.size),
      P.fns[idx].entry.toNat ≤ s.pc.toNat →
      s.pc.toNat < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat →
      FrameRel P.fns[idx].numSlots a.frame s.hi) :
    AVMStateLiveRel P a c := by
  rcases hlive with ⟨hpcB, hmemB, hrcB, hokB, hstkB, idx, hidx, hge, hlt, hfn_rc, hag⟩
  refine ⟨s, ⟨hpcB, hmemB, hrcB, hokB, hstkB, idx, hidx, hge, hlt, hfn_rc, hag⟩,
    hpc, hmem, hrc, idx, hidx, hge, hlt, hfrel idx hidx hge hlt,
    FrameLiveRel.of_frameRel_agree (hfrel idx hidx hge hlt) hag⟩

private theorem runPackedCleanLoop_refines_runSafeSlow_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) :
    ∀ (n : Nat) (s : VM.State),
      VM.SafeHaltsIn P n s →
      ∀ (hs : VM.SafeHalts P s),
        runPackedCleanLoop P pp hchk s.pc s.hi s.mem s.stk s.retCount hs =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hn hs
    cases s with
    | mk pc hi mem stk retCount =>
      rw [runPackedCleanLoop]
      dsimp only
      have hclEq := cleanStepWord_eq P pp hchk pc hi mem stk retCount hs.safeStep
      split
      · next rs mem' heq =>
        have hss := hclEq.symm.trans heq
        conv => rhs; rw [VM.runSafeSlow]
        split
        · next rs1 mem1 heq1 => cases heq1.symm.trans hss; rfl
        · next _ _ _ _ _ heq1 => cases heq1.symm.trans hss
      · next s' heq =>
        have hss := hclEq.symm.trans heq
        obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs.safeStep hss
        exact (ih m (Nat.lt_succ_self m) s' hm (hs.next hss)).trans
          (runSafeSlow_next_eq hs (hs.next hss) hss)

private theorem runPackedCleanLoop_mem_size (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) :
    ∀ (n : Nat) (s : VM.State),
      VM.SafeHaltsIn P n s →
      ∀ (hs : VM.SafeHalts P s),
        (runPackedCleanLoop P pp hchk s.pc s.hi s.mem s.stk s.retCount hs).2.size = s.mem.size := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hn hs
    cases s with
    | mk pc hi mem stk retCount =>
      rw [runPackedCleanLoop]
      dsimp only
      have hclEq := cleanStepWord_eq P pp hchk pc hi mem stk retCount hs.safeStep
      have hmsz := VM.stepSafe_mem_size P ⟨pc, hi, mem, stk, retCount⟩ hs.safeStep
      split
      · next rs mem' heq =>
        rw [hclEq.symm.trans heq] at hmsz; exact hmsz
      · next s' heq =>
        have hss := hclEq.symm.trans heq
        rw [hss] at hmsz
        obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs.safeStep hss
        exact (ih m (Nat.lt_succ_self m) s' hm (hs.next hss)).trans hmsz

private theorem runPackedLoop_refines_runSafeSlow_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (s : VM.State) (pcByte pc : USize) (hi mem : ByteArray) (bank : CallBank),
      pcByte = pc * 8 →
      (hn : VM.SafeHaltsIn P n s) →
      PackStateRel P s ⟨pc, hi, mem, bank⟩ →
      ∀ (hs : VM.SafeHalts P s) (inv : PackLoopInv env w pcByte hi mem bank),
        runPackedLoop env w pcByte hi mem bank inv =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s pcByte pc hi mem bank hpcB hn hsr hs inv
    rw [runPackedLoop]
    dsimp only
    have hc : PackHaltsByte P pcByte hi mem bank := ⟨pc, n, hpcB, s, hn, hsr⟩
    have hspec := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hc inv
    have hBank : ∀ (out : BankOut)
        (hsp : ∀ P' pp', checkPacked P' pp' = true → env = mkPackEnv pp' → w = pp'.words →
          PackHaltsByte P' pcByte hi mem bank → PackStepSpec P' pcByte hi mem bank out),
        dispatchBankOut env w pcByte hi mem bank inv out hsp
          (fun pcByte' hi' mem' bank' inv' _hlt =>
            runPackedLoop env w pcByte' hi' mem' bank' inv') =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
      intro out hsp
      have ho := hsp P pp hchk henv hw hc
      cases out with
      | done rs mem' => exact (ho pc n s hpcB hn hsr).1
      | next pcByte' hi' mem' bank' =>
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', _, hrun⟩ := ho pc n s hpcB hn hsr
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' ⟨m, hm⟩ _).trans hrun
    split
    · next rs mem' heq =>
      rw [heq] at hspec
      exact (hspec pc n s hpcB hn hsr).1
    · next pcByte' hi' mem' bank' heq =>
      rw [heq] at hspec
      obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', _, hrun⟩ := hspec pc n s hpcB hn hsr
      exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' ⟨m, hm⟩ _).trans hrun
    · next pcNext heq =>
      rw [heq] at hspec
      rcases CallBank.execCallFastByteCPS_eq env.fns env.stackActive (packLoopInv_stackActive inv)
          pcByte pcNext hspec.1 hi bank _ _ _ _ _ _ _ _ _ _ _ _ with hEq | hEq
      · rw [hEq]; exact hBank _ _
      · rw [hEq]
        have hm := (checkPacked_sound hchk).1
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
        have hp := packLoopInv_props inv
        have hz : w.size < packWordsLimit := hp.2.2.2.1
        have hf : pcByte.toNat + 8 ≤ w.size := hspec.2.1
        have hOp : pb0 w hf = 70 := hspec.2.2
        have hcall : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0⟩
            ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
            (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
          let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
          cast_hins (dec_op70 hOp hdec) hins
        have hcallSpec : PackStepSpec P pcByte hi mem bank
            (.next ((CallBank.execCallSp env.fns env.fnStackBytes (pcByte >>> 3) hi bank
              (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
              hp.2.1 hp.2.2.1 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2).1 <<< 3)
              (CallBank.execCallSp env.fns env.fnStackBytes (pcByte >>> 3) hi bank
                (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
                hp.2.1 hp.2.2.1 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2).2.1
              mem
              (CallBank.execCallSp env.fns env.fnStackBytes (pcByte >>> 3) hi bank
                (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
                hp.2.1 hp.2.2.1 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2).2.2) := by
          refine PackStepSpec.of_packedStepRel fun pc0 hpcEq hc0 => ?_
          have hpcSame : pc0 = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc0.hpc]
          subst hpcSame
          refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0, ?_, PackedStepRel.one hc0 _ rfl⟩
          have hdec : decodeWord w env.consts env.cold pcByte hf hz =
              some (P.code.uget (pcByte >>> 3) hc0.hpc) := by
            subst henv; exact decodeBase_of_op_byte hchk hw hc0.hpc hpcEq hf hOp rfl
          have h := dec_op70 hOp hdec
          have hcall' := cast_hins h hc0.hins
          rw [stepBank_of_instr_eq hc0 h hcall']
          dsimp only [bankOutToByte, stepBankAux, isCallOrRet]
          simp only [Bool.true_eq_false, ↓reduceDIte]
          have hce := execCallSp_congr_fns hfns hfsb
            (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
            hc0.hhi hc0.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
            hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
          rw [hce]
        obtain ⟨pc', m, s', hm', hpcB', hmn, hsr', _, hrun⟩ := hcallSpec pc n s hpcB hn hsr
        exact (ih m hmn s' _ pc' _ mem _ hpcB' hm' hsr' ⟨m, hm'⟩ _).trans hrun
    · next pcNext heq =>
      rw [heq] at hspec; exact hBank _ _
    · next pcNext heq =>
      rw [heq] at hspec
      rcases CallBank.execRetFastByteCPS_eq (fns := env.fns) (fnStackBytes := env.fnStackBytes)
          (pcByte := pcByte) hi mem bank _ _ _ _ _ _ _ with
        hEq | ⟨pcByte', hi', mem', bank', hEx, hEq⟩
      · rw [hEq]; exact hBank _ _
      · rw [hEq]
        obtain ⟨pc', rfl, hRetEq⟩ := hEx
        have hm := (checkPacked_sound hchk).1
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
        have hp := packLoopInv_props inv
        have hz : w.size < packWordsLimit := hp.2.2.2.1
        have hf : pcByte.toNat + 8 ≤ w.size := hspec.2.1
        have hOp : pb0 w hf = 68 := hspec.2.2
        have hret : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0⟩
            ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
            (.ret (ps1 w pcByte hf hz)) :=
          let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
          cast_hins (dec_op68 hOp hdec) hins
        have hretSpec : PackStepSpec P pcByte hi mem bank (.next (pc' <<< 3) hi' mem' bank') := by
          refine PackStepSpec.of_packedStepRel fun pc0 hpcEq hc0 => ?_
          have hpcSame : pc0 = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc0.hpc]
          subst hpcSame
          refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0, ?_, PackedStepRel.one hc0 _ rfl⟩
          have hdec : decodeWord w env.consts env.cold pcByte hf hz =
              some (P.code.uget (pcByte >>> 3) hc0.hpc) := by
            subst henv; exact decodeBase_of_op_byte hchk hw hc0.hpc hpcEq hf hOp rfl
          have h := dec_op68 hOp hdec
          rw [stepBank_of_instr_eq hc0 h (cast_hins h hc0.hins)]
          dsimp only [stepBankAux, isCallOrRet]
          simp only [Bool.true_eq_false, ↓reduceDIte]
          have hre := execRetSp_congr hfns hfsb (pcByte >>> 3) hi mem bank
            (ps1 w pcByte hf hz) hc0.hhi hc0.hbank hret.1 hret.1 hret.2 hret.2
          rw [← hre, hRetEq]; rfl
        obtain ⟨pc1, m, s', hm', hpcB', hmn, hsr', _, hrun⟩ := hretSpec pc n s hpcB hn hsr
        exact (ih m hmn s' (pc' <<< 3) pc1 hi' mem' bank' hpcB' hm' hsr' ⟨m, hm'⟩ _).trans hrun
    · next pcNext heq =>
      rw [heq] at hspec
      have hsub : pcNext - 8 = pcByte := hspec.1 ▸ pack_pcNext_sub8 pcByte
      rcases stepPackLimbStdKNext_spec hchk env henv w hw pcNext hi mem bank
          (hsub.symm ▸ hc) (hsub.symm ▸ inv) (hsub.symm ▸ hspec.2) _ with
        ⟨rs, mem', hkSpec, hkEq⟩ | ⟨pcByte', hi', mem', bank', inv', hlt, hkSpec, hkEq⟩
      · rw [hkEq]
        rw [hsub] at hkSpec
        exact (hkSpec pc n s hpcB hn hsr).1
      · rw [hkEq]
        rw [hsub] at hkSpec
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', _, hrun⟩ := hkSpec pc n s hpcB hn hsr
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' ⟨m, hm⟩ inv').trans hrun
    · next pcNext heq =>
      rw [heq] at hspec; exact hBank _ _

/-- Multi-step refinement between `runPackedLoop` (over pre-scaled `pcByte = pc * 8`, `CallBank` +
dirty-frame reuse, chain-validated superops, and `StdKernel`) and `VM.runSafeSlow`. -/
public theorem runPackedLoop_refines_runSafeSlow (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words)
    {s : VM.State} {pcByte pc : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpcB : pcByte = pc * 8)
    (hsr : PackStateRel P s ⟨pc, hi, mem, bank⟩)
    (hs : VM.SafeHalts P s)
    (inv : PackLoopInv env w pcByte hi mem bank) :
    runPackedLoop env w pcByte hi mem bank inv =
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  obtain ⟨n, hn⟩ := hs
  exact runPackedLoop_refines_runSafeSlow_in P pp hchk env henv w hw n s pcByte pc hi mem bank
    hpcB hn hsr ⟨n, hn⟩ inv

/-- Unconditional multi-step refinement between `runPackedSafe` and the reference spec
`VM.runSafeSlow` (no `< 2^40` memory cap needed). -/
public theorem runPackedSafe_refines_runSafeSlow (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runPackedSafe P pp hchk pc _lo hi mem stk retCount h =
    VM.runSafeSlow P pc hi mem stk retCount h := by
  unfold runPackedSafe
  dsimp only
  cases stk with
  | nil =>
    dsimp only
    split
    · next idx hfn =>
      let sp0 := pp.initSp pc []
      have hm := (checkPacked_sound hchk).1
      have hds := checkMeta_progLiveGate hm
      have hgate : ProgLiveGate P :=
        ⟨hds.1, by rw [← progClosed_eq_closed P]; exact hds.2.1, hds.2.2⟩
      have hfi := findEntryFnIdx_sound pp.fns.size hfn
      have hfns_eq := checkMeta_fns_eq hm
      have hrel : PackStateRel P ⟨pc, hi, mem, [], retCount⟩
          ⟨pc, hi, mem, CallBank.initEmpty retCount sp0⟩ :=
        ⟨bankSpRel_of_initEmpty hm pc hi mem retCount, hgate,
          LiveStateRel.of_init_empty hgate (hfns_eq ▸ hfi.1)
            (by simpa [hfns_eq] using hfi.2.1)
            (by simpa [hfns_eq] using hfi.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.2)
            h.safeStep.hhi sp0⟩
      exact runPackedLoop_refines_runSafeSlow P pp hchk
        (mkPackEnv pp) rfl pp.words rfl
        (pack_pc_shl3_u pc) hrel h _
    · obtain ⟨n, hn⟩ := h
      exact runPackedCleanLoop_refines_runSafeSlow_in P pp hchk n
        ⟨pc, hi, mem, [], retCount⟩ hn ⟨n, hn⟩
  | cons s0 rest =>
    dsimp only
    obtain ⟨n, hn⟩ := h
    exact runPackedCleanLoop_refines_runSafeSlow_in P pp hchk n
      ⟨pc, hi, mem, s0 :: rest, retCount⟩ hn ⟨n, hn⟩

/-- Multi-step refinement between `runPackedSafe` and `VM.runSafeSlow` (compatibility signature). -/
public theorem runPackedSafe_refines_runSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) (_h40 : mem.size < 2 ^ 40) :
    runPackedSafe P pp hchk pc lo hi mem stk retCount h =
    VM.runSafeSlow P pc hi mem stk retCount h :=
  runPackedSafe_refines_runSafeSlow P pp hchk pc lo hi mem stk retCount h

/-- Exact observational equality between `runPackedSafe` and `VM.runSafe` (derived cleanly via
`PackStateRel` refinement against `VM.runSafeSlow`, never referencing `VM.runSafeLoop`). -/
public theorem runPackedSafe_eq_runSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) (_h40 : mem.size < 2 ^ 40) :
    runPackedSafe P pp hchk pc lo hi mem stk retCount h =
    VM.runSafe P pc lo hi mem stk retCount h := by
  rw [runPackedSafe_refines_runSafeSlow P pp hchk pc lo hi mem stk retCount h,
    ← VM.runSafe_eq_slow P pc lo hi mem stk retCount h]

/-- Unconditional observational soundness of `runPackedSafe` against `VM.runSafe` (`≤ std3`). -/
public theorem Pack64VM.runPackedSafe_sound (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runPackedSafe P pp hchk pc lo hi mem stk retCount h =
    VM.runSafe P pc lo hi mem stk retCount h := by
  rw [runPackedSafe_refines_runSafeSlow P pp hchk pc lo hi mem stk retCount h,
    ← VM.runSafe_eq_slow P pc lo hi mem stk retCount h]

/-- Runtime `UInt64`-guard variant of `runPackedSafe_eq_runSafe` matching `Entry.lean`. -/
public theorem runPackedSafe_eq_runSafe_u64 (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩)
    (hlt : mem.size.toUInt64 < (0x10000000000 : UInt64)) :
    runPackedSafe P pp hchk pc lo hi mem stk retCount h =
    VM.runSafe P pc lo hi mem stk retCount h :=
  runPackedSafe_eq_runSafe P pp hchk pc lo hi mem stk retCount h
    (VM.mem_lt_2p40_of_size_u64 h.safeStep.hmem hlt)

private theorem runPackedLoop_mem_size_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = mkPackEnv pp)
    (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (s : VM.State) (pcByte pc : USize) (hi mem : ByteArray) (bank : CallBank),
      pcByte = pc * 8 →
      (hn : VM.SafeHaltsIn P n s) →
      PackStateRel P s ⟨pc, hi, mem, bank⟩ →
      ∀ (inv : PackLoopInv env w pcByte hi mem bank),
        (runPackedLoop env w pcByte hi mem bank inv).2.size = mem.size := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s pcByte pc hi mem bank hpcB hn hsr inv
    rw [runPackedLoop]
    dsimp only
    have hc : PackHaltsByte P pcByte hi mem bank := ⟨pc, n, hpcB, s, hn, hsr⟩
    have hspec := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hc inv
    have hBank : ∀ (out : BankOut)
        (hsp : ∀ P' pp', checkPacked P' pp' = true → env = mkPackEnv pp' → w = pp'.words →
          PackHaltsByte P' pcByte hi mem bank → PackStepSpec P' pcByte hi mem bank out),
        (dispatchBankOut env w pcByte hi mem bank inv out hsp
          (fun pcByte' hi' mem' bank' inv' _hlt =>
            runPackedLoop env w pcByte' hi' mem' bank' inv')).2.size = mem.size := by
      intro out hsp
      have ho := hsp P pp hchk henv hw hc
      cases out with
      | done rs mem' => exact (ho pc n s hpcB hn hsr).2
      | next pcByte' hi' mem' bank' =>
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', hsz', _⟩ := ho pc n s hpcB hn hsr
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' _).trans hsz'
    split
    · next rs mem' heq =>
      rw [heq] at hspec
      exact (hspec pc n s hpcB hn hsr).2
    · next pcByte' hi' mem' bank' heq =>
      rw [heq] at hspec
      obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', hsz', _⟩ := hspec pc n s hpcB hn hsr
      exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' _).trans hsz'
    · next pcNext heq =>
      rw [heq] at hspec
      rcases CallBank.execCallFastByteCPS_eq env.fns env.stackActive (packLoopInv_stackActive inv)
          pcByte pcNext hspec.1 hi bank _ _ _ _ _ _ _ _ _ _ _ _ with hEq | hEq
      · rw [hEq]; exact hBank _ _
      · rw [hEq]
        have hm := (checkPacked_sound hchk).1
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
        have hp := packLoopInv_props inv
        have hz : w.size < packWordsLimit := hp.2.2.2.1
        have hf : pcByte.toNat + 8 ≤ w.size := hspec.2.1
        have hOp : pb0 w hf = 70 := hspec.2.2
        have hcall : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0⟩
            ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
            (.call (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)) :=
          let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
          cast_hins (dec_op70 hOp hdec) hins
        have hcallSpec : PackStepSpec P pcByte hi mem bank
            (.next ((CallBank.execCallSp env.fns env.fnStackBytes (pcByte >>> 3) hi bank
              (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
              hp.2.1 hp.2.2.1 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2).1 <<< 3)
              (CallBank.execCallSp env.fns env.fnStackBytes (pcByte >>> 3) hi bank
                (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
                hp.2.1 hp.2.2.1 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2).2.1
              mem
              (CallBank.execCallSp env.fns env.fnStackBytes (pcByte >>> 3) hi bank
                (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
                hp.2.1 hp.2.2.1 hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2).2.2) := by
          refine PackStepSpec.of_packedStepRel fun pc0 hpcEq hc0 => ?_
          have hpcSame : pc0 = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc0.hpc]
          subst hpcSame
          refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0, ?_, PackedStepRel.one hc0 _ rfl⟩
          have hdec : decodeWord w env.consts env.cold pcByte hf hz =
              some (P.code.uget (pcByte >>> 3) hc0.hpc) := by
            subst henv; exact decodeBase_of_op_byte hchk hw hc0.hpc hpcEq hf hOp rfl
          have h := dec_op70 hOp hdec
          have hcall' := cast_hins h hc0.hins
          rw [stepBank_of_instr_eq hc0 h hcall']
          dsimp only [bankOutToByte, stepBankAux, isCallOrRet]
          simp only [Bool.true_eq_false, ↓reduceDIte]
          have hce := execCallSp_congr_fns hfns hfsb
            (pcByte >>> 3) hi bank (pimm w pcByte hf hz) (ps1 w pcByte hf hz) (ps2 w pcByte hf hz)
            hc0.hhi hc0.hbank hcall.1 (hcall.2 hcall.1).1 (hcall.2 hcall.1).2
            hcall'.1 (hcall'.2 hcall'.1).1 (hcall'.2 hcall'.1).2
          rw [hce]
        obtain ⟨pc', m, s', hm', hpcB', hmn, hsr', hsz', _⟩ := hcallSpec pc n s hpcB hn hsr
        exact (ih m hmn s' _ pc' _ mem _ hpcB' hm' hsr' _).trans hsz'
    · next pcNext heq =>
      rw [heq] at hspec; exact hBank _ _
    · next pcNext heq =>
      rw [heq] at hspec
      rcases CallBank.execRetFastByteCPS_eq (fns := env.fns) (fnStackBytes := env.fnStackBytes)
          (pcByte := pcByte) hi mem bank _ _ _ _ _ _ _ with
        hEq | ⟨pcByte', hi', mem', bank', hEx, hEq⟩
      · rw [hEq]; exact hBank _ _
      · rw [hEq]
        obtain ⟨pc', rfl, hRetEq⟩ := hEx
        have hm := (checkPacked_sound hchk).1
        have hfns : env.fns = P.fns := henv ▸ checkMeta_fns_eq hm
        have hfsb : env.fnStackBytes = P.fnStackBytes := henv ▸ checkMeta_fnStackBytes_eq hm
        have hp := packLoopInv_props inv
        have hz : w.size < packWordsLimit := hp.2.2.2.1
        have hf : pcByte.toNat + 8 ≤ w.size := hspec.2.1
        have hOp : pb0 w hf = 68 := hspec.2.2
        have hret : VM.InstrSafe ⟨#[], env.fns, #[], env.callTables, #[], 0⟩
            ⟨pcByte >>> 3, hi, mem, bank.toStack, bank.retCount⟩
            (.ret (ps1 w pcByte hf hz)) :=
          let ⟨_, hdec, hins⟩ := packLoopInv_decBase inv hOp rfl
          cast_hins (dec_op68 hOp hdec) hins
        have hretSpec : PackStepSpec P pcByte hi mem bank (.next (pc' <<< 3) hi' mem' bank') := by
          refine PackStepSpec.of_packedStepRel fun pc0 hpcEq hc0 => ?_
          have hpcSame : pc0 = pcByte >>> 3 := by rw [hpcEq, pack_pcByte_shr3 hm hc0.hpc]
          subst hpcSame
          refine ⟨stepBank P ⟨pcByte >>> 3, hi, mem, bank⟩ hc0, ?_, PackedStepRel.one hc0 _ rfl⟩
          have hdec : decodeWord w env.consts env.cold pcByte hf hz =
              some (P.code.uget (pcByte >>> 3) hc0.hpc) := by
            subst henv; exact decodeBase_of_op_byte hchk hw hc0.hpc hpcEq hf hOp rfl
          have h := dec_op68 hOp hdec
          rw [stepBank_of_instr_eq hc0 h (cast_hins h hc0.hins)]
          dsimp only [stepBankAux, isCallOrRet]
          simp only [Bool.true_eq_false, ↓reduceDIte]
          have hre := execRetSp_congr hfns hfsb (pcByte >>> 3) hi mem bank
            (ps1 w pcByte hf hz) hc0.hhi hc0.hbank hret.1 hret.1 hret.2 hret.2
          rw [← hre, hRetEq]; rfl
        obtain ⟨pc1, m, s', hm', hpcB', hmn, hsr', hsz', _⟩ := hretSpec pc n s hpcB hn hsr
        exact (ih m hmn s' (pc' <<< 3) pc1 hi' mem' bank' hpcB' hm' hsr' _).trans hsz'
    · next pcNext heq =>
      rw [heq] at hspec
      have hsub : pcNext - 8 = pcByte := hspec.1 ▸ pack_pcNext_sub8 pcByte
      rcases stepPackLimbStdKNext_spec hchk env henv w hw pcNext hi mem bank
          (hsub.symm ▸ hc) (hsub.symm ▸ inv) (hsub.symm ▸ hspec.2) _ with
        ⟨rs, mem', hkSpec, hkEq⟩ | ⟨pcByte', hi', mem', bank', inv', hlt, hkSpec, hkEq⟩
      · rw [hkEq]
        rw [hsub] at hkSpec
        exact (hkSpec pc n s hpcB hn hsr).2
      · rw [hkEq]
        rw [hsub] at hkSpec
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', hsz', _⟩ := hkSpec pc n s hpcB hn hsr
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' inv').trans hsz'
    · next pcNext heq =>
      rw [heq] at hspec; exact hBank _ _

/-- Memory-size preservation for `runPackedSafe` (zero reallocation of linear memory). -/
public theorem runPackedSafe_mem_size (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    (runPackedSafe P pp hchk pc _lo hi mem stk retCount h).2.size = mem.size := by
  have hr : ∀ (bank : CallBank)
      (inv : PackLoopInv (mkPackEnv pp) pp.words (pc <<< 3) hi mem bank),
      (runPackedLoop (mkPackEnv pp) pp.words (pc <<< 3) hi mem bank inv).2.size = mem.size :=
    fun bank inv => by
      obtain ⟨P', pp', hchk', henv', hw', ⟨pc0, n, hpc0, s0, hn0, hsr0⟩⟩ := inv
      exact runPackedLoop_mem_size_in P' pp' hchk'
        (mkPackEnv pp) henv'
        pp.words hw' n s0 (pc <<< 3) pc0 hi mem bank hpc0 hn0 hsr0
        ⟨P', pp', hchk', henv', hw', ⟨pc0, n, hpc0, s0, hn0, hsr0⟩⟩
  have hcl : ∀ (stk' : List VM.SavedFrame) (h' : VM.SafeHalts P ⟨pc, hi, mem, stk', retCount⟩),
      (runPackedCleanLoop P pp hchk pc hi mem stk' retCount h').2.size = mem.size :=
    fun stk' h' => by
    obtain ⟨n, hn⟩ := h'
    exact runPackedCleanLoop_mem_size P pp hchk n ⟨pc, hi, mem, stk', retCount⟩ hn ⟨n, hn⟩
  unfold runPackedSafe
  dsimp only
  cases stk with
  | nil =>
    dsimp only
    split
    · exact hr _ _
    · exact hcl [] h
  | cons s0 rest =>
    dsimp only
    exact hcl (s0 :: rest) h

/-! ## 3. `n`-Step `PackedStepRel` Loop Induction Harness -/

/-- `n`-step `PackedStepRel` loop induction harness specialized for counted `LimbKernel` loops
(`n = lim - i0 > 0` iterations plus optional exit bridge), delegating directly to
`PackedStepRel.of_iter` so `Pack64VM` macro-op dispatch plugs in with zero extra well-founded
induction boilerplate. -/
public theorem limbKernel_packedStepRel_iter {P : Prog} (Inv : Nat → BankCfg → Prop)
    (hiter : ∀ rem c, Inv (rem + 1) c →
      ∃ c', PackedStepRel P c (.next c'.pc c'.hi c'.mem c'.bank) ∧ Inv rem c')
    (n : Nat) (hn : 0 < n) (c0 : BankCfg) (h0 : Inv n c0) :
    ∃ cEnd, PackedStepRel P c0 (.next cEnd.pc cEnd.hi cEnd.mem cEnd.bank) ∧ Inv 0 cEnd := by
  cases n with
  | zero => omega
  | succ k => exact PackedStepRel.of_iter Inv hiter k c0 h0

end LeanQbe.T.FastInterp
