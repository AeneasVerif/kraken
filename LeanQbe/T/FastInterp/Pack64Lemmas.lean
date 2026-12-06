/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Pack64
public import LeanQbe.T.FastInterp.Pack64VM
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.LimbKernelLemmas

/-!
# Pack64 Verified Live Refinement & LimbKernel VM Wire Harness (`LeanQbe.T.FastInterp.Pack64Lemmas`)

Establishes multi-step functional refinement (`≤ std3`, zero `unsafe`, zero kernel unfolding)
between the packed 8-byte `ByteArray` VM (`runPackedLoop` / `runPackedSafe` with single-bundle
6-arg `CallBank` + dirty-frame reuse gated by `Fuse.checkProgLiveEntry`, `disp41` + `K=32`
superinstructions via `PackedStepRel`) and the reference semantics (`VM.runSafeSlow` / `VM.runSafe`
/ `AVM` via `PackStateRel` + `FrameLiveRel`), replacing strict equality against zero-filled
`VM.runSafeLoop`.

Also provides the flat-`ByteArray` `LimbKernel` VM wire soundness harness
(`execLimbKernelHi_refines_frame`, `limbKernelSideTable_hi_avm_equiv`, and
`limbKernel_packedStepRel_iter`) over `PackedProg.limbs : Array LimbKernelDesc` and `PackedStepRel`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Translation-Validator & Side-Table Re-Exports -/

/-- Re-export of translation-validator soundness: every `pc < P.code.size` decodes back to
`P.code[pc]`, and `checkMeta P pp = true` (including `pp.fns = P.fns`, validated `pp.limbs`, and
the `pp.dirtyOk` uninit-entry liveness gate). -/
public theorem pack_checkPacked_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) :
    checkMeta P pp = true ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size),
        decodePacked pp pc = some (P.code[pc]'hpc) :=
  checkPacked_sound hchk

/-- Extract validated `LimbKernelDesc` soundness for any `pp.limbs[i]` from `checkPacked`. -/
public theorem pack_checkPacked_limbs_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {i : Nat} (hi : i < pp.limbs.size) :
    ∃ (fnIdx : Nat) (hfn : fnIdx < P.fns.size),
      let fn := P.fns[fnIdx]'hfn
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkLimbKernelAt P.fns fn slice liveIn (pp.limbs[i]'hi).headerOff = some (pp.limbs[i]'hi) ∧
      limbDescSlotsLive (liveIn.getD (pp.limbs[i]'hi).headerOff #[]) (pp.limbs[i]'hi) = true :=
  checkLimbSideTable_sound (checkMeta_limbs_valid (checkPacked_sound hchk).1) hi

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

private theorem packedStepRel_refines_done (P : Prog) {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) :
    ∀ {n : Nat} {s : VM.State},
      VM.SafeHaltsIn P n s →
      PackStateRel P s c →
      ∀ (hsh : VM.SafeHalts P s) {rs : List UInt64} {mem' : ByteArray},
        out = .done rs mem' →
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hsh = (rs, mem') := by
  induction hrel with
  | one hc _ hstep =>
    intro n s _ hsr hsh rs mem' hout
    have hstep' : stepBank P _ hc = .done rs mem' := hstep.trans hout
    obtain ⟨hc', hmatch⟩ := stepBank_preserves_packStateRel hsh.safeStep hsr
    have hB : stepBank P _ hc' = .done rs mem' := hstep'
    rw [hB] at hmatch
    rcases s with ⟨pc, hi, mem, stk, rc⟩
    cases hA : VM.stepSafe P ⟨pc, hi, mem, stk, rc⟩ hsh.safeStep with
    | next s' => rw [hA] at hmatch; exact False.elim hmatch
    | done rsA memA =>
      rw [hA] at hmatch
      dsimp only at hmatch
      rw [VM.runSafeSlow]
      dsimp only
      split
      · next rs1 mem1 heq =>
        have e : VM.StepOut.done rs1 mem1 = .done rsA memA := heq.symm.trans hA
        cases e; rw [hmatch.1, hmatch.2]
      · next pc1 hi1 mem1 stk1 rc1 heq =>
        have e : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rsA memA := heq.symm.trans hA
        cases e
  | trans hc h1 _ _ ih =>
    intro n s hn hsr hsh rs mem' hout
    obtain ⟨hc', hmatch⟩ := stepBank_preserves_packStateRel hsh.safeStep hsr
    have hB : stepBank P _ hc' = .next _ _ _ _ := h1
    rw [hB] at hmatch
    rcases s with ⟨pc, hi, mem, stk, rc⟩
    cases hA : VM.stepSafe P ⟨pc, hi, mem, stk, rc⟩ hsh.safeStep with
    | done rsA memA => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      dsimp only at hmatch
      obtain ⟨m, _, hm⟩ := safeHaltsIn_step_pred hn hsh.safeStep hA
      rw [VM.runSafeSlow]
      dsimp only
      split
      · next rsA memA heq =>
        have e : VM.StepOut.done rsA memA = .next s' := heq.symm.trans hA
        cases e
      · next pc1 hi1 mem1 stk1 rc1 heq =>
        have e : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next s' := heq.symm.trans hA
        cases e
        exact ih hm hmatch _ hout

private theorem packedStepRel_refines_next (P : Prog) {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) :
    ∀ {n : Nat} {s : VM.State},
      VM.SafeHaltsIn P n s →
      PackStateRel P s c →
      ∀ {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank},
        out = .next pc' hi' mem' bank' →
        ∃ (m : Nat) (s' : VM.State),
          m < n ∧ VM.SafeHaltsIn P m s' ∧ PackStateRel P s' ⟨pc', hi', mem', bank'⟩ ∧
          ∀ (hsh : VM.SafeHalts P s) (hsh' : VM.SafeHalts P s'),
            VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hsh =
            VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount hsh' := by
  induction hrel with
  | one hc _ hstep =>
    intro n s hn hsr pc' hi' mem' bank' hout
    have hstep' : stepBank P _ hc = .next pc' hi' mem' bank' := hstep.trans hout
    have hs0 := VM.SafeHalts.safeStep ⟨n, hn⟩
    obtain ⟨hc', hmatch⟩ := stepBank_preserves_packStateRel hs0 hsr
    have hB : stepBank P _ hc' = .next pc' hi' mem' bank' := hstep'
    rw [hB] at hmatch
    cases hA : VM.stepSafe P s hs0 with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s' =>
      rw [hA] at hmatch
      dsimp only at hmatch
      obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hs0 hA
      refine ⟨m, s', Nat.lt_succ_self m, hm, hmatch, fun hsh hsh' => ?_⟩
      rcases s with ⟨pc, hi, mem, stk, rc⟩
      rw [VM.runSafeSlow]
      dsimp only
      split
      · next rsA memA heq =>
        have e : VM.StepOut.done rsA memA = .next s' := heq.symm.trans hA
        cases e
      · next pc1 hi1 mem1 stk1 rc1 heq =>
        have e : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next s' := heq.symm.trans hA
        cases e
        rfl
  | trans hc h1 _ _ ih =>
    intro n s hn hsr pc' hi' mem' bank' hout
    have hs0 := VM.SafeHalts.safeStep ⟨n, hn⟩
    obtain ⟨hc', hmatch⟩ := stepBank_preserves_packStateRel hs0 hsr
    have hB : stepBank P _ hc' = .next _ _ _ _ := h1
    rw [hB] at hmatch
    cases hA : VM.stepSafe P s hs0 with
    | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
    | next s1 =>
      rw [hA] at hmatch
      dsimp only at hmatch
      obtain ⟨k, rfl, hk⟩ := safeHaltsIn_step_pred hn hs0 hA
      obtain ⟨m, s', hmk, hm, hsr', hrun2⟩ := ih hk hmatch hout
      refine ⟨m, s', Nat.lt_trans hmk (Nat.lt_succ_self k), hm, hsr', fun hsh hsh' => ?_⟩
      rcases s with ⟨pc, hi, mem, stk, rc⟩
      rw [VM.runSafeSlow]
      dsimp only
      split
      · next rsA memA heq =>
        have e : VM.StepOut.done rsA memA = .next s1 := heq.symm.trans hA
        cases e
      · next pc1 hi1 mem1 stk1 rc1 heq =>
        have e : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .next s1 := heq.symm.trans hA
        cases e
        exact hrun2 _ hsh'

private theorem runPackedLoop_refines_runSafeSlow_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (s : VM.State) (c : BankCfg),
      VM.SafeHaltsIn P n s →
      PackStateRel P s c →
      ∀ (hs : VM.SafeHalts P s) (hc : BankHalts P c),
        runPackedLoop P pp hchk env henv w hw c.pc c.hi c.mem c.bank hc =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s c hn hsr hs hc
    rw [runPackedLoop]
    dsimp only
    have hsound := stepPacked_sound P pp hchk env henv w hw c.pc c.hi c.mem c.bank hc
    split
    · next rs mem' heq =>
      exact (packedStepRel_refines_done P (heq ▸ hsound) hn hsr hs rfl).symm
    · next pc' hi' mem' bank' heq =>
      obtain ⟨m, s', hmn, hm, hsr', hrun⟩ :=
        packedStepRel_refines_next P (heq ▸ hsound) hn hsr rfl
      rw [hrun hs ⟨m, hm⟩]
      exact ih m hmn s' ⟨pc', hi', mem', bank'⟩ hm hsr' ⟨m, hm⟩ _

/-- Multi-step refinement between `runPackedLoop` (under `CallBank` + dirty-frame reuse gated by
`ProgLiveGate` or `BytePrefix` fallback) and the spec semantics `VM.runSafeSlow`. Replaces strict
equality against zero-filled `VM.runSafeLoop`. -/
public theorem runPackedLoop_refines_runSafeSlow (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words)
    {s : VM.State} {c : BankCfg}
    (hsr : PackStateRel P s c)
    (hs : VM.SafeHalts P s)
    (hc : BankHalts P c) :
    runPackedLoop P pp hchk env henv w hw c.pc c.hi c.mem c.bank hc =
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  obtain ⟨n, hn⟩ := hs
  exact runPackedLoop_refines_runSafeSlow_in P pp hchk env henv w hw n s c hn hsr ⟨n, hn⟩ hc

private theorem packStateRel_of_prefix_init {P : Prog} {s : VM.State} (h : VM.SafeHalts P s) :
    PackStateRel P s ⟨s.pc, s.hi, s.mem, CallBank.ofSavedFrames s.stk s.retCount false⟩ := by
  obtain ⟨n, hn⟩ := h
  have hstk := safeHaltsIn_stk_lt_usize P hn
  unfold PackStateRel
  have hf : ¬(CallBank.ofSavedFrames s.stk s.retCount false).dirtyOk = true := by
    simp [CallBank.ofSavedFrames]
  simp only [hf]
  exact ⟨rfl, Frame.BytePrefix.refl (VM.SafeHalts.safeStep ⟨n, hn⟩).hhi, rfl,
    by rw [CallBank.ofSavedFrames_toStack]; exact bankStackPrefix_refl hstk, rfl,
    CallBank.ofSavedFrames_ok s.stk s.retCount false hstk, rfl⟩

/-- Unconditional multi-step refinement between `runPackedSafe` (automatically enabling dirty-frame
`CallBank` reuse when `pp.dirtyOk = true`) and the reference spec `VM.runSafeSlow` (no `< 2^40`
memory cap needed). -/
public theorem runPackedSafe_refines_runSafeSlow (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    runPackedSafe P pp hchk pc _lo hi mem stk retCount h =
    VM.runSafeSlow P pc hi mem stk retCount h := by
  unfold runPackedSafe
  dsimp only
  split
  · next hdir =>
    cases stk with
    | nil =>
      dsimp only
      split
      · next idx hfn =>
        have hm := (checkPacked_sound hchk).1
        have hds := checkMeta_dirtyOk_sound hm hdir
        have hgate : ProgLiveGate P :=
          ⟨hds.1, by rw [← progClosed_eq_closed P]; exact hds.2.1, hds.2.2⟩
        have hfi := findEntryFnIdx_sound pp.fns.size hfn
        have hfns_eq := checkMeta_fns_eq hm
        have hrel : PackStateRel P ⟨pc, hi, mem, [], retCount⟩
            ⟨pc, hi, mem, CallBank.initEmpty retCount true⟩ := by
          unfold PackStateRel
          have hdk : (CallBank.initEmpty retCount true).dirtyOk = true := rfl
          simp only [hdk, ↓reduceIte]
          exact ⟨hgate, LiveStateRel.of_init_empty hgate (hfns_eq ▸ hfi.1)
            (by simpa [hfns_eq] using hfi.2.1)
            (by simpa [hfns_eq] using hfi.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.1)
            (by simpa [hfns_eq] using hfi.2.2.2.2)
            h.safeStep.hhi⟩
        exact runPackedLoop_refines_runSafeSlow P pp hchk
          ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩ rfl pp.words rfl hrel h _
      · exact runPackedLoop_refines_runSafeSlow P pp hchk
          ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩ rfl pp.words rfl
          (packStateRel_of_prefix_init h) h _
    | cons s0 rest =>
      dsimp only
      exact runPackedLoop_refines_runSafeSlow P pp hchk
        ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩ rfl pp.words rfl
        (packStateRel_of_prefix_init h) h _
  · exact runPackedLoop_refines_runSafeSlow P pp hchk
      ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩ rfl pp.words rfl
      (packStateRel_of_prefix_init h) h _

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

private theorem packedStepRel_bankHalts_pred {P : Prog} {c : BankCfg} {out : BankOut}
    (hrel : PackedStepRel P c out) :
    ∀ {n : Nat}, BankHaltsIn P n c →
      ∀ {pc' : USize} {hi' mem' : ByteArray} {bank' : CallBank},
        out = .next pc' hi' mem' bank' →
        ∃ m, m < n ∧ BankHaltsIn P m ⟨pc', hi', mem', bank'⟩ := by
  induction hrel with
  | one hc _ hstep =>
    intro n hn pc' hi' mem' bank' hout
    obtain ⟨m, rfl, hm⟩ := bankHaltsIn_step_pred hn hc (hstep.trans hout)
    exact ⟨m, Nat.lt_succ_self m, hm⟩
  | trans hc h1 _ _ ih =>
    intro n hn pc' hi' mem' bank' hout
    obtain ⟨k, rfl, hk⟩ := bankHaltsIn_step_pred hn hc h1
    obtain ⟨m, hmk, hm⟩ := ih hk hout
    exact ⟨m, Nat.lt_trans hmk (Nat.lt_succ_self k), hm⟩

private theorem runPackedLoop_mem_size_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩) (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (c : BankCfg),
      BankHaltsIn P n c →
      ∀ (hc : BankHalts P c),
        (runPackedLoop P pp hchk env henv w hw c.pc c.hi c.mem c.bank hc).2.size = c.mem.size := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hn hc
    rw [runPackedLoop]
    dsimp only
    have hsound := stepPacked_sound P pp hchk env henv w hw c.pc c.hi c.mem c.bank hc
    split
    · next rs mem' heq =>
      have hsz := (heq ▸ hsound).mem_size
      exact hsz
    · next pc' hi' mem' bank' heq =>
      have hsz := (heq ▸ hsound).mem_size
      obtain ⟨m, hmn, hm⟩ := packedStepRel_bankHalts_pred (heq ▸ hsound) hn rfl
      exact (ih m hmn ⟨pc', hi', mem', bank'⟩ hm _).trans hsz

/-- Memory-size preservation for `runPackedSafe` (zero reallocation of linear memory). -/
public theorem runPackedSafe_mem_size (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    (runPackedSafe P pp hchk pc _lo hi mem stk retCount h).2.size = mem.size := by
  have hr : ∀ (bank : CallBank) (hc : BankHalts P ⟨pc, hi, mem, bank⟩),
      (runPackedLoop P pp hchk ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩ rfl pp.words rfl
        pc hi mem bank hc).2.size = mem.size := fun bank hc => by
    obtain ⟨n, hn⟩ := hc
    exact runPackedLoop_mem_size_in P pp hchk ⟨pp.fns, pp.consts, pp.cold, pp.limbs⟩ rfl
      pp.words rfl n ⟨pc, hi, mem, bank⟩ hn ⟨n, hn⟩
  unfold runPackedSafe
  dsimp only
  split
  · cases stk with
    | nil =>
      dsimp only
      split
      · exact hr _ _
      · exact hr _ _
    | cons _ _ =>
      dsimp only
      exact hr _ _
  · exact hr _ _

/-! ## 3. Flat-`ByteArray` `LimbKernel` Wire & `n`-Step `PackedStepRel` Induction Harness -/

private theorem srcOkU64_congr {k : LimbSrcKind} {sz i lim p1 n1 p2 n2 : UInt64}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    srcOkU64 k sz i lim p1 n1 = srcOkU64 k sz i lim p2 n2 := by
  cases k with
  | zero => rfl
  | uncond => simp only [srcOkU64, hp (by decide)]
  | cond => simp only [srcOkU64, hp (by decide), hn rfl]

private theorem srcAddr1OkU64_congr {k : LimbSrcKind} {sz i p1 n1 p2 n2 : UInt64}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    srcAddr1OkU64 k sz i p1 n1 = srcAddr1OkU64 k sz i p2 n2 := by
  cases k with
  | zero => rfl
  | uncond => simp only [srcAddr1OkU64, hp (by decide)]
  | cond => simp only [srcAddr1OkU64, hp (by decide), hn rfl]

private theorem checkLimbBounds_congr {kA kB : LimbSrcKind}
    {i lim pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64} {mem : ByteArray}
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    checkLimbBounds kA kB i lim pA1 na1 pB1 nb1 pOut mem =
      checkLimbBounds kA kB i lim pA2 na2 pB2 nb2 pOut mem := by
  unfold checkLimbBounds
  split
  · dsimp only
    rw [srcOkU64_congr hpA hnA, srcOkU64_congr hpB hnB]
  · rfl

private theorem readLimbFast_congr {k : LimbSrcKind} {i lim p1 n1 p2 n2 : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size} {hlt : i < lim}
    {hs1 : srcRangeSafe k i lim p1 n1 mem.size} {hs2 : srcRangeSafe k i lim p2 n2 mem.size}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    readLimbFast k i lim p1 n1 mem hsz hlt hs1 = readLimbFast k i lim p2 n2 mem hsz hlt hs2 := by
  cases k with
  | zero => rfl
  | uncond =>
    have hpe := hp (by decide)
    subst hpe; rfl
  | cond =>
    have hpe := hp (by decide)
    have hne := hn rfl
    subst hpe; subst hne; rfl

private theorem readLimbFast1_congr {k : LimbSrcKind} {i p1 n1 p2 n2 : UInt64}
    {mem : ByteArray} {hsz : mem.size < USize.size}
    {h1 : srcAddr1OkU64 k mem.size.toUInt64 i p1 n1 = true}
    {h2 : srcAddr1OkU64 k mem.size.toUInt64 i p2 n2 = true}
    (hp : k ≠ .zero → p1 = p2) (hn : k = .cond → n1 = n2) :
    readLimbFast1 k i p1 n1 mem hsz h1 = readLimbFast1 k i p2 n2 mem hsz h2 := by
  cases k with
  | zero => rfl
  | uncond =>
    have hpe := hp (by decide)
    subst hpe; rfl
  | cond =>
    have hpe := hp (by decide)
    have hne := hn rfl
    subst hpe; subst hne; rfl

private theorem carryLoopCore_congr (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64) (mem : ByteArray)
    (hs1 : LimbLoopSafe kA kB i lim pA1 na1 pB1 nb1 pOut mem.size)
    (hs2 : LimbLoopSafe kA kB i lim pA2 na2 pB2 nb2 pOut mem.size)
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    carryLoopCore op kA kB i lim c pA1 na1 pB1 nb1 pOut mem hs1 =
      carryLoopCore op kA kB i lim c pA2 na2 pB2 nb2 pOut mem hs2 := by
  unfold carryLoopCore
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    rw [readLimbFast_congr (hs2 := (hs2.2 hlt).1) hpA hnA,
      readLimbFast_congr (hs2 := (hs2.2 hlt).2.1) hpB hnB]
    exact carryLoopCore_congr op kA kB (i + 1) lim _ pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut _ _ _
      hpA hnA hpB hnB
  · simp only [hlt, ↓reduceDIte]
termination_by lim.toNat - i.toNat
decreasing_by
  have hltNat : i.toNat < lim.toNat := hlt
  have hno : i.toNat + 1 < 2 ^ 64 := by have := lim.toNat_lt; omega
  have hstep : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
  omega

private theorem runLimbKernelRaw_congr (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64) (mem : ByteArray)
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    runLimbKernelRaw op kA kB i lim c pA1 na1 pB1 nb1 pOut mem =
      runLimbKernelRaw op kA kB i lim c pA2 na2 pB2 nb2 pOut mem := by
  unfold runLimbKernelRaw
  have hcb := checkLimbBounds_congr (kA := kA) (kB := kB) (i := i) (lim := lim)
    (pOut := pOut) (mem := mem) hpA hnA hpB hnB
  by_cases hc : checkLimbBounds kA kB i lim pA1 na1 pB1 nb1 pOut mem = true
  · have hc2 : checkLimbBounds kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := hcb ▸ hc
    simp only [hc, hc2, ↓reduceDIte]
    by_cases hlt : i < lim
    · simp only [hlt, ↓reduceDIte]
      have hcore : ∀ hs1 hs2,
          carryLoopCore op kA kB i lim c pA1 na1 pB1 nb1 pOut mem hs1 =
          carryLoopCore op kA kB i lim c pA2 na2 pB2 nb2 pOut mem hs2 := fun hs1 hs2 =>
        carryLoopCore_congr op kA kB i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut mem hs1 hs2
          hpA hnA hpB hnB
      cases op <;> cases kA <;> cases kB <;> dsimp only <;> rw [hcore]
    · simp only [hlt, ↓reduceDIte]
  · have hc2 : ¬checkLimbBounds kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := by
      rwa [← hcb]
    simp only [hc, hc2, Bool.false_eq_true, ↓reduceDIte]

private theorem runLimbKernelRot_congr (op : CarryOp) (kA kB : LimbSrcKind)
    (i lim c pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut : UInt64) (mem : ByteArray)
    (hpA : kA ≠ .zero → pA1 = pA2) (hnA : kA = .cond → na1 = na2)
    (hpB : kB ≠ .zero → pB1 = pB2) (hnB : kB = .cond → nb1 = nb2) :
    runLimbKernelRot op kA kB i lim c pA1 na1 pB1 nb1 pOut mem =
      runLimbKernelRot op kA kB i lim c pA2 na2 pB2 nb2 pOut mem := by
  unfold runLimbKernelRot
  have hcb : checkLimbBoundsRot kA kB i lim pA1 na1 pB1 nb1 pOut mem =
      checkLimbBoundsRot kA kB i lim pA2 na2 pB2 nb2 pOut mem := by
    unfold checkLimbBoundsRot
    split
    · dsimp only
      rw [srcAddr1OkU64_congr hpA hnA, srcAddr1OkU64_congr hpB hnB,
        checkLimbBounds_congr hpA hnA hpB hnB]
    · rfl
  by_cases hc : checkLimbBoundsRot kA kB i lim pA1 na1 pB1 nb1 pOut mem = true
  · have hc2 : checkLimbBoundsRot kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := hcb ▸ hc
    simp only [hc, hc2, ↓reduceDIte]
    rw [readLimbFast1_congr (h2 := _) hpA hnA, readLimbFast1_congr (h2 := _) hpB hnB]
    exact runLimbKernelRaw_congr op kA kB (i + 1) lim _ pA1 na1 pA2 na2 pB1 nb1 pB2 nb2 pOut _
      hpA hnA hpB hnB
  · have hc2 : ¬checkLimbBoundsRot kA kB i lim pA2 na2 pB2 nb2 pOut mem = true := by
      rwa [← hcb]
    simp only [hc, hc2, Bool.false_eq_true, ↓reduceDIte]

/-- Slot-bounds predicate for a single `LimbSrc` inside `ns` slots. -/
@[expose] public def LimbSrcInBounds (ns : Nat) (src : LimbSrc) : Prop :=
  match src with
  | .zero => True
  | .uncond p => p.toNat < ns
  | .cond p l => p.toNat < ns ∧ l.toNat < ns

/-- Slot-bounds predicate for all slots referenced by `desc` inside a frame of `ns` slots. -/
@[expose] public def LimbDescSlotsInBounds (ns : Nat) (desc : LimbKernelDesc) : Prop :=
  desc.sIdx.toNat < ns ∧ desc.sLim.toNat < ns ∧ desc.sCarry.toNat < ns ∧ desc.sOut.toNat < ns ∧
  LimbSrcInBounds ns desc.srcA ∧ LimbSrcInBounds ns desc.srcB

private theorem frameLiveRel_set2 {ns : UInt16} {row row' : Array Bool} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameLiveRel ns row af hi) (hrow' : row'.size = ns.toNat)
    {s0 s1 : Slot} (hs0 : s0.toNat < ns.toNat) (hs1 : s1.toNat < ns.toNat) (v0 v1 : UInt64)
    (hok0 : Frame.SlotOk hi s0) (hok1 : Frame.SlotOk hi s1) (hsz : hi.size < USize.size)
    (hstep : ∀ u, u < ns.toNat → row'.getD u false = true →
      u ≠ s0.toNat → u ≠ s1.toNat → row.getD u false = true) :
    let hi1 := Frame.set hi s0 v0 hok0 hsz
    have hsz1 : hi1.size = hi.size := Frame.set_size hi s0 v0 hok0 hsz
    have hok1' : Frame.SlotOk hi1 s1 := by unfold Frame.SlotOk; rw [hsz1]; exact hok1
    FrameLiveRel ns row'
      (AVM.frameSet (AVM.frameSet af s0 v0) s1 v1)
      (Frame.set hi1 s1 v1 hok1' (hsz1 ▸ hsz)) := by
  let midRow : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
    row.getD v.val false || decide (v.val = s0.toNat)
  have hmid_sz : midRow.size = ns.toNat := by simp [midRow]
  have hmid_get : ∀ v, v < ns.toNat →
      midRow.getD v false = (row.getD v false || decide (v = s0.toNat)) := by
    intro v hv
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hmid_sz]; exact hv)]
    simp [midRow]
  have hrel1 : FrameLiveRel ns midRow (AVM.frameSet af s0 v0) (Frame.set hi s0 v0 hok0 hsz) :=
    hrel.set hmid_sz hs0 v0 hok0 hsz fun u hu hm hne => by
      rw [hmid_get u hu] at hm; simpa [hne] using hm
  exact hrel1.set hrow' hs1 v1 _ _ fun u hu hr' hne1 => by
    rw [hmid_get u hu]
    by_cases h0 : u = s0.toNat
    · simp [h0]
    · simp [hstep u hu hr' h0 hne1]

private theorem execLimbKernelHi_body {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : LimbKernelDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hIdx : desc.sIdx.toNat < ns.toNat) (hCarry : desc.sCarry.toNat < ns.toNat)
    (hlIdx : hdrRow.getD desc.sIdx.toNat false = true)
    (hlCarry : hdrRow.getD desc.sCarry.toNat false = true)
    (hokIdx : Frame.SlotOk hi desc.sIdx) (hokLim : Frame.SlotOk hi desc.sLim)
    (hokCarry : Frame.SlotOk hi desc.sCarry) (hokOut : Frame.SlotOk hi desc.sOut)
    (hgIdx : Frame.get hi desc.sIdx hokIdx hhi = AVM.frameGet af desc.sIdx)
    (hgLim : Frame.get hi desc.sLim hokLim hhi = AVM.frameGet af desc.sLim)
    (hgCarry : Frame.get hi desc.sCarry hokCarry hhi = AVM.frameGet af desc.sCarry)
    (hgOut : Frame.get hi desc.sOut hokOut hhi = AVM.frameGet af desc.sOut)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat → hdrRow.getD u false = true)
    (pA na pB nb : UInt64)
    (hpA : desc.srcA.kind ≠ .zero → pA = AVM.frameGet af desc.srcA.ptrSlot)
    (hnA : desc.srcA.kind = .cond → na = AVM.frameGet af desc.srcA.lenSlot)
    (hpB : desc.srcB.kind ≠ .zero → pB = AVM.frameGet af desc.srcB.ptrSlot)
    (hnB : desc.srcB.kind = .cond → nb = AVM.frameGet af desc.srcB.lenSlot)
    (hrunB : (if desc.isRotated = true then
        match runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
            (Frame.get hi desc.sIdx hokIdx hhi) (Frame.get hi desc.sLim hokLim hhi)
            (Frame.get hi desc.sCarry hokCarry hhi) pA na pB nb
            (Frame.get hi desc.sOut hokOut hhi) mem with
        | none => none
        | some (i', c', mem') =>
          let hi1 := Frame.set hi desc.sIdx i' hokIdx hhi
          have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hokIdx hhi
          have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
            unfold Frame.SlotOk; rw [hsz1]; exact hokCarry
          some (Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi), mem')
      else
        match runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
            (Frame.get hi desc.sIdx hokIdx hhi) (Frame.get hi desc.sLim hokLim hhi)
            (Frame.get hi desc.sCarry hokCarry hhi) pA na pB nb
            (Frame.get hi desc.sOut hokOut hhi) mem with
        | none => none
        | some (i', c', mem') =>
          if Frame.get hi desc.sIdx hokIdx hhi < Frame.get hi desc.sLim hokLim hhi then
            let hi1 := Frame.set hi desc.sIdx i' hokIdx hhi
            have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hokIdx hhi
            have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
              unfold Frame.SlotOk; rw [hsz1]; exact hokCarry
            some (Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi), mem')
          else
            some (hi, mem')) = some (hi', mem')) :
    ∃ f', execLimbKernelFrame desc af mem = some (f', mem') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  rw [hgIdx, hgLim, hgCarry, hgOut] at hrunB
  unfold execLimbKernelFrame
  by_cases hrot : desc.isRotated = true
  · simp only [hrot, ↓reduceIte] at hrunB ⊢
    rw [runLimbKernelRot_congr desc.op desc.srcA.kind desc.srcB.kind _ _ _ _ _ _ _ _ _ _ _ _ _
      hpA hnA hpB hnB] at hrunB
    cases hkr : runLimbKernelRot desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet af desc.sIdx) (AVM.frameGet af desc.sLim) (AVM.frameGet af desc.sCarry)
        (AVM.frameGet af desc.srcA.ptrSlot) (AVM.frameGet af desc.srcA.lenSlot)
        (AVM.frameGet af desc.srcB.ptrSlot) (AVM.frameGet af desc.srcB.lenSlot)
        (AVM.frameGet af desc.sOut) mem with
    | none => rw [hkr] at hrunB; cases hrunB
    | some t =>
      rcases t with ⟨i', c', m'⟩
      rw [hkr] at hrunB
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrunB)
      refine ⟨AVM.frameSet (AVM.frameSet af desc.sIdx i') desc.sCarry c', rfl, ?_, ?_⟩
      · exact (Frame.set_size ..).trans (Frame.set_size ..)
      · exact frameLiveRel_set2 hrel hexitSz hIdx hCarry i' c' hokIdx hokCarry hhi hprop
  · have hrotF : desc.isRotated = false := Bool.eq_false_iff.mpr hrot
    simp only [hrotF, Bool.false_eq_true, ↓reduceIte] at hrunB ⊢
    rw [runLimbKernelRaw_congr desc.op desc.srcA.kind desc.srcB.kind _ _ _ _ _ _ _ _ _ _ _ _ _
      hpA hnA hpB hnB] at hrunB
    cases hkr : runLimbKernelRaw desc.op desc.srcA.kind desc.srcB.kind
        (AVM.frameGet af desc.sIdx) (AVM.frameGet af desc.sLim) (AVM.frameGet af desc.sCarry)
        (AVM.frameGet af desc.srcA.ptrSlot) (AVM.frameGet af desc.srcA.lenSlot)
        (AVM.frameGet af desc.srcB.ptrSlot) (AVM.frameGet af desc.srcB.lenSlot)
        (AVM.frameGet af desc.sOut) mem with
    | none => rw [hkr] at hrunB; cases hrunB
    | some t =>
      rcases t with ⟨i', c', m'⟩
      rw [hkr] at hrunB
      dsimp only at hrunB
      by_cases hlt : AVM.frameGet af desc.sIdx < AVM.frameGet af desc.sLim
      · simp only [hlt, ↓reduceIte] at hrunB ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrunB)
        refine ⟨AVM.frameSet (AVM.frameSet af desc.sIdx i') desc.sCarry c', rfl, ?_, ?_⟩
        · exact (Frame.set_size ..).trans (Frame.set_size ..)
        · exact frameLiveRel_set2 hrel hexitSz hIdx hCarry i' c' hokIdx hokCarry hhi hprop
      · simp only [hlt, ↓reduceIte] at hrunB ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrunB)
        refine ⟨af, rfl, rfl, ?_⟩
        refine hrel.mono hexitSz fun u hu hru => ?_
        by_cases h1 : u = desc.sIdx.toNat
        · subst h1; exact hlIdx
        · by_cases h2 : u = desc.sCarry.toNat
          · subst h2; exact hlCarry
          · exact hprop u hu hru h1 h2

/-- Flat-`ByteArray` `execLimbKernelHi` refines `execLimbKernelFrame` under dirty `FrameLiveRel`. -/
public theorem execLimbKernelHi_refines_frame {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : LimbKernelDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray}
    (hhi : hi.size < USize.size)
    (hrel : FrameLiveRel ns hdrRow af hi)
    (hbounds : LimbDescSlotsInBounds ns.toNat desc)
    (hlive : limbDescSlotsLive hdrRow desc = true)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat → hdrRow.getD u false = true)
    (hrun : execLimbKernelHi desc hi mem hhi = some (hi', mem')) :
    ∃ f', execLimbKernelFrame desc af mem = some (f', mem') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  rcases hbounds with ⟨hIdx, hLim, hCarry, hOut, hSrcA, hSrcB⟩
  simp only [limbDescSlotsLive, Bool.and_eq_true] at hlive
  rcases hlive with ⟨⟨⟨⟨⟨hlIdx, hlLim⟩, hlCarry⟩, hlOut⟩, hlSrcA⟩, hlSrcB⟩
  have hokIdx : Frame.SlotOk hi desc.sIdx := hrel.slotOk hIdx
  have hokLim : Frame.SlotOk hi desc.sLim := hrel.slotOk hLim
  have hokCarry : Frame.SlotOk hi desc.sCarry := hrel.slotOk hCarry
  have hokOut : Frame.SlotOk hi desc.sOut := hrel.slotOk hOut
  have hokIdx' : desc.sIdx.toNat * 8 + 7 < hi.size := hokIdx
  have hokLim' : desc.sLim.toNat * 8 + 7 < hi.size := hokLim
  have hokCarry' : desc.sCarry.toNat * 8 + 7 < hi.size := hokCarry
  have hokOut' : desc.sOut.toNat * 8 + 7 < hi.size := hokOut
  have hgIdx : Frame.get hi desc.sIdx hokIdx hhi = AVM.frameGet af desc.sIdx :=
    hrel.get hIdx hlIdx hokIdx hhi
  have hgLim : Frame.get hi desc.sLim hokLim hhi = AVM.frameGet af desc.sLim :=
    hrel.get hLim hlLim hokLim hhi
  have hgCarry : Frame.get hi desc.sCarry hokCarry hhi = AVM.frameGet af desc.sCarry :=
    hrel.get hCarry hlCarry hokCarry hhi
  have hgOut : Frame.get hi desc.sOut hokOut hhi = AVM.frameGet af desc.sOut :=
    hrel.get hOut hlOut hokOut hhi
  have hcall := execLimbKernelHi_body (mem := mem) (hi' := hi') (mem' := mem') hhi hrel hIdx hCarry
    hlIdx hlCarry hokIdx hokLim hokCarry hokOut hgIdx hgLim hgCarry hgOut hexitSz hprop
  unfold execLimbKernelHi at hrun
  simp only [hokIdx', hokLim', hokCarry', hokOut', ↓reduceDIte] at hrun
  cases hA : desc.srcA with
  | zero =>
    rw [hA] at hrun
    cases hB : desc.srcB with
    | zero =>
      rw [hB] at hrun; dsimp only at hrun
      exact hcall 0 0 0 0 (by rw [hA]; intro h; exact absurd rfl h) (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro h; exact absurd rfl h) (by rw [hB]; intro h; cases h)
        (by rw [hA, hB]; exact hrun)
    | uncond pB =>
      rw [hB] at hSrcB hlSrcB hrun
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      simp only [hokPB', ↓reduceDIte] at hrun
      exact hcall 0 0 (Frame.get hi pB hokPB hhi) 0
        (by rw [hA]; intro h; exact absurd rfl h) (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB hlSrcB hokPB hhi)
        (by rw [hB]; intro h; cases h) (by rw [hA, hB]; exact hrun)
    | cond pB lB =>
      rw [hB] at hSrcB hlSrcB hrun
      simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcB
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB.1
      have hokLB : Frame.SlotOk hi lB := hrel.slotOk hSrcB.2
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      have hokLB' : lB.toNat * 8 + 7 < hi.size := hokLB
      simp only [hokPB', hokLB', ↓reduceDIte] at hrun
      exact hcall 0 0 (Frame.get hi pB hokPB hhi) (Frame.get hi lB hokLB hhi)
        (by rw [hA]; intro h; exact absurd rfl h) (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB.1 hlSrcB.1 hokPB hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.2 hlSrcB.2 hokLB hhi)
        (by rw [hA, hB]; exact hrun)
  | uncond pA =>
    rw [hA] at hSrcA hlSrcA hrun
    have hokPA : Frame.SlotOk hi pA := hrel.slotOk hSrcA
    have hokPA' : pA.toNat * 8 + 7 < hi.size := hokPA
    simp only [hokPA', ↓reduceDIte] at hrun
    cases hB : desc.srcB with
    | zero =>
      rw [hB] at hrun; dsimp only at hrun
      exact hcall (Frame.get hi pA hokPA hhi) 0 0 0
        (by rw [hA]; intro _; exact hrel.get hSrcA hlSrcA hokPA hhi)
        (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro h; exact absurd rfl h) (by rw [hB]; intro h; cases h)
        (by rw [hA, hB]; exact hrun)
    | uncond pB =>
      rw [hB] at hSrcB hlSrcB hrun
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      simp only [hokPB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) 0 (Frame.get hi pB hokPB hhi) 0
        (by rw [hA]; intro _; exact hrel.get hSrcA hlSrcA hokPA hhi)
        (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB hlSrcB hokPB hhi)
        (by rw [hB]; intro h; cases h) (by rw [hA, hB]; exact hrun)
    | cond pB lB =>
      rw [hB] at hSrcB hlSrcB hrun
      simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcB
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB.1
      have hokLB : Frame.SlotOk hi lB := hrel.slotOk hSrcB.2
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      have hokLB' : lB.toNat * 8 + 7 < hi.size := hokLB
      simp only [hokPB', hokLB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) 0
        (Frame.get hi pB hokPB hhi) (Frame.get hi lB hokLB hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA hlSrcA hokPA hhi)
        (by rw [hA]; intro h; cases h)
        (by rw [hB]; intro _; exact hrel.get hSrcB.1 hlSrcB.1 hokPB hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.2 hlSrcB.2 hokLB hhi)
        (by rw [hA, hB]; exact hrun)
  | cond pA lA =>
    rw [hA] at hSrcA hlSrcA hrun
    simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcA
    have hokPA : Frame.SlotOk hi pA := hrel.slotOk hSrcA.1
    have hokLA : Frame.SlotOk hi lA := hrel.slotOk hSrcA.2
    have hokPA' : pA.toNat * 8 + 7 < hi.size := hokPA
    have hokLA' : lA.toNat * 8 + 7 < hi.size := hokLA
    simp only [hokPA', hokLA', ↓reduceDIte] at hrun
    cases hB : desc.srcB with
    | zero =>
      rw [hB] at hrun; dsimp only at hrun
      exact hcall (Frame.get hi pA hokPA hhi) (Frame.get hi lA hokLA hhi) 0 0
        (by rw [hA]; intro _; exact hrel.get hSrcA.1 hlSrcA.1 hokPA hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.2 hlSrcA.2 hokLA hhi)
        (by rw [hB]; intro h; exact absurd rfl h) (by rw [hB]; intro h; cases h)
        (by rw [hA, hB]; exact hrun)
    | uncond pB =>
      rw [hB] at hSrcB hlSrcB hrun
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      simp only [hokPB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) (Frame.get hi lA hokLA hhi)
        (Frame.get hi pB hokPB hhi) 0
        (by rw [hA]; intro _; exact hrel.get hSrcA.1 hlSrcA.1 hokPA hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.2 hlSrcA.2 hokLA hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB hlSrcB hokPB hhi)
        (by rw [hB]; intro h; cases h) (by rw [hA, hB]; exact hrun)
    | cond pB lB =>
      rw [hB] at hSrcB hlSrcB hrun
      simp only [limbSrcSlotsLive, Bool.and_eq_true] at hlSrcB
      have hokPB : Frame.SlotOk hi pB := hrel.slotOk hSrcB.1
      have hokLB : Frame.SlotOk hi lB := hrel.slotOk hSrcB.2
      have hokPB' : pB.toNat * 8 + 7 < hi.size := hokPB
      have hokLB' : lB.toNat * 8 + 7 < hi.size := hokLB
      simp only [hokPB', hokLB', ↓reduceDIte] at hrun
      exact hcall (Frame.get hi pA hokPA hhi) (Frame.get hi lA hokLA hhi)
        (Frame.get hi pB hokPB hhi) (Frame.get hi lB hokLB hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.1 hlSrcA.1 hokPA hhi)
        (by rw [hA]; intro _; exact hrel.get hSrcA.2 hlSrcA.2 hokLA hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.1 hlSrcB.1 hokPB hhi)
        (by rw [hB]; intro _; exact hrel.get hSrcB.2 hlSrcB.2 hokLB hhi)
        (by rw [hA, hB]; exact hrun)

/-- End-to-end `LimbKernel` flat-`ByteArray` VM wire soundness connecting `execLimbKernelHi`
under dirty `FrameLiveRel` directly to `AVM.run` (via `limbKernel_frame_concrete_equiv` and
`FrameLiveRel.of_af_agree`). -/
public theorem limbKernel_hi_avm_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : LimbKernelDesc} {s sExec : AVM.State}
    {hi mem hi' mem' : ByteArray} (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hcheck : checkLimbKernelAt P.fns fn slice liveIn hdr = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hhi : hi.size < USize.size)
    (hrel : FrameLiveRel fn.numSlots (liveIn.getD desc.headerOff #[]) s.frame hi)
    (hbounds : LimbDescSlotsInBounds fn.numSlots.toNat desc)
    (hlive : limbDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true)
    (hexitSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat)
    (hprop : ∀ u, u < fn.numSlots.toNat → (liveIn.getD desc.exitOff #[]).getD u false = true →
      u ≠ desc.sIdx.toNat → u ≠ desc.sCarry.toNat →
      (liveIn.getD desc.headerOff #[]).getD u false = true)
    (href : MemRefines mem s.mem)
    (hrunHi : execLimbKernelHi desc hi mem hhi = some (hi', mem'))
    (hexec : execLimbKernelAVM desc fn.entry.toNat s = some sExec) :
    ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      s'.pc = sExec.pc ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      MemRefines mem' s'.mem ∧ mem'.size = mem.size ∧ hi'.size = hi.size ∧
      FrameLiveRel fn.numSlots (liveIn.getD desc.exitOff #[]) s'.frame hi' := by
  obtain ⟨f', hframe, hhiSz, hrel'⟩ :=
    execLimbKernelHi_refines_frame hhi hrel hbounds hlive hexitSz hprop hrunHi
  obtain ⟨k, s', hkPos, hrun, hpc', hstk', hrc', hmemRef', hmemSz', hag⟩ :=
    limbKernel_frame_concrete_equiv hwf hfn hslice hcheck hpc hrel.1 href hframe hexec
  exact ⟨k, s', hkPos, hrun, hpc', hstk', hrc', hmemRef', hmemSz', hhiSz,
    hrel'.of_af_agree hag.2.1 hag.2.2.2⟩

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
