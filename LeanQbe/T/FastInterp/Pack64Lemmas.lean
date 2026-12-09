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
      let liveIn := (computeLiveHintsBits P.fns fn slice).map (bitsToRow fn.numSlots.toNat)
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

private theorem runPackedCleanLoop_refines_runSafeSlow_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) :
    ∀ (n : Nat) (s : VM.State) (pc : USize) (hi mem : ByteArray) (bank : CallBank),
      VM.SafeHaltsIn P n s →
      PackStateRel P s ⟨pc, hi, mem, bank⟩ →
      ∀ (hs : VM.SafeHalts P s) (hbh : BankHalts P ⟨pc, hi, mem, bank⟩),
        runPackedCleanLoop P pp hchk pc hi mem bank hbh =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s pc hi mem bank hn hsr hs hbh
    rw [runPackedCleanLoop]
    dsimp only
    have hstepS := VM.SafeHalts.safeStep ⟨n, hn⟩
    obtain ⟨hc1, hmatch⟩ := stepBank_preserves_packStateRel hstepS hsr
    have hclEq := cleanStepWord_eq P pp hchk pc hi mem bank hbh.bankSafe
    split
    · next rs mem' heq =>
      have hsb : stepBank P ⟨pc, hi, mem, bank⟩ hc1 = .done rs mem' := hclEq.symm.trans heq
      rw [hsb] at hmatch
      cases hA : VM.stepSafe P s hstepS with
      | next _ => rw [hA] at hmatch; exact False.elim hmatch
      | done rsA memA =>
        rw [hA] at hmatch
        have hrun : VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs = (rsA, memA) := by
          cases s with
          | mk pcS hiS memS stkS rcS =>
            conv => lhs; rw [VM.runSafeSlow]
            dsimp only; split
            · next rs1 mem1 heq1 =>
              have h : VM.StepOut.done rs1 mem1 = .done rsA memA := heq1.symm.trans hA
              cases h; rfl
            · next pc1 hi1 mem1 stk1 rc1 heq1 =>
              have h : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rsA memA :=
                heq1.symm.trans hA
              cases h
        rw [hrun, hmatch.1, hmatch.2]
    · next pc' hi' mem' bank' heq =>
      have hsb : stepBank P ⟨pc, hi, mem, bank⟩ hc1 = .next pc' hi' mem' bank' :=
        hclEq.symm.trans heq
      rw [hsb] at hmatch
      cases hA : VM.stepSafe P s hstepS with
      | done _ _ => rw [hA] at hmatch; exact False.elim hmatch
      | next s' =>
        rw [hA] at hmatch
        obtain ⟨m, rfl, hm⟩ := safeHaltsIn_step_pred hn hstepS hA
        have hrun := runSafeSlow_next_eq hs ⟨m, hm⟩ hA
        exact (ih m (Nat.lt_succ_self m) s' pc' hi' mem' bank' hm hmatch ⟨m, hm⟩ _).trans hrun

private theorem runPackedCleanLoop_mem_size (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) :
    ∀ (n : Nat) (pc : USize) (hi mem : ByteArray) (bank : CallBank),
      BankHaltsIn P n ⟨pc, hi, mem, bank⟩ →
      ∀ (hbh : BankHalts P ⟨pc, hi, mem, bank⟩),
        (runPackedCleanLoop P pp hchk pc hi mem bank hbh).2.size = mem.size := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pc hi mem bank hn hbh
    rw [runPackedCleanLoop]
    dsimp only
    have hclEq := cleanStepWord_eq P pp hchk pc hi mem bank hbh.bankSafe
    have hmsz := stepBank_mem_size P ⟨pc, hi, mem, bank⟩ hbh.bankSafe
    split
    · next rs mem' heq =>
      rw [hclEq.symm.trans heq] at hmsz; exact hmsz
    · next pc' hi' mem' bank' heq =>
      have hsb := hclEq.symm.trans heq
      rw [hsb] at hmsz
      obtain ⟨m, rfl, hm⟩ := bankHaltsIn_step_pred hn hbh.bankSafe hsb
      exact (ih m (Nat.lt_succ_self m) pc' hi' mem' bank' hm _).trans hmsz

private theorem runPackedLoop_refines_runSafeSlow_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (s : VM.State) (pcByte pc : USize) (hi mem : ByteArray) (bank : CallBank),
      pcByte = pc * 8 →
      (hn : VM.SafeHaltsIn P n s) →
      PackStateRel P s ⟨pc, hi, mem, bank⟩ →
      (pp.dirtyOk = true → bank.dirtyOk = true) →
      ∀ (hs : VM.SafeHalts P s) (inv : PackLoopInv env w pcByte hi mem bank),
        runPackedLoop env w pcByte hi mem bank inv =
        VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s pcByte pc hi mem bank hpcB hn hsr hdir hs inv
    rw [runPackedLoop]
    dsimp only
    have hc : PackHaltsByte P pcByte hi mem bank := ⟨pc, n, hpcB, s, hn, hsr⟩
    have hspec := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hc hdir inv
    split
    · next rs mem' heq =>
      rw [heq] at hspec
      exact (hspec pc n s hpcB hn hsr).1
    · next pcByte' hi' mem' bank' heq =>
      rw [heq] at hspec
      obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', _, hrun⟩ := hspec pc n s hpcB hn hsr
      have hdir' : pp.dirtyOk = true → bank'.dirtyOk = true := by
        rw [stepPacked_bank_eq heq]; exact hdir
      exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' hdir' ⟨m, hm⟩ _).trans hrun
    · next heq =>
      rw [heq] at hspec
      obtain ⟨pcByte', hi', bank', inv', hlt, hcallSpec, hcallEq⟩ :=
        CallBank.execCallK_spec hchk env henv w hw pcByte hi mem bank inv hspec _
      rw [hcallEq]
      obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', _, hrun⟩ := hcallSpec pc n s hpcB hn hsr
      have hdir' := (hlt P pp hchk henv hw hdir pc n s hpcB hn hsr).2.2.1
      exact (ih m hmn s' pcByte' pc' hi' mem bank' hpcB' hm hsr' hdir' ⟨m, hm⟩ inv').trans hrun
    · next heq =>
      rw [heq] at hspec
      rcases CallBank.execRetK_spec hchk env henv w hw pcByte hi mem bank inv hspec _ with
        ⟨rs, mem', hretSpec, hretEq⟩ | ⟨pcByte', hi', mem', bank', inv', hlt, hretSpec, hretEq⟩
      · rw [hretEq]
        exact (hretSpec pc n s hpcB hn hsr).1
      · rw [hretEq]
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', _, hrun⟩ := hretSpec pc n s hpcB hn hsr
        have hdir' := (hlt P pp hchk henv hw hdir pc n s hpcB hn hsr).2.2.1
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' hdir' ⟨m, hm⟩ inv').trans hrun
    · next heq =>
      rw [heq] at hspec
      rcases stepPackLimbDispatchK_spec hchk env henv w hw pcByte hi mem bank hc inv hspec _ with
        ⟨rs, mem', hkSpec, hkEq⟩ | ⟨pcByte', hi', mem', bank', inv', hlt, hkSpec, hkEq⟩
      · rw [hkEq]
        exact (hkSpec pc n s hpcB hn hsr).1
      · rw [hkEq]
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', _, hrun⟩ := hkSpec pc n s hpcB hn hsr
        have hdir' := (hlt P pp hchk henv hw hdir pc n s hpcB hn hsr).2.2.1
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' hdir' ⟨m, hm⟩ inv').trans hrun

/-- Multi-step refinement between `runPackedLoop` (over pre-scaled `pcByte = pc * 8`, `CallBank` +
dirty-frame reuse, chain-validated superops, `LimbKernel`, and `NatDivKernel`) and
`VM.runSafeSlow`. -/
public theorem runPackedLoop_refines_runSafeSlow (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words)
    {s : VM.State} {pcByte pc : USize} {hi mem : ByteArray} {bank : CallBank}
    (hpcB : pcByte = pc * 8)
    (hsr : PackStateRel P s ⟨pc, hi, mem, bank⟩)
    (hdir : pp.dirtyOk = true → bank.dirtyOk = true)
    (hs : VM.SafeHalts P s)
    (inv : PackLoopInv env w pcByte hi mem bank) :
    runPackedLoop env w pcByte hi mem bank inv =
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hs := by
  obtain ⟨n, hn⟩ := hs
  exact runPackedLoop_refines_runSafeSlow_in P pp hchk env henv w hw n s pcByte pc hi mem bank
    hpcB hn hsr hdir ⟨n, hn⟩ inv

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
          ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl pp.words rfl
          (pack_pc_shl3_u pc) hrel (fun _ => rfl) h _
      · obtain ⟨n, hn⟩ := h
        exact runPackedCleanLoop_refines_runSafeSlow_in P pp hchk n
          ⟨pc, hi, mem, [], retCount⟩ pc hi mem (CallBank.ofSavedFrames [] retCount false)
          hn (packStateRel_of_prefix_init ⟨n, hn⟩) ⟨n, hn⟩ _
    | cons s0 rest =>
      dsimp only
      obtain ⟨n, hn⟩ := h
      exact runPackedCleanLoop_refines_runSafeSlow_in P pp hchk n
        ⟨pc, hi, mem, s0 :: rest, retCount⟩ pc hi mem
        (CallBank.ofSavedFrames (s0 :: rest) retCount false)
        hn (packStateRel_of_prefix_init ⟨n, hn⟩) ⟨n, hn⟩ _
  · next hndir =>
    exact runPackedLoop_refines_runSafeSlow P pp hchk
      ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ rfl pp.words rfl (pack_pc_shl3_u pc)
      (packStateRel_of_prefix_init h) (fun hd => absurd hd hndir) h _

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

private theorem runPackedLoop_mem_size_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩)
    (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (s : VM.State) (pcByte pc : USize) (hi mem : ByteArray) (bank : CallBank),
      pcByte = pc * 8 →
      (hn : VM.SafeHaltsIn P n s) →
      PackStateRel P s ⟨pc, hi, mem, bank⟩ →
      (pp.dirtyOk = true → bank.dirtyOk = true) →
      ∀ (inv : PackLoopInv env w pcByte hi mem bank),
        (runPackedLoop env w pcByte hi mem bank inv).2.size = mem.size := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s pcByte pc hi mem bank hpcB hn hsr hdir inv
    rw [runPackedLoop]
    dsimp only
    have hc : PackHaltsByte P pcByte hi mem bank := ⟨pc, n, hpcB, s, hn, hsr⟩
    have hspec := stepPacked_sound P pp hchk env henv w hw pcByte hi mem bank hc hdir inv
    split
    · next rs mem' heq =>
      rw [heq] at hspec
      exact (hspec pc n s hpcB hn hsr).2
    · next pcByte' hi' mem' bank' heq =>
      rw [heq] at hspec
      obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', hsz', _⟩ := hspec pc n s hpcB hn hsr
      have hdir' : pp.dirtyOk = true → bank'.dirtyOk = true := by
        rw [stepPacked_bank_eq heq]; exact hdir
      exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' hdir' _).trans hsz'
    · next heq =>
      rw [heq] at hspec
      obtain ⟨pcByte', hi', bank', inv', hlt, hcallSpec, hcallEq⟩ :=
        CallBank.execCallK_spec hchk env henv w hw pcByte hi mem bank inv hspec _
      rw [hcallEq]
      obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', hsz', _⟩ := hcallSpec pc n s hpcB hn hsr
      have hdir' := (hlt P pp hchk henv hw hdir pc n s hpcB hn hsr).2.2.1
      exact (ih m hmn s' pcByte' pc' hi' mem bank' hpcB' hm hsr' hdir' inv').trans hsz'
    · next heq =>
      rw [heq] at hspec
      rcases CallBank.execRetK_spec hchk env henv w hw pcByte hi mem bank inv hspec _ with
        ⟨rs, mem', hretSpec, hretEq⟩ | ⟨pcByte', hi', mem', bank', inv', hlt, hretSpec, hretEq⟩
      · rw [hretEq]
        exact (hretSpec pc n s hpcB hn hsr).2
      · rw [hretEq]
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', hsz', _⟩ := hretSpec pc n s hpcB hn hsr
        have hdir' := (hlt P pp hchk henv hw hdir pc n s hpcB hn hsr).2.2.1
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' hdir' inv').trans hsz'
    · next heq =>
      rw [heq] at hspec
      rcases stepPackLimbDispatchK_spec hchk env henv w hw pcByte hi mem bank hc inv hspec _ with
        ⟨rs, mem', hkSpec, hkEq⟩ | ⟨pcByte', hi', mem', bank', inv', hlt, hkSpec, hkEq⟩
      · rw [hkEq]
        exact (hkSpec pc n s hpcB hn hsr).2
      · rw [hkEq]
        obtain ⟨pc', m, s', hm, hpcB', hmn, hsr', hsz', _⟩ := hkSpec pc n s hpcB hn hsr
        have hdir' := (hlt P pp hchk henv hw hdir pc n s hpcB hn hsr).2.2.1
        exact (ih m hmn s' pcByte' pc' hi' mem' bank' hpcB' hm hsr' hdir' inv').trans hsz'

/-- Memory-size preservation for `runPackedSafe` (zero reallocation of linear memory). -/
public theorem runPackedSafe_mem_size (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (_lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    (runPackedSafe P pp hchk pc _lo hi mem stk retCount h).2.size = mem.size := by
  have hr : ∀ (bank : CallBank)
      (inv : PackLoopInv ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩
        pp.words (pc <<< 3) hi mem bank),
      (runPackedLoop ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩
        pp.words (pc <<< 3) hi mem bank inv).2.size = mem.size :=
    fun bank inv => by
      obtain ⟨P', pp', hchk', henv', hw', ⟨pc0, n, hpc0, s0, hn0, hsr0⟩, hdir0⟩ := inv
      exact runPackedLoop_mem_size_in P' pp' hchk'
        ⟨pp.fns, pp.consts, pp.cold, pp.limbs, pp.stdKernels⟩ henv'
        pp.words hw' n s0 (pc <<< 3) pc0 hi mem bank hpc0 hn0 hsr0 hdir0
        ⟨P', pp', hchk', henv', hw', ⟨pc0, n, hpc0, s0, hn0, hsr0⟩, hdir0⟩
  have hcl : ∀ (bank : CallBank) (hbh : BankHalts P ⟨pc, hi, mem, bank⟩),
      (runPackedCleanLoop P pp hchk pc hi mem bank hbh).2.size = mem.size := fun bank hbh => by
    obtain ⟨n, hn⟩ := hbh
    exact runPackedCleanLoop_mem_size P pp hchk n pc hi mem bank hn ⟨n, hn⟩
  unfold runPackedSafe
  dsimp only
  split
  · cases stk with
    | nil =>
      dsimp only
      split
      · exact hr _ _
      · exact hcl _ _
    | cons _ _ =>
      dsimp only
      exact hcl _ _
  · exact hr _ _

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
