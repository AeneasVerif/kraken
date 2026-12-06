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
# Pack64 Verified Refinement & Soundness (`LeanQbe.T.FastInterp.Pack64Lemmas`)

Establishes multi-step functional equivalence (`≤ std3`, zero `unsafe`, zero kernel unfolding)
between the packed 8-byte `ByteArray` VM (`runPackedLoop` / `runPackedSafe`, supporting `disp41` +
`K=32` superinstructions via `PackedStepRel`) and the proved fast-interpreter semantics
(`VM.runSafeLoop` / `VM.runSafe` / `VM.runSafeSlow`), assuming only Boolean translation validation
`checkPacked P pp = true` (zero trust of `packProg`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-- Re-export of translation-validator soundness: every `pc < P.code.size` decodes back to
`P.code[pc]`, and `pp.fns = P.fns`. -/
public theorem pack_checkPacked_sound {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) :
    checkMeta P pp = true ∧
      ∀ (pc : Nat) (hpc : pc < P.code.size),
        decodePacked pp pc = some (P.code[pc]'hpc) :=
  checkPacked_sound hchk

private theorem packedStepRel_done (P : Prog) {c : VM.LoopCfg} {out : VM.LoopOut}
    (hrel : PackedStepRel P c out) :
    ∀ {n : Nat}, VM.PoolHaltsIn P n c →
      ∀ (h40 : c.mem.size < 2 ^ 40) (hph : VM.PoolHalts P c)
        {rs : List UInt64} {mem' : ByteArray},
        out = .done rs mem' →
        VM.runSafeLoop P P.code rfl P.fns rfl c.pc c.hi c.mem c.ctl h40 hph = (rs, mem') ∧
        mem'.size = c.mem.size := by
  induction hrel with
  | one hc out hstep =>
    intro n _ h40 hph rs mem' hout
    have hstep' : VM.stepLoop P _ hc = .done rs mem' := hstep.trans hout
    have hsz := VM.stepLoop_mem_size P _ hc
    rw [hstep'] at hsz
    rw [VM.runSafeLoop]
    dsimp only
    have hL := (VM.stepLoop40_eq_stepLoop P P.code rfl P.fns rfl _ hc h40 hc.hpc hc.hins).trans
      hstep'
    split
    · next rs1 mem1 heq =>
      have e : VM.LoopOut.done rs1 mem1 = .done rs mem' := heq.symm.trans hL
      cases e; exact ⟨rfl, hsz⟩
    · next pc1 hi1 mem1 ctl1 heq =>
      have e : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .done rs mem' := heq.symm.trans hL
      cases e
  | trans hc h1 out rest ih =>
    intro n hn h40 hph rs mem' hout
    obtain ⟨m, rfl, hm⟩ := poolHaltsIn_step_pred hn hc h1
    have hsz := VM.stepLoop_mem_size P _ hc
    rw [h1] at hsz
    have h40' := hsz.symm ▸ h40
    obtain ⟨hrun, hmsz⟩ := ih hm h40' ⟨m, hm⟩ hout
    refine ⟨?_, hmsz.trans hsz⟩
    rw [VM.runSafeLoop]
    dsimp only
    have hL := (VM.stepLoop40_eq_stepLoop P P.code rfl P.fns rfl _ hc h40 hc.hpc hc.hins).trans h1
    split
    · next rs1 mem1 heq =>
      have e : VM.LoopOut.done rs1 mem1 = .next _ _ _ _ := heq.symm.trans hL
      cases e
    · next pc1 hi1 mem1 ctl1 heq =>
      have e : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .next _ _ _ _ := heq.symm.trans hL
      cases e
      exact hrun

private theorem packedStepRel_next (P : Prog) {c : VM.LoopCfg} {out : VM.LoopOut}
    (hrel : PackedStepRel P c out) :
    ∀ {n : Nat}, VM.PoolHaltsIn P n c →
      ∀ {pc' : USize} {hi' mem' : ByteArray} {ctl' : VM.CallStk},
        out = .next pc' hi' mem' ctl' →
        ∃ (m : Nat), m < n ∧ VM.PoolHaltsIn P m ⟨pc', hi', mem', ctl'⟩ ∧
          mem'.size = c.mem.size ∧
          ∀ (h40 : c.mem.size < 2 ^ 40) (h40' : mem'.size < 2 ^ 40)
            (hph : VM.PoolHalts P c) (hph' : VM.PoolHalts P ⟨pc', hi', mem', ctl'⟩),
            VM.runSafeLoop P P.code rfl P.fns rfl c.pc c.hi c.mem c.ctl h40 hph =
            VM.runSafeLoop P P.code rfl P.fns rfl pc' hi' mem' ctl' h40' hph' := by
  induction hrel with
  | one hc out hstep =>
    intro n hn pc' hi' mem' ctl' hout
    have hstep' : VM.stepLoop P _ hc = .next pc' hi' mem' ctl' := hstep.trans hout
    obtain ⟨m, rfl, hm⟩ := poolHaltsIn_step_pred hn hc hstep'
    have hsz := VM.stepLoop_mem_size P _ hc
    rw [hstep'] at hsz
    refine ⟨m, Nat.lt_succ_self m, hm, hsz, fun h40 h40' hph hph' => ?_⟩
    rw [VM.runSafeLoop]
    dsimp only
    have hL := (VM.stepLoop40_eq_stepLoop P P.code rfl P.fns rfl _ hc h40 hc.hpc hc.hins).trans
      hstep'
    split
    · next rs1 mem1 heq =>
      have e : VM.LoopOut.done rs1 mem1 = .next pc' hi' mem' ctl' := heq.symm.trans hL
      cases e
    · next pc1 hi1 mem1 ctl1 heq =>
      have e : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .next pc' hi' mem' ctl' := heq.symm.trans hL
      cases e; rfl
  | trans hc h1 out rest ih =>
    intro n hn pc' hi' mem' ctl' hout
    obtain ⟨k, rfl, hk⟩ := poolHaltsIn_step_pred hn hc h1
    have hsz1 := VM.stepLoop_mem_size P _ hc
    rw [h1] at hsz1
    obtain ⟨m, hmk, hm, hsz2, hrun2⟩ := ih hk hout
    refine ⟨m, Nat.lt_trans hmk (Nat.lt_succ_self k), hm, hsz2.trans hsz1,
      fun h40 h40' hph hph' => ?_⟩
    have h40_1 := hsz1.symm ▸ h40
    rw [VM.runSafeLoop]
    dsimp only
    have hL := (VM.stepLoop40_eq_stepLoop P P.code rfl P.fns rfl _ hc h40 hc.hpc hc.hins).trans h1
    split
    · next rs1 mem1 heq =>
      have e : VM.LoopOut.done rs1 mem1 = .next _ _ _ _ := heq.symm.trans hL
      cases e
    · next pc1 hi1 mem1 ctl1 heq =>
      have e : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .next _ _ _ _ := heq.symm.trans hL
      cases e
      exact hrun2 h40_1 h40' ⟨k, hk⟩ hph'

private theorem runPackedLoop_eq_runSafeLoop_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (c : VM.LoopCfg),
      VM.PoolHaltsIn P n c →
      ∀ (h40 : c.mem.size < 2 ^ 40) (hc : VM.PoolHalts P c),
        runPackedLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc =
        VM.runSafeLoop P P.code rfl P.fns rfl c.pc c.hi c.mem c.ctl h40 hc := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hn h40 hc
    rw [runPackedLoop]
    dsimp only
    have hsound := stepPacked_sound P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc
    split
    · next rs mem' heq =>
      exact (packedStepRel_done P (heq ▸ hsound) hn h40 hc rfl).1.symm
    · next pc' hi' mem' ctl' heq =>
      obtain ⟨m, hmn, hm, hsz, hrun⟩ := packedStepRel_next P (heq ▸ hsound) hn rfl
      have h40' : mem'.size < 2 ^ 40 := by simpa [hsz] using h40
      rw [hrun h40 h40' hc ⟨m, hm⟩]
      exact ih m hmn ⟨pc', hi', mem', ctl'⟩ hm h40' _

/-- Multi-step equivalence between `runPackedLoop` and `VM.runSafeLoop`. -/
public theorem runPackedLoop_eq_runSafeLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk) (h40 : mem.size < 2 ^ 40)
    (hc : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩) :
    runPackedLoop P pp hchk env henv w hw pc hi mem ctl hc =
    VM.runSafeLoop P P.code rfl P.fns rfl pc hi mem ctl h40 hc := by
  obtain ⟨n, hn⟩ := hc
  exact runPackedLoop_eq_runSafeLoop_in P pp hchk env henv w hw n ⟨pc, hi, mem, ctl⟩
    hn h40 ⟨n, hn⟩

/-- Exact equality between `runPackedSafe` and `VM.runSafe` for all linear memories `< 2^40`. -/
public theorem runPackedSafe_eq_runSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) (h40 : mem.size < 2 ^ 40) :
    runPackedSafe P pp hchk pc lo hi mem stk retCount h =
    VM.runSafe P pc lo hi mem stk retCount h := by
  unfold runPackedSafe VM.runSafe
  have hmem64 : mem.size.toUInt64 < (0x10000000000 : UInt64) := by
    have hlt64 : mem.size < 2 ^ 64 := Nat.lt_of_lt_of_le h.safeStep.hmem USize.size_le
    rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    have hc : (0x10000000000 : UInt64).toNat = 2 ^ 40 := by decide
    omega
  simp only [hmem64, ↓reduceDIte]
  exact runPackedLoop_eq_runSafeLoop P pp hchk ⟨pp.fns, pp.consts, pp.cold⟩ rfl pp.words rfl
    pc hi mem ⟨stk, [], retCount, 0⟩ h40 (VM.PoolHalts.of_safeHalts h)

/-- Runtime `UInt64`-guard variant of `runPackedSafe_eq_runSafe` matching `VM.runSafe`'s branch. -/
public theorem runPackedSafe_eq_runSafe_u64 (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩)
    (hlt : mem.size.toUInt64 < (0x10000000000 : UInt64)) :
    runPackedSafe P pp hchk pc lo hi mem stk retCount h =
    VM.runSafe P pc lo hi mem stk retCount h :=
  runPackedSafe_eq_runSafe P pp hchk pc lo hi mem stk retCount h
    (VM.mem_lt_2p40_of_size_u64 h.safeStep.hmem hlt)

/-- Multi-step refinement between `runPackedSafe` and the slow/spec semantics `VM.runSafeSlow`. -/
public theorem runPackedSafe_refines_runSafe (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) (h40 : mem.size < 2 ^ 40) :
    runPackedSafe P pp hchk pc lo hi mem stk retCount h =
    VM.runSafeSlow P pc hi mem stk retCount h := by
  rw [runPackedSafe_eq_runSafe P pp hchk pc lo hi mem stk retCount h h40]
  exact VM.runSafe_eq_slow P pc lo hi mem stk retCount h

private theorem packedStepRel_done_mem_size (P : Prog) {c : VM.LoopCfg} {out : VM.LoopOut}
    (hrel : PackedStepRel P c out) :
    ∀ {rs : List UInt64} {mem' : ByteArray},
      out = .done rs mem' → mem'.size = c.mem.size := by
  induction hrel with
  | one hc out hstep =>
    intro rs mem' hout
    have hstep' : VM.stepLoop P _ hc = .done rs mem' := hstep.trans hout
    have hsz := VM.stepLoop_mem_size P _ hc
    rw [hstep'] at hsz; exact hsz
  | trans hc h1 out rest ih =>
    intro rs mem' hout
    have hsz1 := VM.stepLoop_mem_size P _ hc
    rw [h1] at hsz1
    exact (ih hout).trans hsz1

private theorem runPackedLoop_mem_size_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words) :
    ∀ (n : Nat) (c : VM.LoopCfg),
      VM.PoolHaltsIn P n c →
      ∀ (hc : VM.PoolHalts P c),
        (runPackedLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc).2.size = c.mem.size := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c hn hc
    rw [runPackedLoop]
    dsimp only
    have hsound := stepPacked_sound P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc
    split
    · next rs mem' heq =>
      exact packedStepRel_done_mem_size P (heq ▸ hsound) rfl
    · next pc' hi' mem' ctl' heq =>
      obtain ⟨m, hmn, hm, hsz, _⟩ := packedStepRel_next P (heq ▸ hsound) hn rfl
      exact (ih m hmn ⟨pc', hi', mem', ctl'⟩ hm _).trans hsz

/-- Memory-size preservation for `runPackedSafe` (zero reallocation of linear memory). -/
public theorem runPackedSafe_mem_size (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (pc : USize) (lo : Unit) (hi mem : ByteArray)
    (stk : List VM.SavedFrame) (retCount : UInt16)
    (h : VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩) :
    (runPackedSafe P pp hchk pc lo hi mem stk retCount h).2.size = mem.size := by
  unfold runPackedSafe
  have hc := VM.PoolHalts.of_safeHalts h
  obtain ⟨n, hn⟩ := hc
  exact runPackedLoop_mem_size_in P pp hchk ⟨pp.fns, pp.consts, pp.cold⟩ rfl pp.words rfl
    n ⟨pc, hi, mem, ⟨stk, [], retCount, 0⟩⟩ hn ⟨n, hn⟩

end LeanQbe.T.FastInterp
