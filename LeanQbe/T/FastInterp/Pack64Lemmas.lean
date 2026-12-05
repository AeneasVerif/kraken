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
between the packed 8-byte `ByteArray` VM (`runPackedLoop` / `runPackedSafe`) and the proved
fast-interpreter semantics (`VM.runSafeLoop` / `VM.runSafe` / `VM.runSafeSlow`), assuming only
Boolean translation validation `checkPacked P pp = true` (zero trust of `packProg`).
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

private theorem runPackedLoop_eq_runSafeLoop_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words) :
    ∀ {n : Nat} {c : VM.LoopCfg},
      VM.PoolHaltsIn P n c →
      ∀ (h40 : c.mem.size < 2 ^ 40) (hc : VM.PoolHalts P c),
        runPackedLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc =
        VM.runSafeLoop P P.code rfl P.fns rfl c.pc c.hi c.mem c.ctl h40 hc
  | 0, c, .zero _ hdone, h40, hc => by
    obtain ⟨rs, mem', hd⟩ := hdone
    rw [runPackedLoop, VM.runSafeLoop]
    dsimp only
    have h1 := (stepPacked_eq_stepLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl
      hc.poolSafe).trans hd
    have h2 := (VM.stepLoop40_eq_stepLoop P P.code rfl P.fns rfl c hc.poolSafe h40
      hc.poolSafe.hpc hc.poolSafe.hins).trans hd
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have e1 : VM.LoopOut.done rs1 mem1 = .done rs mem' := heq1.symm.trans h1
        have e2 : VM.LoopOut.done rs2 mem2 = .done rs mem' := heq2.symm.trans h2
        cases e1; cases e2; rfl
      · next pc2 hi2 mem2 ctl2 heq2 =>
        have e2 : VM.LoopOut.next pc2 hi2 mem2 ctl2 = .done rs mem' := heq2.symm.trans h2
        cases e2
    · next pc1 hi1 mem1 ctl1 heq1 =>
      have e1 : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .done rs mem' := heq1.symm.trans h1
      cases e1
  | _ + 1, c, .succ hc0 hnext, h40, hc => by
    rw [runPackedLoop, VM.runSafeLoop]
    dsimp only
    have hsP := stepPacked_eq_stepLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc.poolSafe
    have hsL := VM.stepLoop40_eq_stepLoop P P.code rfl P.fns rfl c hc.poolSafe h40
      hc.poolSafe.hpc hc.poolSafe.hins
    split
    · next rs1 mem1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have hcomb : VM.LoopOut.done rs1 mem1 = .done rs2 mem2 :=
          heq1.symm.trans (hsP.trans (hsL.symm.trans heq2))
        cases hcomb; rfl
      · next pc2 hi2 mem2 ctl2 heq2 =>
        have hbad : VM.LoopOut.done rs1 mem1 = .next pc2 hi2 mem2 ctl2 :=
          heq1.symm.trans (hsP.trans (hsL.symm.trans heq2))
        cases hbad
    · next pc1 hi1 mem1 ctl1 heq1 =>
      split
      · next rs2 mem2 heq2 =>
        have hbad : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .done rs2 mem2 :=
          heq1.symm.trans (hsP.trans (hsL.symm.trans heq2))
        cases hbad
      · next pc2 hi2 mem2 ctl2 heq2 =>
        have hcomb : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .next pc2 hi2 mem2 ctl2 :=
          heq1.symm.trans (hsP.trans (hsL.symm.trans heq2))
        cases hcomb
        have hstep' : VM.stepLoop P c hc0 = .next pc1 hi1 mem1 ctl1 :=
          hsP.symm.trans heq1
        have h40' : mem1.size < 2 ^ 40 := by
          have hsz := VM.stepLoop_mem_size P c hc0
          rw [hstep'] at hsz
          exact hsz.symm ▸ h40
        exact runPackedLoop_eq_runSafeLoop_in P pp hchk env henv w hw
          (hnext pc1 hi1 mem1 ctl1 hstep') h40' _

/-- Multi-step equivalence between `runPackedLoop` and `VM.runSafeLoop`. -/
public theorem runPackedLoop_eq_runSafeLoop (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words)
    (pc : USize) (hi mem : ByteArray) (ctl : VM.CallStk) (h40 : mem.size < 2 ^ 40)
    (hc : VM.PoolHalts P ⟨pc, hi, mem, ctl⟩) :
    runPackedLoop P pp hchk env henv w hw pc hi mem ctl hc =
    VM.runSafeLoop P P.code rfl P.fns rfl pc hi mem ctl h40 hc := by
  obtain ⟨n, hn⟩ := hc
  exact runPackedLoop_eq_runSafeLoop_in P pp hchk env henv w hw hn h40 ⟨n, hn⟩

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

private theorem runPackedLoop_mem_size_in (P : Prog) (pp : PackedProg)
    (hchk : checkPacked P pp = true) (env : PackEnv)
    (henv : env = ⟨pp.fns, pp.consts, pp.cold⟩) (w : ByteArray) (hw : w = pp.words) :
    ∀ {n : Nat} {c : VM.LoopCfg},
      VM.PoolHaltsIn P n c →
      ∀ (hc : VM.PoolHalts P c),
        (runPackedLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc).2.size = c.mem.size
  | 0, c, .zero hc0 hdone, hc => by
    obtain ⟨rs, mem', hd⟩ := hdone
    rw [runPackedLoop]; dsimp only
    have hsP := (stepPacked_eq_stepLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl
      hc.poolSafe).trans hd
    have hsz := VM.stepLoop_mem_size P c hc0
    have hd' : VM.stepLoop P c hc0 = .done rs mem' := hd
    rw [hd'] at hsz
    split
    · next rs1 mem1 heq1 =>
      have e : VM.LoopOut.done rs1 mem1 = .done rs mem' := heq1.symm.trans hsP
      cases e; exact hsz
    · next pc1 hi1 mem1 ctl1 heq1 =>
      have e : VM.LoopOut.next pc1 hi1 mem1 ctl1 = .done rs mem' := heq1.symm.trans hsP
      cases e
  | _ + 1, c, .succ hc0 hnext, hc => by
    rw [runPackedLoop]; dsimp only
    have hsP := stepPacked_eq_stepLoop P pp hchk env henv w hw c.pc c.hi c.mem c.ctl hc.poolSafe
    have hsz := VM.stepLoop_mem_size P c hc0
    split
    · next rs1 mem1 heq1 =>
      have hstep' : VM.stepLoop P c hc0 = .done rs1 mem1 := hsP.symm.trans heq1
      rw [hstep'] at hsz; exact hsz
    · next pc1 hi1 mem1 ctl1 heq1 =>
      have hstep' : VM.stepLoop P c hc0 = .next pc1 hi1 mem1 ctl1 := hsP.symm.trans heq1
      rw [hstep'] at hsz
      exact (runPackedLoop_mem_size_in P pp hchk env henv w hw
        (hnext pc1 hi1 mem1 ctl1 hstep') _).trans hsz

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
    hn ⟨n, hn⟩

end LeanQbe.T.FastInterp
