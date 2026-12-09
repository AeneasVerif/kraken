/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.FastInterp.FrameLemmas
import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Pack64Lemmas
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp Pack64 Fused Jumps & Big Constant Pool Tests (`Pack64.PoolAndJumps`)

Sharded from `FastInterpPack64Test` (Section 3c): fused `.jvgt`/`.jsgt8` (`112`/`113`) and
`> 256`-entry `UInt16` constant-pool `SafeHalts` proofs and `runPackedSafe == VM.runSafe` checks.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.PoolAndJumps

open LeanQbe.T.FastInterp

private def mkBigPoolCode (n : Nat) : Array Instr :=
  Array.ofFn fun (idx : Fin (n + 1)) =>
    if idx.1 < n then
      let c : UInt64 := (0x123456789abcdef0 : UInt64) ^^^ UInt64.ofNat idx.1
      match idx.1 % 3 with
      | 0 => .movI 0 c
      | 1 => .orI 0 0 c
      | _ => .andI 0 0 c
    else
      .ret 0

private theorem mkBigPoolCode_size (n : Nat) : (mkBigPoolCode n).size = n + 1 := by
  unfold mkBigPoolCode; simp

private def mkBigPoolProg (n : Nat) : Prog :=
  { code := mkBigPoolCode n
  , fns := #[⟨0, (n + 1).toUInt32, 0, 1, 1⟩]
  , fnNames := #["poolTest"] }

private theorem mkBigPoolProg_size (n : Nat) :
    (mkBigPoolProg n).code.size = n + 1 :=
  mkBigPoolCode_size n

private def isPoolChainAux (code : Array Instr) (i : Nat) : Bool :=
  if h : i + 1 < code.size then
    let ok := match code[i] with
      | .movI d _ => d == 0
      | .andI d a _ => d == 0 && a == 0
      | .orI d a _ => d == 0 && a == 0
      | _ => false
    ok && isPoolChainAux code (i + 1)
  else if h2 : i < code.size then
    code[i] == .ret 0
  else
    false

private theorem slot0_ok {hi : ByteArray} (h : hi.size = 8) : Frame.SlotOk hi 0 := by
  unfold Frame.SlotOk; rw [h]; decide

private theorem slice0_ok {hi : ByteArray} (h : hi.size = 8) : Frame.SliceOk hi 0 1 := by
  refine ⟨by decide, fun i hi' => ?_⟩
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have h1 : (1 : UInt16).toNat = 1 := rfl
  rw [h1] at hi'; rw [h0, h]; omega

private theorem usize_ofNat_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (OfNat.ofNat n : USize).toNat = n := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  rw [USize.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

private theorem stepSafe_of_instr_eq {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {ins : Instr} (heq : P.code.uget s.pc hs.hpc = ins)
    (hins : VM.InstrSafe P s ins) :
    VM.stepSafe P s hs =
      (VM.stepSafeAux P P.fns rfl s.pc s.hi s.mem ⟨s.stk, [], s.retCount, 0⟩ hs.hmem hs.hhi
        (fun _ hx => by cases hx) false (fun h => Bool.noConfusion h) ins hins).toStepOut := by
  unfold VM.stepSafe
  revert hins
  rw [← heq]
  intro hins'
  rfl

private theorem poolChain_haltsIn (P : Prog) (hk : ∀ pc : Nat, pc < P.code.size →
    isPoolChainAux P.code pc = true) (hbig : P.code.size < 2 ^ 30) :
    ∀ k (pc : USize) (hi mem : ByteArray),
      pc.toNat < P.code.size → P.code.size - 1 - pc.toNat = k →
      hi.size = 8 → mem.size < USize.size →
      VM.SafeHaltsIn P k ⟨pc, hi, mem, [], 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro pc hi mem hpc hk0 hhi hmem
    have hhiU : hi.size < USize.size := by
      have := USize.le_size; rw [hhi]; omega
    have heq : pc.toNat + 1 = P.code.size := by omega
    have hch := hk pc.toNat hpc
    unfold isPoolChainAux at hch
    have hnot : ¬ (pc.toNat + 1 < P.code.size) := by omega
    simp only [hnot, hpc, ↓reduceDIte, beq_iff_eq] at hch
    have hu : P.code.uget pc hpc = .ret 0 := by simpa [Array.uget] using hch
    have hins' : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.ret 0) := ⟨slice0_ok hhi, trivial⟩
    have hins : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (P.code.uget pc hpc) := by
      rw [hu]; exact hins'
    refine .zero ⟨hpc, hmem, hhiU, hins⟩ ?_
    rw [stepSafe_of_instr_eq _ hu hins']
    exact ⟨_, mem, rfl⟩
  | succ k ih =>
    intro pc hi mem hpc hkS hhi hmem
    have hhiU : hi.size < USize.size := by
      have := USize.le_size; rw [hhi]; omega
    have hlt1 : pc.toNat + 1 < P.code.size := by omega
    have hch := hk pc.toNat hpc
    unfold isPoolChainAux at hch
    simp only [hlt1, ↓reduceDIte, Bool.and_eq_true] at hch
    have hcu : P.code[pc.toNat] = P.code.uget pc hpc := rfl
    rw [hcu] at hch
    have hpc1 : (pc + 1).toNat = pc.toNat + 1 := by
      have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
      have hszU : USize.size = 2 ^ System.Platform.numBits := rfl
      have h1 := usize_ofNat_toNat 1 (by decide)
      rw [USize.toNat_add, h1, ← hszU, Nat.mod_eq_of_lt (by omega)]
    have hins : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (P.code.uget pc hpc) := by
      cases hcur : P.code.uget pc hpc with
      | movI d imm =>
        rw [hcur] at hch
        have h' : d == 0 := by simpa using hch.1
        rw [beq_iff_eq.mp h']; exact slot0_ok hhi
      | andI d a imm =>
        rw [hcur] at hch
        have h' : d == 0 && a == 0 := by simpa using hch.1
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rw [h'.1, h'.2]; exact ⟨slot0_ok hhi, slot0_ok hhi⟩
      | orI d a imm =>
        rw [hcur] at hch
        have h' : d == 0 && a == 0 := by simpa using hch.1
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rw [h'.1, h'.2]; exact ⟨slot0_ok hhi, slot0_ok hhi⟩
      | _ => rw [hcur] at hch; cases hch.1
    refine .succ ⟨hpc, hmem, hhiU, hins⟩ ?_
    intro s' hs'
    cases hcur : P.code.uget pc hpc with
    | movI d imm =>
      have hd : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.movI d imm) := hcur ▸ hins
      have hn : s' = ⟨pc + 1, Frame.set hi d imm hd hhiU, mem, [], 1⟩ := by
        rw [stepSafe_of_instr_eq _ hcur hd] at hs'
        unfold VM.stepSafeAux at hs'; cases hs'; rfl
      rw [hn]
      exact ih (pc + 1) _ mem (by omega) (by omega)
        ((Frame.set_size _ _ _ _ _).trans hhi) hmem
    | andI d a imm =>
      have hd : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.andI d a imm) := hcur ▸ hins
      have hn : s' = ⟨pc + 1,
          Frame.set hi d (Frame.get hi a hd.2 hhiU &&& imm) hd.1 hhiU, mem, [], 1⟩ := by
        rw [stepSafe_of_instr_eq _ hcur hd] at hs'
        unfold VM.stepSafeAux at hs'; cases hs'; rfl
      rw [hn]
      exact ih (pc + 1) _ mem (by omega) (by omega)
        ((Frame.set_size _ _ _ _ _).trans hhi) hmem
    | orI d a imm =>
      have hd : VM.InstrSafe P ⟨pc, hi, mem, [], 1⟩ (.orI d a imm) := hcur ▸ hins
      have hn : s' = ⟨pc + 1,
          Frame.set hi d (Frame.get hi a hd.2 hhiU ||| imm) hd.1 hhiU, mem, [], 1⟩ := by
        rw [stepSafe_of_instr_eq _ hcur hd] at hs'
        unfold VM.stepSafeAux at hs'; cases hs'; rfl
      rw [hn]
      exact ih (pc + 1) _ mem (by omega) (by omega)
        ((Frame.set_size _ _ _ _ _).trans hhi) hmem
    | _ => rw [hcur] at hch; cases hch.1

private theorem isPoolChainAux_all (code : Array Instr) (h0 : isPoolChainAux code 0 = true) :
    ∀ pc, pc < code.size → isPoolChainAux code pc = true := by
  suffices ∀ d i, i + d < code.size → isPoolChainAux code i = true →
      isPoolChainAux code (i + d) = true by
    intro pc hpc
    have h' := this pc 0 (by omega) h0
    rwa [Nat.zero_add] at h'
  intro d
  induction d with
  | zero => intro i _ hi; exact hi
  | succ d ih =>
    intro i hid hi
    have hlt1 : i + 1 < code.size := by omega
    unfold isPoolChainAux at hi
    simp only [hlt1, ↓reduceDIte, Bool.and_eq_true] at hi
    have hstep := ih (i + 1) (by omega) hi.2
    simpa [Nat.add_assoc, Nat.add_comm 1 d] using hstep

private theorem poolChain_safeHalts (P : Prog) (h0 : isPoolChainAux P.code 0 = true)
    (hne : 0 < P.code.size) (hbig : P.code.size < 2 ^ 30) :
    VM.SafeHalts P ⟨0, Frame.initRegs 1, ByteArray.empty, [], 1⟩ := by
  have hmem : ByteArray.empty.size < USize.size :=
    Nat.lt_of_lt_of_le (by decide) USize.le_size
  have hhi : (Frame.initRegs 1).size = 8 := by rw [Frame.initRegs_size]; decide
  have hpc0 : (0 : USize).toNat < P.code.size := hne
  exact ⟨P.code.size - 1, poolChain_haltsIn P (isPoolChainAux_all P.code h0) hbig
    (P.code.size - 1) 0 (Frame.initRegs 1) ByteArray.empty hpc0 rfl hhi hmem⟩

private def fusedJumpProg (v1 : UInt64) : Prog :=
  { code :=
      #[ .jvgt 0 1 3
       , .movI 2 10
       , .jmp 4
       , .movI 2 20
       , .movI 3 v1
       , .jsgt8 3 8
       , .movI 4 1
       , .jmp 9
       , .movI 4 2
       , .addM 0 2 4 0xffffffffffffffff
       , .ret 0 ]
  , fns := #[⟨0, 11, 2, 1, 5⟩]
  , fnNames := #["fusedJumpTest"] }

private theorem slot_lt5_ok {hi : ByteArray} (h : hi.size = 40) {s : Slot} (hs : s.toNat < 5) :
    Frame.SlotOk hi s := by
  unfold Frame.SlotOk; rw [h]; omega

private theorem slice0_5_ok {hi : ByteArray} (h : hi.size = 40) : Frame.SliceOk hi 0 1 := by
  refine ⟨by decide, fun i hi' => ?_⟩
  have h0 : (0 : UInt16).toNat = 0 := rfl
  have h1 : (1 : UInt16).toNat = 1 := rfl
  rw [h1] at hi'; rw [h0, h]; omega

private theorem initRegs_get_zero (n : UInt16) (s : Slot)
    (hs : Frame.SlotOk (Frame.initRegs n) s) (hsz : (Frame.initRegs n).size < USize.size) :
    Frame.get (Frame.initRegs n) s hs hsz = 0 := by
  have hz : ∀ (b : ByteArray) (_ : b = zeroBytes (n.toNat * 8)) j (hj : j < b.size),
      b[j]'hj = 0 := by
    rintro b rfl j hj; exact Array.getElem_replicate ..
  unfold Frame.get Frame.slotGet ld8
  rw [ByteArray.ugetUInt64LE_eq_bytes]
  simp only [hz (Frame.initRegs n) (Frame.initRegs_eq_zeroBytes n)]
  decide

private theorem fusedJump_tail_safe (v1 : UInt64) :
    ∀ k (pc : USize) (hi mem : ByteArray),
      1 ≤ pc.toNat → pc.toNat < 11 → 10 - pc.toNat ≤ k →
      hi.size = 40 → mem.size < USize.size →
      VM.SafeHalts (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro pc hi mem hge hlt hk hhi hmem
    have h10 : pc.toNat = 10 := by omega
    have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
    have hpc : pc.toNat < (fusedJumpProg v1).code.size := hlt
    have hu : (fusedJumpProg v1).code.uget pc hpc = .ret 0 := by
      simp [Array.uget, h10, fusedJumpProg]
    have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.ret 0) :=
      ⟨slice0_5_ok hhi, trivial⟩
    have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
        ((fusedJumpProg v1).code.uget pc hpc) := by
      rw [hu]; exact hins'
    refine ⟨0, .zero ⟨hpc, hmem, hhiU, hins⟩ ?_⟩
    rw [stepSafe_of_instr_eq _ hu hins']; exact ⟨_, mem, rfl⟩
  | succ k ih =>
    intro pc hi mem hge hlt hk hhi hmem
    by_cases h10 : pc.toNat = 10
    · have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
      have hpc : pc.toNat < (fusedJumpProg v1).code.size := hlt
      have hu : (fusedJumpProg v1).code.uget pc hpc = .ret 0 := by
        simp [Array.uget, h10, fusedJumpProg]
      have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.ret 0) :=
        ⟨slice0_5_ok hhi, trivial⟩
      have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
          ((fusedJumpProg v1).code.uget pc hpc) := by
        rw [hu]; exact hins'
      refine ⟨0, .zero ⟨hpc, hmem, hhiU, hins⟩ ?_⟩
      rw [stepSafe_of_instr_eq _ hu hins']; exact ⟨_, mem, rfl⟩
    · have hpc : pc.toNat < (fusedJumpProg v1).code.size := hlt
      have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
      have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
      have hszU : USize.size = 2 ^ System.Platform.numBits := rfl
      have hpc1 : (pc + 1).toNat = pc.toNat + 1 := by
        have h1 := usize_ofNat_toNat 1 (by decide)
        rw [USize.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
      have hstep : ∀ n : Nat, 1 ≤ n → n < 10 → pc.toNat = n →
          VM.SafeHalts (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ := by
        intro n _ _ hn
        rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
            n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 2 10 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 2 10) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 2 10 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 2 10 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; rfl
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .jmp 4 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.jmp 4) := trivial
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have h4 := usize_ofNat_toNat 4 (by decide)
          have ih' := ih 4 hi mem (by rw [h4]; decide) (by rw [h4]; decide)
            (by rw [h4]; omega) hhi hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨4, hi, mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; simp
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 2 20 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 2 20) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 2 20 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 2 20 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; rfl
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 3 v1 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 3 v1) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 3 v1 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 3 v1 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; rfl
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .jsgt8 3 8 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.jsgt8 3 8) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          by_cases hcond : (Frame.get hi 3 (slot_lt5_ok hhi (by decide)) hhiU &&& 0xff) - 1 < 0x7f
          · have h8 := usize_ofNat_toNat 8 (by decide)
            obtain ⟨mT, hmT⟩ := ih 8 hi mem (by rw [h8]; decide) (by rw [h8]; decide)
              (by rw [h8]; omega) hhi hmem
            refine ⟨mT + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
            have hns : s' = ⟨8, hi, mem, [], 1⟩ := by
              rw [stepSafe_of_instr_eq _ hu hins'] at hs'
              dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
              simp only [hcond, ↓reduceIte] at hs'
              cases hs'; simp
            exact hns ▸ hmT
          · obtain ⟨mF, hmF⟩ := ih (pc + 1) hi mem (by omega) (by omega) (by omega) hhi hmem
            refine ⟨mF + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
            have hns : s' = ⟨pc + 1, hi, mem, [], 1⟩ := by
              rw [stepSafe_of_instr_eq _ hu hins'] at hs'
              dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
              simp only [hcond, ↓reduceIte] at hs'
              cases hs'; rfl
            exact hns ▸ hmF
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 4 1 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 4 1) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 4 1 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 4 1 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; rfl
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .jmp 9 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.jmp 9) := trivial
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have h9 := usize_ofNat_toNat 9 (by decide)
          have ih' := ih 9 hi mem (by rw [h9]; decide) (by rw [h9]; decide)
            (by rw [h9]; omega) hhi hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨9, hi, mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; simp
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .movI 4 2 := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ (.movI 4 2) :=
            slot_lt5_ok hhi (by decide)
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 4 2 (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 4 2 (slot_lt5_ok hhi (by decide)) hhiU,
              mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; rfl
          exact hns ▸ hm
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .addM 0 2 4 0xffffffffffffffff := by
            simp [Array.uget, hn, fusedJumpProg]
          have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              (.addM 0 2 4 0xffffffffffffffff) :=
            ⟨slot_lt5_ok hhi (by decide), slot_lt5_ok hhi (by decide),
              slot_lt5_ok hhi (by decide)⟩
          have hins : VM.InstrSafe (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩
              ((fusedJumpProg v1).code.uget pc hpc) := by
            rw [hu]; exact hins'
          have ih' := ih (pc + 1) (Frame.set hi 0
              (Frame.get hi 2 (slot_lt5_ok hhi (by decide)) hhiU +
                Frame.get hi 4 (slot_lt5_ok hhi (by decide)) hhiU &&& 0xffffffffffffffff)
              (slot_lt5_ok hhi (by decide)) hhiU) mem
            (by omega) (by omega) (by omega) ((Frame.set_size _ _ _ _ _).trans hhi) hmem
          obtain ⟨m, hm⟩ := ih'
          refine ⟨m + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
          have hns : s' = ⟨pc + 1, Frame.set hi 0
              (Frame.get hi 2 (slot_lt5_ok hhi (by decide)) hhiU +
                Frame.get hi 4 (slot_lt5_ok hhi (by decide)) hhiU &&& 0xffffffffffffffff)
              (slot_lt5_ok hhi (by decide)) hhiU, mem, [], 1⟩ := by
            rw [stepSafe_of_instr_eq _ hu hins'] at hs'
            dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
            cases hs'; rfl
          exact hns ▸ hm
      exact hstep pc.toNat hge (by omega) rfl

private theorem fusedJump_safeHalts (v1 : UInt64) (b0 : UInt8) :
    VM.SafeHalts (fusedJumpProg v1) ⟨0, Frame.initRegs 5, ByteArray.mk #[b0], [], 1⟩ := by
  let hi0 := Frame.initRegs 5
  let mem := ByteArray.mk #[b0]
  have hhi : hi0.size = 40 := by rw [Frame.initRegs_size]; decide
  have hhiU : hi0.size < USize.size := by have := USize.le_size; rw [hhi]; omega
  have hmem1 : mem.size = 1 := rfl
  have hmem : mem.size < USize.size := by have := USize.le_size; rw [hmem1]; omega
  have h0 := usize_ofNat_toNat 0 (by decide)
  have hpc : (0 : USize).toNat < (fusedJumpProg v1).code.size := by
    rw [h0, show (fusedJumpProg v1).code.size = 11 from rfl]; decide
  have hu : (fusedJumpProg v1).code.uget 0 hpc = .jvgt 0 1 3 := rfl
  have h01 : ∀ (hhi' : hi0.size < USize.size) (hb : Frame.SlotOk hi0 0) (hi' : Frame.SlotOk hi0 1),
      (Frame.get hi0 0 hb hhi' + Frame.get hi0 1 hi' hhi').toUSize.toNat < mem.size := by
    intro hhi' hb hi'
    rw [initRegs_get_zero 5 0 hb hhi', initRegs_get_zero 5 1 hi' hhi']
    change (0 : UInt64).toUSize.toNat < mem.size
    rw [show (0 : UInt64).toUSize = 0 from rfl, h0, hmem1]; decide
  have hins' : VM.InstrSafe (fusedJumpProg v1) ⟨0, hi0, mem, [], 1⟩ (.jvgt 0 1 3) :=
    ⟨slot_lt5_ok hhi (by decide), slot_lt5_ok hhi (by decide), h01⟩
  have hins : VM.InstrSafe (fusedJumpProg v1) ⟨0, hi0, mem, [], 1⟩
      ((fusedJumpProg v1).code.uget 0 hpc) := by
    rw [hu]; exact hins'
  by_cases hcond : ld1 mem (Frame.get hi0 0 (slot_lt5_ok hhi (by decide)) hhiU +
      Frame.get hi0 1 (slot_lt5_ok hhi (by decide)) hhiU).toUSize
      (h01 hhiU (slot_lt5_ok hhi (by decide)) (slot_lt5_ok hhi (by decide))) - 1 < 0x7f
  · have h3 := usize_ofNat_toNat 3 (by decide)
    obtain ⟨mT, hmT⟩ := fusedJump_tail_safe v1 10 3 hi0 mem
      (by rw [h3]; decide) (by rw [h3]; decide) (by rw [h3]; omega) hhi hmem
    refine ⟨mT + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
    have hns : s' = ⟨3, hi0, mem, [], 1⟩ := by
      rw [stepSafe_of_instr_eq _ hu hins'] at hs'
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
      simp only [hcond, ↓reduceIte] at hs'
      cases hs'; simp
    exact hns ▸ hmT
  · have h1 := usize_ofNat_toNat 1 (by decide)
    have h01_nat : (0 + 1 : USize).toNat = 1 := by
      have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
      have hszU : USize.size = 2 ^ System.Platform.numBits := rfl
      rw [USize.toNat_add, h0, h1, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨mF, hmF⟩ := fusedJump_tail_safe v1 10 (0 + 1) hi0 mem
      (by rw [h01_nat]; decide) (by rw [h01_nat]; decide) (by rw [h01_nat]; omega) hhi hmem
    refine ⟨mF + 1, .succ ⟨hpc, hmem, hhiU, hins⟩ fun s' hs' => ?_⟩
    have hns : s' = ⟨0 + 1, hi0, mem, [], 1⟩ := by
      rw [stepSafe_of_instr_eq _ hu hins'] at hs'
      dsimp only [VM.stepSafeAux, VM.LoopOut.toStepOut] at hs'
      simp only [hcond, ↓reduceIte] at hs'
      cases hs'; rfl
    exact hns ▸ hmF

#guard
  let P := mkBigPoolProg 270
  let pp := packProg P
  let hi := Frame.initRegs 1
  if hchk : checkPacked P pp = true then
    if hc0 : isPoolChainAux P.code 0 = true then
      have hszP : P.code.size = 270 + 1 := mkBigPoolProg_size 270
      let hSafe := poolChain_safeHalts P hc0 (by rw [hszP]; decide) (by rw [hszP]; decide)
      let rPack := runPackedSafe P pp hchk 0 () hi ByteArray.empty [] 1 hSafe
      let rSafe := VM.runSafe P 0 () hi ByteArray.empty [] 1 hSafe
      pp.cold.isEmpty && pp.consts.size == 270 * 8 && rPack == rSafe
    else false
  else false

#guard
  let base := mkBigPoolCode 260
  let tail : Array Instr :=
    #[.jeqI 0 0x1111222233334444 261, .movI 0 42, .ret 0]
  let P : Prog :=
    { code := base.extract 0 260 ++ tail
    , fns := #[⟨0, 263, 0, 0, 1⟩]
    , fnNames := #["mixedPoolTest"] }
  let pp := packProg P
  -- 260 distinct constants fit in `consts` (`movI`/`andI`/`orI` `u16`), while late `jeqI`
  -- overflows `8`-bit `internConst8` cleanly into `cold` (`size == 1`) with `checkPacked` = true.
  checkPacked P pp && pp.consts.size == 260 * 8 && pp.cold.size == 1

#guard
  let bVals : List UInt8 := [0, 1, 2, 126, 127, 128, 129, 255]
  let vVals : List UInt64 := [0, 1, 127, 128, 255, 0x101, 0x180]
  vVals.all fun v1 =>
    let P := fusedJumpProg v1
    let pp := packProg P
    match hchk : checkPacked P pp with
    | false => false
    | true =>
      pp.cold.isEmpty && (pp.words[0]! == 112) && (pp.words[5 * 8]! == 113) &&
      bVals.all fun b0 =>
        let mem := ByteArray.mk #[b0]
        let hSafe := fusedJump_safeHalts v1 b0
        let rPack := runPackedSafe P pp hchk 0 () (Frame.initRegs 5) mem [] 1 hSafe
        let rSafe := VM.runSafe P 0 () (Frame.initRegs 5) mem [] 1 hSafe
        let exp0 : UInt64 := if 0 < b0 && b0 < 128 then 20 else 10
        let exp1 : UInt64 :=
          let x := (v1 &&& 0xff)
          if 0 < x && x < 128 then 2 else 1
        rPack == rSafe && rPack.1 == [exp0 + exp1]


#assert_std3 mkBigPoolCode_size
#assert_std3 mkBigPoolProg_size
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``slot0_ok, ``slice0_ok, ``usize_ofNat_toNat, ``stepSafe_of_instr_eq, ``poolChain_haltsIn,
  ``isPoolChainAux_all, ``poolChain_safeHalts, ``slot_lt5_ok, ``slice0_5_ok, ``initRegs_get_zero,
  ``fusedJump_tail_safe, ``fusedJump_safeHalts]

end LeanQbeTest.T.FastInterp.Pack64.PoolAndJumps
