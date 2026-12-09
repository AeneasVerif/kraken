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

private theorem usize_add_one_toNat {pc : USize} (hlt : pc.toNat + 1 < 2 ^ 32) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hszU : USize.size = 2 ^ System.Platform.numBits := rfl
  have h1 := usize_ofNat_toNat 1 (by decide)
  rw [USize.toNat_add, h1, ← hszU, Nat.mod_eq_of_lt (by omega)]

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

private theorem stepSafe_ret_nil {P : Prog} {pc : USize} {hi mem : ByteArray}
    {retCount : UInt16} (hs : VM.SafeStep P ⟨pc, hi, mem, [], retCount⟩)
    {resBase : Slot} (heq : P.code.uget pc hs.hpc = .ret resBase)
    (hres : Frame.SliceOk hi resBase retCount) :
    VM.stepSafe P ⟨pc, hi, mem, [], retCount⟩ hs =
      .done (Frame.readSlice hi resBase retCount hres hs.hhi) mem := by
  rw [stepSafe_of_instr_eq hs heq ⟨hres, trivial⟩]; rfl

private theorem stepSafe_movI {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {d : Slot} {imm : UInt64} (heq : P.code.uget s.pc hs.hpc = .movI d imm)
    (hd : Frame.SlotOk s.hi d) :
    VM.stepSafe P s hs =
      .next ⟨s.pc + 1, Frame.set s.hi d imm hd hs.hhi, s.mem, s.stk, s.retCount⟩ := by
  rw [stepSafe_of_instr_eq hs heq hd]; rfl

private theorem stepSafe_andI {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {d a : Slot} {imm : UInt64} (heq : P.code.uget s.pc hs.hpc = .andI d a imm)
    (hda : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a) :
    VM.stepSafe P s hs =
      .next ⟨s.pc + 1,
        Frame.set s.hi d (Frame.get s.hi a hda.2 hs.hhi &&& imm) hda.1 hs.hhi,
        s.mem, s.stk, s.retCount⟩ := by
  rw [stepSafe_of_instr_eq hs heq hda]; rfl

private theorem stepSafe_orI {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {d a : Slot} {imm : UInt64} (heq : P.code.uget s.pc hs.hpc = .orI d a imm)
    (hda : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a) :
    VM.stepSafe P s hs =
      .next ⟨s.pc + 1,
        Frame.set s.hi d (Frame.get s.hi a hda.2 hs.hhi ||| imm) hda.1 hs.hhi,
        s.mem, s.stk, s.retCount⟩ := by
  rw [stepSafe_of_instr_eq hs heq hda]; rfl

private theorem stepSafe_addM {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {d a b : Slot} {m : UInt64} (heq : P.code.uget s.pc hs.hpc = .addM d a b m)
    (hdab : Frame.SlotOk s.hi d ∧ Frame.SlotOk s.hi a ∧ Frame.SlotOk s.hi b) :
    VM.stepSafe P s hs =
      .next ⟨s.pc + 1,
        Frame.set s.hi d ((Frame.get s.hi a hdab.2.1 hs.hhi +
          Frame.get s.hi b hdab.2.2 hs.hhi) &&& m) hdab.1 hs.hhi,
        s.mem, s.stk, s.retCount⟩ := by
  rw [stepSafe_of_instr_eq hs heq hdab]; rfl

private theorem stepSafe_jmp {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {tgt : UInt32} (heq : P.code.uget s.pc hs.hpc = .jmp tgt) :
    VM.stepSafe P s hs = .next ⟨tgt.toUSize, s.hi, s.mem, s.stk, s.retCount⟩ := by
  rw [stepSafe_of_instr_eq hs heq trivial]; rfl

private theorem stepSafe_jsgt8 {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {a : Slot} {tgt : UInt32} (heq : P.code.uget s.pc hs.hpc = .jsgt8 a tgt)
    (ha : Frame.SlotOk s.hi a) :
    VM.stepSafe P s hs =
      .next ⟨if (Frame.get s.hi a ha hs.hhi &&& 0xff) - 1 < 0x7f
        then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩ := by
  rw [stepSafe_of_instr_eq hs heq ha]; rfl

private theorem stepSafe_jvgt {P : Prog} {s : VM.State} (hs : VM.SafeStep P s)
    {b i : Slot} {tgt : UInt32} (heq : P.code.uget s.pc hs.hpc = .jvgt b i tgt)
    (hbi : VM.InstrSafe P s (.jvgt b i tgt)) :
    VM.stepSafe P s hs =
      .next ⟨if ld1 s.mem
          (Frame.get s.hi b hbi.1 hs.hhi + Frame.get s.hi i hbi.2.1 hs.hhi).toUSize
          (hbi.2.2 hs.hhi hbi.1 hbi.2.1) - 1 < 0x7f
        then tgt.toUSize else s.pc + 1, s.hi, s.mem, s.stk, s.retCount⟩ := by
  rw [stepSafe_of_instr_eq hs heq hbi]; rfl

private theorem safeHalts_step {P : Prog} {s s' : VM.State}
    (hs : VM.SafeStep P s) (hstep : VM.stepSafe P s hs = .next s')
    (hnext : VM.SafeHalts P s') : VM.SafeHalts P s :=
  let ⟨m, hm⟩ := hnext
  ⟨m + 1, .succ hs fun _ h => by cases hstep.symm.trans h; exact hm⟩

private theorem safeHalts_movI {P : Prog} {pc : USize} {hi mem : ByteArray}
    {stk : List VM.SavedFrame} {retCount : UInt16}
    (hpc : pc.toNat < P.code.size) (hmem : mem.size < USize.size) (hhiU : hi.size < USize.size)
    {d : Slot} {imm : UInt64} (hu : P.code.uget pc hpc = .movI d imm)
    (hd : Frame.SlotOk hi d)
    (hnext : VM.SafeHalts P ⟨pc + 1, Frame.set hi d imm hd hhiU, mem, stk, retCount⟩) :
    VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩ :=
  let hs : VM.SafeStep P ⟨pc, hi, mem, stk, retCount⟩ := ⟨hpc, hmem, hhiU, hu ▸ hd⟩
  safeHalts_step hs (stepSafe_movI hs hu hd) hnext

private theorem safeHalts_jmp {P : Prog} {pc : USize} {hi mem : ByteArray}
    {stk : List VM.SavedFrame} {retCount : UInt16}
    (hpc : pc.toNat < P.code.size) (hmem : mem.size < USize.size) (hhiU : hi.size < USize.size)
    {tgt : UInt32} (hu : P.code.uget pc hpc = .jmp tgt)
    (hnext : VM.SafeHalts P ⟨tgt.toUSize, hi, mem, stk, retCount⟩) :
    VM.SafeHalts P ⟨pc, hi, mem, stk, retCount⟩ :=
  let hs : VM.SafeStep P ⟨pc, hi, mem, stk, retCount⟩ := ⟨hpc, hmem, hhiU, hu ▸ trivial⟩
  safeHalts_step hs (stepSafe_jmp hs hu) hnext

private theorem mkBigPoolProg_uget_ret {n : Nat} {pc : USize}
    (hpc : pc.toNat < (mkBigPoolProg n).code.size) (heq : pc.toNat = n) :
    (mkBigPoolProg n).code.uget pc hpc = .ret 0 := by
  have hpc' : pc.toNat < n + 1 := by rw [mkBigPoolProg_size] at hpc; exact hpc
  change (Array.ofFn _)[pc.toNat]'(by rw [Array.size_ofFn]; exact hpc') = Instr.ret 0
  rw [Array.getElem_ofFn]
  have hnot : ¬ (pc.toNat < n) := by omega
  simp only [hnot, ↓reduceIte]

private theorem mkBigPoolProg_uget_step {n : Nat} {pc : USize}
    (hpc : pc.toNat < (mkBigPoolProg n).code.size) (hlt : pc.toNat < n) :
    (mkBigPoolProg n).code.uget pc hpc =
      let c : UInt64 := (0x123456789abcdef0 : UInt64) ^^^ UInt64.ofNat pc.toNat
      match pc.toNat % 3 with
      | 0 => .movI 0 c
      | 1 => .orI 0 0 c
      | _ => .andI 0 0 c := by
  have hpc' : pc.toNat < n + 1 := by rw [mkBigPoolProg_size] at hpc; exact hpc
  change (Array.ofFn _)[pc.toNat]'(by rw [Array.size_ofFn]; exact hpc') = _
  rw [Array.getElem_ofFn]
  simp only [hlt, ↓reduceIte]

private theorem mkBigPoolProg_haltsIn (n : Nat) (hbig : n + 1 < 2 ^ 30) :
    ∀ k (pc : USize) (hi mem : ByteArray),
      pc.toNat < n + 1 → n - pc.toNat = k →
      hi.size = 8 → mem.size < USize.size →
      VM.SafeHaltsIn (mkBigPoolProg n) k ⟨pc, hi, mem, [], 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro pc hi mem hpc hk0 hhi hmem
    have hhiU : hi.size < USize.size := by
      have := USize.le_size; rw [hhi]; omega
    have hpcP : pc.toNat < (mkBigPoolProg n).code.size := by rw [mkBigPoolProg_size]; exact hpc
    have hu := mkBigPoolProg_uget_ret hpcP (by omega)
    have hs : VM.SafeStep (mkBigPoolProg n) ⟨pc, hi, mem, [], 1⟩ :=
      ⟨hpcP, hmem, hhiU, hu ▸ ⟨slice0_ok hhi, trivial⟩⟩
    exact .zero hs ⟨_, mem, stepSafe_ret_nil hs hu (slice0_ok hhi)⟩
  | succ k ih =>
    intro pc hi mem hpc hkS hhi hmem
    have hhiU : hi.size < USize.size := by
      have := USize.le_size; rw [hhi]; omega
    have hlt : pc.toNat < n := by omega
    have hpcP : pc.toNat < (mkBigPoolProg n).code.size := by rw [mkBigPoolProg_size]; exact hpc
    have hpc1 := usize_add_one_toNat (pc := pc) (by
      have : 2 ^ 30 ≤ 2 ^ 32 := by decide
      omega)
    have hpc1_lt : (pc + 1).toNat < n + 1 := by omega
    have hrem : n - (pc + 1).toNat = k := by omega
    have ihStep : ∀ {d : Slot} {v : UInt64} {hd : Frame.SlotOk hi d},
        VM.SafeHaltsIn (mkBigPoolProg n) k ⟨pc + 1, Frame.set hi d v hd hhiU, mem, [], 1⟩ :=
      fun {_ _ _} => ih (pc + 1) _ mem hpc1_lt hrem ((Frame.set_size _ _ _ _ _).trans hhi) hmem
    have hstep := mkBigPoolProg_uget_step hpcP hlt
    rcases (by omega : pc.toNat % 3 = 0 ∨ pc.toNat % 3 = 1 ∨ pc.toNat % 3 = 2) with
      hm | hm | hm
    · rw [hm] at hstep; dsimp only at hstep
      have hs : VM.SafeStep (mkBigPoolProg n) ⟨pc, hi, mem, [], 1⟩ :=
        ⟨hpcP, hmem, hhiU, hstep ▸ slot0_ok hhi⟩
      refine .succ hs fun s' hs' => ?_
      rw [stepSafe_movI hs hstep (slot0_ok hhi)] at hs'; cases hs'
      exact ihStep
    · rw [hm] at hstep; dsimp only at hstep
      have hda : Frame.SlotOk hi 0 ∧ Frame.SlotOk hi 0 := ⟨slot0_ok hhi, slot0_ok hhi⟩
      have hs : VM.SafeStep (mkBigPoolProg n) ⟨pc, hi, mem, [], 1⟩ :=
        ⟨hpcP, hmem, hhiU, hstep ▸ hda⟩
      refine .succ hs fun s' hs' => ?_
      rw [stepSafe_orI hs hstep hda] at hs'; cases hs'
      exact ihStep
    · rw [hm] at hstep; dsimp only at hstep
      have hda : Frame.SlotOk hi 0 ∧ Frame.SlotOk hi 0 := ⟨slot0_ok hhi, slot0_ok hhi⟩
      have hs : VM.SafeStep (mkBigPoolProg n) ⟨pc, hi, mem, [], 1⟩ :=
        ⟨hpcP, hmem, hhiU, hstep ▸ hda⟩
      refine .succ hs fun s' hs' => ?_
      rw [stepSafe_andI hs hstep hda] at hs'; cases hs'
      exact ihStep

private theorem mkBigPoolProg_safeHalts (n : Nat) (hbig : n + 1 < 2 ^ 30) :
    VM.SafeHalts (mkBigPoolProg n) ⟨0, Frame.initRegs 1, ByteArray.empty, [], 1⟩ := by
  have hmem : ByteArray.empty.size < USize.size :=
    Nat.lt_of_lt_of_le (by decide) USize.le_size
  have hhi : (Frame.initRegs 1).size = 8 := by rw [Frame.initRegs_size]; decide
  have h0 : (0 : USize).toNat = 0 := usize_ofNat_toNat 0 (by decide)
  exact ⟨n, mkBigPoolProg_haltsIn n hbig n 0 (Frame.initRegs 1) ByteArray.empty
    (by rw [h0]; omega) (by rw [h0]; omega) hhi hmem⟩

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

private theorem fusedJumpProg_size (v1 : UInt64) : (fusedJumpProg v1).code.size = 11 := rfl

private theorem fusedJumpProg_uget {v1 : UInt64} {pc : USize}
    (hpc : pc.toNat < (fusedJumpProg v1).code.size) {n : Nat} (hn : pc.toNat = n)
    (hnLt : n < 11) :
    (fusedJumpProg v1).code.uget pc hpc =
      (fusedJumpProg v1).code[n]'(by rw [fusedJumpProg_size]; exact hnLt) := by
  change (fusedJumpProg v1).code[pc.toNat]'hpc = _
  have h : ∀ {a b : Nat} (ha : a < (fusedJumpProg v1).code.size)
      (hb : b < (fusedJumpProg v1).code.size), a = b →
      (fusedJumpProg v1).code[a]'ha = (fusedJumpProg v1).code[b]'hb := by
    intro a b ha hb heq; subst heq; rfl
  exact h hpc (by rw [fusedJumpProg_size]; exact hnLt) hn

private theorem fusedJump_ret (v1 : UInt64) {pc : USize} {hi mem : ByteArray}
    (hpc : pc.toNat < (fusedJumpProg v1).code.size) (h10 : pc.toNat = 10)
    (hhi : hi.size = 40) (hmem : mem.size < USize.size) :
    VM.SafeHalts (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ := by
  have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
  have hu : (fusedJumpProg v1).code.uget pc hpc = .ret 0 :=
    fusedJumpProg_uget hpc h10 (by decide)
  have hs : VM.SafeStep (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ :=
    ⟨hpc, hmem, hhiU, hu ▸ ⟨slice0_5_ok hhi, trivial⟩⟩
  exact ⟨0, .zero hs ⟨_, mem, stepSafe_ret_nil hs hu (slice0_5_ok hhi)⟩⟩

private theorem fusedJump_tail_safe (v1 : UInt64) :
    ∀ k (pc : USize) (hi mem : ByteArray),
      1 ≤ pc.toNat → pc.toNat < 11 → 10 - pc.toNat ≤ k →
      hi.size = 40 → mem.size < USize.size →
      VM.SafeHalts (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro pc hi mem hge hlt hk hhi hmem
    exact fusedJump_ret v1 hlt (by omega) hhi hmem
  | succ k ih =>
    intro pc hi mem hge hlt hk hhi hmem
    by_cases h10 : pc.toNat = 10
    · exact fusedJump_ret v1 hlt h10 hhi hmem
    · have hpc : pc.toNat < (fusedJumpProg v1).code.size := hlt
      have hhiU : hi.size < USize.size := by have := USize.le_size; rw [hhi]; omega
      have hpc1 := usize_add_one_toNat (pc := pc) (by omega)
      have ihStep : ∀ (hi' : ByteArray), hi'.size = 40 →
          VM.SafeHalts (fusedJumpProg v1) ⟨pc + 1, hi', mem, [], 1⟩ :=
        fun hi' hhi' => ih (pc + 1) hi' mem (by omega) (by omega) (by omega) hhi' hmem
      have ihSet : ∀ {d : Slot} {v : UInt64} {hd : Frame.SlotOk hi d},
          VM.SafeHalts (fusedJumpProg v1) ⟨pc + 1, Frame.set hi d v hd hhiU, mem, [], 1⟩ :=
        fun {_ _ _} => ihStep _ ((Frame.set_size _ _ _ _ _).trans hhi)
      have hstep : ∀ n : Nat, 1 ≤ n → n < 10 → pc.toNat = n →
          VM.SafeHalts (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ := by
        intro n _ _ hn
        rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
            n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact safeHalts_movI hpc hmem hhiU (fusedJumpProg_uget hpc hn (by decide))
            (slot_lt5_ok hhi (by decide)) ihSet
        · have h4n : (4 : UInt32).toUSize.toNat = 4 := by rw [UInt32.toNat_toUSize]; decide
          exact safeHalts_jmp hpc hmem hhiU (fusedJumpProg_uget hpc hn (by decide))
            (ih (4 : UInt32).toUSize hi mem (by rw [h4n]; decide) (by rw [h4n]; decide)
              (by rw [h4n]; omega) hhi hmem)
        · exact safeHalts_movI hpc hmem hhiU (fusedJumpProg_uget hpc hn (by decide))
            (slot_lt5_ok hhi (by decide)) ihSet
        · exact safeHalts_movI hpc hmem hhiU (fusedJumpProg_uget hpc hn (by decide))
            (slot_lt5_ok hhi (by decide)) ihSet
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .jsgt8 3 8 :=
            fusedJumpProg_uget hpc hn (by decide)
          have ha : Frame.SlotOk hi 3 := slot_lt5_ok hhi (by decide)
          have hs : VM.SafeStep (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ :=
            ⟨hpc, hmem, hhiU, hu ▸ ha⟩
          have hjs := stepSafe_jsgt8 hs hu ha
          by_cases hcond : (Frame.get hi 3 ha hhiU &&& 0xff) - 1 < 0x7f
          · have h8n : (8 : UInt32).toUSize.toNat = 8 := by rw [UInt32.toNat_toUSize]; decide
            simp only [hcond, ↓reduceIte] at hjs
            exact safeHalts_step hs hjs
              (ih (8 : UInt32).toUSize hi mem (by rw [h8n]; decide) (by rw [h8n]; decide)
                (by rw [h8n]; omega) hhi hmem)
          · simp only [hcond, ↓reduceIte] at hjs
            exact safeHalts_step hs hjs (ihStep hi hhi)
        · exact safeHalts_movI hpc hmem hhiU (fusedJumpProg_uget hpc hn (by decide))
            (slot_lt5_ok hhi (by decide)) ihSet
        · have h9n : (9 : UInt32).toUSize.toNat = 9 := by rw [UInt32.toNat_toUSize]; decide
          exact safeHalts_jmp hpc hmem hhiU (fusedJumpProg_uget hpc hn (by decide))
            (ih (9 : UInt32).toUSize hi mem (by rw [h9n]; decide) (by rw [h9n]; decide)
              (by rw [h9n]; omega) hhi hmem)
        · exact safeHalts_movI hpc hmem hhiU (fusedJumpProg_uget hpc hn (by decide))
            (slot_lt5_ok hhi (by decide)) ihSet
        · have hu : (fusedJumpProg v1).code.uget pc hpc = .addM 0 2 4 0xffffffffffffffff :=
            fusedJumpProg_uget hpc hn (by decide)
          have hdab : Frame.SlotOk hi 0 ∧ Frame.SlotOk hi 2 ∧ Frame.SlotOk hi 4 :=
            ⟨slot_lt5_ok hhi (by decide), slot_lt5_ok hhi (by decide),
              slot_lt5_ok hhi (by decide)⟩
          have hs : VM.SafeStep (fusedJumpProg v1) ⟨pc, hi, mem, [], 1⟩ :=
            ⟨hpc, hmem, hhiU, hu ▸ hdab⟩
          exact safeHalts_step hs (stepSafe_addM hs hu hdab) ihSet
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
  have hbi : VM.InstrSafe (fusedJumpProg v1) ⟨0, hi0, mem, [], 1⟩ (.jvgt 0 1 3) :=
    ⟨slot_lt5_ok hhi (by decide), slot_lt5_ok hhi (by decide), h01⟩
  have hs : VM.SafeStep (fusedJumpProg v1) ⟨0, hi0, mem, [], 1⟩ := ⟨hpc, hmem, hhiU, hu ▸ hbi⟩
  have hjv := stepSafe_jvgt hs hu hbi
  by_cases hcond : ld1 mem (Frame.get hi0 0 (slot_lt5_ok hhi (by decide)) hhiU +
      Frame.get hi0 1 (slot_lt5_ok hhi (by decide)) hhiU).toUSize
      (h01 hhiU (slot_lt5_ok hhi (by decide)) (slot_lt5_ok hhi (by decide))) - 1 < 0x7f
  · have h3n : (3 : UInt32).toUSize.toNat = 3 := by rw [UInt32.toNat_toUSize]; decide
    simp only [hcond, ↓reduceIte] at hjv
    exact safeHalts_step hs hjv
      (fusedJump_tail_safe v1 10 (3 : UInt32).toUSize hi0 mem
        (by rw [h3n]; decide) (by rw [h3n]; decide) (by rw [h3n]; omega) hhi hmem)
  · have h01_nat := usize_add_one_toNat (pc := 0) (by rw [h0]; decide)
    simp only [hcond, ↓reduceIte] at hjv
    exact safeHalts_step hs hjv
      (fusedJump_tail_safe v1 10 (0 + 1) hi0 mem
        (by rw [h01_nat]; decide) (by rw [h01_nat]; decide) (by rw [h01_nat]; omega) hhi hmem)

#guard
  let P := mkBigPoolProg 270
  let pp := packProg P
  let hi := Frame.initRegs 1
  if hchk : checkPacked P pp = true then
    let hSafe := mkBigPoolProg_safeHalts 270 (by decide)
    let rPack := runPackedSafe P pp hchk 0 () hi ByteArray.empty [] 1 hSafe
    let rSafe := VM.runSafe P 0 () hi ByteArray.empty [] 1 hSafe
    pp.cold.isEmpty && pp.consts.size == 270 * 8 && rPack == rSafe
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
  ``slot0_ok, ``slice0_ok, ``usize_ofNat_toNat, ``usize_add_one_toNat,
  ``stepSafe_of_instr_eq, ``stepSafe_ret_nil, ``stepSafe_movI, ``stepSafe_andI, ``stepSafe_orI,
  ``stepSafe_addM, ``stepSafe_jmp, ``stepSafe_jsgt8, ``stepSafe_jvgt,
  ``safeHalts_step, ``safeHalts_movI, ``safeHalts_jmp,
  ``mkBigPoolProg_uget_ret, ``mkBigPoolProg_uget_step,
  ``mkBigPoolProg_haltsIn, ``mkBigPoolProg_safeHalts,
  ``slot_lt5_ok, ``slice0_5_ok, ``initRegs_get_zero,
  ``fusedJumpProg_size, ``fusedJumpProg_uget, ``fusedJump_ret,
  ``fusedJump_tail_safe, ``fusedJump_safeHalts]

end LeanQbeTest.T.FastInterp.Pack64.PoolAndJumps
