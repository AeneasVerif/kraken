/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio.BlockStep
import Kraken.RISCV.Regs
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Field Base Subroutines (`copy_w`, `push8_x18`, `.Llazy_fold_*_reg`)

1. Stack address / slice helpers + generic `execPureBlock_leak_spec` (eliminating per-block leak
   case splits across all pure straight-line subroutines).
2. **`copy_w` / `copy_w8`** (`0x15c..0x16c`): pure `CtReach`.
3. **`push8_x18`** (`0x16c..0x17a`): `XyzzExec` pushing 8 stack words to FIFO2 (`x18`).
4. **`.Llazy_fold_add_reg`** (`0x17c..0x1d8`) & **`.Llazy_fold_sub_reg`** (`0x1d8..0x234`):
   pure `CtReach` via `BlockStep.ctReach_of_execPureBlock` with exact 8-limb radix-`2^32`
   identities modulo `2^256`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-! ## 1. Stack Address, Word & `execPureBlock` Leak Helpers -/

theorem stackAddr_add4 (i : Nat) :
    0x0efc#32 + BitVec.ofNat 32 (4 * i) + 4#32 = 0x0efc#32 + BitVec.ofNat 32 (4 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem stackAddr_addOff (base off : Nat) :
    0x0efc#32 + BitVec.ofNat 32 (4 * base) + BitVec.ofNat 32 (4 * off) =
      0x0efc#32 + BitVec.ofNat 32 (4 * (base + off)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem stackAddr_bounds (base i : Nat) (off : Int64)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i)) (h : base + i < 65) :
    0x0efc ≤ (0x0efc#32 + BitVec.ofNat 32 (4 * base) + off.toBitVec.setWidth 32).toNat ∧
    (0x0efc#32 + BitVec.ofNat 32 (4 * base) + off.toBitVec.setWidth 32).toNat < 0x1000 ∧
    (0x0efc#32 + BitVec.ofNat 32 (4 * base) + off.toBitVec.setWidth 32).toNat % 4 = 0 := by
  rw [hoff, stackAddr_addOff]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem stackAddr_idx (base i : Nat) (off : Int64)
    (hoff : off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * i)) (h : base + i < 65) :
    (⟨((0x0efc#32 + BitVec.ofNat 32 (4 * base) +
        off.toBitVec.setWidth 32).toNat - 0x0efc) / 4,
      by have := stackAddr_bounds base i off hoff h; omega⟩ : Fin 65) = ⟨base + i, h⟩ := by
  apply Fin.ext; dsimp only
  rw [hoff, stackAddr_addOff]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem int64_ofBitVec_zeroExtend_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    Int64.ofBitVec ((BitVec.ofNat 32 n).zeroExtend 64) = Int64.ofNat n := by
  apply Int64.toBitVec_inj.mp
  have h0 : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
  rw [h0, Int64.toBitVec_ofBitVec]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- Overwrite `n` consecutive stack words starting at `dst` with `ws`. -/
noncomputable def stackWriteSlice (st : Fin 65 → BitVec 32) (dst : Nat)
    (ws : List (BitVec 32)) : Fin 65 → BitVec 32 :=
  fun i =>
    if h : dst ≤ i.val ∧ i.val < dst + ws.length then
      ws[i.val - dst]'(by omega)
    else st i

theorem stackWriteSlice_nil (st : Fin 65 → BitVec 32) (dst : Nat) :
    stackWriteSlice st dst [] = st := by
  funext i; unfold stackWriteSlice; simp only [List.length_nil, Nat.add_zero]
  rw [dite_eq_right (by omega)]

theorem stackWriteSlice_cons (st : Fin 65 → BitVec 32) (dst : Nat) (h : dst < 65)
    (w : BitVec 32) (ws : List (BitVec 32)) :
    stackWriteSlice (stackSet st ⟨dst, h⟩ w) (dst + 1) ws =
      stackWriteSlice st dst (w :: ws) := by
  funext i
  unfold stackWriteSlice stackSet
  by_cases h0 : i.val = dst
  · have heq : i = ⟨dst, h⟩ := Fin.ext h0
    have hno : ¬ (dst + 1 ≤ i.val ∧ i.val < dst + 1 + ws.length) := by omega
    have hyes : dst ≤ i.val ∧ i.val < dst + (w :: ws).length := by simp; omega
    rw [dite_eq_right hno, dite_eq_left hyes, ite_eq_left heq]; simp [h0]
  · by_cases h1 : dst + 1 ≤ i.val ∧ i.val < dst + 1 + ws.length
    · have h2 : dst ≤ i.val ∧ i.val < dst + (w :: ws).length := by simp; omega
      rw [dite_eq_left h1, dite_eq_left h2]
      have hidx : i.val - dst = (i.val - (dst + 1)) + 1 := by omega
      simp [hidx]
    · have h2 : ¬ (dst ≤ i.val ∧ i.val < dst + (w :: ws).length) := by simp; omega
      have hne : i ≠ ⟨dst, h⟩ := fun hx => h0 (congrArg Fin.val hx)
      rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right hne]

/-- 1-limb addition with carry out (`a + b` and `c = (a + b < b)`). -/
theorem adc32_spec (a b : BitVec 32) :
    let o := a + b
    let c := if BitVec.ult o b then 1#32 else 0#32
    c.toNat ≤ 1 ∧ o.toNat + 2 ^ 32 * c.toNat = a.toNat + b.toNat := by
  have := a.isLt; have := b.isLt
  dsimp only; simp only [BitVec.ult, BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2 ^ 32
  · have hmod : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat := Nat.mod_eq_of_lt h
    have hf : decide ((a.toNat + b.toNat) % 2 ^ 32 < b.toNat) = false :=
      decide_eq_false (by omega)
    simp only [hf, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat - 2 ^ 32 := by omega
    have ht : decide ((a.toNat + b.toNat) % 2 ^ 32 < b.toNat) = true :=
      decide_eq_true (by omega)
    simp only [ht, ↓reduceIte, BitVec.toNat_ofNat]; omega

/-- 1-limb subtraction with borrow out (`a - b` and `br = (a < b)`). -/
theorem sbb32_spec (a b : BitVec 32) :
    let o := a - b
    let br := if BitVec.ult a b then 1#32 else 0#32
    br.toNat ≤ 1 ∧ o.toNat + b.toNat = a.toNat + 2 ^ 32 * br.toNat := by
  have := a.isLt; have := b.isLt
  dsimp only; simp only [BitVec.ult, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · simp only [decide_eq_true h, ↓reduceIte, BitVec.toNat_ofNat]; omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]; omega

/-- Helper to simplify `stackSet` chains into `stackWriteSlice` for 8 consecutive words. -/
theorem stackSet8_eq_writeSlice (st : Fin 65 → BitVec 32) (dst : Nat) (h : dst + 8 ≤ 65)
    (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    stackSet (stackSet (stackSet (stackSet (stackSet (stackSet (stackSet (stackSet st
      ⟨dst + 0, by omega⟩ w0) ⟨dst + 1, by omega⟩ w1) ⟨dst + 2, by omega⟩ w2)
      ⟨dst + 3, by omega⟩ w3) ⟨dst + 4, by omega⟩ w4) ⟨dst + 5, by omega⟩ w5)
      ⟨dst + 6, by omega⟩ w6) ⟨dst + 7, by omega⟩ w7 =
      stackWriteSlice st dst [w0, w1, w2, w3, w4, w5, w6, w7] := by
  rw [← stackWriteSlice_cons _ _ (by omega), ← stackWriteSlice_cons _ _ (by omega),
    ← stackWriteSlice_cons _ _ (by omega), ← stackWriteSlice_cons _ _ (by omega),
    ← stackWriteSlice_cons _ _ (by omega), ← stackWriteSlice_cons _ _ (by omega),
    ← stackWriteSlice_cons _ _ (by omega), ← stackWriteSlice_cons _ _ (by omega),
    stackWriteSlice_nil]
  simp only [Nat.add_zero, Nat.add_assoc]

/-- Safe congruence cast for `CtReach` (avoids unfolding `xyzzKgTextImg` during unification). -/
theorem ctReach_cast {s1 s1' s2 s2' : MachineState 32} {L L' : LeakTrace 32}
    (h : CtReach s1 s2 L) (h1 : s1 = s1') (h2 : s2 = s2') (hL : L = L') :
    CtReach s1' s2' L' := h1 ▸ h2 ▸ hL ▸ h

theorem stackSlice_writeSlice_same (st : Fin 65 → BitVec 32) (dst n : Nat)
    (ws : List (BitVec 32)) (hfit : dst + n ≤ 65) (hlen : ws.length = n) :
    stackSlice (stackWriteSlice st dst ws) dst n hfit = ws := by
  apply List.ext_getElem (by rw [stackSlice_length, hlen])
  intro k hk _
  rw [stackSlice_length] at hk; rw [stackSlice_getElem _ _ _ _ hk]
  unfold stackWriteSlice
  have hc : dst ≤ dst + k ∧ dst + k < dst + ws.length := by omega
  simp [hc]

theorem stackSlice_writeSlice_disj (st : Fin 65 → BitVec 32) (dst off n : Nat)
    (ws : List (BitVec 32)) (hfit : off + n ≤ 65)
    (hdisj : off + n ≤ dst ∨ dst + ws.length ≤ off) :
    stackSlice (stackWriteSlice st dst ws) off n hfit = stackSlice st off n hfit := by
  apply stackSlice_eq_of_eq hfit
  intro k hk; unfold stackWriteSlice
  have hno : ¬ (dst ≤ off + k ∧ off + k < dst + ws.length) := by omega
  simp [hno]

/-- Exact PC sequence of a straight-line instruction block starting at `pc`. -/
noncomputable def blockPcs (pc : Nat) : List (Nat × Instr) → List Nat
  | [] => []
  | (sz, _) :: rest => pc :: blockPcs (pc + sz) rest

theorem blockPcs_length (pc : Nat) (block : List (Nat × Instr)) :
    (blockPcs pc block).length = block.length := by
  induction block generalizing pc with
  | nil => rfl
  | cons hd rest ih => simp [blockPcs, ih]

private theorem execPureOp_leak_ok {regs regs' : RegFile 32} {st st' : Fin 65 → BitVec 32}
    {pc sz : Nat} {op : Operation} {L : LeakTrace 32}
    (hpc : pc < 2780) (hpure : checkPcsValidPureFast [pc] = true)
    (hex : execPureOp regs st pc sz op = some (regs', st', L)) :
    checkLeakValidPure L = true ∧ fetchPcsOfLeak L = [BitVec.ofNat 32 pc] := by
  have hf1 : checkLeakValidPure [.fetch (BitVec.ofNat 32 pc) sz] = true :=
    checkLeakValidPure_of_fetch_mem hpure (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
      simp [Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)])
  have hmem : ∀ e : LeakEvent 32, e ∈ [LeakEvent.fetch (BitVec.ofNat 32 pc) sz] →
      match e with
      | .fetch p _ => p.toNat ∈ [pc]
      | .store a _ => 0x0efc ≤ a.toNat ∧ a.toNat < 0x1000
      | _ => True := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    simp [Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32)]
  cases op with
  | ADD _ _ _ | SUB _ _ _ | XOR _ _ _ | OR _ _ _ | AND _ _ _ | SLTU _ _ _
  | SLL _ _ _ | SRL _ _ _ | SRA _ _ _ | MUL _ _ _ | MULH _ _ _ | MULHSU _ _ _ | MULHU _ _ _ =>
    cases hex; exact ⟨hf1, rfl⟩
  | ADDI _ _ c | LUI _ c | ANDI _ _ c | ORI _ _ c | XORI _ _ c | SLTIU _ _ c =>
    cases c with
    | int64 _ => cases hex; exact ⟨hf1, rfl⟩
    | _ => simp [execPureOp] at hex
  | SLLI _ _ sh | SRLI _ _ sh | SRAI _ _ sh =>
    unfold execPureOp at hex; dsimp only at hex
    split at hex
    · cases hex; exact ⟨hf1, rfl⟩
    · cases hex
  | LW _ src =>
    rcases src with ⟨base, c⟩
    cases c with
    | int64 off =>
      unfold execPureOp at hex; dsimp only at hex
      split at hex
      · cases hex
        exact ⟨checkLeakValidPure_of_fetch_mem hpure (by
          intro e he; simp only [List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hmem _ (List.mem_cons_self ..)
          · trivial), rfl⟩
      · split at hex
        · cases hex
          exact ⟨checkLeakValidPure_of_fetch_mem hpure (by
            intro e he; simp only [List.cons_append, List.nil_append, List.mem_cons,
              List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact hmem _ (List.mem_cons_self ..)
            · trivial), rfl⟩
        · cases hex
    | _ => simp [execPureOp] at hex
  | SW _ dst =>
    rcases dst with ⟨base, c⟩
    cases c with
    | int64 off =>
      unfold execPureOp at hex; dsimp only at hex
      split at hex
      · rename_i hst; cases hex
        exact ⟨checkLeakValidPure_of_fetch_mem hpure (by
          intro e he; simp only [List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact hmem _ (List.mem_cons_self ..)
          · exact ⟨hst.1, hst.2.1⟩), rfl⟩
      · cases hex
    | _ => simp [execPureOp] at hex
  | _ => simp [execPureOp] at hex

/-- Generic leak-validity & PC-trace theorem for ANY `execPureBlock` (zero manual case splits!). -/
theorem execPureBlock_leak_spec {regs regs' : RegFile 32} {st st' : Fin 65 → BitVec 32}
    {pc : Nat} {block : List (Nat × Instr)} {L : LeakTrace 32}
    (hfit : pc + instrsBytes block ≤ 2780)
    (hpure : checkPcsValidPureFast (blockPcs pc block) = true)
    (hex : execPureBlock regs st pc block = some (regs', st', L)) :
    checkLeakValidPure L = true ∧
    fetchPcsOfLeak L = (blockPcs pc block).map (BitVec.ofNat 32) ∧
    (fetchPcsOfLeak L).length = block.length := by
  induction block generalizing regs st pc L with
  | nil => cases hex; exact ⟨rfl, rfl, rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [instrsBytes] at hfit
    simp only [blockPcs, checkPcsValidPureFast, List.all_cons, Bool.and_eq_true] at hpure
    unfold execPureBlock at hex
    cases h1 : execPureOp regs st pc sz ins.op with
    | none => rw [h1] at hex; cases hex
    | some p1 =>
      rcases p1 with ⟨r1, st1, L1⟩
      rw [h1] at hex; dsimp only at hex
      cases h2 : execPureBlock r1 st1 (pc + sz) rest with
      | none => rw [h2] at hex; cases hex
      | some p2 =>
        rcases p2 with ⟨r2, st2, L2⟩
        rw [h2] at hex; cases hex
        have hpc : pc < 2780 := (of_decide_eq_true hpure.1.1.1).2
        have h1pure : checkPcsValidPureFast [pc] = true := by
          simp only [checkPcsValidPureFast, List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true]
          exact hpure.1
        have h1ok := execPureOp_leak_ok hpc h1pure h1
        have h2ok := ih (by omega) hpure.2 h2
        refine ⟨?_, ?_, ?_⟩
        · rw [checkLeakValidPure_append, h1ok.1, h2ok.1]; rfl
        · rw [fetchPcsOfLeak_append, h1ok.2, h2ok.2.1]; rfl
        · rw [fetchPcsOfLeak_append, List.length_append, h1ok.2, h2ok.2.2]; simp; omega

/-! ## 2. `copy_w` (`0x15e..0x16c`) & `copy_w8` (`0x15c..0x16c`) -/

noncomputable def copyWIterSpecs : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 (-1))⟩) ]

noncomputable def copyWSpecs : List (Nat × Instr) :=
  [(2, ⟨.ADDI .x12 .x0 (.int64 8)⟩)] ++ copyWIterSpecs ++
  [(2, ⟨.BNE .x12 .x0 (.int64 (-10))⟩), (2, ⟨.JALR .x0 .x1 (.int64 0)⟩)]

theorem copyW_specs_ok : checkHalfSpecs 0x15c copyWSpecs = true := by decide +kernel
theorem copyW_iter_ok : checkHalfSpecs 0x15e copyWIterSpecs = true := by decide +kernel
theorem copyW_bne_ok :
    checkHalfSpecs 0x168 [(2, ⟨.BNE .x12 .x0 (.int64 (-10))⟩)] = true := by decide +kernel
theorem copyW_ret_ok :
    checkHalfSpecs 0x16a [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel
theorem copyW_pcs_pure :
    checkPcsValidPureFast [0x15c, 0x15e, 0x160, 0x162, 0x164, 0x166, 0x168, 0x16a] = true := by
  decide +kernel

noncomputable def copyWIterLeak (dst src : Nat) (cont : Bool) : LeakTrace 32 :=
  [ .fetch 0x15e#32 2, .load (0x0efc#32 + BitVec.ofNat 32 (4 * src)) .W32
  , .fetch 0x160#32 2, .store (0x0efc#32 + BitVec.ofNat 32 (4 * dst)) .W32
  , .fetch 0x162#32 2, .fetch 0x164#32 2, .fetch 0x166#32 2
  , .fetch 0x168#32 2, .branch cont ]

noncomputable def copyWLoopLeak (dst src : Nat) : Nat → LeakTrace 32
  | 0 => []
  | 1 => copyWIterLeak dst src false
  | k + 2 => copyWIterLeak dst src true ++ copyWLoopLeak (dst + 1) (src + 1) (k + 1)

private theorem bv_sub1_ofNat (m : Nat) (_hm : m + 1 < 2 ^ 32) :
    BitVec.ofNat 32 (m + 1) + (-1 : Int64).toBitVec.setWidth 32 = BitVec.ofNat 32 m := by
  have hneg : (-1 : Int64).toBitVec.setWidth 32 = -1#32 := by decide
  rw [hneg, show BitVec.ofNat 32 (m + 1) = BitVec.ofNat 32 m + 1#32 from by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]]
  rw [BitVec.add_assoc, show (1#32 : BitVec 32) + -1#32 = 0#32 from by decide, BitVec.add_zero]

private theorem copyW_one_iter_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst src m : Nat} (hdst : dst < 65) (hsrc : src < 65) (hm : m + 1 < 2 ^ 32)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (ha2 : regs.get .x12 = BitVec.ofNat 32 (m + 1)) :
    ∃ r',
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r'.get r = regs.get r) ∧
      r'.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (dst + 1)) ∧
      r'.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + 1)) ∧
      r'.get .x12 = BitVec.ofNat 32 m ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x15e⟩
        ⟨⟨r', mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ (st ⟨src, hsrc⟩)), csrs⟩,
          Int64.ofNat (if m = 0 then 0x16a else 0x15e)⟩
        (copyWIterLeak dst src (decide (m ≠ 0))) := by
  have hbD := stackAddr_bounds dst 0 0 rfl (by omega)
  have hbS := stackAddr_bounds src 0 0 rfl (by omega)
  have hiD : (⟨((0x0efc#32 + BitVec.ofNat 32 (4 * dst) +
      (0 : Int64).toBitVec.setWidth 32).toNat - 0x0efc) / 4, by omega⟩ : Fin 65) =
      ⟨dst, hdst⟩ := by simpa using stackAddr_idx dst 0 0 rfl (by omega)
  have hiS : (⟨((0x0efc#32 + BitVec.ofNat 32 (4 * src) +
      (0 : Int64).toBitVec.setWidth 32).toNat - 0x0efc) / 4, by omega⟩ : Fin 65) =
      ⟨src, hsrc⟩ := by simpa using stackAddr_idx src 0 0 rfl (by omega)
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  have hrun : ∃ r' L5,
      execPureBlock regs st 0x15e copyWIterSpecs =
        some (r', stackSet st ⟨dst, hdst⟩ (st ⟨src, hsrc⟩), L5) ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r'.get r = regs.get r) ∧
      r'.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (dst + 1)) ∧
      r'.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + 1)) ∧
      r'.get .x12 = BitVec.ofNat 32 m ∧
      L5 = [ .fetch 0x15e#32 2, .load (0x0efc#32 + BitVec.ofNat 32 (4 * src)) .W32
           , .fetch 0x160#32 2, .store (0x0efc#32 + BitVec.ofNat 32 (4 * dst)) .W32
           , .fetch 0x162#32 2, .fetch 0x164#32 2, .fetch 0x166#32 2 ] := by
    simp only [copyWIterSpecs, execPureBlock, execPureOp,
      RegFile.get_set_same, RegFile.get_set_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      ha0, ha1, ha2, hbD, hbS, and_self, ↓reduceDIte, hiD, hiS]
    refine ⟨_, _, rfl, fun r h10 h11 h12 h13 => ?_, ?_, ?_, ?_, ?_⟩
    · rw [RegFile.get_set_of_ne _ (Ne.symm h12), RegFile.get_set_of_ne _ (Ne.symm h11),
        RegFile.get_set_of_ne _ (Ne.symm h10), RegFile.get_set_of_ne _ (Ne.symm h13)]
    · simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true, h4, stackAddr_add4]
    · simp only [RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true, h4, stackAddr_add4]
    · simp only [RegFile.get_set_same, ne_eq, reduceCtorEq, not_false_eq_true, bv_sub1_ofNat m hm]
    · simp
  obtain ⟨r', L5, hex5, hpres, ha0', ha1', ha2', hL5⟩ := hrun
  have hct5 := ctReach_of_execPureBlock (csrs := csrs) (by decide) (by decide) copyW_iter_ok hex5
  have h168 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) copyW_bne_ok).1
  have hcond : (r'.get .x12 != r'.get .x0) = decide (m ≠ 0) := by
    rw [ha2', RegFile.get_x0]
    by_cases hm0 : m = 0
    · subst hm0; decide
    · simp only [hm0, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
      intro h; have :=
        congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : m < 2 ^ 32)] at this
      exact hm0 this
  have hbr := ct_step_branch
    (d := ⟨r', mkXyzzKgMem (stackSet st ⟨dst, hdst⟩ (st ⟨src, hsrc⟩)), csrs⟩)
    (tgt := 0x15e) (taken := decide (m ≠ 0)) (by decide) (by decide) (by decide) h168
    (Or.inr (Or.inl ⟨.x12, .x0, -10, rfl, hcond, by decide⟩))
  have hpcEq : (if decide (m ≠ 0) = true then 0x15e else 0x168 + 2) =
      (if m = 0 then 0x16a else 0x15e) := by by_cases hm0 : m = 0 <;> simp [hm0]
  refine ⟨r', hpres, ha0', ha1', ha2', ctReach_cast (hct5.trans hbr) rfl (by rw [hpcEq]) ?_⟩
  rw [hL5]; simp [copyWIterLeak]

theorem copyW_loop_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst src n : Nat} (hn : 1 ≤ n) (hdst : dst + n ≤ 65) (hsrc : src + n ≤ 65)
    (hdisj : dst + n ≤ src ∨ src + n ≤ dst)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (ha2 : regs.get .x12 = BitVec.ofNat 32 n) :
    ∃ regs₁,
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → regs₁.get r = regs.get r) ∧
      regs₁.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (dst + n)) ∧
      regs₁.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + n)) ∧
      regs₁.get .x12 = 0#32 ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x15e⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst (stackSlice st src n hsrc)), csrs⟩,
          Int64.ofNat 0x16a⟩
        (copyWLoopLeak dst src n) := by
  induction n generalizing regs st dst src with
  | zero => omega
  | succ m ih =>
    have hltD : dst < 65 := by omega
    have hltS : src < 65 := by omega
    obtain ⟨r1, hpres1, ha01, ha11, ha21, hiter⟩ :=
      copyW_one_iter_ct (csrs := csrs) hltD hltS (by omega) ha0 ha1 ha2
    let st1 := stackSet st ⟨dst, hltD⟩ (st ⟨src, hltS⟩)
    cases m with
    | zero =>
      have hstEq : stackWriteSlice st dst (stackSlice st src 1 hsrc) = st1 := by
        have hsl : stackSlice st src 1 hsrc = [st ⟨src, hltS⟩] := by
          apply List.ext_getElem (by simp [stackSlice_length])
          intro k hk _
          rw [stackSlice_length] at hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp [stackSlice_getElem]
        rw [hsl, ← stackWriteSlice_cons st dst hltD (st ⟨src, hltS⟩) [], stackWriteSlice_nil]
      exact ⟨r1, hpres1, ha01, ha11, ha21,
        ctReach_cast hiter rfl (by simp [hstEq, st1]) (by simp [copyWLoopLeak])⟩
    | succ m' =>
      obtain ⟨rF, hpresF, ha0F, ha1F, ha2F, hrest⟩ :=
        ih (regs := r1) (st := st1) (dst := dst + 1) (src := src + 1) (by omega) (by omega)
          (by omega) (by omega) ha01 ha11 ha21
      have hsl1 : stackSlice st1 (src + 1) (m' + 1) (by omega) =
          stackSlice st (src + 1) (m' + 1) (by omega) := by
        apply stackSlice_eq_of_eq (by omega)
        intro k hk
        refine stackSet_ne st (fun h => ?_) _
        have hv := congrArg Fin.val h
        dsimp only at hv
        rcases hdisj with hd1 | hd2 <;> omega
      have hslCons : stackSlice st src (m' + 2) hsrc =
          st ⟨src, hltS⟩ :: stackSlice st (src + 1) (m' + 1) (by omega) := by
        apply List.ext_getElem (by simp [stackSlice_length])
        intro k hk _; rw [stackSlice_length] at hk
        cases k with
        | zero => simp [stackSlice_getElem]
        | succ k' =>
          simp only [stackSlice_getElem _ _ _ _ hk, List.getElem_cons_succ,
            stackSlice_getElem _ _ _ _ (by omega : k' < m' + 1)]
          congr 1
          apply Fin.ext
          dsimp only
          omega
      have hstEq : stackWriteSlice st1 (dst + 1) (stackSlice st1 (src + 1) (m' + 1) (by omega)) =
          stackWriteSlice st dst (stackSlice st src (m' + 2) hsrc) := by
        rw [hsl1, hslCons, ← stackWriteSlice_cons st dst hltD]
      have hiter' : CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x15e⟩
          ⟨⟨r1, mkXyzzKgMem st1, csrs⟩, Int64.ofNat 0x15e⟩ (copyWIterLeak dst src true) :=
        ctReach_cast hiter rfl (by simp [st1]) (by simp)
      refine ⟨rF, fun r h10 h11 h12 h13 =>
          (hpresF r h10 h11 h12 h13).trans (hpres1 r h10 h11 h12 h13),
        by rw [ha0F, show dst + 1 + (m' + 1) = dst + (m' + 2) by omega],
        by rw [ha1F, show src + 1 + (m' + 1) = src + (m' + 2) by omega], ha2F,
        ctReach_cast (hiter'.trans hrest) rfl (by rw [hstEq]) (by simp [copyWLoopLeak])⟩

/-- Full `CtReach` spec for `copy_w(a0=dst, a1=src, a2=n)` returning to `ra`. -/
theorem copyW_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst src n raPc : Nat} (hn : 1 ≤ n) (hdst : dst + n ≤ 65) (hsrc : src + n ≤ 65)
    (hdisj : dst + n ≤ src ∨ src + n ≤ dst) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (ha2 : regs.get .x12 = BitVec.ofNat 32 n)
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ regs₁,
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → regs₁.get r = regs.get r) ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x15e⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst (stackSlice st src n hsrc)), csrs⟩,
          Int64.ofNat raPc⟩
        (copyWLoopLeak dst src n ++ [.fetch 0x16a#32 2, .jalr (BitVec.ofNat 32 raPc)]) := by
  obtain ⟨r1, hpres, _, _, _, hloop⟩ := copyW_loop_ct (csrs := csrs) hn hdst hsrc hdisj ha0 ha1 ha2
  have h16a := (fetchDecode_of_halfSpecs_head (by decide) (by decide) copyW_ret_ok).1
  have hra1 : r1.get .x1 = BitVec.ofNat 32 raPc := by
    rw [hpres .x1 (by decide) (by decide) (by decide) (by decide), hra]
  have hret := ct_step_jr
    (d := ⟨r1, mkXyzzKgMem (stackWriteSlice st dst (stackSlice st src n hsrc)), csrs⟩)
    (by decide) (by simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
    h16a hra1
  exact ⟨r1, hpres, hloop.trans (ctReach_cast hret rfl
    (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl)⟩

/-- Full `CtReach` spec for `copy_w8(a0=dst, a1=src)` returning to `ra`. -/
theorem copyW8_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst src raPc : Nat} (hdst : dst + 8 ≤ 65) (hsrc : src + 8 ≤ 65)
    (hdisj : dst + 8 ≤ src ∨ src + 8 ≤ dst) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (ha1 : regs.get .x11 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc) :
    ∃ regs₁,
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → regs₁.get r = regs.get r) ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x15c⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst (stackSlice st src 8 hsrc)), csrs⟩,
          Int64.ofNat raPc⟩
        ([.fetch 0x15c#32 2] ++ copyWLoopLeak dst src 8 ++
          [.fetch 0x16a#32 2, .jalr (BitVec.ofNat 32 raPc)]) := by
  have h15c := (fetchDecode_of_halfSpecs_head (by decide) (by decide) copyW_specs_ok).1
  have hs0 := ct_step_imm (d := ⟨regs, mkXyzzKgMem st, csrs⟩) (by decide) h15c
    (Or.inl ⟨.x0, 8, rfl, rfl⟩)
  let r0 := regs.set .x12 8#32
  have hs0' : CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x15c⟩
      ⟨⟨r0, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x15e⟩ [.fetch 0x15c#32 2] :=
    ctReach_cast hs0 rfl (by simp [r0]) rfl
  obtain ⟨r1, hpres, hrest⟩ := copyW_ct (regs := r0) (st := st) (csrs := csrs) (by decide)
    hdst hsrc hdisj hraLt hraEv (by simp [r0, ha0]) (by simp [r0, ha1]) (by simp [r0])
    (by simp [r0, hra])
  exact ⟨r1, fun r h10 h11 h12 h13 => by
      rw [hpres r h10 h11 h12 h13]
      dsimp only [r0]
      exact RegFile.get_set_of_ne regs (Ne.symm h12) _,
    ctReach_cast (hs0'.trans hrest) rfl rfl (by simp)⟩

/-! ## 3. `push8_x18` (`0x16c..0x17a`): Push 8 Stack Words to FIFO2 (`x18`) -/

noncomputable def push8PreSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x9 .x0 (.int64 8)⟩)
  , (2, ⟨.LW .x14 { base := .x10, offset := .int64 0 }⟩) ]

noncomputable def push8PostAddSpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (2, ⟨.ADDI .x9 .x9 (.int64 (-1))⟩) ]

theorem push8_pre_ok : checkHalfSpecs 0x16c push8PreSpecs = true := by decide +kernel
theorem push8_postAdd_ok : checkHalfSpecs 0x172 push8PostAddSpecs = true := by decide +kernel
theorem push8_bne_ok :
    checkHalfSpecs 0x176 [(2, ⟨.BNE .x9 .x0 (.int64 (-8))⟩)] = true := by decide +kernel
theorem push8_ret_ok :
    checkHalfSpecs 0x178 [(2, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel
theorem push8_pcs_pure :
    checkPcsValidPureFast [0x16c, 0x16e, 0x172, 0x174, 0x176, 0x178] = true := by decide +kernel

private theorem push8_io170 :
    checkBioIoOp 0x170 2 (.ADD .x18 .x0 .x14) = true := by decide +kernel

/-- Exact PC trace of `push8_x18` (42 steps total: 1 init + 8 × 5 loop + 1 ret). -/
noncomputable def push8Pcs : List (BitVec 32) :=
  [0x16c#32] ++
  (List.replicate 8 [0x16e#32, 0x170#32, 0x172#32, 0x174#32, 0x176#32]).flatten ++
  [0x178#32]

theorem push8Pcs_length : push8Pcs.length = 42 := by decide

private theorem push8_iter_exec {c : BioCoreState} {sh : BioSharedState}
    {r : RegFile 32} {st : Fin 65 → BitVec 32} {src k : Nat}
    (hsrc : src + 8 ≤ 65) (hk : k < 8)
    (hrel : XyzzRel c sh r st 0x16e)
    (ha0 : r.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + k)))
    (ha9 : r.get .x9 = BitVec.ofNat 32 (8 - k))
    (hf2 : (sh.fifos.get 2).entries = stackSlice st src k (by omega)) :
    ∃ c' sh' r',
      (∀ clks : List (BitVec 30), clks.length = 5 →
        XyzzExec c sh clks c' sh' [.fifoPush 2 (st ⟨src + k, by omega⟩)]
          [0x16e#32, 0x170#32, 0x172#32, 0x174#32, 0x176#32]) ∧
      XyzzRel c' sh' r' st (if k < 7 then 0x16e else 0x178) ∧
      (∀ reg : Reg, reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x14 → r'.get reg = r.get reg) ∧
      r'.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + k + 1)) ∧
      r'.get .x9 = BitVec.ofNat 32 (7 - k) ∧
      (sh'.fifos.get 2).entries = stackSlice st src (k + 1) (by omega) ∧
      (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh.fifos.get fid) := by
  have h16e := (fetchDecode_of_halfSpecs_head (by decide) (by decide)
    (fetchDecode_of_halfSpecs_head (by decide) (by decide) push8_pre_ok).2).1
  have h176 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) push8_bne_ok).1
  have hlw := ct_step_lw_stack (regs := r) (st := st) (csrs := {}) (idx := ⟨src + k, by omega⟩)
    (by decide) h16e (by simp [ha0])
  obtain ⟨c1, sh1, hEx1, hrel1, hfif1⟩ := xyzzExec_of_ctReach hrel hlw
    (checkLeakValidPure_of_fetch_mem push8_pcs_pure (by simp)) (by decide) (by decide)
  have hw2 : (sh1.fifos.get 2).writable = true := by
    simp only [BioFifo.writable, hfif1, hf2, stackSlice_length, decide_eq_true_eq]
    unfold bioFifoDepth
    omega
  obtain ⟨hv170, d170, hdec170, hsz170, hop170, hwf170⟩ := bioIoOp_of_check push8_io170
  have hpush := xyzz_step_fifoPush_add (d := d170) (fid := 2) (rs := .x14) 0#30 hrel1
    hv170 hdec170 hwf170 hop170 (by decide) hw2 (by rw [hsz170]; decide)
  rw [hsz170] at hpush
  let r1 := r.set .x14 (st ⟨src + k, by omega⟩)
  let sh2 := { sh1 with fifos := sh1.fifos.set 2 ((sh1.fifos.get 2).push (r1.get .x14)) }
  let c2 := { c1 with pc := BitVec.ofNat 32 0x172 }
  have hrel2 : XyzzRel c2 sh2 r1 st 0x172 := hpush.2
  have h4 : (4 : Int64).toBitVec.setWidth 32 = 4#32 := rfl
  have hsub9 : BitVec.ofNat 32 (8 - k) + (-1 : Int64).toBitVec.setWidth 32 =
      BitVec.ofNat 32 (7 - k) := by
    rw [show 8 - k = (7 - k) + 1 by omega]; exact bv_sub1_ofNat (7 - k) (by omega)
  have hrunPost : ∃ r3 Lpost,
      execPureBlock r1 st 0x172 push8PostAddSpecs = some (r3, st, Lpost) ∧
      (∀ reg : Reg, reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x14 → r3.get reg = r.get reg) ∧
      r3.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + k + 1)) ∧
      r3.get .x9 = BitVec.ofNat 32 (7 - k) ∧
      Lpost = [.fetch 0x172#32 2, .fetch 0x174#32 2] := by
    simp only [push8PostAddSpecs, execPureBlock, execPureOp]
    refine ⟨_, _, rfl, fun reg h9 h10 h14 => ?_, ?_, ?_, rfl⟩
    · dsimp only [r1]
      rw [RegFile.get_set_of_ne _ h9.symm, RegFile.get_set_of_ne _ h10.symm,
        RegFile.get_set_of_ne _ h14.symm]
    · simp only [r1, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true, ha0, h4, stackAddr_add4]
    · simp only [r1, RegFile.get_set_of_ne, RegFile.get_set_same, ne_eq, reduceCtorEq,
        not_false_eq_true, ha9, hsub9]
  obtain ⟨r3, Lpost, hexPost, hpres3, ha03, ha93, hLpost⟩ := hrunPost
  have hctAdd := ctReach_of_execPureBlock (csrs := {}) (by decide) (by decide)
    push8_postAdd_ok hexPost
  have hbrCond : (r3.get .x9 != r3.get .x0) = decide (k < 7) := by
    rw [ha93, RegFile.get_x0]
    by_cases h7 : k < 7
    · simp only [h7, decide_true, bne_iff_ne]
      intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
    · have hk7 : k = 7 := by omega
      subst hk7; decide
  have hbr := ct_step_branch (d := ⟨r3, mkXyzzKgMem st, {}⟩) (tgt := 0x16e)
    (taken := decide (k < 7)) (by decide) (by decide) (by decide) h176
    (Or.inr (Or.inl ⟨.x9, .x0, -8, rfl, hbrCond, by decide⟩))
  have hpcTgt : (if decide (k < 7) = true then 0x16e else 0x176 + 2) =
      (if k < 7 then 0x16e else 0x178) := by by_cases h7 : k < 7 <;> simp [h7]
  have hpost := ctReach_cast (hctAdd.trans hbr) rfl (by rw [hpcTgt]) (by rw [hLpost])
  obtain ⟨c3, sh3, hEx3, hrel3, hfif3⟩ := xyzzExec_of_ctReach hrel2 hpost
    (checkLeakValidPure_of_fetch_mem push8_pcs_pure (by
      intro e he
      simp only [List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> first | decide | trivial))
    (by split <;> decide) (by split <;> decide)
  have hf2Out : (sh3.fifos.get 2).entries = stackSlice st src (k + 1) (by omega) := by
    rw [hfif3]
    simp only [sh2, Vec4.get_set_same]
    have hpushE : ((sh1.fifos.get 2).push (r1.get .x14)).entries =
        (sh1.fifos.get 2).entries ++ [st ⟨src + k, by omega⟩] := by
      unfold BioFifo.push
      rw [ite_eq_left hw2]
      dsimp only [r1]
      rw [RegFile.get_set_same r (by decide)]
    rw [hpushE, hfif1, hf2]
    apply List.ext_getElem (by simp [stackSlice_length])
    intro j hj _
    simp only [List.length_append, stackSlice_length, List.length_singleton] at hj
    rw [stackSlice_getElem _ _ _ _ hj]
    by_cases hjk : j < k
    · rw [List.getElem_append_left (by rw [stackSlice_length]; exact hjk),
        stackSlice_getElem _ _ _ _ hjk]
    · have hjeq : j = k := by omega
      subst hjeq
      rw [List.getElem_append_right (by rw [stackSlice_length]; exact Nat.le_refl _)]
      simp [stackSlice_length]
  refine ⟨c3, sh3, r3, fun clks hcl => ?_, hrel3, hpres3, ha03, ha93, hf2Out,
    fun fid hne => by rw [hfif3]; simp only [sh2, Vec4.get_set_of_ne _ hne.symm, hfif1]⟩
  rcases clks with _ | ⟨clk0, clks1⟩; · simp at hcl
  rcases clks1 with _ | ⟨clk1, clks2⟩; · simp at hcl
  have hP1 := (xyzz_step_fifoPush_add (d := d170) (fid := 2) (rs := .x14) clk1 hrel1
    hv170 hdec170 hwf170 hop170 (by decide) hw2 (by rw [hsz170]; decide)).1
  rw [hsz170] at hP1
  have hr1v : r1.get .x14 = st ⟨src + k, by omega⟩ := by simp [r1]
  rw [hr1v] at hP1
  have hcomp := ((hEx1 [clk0] rfl).trans hP1).trans
    (hEx3 clks2 (by simp [fetchPcsOfLeak] at hcl ⊢; omega))
  simpa [fetchPcsOfLeak] using hcomp

/-- Full `XyzzExec` spec for `push8_x18(a0=src)`: pushes `stackSlice st src 8` onto empty FIFO2
(`x18`) and returns to `raPc`. -/
theorem push8_x18_exec {c₀ : BioCoreState} {sh₀ : BioSharedState}
    {regs : RegFile 32} {st : Fin 65 → BitVec 32} {src raPc : Nat}
    (hsrc : src + 8 ≤ 65) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (hrel₀ : XyzzRel c₀ sh₀ regs st 0x16c)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * src))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hf2 : (sh₀.fifos.get 2).entries = []) :
    let ws := stackSlice st src 8 hsrc
    ∃ c₁ sh₁ regs₁,
      (∀ clks : List (BitVec 30), clks.length = 42 →
        XyzzExec c₀ sh₀ clks c₁ sh₁ (ws.map fun w => .fifoPush 2 w) push8Pcs) ∧
      XyzzRel c₁ sh₁ regs₁ st raPc ∧
      (∀ r : Reg, r ≠ .x9 → r ≠ .x10 → r ≠ .x14 → regs₁.get r = regs.get r) ∧
      (sh₁.fifos.get 2).entries = ws ∧
      (∀ fid : FifoId, fid ≠ 2 → sh₁.fifos.get fid = sh₀.fifos.get fid) := by
  have h16c := (fetchDecode_of_halfSpecs_head (by decide) (by decide) push8_pre_ok).1
  have h178 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) push8_ret_ok).1
  have h0ct := ct_step_imm (d := ⟨regs, mkXyzzKgMem st, {}⟩) (by decide) h16c
    (Or.inl ⟨.x0, 8, rfl, rfl⟩)
  let r0 := regs.set .x9 8#32
  have h0ct' : CtReach ⟨⟨regs, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x16c⟩
      ⟨⟨r0, mkXyzzKgMem st, {}⟩, Int64.ofNat 0x16e⟩ [.fetch 0x16c#32 2] :=
    ctReach_cast h0ct rfl (by simp [r0]) rfl
  obtain ⟨cA, shA, hExA, hrelA, hfifA⟩ := xyzzExec_of_ctReach hrel₀ h0ct'
    (checkLeakValidPure_of_fetch_mem push8_pcs_pure (by simp)) (by decide) (by decide)
  have hhd : (sh₀.fifos.get 2).entries = [] := hf2
  have hLoop : ∀ (m : Nat) (hm : m ≤ 8),
      ∃ c' sh' r',
        (∀ clks : List (BitVec 30), clks.length = 5 * m →
          XyzzExec cA shA clks c' sh' ((stackSlice st src m (by omega)).map (.fifoPush 2))
            (List.replicate m [0x16e#32, 0x170#32, 0x172#32, 0x174#32, 0x176#32]).flatten) ∧
        XyzzRel c' sh' r' st (if m < 8 then 0x16e else 0x178) ∧
        (∀ reg : Reg, reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x14 → r'.get reg = r0.get reg) ∧
        r'.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * (src + m)) ∧
        r'.get .x9 = BitVec.ofNat 32 (8 - m) ∧
        (sh'.fifos.get 2).entries = stackSlice st src m (by omega) ∧
        (∀ fid : FifoId, fid ≠ 2 → sh'.fifos.get fid = sh₀.fifos.get fid) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨cA, shA, r0, fun clks hcl => ?_, hrelA, fun _ _ _ _ => rfl,
        by simp [r0, ha0], by simp [r0], by rw [hfifA, hhd]; rfl,
        fun fid _ => by rw [hfifA]⟩
      cases clks with
      | nil => exact XyzzExec.refl hrelA.1
      | cons _ _ => simp at hcl
    | succ k ih =>
      obtain ⟨cK, shK, rK, hExK, hrelK, hpresK, ha0K, ha9K, hf2K, hothK⟩ := ih (by omega)
      have hk8 : k < 8 := by omega
      simp only [hk8, ↓reduceIte] at hrelK
      obtain ⟨cN, shN, rN, hExN, hrelN, hpresN, ha0N, ha9N, hf2N, hothN⟩ :=
        push8_iter_exec hsrc hk8 hrelK ha0K ha9K hf2K
      have hpcEq : (if k < 7 then 0x16e else 0x178) = (if k + 1 < 8 then 0x16e else 0x178) := by
        by_cases h7 : k < 7 <;> simp [h7, show (k + 1 < 8) ↔ (k < 7) by omega]
      rw [hpcEq] at hrelN
      refine ⟨cN, shN, rN, fun clks hcl => ?_, hrelN,
        fun reg h9 h10 h14 => (hpresN reg h9 h10 h14).trans (hpresK reg h9 h10 h14),
        ha0N, by rw [ha9N, show 7 - k = 8 - (k + 1) by omega],
        hf2N, fun fid hne => (hothN fid hne).trans (hothK fid hne)⟩
      rw [show clks = clks.take (5 * k) ++ clks.drop (5 * k) from (List.take_append_drop ..).symm]
      have hslApp : stackSlice st src (k + 1) (by omega) =
          stackSlice st src k (by omega) ++ [st ⟨src + k, by omega⟩] := by
        apply List.ext_getElem (by simp [stackSlice_length])
        intro j hj _; rw [stackSlice_length] at hj; rw [stackSlice_getElem _ _ _ _ hj]
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by rw [stackSlice_length]; exact hjk),
            stackSlice_getElem _ _ _ _ hjk]
        · have hjeq : j = k := by omega
          subst hjeq
          rw [List.getElem_append_right (by rw [stackSlice_length]; exact Nat.le_refl _)]
          simp [stackSlice_length]
      have hrepApp : (List.replicate (k + 1) [0x16e#32, 0x170#32, 0x172#32, 0x174#32,
        0x176#32]).flatten =
          (List.replicate k [0x16e#32, 0x170#32, 0x172#32, 0x174#32, 0x176#32]).flatten ++
          [0x16e#32, 0x170#32, 0x172#32, 0x174#32, 0x176#32] := by
        rw [List.replicate_succ', List.flatten_append]
        simp
      rw [hslApp, List.map_append, List.map_singleton, hrepApp]
      exact (hExK _ (by simp [hcl])).trans (hExN _ (by simp [hcl]; omega))
  obtain ⟨cB, shB, rB, hExB, hrelB, hpresB, _, _, hf2B, hothB⟩ := hLoop 8 (Nat.le_refl _)
  simp only [Nat.lt_irrefl, ↓reduceIte] at hrelB
  have hraB : rB.get .x1 = BitVec.ofNat 32 raPc := by
    rw [hpresB .x1 (by decide) (by decide) (by decide)]; simp [r0, hra]
  have hret := ctReach_cast
    (ct_step_jr (d := ⟨rB, mkXyzzKgMem st, {}⟩) (by decide)
      (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      h178 hraB)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  obtain ⟨cF, shF, hExF, hrelF, hfifF⟩ := xyzzExec_of_ctReach hrelB hret
    (checkLeakValidPure_of_fetch_mem push8_pcs_pure (by
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> first | decide | trivial))
    hraLt hraEv
  refine ⟨cF, shF, rB, fun clks hcl => ?_, hrelF,
    fun reg h9 h10 h14 => (hpresB reg h9 h10 h14).trans (by
      dsimp only [r0]; rw [RegFile.get_set_of_ne _ h9.symm]),
    by rw [hfifF, hf2B], fun fid hne => by rw [hfifF, hothB fid hne]⟩
  rcases clks with _ | ⟨clk0, rest⟩; · simp at hcl
  have hrestLen : rest.length = 41 := by simp at hcl; omega
  have hclksEq : clk0 :: rest = [clk0] ++ (rest.take 40 ++ rest.drop 40) := by
    simp [List.take_append_drop]
  rw [hclksEq]
  have hE0 := hExA [clk0] rfl
  have hEB := hExB (rest.take 40) (by rw [List.length_take, hrestLen]; decide)
  have hEF := hExF (rest.drop 40) (by rw [List.length_drop, hrestLen]; simp [fetchPcsOfLeak])
  have hcomp := hE0.trans (hEB.trans hEF)
  simpa [push8Pcs, fetchPcsOfLeak, List.append_assoc] using hcomp

/-! ## 4. `.Llazy_fold_add_reg` (`0x17c..0x1d8`) & `.Llazy_fold_sub_reg` (`0x1d8..0x234`) -/

/-- Value of an 8-word field element stored at stack word offset `off`. -/
noncomputable def evalStack8 (st : Fin 65 → BitVec 32) (off : Nat) (h : off + 8 ≤ 65) : Nat :=
  evalWords32 (stackSlice st off 8 h)

theorem evalStack8_lt (st : Fin 65 → BitVec 32) (off : Nat) (h : off + 8 ≤ 65) :
    evalStack8 st off h < 2 ^ 256 :=
  evalWords32_8_lt (stackSlice_length st off 8 h)

noncomputable def lazyFoldAddBodySpecs : List (Nat × Instr) :=
  [ (2, ⟨.ADD .x8 .x8 .x15⟩)
  , (2, ⟨.SW .x8 { base := .x10, offset := .int64 0 }⟩)
  , (4, ⟨.SLTU .x14 .x8 .x15⟩)
  , (2, ⟨.ADD .x9 .x9 .x14⟩)
  , (2, ⟨.SW .x9 { base := .x10, offset := .int64 4 }⟩)
  , (4, ⟨.SLTU .x14 .x9 .x14⟩)
  , (4, ⟨.ADD .x3 .x3 .x14⟩)
  , (4, ⟨.SLTU .x14 .x3 .x14⟩)
  , (4, ⟨.SUB .x14 .x15 .x14⟩)
  , (4, ⟨.SW .x3 { base := .x10, offset := .int64 8 }⟩)
  , (4, ⟨.SUB .x13 .x4 .x14⟩)
  , (4, ⟨.SLTU .x14 .x4 .x14⟩)
  , (4, ⟨.SW .x13 { base := .x10, offset := .int64 12 }⟩)
  , (4, ⟨.SUB .x13 .x26 .x14⟩)
  , (4, ⟨.SLTU .x14 .x26 .x14⟩)
  , (4, ⟨.SW .x13 { base := .x10, offset := .int64 16 }⟩)
  , (4, ⟨.SUB .x13 .x27 .x14⟩)
  , (4, ⟨.SLTU .x14 .x27 .x14⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 20 }⟩)
  , (2, ⟨.ADD .x14 .x14 .x15⟩)
  , (4, ⟨.SUB .x13 .x11 .x14⟩)
  , (4, ⟨.SLTU .x14 .x11 .x14⟩)
  , (4, ⟨.SW .x13 { base := .x10, offset := .int64 24 }⟩)
  , (4, ⟨.SUB .x15 .x15 .x14⟩)
  , (2, ⟨.ADD .x12 .x12 .x15⟩)
  , (2, ⟨.SW .x12 { base := .x10, offset := .int64 28 }⟩) ]

noncomputable def lazyFoldSubBodySpecs : List (Nat × Instr) :=
  [ (4, ⟨.SLTU .x14 .x8 .x15⟩)
  , (2, ⟨.SUB .x8 .x8 .x15⟩)
  , (2, ⟨.SW .x8 { base := .x10, offset := .int64 0 }⟩)
  , (4, ⟨.SLTU .x13 .x9 .x14⟩)
  , (2, ⟨.SUB .x9 .x9 .x14⟩)
  , (2, ⟨.SW .x9 { base := .x10, offset := .int64 4 }⟩)
  , (4, ⟨.SLTU .x14 .x3 .x13⟩)
  , (4, ⟨.SUB .x3 .x3 .x13⟩)
  , (4, ⟨.SUB .x14 .x15 .x14⟩)
  , (4, ⟨.SW .x3 { base := .x10, offset := .int64 8 }⟩)
  , (4, ⟨.ADD .x13 .x4 .x14⟩)
  , (4, ⟨.SLTU .x14 .x13 .x14⟩)
  , (4, ⟨.SW .x13 { base := .x10, offset := .int64 12 }⟩)
  , (4, ⟨.ADD .x13 .x26 .x14⟩)
  , (4, ⟨.SLTU .x14 .x13 .x14⟩)
  , (4, ⟨.SW .x13 { base := .x10, offset := .int64 16 }⟩)
  , (4, ⟨.ADD .x13 .x27 .x14⟩)
  , (4, ⟨.SLTU .x14 .x13 .x14⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 20 }⟩)
  , (2, ⟨.ADD .x14 .x14 .x15⟩)
  , (4, ⟨.ADD .x13 .x11 .x14⟩)
  , (4, ⟨.SLTU .x14 .x13 .x14⟩)
  , (4, ⟨.SW .x13 { base := .x10, offset := .int64 24 }⟩)
  , (4, ⟨.SUB .x14 .x14 .x15⟩)
  , (2, ⟨.ADD .x12 .x12 .x14⟩)
  , (2, ⟨.SW .x12 { base := .x10, offset := .int64 28 }⟩) ]

theorem lazyFoldAdd_body_ok : checkHalfSpecs 0x17c lazyFoldAddBodySpecs = true := by decide +kernel
theorem lazyFoldAdd_ret_ok :
    checkHalfSpecs 0x1d4 [(4, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel
theorem lazyFoldSub_body_ok : checkHalfSpecs 0x1d8 lazyFoldSubBodySpecs = true := by decide +kernel
theorem lazyFoldSub_ret_ok :
    checkHalfSpecs 0x230 [(4, ⟨.JALR .x0 .x1 (.int64 0)⟩)] = true := by decide +kernel

theorem lazyFoldAdd_body_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x17c lazyFoldAddBodySpecs) = true := by decide +kernel
theorem lazyFoldAdd_ret_pure : checkPcsValidPureFast [0x1d4] = true := by decide +kernel
theorem lazyFoldSub_body_pcs_pure :
    checkPcsValidPureFast (blockPcs 0x1d8 lazyFoldSubBodySpecs) = true := by decide +kernel
theorem lazyFoldSub_ret_pure : checkPcsValidPureFast [0x230] = true := by decide +kernel

/-- Exact 8-limb atomic arithmetic identity for `.Llazy_fold_add_reg`. -/
theorem lazyFoldAdd_arith (w0 w1 w2 w3 w4 w5 w6 w7 k : BitVec 32) (hk : k.toNat ≤ 3)
    (o0 c0 o1 c1 o2 c2 d3 o3 b3 o4 b4 o5 b5 d6 o6 b6 d7 o7 : BitVec 32)
    (ho0 : o0 = w0 + k) (hc0 : c0 = if BitVec.ult o0 k then 1#32 else 0#32)
    (ho1 : o1 = w1 + c0) (hc1 : c1 = if BitVec.ult o1 c0 then 1#32 else 0#32)
    (ho2 : o2 = w2 + c1) (hc2 : c2 = if BitVec.ult o2 c1 then 1#32 else 0#32)
    (hd3 : d3 = k - c2)
    (ho3 : o3 = w3 - d3) (hb3 : b3 = if BitVec.ult w3 d3 then 1#32 else 0#32)
    (ho4 : o4 = w4 - b3) (hb4 : b4 = if BitVec.ult w4 b3 then 1#32 else 0#32)
    (ho5 : o5 = w5 - b4) (hb5 : b5 = if BitVec.ult w5 b4 then 1#32 else 0#32)
    (hd6 : d6 = b5 + k)
    (ho6 : o6 = w6 - d6) (hb6 : b6 = if BitVec.ult w6 d6 then 1#32 else 0#32)
    (hd7 : d7 = k - b6) (ho7 : o7 = w7 + d7) :
    evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] =
      (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + k.toNat * p256Delta) % 2 ^ 256 := by
  have hd : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := p256Delta_formula
  have h0 := adc32_spec w0 k; dsimp only at h0; rw [← ho0, ← hc0] at h0
  have h1 := adc32_spec w1 c0; dsimp only at h1; rw [← ho1, ← hc1] at h1
  have h2 := adc32_spec w2 c1; dsimp only at h2; rw [← ho2, ← hc2] at h2
  have h3d := sbb32_spec k c2; dsimp only at h3d; rw [← hd3] at h3d
  have h3 := sbb32_spec w3 d3; dsimp only at h3; rw [← ho3, ← hb3] at h3
  have h4 := sbb32_spec w4 b3; dsimp only at h4; rw [← ho4, ← hb4] at h4
  have h5 := sbb32_spec w5 b4; dsimp only at h5; rw [← ho5, ← hb5] at h5
  have h6d : d6.toNat = b5.toNat + k.toNat := by
    rw [hd6, BitVec.toNat_add]; have := h5.1; omega
  have h6 := sbb32_spec w6 d6; dsimp only at h6; rw [← ho6, ← hb6] at h6
  have h7d := sbb32_spec k b6; dsimp only at h7d; rw [← hd7] at h7d
  have h7 := adc32_spec w7 d7; dsimp only at h7; rw [← ho7] at h7
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  have := w4.isLt; have := w5.isLt; have := w6.isLt; have := w7.isLt
  have := o0.isLt; have := o1.isLt; have := o2.isLt; have := o3.isLt
  have := o4.isLt; have := o5.isLt; have := o6.isLt; have := o7.isLt
  have := d3.isLt; have := d7.isLt
  have hOlt : evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] < 2 ^ 256 := evalWords32_8_lt rfl
  have hc2k : c2.toNat ≤ k.toNat := by by_cases hk0 : k.toNat = 0 <;> omega
  have hb6k : b6.toNat ≤ k.toNat := by by_cases hk0 : k.toNat = 0 <;> omega
  have hlin : evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] +
      2 ^ 256 * (if BitVec.ult o7 d7 then 1#32 else 0#32).toNat =
      evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + k.toNat * p256Delta := by
    simp only [evalWords32, LimbGrind.evalRadix, List.map]; rw [hd]
    have hd3' : d3.toNat + c2.toNat = k.toNat := by omega
    have hd7' : d7.toNat + b6.toNat = k.toNat := by omega
    lia
  have hmod := congrArg (· % 2 ^ 256) hlin
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hOlt] at hmod
  exact hmod

/-- Exact 8-limb atomic arithmetic identity for `.Llazy_fold_sub_reg`. -/
theorem lazyFoldSub_arith (w0 w1 w2 w3 w4 w5 w6 w7 k : BitVec 32) (hk : k.toNat ≤ 4)
    (b0 o0 b1 o1 b2 o2 d3 o3 c3 o4 c4 o5 c5 d6 o6 c6 d7 o7 : BitVec 32)
    (hb0 : b0 = if BitVec.ult w0 k then 1#32 else 0#32) (ho0 : o0 = w0 - k)
    (hb1 : b1 = if BitVec.ult w1 b0 then 1#32 else 0#32) (ho1 : o1 = w1 - b0)
    (hb2 : b2 = if BitVec.ult w2 b1 then 1#32 else 0#32) (ho2 : o2 = w2 - b1)
    (hd3 : d3 = k - b2)
    (ho3 : o3 = w3 + d3) (hc3 : c3 = if BitVec.ult o3 d3 then 1#32 else 0#32)
    (ho4 : o4 = w4 + c3) (hc4 : c4 = if BitVec.ult o4 c3 then 1#32 else 0#32)
    (ho5 : o5 = w5 + c4) (hc5 : c5 = if BitVec.ult o5 c4 then 1#32 else 0#32)
    (hd6 : d6 = c5 + k)
    (ho6 : o6 = w6 + d6) (hc6 : c6 = if BitVec.ult o6 d6 then 1#32 else 0#32)
    (hd7 : d7 = c6 - k) (ho7 : o7 = w7 + d7) :
    evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] =
      (evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 4 * 2 ^ 256 - k.toNat * p256Delta) %
        2 ^ 256 := by
  have hd : p256Delta = 2 ^ 224 - 2 ^ 192 - 2 ^ 96 + 1 := p256Delta_formula
  have h0 := sbb32_spec w0 k; dsimp only at h0; rw [← ho0, ← hb0] at h0
  have h1 := sbb32_spec w1 b0; dsimp only at h1; rw [← ho1, ← hb1] at h1
  have h2 := sbb32_spec w2 b1; dsimp only at h2; rw [← ho2, ← hb2] at h2
  have h3d := sbb32_spec k b2; dsimp only at h3d; rw [← hd3] at h3d
  have h3 := adc32_spec w3 d3; dsimp only at h3; rw [← ho3, ← hc3] at h3
  have h4 := adc32_spec w4 c3; dsimp only at h4; rw [← ho4, ← hc4] at h4
  have h5 := adc32_spec w5 c4; dsimp only at h5; rw [← ho5, ← hc5] at h5
  have h6d : d6.toNat = c5.toNat + k.toNat := by
    rw [hd6, BitVec.toNat_add]; have := h5.1; omega
  have h6 := adc32_spec w6 d6; dsimp only at h6; rw [← ho6, ← hc6] at h6
  have h7d := sbb32_spec c6 k; dsimp only at h7d; rw [← hd7] at h7d
  have h7 := adc32_spec w7 d7; dsimp only at h7; rw [← ho7] at h7
  have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
  have := w4.isLt; have := w5.isLt; have := w6.isLt; have := w7.isLt
  have := o0.isLt; have := o1.isLt; have := o2.isLt; have := o3.isLt
  have := o4.isLt; have := o5.isLt; have := o6.isLt; have := o7.isLt
  have := d3.isLt; have := d7.isLt
  have hOlt : evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] < 2 ^ 256 := evalWords32_8_lt rfl
  have hb2k : b2.toNat ≤ k.toNat := by by_cases hk0 : k.toNat = 0 <;> omega
  have hlin : evalWords32 [o0, o1, o2, o3, o4, o5, o6, o7] +
      2 ^ 256 * (4 + (if BitVec.ult o7 d7 then 1#32 else 0#32).toNat -
        (if BitVec.ult c6 k then 1#32 else 0#32).toNat) =
      evalWords32 [w0, w1, w2, w3, w4, w5, w6, w7] + 4 * 2 ^ 256 - k.toNat * p256Delta := by
    simp only [evalWords32, LimbGrind.evalRadix, List.map]; rw [hd]
    have hd3' : d3.toNat + b2.toNat = k.toNat := by omega
    lia
  have hmod := congrArg (· % 2 ^ 256) hlin
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hOlt] at hmod
  exact hmod

/-- Exact secret-independent PC trace of `.Llazy_fold_add_reg` (27 steps). -/
noncomputable def lazyFoldAddPcs : List (BitVec 32) :=
  (blockPcs 0x17c lazyFoldAddBodySpecs).map (BitVec.ofNat 32) ++ [0x1d4#32]

/-- Exact secret-independent PC trace of `.Llazy_fold_sub_reg` (27 steps). -/
noncomputable def lazyFoldSubPcs : List (BitVec 32) :=
  (blockPcs 0x1d8 lazyFoldSubBodySpecs).map (BitVec.ofNat 32) ++ [0x230#32]

theorem lazyFoldAddPcs_length : lazyFoldAddPcs.length = 27 := by decide
theorem lazyFoldSubPcs_length : lazyFoldSubPcs.length = 27 := by decide

/-- Pure `CtReach` spec for `.Llazy_fold_add_reg` (`0x17c..0x1d8`, 27 instructions, 0 branches):
folds `a5 * p256Delta` (`a5 ≤ 3`) into `(s0, s1, gp, tp, x26, x27, a1, a2)`, writes 8 words to
stack `dst`, and returns to `raPc`. -/
theorem lazyFoldAdd_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst raPc : Nat} (hdst : dst + 8 ≤ 65) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hk : (regs.get .x15).toNat ≤ 3) :
    ∃ regs₁ outWs L,
      outWs.length = 8 ∧
      evalWords32 outWs =
        (evalWords32 [regs.get .x8, regs.get .x9, regs.get .x3, regs.get .x4,
          regs.get .x26, regs.get .x27, regs.get .x11, regs.get .x12] +
          (regs.get .x15).toNat * p256Delta) % 2 ^ 256 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = lazyFoldAddPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x17c⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst outWs), csrs⟩, Int64.ofNat raPc⟩ L := by
  have hbytes : instrsBytes lazyFoldAddBodySpecs = 0x58 := by decide
  let w0 := regs.get .x8; let w1 := regs.get .x9; let w2 := regs.get .x3; let w3 := regs.get .x4
  let w4 := regs.get .x26; let w5 := regs.get .x27; let w6 := regs.get .x11; let w7 := regs.get .x12
  let k := regs.get .x15
  let o0 := w0 + k; let c0 := if BitVec.ult o0 k then 1#32 else 0#32
  let o1 := w1 + c0; let c1 := if BitVec.ult o1 c0 then 1#32 else 0#32
  let o2 := w2 + c1; let c2 := if BitVec.ult o2 c1 then 1#32 else 0#32
  let d3 := k - c2
  let o3 := w3 - d3; let b3 := if BitVec.ult w3 d3 then 1#32 else 0#32
  let o4 := w4 - b3; let b4 := if BitVec.ult w4 b3 then 1#32 else 0#32
  let o5 := w5 - b4; let b5 := if BitVec.ult w5 b4 then 1#32 else 0#32
  let d6 := b5 + k
  let o6 := w6 - d6; let b6 := if BitVec.ult w6 d6 then 1#32 else 0#32
  let d7 := k - b6; let o7 := w7 + d7
  have hrun : ∃ regs₁ Lbody,
      execPureBlock regs st 0x17c lazyFoldAddBodySpecs =
        some (regs₁, stackWriteSlice st dst [o0, o1, o2, o3, o4, o5, o6, o7], Lbody) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) := by
    simp only [lazyFoldAddBodySpecs, execPureBlock, execPureOp,
      RegFile.get_set_same, RegFile.get_set_of_ne, ha0,
      ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds dst 0 0 rfl (by omega), stackAddr_bounds dst 1 4 rfl (by omega),
      stackAddr_bounds dst 2 8 rfl (by omega), stackAddr_bounds dst 3 12 rfl (by omega),
      stackAddr_bounds dst 4 16 rfl (by omega), stackAddr_bounds dst 5 20 rfl (by omega),
      stackAddr_bounds dst 6 24 rfl (by omega), stackAddr_bounds dst 7 28 rfl (by omega),
      and_self, ↓reduceDIte,
      stackAddr_idx dst 0 0 rfl (by omega), stackAddr_idx dst 1 4 rfl (by omega),
      stackAddr_idx dst 2 8 rfl (by omega), stackAddr_idx dst 3 12 rfl (by omega),
      stackAddr_idx dst 4 16 rfl (by omega), stackAddr_idx dst 5 20 rfl (by omega),
      stackAddr_idx dst 6 24 rfl (by omega), stackAddr_idx dst 7 28 rfl (by omega)]
    rw [stackSet8_eq_writeSlice st dst hdst]
    refine ⟨_, _, rfl, fun r hr => ?_⟩
    rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨regs₁, Lbody, hexBody, hpres⟩ := hrun
  have hleak := execPureBlock_leak_spec (by rw [hbytes]; decide) lazyFoldAdd_body_pcs_pure hexBody
  have hctBody := ctReach_cast
    (ctReach_of_execPureBlock (csrs := csrs) (by decide) (by rw [hbytes]; decide)
      lazyFoldAdd_body_ok hexBody)
    rfl (by rw [show 0x17c + instrsBytes lazyFoldAddBodySpecs = 0x1d4 by rw [hbytes]]) rfl
  have h1d4 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) lazyFoldAdd_ret_ok).1
  have hra1 : regs₁.get .x1 = BitVec.ofNat 32 raPc := by rw [hpres .x1 (Or.inr (Or.inl rfl)), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d :=
      ⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst [o0, o1, o2, o3, o4, o5, o6, o7]), csrs⟩)
      (by decide) (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      h1d4 hra1)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  refine ⟨regs₁, [o0, o1, o2, o3, o4, o5, o6, o7],
    Lbody ++ [.fetch 0x1d4#32 4, .jalr (BitVec.ofNat 32 raPc)], rfl,
    lazyFoldAdd_arith w0 w1 w2 w3 w4 w5 w6 w7 k hk o0 c0 o1 c1 o2 c2 d3 o3 b3 o4 b4 o5 b5
      d6 o6 b6 d7 o7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hpres, ?_, ?_, hctBody.trans hctRet⟩
  · rw [checkLeakValidPure_append, hleak.1]
    have hretPure : checkLeakValidPure [.fetch 0x1d4#32 4, .jalr (BitVec.ofNat 32 raPc)] = true :=
      checkLeakValidPure_of_fetch_mem lazyFoldAdd_ret_pure (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    simp [hretPure]
  · rw [fetchPcsOfLeak_append, hleak.2.1]; rfl

/-- Pure `CtReach` spec for `.Llazy_fold_sub_reg` (`0x1d8..0x234`, 27 instructions, 0 branches):
subtracts `a5 * p256Delta` (`a5 ≤ 4`) from `(s0, s1, gp, tp, x26, x27, a1, a2)`, writes 8 words to
stack `dst`, and returns to `raPc`. -/
theorem lazyFoldSub_ct {regs : RegFile 32} {st : Fin 65 → BitVec 32} {csrs : CsrFile 32}
    {dst raPc : Nat} (hdst : dst + 8 ≤ 65) (hraLt : raPc < 2780) (hraEv : raPc % 2 = 0)
    (ha0 : regs.get .x10 = 0x0efc#32 + BitVec.ofNat 32 (4 * dst))
    (hra : regs.get .x1 = BitVec.ofNat 32 raPc)
    (hk : (regs.get .x15).toNat ≤ 4) :
    ∃ regs₁ outWs L,
      outWs.length = 8 ∧
      evalWords32 outWs =
        (evalWords32 [regs.get .x8, regs.get .x9, regs.get .x3, regs.get .x4,
          regs.get .x26, regs.get .x27, regs.get .x11, regs.get .x12] +
          4 * 2 ^ 256 - (regs.get .x15).toNat * p256Delta) % 2 ^ 256 ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) ∧
      checkLeakValidPure L = true ∧
      fetchPcsOfLeak L = lazyFoldSubPcs ∧
      CtReach ⟨⟨regs, mkXyzzKgMem st, csrs⟩, Int64.ofNat 0x1d8⟩
        ⟨⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst outWs), csrs⟩, Int64.ofNat raPc⟩ L := by
  have hbytes : instrsBytes lazyFoldSubBodySpecs = 0x58 := by decide
  let w0 := regs.get .x8; let w1 := regs.get .x9; let w2 := regs.get .x3; let w3 := regs.get .x4
  let w4 := regs.get .x26; let w5 := regs.get .x27; let w6 := regs.get .x11; let w7 := regs.get .x12
  let k := regs.get .x15
  let b0 := if BitVec.ult w0 k then 1#32 else 0#32; let o0 := w0 - k
  let b1 := if BitVec.ult w1 b0 then 1#32 else 0#32; let o1 := w1 - b0
  let b2 := if BitVec.ult w2 b1 then 1#32 else 0#32; let o2 := w2 - b1
  let d3 := k - b2
  let o3 := w3 + d3; let c3 := if BitVec.ult o3 d3 then 1#32 else 0#32
  let o4 := w4 + c3; let c4 := if BitVec.ult o4 c3 then 1#32 else 0#32
  let o5 := w5 + c4; let c5 := if BitVec.ult o5 c4 then 1#32 else 0#32
  let d6 := c5 + k
  let o6 := w6 + d6; let c6 := if BitVec.ult o6 d6 then 1#32 else 0#32
  let d7 := c6 - k; let o7 := w7 + d7
  have hrun : ∃ regs₁ Lbody,
      execPureBlock regs st 0x1d8 lazyFoldSubBodySpecs =
        some (regs₁, stackWriteSlice st dst [o0, o1, o2, o3, o4, o5, o6, o7], Lbody) ∧
      (∀ r : Reg, r = .x2 ∨ r = .x1 ∨ r = .x10 → regs₁.get r = regs.get r) := by
    simp only [lazyFoldSubBodySpecs, execPureBlock, execPureOp,
      RegFile.get_set_same, RegFile.get_set_of_ne, ha0,
      ne_eq, reduceCtorEq, not_false_eq_true,
      stackAddr_bounds dst 0 0 rfl (by omega), stackAddr_bounds dst 1 4 rfl (by omega),
      stackAddr_bounds dst 2 8 rfl (by omega), stackAddr_bounds dst 3 12 rfl (by omega),
      stackAddr_bounds dst 4 16 rfl (by omega), stackAddr_bounds dst 5 20 rfl (by omega),
      stackAddr_bounds dst 6 24 rfl (by omega), stackAddr_bounds dst 7 28 rfl (by omega),
      and_self, ↓reduceDIte,
      stackAddr_idx dst 0 0 rfl (by omega), stackAddr_idx dst 1 4 rfl (by omega),
      stackAddr_idx dst 2 8 rfl (by omega), stackAddr_idx dst 3 12 rfl (by omega),
      stackAddr_idx dst 4 16 rfl (by omega), stackAddr_idx dst 5 20 rfl (by omega),
      stackAddr_idx dst 6 24 rfl (by omega), stackAddr_idx dst 7 28 rfl (by omega)]
    rw [stackSet8_eq_writeSlice st dst hdst]
    refine ⟨_, _, rfl, fun r hr => ?_⟩
    rcases hr with rfl | rfl | rfl <;> simp [RegFile.get_set_of_ne]
  obtain ⟨regs₁, Lbody, hexBody, hpres⟩ := hrun
  have hleak := execPureBlock_leak_spec (by rw [hbytes]; decide) lazyFoldSub_body_pcs_pure hexBody
  have hctBody := ctReach_cast
    (ctReach_of_execPureBlock (csrs := csrs) (by decide) (by rw [hbytes]; decide)
      lazyFoldSub_body_ok hexBody)
    rfl (by rw [show 0x1d8 + instrsBytes lazyFoldSubBodySpecs = 0x230 by rw [hbytes]]) rfl
  have h230 := (fetchDecode_of_halfSpecs_head (by decide) (by decide) lazyFoldSub_ret_ok).1
  have hra1 : regs₁.get .x1 = BitVec.ofNat 32 raPc := by rw [hpres .x1 (Or.inr (Or.inl rfl)), hra]
  have hctRet := ctReach_cast
    (ct_step_jr (d :=
      ⟨regs₁, mkXyzzKgMem (stackWriteSlice st dst [o0, o1, o2, o3, o4, o5, o6, o7]), csrs⟩)
      (by decide) (by simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : raPc < 2 ^ 32)]; exact hraEv)
      h230 hra1)
    rfl (by rw [int64_ofBitVec_zeroExtend_ofNat (by omega)]) rfl
  refine ⟨regs₁, [o0, o1, o2, o3, o4, o5, o6, o7],
    Lbody ++ [.fetch 0x230#32 4, .jalr (BitVec.ofNat 32 raPc)], rfl,
    lazyFoldSub_arith w0 w1 w2 w3 w4 w5 w6 w7 k hk b0 o0 b1 o1 b2 o2 d3 o3 c3 o4 c4 o5 c5
      d6 o6 c6 d7 o7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hpres, ?_, ?_, hctBody.trans hctRet⟩
  · rw [checkLeakValidPure_append, hleak.1]
    have hretPure : checkLeakValidPure [.fetch 0x230#32 4, .jalr (BitVec.ofNat 32 raPc)] = true :=
      checkLeakValidPure_of_fetch_mem lazyFoldSub_ret_pure (by
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> first | decide | trivial)
    simp [hretPure]
  · rw [fetchPcsOfLeak_append, hleak.2.1]; rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzKg1Bio
