/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0Field
import Kraken.RISCV.Regs

/-!
# Core 0 Field Addition & Subtraction (`P256.Ecdsa3Bio.Core0FieldOps`)

O(1) batch instruction-fetch extractor plus machine-code `C0Reach` (`CTByteSem` `CtProfile.bao1x`)
+ algebraic specs for `fe_add` and `fe_sub`:
- `c0_fetch_nth`: extracts `fetchDecode` from a single `checkPureBlockHws` proof per subroutine
- `fe_add` (`0x074..0x0a8` → `.Llazy_load8` + `.Llazy_fold_add_reg`) → `P256FieldMath.feLazyAdd`
- `fe_sub` (`0x0ac..0x14c` → `.Llazy_fold_sub_reg`) → `P256FieldMath.feLazySub`
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. O(1) Batch Instruction Fetch Extractor -/

/-- Byte offset of instruction index `k` within a straight-line block. -/
def blockOff (block : List (Nat × Instr)) (k : Nat) : Nat :=
  (block.take k).foldl (fun a p => a + p.1) 0

private theorem blockOff_succ (hd : Nat × Instr) (rest : List (Nat × Instr)) (k : Nat) :
    blockOff (hd :: rest) (k + 1) = hd.1 + blockOff rest k := by
  unfold blockOff
  simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
  suffices ∀ (l : List (Nat × Instr)) (acc : Nat),
      l.foldl (fun a p => a + p.1) acc = acc + l.foldl (fun a p => a + p.1) 0 by
    exact this (rest.take k) hd.1
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + x.1), ih x.1, Nat.add_assoc]

/-- Extract a single `fetchDecode` from a verified `checkStraightLineBlock`. -/
theorem fetchDecode_of_straightLine {pc : Nat} {block : List (Nat × Instr)}
    (h : checkStraightLineBlock Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) block = true)
    (k : Nat) (hk : k < block.length) (hfit : pc + blockOff block k < 2 ^ 32) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + blockOff block k)) =
      some (block[k]'hk) := by
  induction block generalizing pc k with
  | nil => simp at hk
  | cons hd rest ih =>
    rcases hd with ⟨sz, ins⟩
    simp only [checkStraightLineBlock, Config.rv32imc, Config.bits, Xlen.bits,
      Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa [blockOff] using h.1
    | succ k' =>
      rw [blockOff_succ] at hfit ⊢
      have hpc' := int64_nextPc_eq pc sz (by omega)
      have hrest := h.2
      rw [hpc'] at hrest
      have hres := ih hrest k' (by simpa using hk) (by omega)
      rwa [Nat.add_assoc] at hres

/-- Extract `fetchDecode` at instruction `k` from a single batch `checkPureBlockHws` proof. -/
theorem c0_fetch_nth {i : Nat} {block : List (Nat × Instr)}
    (hi : i ≤ c0TextHws.length)
    (hchk : checkPureBlockHws (c0TextHws.drop i) block = true)
    {k pc : Nat} (hk : k < block.length) (hpc : 2 * i + blockOff block k = pc)
    (hfit : pc < 2 ^ 32) :
    fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) = some (block[k]'hk) := by
  rw [← hpc]
  exact fetchDecode_of_straightLine (checkStraightLineBlock_of_hws hi hchk) k hk (by omega)

theorem c0_nextPc_eq_state {d : MachineData 32} {n sz : Nat} (h : n + sz < 2 ^ 32) :
    ({ data := d,
       pc := Int64.ofBitVec
         (((Int64.ofNat n).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) } :
      MachineState 32) =
    { data := d, pc := Int64.ofNat (n + sz) } := by
  rw [int64_nextPc_eq n sz h]

theorem c0_fetchBv_ofNat (n : Nat) (_ : n < 2 ^ 32) :
    (Int64.ofNat n).toBitVec.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [Int64.ofNat, Int64.toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## 2. `fe_add` (`0x074..0x0a8` → `.Llazy_load8` + `.Llazy_fold_add_reg`) -/

/-- Pure 1-limb carry-propagating addition step matching `fe_add` loop (`0x78..0x94`). -/
def feAddStepLimb (a b c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let s1 := b + c
  let k1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
  let s2 := a + s1
  let k2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
  (s2, k2 + k1)

theorem feAddStepLimb_spec (a b c : BitVec 32) (hc : c.toNat ≤ 1) :
    let p := feAddStepLimb a b c
    p.2.toNat ≤ 1 ∧ p.1.toNat + p.2.toNat * 2 ^ 32 = a.toNat + b.toNat + c.toNat := by
  unfold feAddStepLimb
  dsimp only
  generalize hs1 : b + c = s1
  generalize hk1 : (if s1.ult c then 1#32 else 0#32) = k1
  generalize hs2 : a + s1 = s2
  generalize hk2 : (if s2.ult s1 then 1#32 else 0#32) = k2
  have ha := a.isLt
  have hb := b.isLt
  have e1 : s1.toNat + k1.toNat * 2 ^ 32 = b.toNat + c.toNat := by
    rw [← hk1, bv32_ult_toNat, ← hs1]
    exact bv32_add_carry b c
  have e2 : s2.toNat + k2.toNat * 2 ^ 32 = a.toNat + s1.toNat := by
    rw [← hk2, bv32_ult_toNat, ← hs2]
    exact bv32_add_carry a s1
  have hle1 : k1.toNat ≤ 1 := by rw [← hk1, bv32_ult_toNat]; split <;> omega
  have hle2 : k2.toNat ≤ 1 := by rw [← hk2, bv32_ult_toNat]; split <;> omega
  have hsum12 : k2.toNat + k1.toNat ≤ 1 := by
    have := s1.isLt
    have := s2.isLt
    omega
  have hadd : (k2 + k1).toNat = k2.toNat + k1.toNat := by
    rw [BitVec.toNat_add]
    omega
  rw [hadd]
  exact ⟨hsum12, by grind⟩

/-- Exact `CtProfile.bao1x` leakage of one `fe_add` loop iteration (`0x78..0x94`). -/
noncomputable def feAddIterLeak (out a b : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := BitVec.ofNat 32 (4 * i)
  [ .fetch 0x78#32 2, .load (a + off) .W32
  , .fetch 0x7a#32 2, .load (b + off) .W32
  , .fetch 0x7c#32 2, .fetch 0x7e#32 4, .fetch 0x82#32 2, .fetch 0x84#32 4
  , .fetch 0x88#32 2, .store (out + off) .W32
  , .fetch 0x8a#32 2, .fetch 0x8c#32 2, .fetch 0x8e#32 2, .fetch 0x90#32 2
  , .fetch 0x92#32 2, .fetch 0x94#32 2, .branch (i < 7) ]

/-- Exact `CtProfile.bao1x` leakage trace of `fe_add` (`0x074..0x0a8` → `.Llazy_load8` +
`.Llazy_fold_add_reg`). -/
noncomputable def feAddLeak (out a b retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x74#32 2, .fetch 0x76#32 2] ++
  (List.range 8).flatMap (feAddIterLeak out a b) ++
  [.fetch 0x96#32 2, .fetch 0x98#32 4, .jump] ++
  lazyLoad8Leak out 0x9c#32 ++
  [.fetch 0x9c#32 4, .fetch 0xa0#32 4, .fetch 0xa4#32 4, .fetch 0xa8#32 2, .jump] ++
  foldAddLeak out retPc

private noncomputable def feAddBlock : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x5 .x0 (.int64 0)⟩), (2, ⟨.ADDI .x14 .x0 (.int64 8)⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x15 { base := .x12, offset := .int64 0 }⟩)
  , (2, ⟨.ADD .x15 .x15 .x5⟩), (4, ⟨.SLTU .x8 .x15 .x5⟩)
  , (2, ⟨.ADD .x13 .x13 .x15⟩), (4, ⟨.SLTU .x5 .x13 .x15⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.ADD .x5 .x5 .x8⟩), (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 4)⟩), (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩)
  , (2, ⟨.ADDI .x14 .x14 (.int64 (-1))⟩), (2, ⟨.BNE .x14 .x0 (.int64 (-28))⟩)
  , (2, ⟨.ADDI .x10 .x10 (.int64 (-32))⟩), (4, ⟨.JAL .x7 (.int64 (-62))⟩)
  , (4, ⟨.ADD .x13 .x12 .x5⟩), (4, ⟨.SLTU .x14 .x13 .x5⟩)
  , (4, ⟨.ADD .x15 .x5 .x14⟩), (2, ⟨.JAL .x0 (.int64 168)⟩) ]

private theorem feAddBlock_ok :
    checkPureBlockHws (c0TextHws.drop (0x74 / 2)) feAddBlock = true := by
  decide +kernel

private theorem feAdd_iter_step {d : MachineData 32} {out a b : BitVec 32}
    {xs ys cur : List (BitVec 32)} {R : Mem 32 → Prop} {i : Nat} {c : BitVec 32}
    (hi : i < 8) (hxs : xs.length = 8) (hys : ys.length = 8) (hcur : cur.length = 8)
    (halO : out.toNat % 4 = 0) (halA : a.toNat % 4 = 0) (halB : b.toNat % 4 = 0)
    (ha0 : d.regs.get .x10 = out + BitVec.ofNat 32 (4 * i))
    (ha1 : d.regs.get .x11 = a + BitVec.ofNat 32 (4 * i))
    (ha2 : d.regs.get .x12 = b + BitVec.ofNat 32 (4 * i))
    (ha4 : d.regs.get .x14 = BitVec.ofNat 32 (8 - i))
    (ht0 : d.regs.get .x5 = c)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes cur).At out) ⋆ R)
    (hA : HasWord32 d.dmem (a + BitVec.ofNat 32 (4 * i)) (xs[i]'(by omega)))
    (hB : HasWord32 d.dmem (b + BitVec.ofNat 32 (4 * i)) (ys[i]'(by omega))) :
    let p := feAddStepLimb (xs[i]'(by omega)) (ys[i]'(by omega)) c
    let dm' := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * i)) 4 p.1.toInt
    ∃ r',
      (dm' =⋆ Eq ((words32ToBytes (cur.set i p.1)).At out) ⋆ R) ∧
      r'.get .x10 = out + BitVec.ofNat 32 (4 * (i + 1)) ∧
      r'.get .x11 = a + BitVec.ofNat 32 (4 * (i + 1)) ∧
      r'.get .x12 = b + BitVec.ofNat 32 (4 * (i + 1)) ∧
      r'.get .x14 = BitVec.ofNat 32 (8 - (i + 1)) ∧
      r'.get .x5 = p.2 ∧
      r'.get .x1 = d.regs.get .x1 ∧ r'.get .x2 = d.regs.get .x2 ∧
      C0Reach ⟨d, Int64.ofNat 0x78⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofNat (if i < 7 then 0x78 else 0x96)⟩
        (feAddIterLeak out a b i) := by
  let ai := xs[i]'(by omega)
  let bi := ys[i]'(by omega)
  let s1 := bi + c
  let k1 : BitVec 32 := if s1.ult c then 1#32 else 0#32
  let s2 := ai + s1
  let k2 : BitVec 32 := if s2.ult s1 then 1#32 else 0#32
  let c' := k2 + k1
  have halAi : (a + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halBi : (b + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hstep0 := C0Reach.step_lw (d := d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 2) (pc := 0x78)
      (by decide) (by decide) (by decide)) (by simp [ha1]) hA halAi
  let r0 := d.regs.set .x13 ai
  have hstep1 := C0Reach.step_lw (d := { d with regs := r0 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 3) (pc := 0x7a)
      (by decide) (by decide) (by decide)) (by simp [r0, ha2]) hB halBi
  let r1 := r0.set .x15 bi
  let r2 := r1.set .x15 s1
  have hstep2 := C0Reach.step_alu (d := { d with regs := r1 }) (regs' := r2)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 4) (pc := 0x7c)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r2, r1, r0, s1, ht0])
  let r3 := r2.set .x8 k1
  have hstep3 := C0Reach.step_alu (d := { d with regs := r2 }) (regs' := r3)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 5) (pc := 0x7e)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r3, r2, r1, r0, k1, ht0])
  let r4 := r3.set .x13 s2
  have hstep4 := C0Reach.step_alu (d := { d with regs := r3 }) (regs' := r4)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 6) (pc := 0x82)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r4, r3, r2, r1, r0, s2])
  let r5 := r4.set .x5 k2
  have hstep5 := C0Reach.step_alu (d := { d with regs := r4 }) (regs' := r5)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 7) (pc := 0x84)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r5, r4, r3, r2, r1, r0, k2])
  have ⟨hm', hstep6⟩ := C0Reach.step_sw_words (d := { d with regs := r5 }) (ws := cur) (R := R)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 8) (pc := 0x88)
      (by decide) (by decide) (by decide)) hmem (k := i) (by omega) (by omega) halO
    (by simp [r5, r4, r3, r2, r1, r0, ha0])
  have hr5_13 : r5.get .x13 = s2 := by simp [r5, r4]
  let dm' := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * i)) 4 s2.toInt
  have hadd4 : ∀ base : BitVec 32,
      base + BitVec.ofNat 32 (4 * i) + 4#32 = base + BitVec.ofNat 32 (4 * (i + 1)) :=
    fun base => by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (4#32 : BitVec 32).toNat = 4 from rfl,
        BitVec.toNat_ofNat]
      omega
  have hsub1 : BitVec.ofNat 32 (8 - i) + 4294967295#32 = BitVec.ofNat 32 (8 - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl, BitVec.toNat_ofNat]
    omega
  let r6 := r5.set .x5 c'
  have hstep7 := C0Reach.step_alu (d := { d with regs := r5, dmem := dm' }) (regs' := r6)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 9) (pc := 0x8a)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r6, r5, r4, r3, c'])
  let r7 := r6.set .x11 (a + BitVec.ofNat 32 (4 * (i + 1)))
  have hstep8 := C0Reach.step_alu (d := { d with regs := r6, dmem := dm' }) (regs' := r7)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 10) (pc := 0x8c)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r7, r6, r5, r4, r3, r2, r1, r0, ha1, hadd4])
  let r8 := r7.set .x12 (b + BitVec.ofNat 32 (4 * (i + 1)))
  have hstep9 := C0Reach.step_alu (d := { d with regs := r7, dmem := dm' }) (regs' := r8)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 11) (pc := 0x8e)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r8, r7, r6, r5, r4, r3, r2, r1, r0, ha2, hadd4])
  let r9 := r8.set .x10 (out + BitVec.ofNat 32 (4 * (i + 1)))
  have hstep10 := C0Reach.step_alu (d := { d with regs := r8, dmem := dm' }) (regs' := r9)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 12) (pc := 0x90)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, ha0, hadd4])
  let r10 := r9.set .x14 (BitVec.ofNat 32 (8 - (i + 1)))
  have hstep11 := C0Reach.step_alu (d := { d with regs := r9, dmem := dm' }) (regs' := r10)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 13) (pc := 0x92)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0, ha4, hsub1])
  have hstep12 := C0Reach.step_bne (d := { d with regs := r10, dmem := dm' })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 14) (pc := 0x94)
      (by decide) (by decide) (by decide)) (by decide)
  have hr10_14 : r10.get .x14 = BitVec.ofNat 32 (8 - (i + 1)) := by simp [r10]
  have htaken : (r10.get .x14 != r10.get .x0) = decide (i < 7) := by
    rw [hr10_14, RegFile.get_x0]
    by_cases h7 : i < 7
    · simp only [h7, decide_true, bne_iff_ne, ne_eq]
      intro heq
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at hn
      omega
    · have hi7 : i = 7 := by omega
      subst hi7
      decide
  refine ⟨r10, ?_, by simp [r10, r9], by simp [r10, r9, r8, r7],
    by simp [r10, r9, r8], hr10_14, by simp [r10, r9, r8, r7, r6]; rfl,
    by simp [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0],
    by simp [r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, r0], ?_⟩
  · change Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * i)) 4 s2.toInt =⋆
        Eq ((words32ToBytes (cur.set i s2)).At out) ⋆ R
    simpa only [hr5_13] using hm'
  · rw [hr5_13] at hstep6
    have hbrPc : (if (r10.get .x14 != r10.get .x0) = true then
          Int64.ofBitVec (((Int64.ofNat 0x94 + -28).toBitVec.setWidth 32).zeroExtend 64)
        else Int64.ofBitVec
          (((Int64.ofNat 0x94).toBitVec.setWidth 32 + 2#32).zeroExtend 64)) =
        Int64.ofNat (if i < 7 then 0x78 else 0x96) := by
      rw [htaken]
      by_cases h7 : i < 7
      · simp only [h7, decide_true, ↓reduceIte]; decide
      · simp only [h7, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
    have hall :=
      hstep0.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep1.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep2.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep3.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep4.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep5.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep6.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep7.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep8.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep9.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep10.trans_eq (c0_nextPc_eq_state (by decide))
      (hstep11.trans_eq (c0_nextPc_eq_state (by decide)) hstep12)))))))))))
    refine hall.cast ?_ ?_
    · rw [hbrPc]
      rfl
    · simp only [feAddIterLeak, htaken, List.cons_append, List.nil_append]
      rfl

/-- Pure 8-limb unreduced addition `(sums, carry)` of `fe_add` loop. -/
def feAddLoopLimbs : List (BitVec 32) → List (BitVec 32) → BitVec 32 →
    List (BitVec 32) × BitVec 32
  | a :: xs, b :: ys, c =>
    let p := feAddStepLimb a b c
    let rest := feAddLoopLimbs xs ys p.2
    (p.1 :: rest.1, rest.2)
  | _, _, c => ([], c)

private theorem feAddLoopLimbs_spec :
    ∀ (xs ys : List (BitVec 32)) (c : BitVec 32),
      xs.length = ys.length → c.toNat ≤ 1 →
      let r := feAddLoopLimbs xs ys c
      r.1.length = xs.length ∧ r.2.toNat ≤ 1 ∧
      eval8 r.1 + r.2.toNat * (2 ^ 32) ^ xs.length = eval8 xs + eval8 ys + c.toNat := by
  intro xs
  induction xs with
  | nil =>
    intro ys c hlen hc
    cases ys with
    | nil => simp [feAddLoopLimbs, eval8, evalRadix, hc]
    | cons _ _ => simp at hlen
  | cons a xs' ih =>
    intro ys c hlen hc
    cases ys with
    | nil => simp at hlen
    | cons b ys' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ⟨hc1, hst⟩ := feAddStepLimb_spec a b c hc
      have ⟨hl', hc', hev'⟩ := ih ys' (feAddStepLimb a b c).2 hlen hc1
      refine ⟨by simpa [feAddLoopLimbs] using hl', hc', ?_⟩
      simp only [feAddLoopLimbs, eval8, evalRadix, List.map_cons, List.length_cons] at hev' ⊢
      have hpow : (2 ^ 32) ^ (xs'.length + 1) = 2 ^ 32 * (2 ^ 32) ^ xs'.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have h1 : (feAddStepLimb a b c).1.toNat + 2 ^ 32 * evalRadix (2 ^ 32)
            ((feAddLoopLimbs xs' ys' (feAddStepLimb a b c).2).1.map BitVec.toNat) +
          (feAddLoopLimbs xs' ys' (feAddStepLimb a b c).2).2.toNat *
            (2 ^ 32 * (2 ^ 32) ^ xs'.length) =
          (feAddStepLimb a b c).1.toNat +
          2 ^ 32 * (evalRadix (2 ^ 32)
              ((feAddLoopLimbs xs' ys' (feAddStepLimb a b c).2).1.map BitVec.toNat) +
            (feAddLoopLimbs xs' ys' (feAddStepLimb a b c).2).2.toNat * (2 ^ 32) ^ xs'.length) := by
        grind
      rw [h1, hev']
      grind

private theorem feAdd_loop_aux (k : Nat) (hk : k ≤ 8) :
    ∀ {d : MachineData 32} {out a b c : BitVec 32}
      {xs ys cur : List (BitVec 32)} {R : Mem 32 → Prop}
      (hxs : xs.length = 8) (hys : ys.length = 8) (hcur : cur.length = 8),
      out.toNat % 4 = 0 → a.toNat % 4 = 0 → b.toNat % 4 = 0 →
      SlotCompat out a → SlotCompat out b →
      d.regs.get .x10 = out + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x11 = a + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x12 = b + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x14 = BitVec.ofNat 32 k →
      d.regs.get .x5 = c →
      (d.dmem =⋆ Eq ((words32ToBytes cur).At out) ⋆ R) →
      (∀ j (hj : j < 8), 8 - k ≤ j →
        HasWord32 d.dmem (a + BitVec.ofNat 32 (4 * j)) (xs[j]'(by omega))) →
      (∀ j (hj : j < 8), 8 - k ≤ j →
        HasWord32 d.dmem (b + BitVec.ofNat 32 (4 * j)) (ys[j]'(by omega))) →
      let res := feAddLoopLimbs (xs.drop (8 - k)) (ys.drop (8 - k)) c
      let final := cur.take (8 - k) ++ res.1
      ∃ dm' r',
        (dm' =⋆ Eq ((words32ToBytes final).At out) ⋆ R) ∧
        r'.get .x10 = out + 32#32 ∧ r'.get .x5 = res.2 ∧
        r'.get .x1 = d.regs.get .x1 ∧ r'.get .x2 = d.regs.get .x2 ∧
        C0Reach ⟨d, Int64.ofNat (if k = 0 then 0x96 else 0x78)⟩
          ⟨{ d with regs := r', dmem := dm' }, Int64.ofNat 0x96⟩
          (((List.range k).map (fun t => 8 - k + t)).flatMap (feAddIterLeak out a b)) := by
  induction k with
  | zero =>
    intro d out a b c xs ys cur R hxs hys hcur _ _ _ _ _ ha0 _ _ _ ht0 hmem _ _
    have hdx : xs.drop 8 = [] := List.drop_of_length_le (by omega)
    have hdy : ys.drop 8 = [] := List.drop_of_length_le (by omega)
    have htc : cur.take 8 = cur := List.take_of_length_le (by omega)
    simp only [Nat.sub_zero, hdx, hdy, htc, feAddLoopLimbs, List.append_nil, List.range_zero,
      List.map_nil, List.flatMap_nil, ↓reduceIte]
    exact ⟨d.dmem, d.regs, hmem, by simpa using ha0, ht0, rfl, rfl, C0Reach.refl _⟩
  | succ k' ih =>
    intro d out a b c xs ys cur R hxs hys hcur halO halA halB hcA hcB ha0 ha1 ha2 ha4 ht0 hmem hA hB
    let i := 8 - (k' + 1)
    have hi : i < 8 := by omega
    have h8i : 8 - i = k' + 1 := by omega
    have hi1 : i + 1 = 8 - k' := by omega
    obtain ⟨r1, hm1, h1a0, h1a1, h1a2, h1a4, h1t0, h1ra, h1sp, s1⟩ := feAdd_iter_step
      (i := i) hi hxs hys hcur halO halA halB ha0 ha1 ha2 (by rwa [h8i]) ht0 hmem
      (hA i hi (Nat.le_refl _)) (hB i hi (Nat.le_refl _))
    let p := feAddStepLimb (xs[i]'(by omega)) (ys[i]'(by omega)) c
    let dm1 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * i)) 4 p.1.toInt
    have hA1 : ∀ j (hj : j < 8), 8 - k' ≤ j →
        HasWord32 dm1 (a + BitVec.ofNat 32 (4 * j)) (xs[j]'(by omega)) := fun j hj hge => by
      have halO' : (out + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have halA' : (a + BitVec.ofNat 32 (4 * j)).toNat % 4 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact hasWord32_storeInt_of_ne_aligned (hA j hj (by omega)) halA' halO'
        (slotCompat_ne_gt hcA hi hj (by omega))
    have hB1 : ∀ j (hj : j < 8), 8 - k' ≤ j →
        HasWord32 dm1 (b + BitVec.ofNat 32 (4 * j)) (ys[j]'(by omega)) := fun j hj hge => by
      have halO' : (out + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have halB' : (b + BitVec.ofNat 32 (4 * j)).toNat % 4 = 0 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact hasWord32_storeInt_of_ne_aligned (hB j hj (by omega)) halB' halO'
        (slotCompat_ne_gt hcB hi hj (by omega))
    obtain ⟨dm2, r2, hm2, h2a0, h2t0, h2ra, h2sp, s2⟩ := ih (by omega)
      (d := { d with regs := r1, dmem := dm1 }) (c := p.2) (cur := cur.set i p.1)
      hxs hys (by simp [hcur]) halO halA halB hcA hcB
      (by rwa [hi1] at h1a0) (by rwa [hi1] at h1a1) (by rwa [hi1] at h1a2)
      (by simpa [show 8 - (i + 1) = k' by omega] using h1a4) h1t0 hm1 hA1 hB1
    have hdropX : xs.drop i = (xs[i]'(by omega)) :: xs.drop (8 - k') := by
      rw [← hi1]; exact List.drop_eq_getElem_cons (by omega)
    have hdropY : ys.drop i = (ys[i]'(by omega)) :: ys.drop (8 - k') := by
      rw [← hi1]; exact List.drop_eq_getElem_cons (by omega)
    have hlenS : (cur.set i p.1).length = 8 := by simp [hcur]
    have hfinal : (cur.set i p.1).take (8 - k') ++
        (feAddLoopLimbs (xs.drop (8 - k')) (ys.drop (8 - k')) p.2).1 =
        cur.take i ++ (feAddLoopLimbs (xs.drop i) (ys.drop i) c).1 := by
      rw [hdropX, hdropY, feAddLoopLimbs, ← hi1,
        List.take_succ_eq_append_getElem (by omega),
        List.take_set_of_le (Nat.le_refl i), List.getElem_set_self (by omega), List.append_assoc]
      rfl
    have hpcEq : (if i < 7 then 0x78 else 0x96) = (if k' = 0 then 0x96 else 0x78) := by
      by_cases hk0 : k' = 0
      · subst hk0; simp [i]
      · simp [hk0, show i < 7 by omega]
    have hrange : (List.range (k' + 1)).map (fun t => i + t) =
        i :: (List.range k').map (fun t => 8 - k' + t) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro t _
      dsimp only [Function.comp]
      omega
    refine ⟨dm2, r2, ?_, h2a0, ?_, by rw [h2ra, h1ra], by rw [h2sp, h1sp], ?_⟩
    · simpa only [hfinal] using hm2
    · rw [hdropX, hdropY, feAddLoopLimbs]
      exact h2t0
    · simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      rw [show 8 - (k' + 1) = i from rfl, hrange, List.flatMap_cons]
      exact s1.trans_eq (by
        rw [hpcEq]) s2

/-- **Verified `fe_add` (`0x074..0x0a8` → `.Llazy_load8` + `.Llazy_fold_add_reg`):** computes
`P256FieldMath.feLazyAdd (eval8 xs) (eval8 ys)` at `out` with aliasing-safe `SlotCompat`. -/
theorem feAdd_reach {d : MachineData 32} {out a b retPc : BitVec 32}
    {xs ys old : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = out) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hra : d.regs.get .x1 = retPc)
    (halO : out.toNat % 4 = 0) (halA : a.toNat % 4 = 0) (halB : b.toNat % 4 = 0)
    (hret : retPc.toNat % 2 = 0)
    (hcA : SlotCompat out a) (hcB : SlotCompat out b)
    (hxs : xs.length = 8) (hys : ys.length = 8) (hold : old.length = 8)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes old).At out) ⋆ R)
    (hA : HasWords32 d.dmem a xs) (hB : HasWords32 d.dmem b ys) :
    ∃ zs dm' r',
      zs.length = 8 ∧
      eval8 zs = feLazyAdd (eval8 xs) (eval8 ys) ∧
      (dm' =⋆ Eq ((words32ToBytes zs).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      C0Reach ⟨d, Int64.ofNat 0x74⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (feAddLeak out a b retPc) := by
  let r0 := d.regs.set .x5 0#32
  have s0 := C0Reach.step_alu (d := d) (regs' := r0)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 0) (pc := 0x74)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r0])
  let r1 := r0.set .x14 8#32
  have s1 := C0Reach.step_alu (d := { d with regs := r0 }) (regs' := r1)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 1) (pc := 0x76)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r1])
  obtain ⟨dm1, r2, hm1, h2a0, h2t0, h2ra, h2sp, sloop⟩ := feAdd_loop_aux 8 (Nat.le_refl 8)
    (d := { d with regs := r1 }) (c := 0#32) hxs hys hold halO halA halB hcA hcB
    (by simp [r1, r0, ha0]) (by simp [r1, r0, ha1]) (by simp [r1, r0, ha2])
    (by simp [r1]) (by simp [r1, r0]) hmem
    (fun j hj _ => hA j (by omega)) (fun j hj _ => hB j (by omega))
  have ⟨hres_len, hc_le, hres_ev⟩ := feAddLoopLimbs_spec xs ys 0#32 (by omega) (by decide)
  rw [hxs] at hres_len hres_ev
  rcases hres_eq : (feAddLoopLimbs xs ys 0#32).1 with
    _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (rw [hres_eq] at hres_len; simp at hres_len)
  have hm1' : dm1 =⋆ Eq ((words32ToBytes [u0, u1, u2, u3, u4, u5, u6, u7]).At out) ⋆ R := by
    simpa [hres_eq] using hm1
  have hsub32 : out + 32#32 + 4294967264#32 = out := by
    rw [BitVec.add_assoc, show (32#32 : BitVec 32) + 4294967264#32 = 0#32 by decide,
      BitVec.add_zero]
  let r3 := r2.set .x10 out
  have s3 := C0Reach.step_alu (d := { d with regs := r2, dmem := dm1 }) (regs' := r3)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 15) (pc := 0x96)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r3, h2a0, hsub32])
  have s4 := C0Reach.step_jal (d := { d with regs := r3, dmem := dm1 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 16) (pc := 0x98)
      (by decide) (by decide) (by decide)) (by decide)
  have hWords1 : HasWords32 dm1 out [u0, u1, u2, u3, u4, u5, u6, u7] :=
    hasWords32_of_sep hm1' (by simp)
  have s5 := lazyLoad8_reach (d := { d with regs := r3.set .x7 0x9c#32, dmem := dm1 })
    (retPc := 0x9c#32) (by simp [r3]) (by simp) halO (by decide) hWords1
  obtain ⟨r5, hr5⟩ : ∃ r,
      (((((((((r3.set .x7 0x9c#32).set .x8 u0).set .x9 u1).set .x3 u2).set .x4 u3).set
        .x13 u5).set .x27 u5).set .x26 u4).set .x11 u6).set .x12 u7 = r := ⟨_, rfl⟩
  let c8 := (feAddLoopLimbs xs ys 0#32).2
  have hr5_t0 : r5.get .x5 = c8 := by rw [← hr5]; simp [r3, h2t0, c8]
  let u7c := u7 + c8
  let hbit : BitVec 32 := if u7c.ult c8 then 1#32 else 0#32
  let kv := c8 + hbit
  let r6 := r5.set .x13 u7c
  have s6 := C0Reach.step_alu (d := { d with regs := r5, dmem := dm1 }) (regs' := r6)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 17) (pc := 0x9c)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r6, ← hr5, r3, h2t0, c8, u7c])
  let r7 := r6.set .x14 hbit
  have s7 := C0Reach.step_alu (d := { d with regs := r6, dmem := dm1 }) (regs' := r7)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 18) (pc := 0xa0)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7, r6, hr5_t0, hbit])
  let r8 := r7.set .x15 kv
  have s8 := C0Reach.step_alu (d := { d with regs := r7, dmem := dm1 }) (regs' := r8)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 19) (pc := 0xa4)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r8, r7, r6, hr5_t0, kv])
  have s9 := C0Reach.step_jal (d := { d with regs := r8, dmem := dm1 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feAddBlock_ok (k := 20) (pc := 0xa8)
      (by decide) (by decide) (by decide)) (by decide)
  obtain ⟨dm2, r9, hm2, h9a0, h9ra, h9sp, _, _, _, s10⟩ := foldAdd_reach
    (d := { d with regs := r8, dmem := dm1 }) (out := out) (retPc := retPc)
    (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) (u5 := u5) (u6 := u6) (u7 := u7)
    (k := kv) (old := [u0, u1, u2, u3, u4, u5, u6, u7]) (R := R)
    (by simp [r8, r7, r6, ← hr5, r3])
    (by simp [r8, r7, r6, ← hr5, r3, h2ra, r1, r0, hra])
    (by simp [r8, r7, r6, ← hr5]) (by simp [r8, r7, r6, ← hr5])
    (by simp [r8, r7, r6, ← hr5]) (by simp [r8, r7, r6, ← hr5])
    (by simp [r8, r7, r6, ← hr5]) (by simp [r8, r7, r6, ← hr5])
    (by simp [r8, r7, r6, ← hr5]) (by simp [r8, r7, r6, ← hr5])
    (by simp [r8]) halO hret rfl hm1'
  have hsum_eq : eval8 [u0, u1, u2, u3, u4, u5, u6, u7] + c8.toNat * 2 ^ 256 =
      eval8 xs + eval8 ys := by
    have hpow : (2 ^ 32 : Nat) ^ 8 = 2 ^ 256 := by decide
    have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
    rw [hres_eq, hpow, h0, Nat.add_zero] at hres_ev
    exact hres_ev
  have hult : eval8 [u0, u1, u2, u3, u4, u5, u6, u7] < 2 ^ 256 := eval8_lt_pow256 rfl
  have hu_mod : eval8 [u0, u1, u2, u3, u4, u5, u6, u7] = (eval8 xs + eval8 ys) % 2 ^ 256 := by
    rw [← hsum_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hult]
  have hc_div : c8.toNat = (eval8 xs + eval8 ys) / 2 ^ 256 := by
    rw [← hsum_eq, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 256), Nat.div_eq_of_lt hult,
      Nat.zero_add]
  have hu7_div : u7.toNat = eval8 [u0, u1, u2, u3, u4, u5, u6, u7] / 2 ^ 224 := by
    rw [eval8_8]
    have := u0.isLt; have := u1.isLt; have := u2.isLt; have := u3.isLt
    have := u4.isLt; have := u5.isLt; have := u6.isLt; have := u7.isLt
    omega
  have hhbit : hbit.toNat = if 2 ^ 32 ≤ u7.toNat + c8.toNat then 1 else 0 := by
    dsimp only [hbit, u7c]
    rw [bv32_ult_toNat]
    have e7 := bv32_add_carry u7 c8
    have := (u7 + c8).isLt
    have := u7.isLt
    have := c8.isLt
    by_cases h : (u7 + c8).ult c8 = true
    · simp only [h, ↓reduceIte] at e7 ⊢
      have : 2 ^ 32 ≤ u7.toNat + c8.toNat := by omega
      simp [this]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at e7 ⊢
      have : ¬ 2 ^ 32 ≤ u7.toNat + c8.toNat := by omega
      simp [this]
  have hkv : kv.toNat = feLazyAddK (eval8 xs) (eval8 ys) := by
    unfold feLazyAddK
    dsimp only [kv]
    rw [BitVec.toNat_add, hhbit, ← hu_mod, ← hc_div, ← hu7_div]
    have hlt32 : c8.toNat + (if 2 ^ 32 ≤ u7.toNat + c8.toNat then 1 else 0) < 2 ^ 32 := by
      have hc8_le : c8.toNat ≤ 1 := hc_le
      split <;> omega
    exact Nat.mod_eq_of_lt hlt32
  have heval : eval8 (foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 kv) =
      feLazyAdd (eval8 xs) (eval8 ys) := by
    have hk2 := (feLazyAdd_spec (eval8_lt_pow256 hxs) (eval8_lt_pow256 hys)).1
    rw [foldAddLimbs_eval8 _ _ _ _ _ _ _ _ _ (by
      rw [hkv]; omega), hu_mod, hkv]
    rfl
  refine ⟨foldAddLimbs u0 u1 u2 u3 u4 u5 u6 u7 kv, dm2, r9, rfl, heval, hm2, h9a0, h9ra,
    by rw [h9sp]; simp [r8, r7, r6, ← hr5, r3, h2sp, r1, r0], ?_⟩
  have hpc4 : Int64.ofBitVec (((Int64.ofNat 0x98 + -62).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat 0x5a := by decide
  have hpc5 : Int64.ofBitVec ((0x9c#32 : BitVec 32).zeroExtend 64) = Int64.ofNat 0x9c := by decide
  have hpc9 : Int64.ofBitVec (((Int64.ofNat 0xa8 + 168).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat 0x150 := by decide
  have hall :=
    s0.trans_eq (c0_nextPc_eq_state (by decide))
    (s1.trans_eq (c0_nextPc_eq_state (by decide))
    (sloop.trans_eq rfl
    (s3.trans_eq (c0_nextPc_eq_state (by decide))
    (s4.trans_eq (by rw [hpc4]; rfl)
    (s5.trans_eq (by simp only [hr5, hpc5])
    (s6.trans_eq (c0_nextPc_eq_state (by decide))
    (s7.trans_eq (c0_nextPc_eq_state (by decide))
    (s8.trans_eq (c0_nextPc_eq_state (by decide))
    (s9.trans_eq (by simp only [RegFile.set_x0, hpc9]) s10)))))))))
  refine hall.cast rfl ?_
  have hmap : (List.range 8).map (fun t => 8 - 8 + t) = List.range 8 := by decide
  rw [hmap]
  simp only [feAddLeak, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ## 3. `fe_sub` (`0x0ac..0x14c` → `.Llazy_fold_sub_reg`) -/

/-- Pure 1-limb borrow-propagating subtraction step matching `fe_sub` (`0xb8..0x142`). -/
def feSubStepLimb (a b br : BitVec 32) : BitVec 32 × BitVec 32 :=
  let b1 : BitVec 32 := if a.ult br then 1#32 else 0#32
  let t := a - br
  let b2 : BitVec 32 := if t.ult b then 1#32 else 0#32
  (t - b, b2 + b1)

theorem feSubStepLimb_spec (a b br : BitVec 32) (hbr : br.toNat ≤ 1) :
    let p := feSubStepLimb a b br
    p.2.toNat ≤ 1 ∧ p.1.toNat + b.toNat + br.toNat = a.toNat + p.2.toNat * 2 ^ 32 := by
  unfold feSubStepLimb
  dsimp only
  generalize hb1 : (if a.ult br then 1#32 else 0#32) = b1
  generalize ht : a - br = t
  generalize hb2 : (if t.ult b then 1#32 else 0#32) = b2
  generalize hd : t - b = diff
  have ha := a.isLt
  have hb := b.isLt
  have e1 : t.toNat + br.toNat = a.toNat + b1.toNat * 2 ^ 32 := by
    rw [← hb1, bv32_ult_toNat, ← ht]
    exact bv32_sub_borrow a br
  have e2 : diff.toNat + b.toNat = t.toNat + b2.toNat * 2 ^ 32 := by
    rw [← hb2, bv32_ult_toNat, ← hd]
    exact bv32_sub_borrow t b
  have hle1 : b1.toNat ≤ 1 := by rw [← hb1, bv32_ult_toNat]; split <;> omega
  have hle2 : b2.toNat ≤ 1 := by rw [← hb2, bv32_ult_toNat]; split <;> omega
  have hsum : b2.toNat + b1.toNat ≤ 1 := by
    have := t.isLt
    have := diff.isLt
    omega
  have hadd : (b2 + b1).toNat = b2.toNat + b1.toNat := by
    rw [BitVec.toNat_add]
    omega
  rw [hadd]
  exact ⟨hsum, by omega⟩

/-- Exact `CtProfile.bao1x` leakage trace of `fe_sub` (`0x0ac..0x14c` → `.Llazy_fold_sub_reg`). -/
noncomputable def feSubLeak (out a b retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0xac#32 2, .load a .W32, .fetch 0xae#32 2, .load b .W32
  , .fetch 0xb0#32 4, .fetch 0xb4#32 4
  , .fetch 0xb8#32 2, .load (a + 4#32) .W32, .fetch 0xba#32 2, .load (b + 4#32) .W32
  , .fetch 0xbc#32 4, .fetch 0xc0#32 2, .fetch 0xc2#32 4, .fetch 0xc6#32 4, .fetch 0xca#32 2
  , .fetch 0xcc#32 2, .load (a + 8#32) .W32, .fetch 0xce#32 2, .load (b + 8#32) .W32
  , .fetch 0xd0#32 4, .fetch 0xd4#32 2, .fetch 0xd6#32 4, .fetch 0xda#32 4, .fetch 0xde#32 2
  , .fetch 0xe0#32 2, .load (a + 12#32) .W32, .fetch 0xe2#32 2, .load (b + 12#32) .W32
  , .fetch 0xe4#32 4, .fetch 0xe8#32 2, .fetch 0xea#32 4, .fetch 0xee#32 4, .fetch 0xf2#32 2
  , .fetch 0xf4#32 2, .load (a + 16#32) .W32, .fetch 0xf6#32 2, .load (b + 16#32) .W32
  , .fetch 0xf8#32 4, .fetch 0xfc#32 2, .fetch 0xfe#32 4, .fetch 0x102#32 4, .fetch 0x106#32 2
  , .fetch 0x108#32 2, .load (a + 20#32) .W32, .fetch 0x10a#32 2, .load (b + 20#32) .W32
  , .fetch 0x10c#32 4, .fetch 0x110#32 2, .fetch 0x112#32 4, .fetch 0x116#32 4, .fetch 0x11a#32 2
  , .fetch 0x11c#32 2, .load (a + 24#32) .W32, .fetch 0x11e#32 2, .load (b + 24#32) .W32
  , .fetch 0x120#32 4, .fetch 0x124#32 2, .fetch 0x126#32 4, .fetch 0x12a#32 2
  , .fetch 0x12c#32 2, .fetch 0x12e#32 2
  , .fetch 0x130#32 2, .load (a + 28#32) .W32, .fetch 0x132#32 2, .load (b + 28#32) .W32
  , .fetch 0x134#32 4, .fetch 0x138#32 2, .fetch 0x13a#32 4, .fetch 0x13e#32 4
  , .fetch 0x142#32 2, .fetch 0x144#32 4, .fetch 0x148#32 2, .fetch 0x14a#32 2
  , .fetch 0x14c#32 2, .jump ] ++
  foldSubLeak out retPc

private noncomputable def feSubBlock : List (Nat × Instr) :=
  [ (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 0 }⟩)
  , (4, ⟨.SLTU .x15 .x13 .x14⟩), (4, ⟨.SUB .x8 .x13 .x14⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 4 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 4 }⟩)
  , (4, ⟨.SLTU .x5 .x13 .x15⟩), (2, ⟨.SUB .x13 .x13 .x15⟩)
  , (4, ⟨.SLTU .x15 .x13 .x14⟩), (4, ⟨.SUB .x9 .x13 .x14⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 8 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 8 }⟩)
  , (4, ⟨.SLTU .x5 .x13 .x15⟩), (2, ⟨.SUB .x13 .x13 .x15⟩)
  , (4, ⟨.SLTU .x15 .x13 .x14⟩), (4, ⟨.SUB .x3 .x13 .x14⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 12 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 12 }⟩)
  , (4, ⟨.SLTU .x5 .x13 .x15⟩), (2, ⟨.SUB .x13 .x13 .x15⟩)
  , (4, ⟨.SLTU .x15 .x13 .x14⟩), (4, ⟨.SUB .x4 .x13 .x14⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 16 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 16 }⟩)
  , (4, ⟨.SLTU .x5 .x13 .x15⟩), (2, ⟨.SUB .x13 .x13 .x15⟩)
  , (4, ⟨.SLTU .x15 .x13 .x14⟩), (4, ⟨.SUB .x26 .x13 .x14⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 20 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 20 }⟩)
  , (4, ⟨.SLTU .x5 .x13 .x15⟩), (2, ⟨.SUB .x13 .x13 .x15⟩)
  , (4, ⟨.SLTU .x15 .x13 .x14⟩), (4, ⟨.SUB .x27 .x13 .x14⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 24 }⟩)
  , (2, ⟨.LW .x14 { base := .x12, offset := .int64 24 }⟩)
  , (4, ⟨.SLTU .x5 .x13 .x15⟩), (2, ⟨.SUB .x13 .x13 .x15⟩)
  , (4, ⟨.SLTU .x15 .x13 .x14⟩), (2, ⟨.SUB .x13 .x13 .x14⟩)
  , (2, ⟨.ADD .x6 .x0 .x13⟩), (2, ⟨.ADD .x15 .x15 .x5⟩)
  , (2, ⟨.LW .x11 { base := .x11, offset := .int64 28 }⟩)
  , (2, ⟨.LW .x12 { base := .x12, offset := .int64 28 }⟩)
  , (4, ⟨.SLTU .x14 .x11 .x15⟩), (2, ⟨.SUB .x11 .x11 .x15⟩)
  , (4, ⟨.SLTU .x15 .x11 .x12⟩), (4, ⟨.SUB .x12 .x11 .x12⟩)
  , (2, ⟨.ADD .x15 .x15 .x14⟩), (4, ⟨.SLTU .x14 .x12 .x15⟩)
  , (2, ⟨.ADD .x11 .x0 .x6⟩), (2, ⟨.ADD .x15 .x15 .x14⟩)
  , (2, ⟨.JAL .x0 (.int64 (-324))⟩) ]

private theorem feSubBlock_ok :
    checkPureBlockHws (c0TextHws.drop (0xac / 2)) feSubBlock = true := by
  decide +kernel

private theorem feSub_mid_step {d : MachineData 32} {a b ai bi br : BitVec 32}
    {pc : Nat} {rd : Reg} {off : Int64}
    (f0 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat pc) =
      some (2, ⟨.LW .x13 { base := .x11, offset := .int64 off }⟩))
    (f1 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + 2)) =
      some (2, ⟨.LW .x14 { base := .x12, offset := .int64 off }⟩))
    (f2 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + 4)) =
      some (4, ⟨.SLTU .x5 .x13 .x15⟩))
    (f3 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + 8)) =
      some (2, ⟨.SUB .x13 .x13 .x15⟩))
    (f4 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + 10)) =
      some (4, ⟨.SLTU .x15 .x13 .x14⟩))
    (f5 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + 14)) =
      some (4, ⟨.SUB rd .x13 .x14⟩))
    (f6 : fetchDecode Config.rv32imc c0TextBytes 0#32 (Int64.ofNat (pc + 18)) =
      some (2, ⟨.ADD .x15 .x15 .x5⟩))
    (hpc : pc + 20 < 2 ^ 32)
    (hrd : rd ≠ .x0 ∧ rd ≠ .x5 ∧ rd ≠ .x13 ∧ rd ≠ .x14 ∧ rd ≠ .x15 ∧ rd ≠ .x11 ∧ rd ≠ .x12)
    (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b) (ha5 : d.regs.get .x15 = br)
    (hA : HasWord32 d.dmem (a + off.toBitVec.setWidth 32) ai)
    (hB : HasWord32 d.dmem (b + off.toBitVec.setWidth 32) bi)
    (halA : (a + off.toBitVec.setWidth 32).toNat % 4 = 0)
    (halB : (b + off.toBitVec.setWidth 32).toNat % 4 = 0) :
    let p := feSubStepLimb ai bi br
    ∃ r',
      (∀ r, r ≠ .x5 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r ≠ rd → r'.get r = d.regs.get r) ∧
      r'.get rd = p.1 ∧ r'.get .x15 = p.2 ∧
      C0Reach ⟨d, Int64.ofNat pc⟩ ⟨{ d with regs := r' }, Int64.ofNat (pc + 20)⟩
        [ .fetch (BitVec.ofNat 32 pc) 2, .load (a + off.toBitVec.setWidth 32) .W32
        , .fetch (BitVec.ofNat 32 (pc + 2)) 2, .load (b + off.toBitVec.setWidth 32) .W32
        , .fetch (BitVec.ofNat 32 (pc + 4)) 4, .fetch (BitVec.ofNat 32 (pc + 8)) 2
        , .fetch (BitVec.ofNat 32 (pc + 10)) 4, .fetch (BitVec.ofNat 32 (pc + 14)) 4
        , .fetch (BitVec.ofNat 32 (pc + 18)) 2 ] := by
  let b1 : BitVec 32 := if ai.ult br then 1#32 else 0#32
  let t := ai - br
  let b2 : BitVec 32 := if t.ult bi then 1#32 else 0#32
  let diff := t - bi
  let br' := b2 + b1
  have s0 := C0Reach.step_lw (d := d) f0 (by
    rw [ha1]) hA halA
  let r0 := d.regs.set .x13 ai
  have s1 := C0Reach.step_lw (d := { d with regs := r0 }) f1 (by simp [r0, ha2]) hB halB
  let r1 := r0.set .x14 bi
  let r2 := r1.set .x5 b1
  have s2 := C0Reach.step_alu (d := { d with regs := r1 }) (regs' := r2) f2
    (by simp [c0EvalAluOp, r2, r1, r0, b1, ha5])
  let r3 := r2.set .x13 t
  have s3 := C0Reach.step_alu (d := { d with regs := r2 }) (regs' := r3) f3
    (by simp [c0EvalAluOp, r3, r2, r1, r0, t, ha5])
  let r4 := r3.set .x15 b2
  have s4 := C0Reach.step_alu (d := { d with regs := r3 }) (regs' := r4) f4
    (by simp [c0EvalAluOp, r4, r3, r2, r1, b2])
  let r5 := r4.set rd diff
  have s5 := C0Reach.step_alu (d := { d with regs := r4 }) (regs' := r5) f5
    (by simp [c0EvalAluOp, r5, r4, r3, r2, r1, diff])
  let r6 := r5.set .x15 br'
  have hr5_15 : r5.get .x15 = b2 := by
    simp [r5, r4, RegFile.get_set_of_ne, hrd.2.2.2.2.1]
  have hr5_5 : r5.get .x5 = b1 := by
    simp [r5, r4, r3, r2, RegFile.get_set_of_ne, hrd.2.1]
  have s6 := C0Reach.step_alu (d := { d with regs := r5 }) (regs' := r6) f6
    (by simp [c0EvalAluOp, r6, hr5_15, hr5_5, br'])
  refine ⟨r6, fun r h5 h13 h14 h15 hrd' => by
      simp [r6, r5, r4, r3, r2, r1, r0, RegFile.get_set_of_ne, h5.symm, h13.symm, h14.symm,
        h15.symm, hrd'.symm],
    by simp only [r6, r5, RegFile.get_set_of_ne _ hrd.2.2.2.2.1.symm,
      RegFile.get_set_same _ hrd.1]; rfl,
    by simp [r6, br']; rfl, ?_⟩
  have hall :=
    s0.trans_eq (c0_nextPc_eq_state (by omega))
    (s1.trans_eq (c0_nextPc_eq_state (by omega))
    (s2.trans_eq (c0_nextPc_eq_state (by omega))
    (s3.trans_eq (c0_nextPc_eq_state (by omega))
    (s4.trans_eq (c0_nextPc_eq_state (by omega))
    (s5.trans_eq (c0_nextPc_eq_state (by omega)) s6)))))
  refine hall.cast (c0_nextPc_eq_state (by omega)) ?_
  simp only [List.cons_append, List.nil_append, c0_fetchBv_ofNat pc (by omega),
    c0_fetchBv_ofNat (pc + 2) (by omega), c0_fetchBv_ofNat (pc + 4) (by omega),
    c0_fetchBv_ofNat (pc + 8) (by omega), c0_fetchBv_ofNat (pc + 10) (by omega),
    c0_fetchBv_ofNat (pc + 14) (by omega), c0_fetchBv_ofNat (pc + 18) (by omega)]

private theorem feSub_nat_arith
    {x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
     u0 u1 u2 u3 u4 u5 u6 u7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (hu0 : u0 < 2 ^ 32) (hu1 : u1 < 2 ^ 32) (hu2 : u2 < 2 ^ 32) (hu3 : u3 < 2 ^ 32)
    (hu4 : u4 < 2 ^ 32) (hu5 : u5 < 2 ^ 32) (hu6 : u6 < 2 ^ 32) (hu7 : u7 < 2 ^ 32)
    (hb7 : b7 ≤ 1)
    (e0 : u0 + y0 = x0 + b0 * 2 ^ 32) (e1 : u1 + y1 + b0 = x1 + b1 * 2 ^ 32)
    (e2 : u2 + y2 + b1 = x2 + b2 * 2 ^ 32) (e3 : u3 + y3 + b2 = x3 + b3 * 2 ^ 32)
    (e4 : u4 + y4 + b3 = x4 + b4 * 2 ^ 32) (e5 : u5 + y5 + b4 = x5 + b5 * 2 ^ 32)
    (e6 : u6 + y6 + b5 = x6 + b6 * 2 ^ 32) (e7 : u7 + y7 + b6 = x7 + b7 * 2 ^ 32) :
    let X := x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7
    let Y := y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2 + 2 ^ 96 * y3 +
      2 ^ 128 * y4 + 2 ^ 160 * y5 + 2 ^ 192 * y6 + 2 ^ 224 * y7
    let U := u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7
    U = (if X < Y then X + 2 ^ 256 - Y else X - Y) ∧ b7 = (if X < Y then 1 else 0) := by
  have hsum : u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 +
      (y0 + 2 ^ 32 * y1 + 2 ^ 64 * y2 + 2 ^ 96 * y3 +
      2 ^ 128 * y4 + 2 ^ 160 * y5 + 2 ^ 192 * y6 + 2 ^ 224 * y7) =
      (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7) + b7 * 2 ^ 256 := by
    grind
  have hult : u0 + 2 ^ 32 * u1 + 2 ^ 64 * u2 + 2 ^ 96 * u3 +
      2 ^ 128 * u4 + 2 ^ 160 * u5 + 2 ^ 192 * u6 + 2 ^ 224 * u7 < 2 ^ 256 := by omega
  constructor <;> (split <;> omega)

private theorem feSub_tail67 {d : MachineData 32} {a b x6 y6 x7 y7 br5 : BitVec 32}
    (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b) (ha5 : d.regs.get .x15 = br5)
    (hA6 : HasWord32 d.dmem (a + 24#32) x6) (hB6 : HasWord32 d.dmem (b + 24#32) y6)
    (hA7 : HasWord32 d.dmem (a + 28#32) x7) (hB7 : HasWord32 d.dmem (b + 28#32) y7)
    (halA : a.toNat % 4 = 0) (halB : b.toNat % 4 = 0) :
    let p6 := feSubStepLimb x6 y6 br5
    let p7 := feSubStepLimb x7 y7 p6.2
    let kv := p7.2 + (if p7.1.ult p7.2 then 1#32 else 0#32)
    ∃ r7,
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        r7.get r = d.regs.get r) ∧
      r7.get .x11 = p6.1 ∧ r7.get .x12 = p7.1 ∧ r7.get .x15 = kv ∧
      C0Reach ⟨d, Int64.ofNat 0x11c⟩ ⟨{ d with regs := r7 }, Int64.ofNat 0x08⟩
        [ .fetch 0x11c#32 2, .load (a + 24#32) .W32, .fetch 0x11e#32 2, .load (b + 24#32) .W32
        , .fetch 0x120#32 4, .fetch 0x124#32 2, .fetch 0x126#32 4, .fetch 0x12a#32 2
        , .fetch 0x12c#32 2, .fetch 0x12e#32 2
        , .fetch 0x130#32 2, .load (a + 28#32) .W32, .fetch 0x132#32 2, .load (b + 28#32) .W32
        , .fetch 0x134#32 4, .fetch 0x138#32 2, .fetch 0x13a#32 4, .fetch 0x13e#32 4
        , .fetch 0x142#32 2, .fetch 0x144#32 4, .fetch 0x148#32 2, .fetch 0x14a#32 2
        , .fetch 0x14c#32 2, .jump ] := by
  have halK : ∀ (base : BitVec 32) (k : Nat), base.toNat % 4 = 0 → k % 4 = 0 →
      (base + BitVec.ofNat 32 k).toNat % 4 = 0 := fun base k hb hk => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let p6 := feSubStepLimb x6 y6 br5
  let b6a : BitVec 32 := if x6.ult br5 then 1#32 else 0#32
  let t6 := x6 - br5
  let b6b : BitVec 32 := if t6.ult y6 then 1#32 else 0#32
  have s6_0 := C0Reach.step_lw (d := d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 39) (pc := 0x11c)
      (by decide) (by decide) (by decide)) (by rw [ha1]; rfl) hA6 (halK a 24 halA rfl)
  let r6a := d.regs.set .x13 x6
  have s6_1 := C0Reach.step_lw (d := { d with regs := r6a })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 40) (pc := 0x11e)
      (by decide) (by decide) (by decide)) (by simp [r6a, ha2]) hB6 (halK b 24 halB rfl)
  let r6b := r6a.set .x14 y6
  let r6c := r6b.set .x5 b6a
  have s6_2 := C0Reach.step_alu (d := { d with regs := r6b }) (regs' := r6c)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 41) (pc := 0x120)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r6c, r6b, r6a, ha5, b6a])
  let r6d := r6c.set .x13 t6
  have s6_3 := C0Reach.step_alu (d := { d with regs := r6c }) (regs' := r6d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 42) (pc := 0x124)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r6d, r6c, r6b, r6a, ha5, t6])
  let r6e := r6d.set .x15 b6b
  have s6_4 := C0Reach.step_alu (d := { d with regs := r6d }) (regs' := r6e)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 43) (pc := 0x126)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r6e, r6d, r6c, r6b, b6b])
  let r6f := r6e.set .x13 p6.1
  have s6_5 := C0Reach.step_alu (d := { d with regs := r6e }) (regs' := r6f)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 44) (pc := 0x12a)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r6f, r6e, r6d, r6c, r6b, p6, feSubStepLimb, t6])
  let r6g := r6f.set .x6 p6.1
  have s6_6 := C0Reach.step_alu (d := { d with regs := r6f }) (regs' := r6g)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 45) (pc := 0x12c)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r6g, r6f])
  let r6 := r6g.set .x15 p6.2
  have s6_7 := C0Reach.step_alu (d := { d with regs := r6g }) (regs' := r6)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 46) (pc := 0x12e)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r6, r6g, r6f, r6e, r6d, r6c, p6, feSubStepLimb, b6a, b6b, t6])
  let p7 := feSubStepLimb x7 y7 p6.2
  let b7a : BitVec 32 := if x7.ult p6.2 then 1#32 else 0#32
  let t7 := x7 - p6.2
  let b7b : BitVec 32 := if t7.ult y7 then 1#32 else 0#32
  let zbit : BitVec 32 := if p7.1.ult p7.2 then 1#32 else 0#32
  let kv := p7.2 + zbit
  have s7_0 := C0Reach.step_lw (d := { d with regs := r6 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 47) (pc := 0x130)
      (by decide) (by decide) (by decide))
    (by simp [r6, r6g, r6f, r6e, r6d, r6c, r6b, r6a, ha1]) hA7 (halK a 28 halA rfl)
  let r7a := r6.set .x11 x7
  have s7_1 := C0Reach.step_lw (d := { d with regs := r7a })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 48) (pc := 0x132)
      (by decide) (by decide) (by decide))
    (by simp [r7a, r6, r6g, r6f, r6e, r6d, r6c, r6b, r6a, ha2]) hB7 (halK b 28 halB rfl)
  let r7b := r7a.set .x12 y7
  let r7c := r7b.set .x14 b7a
  have s7_2 := C0Reach.step_alu (d := { d with regs := r7b }) (regs' := r7c)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 49) (pc := 0x134)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7c, r7b, r7a, r6, b7a])
  let r7d := r7c.set .x11 t7
  have s7_3 := C0Reach.step_alu (d := { d with regs := r7c }) (regs' := r7d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 50) (pc := 0x138)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7d, r7c, r7b, r7a, r6, t7])
  let r7e := r7d.set .x15 b7b
  have s7_4 := C0Reach.step_alu (d := { d with regs := r7d }) (regs' := r7e)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 51) (pc := 0x13a)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7e, r7d, r7c, r7b, b7b])
  let r7f := r7e.set .x12 p7.1
  have s7_5 := C0Reach.step_alu (d := { d with regs := r7e }) (regs' := r7f)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 52) (pc := 0x13e)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r7f, r7e, r7d, r7c, r7b, p7, feSubStepLimb, t7])
  let r7g := r7f.set .x15 p7.2
  have s7_6 := C0Reach.step_alu (d := { d with regs := r7f }) (regs' := r7g)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 53) (pc := 0x142)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r7g, r7f, r7e, r7d, r7c, p7, feSubStepLimb, b7a, b7b, t7])
  let r7h := r7g.set .x14 zbit
  have s7_7 := C0Reach.step_alu (d := { d with regs := r7g }) (regs' := r7h)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 54) (pc := 0x144)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7h, r7g, r7f, zbit])
  let r7i := r7h.set .x11 p6.1
  have s7_8 := C0Reach.step_alu (d := { d with regs := r7h }) (regs' := r7i)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 55) (pc := 0x148)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r7i, r7h, r7g, r7f, r7e, r7d, r7c, r7b, r7a, r6, r6g])
  let r7 := r7i.set .x15 kv
  have s7_9 := C0Reach.step_alu (d := { d with regs := r7i }) (regs' := r7)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 56) (pc := 0x14a)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7, r7i, r7h, r7g, kv])
  have s8 := C0Reach.step_jal (d := { d with regs := r7 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 57) (pc := 0x14c)
      (by decide) (by decide) (by decide)) (by decide)
  have hpc8 : Int64.ofBitVec (((Int64.ofNat 0x14c + -324).toBitVec.setWidth 32).zeroExtend 64) =
      Int64.ofNat 0x08 := by decide
  refine ⟨r7, fun r h5 h6 h11 h12 h13 h14 h15 => by
      simp [r7, r7i, r7h, r7g, r7f, r7e, r7d, r7c, r7b, r7a, r6, r6g, r6f, r6e, r6d, r6c, r6b, r6a,
        RegFile.get_set_of_ne, h5.symm, h6.symm, h11.symm, h12.symm, h13.symm, h14.symm, h15.symm],
    by simp [r7, r7i]; rfl, by simp [r7, r7i, r7h, r7g, r7f]; rfl, by simp [r7]; rfl, ?_⟩
  have hall :=
    s6_0.trans_eq (c0_nextPc_eq_state (by decide))
    (s6_1.trans_eq (c0_nextPc_eq_state (by decide))
    (s6_2.trans_eq (c0_nextPc_eq_state (by decide))
    (s6_3.trans_eq (c0_nextPc_eq_state (by decide))
    (s6_4.trans_eq (c0_nextPc_eq_state (by decide))
    (s6_5.trans_eq (c0_nextPc_eq_state (by decide))
    (s6_6.trans_eq (c0_nextPc_eq_state (by decide))
    (s6_7.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_0.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_1.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_2.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_3.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_4.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_5.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_6.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_7.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_8.trans_eq (c0_nextPc_eq_state (by decide))
    (s7_9.trans_eq (c0_nextPc_eq_state (by decide)) s8)))))))))))))))))
  refine hall.cast (by simp only [RegFile.set_x0, hpc8]) ?_
  simp only [List.cons_append, List.nil_append]
  rfl

/-- **Verified `fe_sub` (`0x0ac..0x14c` → `.Llazy_fold_sub_reg`):** computes
`P256FieldMath.feLazySub (eval8 xs) (eval8 ys)` at `out` with arbitrary aliasing. -/
theorem feSub_reach {d : MachineData 32} {out a b retPc : BitVec 32}
    {xs ys old : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = out) (ha1 : d.regs.get .x11 = a) (ha2 : d.regs.get .x12 = b)
    (hra : d.regs.get .x1 = retPc)
    (halO : out.toNat % 4 = 0) (halA : a.toNat % 4 = 0) (halB : b.toNat % 4 = 0)
    (hret : retPc.toNat % 2 = 0)
    (hxs : xs.length = 8) (hys : ys.length = 8) (hold : old.length = 8)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes old).At out) ⋆ R)
    (hA : HasWords32 d.dmem a xs) (hB : HasWords32 d.dmem b ys) :
    ∃ zs dm' r',
      zs.length = 8 ∧
      eval8 zs = feLazySub (eval8 xs) (eval8 ys) ∧
      (dm' =⋆ Eq ((words32ToBytes zs).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      C0Reach ⟨d, Int64.ofNat 0xac⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (feSubLeak out a b retPc) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2,
    _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hxs
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2,
    _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hys
  have halK : ∀ (base : BitVec 32) (k : Nat), base.toNat % 4 = 0 → k % 4 = 0 →
      (base + BitVec.ofNat 32 k).toNat % 4 = 0 := fun base k hb hk => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨b0, hb0⟩ : ∃ v : BitVec 32, (if x0.ult y0 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨u0, hu0⟩ : ∃ v : BitVec 32, x0 - y0 = v := ⟨_, rfl⟩
  have s0a := C0Reach.step_lw (d := d)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 0) (pc := 0xac)
      (by decide) (by decide) (by decide)) (by simp [ha1]) (by simpa using hA 0 (by simp)) halA
  let r0a := d.regs.set .x13 x0
  have s0b := C0Reach.step_lw (d := { d with regs := r0a })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 1) (pc := 0xae)
      (by decide) (by decide) (by decide)) (by simp [r0a, ha2]) (by simpa using hB 0 (by simp)) halB
  let r0b := r0a.set .x14 y0
  let r0c := r0b.set .x15 b0
  have s0c := C0Reach.step_alu (d := { d with regs := r0b }) (regs' := r0c)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 2) (pc := 0xb0)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r0c, r0b, r0a, hb0])
  let r0 := r0c.set .x8 u0
  have s0d := C0Reach.step_alu (d := { d with regs := r0c }) (regs' := r0)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 3) (pc := 0xb4)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r0, r0c, r0b, r0a, hu0])
  obtain ⟨p1, hp1⟩ : ∃ p, feSubStepLimb x1 y1 b0 = p := ⟨_, rfl⟩
  obtain ⟨r1, h1eq, h1s1, h1br, s1⟩ := feSub_mid_step (d := { d with regs := r0 })
    (ai := x1) (bi := y1) (br := b0) (pc := 0xb8) (rd := .x9) (off := 4)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 4) (pc := 0xb8)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 5) (pc := 0xba)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 6) (pc := 0xbc)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 7) (pc := 0xc0)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 8) (pc := 0xc2)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 9) (pc := 0xc6)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 10) (pc := 0xca)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by simp [r0, r0c, r0b, r0a, ha1]) (by simp [r0, r0c, r0b, r0a, ha2])
    (by simp [r0, r0c]) (hA 1 (by simp)) (hB 1 (by simp)) (halK a 4 halA rfl) (halK b 4 halB rfl)
  rw [hp1] at h1s1 h1br
  obtain ⟨p2, hp2⟩ : ∃ p, feSubStepLimb x2 y2 p1.2 = p := ⟨_, rfl⟩
  obtain ⟨r2, h2eq, h2gp, h2br, s2⟩ := feSub_mid_step (d := { d with regs := r1 })
    (ai := x2) (bi := y2) (br := p1.2) (pc := 0xcc) (rd := .x3) (off := 8)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 11) (pc := 0xcc)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 12) (pc := 0xce)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 13) (pc := 0xd0)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 14) (pc := 0xd4)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 15) (pc := 0xd6)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 16) (pc := 0xda)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 17) (pc := 0xde)
      (by decide) (by decide) (by decide))
    (by decide) (by decide)
    (by

      rw [h1eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]

      simp [r0, r0c, r0b, r0a, ha1])
    (by

      rw [h1eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]

      simp [r0, r0c, r0b, r0a, ha2])
    h1br (hA 2 (by simp)) (hB 2 (by simp)) (halK a 8 halA rfl) (halK b 8 halB rfl)
  rw [hp2] at h2gp h2br
  obtain ⟨p3, hp3⟩ : ∃ p, feSubStepLimb x3 y3 p2.2 = p := ⟨_, rfl⟩
  obtain ⟨r3, h3eq, h3tp, h3br, s3⟩ := feSub_mid_step (d := { d with regs := r2 })
    (ai := x3) (bi := y3) (br := p2.2) (pc := 0xe0) (rd := .x4) (off := 12)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 18) (pc := 0xe0)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 19) (pc := 0xe2)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 20) (pc := 0xe4)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 21) (pc := 0xe8)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 22) (pc := 0xea)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 23) (pc := 0xee)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 24) (pc := 0xf2)
      (by decide) (by decide) (by decide))
    (by decide) (by decide)
    (by
      rw [h2eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, ha1])
    (by
      rw [h2eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, ha2])
    h2br (hA 3 (by simp)) (hB 3 (by simp)) (halK a 12 halA rfl) (halK b 12 halB rfl)
  rw [hp3] at h3tp h3br
  obtain ⟨p4, hp4⟩ : ∃ p, feSubStepLimb x4 y4 p3.2 = p := ⟨_, rfl⟩
  obtain ⟨r4, h4eq, h4x26, h4br, s4⟩ := feSub_mid_step (d := { d with regs := r3 })
    (ai := x4) (bi := y4) (br := p3.2) (pc := 0xf4) (rd := .x26) (off := 16)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 25) (pc := 0xf4)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 26) (pc := 0xf6)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 27) (pc := 0xf8)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 28) (pc := 0xfc)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 29) (pc := 0xfe)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 30) (pc := 0x102)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 31) (pc := 0x106)
      (by decide) (by decide) (by decide))
    (by decide) (by decide)
    (by
      rw [h3eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        h2eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, ha1])
    (by
      rw [h3eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        h2eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, ha2])
    h3br (hA 4 (by simp)) (hB 4 (by simp)) (halK a 16 halA rfl) (halK b 16 halB rfl)
  rw [hp4] at h4x26 h4br
  obtain ⟨p5, hp5⟩ : ∃ p, feSubStepLimb x5 y5 p4.2 = p := ⟨_, rfl⟩
  obtain ⟨r5, h5eq, h5x27, h5br, s5⟩ := feSub_mid_step (d := { d with regs := r4 })
    (ai := x5) (bi := y5) (br := p4.2) (pc := 0x108) (rd := .x27) (off := 20)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 32) (pc := 0x108)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 33) (pc := 0x10a)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 34) (pc := 0x10c)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 35) (pc := 0x110)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 36) (pc := 0x112)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 37) (pc := 0x116)
      (by decide) (by decide) (by decide))
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feSubBlock_ok (k := 38) (pc := 0x11a)
      (by decide) (by decide) (by decide))
    (by decide) (by decide)
    (by
      rw [h4eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        h3eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        h2eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, ha1])
    (by
      rw [h4eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        h3eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        h2eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, ha2])
    h4br (hA 5 (by simp)) (hB 5 (by simp)) (halK a 20 halA rfl) (halK b 20 halB rfl)
  rw [hp5] at h5x27 h5br
  have hr5_a : r5.get .x11 = a := by
    rw [h5eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      h4eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      h3eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      h2eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      h1eq .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [r0, r0c, r0b, r0a, ha1]
  have hr5_b : r5.get .x12 = b := by
    rw [h5eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
      h4eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
      h3eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
      h2eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide),
      h1eq .x12 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [r0, r0c, r0b, r0a, ha2]
  obtain ⟨p6, hp6⟩ : ∃ p, feSubStepLimb x6 y6 p5.2 = p := ⟨_, rfl⟩
  obtain ⟨p7, hp7⟩ : ∃ p, feSubStepLimb x7 y7 p6.2 = p := ⟨_, rfl⟩
  obtain ⟨kv, hkv_eq⟩ : ∃ v, p7.2 + (if p7.1.ult p7.2 then 1#32 else 0#32) = v := ⟨_, rfl⟩
  obtain ⟨r7, hr7_base, hr7_a1, hr7_a2, hr7_a5, s67⟩ := feSub_tail67
    (d := { d with regs := r5 }) (x6 := x6) (y6 := y6) (x7 := x7) (y7 := y7) (br5 := p5.2)
    hr5_a hr5_b h5br (hA 6 (by simp)) (hB 6 (by simp))
    (hA 7 (by simp)) (hB 7 (by simp)) halA halB
  rw [hp6] at hr7_a1 hr7_a2 hr7_a5
  rw [hp7] at hr7_a2 hr7_a5
  rw [hkv_eq] at hr7_a5
  have hr7_sp : r7.get .x2 = d.regs.get .x2 := by
    rw [hr7_base .x2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h5eq .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      h4eq .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      h3eq .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      h2eq .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
      h1eq .x2 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [r0, r0c, r0b, r0a]
  obtain ⟨dm', r', hdm', hra0, hrra, hrsp, _, _, _, s9⟩ := foldSub_reach
    (d := { d with regs := r7 }) (out := out) (retPc := retPc)
    (u0 := u0) (u1 := p1.1) (u2 := p2.1) (u3 := p3.1) (u4 := p4.1) (u5 := p5.1)
    (u6 := p6.1) (u7 := p7.1) (k := kv) (old := old) (R := R)
    (by
      rw [hr7_base .x10 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        h5eq .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
        h4eq .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
        h3eq .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
        h2eq .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x10 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, ha0])
    (by
      rw [hr7_base .x1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide),
        h5eq .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h4eq .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h3eq .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h2eq .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
        h1eq .x1 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp [r0, r0c, r0b, r0a, hra])
    (by rw [hr7_base .x8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h5eq .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
      h4eq .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
      h3eq .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
      h2eq .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
      h1eq .x8 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [r0])
    (by rw [hr7_base .x9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h5eq .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
      h4eq .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
      h3eq .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
      h2eq .x9 (by decide) (by decide) (by decide) (by decide) (by decide), h1s1])
    (by rw [hr7_base .x3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h5eq .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
      h4eq .x3 (by decide) (by decide) (by decide) (by decide) (by decide),
      h3eq .x3 (by decide) (by decide) (by decide) (by decide) (by decide), h2gp])
    (by rw [hr7_base .x4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h5eq .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
      h4eq .x4 (by decide) (by decide) (by decide) (by decide) (by decide), h3tp])
    (by rw [hr7_base .x26 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide),
      h5eq .x26 (by decide) (by decide) (by decide) (by decide) (by decide), h4x26])
    (by rw [hr7_base .x27 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h5x27])
    hr7_a1 hr7_a2 hr7_a5 halO hret hold hmem
  have hb0_le : b0.toNat ≤ 1 := by rw [← hb0, bv32_ult_toNat]; split <;> omega
  have e0 : u0.toNat + y0.toNat = x0.toNat + b0.toNat * 2 ^ 32 := by
    rw [← hb0, bv32_ult_toNat, ← hu0]
    exact bv32_sub_borrow x0 y0
  have ⟨hb1_le, e1⟩ :
    p1.2.toNat ≤ 1 ∧ p1.1.toNat + y1.toNat + b0.toNat = x1.toNat + p1.2.toNat * 2 ^ 32 := by
    rw [← hp1]; exact feSubStepLimb_spec x1 y1 b0 hb0_le
  have ⟨hb2_le, e2⟩ :
    p2.2.toNat ≤ 1 ∧ p2.1.toNat + y2.toNat + p1.2.toNat = x2.toNat + p2.2.toNat * 2 ^ 32 := by
    rw [← hp2]; exact feSubStepLimb_spec x2 y2 p1.2 hb1_le
  have ⟨hb3_le, e3⟩ :
    p3.2.toNat ≤ 1 ∧ p3.1.toNat + y3.toNat + p2.2.toNat = x3.toNat + p3.2.toNat * 2 ^ 32 := by
    rw [← hp3]; exact feSubStepLimb_spec x3 y3 p2.2 hb2_le
  have ⟨hb4_le, e4⟩ :
    p4.2.toNat ≤ 1 ∧ p4.1.toNat + y4.toNat + p3.2.toNat = x4.toNat + p4.2.toNat * 2 ^ 32 := by
    rw [← hp4]; exact feSubStepLimb_spec x4 y4 p3.2 hb3_le
  have ⟨hb5_le, e5⟩ :
    p5.2.toNat ≤ 1 ∧ p5.1.toNat + y5.toNat + p4.2.toNat = x5.toNat + p5.2.toNat * 2 ^ 32 := by
    rw [← hp5]; exact feSubStepLimb_spec x5 y5 p4.2 hb4_le
  have ⟨hb6_le, e6⟩ :
    p6.2.toNat ≤ 1 ∧ p6.1.toNat + y6.toNat + p5.2.toNat = x6.toNat + p6.2.toNat * 2 ^ 32 := by
    rw [← hp6]; exact feSubStepLimb_spec x6 y6 p5.2 hb5_le
  have ⟨hb7_le, e7⟩ :
    p7.2.toNat ≤ 1 ∧ p7.1.toNat + y7.toNat + p6.2.toNat = x7.toNat + p7.2.toNat * 2 ^ 32 := by
    rw [← hp7]; exact feSubStepLimb_spec x7 y7 p6.2 hb6_le
  have ⟨hu_eq, hb7_eq⟩ := feSub_nat_arith u0.isLt p1.1.isLt p2.1.isLt p3.1.isLt p4.1.isLt
    p5.1.isLt p6.1.isLt p7.1.isLt hb7_le e0 e1 e2 e3 e4 e5 e6 e7
  have hu_eval : eval8 [u0, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1] =
      if eval8 [x0, x1, x2, x3, x4, x5, x6, x7] < eval8 [y0, y1, y2, y3, y4, y5, y6, y7] then
        eval8 [x0, x1, x2, x3, x4, x5, x6, x7] + 2 ^ 256 - eval8 [y0, y1, y2, y3, y4, y5, y6, y7]
      else eval8 [x0, x1, x2, x3, x4, x5, x6, x7] - eval8 [y0, y1, y2, y3, y4, y5, y6, y7] := by
    rw [eval8_8, eval8_8, eval8_8]
    exact hu_eq
  have hb7_eval : p7.2.toNat =
      if eval8 [x0, x1, x2, x3, x4, x5, x6, x7] < eval8 [y0, y1, y2, y3, y4, y5, y6, y7]
      then 1 else 0 := by
    rw [eval8_8, eval8_8]
    exact hb7_eq
  have hp71_div : p7.1.toNat = eval8 [u0, p1.1, p2.1, p3.1, p4.1, p5.1, p6.1, p7.1] / 2 ^ 224 := by
    rw [eval8_8]
    have := u0.isLt; have := p1.1.isLt; have := p2.1.isLt; have := p3.1.isLt
    have := p4.1.isLt; have := p5.1.isLt; have := p6.1.isLt; have := p7.1.isLt
    omega
  have hzbit : (if p7.1.ult p7.2 then 1#32 else 0#32).toNat =
      if p7.1.toNat < p7.2.toNat then 1 else 0 := by
    rw [bv32_ult_toNat]
    simp [BitVec.ult]
  have hkv : kv.toNat = feLazySubK (eval8 [x0, x1, x2, x3, x4, x5, x6, x7])
      (eval8 [y0, y1, y2, y3, y4, y5, y6, y7]) := by
    unfold feLazySubK
    rw [← hkv_eq, BitVec.toNat_add, hzbit, hp71_div, hu_eval, hb7_eval]
    have hlt32 : (if eval8 [x0, x1, x2, x3, x4, x5, x6, x7] <
          eval8 [y0, y1, y2, y3, y4, y5, y6, y7] then 1 else 0) +
        (if (if eval8 [x0, x1, x2, x3, x4, x5, x6, x7] <
            eval8 [y0, y1, y2, y3, y4, y5, y6, y7] then
            eval8 [x0, x1, x2, x3, x4, x5, x6, x7] + 2 ^ 256 -
              eval8 [y0, y1, y2, y3, y4, y5, y6, y7]
          else eval8 [x0, x1, x2, x3, x4, x5, x6, x7] -
            eval8 [y0, y1, y2, y3, y4, y5, y6, y7]) / 2 ^ 224 <
          (if eval8 [x0, x1, x2, x3, x4, x5, x6, x7] <
            eval8 [y0, y1, y2, y3, y4, y5, y6, y7] then 1 else 0) then 1 else 0) < 2 ^ 32 := by
      split <;> split <;> omega
    exact Nat.mod_eq_of_lt hlt32
  have heval : eval8 (foldSubLimbs u0 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 kv) =
      feLazySub (eval8 [x0, x1, x2, x3, x4, x5, x6, x7])
        (eval8 [y0, y1, y2, y3, y4, y5, y6, y7]) := by
    have hk_le : kv.toNat ≤ 2 := by
      rw [hkv]
      exact (feLazySub_spec (eval8_lt_pow256 rfl) (eval8_lt_pow256 rfl)).1
    rw [foldSubLimbs_eval8 _ _ _ _ _ _ _ _ _ (by omega), hu_eval, hkv]
    unfold feLazySub
    have hd := p256Delta_lt_pow224
    have hK2 : feLazySubK (eval8 [x0, x1, x2, x3, x4, x5, x6, x7])
        (eval8 [y0, y1, y2, y3, y4, y5, y6, y7]) * p256Delta ≤ 2 * 2 ^ 256 := by
      have h1 : feLazySubK (eval8 [x0, x1, x2, x3, x4, x5, x6, x7])
          (eval8 [y0, y1, y2, y3, y4, y5, y6, y7]) ≤ 2 := by omega
      have h2 : p256Delta ≤ 2 ^ 256 := by omega
      exact Nat.mul_le_mul h1 h2
    have hadd : ∀ U K : Nat, K ≤ 2 * 2 ^ 256 →
        (U + 4 * 2 ^ 256 - K) % 2 ^ 256 = (U + 2 * 2 ^ 256 - K) % 2 ^ 256 := fun U K hK => by
      rw [show U + 4 * 2 ^ 256 - K = (U + 2 * 2 ^ 256 - K) + 2 * 2 ^ 256 by omega,
        Nat.add_mul_mod_self_right]
    exact hadd _ _ hK2
  refine ⟨foldSubLimbs u0 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 kv, dm', r', rfl, heval, hdm',
    hra0, hrra, by rw [hrsp, hr7_sp], ?_⟩
  have hall :=
    s0a.trans_eq (c0_nextPc_eq_state (by decide))
    (s0b.trans_eq (c0_nextPc_eq_state (by decide))
    (s0c.trans_eq (c0_nextPc_eq_state (by decide))
    (s0d.trans_eq (c0_nextPc_eq_state (by decide))
    (s1.trans_eq rfl (s2.trans_eq rfl (s3.trans_eq rfl (s4.trans_eq rfl (s5.trans_eq rfl
    (s67.trans_eq rfl s9)))))))))
  refine hall.cast rfl ?_
  simp only [feSubLeak, List.cons_append, List.nil_append]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
