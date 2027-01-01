/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsEnc

/-!
# Mode-V AArch64 Layout Indexing, Cleanliness, & Encoding Totality (`JitWpA64.ProofsEnc`)

Proves:
1. Exact length & index lookup lemmas for `lowerWpMod m`, `lowerWpEntryStub m`,
   `lowerWpFnPrologue fn`, and `lowerWpInstrAt m fnIdx cur ins`.
2. Unconditional ABI cleanliness (`opClean`), `noLitAddrInstr`, and encoding totality for ANY
   `FlatMod0` with `headerOk m = true` and `wpTotalArmInstrs m < wpMaxInstrs` (zero `ModuleOk`
   or `sfiWrap` requirement — dead/unreachable instructions clamp targets cleanly!).
3. `jitWpCompileMod_codeOk` & `jitWpCompileMod_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open Kraken.AArch64

public section

/-! ## 1. `headerOk` Function Register Extraction -/

theorem wpFnsRegsOk_get {fns : List FlatFn0} (h : fnsRegsOk fns = true) :
    ∀ {i : Nat} {fn : FlatFn0}, getFn? fns i = some fn →
      fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs := by
  induction fns with
  | nil => intro i fn hf; cases hf
  | cons f rest ih =>
    simp only [fnsRegsOk, Bool.and_eq_true, Nat.ble_eq] at h
    intro i fn hf
    cases i with
    | zero => cases hf; exact h.1
    | succ k => exact ih h.2 hf

theorem wpHeaderOk_getFn {m : FlatMod0} (hh : headerOk m = true) {i : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns i = some fn) :
    fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs :=
  wpFnsRegsOk_get (headerOk_bounds hh).2.2.choose_spec.choose_spec.2.2.2 hf

/-! ## 2. Exact Layout Length & Indexing Lemmas -/

theorem lowerWpEntryStub_length (m : FlatMod0) :
    (lowerWpEntryStub m).length = wpEntryStubLen := rfl

theorem lowerWpFnPrologue_length (fn : FlatFn0) :
    (lowerWpFnPrologue fn).length = wpFnPrologueLen := rfl

theorem lowerWpBinOp_length (ins : Instr0) :
    (lowerWpBinOp ins).length =
      if ins.op == opUmod || ins.op == opCeq || ins.op == opCult || ins.op == opCslt then 5
      else 4 := by
  unfold lowerWpBinOp
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
  | n + 17 =>
    have h7 : (n + 17 == opUmod) = false := beq_false_of_ne (by dsimp only [opUmod]; omega)
    have h14 : (n + 17 == opCeq) = false := beq_false_of_ne (by dsimp only [opCeq]; omega)
    have h15 : (n + 17 == opCult) = false := beq_false_of_ne (by dsimp only [opCult]; omega)
    have h16 : (n + 17 == opCslt) = false := beq_false_of_ne (by dsimp only [opCslt]; omega)
    simp [h7, h14, h15, h16]

theorem lowerWpInstrAt_length (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    (lowerWpInstrAt m fnIdx cur ins).length = wpInstrArmLen ins := by
  unfold lowerWpInstrAt wpInstrArmLen
  cases opKind ins.op with
  | binOp => exact lowerWpBinOp_length ins
  | _ => rfl

theorem lowerWpCodeAux_length (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0),
      (lowerWpCodeAux m fnIdx cur code).length = wpCodeArmLen code
  | _, [] => rfl
  | cur, ins :: rest => by
    simp only [lowerWpCodeAux, wpCodeArmLen, List.length_append, lowerWpInstrAt_length,
      lowerWpCodeAux_length m fnIdx _ rest]

theorem lowerWpFnAt_length (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) :
    (lowerWpFnAt m fnIdx cur fn).length = wpFnArmLen fn := by
  simp only [lowerWpFnAt, wpFnArmLen, List.length_append, lowerWpFnPrologue_length,
    lowerWpCodeAux_length]

theorem lowerWpFnsAux_length (m : FlatMod0) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      (lowerWpFnsAux m fnIdx cur fns).length = wpFnsArmLen fns
  | _, _, [] => rfl
  | fnIdx, cur, fn :: rest => by
    simp only [lowerWpFnsAux, wpFnsArmLen, List.length_append, lowerWpFnAt_length,
      lowerWpFnsAux_length m _ _ rest]

theorem lowerWpMod_length (m : FlatMod0) :
    (lowerWpMod m).length = wpTotalArmInstrs m := by
  simp only [lowerWpMod, wpTotalArmInstrs, List.length_append, lowerWpEntryStub_length,
    lowerWpFnsAux_length]

private theorem wpFnStartIdxAux_add (a b : Nat) (fns : List FlatFn0) (k : Nat) :
    wpFnStartIdxAux (a + b) fns k = a + wpFnStartIdxAux b fns k := by
  induction fns generalizing a b k with
  | nil => cases k <;> rfl
  | cons fn rest ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [wpFnStartIdxAux]
      rw [Nat.add_assoc]; exact ih a (b + wpFnArmLen fn) j

private theorem wpPcOffsetAux_add (a b : Nat) (code : List Instr0) (k : Nat) :
    wpPcOffsetAux (a + b) code k = a + wpPcOffsetAux b code k := by
  induction code generalizing a b k with
  | nil => cases k <;> rfl
  | cons ins rest ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [wpPcOffsetAux]
      rw [Nat.add_assoc]; exact ih a (b + wpInstrArmLen ins) j

theorem wpPcOffsetAux_bound : ∀ (acc : Nat) (code : List Instr0) (pc : Nat) (ins : Instr0),
    getInstr? code pc = some ins →
    acc ≤ wpPcOffsetAux acc code pc ∧
      wpPcOffsetAux acc code pc + wpInstrArmLen ins ≤ acc + wpCodeArmLen code
  | _, [], _, _, h => by cases h
  | acc, x :: rest, 0, ins, h => by
    cases h; simp only [wpPcOffsetAux, wpCodeArmLen]; exact ⟨Nat.le_refl _, by omega⟩
  | acc, x :: rest, pc + 1, ins, h => by
    have ⟨h1, h2⟩ := wpPcOffsetAux_bound (acc + wpInstrArmLen x) rest pc ins h
    simp only [wpPcOffsetAux, wpCodeArmLen]
    exact ⟨by omega, by omega⟩

theorem wpFnStartIdxAux_bound : ∀ (acc : Nat) (fns : List FlatFn0) (fnIdx : Nat) (fn : FlatFn0),
    getFn? fns fnIdx = some fn →
    acc ≤ wpFnStartIdxAux acc fns fnIdx ∧
      wpFnStartIdxAux acc fns fnIdx + wpFnArmLen fn ≤ acc + wpFnsArmLen fns
  | _, [], _, _, h => by cases h
  | acc, f :: rest, 0, fn, h => by
    cases h; simp only [wpFnStartIdxAux, wpFnsArmLen]; exact ⟨Nat.le_refl _, by omega⟩
  | acc, f :: rest, fnIdx + 1, fn, h => by
    have ⟨h1, h2⟩ := wpFnStartIdxAux_bound (acc + wpFnArmLen f) rest fnIdx fn h
    simp only [wpFnStartIdxAux, wpFnsArmLen]
    exact ⟨by omega, by omega⟩

theorem wpFnStartIdx_bound {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    wpEntryStubLen ≤ wpFnStartIdx m fnIdx ∧
      wpFnStartIdx m fnIdx + wpFnArmLen fn ≤ wpTotalArmInstrs m :=
  wpFnStartIdxAux_bound wpEntryStubLen m.fns fnIdx fn hf

theorem wpInstrStartIdx_bound {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    wpFnStartIdx m fnIdx + wpFnPrologueLen ≤ wpInstrStartIdx m fnIdx pc ∧
      wpInstrStartIdx m fnIdx pc + wpInstrArmLen ins ≤ wpTotalArmInstrs m := by
  have ⟨_, hfnHi⟩ := wpFnStartIdx_bound hf
  have ⟨h1, h2⟩ := wpPcOffsetAux_bound (wpFnStartIdx m fnIdx + wpFnPrologueLen) fn.code pc ins hi
  unfold wpInstrStartIdx; rw [hf]; dsimp only
  unfold wpFnArmLen at hfnHi
  exact ⟨h1, by omega⟩

theorem wpInstrStartIdx_lt_total {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    wpInstrStartIdx m fnIdx pc ≤ wpTotalArmInstrs m := by
  have ⟨_, h2⟩ := wpInstrStartIdx_bound hf hi
  omega

theorem wpInstrStartIdx_zero {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    wpInstrStartIdx m fnIdx 0 = wpFnStartIdx m fnIdx + wpFnPrologueLen := by
  unfold wpInstrStartIdx; rw [hf]; dsimp only; cases fn.code <;> rfl

theorem wpInstrStartIdx_succ {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    wpInstrStartIdx m fnIdx (pc + 1) = wpInstrStartIdx m fnIdx pc + wpInstrArmLen ins := by
  have haux : ∀ (acc : Nat) (code : List Instr0) (k : Nat),
      getInstr? code k = some ins →
      wpPcOffsetAux acc code (k + 1) = wpPcOffsetAux acc code k + wpInstrArmLen ins := by
    intro acc code k hk
    induction code generalizing acc k with
    | nil => cases hk
    | cons x rest ih =>
      cases k with
      | zero => cases hk; cases rest <;> rfl
      | succ j => exact ih (acc + wpInstrArmLen x) j hk
  unfold wpInstrStartIdx; rw [hf]; exact haux _ fn.code pc hi

private theorem lowerWpCodeAux_at (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0) (pc j : Nat) (ins : Instr0),
      getInstr? code pc = some ins →
      j < wpInstrArmLen ins →
      (lowerWpCodeAux m fnIdx cur code)[wpPcOffsetAux 0 code pc + j]? =
        (lowerWpInstrAt m fnIdx (wpPcOffsetAux cur code pc) ins)[j]?
  | _, [], _, _, _, h, _ => by cases h
  | cur, x :: rest, 0, j, ins, h, hj => by
    cases h
    have hlen : (lowerWpInstrAt m fnIdx cur x).length = wpInstrArmLen x :=
      lowerWpInstrAt_length m fnIdx cur x
    simp only [lowerWpCodeAux, wpPcOffsetAux, Nat.zero_add]
    exact List.getElem?_append_left (by omega)
  | cur, x :: rest, pc + 1, j, ins, h, hj => by
    have hlen : (lowerWpInstrAt m fnIdx cur x).length = wpInstrArmLen x :=
      lowerWpInstrAt_length m fnIdx cur x
    simp only [lowerWpCodeAux, wpPcOffsetAux]
    rw [show 0 + wpInstrArmLen x = wpInstrArmLen x from Nat.zero_add _,
      show wpPcOffsetAux (wpInstrArmLen x) rest pc =
        wpInstrArmLen x + wpPcOffsetAux 0 rest pc by
        simpa using wpPcOffsetAux_add (wpInstrArmLen x) 0 rest pc,
      Nat.add_assoc, List.getElem?_append_right (by omega),
      show wpInstrArmLen x + (wpPcOffsetAux 0 rest pc + j) - (lowerWpInstrAt m fnIdx cur x).length =
        wpPcOffsetAux 0 rest pc + j by omega]
    exact lowerWpCodeAux_at m fnIdx (cur + wpInstrArmLen x) rest pc j ins h hj

private theorem lowerWpFnsAux_getFn (m : FlatMod0) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0) (k off : Nat) (fn : FlatFn0),
      getFn? fns k = some fn →
      off < wpFnArmLen fn →
      (lowerWpFnsAux m fnIdx cur fns)[wpFnStartIdxAux 0 fns k + off]? =
        (lowerWpFnAt m (fnIdx + k) (wpFnStartIdxAux cur fns k) fn)[off]?
  | _, _, [], _, _, _, h, _ => by cases h
  | fnIdx, cur, f :: rest, 0, off, fn, h, hoff => by
    cases h
    have hlen : (lowerWpFnAt m fnIdx cur f).length = wpFnArmLen f :=
      lowerWpFnAt_length m fnIdx cur f
    simp only [lowerWpFnsAux, wpFnStartIdxAux, Nat.zero_add, Nat.add_zero]
    exact List.getElem?_append_left (by omega)
  | fnIdx, cur, f :: rest, k + 1, off, fn, h, hoff => by
    have hlen : (lowerWpFnAt m fnIdx cur f).length = wpFnArmLen f :=
      lowerWpFnAt_length m fnIdx cur f
    simp only [lowerWpFnsAux, wpFnStartIdxAux]
    rw [show 0 + wpFnArmLen f = wpFnArmLen f from Nat.zero_add _,
      show wpFnStartIdxAux (wpFnArmLen f) rest k =
        wpFnArmLen f + wpFnStartIdxAux 0 rest k by
        simpa using wpFnStartIdxAux_add (wpFnArmLen f) 0 rest k,
      Nat.add_assoc, List.getElem?_append_right (by omega),
      show wpFnArmLen f + (wpFnStartIdxAux 0 rest k + off) - (lowerWpFnAt m fnIdx cur f).length =
        wpFnStartIdxAux 0 rest k + off by omega,
      show fnIdx + (k + 1) = (fnIdx + 1) + k by omega]
    exact lowerWpFnsAux_getFn m (fnIdx + 1) (cur + wpFnArmLen f) rest k off fn h hoff

theorem lowerWpMod_at_entryStub (m : FlatMod0) {k : Nat} (hk : k < wpEntryStubLen) :
    (lowerWpMod m)[k]? = (lowerWpEntryStub m)[k]? := by
  unfold lowerWpMod
  exact List.getElem?_append_left (by rw [lowerWpEntryStub_length]; exact hk)

theorem lowerWpMod_at_fnPrologue {m : FlatMod0} {fnIdx j : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) (hj : j < wpFnPrologueLen) :
    (lowerWpMod m)[wpFnStartIdx m fnIdx + j]? = (lowerWpFnPrologue fn)[j]? := by
  unfold lowerWpMod wpFnStartIdx
  have hfnStart : wpFnStartIdxAux wpEntryStubLen m.fns fnIdx =
      wpEntryStubLen + wpFnStartIdxAux 0 m.fns fnIdx := by
    simpa using wpFnStartIdxAux_add wpEntryStubLen 0 m.fns fnIdx
  rw [hfnStart, Nat.add_assoc,
    List.getElem?_append_right (by rw [lowerWpEntryStub_length]; omega),
    lowerWpEntryStub_length, Nat.add_sub_cancel_left]
  have h1 := lowerWpFnsAux_getFn m 0 wpEntryStubLen m.fns fnIdx j fn hf
    (by unfold wpFnArmLen; omega)
  rw [h1]
  unfold lowerWpFnAt
  exact List.getElem?_append_left (by rw [lowerWpFnPrologue_length]; exact hj)

theorem lowerWpMod_at_instr {m : FlatMod0} {fnIdx pc j : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins)
    (hj : j < wpInstrArmLen ins) :
    (lowerWpMod m)[wpInstrStartIdx m fnIdx pc + j]? =
      (lowerWpInstrAt m fnIdx (wpInstrStartIdx m fnIdx pc) ins)[j]? := by
  have hfnStart : wpFnStartIdx m fnIdx = wpEntryStubLen + wpFnStartIdxAux 0 m.fns fnIdx := by
    unfold wpFnStartIdx; simpa using wpFnStartIdxAux_add wpEntryStubLen 0 m.fns fnIdx
  have hpcStart : wpInstrStartIdx m fnIdx pc =
      wpFnStartIdx m fnIdx + (wpFnPrologueLen + wpPcOffsetAux 0 fn.code pc) := by
    unfold wpInstrStartIdx; rw [hf]; dsimp only
    rw [show wpPcOffsetAux (wpFnStartIdx m fnIdx + wpFnPrologueLen) fn.code pc =
        (wpFnStartIdx m fnIdx + wpFnPrologueLen) + wpPcOffsetAux 0 fn.code pc by
      simpa using wpPcOffsetAux_add (wpFnStartIdx m fnIdx + wpFnPrologueLen) 0 fn.code pc,
      Nat.add_assoc]
  have hpcBd := wpPcOffsetAux_bound 0 fn.code pc ins hi
  unfold lowerWpMod
  rw [hpcStart, hfnStart, Nat.add_assoc, Nat.add_assoc,
    List.getElem?_append_right (by rw [lowerWpEntryStub_length]; omega),
    lowerWpEntryStub_length, Nat.add_sub_cancel_left]
  have h1 := lowerWpFnsAux_getFn m 0 wpEntryStubLen m.fns fnIdx
    (wpFnPrologueLen + wpPcOffsetAux 0 fn.code pc + j) fn hf
    (by unfold wpFnArmLen; omega)
  rw [h1]
  unfold lowerWpFnAt
  rw [Nat.zero_add,
    List.getElem?_append_right (by rw [lowerWpFnPrologue_length]; omega),
    lowerWpFnPrologue_length,
    show wpFnPrologueLen + wpPcOffsetAux 0 fn.code pc + j - wpFnPrologueLen =
      wpPcOffsetAux 0 fn.code pc + j by omega]
  have h2 := lowerWpCodeAux_at m fnIdx (wpFnStartIdx m fnIdx + wpFnPrologueLen)
    fn.code pc j ins hi hj
  rw [show wpFnStartIdxAux wpEntryStubLen m.fns fnIdx = wpFnStartIdx m fnIdx from rfl]
  rw [h2]
  have hcurEq : wpPcOffsetAux (wpFnStartIdx m fnIdx + wpFnPrologueLen) fn.code pc =
      wpFnStartIdx m fnIdx + (wpFnPrologueLen + wpPcOffsetAux 0 fn.code pc) := by
    rw [show wpPcOffsetAux (wpFnStartIdx m fnIdx + wpFnPrologueLen) fn.code pc =
        (wpFnStartIdx m fnIdx + wpFnPrologueLen) + wpPcOffsetAux 0 fn.code pc by
      simpa using wpPcOffsetAux_add (wpFnStartIdx m fnIdx + wpFnPrologueLen) 0 fn.code pc,
      Nat.add_assoc]
  rw [hcurEq, ← hfnStart]

/-! ## 3. Cleanliness, Encoding Totality, `jitWpCompileMod_codeOk`, & `jitWpCompileMod_ok` -/

private def instrOk (ins : Instr) : Prop :=
  noLitAddrInstr ins = true ∧
  opClean ins.operation = true ∧
  (∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBZ rt bit tgt⟩) ∧
  (∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBNZ rt bit tgt⟩)

private theorem instrOk_of_ne_tbz {ins : Instr}
    (h1 : noLitAddrInstr ins = true) (h2 : opClean ins.operation = true)
    (h3 : ∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBZ rt bit tgt⟩)
    (h4 : ∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBNZ rt bit tgt⟩) : instrOk ins :=
  ⟨h1, h2, h3, h4⟩

private theorem lowerWpEntryStub_clean (m : FlatMod0) :
    ∀ x ∈ lowerWpEntryStub m, instrOk x := by
  intro x hx
  simp only [lowerWpEntryStub, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)

private theorem lowerWpFnPrologue_clean (fn : FlatFn0) :
    ∀ x ∈ lowerWpFnPrologue fn, instrOk x := by
  intro x hx
  simp only [lowerWpFnPrologue, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)

private theorem lowerWpBinOp_clean (ins : Instr0) :
    ∀ x ∈ lowerWpBinOp ins, instrOk x := by
  intro x hx
  unfold lowerWpBinOp at hx; dsimp only at hx
  split at hx
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals
      exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)

private theorem lowerWpInstrAt_clean (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    ∀ x ∈ lowerWpInstrAt m fnIdx cur ins, instrOk x := by
  intro x hx
  unfold lowerWpInstrAt at hx
  cases hk : opKind ins.op with
  | binOp => rw [hk] at hx; exact lowerWpBinOp_clean ins x hx
  | load =>
    rw [hk] at hx; dsimp only at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)
    · split at hx <;> (
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h))
  | store =>
    rw [hk] at hx; dsimp only at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)
    · split at hx <;> (
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h))
  | checkMem | checkDepth | trap | bad => rw [hk] at hx; cases hx
  | constLo | constHi | mov | jmp | jnz | call | ret =>
    rw [hk] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      exact instrOk_of_ne_tbz rfl rfl (by intro _ _ _ h; cases h) (by intro _ _ _ h; cases h)

private theorem lowerWpMod_clean (m : FlatMod0) :
    ∀ x ∈ lowerWpMod m, instrOk x := by
  have hcode : ∀ (fnIdx cur : Nat) (code : List Instr0),
      ∀ x ∈ lowerWpCodeAux m fnIdx cur code, instrOk x := by
    intro fnIdx cur code
    induction code generalizing cur with
    | nil => intro _ hx; cases hx
    | cons ins rest ih =>
      intro x hx
      simp only [lowerWpCodeAux, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact lowerWpInstrAt_clean m fnIdx cur ins x h1
      · exact ih _ x h2
  have hfns : ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      ∀ x ∈ lowerWpFnsAux m fnIdx cur fns, instrOk x := by
    intro fnIdx cur fns
    induction fns generalizing fnIdx cur with
    | nil => intro _ hx; cases hx
    | cons fn rest ih =>
      intro x hx
      simp only [lowerWpFnsAux, lowerWpFnAt, List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact lowerWpFnPrologue_clean fn x h1
      · exact hcode fnIdx _ fn.code x h2
      · exact ih _ _ x h3
  intro x hx
  simp only [lowerWpMod, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact lowerWpEntryStub_clean m x h1
  · exact hfns 0 wpEntryStubLen m.fns x h2

private theorem encodeJitInstrsAux_props :
    ∀ (ins : List Instr) (buf out : ByteArray),
      encodeJitInstrsAux ins buf = .ok out →
      out.size = buf.size + 4 * ins.length ∧
      (∀ off, off + 4 ≤ buf.size → readU32LE out off = readU32LE buf off) ∧
      (∀ (k : Nat) (hk : k < ins.length),
        ∃ w32, encodeJitInstr ins[k] = .ok w32 ∧ readU32LE out (buf.size + 4 * k) = w32)
  | [], buf, out, h => by
    injection h with h; subst h
    exact ⟨by simp, fun _ _ => rfl, fun _ hk => nomatch hk⟩
  | x :: rest, buf, out, h => by
    change Except.bind (encodeJitInstr x) _ = .ok out at h
    cases hx : encodeJitInstr x with
    | error _ => rw [hx] at h; cases h
    | ok w =>
      rw [hx] at h; dsimp only [Except.bind] at h
      obtain ⟨hsz, hpre, hrest⟩ := encodeJitInstrsAux_props rest (pushU32LE buf w) out h
      refine ⟨by rw [hsz, size_pushU32LE, List.length_cons]; omega, ?_, ?_⟩
      · intro off hoff
        rw [hpre off (by rw [size_pushU32LE]; omega), readU32LE_pushU32LE_lt buf w hoff]
      · intro k hk
        cases k with
        | zero =>
          refine ⟨w, hx, ?_⟩
          rw [Nat.mul_zero, Nat.add_zero,
            hpre buf.size (by rw [size_pushU32LE]; exact Nat.le_refl _),
            readU32LE_pushU32LE_eq]
        | succ k' =>
          have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
          obtain ⟨w', hw', hread'⟩ := hrest k' hk'
          refine ⟨w', hw', ?_⟩
          rw [show buf.size + 4 * (k' + 1) = (pushU32LE buf w).size + 4 * k' by
            rw [size_pushU32LE]; omega]
          exact hread'

theorem jitWpCompileMod_codeOk {m : FlatMod0} {img : CodeImage}
    (h : jitWpCompileMod m = .ok img) :
    headerOk m = true ∧ WpCodeOk m img := by
  unfold jitWpCompileMod at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    cases he : encodeJitInstrs (lowerWpMod m) with
    | error _ => rw [he] at h; cases h
    | ok bytes =>
      rw [he] at h; dsimp only [bind, Except.bind] at h; cases h
      obtain ⟨hsz, _, hall⟩ := encodeJitInstrsAux_props (lowerWpMod m) ByteArray.empty bytes he
      refine ⟨hcond.1, rfl, rfl, by simpa using hsz, by rw [lowerWpMod_length]; exact hcond.2, ?_⟩
      intro k hk
      obtain ⟨w32, hw, hr⟩ := hall k hk
      obtain ⟨h1, h2, h3, h4⟩ := lowerWpMod_clean m _ (List.getElem_mem hk)
      exact ⟨w32, hw, by simpa using hr, h1, h2, h3, h4⟩
  · cases h

private theorem enc_sel {ins : Instr}
    (h : (selectEncoding noLabelResolver noPoolResolver ins none).isOk = true) :
    (encodeJitInstr ins).isOk = true := by
  unfold encodeJitInstr encodeInstr
  cases hs : selectEncoding noLabelResolver noPoolResolver ins none with
  | error _ => rw [hs] at h; cases h
  | ok _ => rfl

private theorem int64_nat_toInt {n : Nat} (h : n < 2 ^ 63) : (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem int64_int_toInt {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    (Int64.ofInt z).toInt = z := by
  change (Int64.ofInt z).toBitVec.toInt = z
  rw [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem enc_movz (rd : XReg) {n : Nat} (hn : n < 65536) (sh : MovShift .W64) :
    (encodeJitInstr (iMovz rd n sh)).isOk = true := by
  apply enc_sel
  unfold iMovz selectEncoding resolveUImm evalConstInt emitRow; dsimp only
  rw [int64_nat_toInt (by omega)]
  have hc : ((n : Int) < 0 || (n : Int) >= Int.ofNat 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem enc_movk (rd : XReg) {n : Nat} (hn : n < 65536) (sh : MovShift .W64) :
    (encodeJitInstr (iMovk rd n sh)).isOk = true := by
  apply enc_sel
  unfold iMovk selectEncoding resolveUImm evalConstInt emitRow; dsimp only
  rw [int64_nat_toInt (by omega)]
  have hc : ((n : Int) < 0 || (n : Int) >= Int.ofNat 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem enc_addImm (rd rn : XRegOrSp) {n : Nat} (hn : n < 4096) :
    (encodeJitInstr (iAddImm rd rn n)).isOk = true := by
  apply enc_sel
  unfold iAddImm imm12 selectEncoding selectAddSubE resolveAddSubImm12 resolveUImm
    evalConstInt emitRow; dsimp only
  rw [int64_nat_toInt (by omega)]
  have hc : ((n : Int) < 0 || (n : Int) >= Int.ofNat 4096) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem enc_ldr64_slot (rt : XReg) (r : Nat) :
    (encodeJitInstr (iLdr64 rt (.reg .X22) (slotOff r))).isOk = true := by
  apply enc_sel
  unfold iLdr64 addrOff selectEncoding selectMemScalar evalConstInt emitRow; dsimp only
  have hr : r % 256 < 256 := Nat.mod_lt _ (by decide)
  have hs : slotOff r = 8 * (r % 256) := rfl
  rw [hs, int64_nat_toInt (by omega)]
  have hc : ((8 * (r % 256) : Int) < 0 || (8 * (r % 256) : Int) > Int.ofNat (4095 * 8) ||
      (8 * (r % 256) : Int) % Int.ofNat 8 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq,
      Int.ofNat_eq_natCast]; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hcast : ((8 * (r % 256) : Nat) : Int) = 8 * (r % 256 : Int) := by omega
  rw [hcast]
  simp only [RegWidth.bytes, MemWidth.bytes, bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem enc_str64_slot (rt : XRegOrXzr) (r : Nat) :
    (encodeJitInstr (iStr64 rt (.reg .X22) (slotOff r))).isOk = true := by
  apply enc_sel
  unfold iStr64 addrOff selectEncoding selectMemScalar evalConstInt emitRow; dsimp only
  have hr : r % 256 < 256 := Nat.mod_lt _ (by decide)
  have hs : slotOff r = 8 * (r % 256) := rfl
  rw [hs, int64_nat_toInt (by omega)]
  have hc : ((8 * (r % 256) : Int) < 0 || (8 * (r % 256) : Int) > Int.ofNat (4095 * 8) ||
      (8 * (r % 256) : Int) % Int.ofNat 8 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq,
      Int.ofNat_eq_natCast]; exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hcast : ((8 * (r % 256) : Nat) : Int) = 8 * (r % 256 : Int) := by omega
  rw [hcast]
  simp only [RegWidth.bytes, MemWidth.bytes, bind, Except.bind, hc, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem mem_enc_4 {a b c d x : Instr}
    (ha : (encodeJitInstr a).isOk = true) (hb : (encodeJitInstr b).isOk = true)
    (hc : (selectEncoding noLabelResolver noPoolResolver c none).isOk = true)
    (hd : (encodeJitInstr d).isOk = true) (hx : x ∈ [a, b, c, d]) :
    (encodeJitInstr x).isOk = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact enc_sel hc
  · exact hd

private theorem mem_enc_5 {a b c d e x : Instr}
    (ha : (encodeJitInstr a).isOk = true) (hb : (encodeJitInstr b).isOk = true)
    (hc : (selectEncoding noLabelResolver noPoolResolver c none).isOk = true)
    (hd : (selectEncoding noLabelResolver noPoolResolver d none).isOk = true)
    (he : (encodeJitInstr e).isOk = true) (hx : x ∈ [a, b, c, d, e]) :
    (encodeJitInstr x).isOk = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact enc_sel hc
  · exact enc_sel hd
  · exact he

private theorem enc_b_delta {fromIdx toIdx : Nat}
    (hf : fromIdx < wpMaxInstrs) (ht : toIdx < wpMaxInstrs) :
    (encodeJitInstr (iB (relDelta fromIdx toIdx))).isOk = true := by
  apply enc_sel
  unfold iB relDelta selectEncoding resolveTarget checkWordOffset checkSignedBits emitRow
  dsimp only
  dsimp only [wpMaxInstrs, jitMaxInstrs] at hf ht
  rw [int64_int_toInt (by omega) (by omega)]
  have hmod : (4 * ((toIdx : Int) - (fromIdx : Int)) % 4 != 0) = false := by
    rw [bne_eq_false_iff_eq]; omega
  have hdiv : 4 * ((toIdx : Int) - (fromIdx : Int)) / 4 =
      (toIdx : Int) - (fromIdx : Int) := by omega
  have hrng : ((toIdx : Int) - (fromIdx : Int) < -(Int.ofNat (1 <<< (26 - 1))) ||
      (toIdx : Int) - (fromIdx : Int) > Int.ofNat ((1 <<< (26 - 1)) - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    have hpow : (1 <<< (26 - 1) : Nat) = 2 ^ 25 := by decide
    rw [hpow]; omega
  simp only [bind, Except.bind, hmod, hdiv, hrng, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem enc_bl_delta {fromIdx toIdx : Nat}
    (hf : fromIdx < wpMaxInstrs) (ht : toIdx < wpMaxInstrs) :
    (encodeJitInstr (iBl (relDelta fromIdx toIdx))).isOk = true := by
  apply enc_sel
  unfold iBl relDelta selectEncoding resolveTarget checkWordOffset checkSignedBits emitRow
  dsimp only
  dsimp only [wpMaxInstrs, jitMaxInstrs] at hf ht
  rw [int64_int_toInt (by omega) (by omega)]
  have hmod : (4 * ((toIdx : Int) - (fromIdx : Int)) % 4 != 0) = false := by
    rw [bne_eq_false_iff_eq]; omega
  have hdiv : 4 * ((toIdx : Int) - (fromIdx : Int)) / 4 =
      (toIdx : Int) - (fromIdx : Int) := by omega
  have hrng : ((toIdx : Int) - (fromIdx : Int) < -(Int.ofNat (1 <<< (26 - 1))) ||
      (toIdx : Int) - (fromIdx : Int) > Int.ofNat ((1 <<< (26 - 1)) - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    have hpow : (1 <<< (26 - 1) : Nat) = 2 ^ 25 := by decide
    rw [hpow]; omega
  simp only [bind, Except.bind, hmod, hdiv, hrng, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem wpJmpTarget_lt {m : FlatMod0} (htot : wpTotalArmInstrs m < wpMaxInstrs)
    {fnIdx cur tgtPc : Nat} (hcur : cur < wpMaxInstrs) :
    wpJmpTarget m fnIdx cur tgtPc < wpMaxInstrs := by
  unfold wpJmpTarget
  cases hfn : getFn? m.fns fnIdx with
  | none => exact hcur
  | some fn =>
    dsimp only
    split
    · rename_i hlt
      obtain ⟨tIns, htIns⟩ := getInstr?_lt_some hlt
      have := wpInstrStartIdx_lt_total hfn htIns
      omega
    · exact hcur

private theorem wpCallTarget_lt {m : FlatMod0} (htot : wpTotalArmInstrs m < wpMaxInstrs)
    {cur tgtFn : Nat} (hcur : cur < wpMaxInstrs) :
    wpCallTarget m cur tgtFn < wpMaxInstrs := by
  unfold wpCallTarget
  split
  · rename_i hlt
    have hget : ∃ fn, getFn? m.fns tgtFn = some fn := by
      have aux : ∀ (fns : List FlatFn0) (k : Nat),
          k < fns.length → ∃ fn, getFn? fns k = some fn := by
        intro fns; induction fns with
        | nil => intro k hk; simp at hk
        | cons f rest ih =>
          intro k hk
          cases k with
          | zero => exact ⟨f, rfl⟩
          | succ j => exact ih j (by simpa using hk)
      exact aux m.fns tgtFn hlt
    obtain ⟨fn, hfn⟩ := hget
    have := (wpFnStartIdx_bound hfn).2
    omega
  · exact hcur

private theorem lowerWpInstrAt_enc_ok {m : FlatMod0} (htot : wpTotalArmInstrs m < wpMaxInstrs)
    {fnIdx cur : Nat} {ins : Instr0}
    (hcur : cur + wpInstrArmLen ins ≤ wpTotalArmInstrs m) :
    ∀ x ∈ lowerWpInstrAt m fnIdx cur ins, (encodeJitInstr x).isOk = true := by
  intro x hx
  unfold lowerWpInstrAt at hx; unfold wpInstrArmLen at hcur
  cases hk : opKind ins.op with
  | constLo =>
    rw [hk] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact enc_movz _ (Nat.mod_lt _ (by decide)) _
    · exact enc_movk _ (Nat.mod_lt _ (by decide)) _
    · exact enc_str64_slot _ _
  | constHi =>
    rw [hk] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact enc_ldr64_slot _ _
    · exact enc_movk _ (Nat.mod_lt _ (by decide)) _
    · exact enc_movk _ (Nat.mod_lt _ (by decide)) _
    · exact enc_str64_slot _ _
  | mov =>
    rw [hk] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact enc_ldr64_slot _ _
    · exact enc_str64_slot _ _
  | binOp =>
    rw [hk] at hx; unfold lowerWpBinOp at hx; dsimp only at hx
    have h1 := enc_ldr64_slot .X9 ins.src1
    have h2 := enc_ldr64_slot .X10 ins.src2
    have h3 := enc_str64_slot (.reg .X9) ins.dst
    split at hx
    all_goals first | exact mem_enc_4 h1 h2 rfl h3 hx | exact mem_enc_5 h1 h2 rfl rfl h3 hx
  | load =>
    rw [hk] at hx; dsimp only at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        first | exact enc_ldr64_slot _ _ | exact enc_str64_slot _ _ | exact enc_sel rfl
    · split at hx <;> (
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first | exact enc_ldr64_slot _ _ | exact enc_str64_slot _ _ | exact enc_sel rfl)
  | store =>
    rw [hk] at hx; dsimp only at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        first | exact enc_ldr64_slot _ _ | exact enc_sel rfl
    · split at hx <;> (
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          first | exact enc_ldr64_slot _ _ | exact enc_sel rfl)
  | jmp =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx
    exact enc_b_delta (by omega) (wpJmpTarget_lt htot (by omega))
  | jnz =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact enc_ldr64_slot _ _
    · exact enc_sel rfl
    · exact enc_b_delta (by omega) (wpJmpTarget_lt htot (by omega))
  | call =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact enc_sel rfl
      | exact enc_addImm _ _ (by
          unfold slotOff; have := Nat.mod_lt ins.src1 (by decide : 0 < 256); omega)
      | exact enc_movz _ (by have := Nat.mod_lt ins.src2 (by decide : 0 < 256); omega) _
      | exact enc_bl_delta (by omega) (wpCallTarget_lt htot (by omega))
      | exact enc_str64_slot _ _
  | ret =>
    rw [hk] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact enc_ldr64_slot _ _
    · exact enc_sel rfl
    · exact enc_sel rfl
  | checkMem | checkDepth | trap | bad => rw [hk] at hx; cases hx

private theorem encodeJitInstrsAux_ok_forall :
    ∀ (ins : List Instr) (buf : ByteArray),
      (∀ x ∈ ins, (encodeJitInstr x).isOk = true) →
      (encodeJitInstrsAux ins buf).isOk = true
  | [], _, _ => rfl
  | x :: rest, buf, hall => by
    have hx := hall x List.mem_cons_self
    cases he : encodeJitInstr x with
    | error _ => rw [he] at hx; cases hx
    | ok w =>
      unfold encodeJitInstrsAux; rw [he]; dsimp only [bind, Except.bind]
      exact encodeJitInstrsAux_ok_forall rest _ (fun y hy => hall y (List.mem_cons_of_mem _ hy))

/-- **Mode-V AArch64 Compilation Totality:** ANY `FlatMod0` with `headerOk m = true` and
`wpTotalArmInstrs m < wpMaxInstrs` compiles cleanly into a `WpCodeOk` AArch64 `CodeImage`
(zero `sfiWrap`, zero `ModuleOk` requirement!). -/
theorem jitWpCompileMod_ok {m : FlatMod0} (hh : headerOk m = true)
    (hsize : wpTotalArmInstrs m < wpMaxInstrs) :
    ∃ img, jitWpCompileMod m = .ok img ∧ WpCodeOk m img := by
  have hstub : ∀ x ∈ lowerWpEntryStub m, (encodeJitInstr x).isOk = true := by
    intro x hx
    simp only [lowerWpEntryStub, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact enc_sel rfl
      | exact enc_movz _ (Nat.mod_lt _ (by decide)) _
      | exact enc_movk _ (Nat.mod_lt _ (by decide)) _
  have hpro : ∀ fn : FlatFn0, ∀ x ∈ lowerWpFnPrologue fn, (encodeJitInstr x).isOk = true := by
    intro fn x hx
    simp only [lowerWpFnPrologue, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact enc_sel rfl
      | exact enc_addImm _ _ (by
          unfold slotOff; have := Nat.mod_lt fn.numArgs (by decide : 0 < 256); omega)
      | exact enc_movz _ (Nat.mod_lt _ (by decide)) _
  have hcode : ∀ (fnIdx cur : Nat) (code : List Instr0),
      cur + wpCodeArmLen code ≤ wpTotalArmInstrs m →
      ∀ x ∈ lowerWpCodeAux m fnIdx cur code, (encodeJitInstr x).isOk = true := by
    intro fnIdx cur code
    induction code generalizing cur with
    | nil => intro _ _ hx; cases hx
    | cons ins rest ih =>
      intro hbd x hx
      simp only [wpCodeArmLen] at hbd
      simp only [lowerWpCodeAux, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact lowerWpInstrAt_enc_ok hsize (by omega) x h1
      · exact ih _ (by omega) x h2
  have hfns : ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      cur + wpFnsArmLen fns ≤ wpTotalArmInstrs m →
      ∀ x ∈ lowerWpFnsAux m fnIdx cur fns, (encodeJitInstr x).isOk = true := by
    intro fnIdx cur fns
    induction fns generalizing fnIdx cur with
    | nil => intro _ _ hx; cases hx
    | cons fn rest ih =>
      intro hbd x hx
      simp only [wpFnsArmLen, wpFnArmLen] at hbd
      simp only [lowerWpFnsAux, lowerWpFnAt, List.mem_append] at hx
      rcases hx with (h1 | h2) | h3
      · exact hpro fn x h1
      · exact hcode fnIdx _ fn.code (by omega) x h2
      · exact ih _ _ (by unfold wpFnArmLen; omega) x h3
  have hall : ∀ x ∈ lowerWpMod m, (encodeJitInstr x).isOk = true := by
    intro x hx
    simp only [lowerWpMod, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact hstub x h1
    · exact hfns 0 wpEntryStubLen m.fns (by unfold wpTotalArmInstrs; exact Nat.le_refl _) x h2
  have hok := encodeJitInstrsAux_ok_forall (lowerWpMod m) ByteArray.empty hall
  cases he : encodeJitInstrs (lowerWpMod m) with
  | error _ => unfold encodeJitInstrs at he; rw [he] at hok; cases hok
  | ok bytes =>
    let img : CodeImage := { arch := .aarch64, text := bytes, entries := [(jitWpEntrySym, 0)] }
    have hcomp : jitWpCompileMod m = .ok img := by
      unfold jitWpCompileMod
      simp only [hh, hsize, decide_true, Bool.and_self, ↓reduceIte, he, bind, Except.bind, img]
    exact ⟨img, hcomp, (jitWpCompileMod_codeOk hcomp).2⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
