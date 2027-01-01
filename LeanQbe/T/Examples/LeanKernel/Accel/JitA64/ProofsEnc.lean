/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.Proofs

/-!
# Layout Indexing, Encoding Totality, & `JitCodeOk` Proofs (`JitA64.ProofsEnc`)

Proves:
1. `ModuleOk` structural extraction helpers (`jitModuleOk_getFn`, `jitFnOk_at`, etc.).
2. Exact length & index lookup lemmas for `lowerMod m`: entry stub (`0..41`), function prologues
   (`fnStartIdx m fnIdx .. +8`), and lowered instructions (`instrStartIdx m fnIdx pc .. +len`).
3. ABI cleanliness (`opClean`), `noLitAddrInstr`, and direct `Arm64/AsmV2` encoding totality:
   - `jitCompileMod_codeOk`: `jitCompileMod p = .ok img → JitCodeOk (sfiWrap p) img`
   - `jitCompileMod_ok`:
     `totalArmInstrs (sfiWrap p) < jitMaxInstrs → ∃ img, jitCompileMod p = .ok img`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.LeanKernel.Accel
open Kraken.AArch64

public section

/-! ## 1. `ModuleOk` Extraction Helpers -/

private theorem fnsRegsOk_get {fns : List FlatFn0} (h : fnsRegsOk fns = true) :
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

private theorem fnsOkBool_get {allFns fns : List FlatFn0} (h : fnsOkBool allFns fns = true) :
    ∀ {i : Nat} {fn : FlatFn0}, getFn? fns i = some fn → fnOkBool allFns fn = true := by
  induction fns with
  | nil => intro i fn hf; cases hf
  | cons f rest ih =>
    simp only [fnsOkBool, Bool.and_eq_true] at h
    intro i fn hf
    cases i with
    | zero => cases hf; exact h.1
    | succ k => exact ih h.2 hf

private theorem codeOkAux_get {fns : List FlatFn0} {fn : FlatFn0} :
    ∀ (off : Nat) (suf : List Instr0),
      codeOkAux fns fn off suf = true →
      ∀ {k : Nat} {ins : Instr0}, getInstr? suf k = some ins →
        instrValidRaw fns fn ins = true ∧
        guardAtOk fn.code (off + k) ins = true ∧
        jumpTargetOk fn.code ins = true := by
  intro off suf hok
  induction suf generalizing off with
  | nil => intro k ins hi; cases hi
  | cons x rest ih =>
    simp only [codeOkAux, Bool.and_eq_true] at hok
    intro k ins hi
    cases k with
    | zero =>
      cases hi
      simpa using ⟨hok.1.1.1, hok.1.1.2, hok.1.2⟩
    | succ j =>
      have := ih (off + 1) hok.2 hi
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem jitModuleOk_header {m : FlatMod0} (hm : ModuleOk m) :
    m.outLen ≤ maxBufLen ∧ m.maxDepth ≤ maxAllowedDepth ∧
    ∃ fn0 rest, m.fns = fn0 :: rest ∧ fn0.numArgs = abiNumArgs ∧
      abiNumArgs ≤ fn0.numRegs := by
  unfold ModuleOk moduleOkBool at hm
  simp only [Bool.and_eq_true] at hm
  have hhdr := hm.1
  cases hfs : m.fns with
  | nil => simp [headerOk, hfs] at hhdr
  | cons fn0 rest =>
    simp only [headerOk, hfs, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hhdr
    exact ⟨hhdr.1.1.1.1, hhdr.1.1.1.2, fn0, rest, rfl, hhdr.1.1.2, hhdr.1.2⟩

theorem jitModuleOk_getFn {m : FlatMod0} (hm : ModuleOk m) {i : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns i = some fn) :
    fnOkBool m.fns fn = true ∧ fn.numArgs ≤ fn.numRegs ∧ fn.numRegs ≤ maxRegs := by
  unfold ModuleOk moduleOkBool at hm
  simp only [Bool.and_eq_true] at hm
  have hfnOk := fnsOkBool_get hm.2 hf
  have hhdr := hm.1
  cases hfs : m.fns with
  | nil => simp [headerOk, hfs] at hhdr
  | cons fn0 rest =>
    simp only [headerOk, hfs, Bool.and_eq_true] at hhdr
    rw [hfs] at hfnOk hf
    exact ⟨hfnOk, fnsRegsOk_get hhdr.2 hf⟩

theorem jitFnOk_at {fns : List FlatFn0} {fn : FlatFn0} (hfn : fnOkBool fns fn = true)
    {pc : Nat} {ins : Instr0} (hi : getInstr? fn.code pc = some ins) :
    instrValidRaw fns fn ins = true ∧
    guardAtOk fn.code pc ins = true ∧
    jumpTargetOk fn.code ins = true := by
  unfold fnOkBool at hfn
  simp only [Bool.and_eq_true] at hfn
  simpa using codeOkAux_get 0 fn.code hfn.2 hi

theorem getInstr?_lt_some {code : List Instr0} {pc : Nat} (hlt : pc < code.length) :
    ∃ ins, getInstr? code pc = some ins := by
  induction code generalizing pc with
  | nil => simp at hlt
  | cons x rest ih =>
    cases pc with
    | zero => exact ⟨x, rfl⟩
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hlt)

theorem getInstr?_some_lt {code : List Instr0} {pc : Nat} {ins : Instr0}
    (h : getInstr? code pc = some ins) : pc < code.length := by
  induction code generalizing pc with
  | nil => cases h
  | cons _ rest ih =>
    cases pc with
    | zero => simp
    | succ k => exact Nat.succ_lt_succ (ih h)

/-! ## 2. Exact Layout Length & Indexing Lemmas -/

theorem lowerEntryStub_length (m : FlatMod0) :
    (lowerEntryStub m).length = jitEntryStubLen := rfl

theorem lowerFnPrologue_length (fn : FlatFn0) :
    (lowerFnPrologue fn).length = jitFnPrologueLen := rfl

theorem lowerBinOp_length (ins : Instr0) :
    (lowerBinOp ins).length =
      if ins.op == opUmod || ins.op == opCeq || ins.op == opCult || ins.op == opCslt then 5
      else 4 := by
  unfold lowerBinOp
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 => rfl
  | n + 17 =>
    have h7 : (n + 17 == opUmod) = false := beq_false_of_ne (by dsimp only [opUmod]; omega)
    have h14 : (n + 17 == opCeq) = false := beq_false_of_ne (by dsimp only [opCeq]; omega)
    have h15 : (n + 17 == opCult) = false := beq_false_of_ne (by dsimp only [opCult]; omega)
    have h16 : (n + 17 == opCslt) = false := beq_false_of_ne (by dsimp only [opCslt]; omega)
    simp only [h7, h14, h15, h16, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem lowerFuelPrefix_length (cur : Nat) :
    (lowerFuelPrefix cur).length = jitFuelPrefixLen := rfl

theorem lowerInstrBodyAt_length (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    (lowerInstrBodyAt m fnIdx cur ins).length = instrBodyArmLen ins := by
  unfold lowerInstrBodyAt instrBodyArmLen
  cases opKind ins.op with
  | binOp => exact lowerBinOp_length ins
  | constLo | constHi | mov | load | store | jmp | jnz | call | ret
  | checkMem | checkDepth | trap | bad => rfl

theorem lowerInstrAt_length (m : FlatMod0) (fnIdx cur : Nat) (ins : Instr0) :
    (lowerInstrAt m fnIdx cur ins).length = instrArmLen ins := by
  unfold lowerInstrAt instrArmLen
  rw [List.length_append, lowerFuelPrefix_length, lowerInstrBodyAt_length]

theorem lowerCodeAux_length (m : FlatMod0) (fnIdx cur : Nat) (code : List Instr0) :
    (lowerCodeAux m fnIdx cur code).length = codeArmLen code := by
  induction code generalizing cur with
  | nil => rfl
  | cons ins rest ih =>
    simp only [lowerCodeAux, codeArmLen, List.length_append, lowerInstrAt_length, ih]

theorem lowerFnAt_length (m : FlatMod0) (fnIdx cur : Nat) (fn : FlatFn0) :
    (lowerFnAt m fnIdx cur fn).length = fnArmLen fn := by
  simp only [lowerFnAt, fnArmLen, List.length_append, lowerFnPrologue_length, lowerCodeAux_length]

theorem lowerFnsAux_length (m : FlatMod0) (fnIdx cur : Nat) (fns : List FlatFn0) :
    (lowerFnsAux m fnIdx cur fns).length = fnsArmLen fns := by
  induction fns generalizing fnIdx cur with
  | nil => rfl
  | cons fn rest ih =>
    simp only [lowerFnsAux, fnsArmLen, List.length_append, lowerFnAt_length, ih]

theorem lowerMod_length (m : FlatMod0) :
    (lowerMod m).length = totalArmInstrs m := by
  simp only [lowerMod, totalArmInstrs, List.length_append, lowerEntryStub_length,
    lowerFnsAux_length]

theorem fnStartIdxAux_add (acc delta : Nat) (fns : List FlatFn0) (k : Nat) :
    fnStartIdxAux (acc + delta) fns k = fnStartIdxAux acc fns k + delta := by
  induction fns generalizing acc k with
  | nil => cases k <;> rfl
  | cons fn rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [fnStartIdxAux]
      rw [show acc + delta + fnArmLen fn = (acc + fnArmLen fn) + delta by omega]
      exact ih (acc + fnArmLen fn) k'

theorem pcOffsetAux_add (acc delta : Nat) (code : List Instr0) (k : Nat) :
    pcOffsetAux (acc + delta) code k = pcOffsetAux acc code k + delta := by
  induction code generalizing acc k with
  | nil => cases k <;> rfl
  | cons ins rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [pcOffsetAux]
      rw [show acc + delta + instrArmLen ins = (acc + instrArmLen ins) + delta by omega]
      exact ih (acc + instrArmLen ins) k'

private theorem fnStartIdxAux_bound (acc : Nat) (fns : List FlatFn0) {k : Nat} {fn : FlatFn0}
    (hf : getFn? fns k = some fn) :
    acc ≤ fnStartIdxAux acc fns k ∧
      fnStartIdxAux acc fns k + fnArmLen fn ≤ acc + fnsArmLen fns := by
  induction fns generalizing acc k with
  | nil => cases hf
  | cons f rest ih =>
    cases k with
    | zero =>
      cases hf
      simp only [fnStartIdxAux, fnsArmLen]
      omega
    | succ k' =>
      have ⟨hlo, hhi⟩ := ih (acc + fnArmLen f) hf
      simp only [fnStartIdxAux, fnsArmLen]
      omega

theorem fnStartIdx_bound {m : FlatMod0} {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    jitEntryStubLen ≤ fnStartIdx m fnIdx ∧
      fnStartIdx m fnIdx + fnArmLen fn ≤ totalArmInstrs m :=
  fnStartIdxAux_bound jitEntryStubLen m.fns hf

private theorem pcOffsetAux_bound (acc : Nat) (code : List Instr0) {pc : Nat} {ins : Instr0}
    (hi : getInstr? code pc = some ins) :
    acc ≤ pcOffsetAux acc code pc ∧
      pcOffsetAux acc code pc + instrArmLen ins ≤ acc + codeArmLen code ∧
      pcOffsetAux acc code (pc + 1) = pcOffsetAux acc code pc + instrArmLen ins := by
  induction code generalizing acc pc with
  | nil => cases hi
  | cons x rest ih =>
    cases pc with
    | zero =>
      cases hi
      simp only [pcOffsetAux, codeArmLen]
      cases rest <;> simp [pcOffsetAux] <;> omega
    | succ k =>
      have ⟨hlo, hhi, hnext⟩ := ih (acc + instrArmLen x) hi
      simp only [pcOffsetAux, codeArmLen]
      exact ⟨by omega, by omega, hnext⟩

theorem instrStartIdx_bound {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    fnStartIdx m fnIdx + jitFnPrologueLen ≤ instrStartIdx m fnIdx pc ∧
      instrStartIdx m fnIdx pc + instrArmLen ins ≤ fnStartIdx m fnIdx + fnArmLen fn ∧
      instrStartIdx m fnIdx (pc + 1) = instrStartIdx m fnIdx pc + instrArmLen ins := by
  have h := pcOffsetAux_bound (fnStartIdx m fnIdx + jitFnPrologueLen) fn.code hi
  simp only [instrStartIdx, hf, fnArmLen]
  exact ⟨h.1, by omega, h.2.2⟩

theorem instrStartIdx_lt_total {m : FlatMod0} {fnIdx pc : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins) :
    instrStartIdx m fnIdx pc + instrArmLen ins ≤ totalArmInstrs m := by
  have h1 := fnStartIdx_bound hf
  have h2 := instrStartIdx_bound hf hi
  omega

theorem lowerMod_entry_getElem? (m : FlatMod0) {k : Nat} (hk : k < jitEntryStubLen) :
    (lowerMod m)[k]? = (lowerEntryStub m)[k]? := by
  unfold lowerMod
  rw [List.getElem?_append_left (by rw [lowerEntryStub_length]; exact hk)]

private theorem lowerCodeAux_getElem? (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0) {pc j : Nat} {ins : Instr0},
      getInstr? code pc = some ins →
      j < instrArmLen ins →
      (lowerCodeAux m fnIdx cur code)[pcOffsetAux cur code pc - cur + j]? =
        (lowerInstrAt m fnIdx (pcOffsetAux cur code pc) ins)[j]? := by
  intro cur code
  induction code generalizing cur with
  | nil => intro _ _ _ hi; cases hi
  | cons x rest ih =>
    intro pc j ins hi hj
    cases pc with
    | zero =>
      cases hi
      simp only [pcOffsetAux, Nat.sub_self, Nat.zero_add, lowerCodeAux]
      rw [List.getElem?_append_left (by rw [lowerInstrAt_length]; exact hj)]
    | succ k =>
      have hge := (pcOffsetAux_bound (cur + instrArmLen x) rest hi).1
      simp only [pcOffsetAux, lowerCodeAux]
      rw [List.getElem?_append_right (by rw [lowerInstrAt_length]; omega)]
      rw [lowerInstrAt_length]
      have hidx :
          pcOffsetAux (cur + instrArmLen x) rest k - cur + j - instrArmLen x =
            pcOffsetAux (cur + instrArmLen x) rest k - (cur + instrArmLen x) + j := by omega
      rw [hidx]
      exact ih (cur + instrArmLen x) hi hj

private theorem lowerFnsAux_getElem? (m : FlatMod0) :
    ∀ (baseIdx cur : Nat) (fns : List FlatFn0) {k j : Nat} {fn : FlatFn0},
      getFn? fns k = some fn →
      j < fnArmLen fn →
      (lowerFnsAux m baseIdx cur fns)[fnStartIdxAux cur fns k - cur + j]? =
        (lowerFnAt m (baseIdx + k) (fnStartIdxAux cur fns k) fn)[j]? := by
  intro baseIdx cur fns
  induction fns generalizing baseIdx cur with
  | nil => intro _ _ _ hf; cases hf
  | cons f rest ih =>
    intro k j fn hf hj
    cases k with
    | zero =>
      cases hf
      simp only [fnStartIdxAux, Nat.sub_self, Nat.zero_add, Nat.add_zero, lowerFnsAux]
      rw [List.getElem?_append_left (by rw [lowerFnAt_length]; exact hj)]
    | succ k' =>
      have hge := (fnStartIdxAux_bound (cur + fnArmLen f) rest hf).1
      simp only [fnStartIdxAux, lowerFnsAux]
      rw [List.getElem?_append_right (by rw [lowerFnAt_length]; omega)]
      rw [lowerFnAt_length]
      have hidx :
          fnStartIdxAux (cur + fnArmLen f) rest k' - cur + j - fnArmLen f =
            fnStartIdxAux (cur + fnArmLen f) rest k' - (cur + fnArmLen f) + j := by omega
      rw [hidx, show baseIdx + (k' + 1) = (baseIdx + 1) + k' by omega]
      exact ih (baseIdx + 1) (cur + fnArmLen f) hf hj

theorem lowerMod_fnPrologue_getElem? {m : FlatMod0} {fnIdx j : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) (hj : j < jitFnPrologueLen) :
    (lowerMod m)[fnStartIdx m fnIdx + j]? = (lowerFnPrologue fn)[j]? := by
  have hge := (fnStartIdx_bound hf).1
  unfold lowerMod
  rw [List.getElem?_append_right (by rw [lowerEntryStub_length]; omega)]
  rw [lowerEntryStub_length]
  have hsub : fnStartIdx m fnIdx + j - jitEntryStubLen =
      fnStartIdxAux jitEntryStubLen m.fns fnIdx - jitEntryStubLen + j := by
    unfold fnStartIdx at hge ⊢; omega
  rw [hsub]
  have hfnAt := lowerFnsAux_getElem? m 0 jitEntryStubLen m.fns (j := j) hf
    (by unfold fnArmLen; omega)
  rw [hfnAt, Nat.zero_add]
  unfold lowerFnAt
  rw [List.getElem?_append_left (by rw [lowerFnPrologue_length]; exact hj)]

theorem lowerMod_instr_getElem? {m : FlatMod0} {fnIdx pc j : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins)
    (hj : j < instrArmLen ins) :
    (lowerMod m)[instrStartIdx m fnIdx pc + j]? =
      (lowerInstrAt m fnIdx (instrStartIdx m fnIdx pc) ins)[j]? := by
  have hfBd := fnStartIdx_bound hf
  have hiBd := instrStartIdx_bound hf hi
  let jFn := instrStartIdx m fnIdx pc - fnStartIdx m fnIdx + j
  have hjFnLt : jFn < fnArmLen fn := by dsimp only [jFn]; omega
  unfold lowerMod
  rw [List.getElem?_append_right (by rw [lowerEntryStub_length]; omega)]
  rw [lowerEntryStub_length]
  have hsub1 : instrStartIdx m fnIdx pc + j - jitEntryStubLen =
      fnStartIdxAux jitEntryStubLen m.fns fnIdx - jitEntryStubLen + jFn := by
    dsimp only [jFn]; unfold fnStartIdx at hfBd hiBd ⊢; omega
  rw [hsub1]
  have hfnAt := lowerFnsAux_getElem? m 0 jitEntryStubLen m.fns (j := jFn) hf hjFnLt
  rw [hfnAt, Nat.zero_add]
  unfold lowerFnAt
  rw [List.getElem?_append_right (by rw [lowerFnPrologue_length]; dsimp only [jFn]; omega)]
  rw [lowerFnPrologue_length]
  have hcode := lowerCodeAux_getElem? m fnIdx (fnStartIdx m fnIdx + jitFnPrologueLen) fn.code hi hj
  have hcur : pcOffsetAux (fnStartIdx m fnIdx + jitFnPrologueLen) fn.code pc =
      instrStartIdx m fnIdx pc := by simp [instrStartIdx, hf]
  have hsub2 : jFn - jitFnPrologueLen =
      pcOffsetAux (fnStartIdx m fnIdx + jitFnPrologueLen) fn.code pc -
        (fnStartIdx m fnIdx + jitFnPrologueLen) + j := by
    rw [hcur]; dsimp only [jFn]; omega
  dsimp only [fnStartIdx] at hcode hcur hsub2 ⊢
  rw [hsub2, hcode, hcur]

theorem lowerMod_instrPrefix_getElem? {m : FlatMod0} {fnIdx pc j : Nat} {fn : FlatFn0}
    {ins : Instr0} (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins)
    (hj : j < jitFuelPrefixLen) :
    (lowerMod m)[instrStartIdx m fnIdx pc + j]? =
      (lowerFuelPrefix (instrStartIdx m fnIdx pc))[j]? := by
  rw [lowerMod_instr_getElem? hf hi (by unfold instrArmLen; omega), lowerInstrAt,
    List.getElem?_append_left (by rw [lowerFuelPrefix_length]; exact hj)]

theorem lowerMod_instrBody_getElem? {m : FlatMod0} {fnIdx pc j : Nat} {fn : FlatFn0}
    {ins : Instr0} (hf : getFn? m.fns fnIdx = some fn) (hi : getInstr? fn.code pc = some ins)
    (hj : j < instrBodyArmLen ins) :
    (lowerMod m)[instrStartIdx m fnIdx pc + jitFuelPrefixLen + j]? =
      (lowerInstrBodyAt m fnIdx (instrStartIdx m fnIdx pc + jitFuelPrefixLen) ins)[j]? := by
  rw [Nat.add_assoc, lowerMod_instr_getElem? hf hi (by unfold instrArmLen; omega), lowerInstrAt,
    List.getElem?_append_right (by rw [lowerFuelPrefix_length]; omega), lowerFuelPrefix_length,
    Nat.add_sub_cancel_left]

/-! ## 3. Cleanliness, Direct `JitCodeOk`, & Unconditional Encoding Totality -/

/-- Per-instruction static cleanliness predicate required by `JitCodeOk`. -/
def JitInstrClean (ins : Instr) : Prop :=
  noLitAddrInstr ins = true ∧
  opClean ins.operation = true ∧
  (∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBZ rt bit tgt⟩) ∧
  (∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBNZ rt bit tgt⟩)

private theorem clean_mk {ins : Instr}
    (h1 : noLitAddrInstr ins = true := by rfl)
    (h2 : opClean ins.operation = true := by rfl)
    (h3 : ∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBZ rt bit tgt⟩ := by intro _ _ _ h; cases h)
    (h4 : ∀ {rt bit tgt}, ins ≠ ⟨.W32, .TBNZ rt bit tgt⟩ := by intro _ _ _ h; cases h) :
    JitInstrClean ins := ⟨h1, h2, h3, h4⟩

private theorem lowerEntryStub_clean (m : FlatMod0) :
    ∀ ins ∈ lowerEntryStub m, JitInstrClean ins := by
  intro ins hmem
  simp only [lowerEntryStub, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    exact clean_mk

private theorem lowerFnPrologue_clean (fn : FlatFn0) :
    ∀ ins ∈ lowerFnPrologue fn, JitInstrClean ins := by
  intro ins hmem
  simp only [lowerFnPrologue, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact clean_mk

private theorem lowerBinOp_clean (ins0 : Instr0) :
    ∀ ins ∈ lowerBinOp ins0, JitInstrClean ins := by
  intro ins hmem
  unfold lowerBinOp at hmem
  rcases ins0 with ⟨op, dst, src1, src2, imm⟩
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      exact clean_mk
  | n + 17 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      exact clean_mk

private theorem lowerFuelPrefix_clean (cur : Nat) :
    ∀ ins ∈ lowerFuelPrefix cur, JitInstrClean ins := by
  intro ins hmem
  simp only [lowerFuelPrefix, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> exact clean_mk

private theorem lowerInstrBodyAt_clean (m : FlatMod0) (fnIdx cur : Nat) (ins0 : Instr0) :
    ∀ ins ∈ lowerInstrBodyAt m fnIdx cur ins0, JitInstrClean ins := by
  intro ins hmem
  unfold lowerInstrBodyAt at hmem
  cases hk : opKind ins0.op with
  | binOp => rw [hk] at hmem; exact lowerBinOp_clean ins0 ins hmem
  | load =>
    rw [hk] at hmem
    dsimp only at hmem
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        exact clean_mk
    · split at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact clean_mk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact clean_mk
  | store =>
    rw [hk] at hmem
    dsimp only at hmem
    split at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        exact clean_mk
    · split at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact clean_mk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;>
          exact clean_mk
  | constLo | constHi | mov | jmp | jnz | call | ret | checkMem | checkDepth | trap | bad =>
    rw [hk] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact clean_mk

private theorem lowerInstrAt_clean (m : FlatMod0) (fnIdx cur : Nat) (ins0 : Instr0) :
    ∀ ins ∈ lowerInstrAt m fnIdx cur ins0, JitInstrClean ins := by
  intro ins hmem
  simp only [lowerInstrAt, List.mem_append] at hmem
  rcases hmem with h1 | h2
  · exact lowerFuelPrefix_clean cur ins h1
  · exact lowerInstrBodyAt_clean m fnIdx (cur + jitFuelPrefixLen) ins0 ins h2

private theorem lowerCodeAux_clean (m : FlatMod0) (fnIdx : Nat) :
    ∀ (cur : Nat) (code : List Instr0) (ins : Instr),
      ins ∈ lowerCodeAux m fnIdx cur code → JitInstrClean ins
  | _, [], _, h => nomatch h
  | cur, x :: rest, ins, h => by
    simp only [lowerCodeAux, List.mem_append] at h
    rcases h with h1 | h2
    · exact lowerInstrAt_clean m fnIdx cur x ins h1
    · exact lowerCodeAux_clean m fnIdx (cur + instrArmLen x) rest ins h2

private theorem lowerFnsAux_clean (m : FlatMod0) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0) (ins : Instr),
      ins ∈ lowerFnsAux m fnIdx cur fns → JitInstrClean ins
  | _, _, [], _, h => nomatch h
  | fnIdx, cur, fn :: rest, ins, h => by
    simp only [lowerFnsAux, lowerFnAt, List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · exact lowerFnPrologue_clean fn ins h1
    · exact lowerCodeAux_clean m fnIdx (cur + jitFnPrologueLen) fn.code ins h2
    · exact lowerFnsAux_clean m (fnIdx + 1) (cur + fnArmLen fn) rest ins h3

theorem lowerMod_clean (m : FlatMod0) : ∀ ins ∈ lowerMod m, JitInstrClean ins := by
  intro ins h
  simp only [lowerMod, List.mem_append] at h
  rcases h with h1 | h2
  · exact lowerEntryStub_clean m ins h1
  · exact lowerFnsAux_clean m 0 jitEntryStubLen m.fns ins h2

private theorem encodeJitInstrsAux_spec :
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
      obtain ⟨hsz, hpre, hrest⟩ := encodeJitInstrsAux_spec rest (pushU32LE buf w) out h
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

/-- **Code-Image Validity (`jitCompileMod_codeOk`):** every image returned by `jitCompileMod p`
satisfies `JitCodeOk (sfiWrap p) img`. -/
theorem jitCompileMod_codeOk {p : FlatMod0} {img : CodeImage}
    (h : jitCompileMod p = .ok img) :
    JitCodeOk (sfiWrap p) img := by
  unfold jitCompileMod at h
  dsimp only at h
  split at h
  · rename_i hlt
    change Except.bind (encodeJitInstrs (lowerMod (sfiWrap p))) _ = .ok img at h
    cases he : encodeJitInstrs (lowerMod (sfiWrap p)) with
    | error _ => rw [he] at h; cases h
    | ok bytes =>
      rw [he] at h; dsimp only [Except.bind] at h
      injection h with himg; subst himg
      obtain ⟨hsz, _, hall⟩ :=
        encodeJitInstrsAux_spec (lowerMod (sfiWrap p)) ByteArray.empty bytes he
      refine ⟨rfl, rfl, by simpa using hsz, by rw [lowerMod_length]; exact hlt, fun k hk => ?_⟩
      obtain ⟨w32, hw, hread⟩ := hall k hk
      have hcl := lowerMod_clean (sfiWrap p) _ (List.getElem_mem hk)
      refine ⟨w32, hw, by simpa using hread, hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2⟩
  · cases h

/-! ## 4. Unconditional Encoding Totality for All Lowered Instructions -/

private theorem encodeJitInstr_isOk_of_selectOk {ins : Instr}
    (h : (selectEncoding noLabelResolver noPoolResolver ins none).isOk = true) :
    (encodeJitInstr ins).isOk = true := by
  unfold encodeJitInstr encodeInstr
  cases hs : selectEncoding noLabelResolver noPoolResolver ins none with
  | error _ => rw [hs] at h; cases h
  | ok _ => rfl

private theorem int64_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  change (Int64.ofNat n).toBitVec.toInt = (n : Int)
  rw [Int64.toBitVec_ofNat', BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  simp only [show 2 * n < 2 ^ 64 by omega, ↓reduceIte]

private theorem int64_ofInt_toInt_range {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 63) :
    (Int64.ofInt z).toInt = z := by
  change (Int64.ofInt z).toBitVec.toInt = z
  rw [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem encode_iMovz_ok (rd : XReg) {n : Nat} (hn : n < 65536) (sh : MovShift .W64) :
    (encodeJitInstr (iMovz rd n sh)).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iMovz selectEncoding resolveUImm evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((n : Int) < 0 || (n : Int) >= Int.ofNat 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encode_iMovk_ok (rd : XReg) {n : Nat} (hn : n < 65536) (sh : MovShift .W64) :
    (encodeJitInstr (iMovk rd n sh)).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iMovk selectEncoding resolveUImm evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((n : Int) < 0 || (n : Int) >= Int.ofNat 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encode_iAddImm_ok (rd rn : XRegOrSp) {n : Nat} (hn : n < 4096) :
    (encodeJitInstr (iAddImm rd rn n)).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iAddImm imm12 selectEncoding selectAddSubE resolveAddSubImm12 resolveUImm
    evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((n : Int) < 0 || (n : Int) >= Int.ofNat 4096) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encode_iSubImm_ok (rd rn : XRegOrSp) {n : Nat} (hn : n < 4096) :
    (encodeJitInstr (iSubImm rd rn n)).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iSubImm imm12 selectEncoding selectAddSubE resolveAddSubImm12 resolveUImm
    evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((n : Int) < 0 || (n : Int) >= Int.ofNat 4096) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]; omega
  simp only [bind, Except.bind, hcond, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encode_iLdr64_ok (rt : XReg) (base : XRegOrSp) {off : Nat}
    (hoff : off ≤ 4095 * 8) (hdvd : off % 8 = 0) :
    (encodeJitInstr (iLdr64 rt base off)).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iLdr64 addrOff selectEncoding selectMemScalar evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((off : Int) < 0 || (off : Int) > Int.ofNat (4095 * 8) ||
      (off : Int) % Int.ofNat 8 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq,
      Int.ofNat_eq_natCast]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  simp only [RegWidth.bytes, MemWidth.bytes, bind, Except.bind, hcond,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encode_iStr64_ok (rt : XRegOrXzr) (base : XRegOrSp) {off : Nat}
    (hoff : off ≤ 4095 * 8) (hdvd : off % 8 = 0) :
    (encodeJitInstr (iStr64 rt base off)).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iStr64 addrOff selectEncoding selectMemScalar evalConstInt emitRow
  dsimp only
  rw [int64_ofNat_toInt (by omega)]
  have hcond : ((off : Int) < 0 || (off : Int) > Int.ofNat (4095 * 8) ||
      (off : Int) % Int.ofNat 8 != 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq,
      Int.ofNat_eq_natCast]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  simp only [RegWidth.bytes, MemWidth.bytes, bind, Except.bind, hcond,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encode_iB_relDelta_ok {fromIdx toIdx : Nat}
    (hf : fromIdx < jitMaxInstrs) (ht : toIdx < jitMaxInstrs) :
    (encodeJitInstr (iB (relDelta fromIdx toIdx))).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iB relDelta selectEncoding resolveTarget checkWordOffset checkSignedBits emitRow
  dsimp only
  dsimp only [jitMaxInstrs] at hf ht
  have hz : (Int64.ofInt (4 * ((toIdx : Int) - (fromIdx : Int)))).toInt =
      4 * ((toIdx : Int) - (fromIdx : Int)) :=
    int64_ofInt_toInt_range (by omega) (by omega)
  rw [hz]
  have hmod : (4 * ((toIdx : Int) - (fromIdx : Int)) % 4 != 0) = false := by
    rw [bne_eq_false_iff_eq]; omega
  have hdiv : 4 * ((toIdx : Int) - (fromIdx : Int)) / 4 = (toIdx : Int) - (fromIdx : Int) := by
    omega
  have hrng : ((toIdx : Int) - (fromIdx : Int) < -(Int.ofNat (1 <<< (26 - 1))) ||
      (toIdx : Int) - (fromIdx : Int) > Int.ofNat ((1 <<< (26 - 1)) - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    have hpow : (1 <<< (26 - 1) : Nat) = 2 ^ 25 := by decide
    rw [hpow]; omega
  simp only [bind, Except.bind, hmod, hdiv, hrng, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encode_iBl_relDelta_ok {fromIdx toIdx : Nat}
    (hf : fromIdx < jitMaxInstrs) (ht : toIdx < jitMaxInstrs) :
    (encodeJitInstr (iBl (relDelta fromIdx toIdx))).isOk = true := by
  apply encodeJitInstr_isOk_of_selectOk
  unfold iBl relDelta selectEncoding resolveTarget checkWordOffset checkSignedBits emitRow
  dsimp only
  dsimp only [jitMaxInstrs] at hf ht
  have hz : (Int64.ofInt (4 * ((toIdx : Int) - (fromIdx : Int)))).toInt =
      4 * ((toIdx : Int) - (fromIdx : Int)) :=
    int64_ofInt_toInt_range (by omega) (by omega)
  rw [hz]
  have hmod : (4 * ((toIdx : Int) - (fromIdx : Int)) % 4 != 0) = false := by
    rw [bne_eq_false_iff_eq]; omega
  have hdiv : 4 * ((toIdx : Int) - (fromIdx : Int)) / 4 = (toIdx : Int) - (fromIdx : Int) := by
    omega
  have hrng : ((toIdx : Int) - (fromIdx : Int) < -(Int.ofNat (1 <<< (26 - 1))) ||
      (toIdx : Int) - (fromIdx : Int) > Int.ofNat ((1 <<< (26 - 1)) - 1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int.ofNat_eq_natCast]
    have hpow : (1 <<< (26 - 1) : Nat) = 2 ^ 25 := by decide
    rw [hpow]; omega
  simp only [bind, Except.bind, hmod, hdiv, hrng, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem encodeJitInstrsAux_ok_of_forall :
    ∀ (ins : List Instr) (buf : ByteArray),
      (∀ x ∈ ins, (encodeJitInstr x).isOk = true) →
      (encodeJitInstrsAux ins buf).isOk = true
  | [], _, _ => rfl
  | x :: rest, buf, hall => by
    have hx := hall x List.mem_cons_self
    cases he : encodeJitInstr x with
    | error _ => rw [he] at hx; cases hx
    | ok w =>
      unfold encodeJitInstrsAux
      rw [he]; dsimp only [bind, Except.bind]
      exact encodeJitInstrsAux_ok_of_forall rest (pushU32LE buf w)
        (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem lowerEntryStub_enc_ok {m : FlatMod0} (hm : ModuleOk m) :
    ∀ x ∈ lowerEntryStub m, (encodeJitInstr x).isOk = true := by
  have hmd := (jitModuleOk_header hm).2.1
  intro x hx
  simp only [lowerEntryStub, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals first
    | exact encodeJitInstr_isOk_of_selectOk rfl
    | exact encode_iMovz_ok _ (Nat.mod_lt _ (by decide)) _
    | exact encode_iMovk_ok _ (Nat.mod_lt _ (by decide)) _
    | exact encode_iMovz_ok _ (by dsimp only [maxAllowedDepth] at hmd; omega) _

private theorem lowerFnPrologue_enc_ok {fn : FlatFn0}
    (ha : fn.numArgs ≤ fn.numRegs) (hr : fn.numRegs ≤ maxRegs) :
    ∀ x ∈ lowerFnPrologue fn, (encodeJitInstr x).isOk = true := by
  intro x hx
  simp only [lowerFnPrologue, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact encodeJitInstr_isOk_of_selectOk rfl
    | exact encode_iAddImm_ok _ _ (by dsimp only [maxRegs] at hr; omega)
    | exact encode_iMovz_ok _ (by dsimp only [maxRegs] at hr; omega) _

private theorem mem_enc_4 {a b c d x : Instr}
    (ha : (encodeJitInstr a).isOk = true)
    (hb : (encodeJitInstr b).isOk = true)
    (hc : (selectEncoding noLabelResolver noPoolResolver c none).isOk = true)
    (hd : (encodeJitInstr d).isOk = true)
    (hx : x ∈ [a, b, c, d]) : (encodeJitInstr x).isOk = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact encodeJitInstr_isOk_of_selectOk hc
  · exact hd

private theorem mem_enc_5 {a b c d e x : Instr}
    (ha : (encodeJitInstr a).isOk = true)
    (hb : (encodeJitInstr b).isOk = true)
    (hc : (selectEncoding noLabelResolver noPoolResolver c none).isOk = true)
    (hd : (selectEncoding noLabelResolver noPoolResolver d none).isOk = true)
    (he : (encodeJitInstr e).isOk = true)
    (hx : x ∈ [a, b, c, d, e]) : (encodeJitInstr x).isOk = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact encodeJitInstr_isOk_of_selectOk hc
  · exact encodeJitInstr_isOk_of_selectOk hd
  · exact he

private theorem lowerBinOp_enc_ok {ins : Instr0} {nr : Nat}
    (hr : nr ≤ maxRegs)
    (hd : ins.dst < nr) (hs1 : ins.src1 < nr) (hs2 : ins.src2 < nr) :
    ∀ x ∈ lowerBinOp ins, (encodeJitInstr x).isOk = true := by
  intro x hx
  unfold lowerBinOp at hx
  have h1 : (encodeJitInstr (iLdr64 .X9 (.reg .X22) (8 * ins.src1))).isOk = true :=
    encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hr; omega) (by omega)
  have h2 : (encodeJitInstr (iLdr64 .X10 (.reg .X22) (8 * ins.src2))).isOk = true :=
    encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hr; omega) (by omega)
  have h3 : (encodeJitInstr (iStr64 (.reg .X9) (.reg .X22) (8 * ins.dst))).isOk = true :=
    encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hr; omega) (by omega)
  dsimp only at hx
  split at hx
  all_goals first
    | exact mem_enc_4 h1 h2 rfl h3 hx
    | exact mem_enc_5 h1 h2 rfl rfl h3 hx

private theorem lowerFuelPrefix_enc_ok {cur : Nat} (hcur : cur + 1 < jitMaxInstrs) :
    ∀ x ∈ lowerFuelPrefix cur, (encodeJitInstr x).isOk = true := by
  intro x hx
  simp only [lowerFuelPrefix, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact encodeJitInstr_isOk_of_selectOk rfl
  · exact encode_iB_relDelta_ok hcur (by dsimp only [jitOofIdx, jitMaxInstrs]; decide)
  · exact encodeJitInstr_isOk_of_selectOk rfl

private theorem lowerInstrBodyAt_enc_ok {m : FlatMod0} (hm : ModuleOk m)
    (htot : totalArmInstrs m < jitMaxInstrs)
    {fnIdx cur : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn)
    (hcur : cur + instrBodyArmLen ins ≤ totalArmInstrs m)
    (hval : instrValidRaw m.fns fn ins = true) :
    ∀ x ∈ lowerInstrBodyAt m fnIdx cur ins, (encodeJitInstr x).isOk = true := by
  have ⟨_, _, hnr⟩ := jitModuleOk_getFn hm hf
  intro x hx
  unfold lowerInstrBodyAt at hx
  unfold instrBodyArmLen at hcur
  cases hk : opKind ins.op with
  | constLo =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Nat.ble_eq] at hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact encode_iMovz_ok _ (Nat.mod_lt _ (by decide)) _
    · exact encode_iMovk_ok _ (Nat.mod_lt _ (by decide)) _
    · exact encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
  | constHi =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Nat.ble_eq] at hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
    · exact encode_iMovk_ok _ (Nat.mod_lt _ (by decide)) _
    · exact encode_iMovk_ok _ (Nat.mod_lt _ (by decide)) _
    · exact encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
  | mov =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
    · exact encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
  | binOp =>
    rw [hk] at hx
    simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
    exact lowerBinOp_enc_ok hnr (by omega) (by omega) (by omega) x hx
  | load =>
    rw [hk] at hx
    simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
    dsimp only at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
      · exact encodeJitInstr_isOk_of_selectOk rfl
      · exact encodeJitInstr_isOk_of_selectOk rfl
      · exact encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
        · exact encodeJitInstr_isOk_of_selectOk rfl
        · exact encodeJitInstr_isOk_of_selectOk rfl
        · exact encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
        · exact encodeJitInstr_isOk_of_selectOk rfl
        · exact encodeJitInstr_isOk_of_selectOk rfl
        · exact encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
  | store =>
    rw [hk] at hx
    simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
    dsimp only at hx
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
      · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
      · exact encodeJitInstr_isOk_of_selectOk rfl
      · exact encodeJitInstr_isOk_of_selectOk rfl
    · split at hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
        · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
        · exact encodeJitInstr_isOk_of_selectOk rfl
        · exact encodeJitInstr_isOk_of_selectOk rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
        · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
        · exact encodeJitInstr_isOk_of_selectOk rfl
        · exact encodeJitInstr_isOk_of_selectOk rfl
  | jmp =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Nat.ble_eq] at hval
    obtain ⟨tgtIns, htgt⟩ := getInstr?_lt_some (by omega : ins.imm < fn.code.length)
    have htgtLt := instrStartIdx_lt_total hf htgt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact encode_iB_relDelta_ok (by omega) (by omega)
  | jnz =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Bool.and_eq_true, Nat.ble_eq] at hval
    obtain ⟨tgtIns, htgt⟩ := getInstr?_lt_some (by omega : ins.imm < fn.code.length)
    have htgtLt := instrStartIdx_lt_total hf htgt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
    · exact encodeJitInstr_isOk_of_selectOk rfl
    · exact encode_iB_relDelta_ok (by omega) (by omega)
  | call =>
    rw [hk] at hx hcur; dsimp only at hcur
    unfold instrValidRaw at hval
    rw [hk] at hval; dsimp only at hval
    split at hval
    · rename_i hdst
      rw [Nat.ble_eq] at hdst
      cases hcal : getFn? m.fns ins.imm with
      | none => rw [hcal] at hval; cases hval
      | some callee =>
        rw [hcal] at hval
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hval
        have hcalBd := fnStartIdx_bound hcal
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact encodeJitInstr_isOk_of_selectOk rfl
          | exact encode_iAddImm_ok _ _ (by dsimp only [maxRegs] at hnr; omega)
          | exact encode_iMovz_ok _ (Nat.mod_lt _ (by decide)) _
          | exact encode_iBl_relDelta_ok (by omega)
              (by unfold fnArmLen jitFnPrologueLen at hcalBd; omega)
          | exact encode_iStr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
    · cases hval
  | ret =>
    rw [hk] at hx
    simp only [instrValidRaw, hk, Nat.ble_eq] at hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
    · exact encodeJitInstr_isOk_of_selectOk rfl
    · exact encodeJitInstr_isOk_of_selectOk rfl
  | checkMem =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [instrValidRaw, hk, Nat.ble_eq] at hval
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact encodeJitInstr_isOk_of_selectOk rfl
      | exact encode_iLdr64_ok _ _ (by dsimp only [maxRegs] at hnr; omega) (by omega)
      | exact encode_iMovz_ok _ (Nat.mod_lt _ (by decide)) _
      | exact encode_iMovk_ok _ (Nat.mod_lt _ (by decide)) _
      | exact encode_iB_relDelta_ok (by omega)
          (by dsimp only [jitTrapIdx, jitMaxInstrs]; decide)
  | checkDepth =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact encodeJitInstr_isOk_of_selectOk rfl
    · exact encode_iB_relDelta_ok (by omega) (by dsimp only [jitTrapIdx, jitMaxInstrs]; decide)
  | trap =>
    rw [hk] at hx hcur; dsimp only at hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact encode_iB_relDelta_ok (by omega) (by dsimp only [jitTrapIdx, jitMaxInstrs]; decide)
  | bad =>
    simp [instrValidRaw, hk] at hval

private theorem lowerInstrAt_enc_ok {m : FlatMod0} (hm : ModuleOk m)
    (htot : totalArmInstrs m < jitMaxInstrs)
    {fnIdx cur : Nat} {fn : FlatFn0} {ins : Instr0}
    (hf : getFn? m.fns fnIdx = some fn)
    (hcur : cur + instrArmLen ins ≤ totalArmInstrs m)
    (hval : instrValidRaw m.fns fn ins = true) :
    ∀ x ∈ lowerInstrAt m fnIdx cur ins, (encodeJitInstr x).isOk = true := by
  intro x hx
  simp only [lowerInstrAt, List.mem_append] at hx
  unfold instrArmLen jitFuelPrefixLen at hcur
  rcases hx with h1 | h2
  · exact lowerFuelPrefix_enc_ok (by omega) x h1
  · exact lowerInstrBodyAt_enc_ok hm htot hf (by unfold jitFuelPrefixLen; omega) hval x h2

private theorem lowerCodeAux_enc_ok {m : FlatMod0} (hm : ModuleOk m)
    (htot : totalArmInstrs m < jitMaxInstrs) {fnIdx : Nat} {fn : FlatFn0}
    (hf : getFn? m.fns fnIdx = some fn) :
    ∀ (cur : Nat) (code : List Instr0),
      cur + codeArmLen code ≤ totalArmInstrs m →
      (∀ ins ∈ code, instrValidRaw m.fns fn ins = true) →
      ∀ x ∈ lowerCodeAux m fnIdx cur code, (encodeJitInstr x).isOk = true
  | _, [], _, _, _, hx => nomatch hx
  | cur, ins :: rest, hbd, hvals, x, hx => by
    simp only [codeArmLen] at hbd
    simp only [lowerCodeAux, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact lowerInstrAt_enc_ok hm htot hf (by omega) (hvals ins List.mem_cons_self) x h1
    · exact lowerCodeAux_enc_ok hm htot hf (cur + instrArmLen ins) rest (by omega)
        (fun y hy => hvals y (List.mem_cons_of_mem _ hy)) x h2

private theorem codeOkAux_valid {fns : List FlatFn0} {fn : FlatFn0} :
    ∀ (off : Nat) (code : List Instr0),
      codeOkAux fns fn off code = true →
      ∀ ins ∈ code, instrValidRaw fns fn ins = true
  | _, [], _, _, h => nomatch h
  | off, ins :: rest, hok, y, hy => by
    simp only [codeOkAux, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hok.1.1.1
    · exact codeOkAux_valid (off + 1) rest hok.2 y hmem

private theorem lowerFnsAux_enc_ok {m : FlatMod0} (hm : ModuleOk m)
    (htot : totalArmInstrs m < jitMaxInstrs) :
    ∀ (fnIdx cur : Nat) (fns : List FlatFn0),
      (∀ k fn, getFn? fns k = some fn → getFn? m.fns (fnIdx + k) = some fn) →
      cur + fnsArmLen fns ≤ totalArmInstrs m →
      ∀ x ∈ lowerFnsAux m fnIdx cur fns, (encodeJitInstr x).isOk = true
  | _, _, [], _, _, _, hx => nomatch hx
  | fnIdx, cur, fn :: rest, hget, hbd, x, hx => by
    have hf0 : getFn? m.fns fnIdx = some fn := by simpa using hget 0 fn rfl
    have ⟨hfnOk, hargs, hnr⟩ := jitModuleOk_getFn hm hf0
    have hcodeVal : ∀ ins ∈ fn.code, instrValidRaw m.fns fn ins = true := by
      unfold fnOkBool at hfnOk
      simp only [Bool.and_eq_true] at hfnOk
      exact codeOkAux_valid 0 fn.code hfnOk.2
    simp only [fnsArmLen, fnArmLen] at hbd
    simp only [lowerFnsAux, lowerFnAt, List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact lowerFnPrologue_enc_ok hargs hnr x h1
    · exact lowerCodeAux_enc_ok hm htot hf0 (cur + jitFnPrologueLen) fn.code
        (by omega) hcodeVal x h2
    · exact lowerFnsAux_enc_ok hm htot (fnIdx + 1) (cur + fnArmLen fn) rest
        (fun k f hf => by
          rw [show fnIdx + 1 + k = fnIdx + (k + 1) by omega]
          exact hget (k + 1) f hf)
        (by unfold fnArmLen; omega) x h3

/-- **Unconditional JIT Compilation Totality (`jitCompileMod_ok`):** any `FlatMod0` `p` whose
`sfiWrap p` lowers to fewer than `2^25` AArch64 instructions compiles cleanly into a `JitCodeOk`
AArch64 `CodeImage`. -/
theorem jitCompileMod_ok (p : FlatMod0)
    (hsize : totalArmInstrs (sfiWrap p) < jitMaxInstrs) :
    ∃ img, jitCompileMod p = .ok img ∧ JitCodeOk (sfiWrap p) img := by
  have hm : ModuleOk (sfiWrap p) := sfiWrap_total_safe p
  have hall : ∀ x ∈ lowerMod (sfiWrap p), (encodeJitInstr x).isOk = true := by
    intro x hx
    simp only [lowerMod, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact lowerEntryStub_enc_ok hm x h1
    · exact lowerFnsAux_enc_ok hm hsize 0 jitEntryStubLen (sfiWrap p).fns
        (fun k f hf => by simpa using hf) (by unfold totalArmInstrs; exact Nat.le_refl _) x h2
  have hok := encodeJitInstrsAux_ok_of_forall (lowerMod (sfiWrap p)) ByteArray.empty hall
  cases he : encodeJitInstrs (lowerMod (sfiWrap p)) with
  | error _ => unfold encodeJitInstrs at he; rw [he] at hok; cases hok
  | ok bytes =>
    let img : CodeImage := { arch := .aarch64, text := bytes, entries := [(jitEntrySym, 0)] }
    have hcomp : jitCompileMod p = .ok img := by
      unfold jitCompileMod
      simp only [hsize, ↓reduceIte, he, bind, Except.bind, img]
    exact ⟨img, hcomp, jitCompileMod_codeOk hcomp⟩

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
