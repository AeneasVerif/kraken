/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr

/-!
# Function Code-Range Closure (`LeanQbe.T.FastInterp.ProgClosed`)

Pure `Prog` / `Instr` definitions and structural lemmas (`Instr.isTerminator`, `FnInfo.closed`,
`Prog.closed`, `prog_wf_fn_props`, `prog_closed_fn`, `wfRange_getElem`, `closed_next_in_range`,
`pc_add_one_toNat`) decoupled from `VM` / `Frame` / `Mem` / `ByteArrayLE` so pure `AVM` pass proofs
(`Fuse*Lemmas`, `CleanJmp*Lemmas`, `SlotAllocWfLemmas`) do not depend on `LeanQbeByteArrayLE`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

/-! ## 1. Function Code-Range Closure (`Prog.closed`) & `Prog.wf` Helpers -/

/-- Instructions that never fall through to `pc + 1`. -/
@[expose] public def Instr.isTerminator : Instr → Bool
  | .jmp _ | .ret _ | .trap => true
  | _ => false

/-- Check that `fn`'s last instruction is a terminator (`jmp` / `ret` / `trap`), so sequential
execution cannot fall off the end of `[fn.entry, fn.entry + fn.codeLen)`. -/
@[expose] public def FnInfo.closed (code : Array Instr) (fn : FnInfo) : Bool :=
  match code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
  | some ins => ins.isTerminator
  | none => false

/-- Decidable check that every function in `P` ends with a terminator. -/
@[expose] public def Prog.closed (P : Prog) : Bool :=
  P.fns.all (FnInfo.closed P.code)

public theorem array_all_mem {α : Type} {xs : Array α} {p : α → Bool}
    (h : xs.all p = true) {x : α} (hx : x ∈ xs.toList) : p x = true := by
  have hl : xs.toList.all p = true := by simpa [Array.all_toList] using h
  exact List.all_eq_true.mp hl x hx

public theorem prog_wf_fn_props {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    P.code.size < 2 ^ 32 ∧
    0 < fn.codeLen.toNat ∧
    fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
    fn.arity.toNat ≤ fn.numSlots.toNat ∧
    wfRange P.code P.fns fn fn.entry.toNat fn.codeLen.toNat = true := by
  unfold Prog.wf at hwf
  simp only [Bool.and_eq_true] at hwf
  obtain ⟨⟨⟨⟨_, hcsz⟩, _⟩, _⟩, hall⟩ := hwf
  have hfn_wf := array_all_mem hall hfn
  simp only [Bool.and_eq_true] at hfn_wf
  obtain ⟨⟨⟨hlen, hbound⟩, har⟩, hwfr⟩ := hfn_wf
  exact ⟨decide_eq_true_eq.mp hcsz, decide_eq_true_eq.mp hlen,
    decide_eq_true_eq.mp hbound, decide_eq_true_eq.mp har, hwfr⟩

public theorem prog_closed_fn {P : Prog} {fn : FnInfo}
    (hclosed : P.closed = true) (hfn : fn ∈ P.fns.toList) :
    FnInfo.closed P.code fn = true :=
  array_all_mem hclosed hfn

public theorem wfRange_getElem {code : Array Instr} {fns : Array FnInfo} {fn : FnInfo} :
    ∀ (start count pc : Nat),
      wfRange code fns fn start count = true →
      start ≤ pc → pc < start + count →
      ∃ ins, code[pc]? = some ins ∧ ins.wf fns fn = true
  | _, 0, _, _, hle, hlt => by omega
  | start, k + 1, pc, hwfr, hle, hlt => by
    unfold wfRange at hwfr
    cases hget : code[start]? with
    | none => simp [hget] at hwfr
    | some ins =>
      simp only [hget, Bool.and_eq_true] at hwfr
      by_cases heq : pc = start
      · subst heq; exact ⟨ins, hget, hwfr.1⟩
      · exact wfRange_getElem (start + 1) k pc hwfr.2 (by omega) (by omega)

public theorem closed_next_in_range {P : Prog} {fn : FnInfo} {pc : Nat} {ins : Instr}
    (hclosed : FnInfo.closed P.code fn = true)
    (hlen : 0 < fn.codeLen.toNat)
    (_hle : fn.entry.toNat ≤ pc) (hlt : pc < fn.entry.toNat + fn.codeLen.toNat)
    (hget : P.code[pc]? = some ins) (hnot : ins.isTerminator = false) :
    pc + 1 < fn.entry.toNat + fn.codeLen.toNat := by
  by_cases hlt' : pc + 1 < fn.entry.toNat + fn.codeLen.toNat
  · exact hlt'
  · have heq : pc = fn.entry.toNat + fn.codeLen.toNat - 1 := by omega
    unfold FnInfo.closed at hclosed
    rw [← heq, hget] at hclosed
    simp [hnot] at hclosed

public theorem pc_add_one_toNat {P : Prog} {pc : USize}
    (hlt : pc.toNat < P.code.size) (hcsz : P.code.size < 2 ^ 32) :
    (pc + 1).toNat = pc.toNat + 1 := by
  have h32 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := USize.le_size
  have hlt1 : 1 < 2 ^ System.Platform.numBits := by omega
  have hltp : pc.toNat + 1 < 2 ^ System.Platform.numBits := by
    have hpc : pc.toNat < USize.size := pc.toBitVec.isLt
    omega
  have h1 : (1 : USize).toNat = 1 := by
    rw [USize.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  rw [USize.toNat_add, h1, Nat.mod_eq_of_lt]
  simpa [USize.size] using hltp

end LeanQbe.T.FastInterp
