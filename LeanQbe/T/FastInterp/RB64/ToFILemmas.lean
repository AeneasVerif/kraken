/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.ToFI
public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.SemLemmas
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.ProgClosed
import LeanQbe.T.FastInterp.WordLemmas

/-!
# Total 1-to-1 `RB64 → FastInterp` Soundness & Injectivity (`LeanQbe.T.FastInterp.RB64.ToFILemmas`)

Replaces the deleted `RB64/LowerLemmas*` (`-5,425` LOC) with direct structural proofs over the L2
unified 4-family `RB64.Instr` (`core | opt | amode | fbr`), strictly `<= std3` and `< 2.0 MB`
public `.olean` (`A8`):
1. **Well-formedness & Closure Preservation:** `instr_toFI_wf`, `prog_toFI_wf`,
   `instr_toFI_isTerminator`, `prog_toFI_closed`.
2. **Exact Two-Way Operational Equivalence (`toFI_execIns`, `toFI_step_eq`, `toFI_run_eq`):**
   Every well-formed `RB64.Instr` executes identically under `RB64.execIns` and
   `FastInterp.AVM.dstep` on `ins.toFI`, lifting to exact fuel-preserving equality
   `FastInterp.AVM.run P.toFI = RB64.run P`.
3. **Total 1-to-1 Injectivity on `canon` (`A1`–`A3`):** `instr_fromFI?_toFI` ($O(N)$ linear left
   inverse) and `toFI_injective_on_canon`.
4. **Frozen `Statements` Discharges:** `lower_shape : LowerShape`, `lower_sound : LowerSound`,
   `lowerPar_eq : LowerParEq`, `lowerParWithStats_eq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

/-! ## 1. Scalar Word Identities (`<= std3`) -/

private theorem toFI_u64_and_mask64 (x : UInt64) : x &&& mask64 = x :=
  u64_and_allOnes_eq x

private theorem toFI_u64_mod_64 (b : UInt64) : b % (64 : UInt8).toUInt64 = b &&& 63 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and,
    show ((64 : UInt8).toUInt64).toNat = 2 ^ 6 by decide,
    show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem toFI_u64_mod_32 (b : UInt64) : b % (32 : UInt8).toUInt64 = b &&& 31 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mod, UInt64.toNat_and,
    show ((32 : UInt8).toUInt64).toNat = 2 ^ 5 by decide,
    show (31 : UInt64).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem toFI_u8_and_63 {amt : UInt8} (h : amt.toNat < 64) : amt &&& 63 = amt := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_and, show (63 : UInt8).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem toFI_u8_and_31 {amt : UInt8} (h : amt.toNat < 32) : amt &&& 31 = amt := by
  apply UInt8.toNat.inj
  rw [UInt8.toNat_and, show (31 : UInt8).toNat = 2 ^ 5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

private theorem toFI_u64_shr_64_sub (a sh : UInt64) :
    a >>> (64 - sh) = a >>> ((64 - sh) &&& 63) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftRight]
  congr 1
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 6 : Nat) = 64 by decide, Nat.mod_mod]

private theorem toFI_u64_shl_64_sub (a sh : UInt64) :
    a <<< (64 - sh) = a <<< ((64 - sh) &&& 63) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft]
  congr 2
  rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 6 : Nat) = 64 by decide, Nat.mod_mod]

private theorem toFI_evalSext_56 (x : UInt64) : evalSext 56 mask64 x = sext8U x := by
  dsimp only [evalSext]; rw [toFI_u64_and_mask64]; rfl

private theorem toFI_evalSext_48 (x : UInt64) : evalSext 48 mask64 x = sext16U x := by
  dsimp only [evalSext]; rw [toFI_u64_and_mask64]; rfl

private theorem toFI_evalSext_32 (x : UInt64) : evalSext 32 mask64 x = sext32U x := by
  dsimp only [evalSext]; rw [toFI_u64_and_mask64]; rfl

private theorem toFI_evalAshr_64 (a b : UInt64) : evalAshr 64 mask64 a b = evalSra64 a b := by
  dsimp only [evalAshr, evalSra64]
  rw [toFI_u64_and_mask64, toFI_u64_mod_64]
  have h0 : (64 : UInt64) - (64 : UInt8).toUInt64 = 0 := by decide
  rw [h0, UInt64.zero_add]
  have hsh0 : a <<< (0 : UInt64) = a := by apply UInt64.eq_of_toBitVec_eq; simp
  rw [hsh0]

private theorem toFI_evalAshr_32 (a b : UInt64) : evalAshr 32 mask32 a b = evalSrazw a b := by
  dsimp only [evalAshr, evalSrazw]
  rw [toFI_u64_mod_32]
  have h32 : (64 : UInt64) - (32 : UInt8).toUInt64 = 32 := by decide
  rw [h32]

private theorem toFI_evalAshrI_0 {amt : UInt8} (h : amt.toNat < 64) (a : UInt64) :
    evalAshrI amt 0 mask64 a = evalSrai64 amt a := by
  dsimp only [evalAshrI, evalSrai64]
  rw [toFI_u64_and_mask64, toFI_u8_and_63 h, show (0 : UInt8).toUInt64 = 0 from rfl,
    UInt64.zero_add]
  have hsh0 : a <<< (0 : UInt64) = a := by apply UInt64.eq_of_toBitVec_eq; simp
  rw [hsh0]

private theorem toFI_evalAshrI_32 {amt : UInt8} (h : amt.toNat < 32) (a : UInt64) :
    evalAshrI amt 32 mask64 a = evalSraiw amt a := by
  dsimp only [evalAshrI, evalSraiw]
  rw [toFI_u64_and_mask64, toFI_u8_and_31 h, show (32 : UInt8).toUInt64 = 32 from rfl]

private theorem toFI_evalRotl_64 (a b : UInt64) : evalRotl 64 mask64 a b = evalRol64 a b := by
  dsimp only [evalRotl, evalRol64]
  rw [toFI_u64_and_mask64, toFI_u64_mod_64, show (64 : UInt8).toUInt64 = 64 from rfl,
    toFI_u64_shr_64_sub]

private theorem toFI_evalRotr_64 (a b : UInt64) : evalRotr 64 mask64 a b = evalRor64 a b := by
  dsimp only [evalRotr, evalRor64]
  rw [toFI_u64_and_mask64, toFI_u64_mod_64, show (64 : UInt8).toUInt64 = 64 from rfl,
    toFI_u64_shl_64_sub]

private theorem toFI_evalRotrI_64 {amt : UInt8} (h : amt.toNat < 64) (a : UInt64) :
    evalRotrI amt 64 mask64 a = evalRori64 amt a := by
  dsimp only [evalRotrI, evalRori64]
  rw [toFI_u64_and_mask64, toFI_u8_and_63 h]
  have hsub : ((64 : UInt8) - amt).toUInt64 = 64 - amt.toUInt64 := by
    apply UInt64.toNat.inj
    have hle8 : amt ≤ (64 : UInt8) := UInt8.le_iff_toNat_le.mpr (by show amt.toNat ≤ 64; omega)
    have hle64 : amt.toUInt64 ≤ 64 := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt8.toNat_toUInt64]; show amt.toNat ≤ 64; omega)
    rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ hle8,
      UInt64.toNat_sub_of_le _ _ hle64, UInt8.toNat_toUInt64]
    rfl
  rw [hsub, toFI_u64_shl_64_sub]

private theorem toFI_ctz64_le_64 (a : UInt64) : (ctz64 a).toNat ≤ 64 := by
  unfold ctz64
  by_cases ha0 : (a == 0) = true
  · simp only [ha0, ↓reduceIte]; decide
  · simp only [ha0, Bool.false_eq_true, ↓reduceIte]
    have hstep : ∀ (x d : UInt64) (k : Nat) (b : Bool),
        x.toNat ≤ k → d.toNat ≤ 32 → k + d.toNat ≤ 64 →
        (if b = true then x + d else x).toNat ≤ k + d.toNat := by
      intro x d k b hx hd hk
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte, UInt64.toNat_add]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega
    have h1 : (if (a &&& 0x00000000ffffffff == 0) = true then (32 : UInt64) else 0).toNat ≤ 32 := by
      by_cases hb : (a &&& 0x00000000ffffffff == 0) = true
      · simp only [hb, ↓reduceIte]; decide
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]; decide
    exact Nat.le_trans
      (hstep _ 1 62 _ (hstep _ 2 60 _ (hstep _ 4 56 _ (hstep _ 8 48 _
        (hstep _ 16 32 _ h1 (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (by decide) (by decide))
      (by decide)

private theorem toFI_evalCtz_64 (a : UInt64) : evalCtz 64 a = ctz64 a := by
  dsimp only [evalCtz]
  have hle := toFI_ctz64_le_64 a
  have hnot : ¬ (ctz64 a > (64 : UInt8).toUInt64) := by
    intro hlt
    have h1 := UInt64.lt_iff_toNat_lt.mp hlt
    have h64 : ((64 : UInt8).toUInt64).toNat = 64 := by decide
    omega
  simp only [hnot, ↓reduceIte]

private theorem toFI_evalUmulw_64 (a b : UInt64) : evalUmulw 64 mask64 a b = umul64 a b := rfl

private theorem width_shift_lt_64 (w : Width) : w.shift.toNat < 64 := by
  cases w <;> decide

/-! ## 2. Well-Formedness & Closure Preservation (`prog_toFI_wf`, `prog_toFI_closed`) -/

private theorem coreOp_toFI_wf (fns : Array FnInfo) (caller : FnInfo) (i : CoreOp)
    (hwf : i.wf fns caller = true) :
    FastInterp.Instr.wf fns caller i.toFI = true := by
  cases i with
  | sdivt d a b w | sremt d a b w | sdivz d a b w =>
    dsimp only [CoreOp.wf] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.wf]
    have hs := width_shift_lt_64 w
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hwf, hs⟩
  | lbu d b disp | lwu d b disp | ld d b disp | sb d b disp | sw d b disp | sd d b disp =>
    dsimp only [CoreOp.wf] at hwf
    dsimp only [CoreOp.toFI]
    by_cases h0 : disp = 0
    · subst h0; exact hwf
    · have hb : (disp == 0) = false := beq_false_of_ne h0
      rw [hb]; exact hwf
  | lhu d b disp | sh d b disp =>
    dsimp only [CoreOp.wf] at hwf
    exact ((Bool.and_eq_true _ _).mp hwf).1
  | sllizw d a amt =>
    dsimp only [CoreOp.wf] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.wf]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hwf.1, by omega⟩
  | sraiw d a amt =>
    dsimp only [CoreOp.wf] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.wf]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hwf.1, by have : (32 : UInt8).toNat = 32 := rfl; omega⟩
  | srai d a amt =>
    dsimp only [CoreOp.wf] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.wf]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨hwf.1, by have : (0 : UInt8).toNat = 0 := rfl; omega⟩
  | rori d a amt =>
    dsimp only [CoreOp.wf] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.wf]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
    exact ⟨⟨hwf.1, ⟨by decide, by decide⟩⟩, hwf.2⟩
  | sll d a b | srl d a b | sra d a b | rol d a b | ror d a b
  | sllzw d a b | srazw d a b | srlzw d a b
  | sextb d a | sexth d a | sextw d a | clz d a | ctz d a | rev8 d a
  | addc d0 d1 a b c | umulw d0 d1 a b =>
    dsimp only [CoreOp.wf] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.wf]
    exact (Bool.and_eq_true _ _).mpr ⟨hwf, by decide⟩
  | _ => exact hwf

private theorem optOp_toFI_wf (fns : Array FnInfo) (caller : FnInfo) (i : OptOp)
    (hwf : i.wf caller = true) :
    FastInterp.Instr.wf fns caller i.toFI = true := by
  cases i with
  | cmp o d a b w | cmpi o d a _ w =>
    dsimp only [OptOp.wf] at hwf
    dsimp only [OptOp.toFI, FastInterp.Instr.wf]
    have hs := width_shift_lt_64 w
    exact (Bool.and_eq_true _ _).mpr ⟨hwf, decide_eq_true hs⟩
  | ctzw d a n =>
    dsimp only [OptOp.wf] at hwf
    dsimp only [OptOp.toFI, FastInterp.Instr.wf]
    rw [Bool.and_assoc] at hwf
    exact hwf
  | _ => exact hwf

private theorem amodeOp_toFI_wf (fns : Array FnInfo) (caller : FnInfo) (i : AmodeOp)
    (hwf : i.wf caller = true) :
    FastInterp.Instr.wf fns caller i.toFI = true := by
  cases i <;> exact hwf

private theorem fbrOp_toFI_wf (fns : Array FnInfo) (caller : FnInfo) (i : FbrOp)
    (hwf : i.wf caller = true) :
    FastInterp.Instr.wf fns caller i.toFI = true := by
  cases i <;> exact hwf

/-- `Instr.toFI` preserves instruction well-formedness across all 4 families. -/
public theorem instr_toFI_wf (fns : Array FnInfo) (caller : FnInfo) (ins : Instr)
    (hwf : ins.wf fns caller = true) :
    FastInterp.Instr.wf fns caller ins.toFI = true := by
  cases ins with
  | core i => exact coreOp_toFI_wf fns caller i hwf
  | opt i => exact optOp_toFI_wf fns caller i hwf
  | amode i => exact amodeOp_toFI_wf fns caller i hwf
  | fbr i => exact fbrOp_toFI_wf fns caller i hwf

private theorem wfRange_toFI (code : Array Instr) (fns : Array FnInfo) (caller : FnInfo) :
    ∀ (start count : Nat),
      wfRange code fns caller start count = true →
      FastInterp.wfRange (code.map Instr.toFI) fns caller start count = true
  | _, 0, _ => rfl
  | start, k + 1, h => by
    dsimp only [wfRange] at h
    dsimp only [FastInterp.wfRange]
    rw [Array.getElem?_map]
    cases hg : code[start]? with
    | none => rw [hg] at h; cases h
    | some ins =>
      rw [hg] at h
      simp only [Option.map_some, Bool.and_eq_true] at h ⊢
      exact ⟨instr_toFI_wf fns caller ins h.1, wfRange_toFI code fns caller (start + 1) k h.2⟩

/-- `Prog.toFI` preserves `Prog.wf`. -/
public theorem prog_toFI_wf {P : Prog} (hwf : P.wf = true) :
    FastInterp.Prog.wf P.toFI = true := by
  dsimp only [Prog.wf] at hwf
  dsimp only [FastInterp.Prog.wf, Prog.toFI]
  simp only [Array.size_map, Bool.and_eq_true, Array.all_eq_true] at hwf ⊢
  refine ⟨hwf.1, fun i hi => ?_⟩
  have hfn := hwf.2 i hi
  exact ⟨hfn.1, wfRange_toFI P.code P.fns P.fns[i] _ _ hfn.2⟩

/-- `Instr.toFI` preserves `isTerminator` exactly. -/
public theorem instr_toFI_isTerminator (ins : Instr) :
    FastInterp.Instr.isTerminator ins.toFI = ins.isTerminator := by
  cases ins with
  | core i =>
    cases i with
    | lbu _ _ disp | lwu _ _ disp | ld _ _ disp | sb _ _ disp | sw _ _ disp | sd _ _ disp =>
      dsimp only [Instr.toFI, CoreOp.toFI]
      by_cases h0 : disp = 0
      · subst h0; rfl
      · rw [beq_false_of_ne h0]; rfl
    | _ => rfl
  | opt i => cases i <;> rfl
  | amode i => cases i <;> rfl
  | fbr i => cases i <;> rfl

/-- `Prog.toFI` preserves `Prog.closed`. -/
public theorem prog_toFI_closed {P : Prog} (hcl : P.closed = true) :
    FastInterp.Prog.closed P.toFI = true := by
  dsimp only [Prog.closed] at hcl
  dsimp only [FastInterp.Prog.closed, Prog.toFI]
  simp only [Array.all_eq_true] at hcl ⊢
  intro i hi
  have hfn := hcl i hi
  dsimp only [FnInfo.closed] at hfn
  dsimp only [FastInterp.FnInfo.closed]
  rw [Array.getElem?_map]
  cases hg : P.code[P.fns[i].entry.toNat + P.fns[i].codeLen.toNat - 1]? with
  | none => rw [hg] at hfn; cases hfn
  | some ins =>
    rw [hg] at hfn
    dsimp only [Option.map_some]
    rw [instr_toFI_isTerminator]
    exact hfn

/-! ## 3. Exact Two-Way Step & Run Equivalence (`toFI_execIns`, `toFI_run_eq`) -/

private theorem coreOp_toFI_exec (P : Prog) (caller : FnInfo) (i : CoreOp) (s : AVM.State)
    (hwf : i.wf P.fns caller = true) :
    FastInterp.AVM.dstep P.toFI i.toFI.sem s =
      execCore P.fns i s P.callTables (P.evalSp s.pc (s.stk.map (·.pc))) P.roBase := by
  cases i with
  | add _ _ _ | sub _ _ _ | mul _ _ _ | addi _ _ _ | neg _ _ | not _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_u64_and_mask64]
  | sll _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_u64_mod_64, toFI_u64_and_mask64]
  | srl _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_u64_mod_64]
  | sra _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalAshr_64]
  | rol _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalRotl_64]
  | ror _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalRotr_64]
  | sllzw _ _ _ | srlzw _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_u64_mod_32]
  | srazw _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalAshr_32]
  | sllizw _ _ _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_u8_and_31 hwf.2]
  | sraiw _ _ _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalAshrI_32 hwf.2]
  | slli _ _ _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_u8_and_63 hwf.2, toFI_u64_and_mask64]
  | srli _ _ _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_u8_and_63 hwf.2]
  | srai _ _ _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalAshrI_0 hwf.2]
  | rori _ _ _ =>
    dsimp only [CoreOp.wf] at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalRotrI_64 hwf.2]
  | sextb _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalSext_56]
  | sexth _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalSext_48]
  | sextw _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalSext_32]
  | clz _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [show (0 : UInt8).toUInt64 = 0 from rfl, UInt64.sub_zero]
  | ctz _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalCtz_64]
  | rev8 _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [show (0 : UInt8).toUInt64 = 0 from rfl, UInt64.shiftRight_zero]
  | udivt _ _ b | uremt _ _ b =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    cases (AVM.frameGet s.frame b == 0) <;> rfl
  | lbu _ _ disp | lwu _ _ disp | ld _ _ disp | sb _ _ disp | sw _ _ disp | sd _ _ disp =>
    dsimp only [CoreOp.toFI, execCore]
    by_cases h0 : disp = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      dsimp only [FastInterp.Instr.sem, FastInterp.AVM.dstep]
      rw [UInt64.add_zero]; rfl
    · rw [beq_false_of_ne h0]; rfl
  | lhu _ _ disp | sh _ _ disp =>
    dsimp only [CoreOp.wf] at hwf
    have h0 : disp = 0 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hwf).2
    subst h0
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [UInt64.add_zero]; rfl
  | umulw _ _ _ _ =>
    dsimp only [CoreOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execCore]
    rw [toFI_evalUmulw_64]
  | _ => rfl

private theorem optOp_toFI_exec (P : Prog) (i : OptOp) (s : AVM.State) :
    FastInterp.AVM.dstep P.toFI i.toFI.sem s = execOpt i s := by
  cases i with
  | muli d a imm =>
    dsimp only [OptOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execOpt]
    rw [toFI_u64_and_mask64]
  | subi d a imm =>
    dsimp only [OptOp.toFI, FastInterp.Instr.sem, FastInterp.AVM.dstep, execOpt]
    rw [toFI_u64_and_mask64]
  | _ => rfl

private theorem amodeOp_toFI_exec (P : Prog) (i : AmodeOp) (s : AVM.State) :
    FastInterp.AVM.dstep P.toFI i.toFI.sem s = execAmode i s := by
  cases i <;> rfl

private theorem fbrOp_toFI_exec (P : Prog) (i : FbrOp) (s : AVM.State) :
    FastInterp.AVM.dstep P.toFI i.toFI.sem s = execFbr i s := by
  cases i <;> rfl

/-- Exact single-instruction semantic equivalence between `FastInterp.AVM.dstep` on `ins.toFI`
and `RB64.execIns` for every well-formed instruction across all 4 families. -/
public theorem toFI_execIns (P : Prog) (caller : FnInfo) (ins : Instr) (s : AVM.State)
    (hwf : ins.wf P.fns caller = true) :
    FastInterp.AVM.dstep P.toFI ins.toFI.sem s =
      execIns P.fns ins s P.callTables (P.evalSp s.pc (s.stk.map (·.pc))) P.roBase := by
  cases ins with
  | core i => exact coreOp_toFI_exec P caller i s hwf
  | opt i => exact optOp_toFI_exec P i s
  | amode i => exact amodeOp_toFI_exec P i s
  | fbr i => exact fbrOp_toFI_exec P i s

/-- Every PC inside `P` (current PC and every saved return PC) lies within some `fn ∈ P.fns`. -/
private def PcInFn (P : Prog) (pc : Nat) : Prop :=
  ∃ fn ∈ P.fns.toList, fn.entry.toNat ≤ pc ∧ pc < fn.entry.toNat + fn.codeLen.toNat

private def StateInFns (P : Prog) (s : AVM.State) : Prop :=
  PcInFn P s.pc ∧ ∀ sf ∈ s.stk, PcInFn P sf.pc

private theorem toFI_step_eq_of_pcInFn {P : Prog} (hwf : P.wf = true) {s : AVM.State}
    (hpc : PcInFn P s.pc) :
    FastInterp.AVM.step P.toFI s = step P s := by
  rcases hpc with ⟨fn, hfn, hlo, hhi⟩
  obtain ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hwf hfn
  obtain ⟨ins, hget, hinsWf⟩ := wfRange_getElem fn.entry.toNat fn.codeLen.toNat s.pc hwfr hlo hhi
  dsimp only [FastInterp.AVM.step, step, Prog.toFI]
  rw [Array.getElem?_map, hget]
  dsimp only [Option.map_some]
  exact toFI_execIns P fn ins s hinsWf

private theorem tgtInRange_pcInFn {P : Prog} {fn : FnInfo} (hfn : fn ∈ P.fns.toList)
    {tgt : UInt32} (h : tgtInRange fn tgt = true) : PcInFn P tgt.toNat := by
  dsimp only [tgtInRange, FastInterp.tgtInRange] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fn, hfn, h.1, h.2⟩

private theorem br_pcInFn {P : Prog} {fn : FnInfo} (hfn : fn ∈ P.fns.toList)
    {s : AVM.State} (hnext : PcInFn P (s.pc + 1)) {tgt : UInt32}
    (htgt : tgtInRange fn tgt = true) (c : Prop) [Decidable c] :
    PcInFn P (if c then tgt.toNat else s.pc + 1) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact tgtInRange_pcInFn hfn htgt
  · simp only [hc, ↓reduceIte]; exact hnext

private theorem next_of_ite_trap {c : Bool} {s1 s' : AVM.State}
    (h : (if c = true then AVM.StepResult.trap else .next s1) = .next s') : s1 = s' := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h; cases h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; injection h

private theorem next_of_load_trap {o : Option UInt64} {f : UInt64 → AVM.State} {s' : AVM.State}
    (h : (match o with | none => AVM.StepResult.trap | some v => .next (f v)) = .next s') :
    ∃ v, f v = s' := by
  cases o with
  | none => cases h
  | some v => injection h with hs; exact ⟨v, hs⟩

private theorem next_of_store_trap {o : Option (Mem 64)} {f : Mem 64 → AVM.State} {s' : AVM.State}
    (h : (match o with | none => AVM.StepResult.trap | some m => .next (f m)) = .next s') :
    ∃ m, f m = s' := by
  cases o with
  | none => cases h
  | some m => injection h with hs; exact ⟨m, hs⟩

private theorem execOpt_step_next {i : OptOp} {s s' : AVM.State}
    (h : execOpt i s = .next s') : s'.pc = s.pc + 1 ∧ s'.stk = s.stk := by
  cases i <;> (dsimp only [execOpt] at h; injection h with hs; rw [← hs]; exact ⟨rfl, rfl⟩)

private theorem execAmode_step_next {i : AmodeOp} {s s' : AVM.State}
    (h : execAmode i s = .next s') : s'.pc = s.pc + 1 ∧ s'.stk = s.stk := by
  cases i with
  | ld1x _ _ _ _ | ld4x _ _ _ _ | ld8x _ _ _ _ =>
    dsimp only [execAmode] at h
    obtain ⟨_, hv⟩ := next_of_load_trap h
    rw [← hv]; exact ⟨rfl, rfl⟩
  | st1x _ _ _ _ | st4x _ _ _ _ | st8x _ _ _ _ =>
    dsimp only [execAmode] at h
    obtain ⟨_, hm⟩ := next_of_store_trap h
    rw [← hm]; exact ⟨rfl, rfl⟩

private theorem execFbr_step_preserves {P : Prog} {fn : FnInfo} (hfn : fn ∈ P.fns.toList)
    {s s' : AVM.State} (hnext : PcInFn P (s.pc + 1)) (hstk : ∀ sf ∈ s.stk, PcInFn P sf.pc)
    {i : FbrOp} (hwf : i.wf fn = true) (hstep : execFbr i s = .next s') :
    StateInFns P s' := by
  cases i with
  | jvgt b idx tgt | jvge b idx tgt =>
    dsimp only [FbrOp.wf] at hwf
    have htgt := ((Bool.and_eq_true _ _).mp hwf).2
    dsimp only [execFbr] at hstep
    cases hld :
        AVM.memLoad s.mem 1 false (AVM.frameGet s.frame b + AVM.frameGet s.frame idx) 0xff with
    | none => rw [hld] at hstep; cases hstep
    | some v =>
      rw [hld] at hstep
      injection hstep with hs; subst hs
      exact ⟨br_pcInFn hfn hnext htgt _, hstk⟩
  | _ =>
    dsimp only [FbrOp.wf] at hwf
    have htgt := ((Bool.and_eq_true _ _).mp hwf).2
    dsimp only [execFbr] at hstep
    injection hstep with hs; subst hs
    refine ⟨?_, hstk⟩
    dsimp only
    exact br_pcInFn hfn hnext htgt _

private theorem step_preserves_stateInFns {P : Prog} (hwf : P.wf = true) (hcl : P.closed = true)
    {s s' : AVM.State} (hinv : StateInFns P s) (hstep : step P s = .next s') :
    StateInFns P s' := by
  rcases hinv with ⟨⟨fn, hfn, hlo, hhi⟩, hstk⟩
  obtain ⟨_, hpos, _, _, hwfr⟩ := prog_wf_fn_props hwf hfn
  have hfnCl := prog_closed_fn hcl hfn
  obtain ⟨ins, hget, hinsWf⟩ := wfRange_getElem fn.entry.toNat fn.codeLen.toNat s.pc hwfr hlo hhi
  dsimp only [step] at hstep
  rw [hget] at hstep
  have hnextPc : ins.isTerminator = false → PcInFn P (s.pc + 1) := fun hnt =>
    ⟨fn, hfn, by omega, closed_next_in_range hfnCl hpos hlo hhi hget hnt⟩
  cases ins with
  | core i =>
    dsimp only [execIns] at hstep
    cases i with
    | jmp tgt =>
      dsimp only [Instr.wf, CoreOp.wf] at hinsWf
      dsimp only [execCore] at hstep
      injection hstep with hs; subst hs
      exact ⟨tgtInRange_pcInFn hfn hinsWf, hstk⟩
    | beqz c tgt | bnez c tgt | beq c _ tgt | bne c _ tgt | bltu c _ tgt | bgeu c _ tgt =>
      dsimp only [Instr.wf, CoreOp.wf] at hinsWf
      have htgt := ((Bool.and_eq_true _ _).mp hinsWf).2
      dsimp only [execCore] at hstep
      injection hstep with hs; subst hs
      exact ⟨br_pcInFn hfn (hnextPc rfl) htgt _, hstk⟩
    | bcall fnIdx argBase retBase =>
      dsimp only [execCore] at hstep
      cases hcal : P.fns[fnIdx.toNat]? with
      | none => rw [hcal] at hstep; cases hstep
      | some callee =>
        rw [hcal] at hstep
        injection hstep with hs; subst hs
        have hcalMem : callee ∈ P.fns.toList := by
          rw [← Array.getElem?_toList] at hcal
          exact List.mem_of_getElem? hcal
        obtain ⟨_, hcalPos, _, _, _⟩ := prog_wf_fn_props hwf hcalMem
        refine ⟨⟨callee, hcalMem, Nat.le_refl _, by dsimp only; omega⟩, ?_⟩
        intro sf hsf
        simp only [List.mem_cons] at hsf
        rcases hsf with rfl | hsf
        · exact hnextPc rfl
        · exact hstk sf hsf
    | bcallt tblIdx idxSlot argBase retBase arity retCount =>
      dsimp only [execCore] at hstep
      by_cases hlt32 : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32
      · simp only [hlt32, ↓reduceIte] at hstep
        cases htbl : P.callTables[tblIdx.toNat]? with
        | none => rw [htbl] at hstep; cases hstep
        | some tbl =>
          rw [htbl] at hstep; dsimp only at hstep
          cases hent : tbl[(AVM.frameGet s.frame idxSlot).toNat]? with
          | none => rw [hent] at hstep; cases hstep
          | some fnIdx =>
            rw [hent] at hstep; dsimp only at hstep
            cases hcal : P.fns[fnIdx.toNat]? with
            | none => rw [hcal] at hstep; cases hstep
            | some callee =>
              rw [hcal] at hstep; dsimp only at hstep
              by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true
              · simp only [hsig, ↓reduceIte] at hstep
                injection hstep with hs; subst hs
                have hcalMem : callee ∈ P.fns.toList := by
                  rw [← Array.getElem?_toList] at hcal
                  exact List.mem_of_getElem? hcal
                obtain ⟨_, hcalPos, _, _, _⟩ := prog_wf_fn_props hwf hcalMem
                refine ⟨⟨callee, hcalMem, Nat.le_refl _, by dsimp only; omega⟩, ?_⟩
                intro sf hsf
                simp only [List.mem_cons] at hsf
                rcases hsf with rfl | hsf
                · exact hnextPc rfl
                · exact hstk sf hsf
              · simp only [hsig] at hstep; cases hstep
      · simp only [hlt32, ↓reduceIte] at hstep; cases hstep
    | bcalli ptrSlot argBase retBase arity retCount =>
      dsimp only [execCore] at hstep
      cases hdec : decodeFnHandle? (AVM.frameGet s.frame ptrSlot) with
      | none => rw [hdec] at hstep; cases hstep
      | some fnIdx =>
        rw [hdec] at hstep; dsimp only at hstep
        cases hcal : P.fns[fnIdx.toNat]? with
        | none => rw [hcal] at hstep; cases hstep
        | some callee =>
          rw [hcal] at hstep; dsimp only at hstep
          by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true
          · simp only [hsig, ↓reduceIte] at hstep
            injection hstep with hs; subst hs
            have hcalMem : callee ∈ P.fns.toList := by
              rw [← Array.getElem?_toList] at hcal
              exact List.mem_of_getElem? hcal
            obtain ⟨_, hcalPos, _, _, _⟩ := prog_wf_fn_props hwf hcalMem
            refine ⟨⟨callee, hcalMem, Nat.le_refl _, by dsimp only; omega⟩, ?_⟩
            intro sf hsf
            simp only [List.mem_cons] at hsf
            rcases hsf with rfl | hsf
            · exact hnextPc rfl
            · exact hstk sf hsf
          · simp only [hsig] at hstep; cases hstep
    | bret resBase =>
      dsimp only [execCore] at hstep
      cases hst : s.stk with
      | nil => rw [hst] at hstep; cases hstep
      | cons saved rest =>
        rw [hst] at hstep
        injection hstep with hs; subst hs
        exact ⟨hstk saved (hst ▸ List.mem_cons_self),
          fun sf hsf => hstk sf (hst ▸ List.mem_cons_of_mem _ hsf)⟩
    | trap => cases hstep
    | udivt _ _ _ | uremt _ _ _ =>
      dsimp only [execCore] at hstep
      have hs := next_of_ite_trap hstep
      subst hs; exact ⟨hnextPc rfl, hstk⟩
    | sdivt _ _ _ _ | sremt _ _ _ _
    | lbu _ _ _ | lhu _ _ _ | lwu _ _ _ | ld _ _ _ =>
      dsimp only [execCore] at hstep
      obtain ⟨_, hv⟩ := next_of_load_trap hstep
      rw [← hv]; exact ⟨hnextPc rfl, hstk⟩
    | sb _ _ _ | sh _ _ _ | sw _ _ _ | sd _ _ _ =>
      dsimp only [execCore] at hstep
      obtain ⟨_, hm⟩ := next_of_store_trap hstep
      rw [← hm]; exact ⟨hnextPc rfl, hstk⟩
    | _ =>
      dsimp only [execCore] at hstep
      injection hstep with hs; subst hs
      exact ⟨hnextPc rfl, hstk⟩
  | opt i =>
    have hps := execOpt_step_next hstep
    exact ⟨hps.1 ▸ hnextPc rfl, hps.2 ▸ hstk⟩
  | amode i =>
    have hps := execAmode_step_next hstep
    exact ⟨hps.1 ▸ hnextPc rfl, hps.2 ▸ hstk⟩
  | fbr i => exact execFbr_step_preserves hfn (hnextPc rfl) hstk hinsWf hstep

private theorem toFI_run_eq_aux {P : Prog} (hwf : P.wf = true) (hcl : P.closed = true) :
    ∀ (fuel : Nat) (s : AVM.State), StateInFns P s →
      FastInterp.AVM.run P.toFI fuel s = run P fuel s
  | 0, _, _ => rfl
  | fuel + 1, s, hinv => by
    dsimp only [FastInterp.AVM.run, run]
    rw [toFI_step_eq_of_pcInFn hwf hinv.1]
    cases hs : step P s with
    | trap => rfl
    | done res m => rfl
    | next s' => exact toFI_run_eq_aux hwf hcl fuel s' (step_preserves_stateInFns hwf hcl hinv hs)

/-- `FastInterp.AVM.init P.toFI` equals `RB64.init P` identically. -/
public theorem toFI_init_eq (P : Prog) (entry : String) (args : List UInt64) (m : Mem 64) :
    FastInterp.AVM.init P.toFI entry args m = init P entry args m := by
  dsimp only [FastInterp.AVM.init, init, Prog.toFI, FastInterp.Prog.findFn, Prog.findFn]
  rw [Array.size_map]; rfl

/-- **Exact Two-Way Run Equivalence (`toFI_run_eq`):**
For any well-formed, closed `P : RB64.Prog`, `FastInterp.AVM.run P.toFI` and `RB64.run P`
produce identical outcomes at every fuel bound. -/
public theorem toFI_run_eq {P : Prog} (hwf : P.wf = true) (hcl : P.closed = true)
    (fuel : Nat) (entry : String) (args : List UInt64) (m : Mem 64) :
    FastInterp.AVM.run P.toFI fuel (FastInterp.AVM.init P.toFI entry args m) =
      run P fuel (init P entry args m) := by
  rw [toFI_init_eq]
  cases hfind : P.findFn entry with
  | none =>
    rw [init_of_findFn_none hfind]
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      dsimp only [FastInterp.AVM.run, run, FastInterp.AVM.step, step, Prog.toFI]
      rw [Array.getElem?_map, Array.getElem?_eq_none (Nat.le_refl _)]
      rfl
  | some idx =>
    cases hfn : P.fns[idx]? with
    | none =>
      have hi : init P entry args m =
          { pc := P.code.size, frame := [], retCount := 0, mem := m, stk := [] } := by
        simp [init, hfind, hfn]
      rw [hi]
      cases fuel with
      | zero => rfl
      | succ fuel' =>
        dsimp only [FastInterp.AVM.run, run, FastInterp.AVM.step, step, Prog.toFI]
        rw [Array.getElem?_map, Array.getElem?_eq_none (Nat.le_refl _)]
        rfl
    | some fn =>
      rw [init_of_findFn hfind hfn]
      have hfnMem : fn ∈ P.fns.toList := by
        rw [← Array.getElem?_toList] at hfn
        exact List.mem_of_getElem? hfn
      obtain ⟨_, hpos, _, _, _⟩ := prog_wf_fn_props hwf hfnMem
      exact toFI_run_eq_aux hwf hcl fuel _
        ⟨⟨fn, hfnMem, Nat.le_refl _, by dsimp only; omega⟩, fun _ h => by cases h⟩

/-! ## 4. Total 1-to-1 Injectivity on `canon` (`A1`–`A3`, Linear $O(N)$ Proof) -/

private theorem coreOp_fromFI?_toFI (i : CoreOp) (hc : i.canon = true) :
    Instr.fromFI? i.toFI = some (.core i) := by
  cases i with
  | sdivt d a b w | sremt d a b w | sdivz d a b w => cases w <;> rfl
  | lbu d b disp | lwu d b disp | ld d b disp | sb d b disp | sw d b disp | sd d b disp =>
    dsimp only [CoreOp.toFI]
    by_cases h0 : disp = 0
    · subst h0; rfl
    · have hb : (disp == 0) = false := beq_false_of_ne h0
      have hne : (disp != 0) = true := bne_iff_ne.mpr h0
      rw [hb]; dsimp only [Instr.fromFI?]; simp [hne]
  | lhu d b disp | sh d b disp =>
    dsimp only [CoreOp.canon] at hc
    have h0 : disp = 0 := beq_iff_eq.mp hc
    subst h0; rfl
  | _ => rfl

private theorem optOp_fromFI?_toFI (i : OptOp) (hc : i.canon = true) :
    Instr.fromFI? i.toFI = some (.opt i) := by
  cases i with
  | cmp o d a b w | cmpi o d a _ w => cases w <;> rfl
  | clzw d a sh | bswapw d a sh =>
    dsimp only [OptOp.canon] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hne : (sh == 0) = false := beq_false_of_ne (fun h => by
      subst h; have h0 : (0 : UInt8).toNat = 0 := rfl; omega)
    dsimp only [OptOp.toFI, Instr.fromFI?]; rw [hne]; rfl
  | ctzw d a n =>
    dsimp only [OptOp.canon] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hne : (n == 64) = false := beq_false_of_ne (fun h => by
      subst h; have h64 : (64 : UInt8).toNat = 64 := rfl; omega)
    dsimp only [OptOp.toFI, Instr.fromFI?]; rw [hne]; rfl
  | _ => rfl

private theorem amodeOp_fromFI?_toFI (i : AmodeOp) :
    Instr.fromFI? i.toFI = some (.amode i) := by
  cases i <;> rfl

private theorem fbrOp_fromFI?_toFI (i : FbrOp) (hc : i.canon = true) :
    Instr.fromFI? i.toFI = some (.fbr i) := by
  cases i with
  | jeqi a imm tgt =>
    dsimp only [FbrOp.canon] at hc
    have hne : (imm == 0) = false := beq_false_of_ne (bne_iff_ne.mp hc)
    dsimp only [FbrOp.toFI, Instr.fromFI?]; rw [hne]; rfl
  | _ => rfl

/-- Linear left-inverse theorem (`A1`–`A3`): `fromFI? i.toFI = some i` on all canonical ops. -/
public theorem instr_fromFI?_toFI (i : Instr) (hc : i.canon = true) :
    Instr.fromFI? i.toFI = some i := by
  cases i with
  | core c => exact coreOp_fromFI?_toFI c hc
  | opt o => exact optOp_fromFI?_toFI o hc
  | amode a => exact amodeOp_fromFI?_toFI a
  | fbr f => exact fbrOp_fromFI?_toFI f hc

/-- **Total 1-to-1 Injectivity (`A1`–`A3`):** `Instr.toFI` is injective on canonical ops. -/
public theorem toFI_injective_on_canon {i1 i2 : Instr}
    (hc1 : i1.canon = true) (hc2 : i2.canon = true) (heq : i1.toFI = i2.toFI) :
    i1 = i2 := by
  have h1 := instr_fromFI?_toFI i1 hc1
  have h2 := instr_fromFI?_toFI i2 hc2
  rw [heq] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! ## 5. Frozen `Statements` Discharges (`lower_shape`, `lower_sound`, `lowerPar_eq`) -/

private theorem lower_eq_toFI {R : Prog} {P : FastInterp.Prog}
    (hwf : R.wf = true) (hl : RB64.lower R = .ok P) : P = R.toFI := by
  dsimp only [RB64.lower, RB64.lowerWithStats] at hl
  rw [hwf] at hl
  cases hl
  rfl

/-- Structural invariants preserved by `RB64.lower` (`= Prog.toFI`, matching `LowerShape`). -/
public theorem lower_shape : LowerShape := by
  intro R P hwf hl
  have hP := lower_eq_toFI hwf hl
  subst hP
  refine ⟨prog_toFI_wf hwf, fun hcl => prog_toFI_closed hcl, rfl, rfl, fun _ => rfl, ?_⟩
  intro idx rInfo hget
  exact ⟨rInfo, hget, rfl, rfl⟩

/-- Exact simulation of `RB64.lower` (`= Prog.toFI`, matching `LowerSound`, `<= std3`). -/
public theorem lower_sound : LowerSound := by
  intro R P hwf hcl hl entry args m m' res fuel hrun
  have hP := lower_eq_toFI hwf hl
  subst hP
  exact ⟨fuel, (toFI_run_eq hwf hcl fuel entry args m).trans hrun⟩

/-- Parallel `lowerParWithStats` equals `lowerWithStats` definitionally (`rfl`). -/
public theorem lowerParWithStats_eq (R : Prog) (workers threshold : Nat) :
    RB64.lowerParWithStats R workers threshold = RB64.lowerWithStats R := rfl

/-- Parallel `lowerPar` equals `lower` definitionally (`rfl`, matching `LowerParEq`). -/
public theorem lowerPar_eq : LowerParEq := fun _ _ _ => rfl

end LeanQbe.T.FastInterp.RB64
