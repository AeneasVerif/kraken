/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Program
public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0.Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsStepCall
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Pure `SfiWrapC0` Lemmas & Checker WP Proofs (`Accel/SfiWrapC0/ProofsBase`)

Architecture-free (`0` ISA imports, `framecalc.check true`, `<= std3`):
1. Shared pure wire-format, `emitMod`, `ModFits`, `JitModOk`, and `validModBytes_word_eq` lemmas.
2. FrameCalc WP proofs for the 6 linear-time validation & check functions:
   `sfi_build_fn_offs`, `sfi_instr_valid`, `sfi_guard_ok`, `sfi_jump_ok`,
   `sfi_module_ok`, and `sfi_emit_len`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure BitVec & `LQB0`/`SfiWrap` Characterization Lemmas -/

theorem decodeInstr0_eq (w : Nat) :
    decodeInstr0 w = Instr0.mk (w % 256) (w / 256 % 256) (w / 65536 % 256)
      (w / 16777216 % 256) (w / 4294967296 % 4294967296) := by
  change Instr0.mk (w % 256) (w >>> 8 % 256) (w >>> 16 % 256) (w >>> 24 % 256)
    (w >>> 32 % u32Mod) = _
  simp only [Nat.shiftRight_eq_div_pow]

theorem opKind_lt30 (op : Nat) (h : 30 ≤ op) : opKind op = .bad := by
  unfold opKind
  have h1 : Nat.ble op 2 = false :=
    Bool.eq_false_iff.mpr (fun h => by rw [Nat.ble_eq] at h; omega)
  have h2 : Nat.ble op 16 = false :=
    Bool.eq_false_iff.mpr (fun h => by rw [Nat.ble_eq] at h; omega)
  have h3 : Nat.ble op 19 = false :=
    Bool.eq_false_iff.mpr (fun h => by rw [Nat.ble_eq] at h; omega)
  have h4 : Nat.ble op 22 = false :=
    Bool.eq_false_iff.mpr (fun h => by rw [Nat.ble_eq] at h; omega)
  obtain ⟨k, rfl⟩ : ∃ k, op = k + 30 := ⟨op - 30, by omega⟩
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte,
    show k + 30 - 23 = k + 7 by omega]

theorem ble_succ_eq (a b : Nat) : Nat.ble (a + 1) b = decide (a < b) := by
  cases h : Nat.ble (a + 1) b
  · have : ¬ Nat.ble (a + 1) b = true := by simp [h]
    rw [Nat.ble_eq] at this; simp; omega
  · have := Nat.ble_eq.mp h; simp; omega

theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · have : ¬ Nat.ble a b = true := by simp [h]
    rw [Nat.ble_eq] at this; simp; omega
  · have := Nat.ble_eq.mp h; simp; omega

theorem beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · have := Nat.ne_of_beq_eq_false h; simp; omega
  · have := Nat.eq_of_beq_eq_true h; simp; omega

theorem instrValidRaw_char (fns : List FlatFn0) (fn : FlatFn0) (ins : Instr0) :
    instrValidRaw fns fn ins =
      if ins.op ≤ 1 then decide (ins.dst < fn.numRegs)
      else if ins.op = 2 then decide (ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs)
      else if ins.op ≤ 16 then
        decide (ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs ∧ ins.src2 < fn.numRegs)
      else if ins.op ≤ 19 then decide (ins.dst < fn.numRegs ∧ ins.src1 < fn.numRegs)
      else if ins.op ≤ 22 then decide (ins.src1 < fn.numRegs ∧ ins.src2 < fn.numRegs)
      else if ins.op = 23 then decide (ins.imm < fn.code.length)
      else if ins.op = 24 then decide (ins.src1 < fn.numRegs ∧ ins.imm < fn.code.length)
      else if ins.op = 25 then
        (if ins.dst < fn.numRegs then
          match getFn? fns ins.imm with
          | none => false
          | some callee => decide (ins.src2 = callee.numArgs ∧ ins.src1 + ins.src2 ≤ fn.numRegs)
        else false)
      else if ins.op = 26 ∨ ins.op = 27 then decide (ins.src1 < fn.numRegs)
      else if ins.op = 28 ∨ ins.op = 29 then true
      else false := by
  rcases ins with ⟨op, d, s1, s2, imm⟩
  dsimp only
  by_cases hop : op < 30
  · unfold instrValidRaw
    iterate 30
      rcases op with _ | op
      · simp [opKind, ble_succ_eq, ble_eq_decide, beq_eq_decide, Bool.and_assoc]
        try (cases getFn? fns imm <;> simp)
    omega
  · unfold instrValidRaw
    dsimp only
    rw [opKind_lt30 _ (by omega)]
    simp only [show ¬ op ≤ 1 by omega, show ¬ op = 2 by omega, show ¬ op ≤ 16 by omega,
      show ¬ op ≤ 19 by omega, show ¬ op ≤ 22 by omega, show ¬ op = 23 by omega,
      show ¬ op = 24 by omega, show ¬ op = 25 by omega, show ¬ (op = 26 ∨ op = 27) by omega,
      show ¬ (op = 28 ∨ op = 29) by omega, ↓reduceIte]

theorem bvsh8 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)).toNat = x.toNat / 256 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem bvsh16 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 16 : Nat) : Nat)).toNat = x.toNat / 65536 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem bvsh24 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 24 : Nat) : Nat)).toNat = x.toNat / 16777216 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem bvsh32 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = x.toNat / 4294967296 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem iv_if_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]
theorem iv_if_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! ## 2. Pure `emitMod`, `ModFits`, `JitModOk`, & `validModBytes_word_eq` Lemmas -/

theorem decodeFns_end {prog wordIdx totalWords remFns : Nat} {fns : List FlatFn0}
    {endIdx : Nat} (h : decodeFns prog wordIdx totalWords remFns = some (fns, endIdx)) :
    endIdx = wordIdx + (encodeFnsWords fns).length := by
  induction remFns generalizing wordIdx fns with
  | zero =>
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | succ k ih =>
    unfold decodeFns at h
    split at h
    · dsimp only at h
      split at h
      · split at h
        · rename_i rest endIdx' hrec
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [ih hrec]
          simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
            List.length_map, decodeInstrs_length]
          omega
        · cases h
      · cases h
    · cases h

theorem mem_getInstr {code : List Instr0} {ins : Instr0} (h : ins ∈ code) :
    ∃ pc, getInstr? code pc = some ins := by
  induction code with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨pc, hpc⟩ := ih h; exact ⟨pc + 1, hpc⟩

theorem mem_getFn {fns : List FlatFn0} {fn : FlatFn0} (h : fn ∈ fns) :
    ∃ i, getFn? fns i = some fn := by
  induction fns with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ih h; exact ⟨i + 1, hi⟩

theorem getFn?_mem {fns : List FlatFn0} {j : Nat} {fn : FlatFn0}
    (h : getFn? fns j = some fn) : fn ∈ fns := by
  induction fns generalizing j with
  | nil => cases h
  | cons f rest ih =>
    cases j with
    | zero => cases h; simp
    | succ j => exact List.mem_cons_of_mem _ (ih h)

theorem decodeInstr0_fits (w : Nat) : Instr0Fits (decodeInstr0 w) := by
  rw [decodeInstr0_eq]; dsimp only [Instr0Fits, u32Mod]; omega

theorem valid_fn_fits {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    ∀ fn ∈ m0.fns, fn.numArgs < 256 ∧ fn.numRegs < 256 ∧ ∀ ins ∈ fn.code, Instr0Fits ins := by
  intro fn hfn
  obtain ⟨i, hi⟩ := mem_getFn hfn
  obtain ⟨hna, hnr, -, -, -, -, hins⟩ := validModBytes_fn_props hv hi
  refine ⟨by dsimp only [maxRegs] at hnr; omega, by dsimp only [maxRegs] at hnr; omega, ?_⟩
  intro ins hmem
  obtain ⟨pc, hpc⟩ := mem_getInstr hmem
  rw [← (hins pc ins hpc).2]; exact decodeInstr0_fits _

theorem valid_words_length {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) : (encodeMod0Words m0).length = progBs.length / 8 := by
  obtain ⟨hlen, hdec, -⟩ := hv
  obtain ⟨-, hge2, -, -, -, -, hfns⟩ := decodeMod0_encodeBytesU8_unpack hlen hdec
  have := decodeFns_end hfns
  simp only [encodeMod0Words, List.length_cons]; omega

theorem valid_modFits {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    ModFits m0 := by
  obtain ⟨hlenLt, -, -, -, -, -, -, -, hnfLt, houtLe, hmdLe⟩ := validModBytes_props hv
  have hwl := valid_words_length hv
  refine ⟨?_, ?_, hnfLt, ?_, valid_fn_fits hv⟩
  · dsimp only [maxBufLen, u32Mod] at *; omega
  · dsimp only [maxAllowedDepth, u32Mod] at *; omega
  · rw [hwl]; dsimp only [maxArenaLen, u32Mod] at *; omega

theorem memOpWidth_le (op : Nat) : memOpWidth op ≤ 8 := by
  unfold memOpWidth; split <;> omega

theorem emitLen_le (fns : List FlatFn0) (fn : FlatFn0) (ins : Instr0) :
    emitLen fns fn ins ≤ 2 := by
  unfold emitLen; split <;> omega

theorem emitInstr_length_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) : (emitInstr fns fn pm ins).length ≤ 2 := by
  unfold emitInstr
  split
  · simp
  · split <;> simp

theorem wrapCodeAux_length_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (code : List Instr0) : (wrapCodeAux fns fn pm code).length ≤ 2 * code.length + 1 := by
  induction code with
  | nil => simp [wrapCodeAux]
  | cons ins rest ih =>
    simp only [wrapCodeAux, List.length_append, List.length_cons]
    have := emitInstr_length_le fns fn pm ins
    omega

theorem nthNat_lt {l : List Nat} {B : Nat} (h : ∀ v ∈ l, v < B) (hB : 0 < B) (i : Nat) :
    nthNat l i < B := by
  induction l generalizing i with
  | nil => cases i <;> exact hB
  | cons x xs ih =>
    cases i with
    | zero => exact h x (by simp)
    | succ k => exact ih (fun v hv => h v (by simp [hv])) k

theorem emitInstr_fits (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) (ins : Instr0)
    (hi : Instr0Fits ins) (hpm : ∀ v ∈ pm, v < u32Mod) :
    ∀ x ∈ emitInstr fns fn pm ins, Instr0Fits x := by
  have hn := nthNat_lt hpm (by decide) ins.imm
  have hw := memOpWidth_le ins.op
  rcases hi with ⟨h1, h2, h3, h4, h5⟩
  unfold emitInstr
  split
  · simp [Instr0Fits, mkTrap, mkInstr0, opTrap]
  · split <;> simp [Instr0Fits, mkSfiCheckMem, mkSfiCheckDepth, mkInstr0,
      opSfiCheckMem, opSfiCheckDepth, h1, h2, h3, h4, h5, hn, u32Mod] <;> omega

theorem wrapCodeAux_fits (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) :
    ∀ code : List Instr0, (∀ ins ∈ code, Instr0Fits ins) → (∀ v ∈ pm, v < u32Mod) →
      ∀ x ∈ wrapCodeAux fns fn pm code, Instr0Fits x
  | [], _, _ => by
    intro x hx; simp only [wrapCodeAux, List.mem_singleton] at hx; subst hx
    simp [Instr0Fits, mkTrap, mkInstr0, opTrap]
  | ins :: rest, hc, hpm => by
    intro x hx
    simp only [wrapCodeAux, List.mem_append] at hx
    rcases hx with hx | hx
    · exact emitInstr_fits fns fn pm ins (hc ins (by simp)) hpm x hx
    · exact wrapCodeAux_fits fns fn pm rest (fun i hi => hc i (by simp [hi])) hpm x hx

theorem buildPcMapAux_le (fns : List FlatFn0) (fn : FlatFn0) :
    ∀ (code : List Instr0) (acc v : Nat), v ∈ buildPcMapAux fns fn acc code →
      v ≤ acc + 2 * code.length
  | [], acc, v, h => by simp [buildPcMapAux] at h; omega
  | ins :: rest, acc, v, h => by
    simp only [buildPcMapAux, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := buildPcMapAux_le fns fn rest _ v h
      have := emitLen_le fns fn ins
      simp only [List.length_cons]; omega

theorem encodeFnsWords_length_mem {fns : List FlatFn0} {f : FlatFn0} (h : f ∈ fns) :
    f.code.length + 1 ≤ (encodeFnsWords fns).length := by
  induction fns with
  | nil => cases h
  | cons x rest ih =>
    simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
      List.length_map]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem encodeFnsWords_length_ge_len (fns : List FlatFn0) :
    fns.length ≤ (encodeFnsWords fns).length := by
  induction fns with
  | nil => simp [encodeFnsWords]
  | cons y ys ihy =>
    simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
      List.length_map]; omega

theorem encodeFnsWords_length_ge_add_mem {fns : List FlatFn0} {f : FlatFn0} (h : f ∈ fns) :
    fns.length + f.code.length ≤ (encodeFnsWords fns).length := by
  induction fns with
  | nil => cases h
  | cons x rest ih =>
    simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
      List.length_map]
    rcases List.mem_cons.mp h with rfl | h
    · have := encodeFnsWords_length_ge_len rest; omega
    · have := ih h; omega

theorem validModBytes_fn_code_le {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) {fn : FlatFn0} (hfn : fn ∈ m0.fns) :
    m0.fns.length + fn.code.length + 2 ≤ progBs.length / 8 := by
  have hwl := valid_words_length hv
  have hge := encodeFnsWords_length_ge_add_mem hfn
  simp only [encodeMod0Words, List.length_cons] at hwl
  omega

theorem encodeFnsWords_wrap_le (all : List FlatFn0) :
    ∀ fns : List FlatFn0,
      (encodeFnsWords (fns.map (wrapFn all))).length ≤ 2 * (encodeFnsWords fns).length
  | [] => by simp [encodeFnsWords]
  | f :: rest => by
    simp only [List.map_cons, encodeFnsWords, List.length_append, encodeFn0Words,
      List.length_cons, List.length_map, wrapFn]
    have := wrapCodeAux_length_le all f (pcMap all f) f.code
    have := encodeFnsWords_wrap_le all rest
    omega

theorem wrap_modFits {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    ModFits (wrapMod0 m0) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := valid_modFits hv
  have hw := valid_words_length hv
  obtain ⟨hlenLt, -⟩ := validModBytes_props hv
  have hwl := encodeFnsWords_wrap_le m0.fns m0.fns
  simp only [encodeMod0Words, List.length_cons] at hw
  refine ⟨h1, h2, by simpa [wrapMod0] using h3, ?_, ?_⟩
  · simp only [encodeMod0Words, wrapMod0, List.length_cons]
    dsimp only [maxArenaLen, u32Mod] at *; omega
  · intro fn hfn
    simp only [wrapMod0, List.mem_map] at hfn
    obtain ⟨f, hf, rfl⟩ := hfn
    obtain ⟨ha, hr, hc⟩ := h5 f hf
    have hcl := encodeFnsWords_length_mem hf
    refine ⟨ha, hr, wrapCodeAux_fits m0.fns f (pcMap m0.fns f) f.code hc ?_⟩
    intro v hvm
    have := buildPcMapAux_le m0.fns f f.code 0 v hvm
    dsimp only [maxArenaLen, u32Mod] at *; omega

theorem trap_modFits : ModFits trapMod0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro fn hfn
  simp only [trapMod0, List.mem_singleton] at hfn
  subst hfn
  simp [Instr0Fits, mkTrap, mkInstr0, abiNumArgs, opTrap]

theorem wireHeaderOk_iff_validModBytes {progBs : List UInt8} (hlen : progBs.length < maxArenaLen) :
    wireHeaderOk progBs = true ↔ ∃ m0, ValidModBytes progBs m0 := by
  unfold wireHeaderOk ValidModBytes
  cases hd : decodeMod0 (encodeBytesU8 progBs) with
  | none =>
    simp
  | some p =>
    simp only
    constructor
    · intro hh; exact ⟨p, hlen, rfl, hh⟩
    · rintro ⟨m0, -, hd', hh⟩
      cases hd'; exact hh

theorem emitMod_of_valid {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    emitMod progBs = if moduleOkBool m0 then m0 else wrapMod0 m0 := by
  obtain ⟨_, hdec, hhok⟩ := hv
  unfold emitMod sfiWrap
  rw [hdec]
  simp only [hhok, ↓reduceIte]

theorem emitMod_of_not_valid {progBs : List UInt8} (hlen : progBs.length < maxArenaLen)
    (hn : ∀ m0, ¬ ValidModBytes progBs m0) : emitMod progBs = trapMod0 := by
  unfold emitMod
  cases hd : decodeMod0 (encodeBytesU8 progBs) with
  | none => rfl
  | some p =>
    have hh : headerOk p = false := by
      cases h : headerOk p
      · rfl
      · exact absurd ⟨hlen, hd, h⟩ (hn p)
    have hm : moduleOkBool p = false := by simp [moduleOkBool, hh]
    simp [sfiWrap, hm, hh]

theorem emitMod_jitModOk {progBs : List UInt8} (hlen : progBs.length < maxArenaLen) :
    JitModOk (emitMod progBs) := by
  refine ⟨?_, ?_⟩
  · unfold emitMod
    split
    · exact trapMod0_ok
    · exact sfiWrap_total_safe _
  · by_cases hvex : ∃ m0, ValidModBytes progBs m0
    · obtain ⟨m0, hv⟩ := hvex
      rw [emitMod_of_valid hv]
      split
      · exact valid_modFits hv
      · exact wrap_modFits hv
    · rw [emitMod_of_not_valid hlen (fun m0 h => hvex ⟨m0, h⟩)]
      exact trap_modFits

theorem emitMod_words_length {progBs : List UInt8} (hlen : progBs.length < maxArenaLen) :
    (encodeMod0Words (emitMod progBs)).length ≤ requiredSfiWsWords progBs.length := by
  unfold requiredSfiWsWords
  by_cases hvex : ∃ m0, ValidModBytes progBs m0
  · obtain ⟨m0, hv⟩ := hvex
    rw [emitMod_of_valid hv]
    have hw := valid_words_length hv
    split
    · omega
    · have := encodeFnsWords_wrap_le m0.fns m0.fns
      simp only [encodeMod0Words, wrapMod0, List.length_cons] at hw ⊢
      omega
  · rw [emitMod_of_not_valid hlen (fun m0 h => hvex ⟨m0, h⟩)]
    have : (encodeMod0Words trapMod0).length = 4 := by decide
    omega

theorem valid_hdr_words {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) :
    loadLE (bytesToNats progBs) 0 8 = lqb0Magic % u32Mod + u32Mod * (m0.fns.length % u32Mod) ∧
    loadLE (bytesToNats progBs) 8 8 = m0.outLen % u32Mod + u32Mod * (m0.maxDepth % u32Mod) := by
  obtain ⟨-, -, -, hmag, hnf, hout, hmd, -, hnfLt, houtLe, hmdLe⟩ := validModBytes_props hv
  have hw0lt : loadLE (bytesToNats progBs) 0 8 < 2 ^ 64 := loadLE_lt _ 0 8
  have hw1lt : loadLE (bytesToNats progBs) 8 8 < 2 ^ 64 := loadLE_lt _ 8 8
  dsimp only [lqb0Magic, maxBufLen, maxAllowedDepth, u32Mod] at *
  have hsh : ∀ a b : Nat, Nat.shiftRight a b = a / 2 ^ b := fun a b => Nat.shiftRight_eq_div_pow a b
  rw [hsh] at hnf hmd
  omega

theorem hdr_fields {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0)
    {fi : Nat} {fn : FlatFn0} (hfn : getFn? m0.fns fi = some fn) (hdr : BitVec 64)
    (hh : hdr.toNat = loadLE (bytesToNats progBs) (8 * fnWordOff m0.fns fi) 8) :
    hdr.toNat / 256 % 256 = fn.numRegs ∧ hdr.toNat / 4294967296 = fn.code.length ∧
      hdr.toNat % 256 = fn.numArgs := by
  obtain ⟨-, -, -, hna, hnr, hcl, -⟩ := validModBytes_fn_props hv hfn
  have hlt := hdr.isLt
  have hsh : ∀ a b : Nat, Nat.shiftRight a b = a / 2 ^ b := fun a b => Nat.shiftRight_eq_div_pow a b
  rw [← hh, hsh] at hnr hcl
  rw [← hh] at hna
  refine ⟨by simpa using hnr, ?_, hna⟩
  have : hdr.toNat / 2 ^ 32 < u32Mod := by dsimp only [u32Mod]; omega
  rw [Nat.mod_eq_of_lt this] at hcl
  simpa using hcl

theorem enc_dec {x : Nat} (hx : x < 2 ^ 64) : encodeInstr0 (decodeInstr0 x) = x := by
  rw [decodeInstr0_eq]; simp only [encodeInstr0, u32Mod]; omega

private theorem fnWordOffAux_add (fns : List FlatFn0) (acc d i : Nat) :
    fnWordOffAux fns (acc + d) i = fnWordOffAux fns acc i + d := by
  induction fns generalizing acc i with
  | nil => rfl
  | cons fn rest ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [fnWordOffAux]
      rw [show acc + d + 1 + fn.code.length = (acc + 1 + fn.code.length) + d by omega]
      exact ih (acc + 1 + fn.code.length) j

private theorem getInstr?_getElem (code : List Instr0) (k : Nat) (h : k < code.length) :
    getInstr? code k = some code[k] := by
  induction code generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ p => exact ih p (by simp at h; omega)

private theorem encodeFnsWords_index_aux (fns : List FlatFn0) (acc k : Nat)
    (hk : k < (encodeFnsWords fns).length) :
    ∃ (fi : Nat) (fn : FlatFn0),
      getFn? fns fi = some fn ∧
      ((acc + k = fnWordOffAux fns acc fi ∧
        (encodeFnsWords fns)[k] =
          fn.numArgs % 256 + 256 * (fn.numRegs % 256) + u32Mod * (fn.code.length % u32Mod)) ∨
       ∃ (pc : Nat) (ins : Instr0),
         getInstr? fn.code pc = some ins ∧
         acc + k = fnWordOffAux fns acc fi + 1 + pc ∧
         (encodeFnsWords fns)[k] = encodeInstr0 ins) := by
  induction fns generalizing acc k with
  | nil => simp [encodeFnsWords] at hk
  | cons fn rest ih =>
    simp only [encodeFnsWords, encodeFn0Words, List.cons_append] at hk ⊢
    cases k with
    | zero =>
      exact ⟨0, fn, rfl, Or.inl ⟨by simp [fnWordOffAux], rfl⟩⟩
    | succ k' =>
      by_cases hlt : k' < fn.code.length
      · have hmem : k' < (fn.code.map encodeInstr0).length := by simp [hlt]
        have hget : getInstr? fn.code k' = some fn.code[k'] := getInstr?_getElem fn.code k' hlt
        refine ⟨0, fn, rfl, Or.inr ⟨k', fn.code[k'], hget, by simp [fnWordOffAux]; omega, ?_⟩⟩
        simp only [List.getElem_cons_succ, List.getElem_append_left hmem, List.getElem_map]
      · have hge : (fn.code.map encodeInstr0).length ≤ k' := by simp; omega
        have hkRest : k' - fn.code.length < (encodeFnsWords rest).length := by
          simp only [List.length_cons, List.length_append, List.length_map] at hk; omega
        obtain ⟨fi, fn', hfn', hcase⟩ := ih (acc + 1 + fn.code.length) (k' - fn.code.length) hkRest
        have hval : ((fn.code.map encodeInstr0 ++ encodeFnsWords rest)[k']'(by
            simp only [List.length_cons] at hk; omega)) =
            (encodeFnsWords rest)[k' - fn.code.length]'hkRest := by
          rw [List.getElem_append_right hge]; simp
        refine ⟨fi + 1, fn', hfn', ?_⟩
        rcases hcase with ⟨hoff, heq⟩ | ⟨pc, ins, hgi, hoff, heq⟩
        · left
          refine ⟨?_, ?_⟩
          · simp only [fnWordOffAux]; omega
          · rw [List.getElem_cons_succ, hval, heq]
        · right
          refine ⟨pc, ins, hgi, ?_, ?_⟩
          · simp only [fnWordOffAux]; omega
          · rw [List.getElem_cons_succ, hval, heq]

/-- Every 64-bit word `i < (encodeMod0Words m0).length` of a `ValidModBytes` buffer equals
`(encodeMod0Words m0)[i]`. -/
theorem validModBytes_word_eq {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) (i : Nat) (hi : i < (encodeMod0Words m0).length) :
    loadLE (bytesToNats progBs) (8 * i) 8 = (encodeMod0Words m0)[i] := by
  obtain ⟨hw0, hw1⟩ := valid_hdr_words hv
  match i with
  | 0 => exact hw0
  | 1 => exact hw1
  | k + 2 =>
    have hk : k < (encodeFnsWords m0.fns).length := by
      simp only [encodeMod0Words, List.length_cons] at hi; omega
    obtain ⟨fi, fn, hfn, hcase⟩ := encodeFnsWords_index_aux m0.fns 2 k hk
    change loadLE (bytesToNats progBs) (8 * (k + 2)) 8 = (encodeFnsWords m0.fns)[k]
    rcases hv with ⟨hlen, hdec, hhok⟩
    obtain ⟨hmod8, hge2, -, -, -, -, hfns⟩ := decodeMod0_encodeBytesU8_unpack hlen hdec
    obtain ⟨hoffLe, hna, hnr, hres, hcl, hins⟩ := decodeFns_fn_props hfns fi fn hfn
    rcases hcase with ⟨hoff, heq⟩ | ⟨pc, ins, hgi, hoff, heq⟩
    · rw [heq]
      have hiEq : k + 2 = fnWordOffAux m0.fns 2 fi := by omega
      rw [hiEq]
      have hhdr : readWord64 (encodeBytesU8 progBs) (fnWordOffAux m0.fns 2 fi) =
          loadLE (bytesToNats progBs) (8 * fnWordOffAux m0.fns 2 fi) 8 :=
        readWord64_encodeBytesU8 progBs (fnWordOffAux m0.fns 2 fi) (by omega)
      rw [← hhdr]
      have hlt : readWord64 (encodeBytesU8 progBs) (fnWordOffAux m0.fns 2 fi) < 2 ^ 64 := by
        rw [hhdr]; exact loadLE_lt _ _ 8
      have hsh : ∀ a b : Nat, Nat.shiftRight a b = a / 2 ^ b :=
        fun a b => Nat.shiftRight_eq_div_pow a b
      rw [hsh] at hnr hres hcl
      dsimp only [u32Mod] at hcl ⊢
      omega
    · rw [heq]
      have hiEq : k + 2 = fnWordOffAux m0.fns 2 fi + 1 + pc := by omega
      rw [hiEq]
      obtain ⟨hpc, hdi⟩ := hins pc ins hgi
      have hw : readWord64 (encodeBytesU8 progBs) (fnWordOffAux m0.fns 2 fi + 1 + pc) =
          loadLE (bytesToNats progBs) (8 * (fnWordOffAux m0.fns 2 fi + 1 + pc)) 8 :=
        readWord64_encodeBytesU8 progBs (fnWordOffAux m0.fns 2 fi + 1 + pc) (by omega)
      rw [← hdi, hw]
      exact (enc_dec (loadLE_lt _ _ 8)).symm

/-! ## 3. Shared WP Call Helpers & Tactic Macros -/

theorem list_set_tail {α : Type} (pre ws : List α) (k : Nat) (v : α)
    (hk : pre.length = k) (hlt : k < ws.length) :
    (pre ++ ws.drop k).set k v = (pre ++ [v]) ++ ws.drop (k + 1) := by
  subst hk
  have hd : ws.drop pre.length = ws[pre.length] :: ws.drop (pre.length + 1) :=
    List.drop_eq_getElem_cons hlt
  rw [List.set_append_right _ _ (by omega), Nat.sub_self, hd]
  simp only [List.set_cons_zero, List.append_assoc, List.singleton_append]

theorem wp_store_ws {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {A R : Mem 64 → Prop} {base : BitVec 64} {pre ws : List (BitVec 64)} {v a : Arg Val i64}
    {k : Expr Val Cont rs} (o : BitVec 64) (kN : Nat)
    (heq : a.val = base + o * 8) (ho : o.toNat = kN) (hpre : pre.length = kN)
    (hlt : kN < ws.length)
    (hm : (A ⋆ array64 base (pre ++ ws.drop kN) ⋆ R) m)
    (hk : ∀ m', (A ⋆ array64 base ((pre ++ [v.val]) ++ ws.drop (kN + 1)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  refine wp_store_vm_sep2 kN ?_ (by simp; omega) hm fun m' hm' => hk m' ?_
  · rw [heq]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.reduceToNat, ← ho]
    omega
  · rwa [list_set_tail pre ws kN v.val hpre hlt] at hm'

theorem wp_call_mem_width {Γ : Env} (h : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} (op : BitVec 64) (hop : a.val = op)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (memOpWidth op.toNat), ())) m) :
    wp Γ Q X (.call "lqb0_mem_width" (as := [i64]) (bs := [i64]) (a, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, h (a.val, ()) m _ X (hop ▸ hk), fun _ _ h => h,
    fun _ _ _ _ h => h⟩

set_option hygiene false in
local macro "bv_norm" : tactic => `(tactic| (
  try simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bvsh8, bvsh16, bvsh24, bvsh32,
    BitVec.reduceToNat] at *))

set_option hygiene false in
local macro "leaf_close" : tactic => `(tactic| (
  bv_norm
  simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true, decide_eq_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
    ↓reduceIte] at hQ
  exact hQ))

/-! ## 4. WP Proofs: `sfi_build_fn_offs`, `sfi_instr_valid`, `sfi_guard_ok`, `sfi_jump_ok`,
`sfi_module_ok`, `sfi_emit_len` -/

theorem sfi_build_fn_offs_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, sfiBuildFnOffsSpec xs m Q X → Func.wp Γ sfi_build_fn_offs_body xs m Q X := by
  rintro ⟨modPtr, numFns, fnOffsPtr, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fnOffs, R, hv, hnf, hlenOffs, hoffs64, hm, hQ⟩
  unfold Func.wp sfi_build_fn_offs_body
  obtain ⟨hlenLt, -, -, -, -, -, -, -, hnfLt, -, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  dsimp only [maxArenaLen, u32Mod] at hlenLt hnfLt
  let P : Nat → List (BitVec 64) := fun k =>
    (List.range k).map (fun i => BitVec.ofNat 64 (fnWordOff m0.fns i))
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (wi, fi, ()) m' =>
    fi.toNat ≤ m0.fns.length ∧
    wi.toNat = fnWordOff m0.fns fi.toNat ∧
    (Eq (progBs.At modPtr) ⋆ array64 fnOffsPtr (P fi.toNat ++ fnOffs.drop fi.toNat) ⋆ R) m'
  c0_hfast_nogrp_nobound
  refine wp_loop_inv Inv (fun (_, fi, ()) _ => m0.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (wi, fi, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · show (2 : BitVec 64).toNat = fnWordOff m0.fns 0
      rw [fnWordOff_zero]; rfl
    · show (Eq (progBs.At modPtr) ⋆
        array64 fnOffsPtr (P (0 : BitVec 64).toNat ++ fnOffs.drop (0 : BitVec 64).toNat) ⋆ R) m
      simp only [P, show (0 : BitVec 64).toNat = 0 from rfl, List.range_zero, List.map_nil,
        List.drop_zero, List.nil_append]
      exact hm
  · rcases hInv with ⟨hfiLe, hwiEq, hmem⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < m0.fns.length := by bv_norm; omega
      obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
      obtain ⟨-, -, hoffLe, -, -, -, -⟩ := validModBytes_fn_props hv hfn
      have hPlen : (P fi.toNat).length = fi.toNat := by simp [P]
      refine wp_store_ws (A := Eq (progBs.At modPtr)) fi fi.toNat rfl rfl hPlen (by omega)
        hmem fun m1 hm1 => ?_
      c0_hfast_nogrp_nobound
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi.toNat) rfl ?_ hfit
        (by omega) (by framecalc using hm1) fun hdr hhdr => ?_
      · show (wi * 8).toNat = _
        simp only [BitVec.toNat_mul, hwiEq, BitVec.reduceToNat]; omega
      obtain ⟨-, hclv, -⟩ := hdr_fields hv hfn hdr hhdr
      c0_hfast_nogrp_nobound
      have hfiN : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
      have hwiN : (wi + 1 + hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat =
          fnWordOff m0.fns (fi.toNat + 1) := by
        rw [fnWordOff_succ _ _ _ hfn]
        simp only [BitVec.toNat_add, bvsh32, hwiEq, BitVec.reduceToNat]; omega
      have hwiBv : wi = BitVec.ofNat 64 (fnWordOff m0.fns fi.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [hwiEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hPs : P (fi.toNat + 1) = P fi.toNat ++ [wi] := by
        simp only [P, List.range_succ, List.map_append, List.map_cons, List.map_nil, hwiBv]
      refine ih _ _ (by dsimp only; rw [hfiN]; omega) ⟨by rw [hfiN]; omega, ?_, ?_⟩
      · rw [hfiN]; exact hwiN
      · rw [hfiN, hPs]; exact hm1
    · have hfiEq : fi.toNat = m0.fns.length := by bv_norm; omega
      rw [hfiEq, List.drop_eq_nil_of_le (by omega), List.append_nil] at hmem
      refine hQ (P m0.fns.length) m' ⟨by simp [P], fun i hi => ?_⟩ hmem
      simp [P, hi]

set_option hygiene false in
local macro "iv_close" : tactic => `(tactic| (
  cases b
  all_goals first
    | exact hQ
    | (clear hQ hm hv hfit hlenLt hnfLt hnrMax hfnOffs hoffs64
       try simp only [BitVec.toNat_eq, BitVec.toNat_umod, bvsh8, bvsh16, bvsh24, bvsh32,
         BitVec.reduceToNat] at *
       simp (disch := omega) only [iv_if_pos, iv_if_neg, getFn?_none_of_ge, decide_eq_true_eq,
         decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false] at hbdef
       all_goals (exfalso; omega))))

set_option linter.unusedSimpArgs false in
theorem sfi_instr_valid_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, sfiInstrValidSpec xs m Q X → Func.wp Γ sfi_instr_valid_body xs m Q X := by
  rintro ⟨modPtr, fnOffsPtr, numFns, nr, codeLen, w, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fn, fnOffs, R, hv, hfnOffs, hnf, hnr, hnrMax, hcl, hoffs64, hm, hQ⟩
  unfold Func.wp sfi_instr_valid_body
  obtain ⟨hlenLt, -, -, -, -, -, -, -, hnfLt, -, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  generalize hbdef : instrValidRaw m0.fns fn (decodeInstr0 w.toNat) = b at hQ
  rw [instrValidRaw_char, decodeInstr0_eq] at hbdef
  dsimp only at hbdef
  rw [← hnr, ← hcl] at hbdef
  have hwlt := w.isLt
  c0_hfast_nogrp_nobound
  all_goals first | ((with_reducible show Q _ m); iv_close) | skip
  all_goals first
    | (refine wp_join_group (fun _ m' => m' = m ∧ (w % 256 = 26 ∨ w % 256 = 27))
         (fun J2 _ m'' hJ2 => ?_) (fun J2 hJ2 => ?_)
       · obtain ⟨rfl, hor⟩ := hJ2
         rw [Blocks.get_here]
         c0_hfast_nogrp_nobound
         all_goals iv_close
       · c0_hfast_nogrp_nobound
         all_goals first
           | exact hJ2 () m ⟨rfl, Or.inl ‹_›⟩
           | exact hJ2 () m ⟨rfl, Or.inr ‹_›⟩
           | iv_close)
    | skip
  have hc2 : ¬ numFns.toNat ≤ (w >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat := ‹_›
  have hlt : w.toNat / 4294967296 % 4294967296 < m0.fns.length := by
    rw [bvsh32, hnf] at hc2; omega
  obtain ⟨callee, hcallee⟩ := getFn?_exists_of_lt hlt
  obtain ⟨-, -, hoffLe, hna, -, -, -⟩ := validModBytes_fn_props hv hcallee
  refine wp_load_vm_sep2 (w.toNat / 4294967296 % 4294967296) ?_ (by rw [hfnOffs.1]; exact hlt)
    hm fun off hoff => ?_
  · show fnOffsPtr + (w >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)) * 8 =
      fnOffsPtr + BitVec.ofNat 64 (8 * (w.toNat / 4294967296 % 4294967296))
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, bvsh32, BitVec.toNat_ofNat, BitVec.reduceToNat]
    dsimp only [u32Mod] at hnfLt
    omega
  have hoffEq : off = BitVec.ofNat 64 (fnWordOff m0.fns (w.toNat / 4294967296 % 4294967296)) := by
    rw [hoff, hfnOffs.2 _ hlt]; rfl
  c0_hfast_nogrp_nobound
  refine wp_call_load_le8 hLoad progBs _ modPtr
    (8 * fnWordOff m0.fns (w.toNat / 4294967296 % 4294967296)) rfl ?_ hfit
    (by omega) (by framecalc using hm) fun hdr hhdr => ?_
  · rw [hoffEq]
    dsimp only [Arg.val]
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.reduceToNat]
    dsimp only [maxArenaLen] at hlenLt
    omega
  c0_hfast_nogrp_nobound
  all_goals (rw [hcallee] at hbdef; iv_close)

theorem isGuardedOp_char (op : Nat) :
    isGuardedOp op = decide ((17 ≤ op ∧ op ≤ 22) ∨ op = 25) := by
  by_cases hop : op < 30
  · unfold isGuardedOp
    iterate 30
      rcases op with _ | op
      · simp [opKind]
    omega
  · unfold isGuardedOp
    rw [opKind_lt30 _ (by omega)]
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    omega

theorem wp_call_instr_valid {Γ : Env}
    (hValid : Γ.Has "sfi_instr_valid" sfiInstrValidSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fn : FlatFn0) (fnOffs : List (BitVec 64))
    (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfnOffs : FnOffsOk m0 fnOffs)
    (hnf : a3.val.toNat = m0.fns.length) (hnr : a4.val.toNat = fn.numRegs)
    (hnrMax : fn.numRegs ≤ maxRegs) (hcl : a5.val.toNat = fn.code.length)
    (hoffs64 : 8 * fnOffs.length ≤ 2 ^ 64)
    (hm : (Eq (progBs.At a1.val) ⋆ array64 a2.val fnOffs ⋆ R) m)
    (w : BitVec 64) (hw : a6.val = w)
    (hk : wp Γ Q X (k ((if instrValidRaw m0.fns fn (decodeInstr0 w.toNat) then 1#64 else 0#64),
      ())) m) :
    wp Γ Q X (.call "sfi_instr_valid" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hValid (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
      ⟨progBs, m0, fn, fnOffs, R, hv, hfnOffs, hnf, hnr, hnrMax, hcl, hoffs64, hm, hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

set_option linter.unusedSimpArgs false in
theorem sfi_emit_len_wp (Γ : Env) (hValid : Γ.Has "sfi_instr_valid" sfiInstrValidSpec) :
    ∀ xs m Q X, sfiEmitLenSpec xs m Q X → Func.wp Γ sfi_emit_len_body xs m Q X := by
  rintro ⟨modPtr, fnOffsPtr, numFns, nr, codeLen, w, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fn, fnOffs, R, hv, hfnOffs, hnf, hnr, hnrMax, hcl, hoffs64, hm, hQ⟩
  unfold Func.wp sfi_emit_len_body
  have hwlt := w.isLt
  c0_hfast_nogrp_nobound
  refine wp_call_instr_valid hValid progBs m0 fn fnOffs R hv hfnOffs hnf hnr hnrMax hcl hoffs64
    hm w rfl ?_
  unfold emitLen at hQ
  cases hb : instrValidRaw m0.fns fn (decodeInstr0 w.toNat) <;> rw [hb] at hQ <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [isGuardedOp_char, decodeInstr0_eq] at hQ <;> dsimp only at hQ <;> c0_hfast_nogrp_nobound
  all_goals try (exfalso; revert hc; decide)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ
  · refine wp_join_group (fun _ m' => m' = m ∧ ¬ (17 ≤ w.toNat % 256 ∧ w.toNat % 256 ≤ 22))
      (fun J2 _ m'' hJ2 => ?_) (fun J2 hJ2 => ?_)
    · obtain ⟨rfl, hor⟩ := hJ2
      rw [Blocks.get_here]
      c0_hfast_nogrp_nobound
      all_goals
        simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
          BitVec.reduceToNat] at *
        simp (disch := omega) only [iv_if_pos, iv_if_neg, Bool.true_and, decide_eq_true_eq] at hQ
        exact hQ
    · c0_hfast_nogrp_nobound
      all_goals
        simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
          BitVec.reduceToNat] at *
      all_goals first
        | exact hJ2 () m ⟨rfl, by omega⟩
        | (simp (disch := omega) only [iv_if_pos, iv_if_neg, Bool.true_and, decide_eq_true_eq]
             at hQ
           exact hQ)

theorem jumpTargetOk_char (code : List Instr0) (ins : Instr0) :
    jumpTargetOk code ins =
      if ins.op = 23 ∨ ins.op = 24 then
        (match getInstr? code ins.imm with
         | some tgt => !isGuardedOp tgt.op
         | none => false)
      else true := by
  rcases ins with ⟨op, d, s1, s2, imm⟩
  dsimp only
  by_cases hop : op < 30
  · unfold jumpTargetOk
    iterate 30
      rcases op with _ | op
      · simp [opKind]
        try (cases getInstr? code imm <;> simp)
    omega
  · unfold jumpTargetOk
    dsimp only
    rw [opKind_lt30 _ (by omega)]
    simp only [show ¬ (op = 23 ∨ op = 24) by omega, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem sfi_jump_ok_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, sfiJumpOkSpec xs m Q X → Func.wp Γ sfi_jump_ok_body xs m Q X := by
  rintro ⟨modPtr, codeWi, codeLen, w, ⟨⟩⟩ m Q X ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hcl, hm, hQ⟩
  unfold Func.wp sfi_jump_ok_body
  obtain ⟨hlenLt, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  obtain ⟨-, -, hoffLe, -, -, -, hins⟩ := validModBytes_fn_props hv hfn
  have hwlt := w.isLt
  rw [jumpTargetOk_char, decodeInstr0_eq] at hQ
  dsimp only at hQ
  c0_hfast_nogrp_nobound
  refine wp_join_group (fun _ m' => m' = m ∧ (w.toNat % 256 = 23 ∨ w.toNat % 256 = 24))
    (fun J2 _ m'' hJ2 => ?_) (fun J2 hJ2 => ?_)
  · obtain ⟨hmEq, hop⟩ := hJ2
    subst m''
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hge : fn.code.length ≤ w.toNat / 4294967296 % 4294967296 := by
        simp only [BitVec.le_def, bvsh32] at *; omega
      simp only [iv_if_pos hop, getInstr?_none_of_ge hge, Bool.false_eq_true, ↓reduceIte] at hQ
      exact hQ
    · have hlt : w.toNat / 4294967296 % 4294967296 < fn.code.length := by
        simp only [BitVec.le_def, bvsh32] at *; omega
      obtain ⟨tgt, hget⟩ := getInstr?_exists_of_lt hlt
      have hdec := (hins _ tgt hget).2
      refine wp_call_load_le8 hLoad progBs R modPtr
        (8 * (fnWordOff m0.fns fi + 1 + w.toNat / 4294967296 % 4294967296)) rfl ?_ hfit
        (by omega) hm fun tw htw => ?_
      · show ((codeWi + (w >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat))) * 8).toNat = _
        simp only [BitVec.toNat_mul, BitVec.toNat_add, bvsh32, hcwi, BitVec.reduceToNat]
        dsimp only [maxArenaLen] at hlenLt; omega
      have htop : tgt.op = tw.toNat % 256 := by rw [← hdec, decodeInstr0_eq, htw]
      simp only [iv_if_pos hop, hget, isGuardedOp_char, htop] at hQ
      c0_hfast_nogrp_nobound
      refine wp_join_group (fun _ m' => m' = m ∧ ¬ (17 ≤ tw.toNat % 256 ∧ tw.toNat % 256 ≤ 22))
        (fun J3 _ m3 hJ3 => ?_) (fun J3 hJ3 => ?_)
      · obtain ⟨rfl, hg⟩ := hJ3
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        all_goals
          simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
            BitVec.reduceToNat] at *
          simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true, decide_eq_false,
            Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ
          exact hQ
      · c0_hfast_nogrp_nobound
        all_goals
          simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
            BitVec.reduceToNat] at *
        all_goals first
          | exact hJ3 () m ⟨rfl, by omega⟩
          | (simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true, decide_eq_false,
               decide_eq_false_iff_not, Bool.not_false, Bool.not_true, ↓reduceIte] at hQ
             exact hQ)
  · c0_hfast_nogrp_nobound
    all_goals
      simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
        BitVec.reduceToNat] at *
    all_goals first
      | exact hJ2 () m ⟨rfl, by omega⟩
      | (simp (disch := omega) only [iv_if_pos, iv_if_neg, ↓reduceIte] at hQ
         exact hQ)

theorem guardAtOk_char (code : List Instr0) (pc : Nat) (ins : Instr0) :
    guardAtOk code pc ins =
      if 17 ≤ ins.op ∧ ins.op ≤ 22 then
        (if pc = 0 then false else
          match getInstr? code (pc - 1) with
          | some p => decide (p = mkSfiCheckMem ins.src1 (memOpWidth ins.op))
          | none => false)
      else if ins.op = 25 then
        (if pc = 0 then false else
          match getInstr? code (pc - 1) with
          | some p => decide (p = mkSfiCheckDepth)
          | none => false)
      else true := by
  rcases ins with ⟨op, d, s1, s2, imm⟩
  dsimp only
  by_cases hop : op < 30
  · unfold guardAtOk
    cases pc with
    | zero =>
      iterate 30
        rcases op with _ | op
        · simp [opKind]
      omega
    | succ p =>
      iterate 30
        rcases op with _ | op
        · simp [opKind]
          try (cases getInstr? code p <;> simp)
      omega
  · unfold guardAtOk
    dsimp only
    rw [opKind_lt30 _ (by omega)]
    simp only [show ¬ (17 ≤ op ∧ op ≤ 22) by omega, show ¬ op = 25 by omega, ↓reduceIte]

theorem decodeInstr0_eq_checkMem {x a b : Nat} (hx : x < 2 ^ 64) (ha : a < 256)
    (hb : b < 4294967296) :
    decodeInstr0 x = mkSfiCheckMem a b ↔ x = 27 + a * 65536 + b * 4294967296 := by
  rw [decodeInstr0_eq]
  simp only [mkSfiCheckMem, mkInstr0, opSfiCheckMem, Instr0.mk.injEq]
  omega

theorem decodeInstr0_eq_checkDepth {x : Nat} (hx : x < 2 ^ 64) :
    decodeInstr0 x = mkSfiCheckDepth ↔ x = 28 := by
  rw [decodeInstr0_eq]
  simp only [mkSfiCheckDepth, mkInstr0, opSfiCheckDepth, Instr0.mk.injEq]
  omega

private theorem decide_checkMem {x a b : Nat} (hx : x < 2 ^ 64) (ha : a < 256)
    (hb : b < 4294967296) :
    decide (decodeInstr0 x = mkSfiCheckMem a b) = decide (x = 27 + a * 65536 + b * 4294967296) :=
  decide_eq_decide.mpr (decodeInstr0_eq_checkMem hx ha hb)

private theorem decide_checkDepth {x : Nat} (hx : x < 2 ^ 64) :
    decide (decodeInstr0 x = mkSfiCheckDepth) = decide (x = 28) :=
  decide_eq_decide.mpr (decodeInstr0_eq_checkDepth hx)

theorem guard_cmp_iff (pw x : BitVec 64) (b : Nat) (hx : x.toNat < 256) (hb : b ≤ 8) :
    pw = 27 + x * 65536 + BitVec.ofNat 64 b * 4294967296 ↔
      pw.toNat = 27 + x.toNat * 65536 + b * 4294967296 := by
  have e : (27 + x * 65536 + BitVec.ofNat 64 b * 4294967296 : BitVec 64).toNat =
      27 + x.toNat * 65536 + b * 4294967296 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    have h27 : (27 : BitVec 64).toNat = 27 := rfl
    have h65 : (65536 : BitVec 64).toNat = 65536 := rfl
    have h42 : (4294967296 : BitVec 64).toNat = 4294967296 := rfl
    rw [h27, h65, h42, Nat.mod_eq_of_lt (a := b) (by omega),
      Nat.mod_eq_of_lt (a := x.toNat * 65536) (by omega),
      Nat.mod_eq_of_lt (a := b * 4294967296) (by omega),
      Nat.mod_eq_of_lt (a := 27 + x.toNat * 65536) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_eq, e]

set_option linter.unusedSimpArgs false in
theorem sfi_guard_ok_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hMemW : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec) :
    ∀ xs m Q X, sfiGuardOkSpec xs m Q X → Func.wp Γ sfi_guard_ok_body xs m Q X := by
  rintro ⟨modPtr, codeWi, pc, w, ⟨⟩⟩ m Q X ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hpc, hm, hQ⟩
  unfold Func.wp sfi_guard_ok_body
  obtain ⟨hlenLt, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  obtain ⟨-, -, hoffLe, -, -, -, hins⟩ := validModBytes_fn_props hv hfn
  have hwlt := w.isLt
  rw [guardAtOk_char, decodeInstr0_eq] at hQ
  dsimp only at hQ
  c0_hfast_nogrp_nobound
  refine wp_join_group (fun _ m' => m' = m ∧ ¬ (17 ≤ w.toNat % 256 ∧ w.toNat % 256 ≤ 22))
    (fun J2 _ m'' hJ2 => ?_) (fun J2 hJ2 => ?_)
  · obtain ⟨hmEq, hnm⟩ := hJ2
    subst m''
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    all_goals first
      | leaf_close
      | (have hpc0 : pc.toNat ≠ 0 := by bv_norm; omega
         have hplt : pc.toNat - 1 < fn.code.length := by omega
         obtain ⟨prevIns, hget⟩ := getInstr?_exists_of_lt hplt
         have hdec := (hins _ prevIns hget).2
         refine wp_call_load_le8 hLoad progBs R modPtr
           (8 * (fnWordOff m0.fns fi + 1 + (pc.toNat - 1))) rfl ?_ hfit (by omega) hm
           fun pw hpw => ?_
         · show ((codeWi + pc - 1) * 8).toNat = _
           simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub, hcwi,
             BitVec.reduceToNat]
           dsimp only [maxArenaLen] at hlenLt; omega
         rw [← hpw] at hdec
         have hpwlt := pw.isLt
         simp only [hget, ← hdec] at hQ
         rw [decide_checkDepth hpwlt] at hQ
         c0_hfast_nogrp_nobound
         all_goals leaf_close)
  · c0_hfast_nogrp_nobound
    all_goals first
      | (bv_norm; exact hJ2 () m ⟨rfl, by omega⟩)
      | leaf_close
      | (have hpc0 : pc.toNat ≠ 0 := by bv_norm; omega
         have hplt : pc.toNat - 1 < fn.code.length := by omega
         obtain ⟨prevIns, hget⟩ := getInstr?_exists_of_lt hplt
         have hdec := (hins _ prevIns hget).2
         refine wp_call_load_le8 hLoad progBs R modPtr
           (8 * (fnWordOff m0.fns fi + 1 + (pc.toNat - 1))) rfl ?_ hfit (by omega) hm
           fun pw hpw => ?_
         · show ((codeWi + pc - 1) * 8).toNat = _
           simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_sub, hcwi,
             BitVec.reduceToNat]
           dsimp only [maxArenaLen] at hlenLt; omega
         rw [← hpw] at hdec
         have hpwlt := pw.isLt
         have hwd := memOpWidth_le (w.toNat % 256)
         simp only [hget, ← hdec] at hQ
         rw [decide_checkMem (a := w.toNat / 65536 % 256) (b := memOpWidth (w.toNat % 256))
             hpwlt (Nat.mod_lt _ (by decide)) (by omega)] at hQ
         c0_hfast_nogrp_nobound
         refine wp_call_mem_width hMemW (w % 256) rfl ?_
         c0_hfast_nogrp_nobound
         all_goals
           rw [guard_cmp_iff _ _ _ (by bv_norm; omega) (memOpWidth_le _)] at hc
           bv_norm
           simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true, decide_eq_false,
             Bool.false_eq_true, ↓reduceIte] at hQ
           exact hQ)

private theorem fnsOkBool_iff (all : List FlatFn0) :
    ∀ l : List FlatFn0, fnsOkBool all l = true ↔ ∀ fn ∈ l, fnOkBool all fn = true
  | [] => by simp [fnsOkBool]
  | f :: r => by simp [fnsOkBool, fnsOkBool_iff all r]

private theorem moduleOk_iff {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    moduleOkBool m0 = true ↔ ∀ j fn, getFn? m0.fns j = some fn → fnOkBool m0.fns fn = true := by
  rw [moduleOkBool, hv.2.2, Bool.true_and, fnsOkBool_iff]
  constructor
  · intro h j fn hj; exact h fn (getFn?_mem hj)
  · intro h fn hfn; obtain ⟨j, hj⟩ := mem_getFn hfn; exact h j fn hj

private theorem codeOkAux_iff (fns : List FlatFn0) (fn : FlatFn0) :
    ∀ (l : List Instr0) (pc0 : Nat), codeOkAux fns fn pc0 l = true ↔
      ∀ p ins, getInstr? l p = some ins →
        instrValidRaw fns fn ins = true ∧ guardAtOk fn.code (pc0 + p) ins = true ∧
          jumpTargetOk fn.code ins = true
  | [], _ => by simp [codeOkAux, getInstr?]
  | x :: r, pc0 => by
    simp only [codeOkAux, Bool.and_eq_true, codeOkAux_iff fns fn r (pc0 + 1)]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ p ins hp
      cases p with
      | zero => cases hp; exact ⟨h1, by simpa using h2, h3⟩
      | succ p =>
        have := h4 p ins hp
        rwa [show pc0 + 1 + p = pc0 + (p + 1) by omega] at this
    · intro h
      have h0 := h 0 x rfl
      refine ⟨⟨⟨h0.1, by simpa using h0.2.1⟩, h0.2.2⟩, fun p ins hp => ?_⟩
      have := h (p + 1) ins hp
      rwa [show pc0 + (p + 1) = pc0 + 1 + p by omega] at this

private theorem isTerminatorOp_char (op : Nat) :
    isTerminatorOp op = decide (op = 23 ∨ op = 26 ∨ op = 29) := by
  by_cases hop : op < 30
  · unfold isTerminatorOp
    iterate 30
      rcases op with _ | op
      · simp [opKind]
    omega
  · unfold isTerminatorOp
    rw [opKind_lt30 _ (by omega)]
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    omega

private theorem wp_call_guard_ok {Γ : Env} (hGuard : Γ.Has "sfi_guard_ok" sfiGuardOkSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfn : getFn? m0.fns fi = some fn)
    (hcwi : a2.val.toNat = fnWordOff m0.fns fi + 1) (pcN : Nat) (hpcN : a3.val.toNat = pcN)
    (hpc : pcN < fn.code.length)
    (hm : (Eq (progBs.At a1.val) ⋆ R) m) (w : BitVec 64) (hw : a4.val = w)
    (hk : wp Γ Q X (k ((if guardAtOk fn.code pcN (decodeInstr0 w.toNat) then 1#64
      else 0#64), ())) m) :
    wp Γ Q X (.call "sfi_guard_ok" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hGuard (a1.val, a2.val, a3.val, a4.val, ()) m _ X
      ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hpcN ▸ hpc, hm, hpcN ▸ hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_jump_ok {Γ : Env} (hJump : Γ.Has "sfi_jump_ok" sfiJumpOkSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfn : getFn? m0.fns fi = some fn)
    (hcwi : a2.val.toNat = fnWordOff m0.fns fi + 1) (hcl : a3.val.toNat = fn.code.length)
    (hm : (Eq (progBs.At a1.val) ⋆ R) m) (w : BitVec 64) (hw : a4.val = w)
    (hk : wp Γ Q X (k ((if jumpTargetOk fn.code (decodeInstr0 w.toNat) then 1#64 else 0#64),
      ())) m) :
    wp Γ Q X (.call "sfi_jump_ok" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hJump (a1.val, a2.val, a3.val, a4.val, ()) m _ X
      ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hcl, hm, hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem fnOk_parts {fns : List FlatFn0} {fn : FlatFn0} (h : fnOkBool fns fn = true) :
    ∀ p ins, getInstr? fn.code p = some ins →
      instrValidRaw fns fn ins = true ∧ guardAtOk fn.code p ins = true ∧
        jumpTargetOk fn.code ins = true := by
  simp only [fnOkBool, Bool.and_eq_true] at h
  have := (codeOkAux_iff fns fn fn.code 0).mp h.2
  intro p ins hp
  simpa using this p ins hp

private theorem fnOk_of_parts {fns : List FlatFn0} {fn : FlatFn0} {last : Instr0}
    (hpos : 0 < fn.code.length) (hlast : getInstr? fn.code (fn.code.length - 1) = some last)
    (hterm : isTerminatorOp last.op = true)
    (hok : ∀ p ins, getInstr? fn.code p = some ins →
      instrValidRaw fns fn ins = true ∧ guardAtOk fn.code p ins = true ∧
        jumpTargetOk fn.code ins = true) :
    fnOkBool fns fn = true := by
  simp only [fnOkBool, Bool.and_eq_true, hlast, hterm]
  refine ⟨⟨by simp [Nat.ble_eq]; omega, trivial⟩, ?_⟩
  rw [codeOkAux_iff]
  intro p ins hp
  simpa using hok p ins hp

set_option linter.unusedSimpArgs false in
theorem sfi_module_ok_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hValid : Γ.Has "sfi_instr_valid" sfiInstrValidSpec)
    (hGuard : Γ.Has "sfi_guard_ok" sfiGuardOkSpec)
    (hJump : Γ.Has "sfi_jump_ok" sfiJumpOkSpec) :
    ∀ xs m Q X, sfiModuleOkSpec xs m Q X → Func.wp Γ sfi_module_ok_body xs m Q X := by
  rintro ⟨modPtr, fnOffsPtr, numFns, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fnOffs, R, hv, hfnOffs, hnf, hoffs64, hm, hQ⟩
  unfold Func.wp sfi_module_ok_body
  obtain ⟨hlenLt, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  dsimp only [maxArenaLen] at hlenLt
  have hnotok : ∀ fi fn, getFn? m0.fns fi = some fn → fnOkBool m0.fns fn = false →
      Q (0, ()) m := by
    intro fi fn hfn hbad
    have : moduleOkBool m0 = false := by
      cases h : moduleOkBool m0
      · rfl
      · rw [(moduleOk_iff hv).mp h fi fn hfn] at hbad; cases hbad
    rw [this] at hQ; exact hQ
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (wi, fi, ()) m' =>
    fi.toNat ≤ numFns.toNat ∧ wi.toNat = fnWordOff m0.fns fi.toNat ∧
    (∀ j fn, j < fi.toNat → getFn? m0.fns j = some fn → fnOkBool m0.fns fn = true) ∧ m' = m
  c0_hfast_nogrp_nobound
  refine wp_loop_inv Inv (fun (_, fi, ()) _ => numFns.toNat - fi.toNat)
    (fun J hJ => ?_) (fun J (wi, fi, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨Nat.zero_le _, ?_, fun j fn hj _ => absurd hj (Nat.not_lt_zero _), rfl⟩
    show 2 = fnWordOff m0.fns 0
    rw [fnWordOff_zero]
  · rcases hInv with ⟨hfiLe, hwiEq, hprev, hmEq⟩
    subst m'
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < numFns.toNat := by bv_omega
      obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt (by omega : fi.toNat < m0.fns.length)
      obtain ⟨-, hnrMax, hoffLe, -, -, -, hins⟩ := validModBytes_fn_props hv hfn
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi.toNat) rfl ?_ hfit
        (by omega) (by framecalc using hm) fun hdr hhdr => ?_
      · show (wi * 8).toNat = _
        simp only [BitVec.toNat_mul, hwiEq, BitVec.reduceToNat]; omega
      obtain ⟨hnrv, hclv, -⟩ := hdr_fields hv hfn hdr hhdr
      c0_hfast_nogrp_nobound
      · apply hnotok fi.toNat fn hfn
        have h0 : fn.code.length = 0 := by bv_norm; omega
        simp [fnOkBool, h0]
      · have hpos : 0 < fn.code.length := by bv_norm; omega
        obtain ⟨last, hlast⟩ :=
          getInstr?_exists_of_lt (by omega : fn.code.length - 1 < fn.code.length)
        have hdl := (hins _ last hlast).2
        refine wp_call_load_le8 hLoad progBs _ modPtr
          (8 * (fnWordOff m0.fns fi.toNat + 1 + (fn.code.length - 1))) rfl ?_ hfit (by omega)
          (by framecalc using hm) fun lw hlw => ?_
        · show ((wi + hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)) * 8).toNat = _
          simp only [BitVec.toNat_mul, BitVec.toNat_add, bvsh32, hwiEq, BitVec.reduceToNat]
          omega
        have hlop : last.op = lw.toNat % 256 := by rw [← hdl, ← hlw, decodeInstr0_eq]
        c0_hfast_nogrp_nobound
        refine wp_join_group (fun _ m' => m' = m ∧
            (lw.toNat % 256 = 23 ∨ lw.toNat % 256 = 26 ∨ lw.toNat % 256 = 29))
          (fun J2 _ m2 hJ2 => ?_) (fun J2 hJ2 => ?_)
        · obtain ⟨hm2, hterm⟩ := hJ2
          subst m2
          rw [Blocks.get_here]
          c0_hfast_nogrp_nobound
          let Inv2 : Tup Val [i64] → Mem 64 → Prop := fun (pc, ()) m' =>
            pc.toNat ≤ fn.code.length ∧
            (∀ p ins, p < pc.toNat → getInstr? fn.code p = some ins →
              instrValidRaw m0.fns fn ins = true ∧ guardAtOk fn.code p ins = true ∧
                jumpTargetOk fn.code ins = true) ∧ m' = m
          refine wp_loop_inv Inv2 (fun (pc, ()) _ => fn.code.length - pc.toNat)
            (fun J3 hJ3 => ?_) (fun J3 (pc, ()) m3 hInv2 ih2 => ?_)
          · c0_hfast_nogrp_nobound
            apply hJ3
            exact ⟨Nat.zero_le _, fun p ins hp _ => absurd hp (Nat.not_lt_zero _), rfl⟩
          · rcases hInv2 with ⟨hpcLe, hpcOk, hm3⟩
            subst m3
            rw [Blocks.get_here]
            c0_hfast_nogrp_nobound
            · have hpcLt : pc.toNat < fn.code.length := by bv_norm; omega
              obtain ⟨ins, hget⟩ := getInstr?_exists_of_lt hpcLt
              have hdec := (hins _ ins hget).2
              refine wp_call_load_le8 hLoad progBs _ modPtr
                (8 * (fnWordOff m0.fns fi.toNat + 1 + pc.toNat)) rfl ?_ hfit (by omega)
                (by framecalc using hm) fun wv hwv => ?_
              · show ((wi + 1 + pc) * 8).toNat = _
                simp only [BitVec.toNat_mul, BitVec.toNat_add, hwiEq, BitVec.reduceToNat]
                omega
              rw [← hwv] at hdec
              have hnrA : ((hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % 256).toNat =
                  fn.numRegs := by
                simp only [BitVec.toNat_umod, bvsh8, BitVec.reduceToNat]; omega
              have hclA : (hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat =
                  fn.code.length := by
                rw [bvsh32]; omega
              refine wp_call_instr_valid hValid progBs m0 fn fnOffs R hv hfnOffs hnf hnrA hnrMax
                hclA hoffs64 hm wv rfl ?_
              rw [hdec]
              cases hb : instrValidRaw m0.fns fn ins <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> c0_hfast_nogrp_nobound
              all_goals try (exfalso; revert hc; decide)
              · apply hnotok fi.toNat fn hfn
                cases h : fnOkBool m0.fns fn
                · rfl
                · have := (fnOk_parts h _ _ hget).1; rw [hb] at this; cases this
              · refine wp_call_guard_ok hGuard progBs m0 fi.toNat fn (array64 fnOffsPtr fnOffs ⋆ R)
                  hv hfn ?_ pc.toNat rfl hpcLt (by dsimp only [Arg.val]; framecalc using hm)
                  wv rfl ?_
                · show (wi + 1).toNat = _
                  simp only [BitVec.toNat_add, hwiEq, BitVec.reduceToNat]; omega
                rw [hdec]
                cases hg : guardAtOk fn.code pc.toNat ins <;>
                  simp only [Bool.false_eq_true, ↓reduceIte] <;> c0_hfast_nogrp_nobound
                all_goals try (exfalso; revert hc; decide)
                · apply hnotok fi.toNat fn hfn
                  cases h : fnOkBool m0.fns fn
                  · rfl
                  · have := (fnOk_parts h _ _ hget).2.1; rw [hg] at this; cases this
                · refine wp_call_jump_ok hJump progBs m0 fi.toNat fn (array64 fnOffsPtr fnOffs ⋆ R)
                    hv hfn ?_ hclA (by dsimp only [Arg.val]; framecalc using hm) wv rfl ?_
                  · show (wi + 1).toNat = _
                    simp only [BitVec.toNat_add, hwiEq, BitVec.reduceToNat]; omega
                  rw [hdec]
                  cases hj : jumpTargetOk fn.code ins <;>
                    simp only [Bool.false_eq_true, ↓reduceIte] <;> c0_hfast_nogrp_nobound
                  all_goals try (exfalso; revert hc; decide)
                  · apply hnotok fi.toNat fn hfn
                    cases h : fnOkBool m0.fns fn
                    · rfl
                    · have := (fnOk_parts h _ _ hget).2.2; rw [hj] at this; cases this
                  · have hpcNext : (pc + 1).toNat = pc.toNat + 1 := by bv_omega
                    refine ih2 _ _ (by dsimp only; rw [hpcNext]; omega)
                      ⟨by rw [hpcNext]; omega, fun p ins' hp hget' => ?_, rfl⟩
                    rw [hpcNext] at hp
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | hp
                    · exact hpcOk p ins' hp hget'
                    · subst hp
                      rw [hget] at hget'
                      cases hget'
                      exact ⟨hb, hg, hj⟩
            · have hpcEq : pc.toNat = fn.code.length := by bv_norm; omega
              have hfnOk : fnOkBool m0.fns fn = true := by
                refine fnOk_of_parts hpos hlast ?_ fun p ins hget => ?_
                · rw [isTerminatorOp_char, hlop]; simp only [decide_eq_true_eq]; omega
                · exact hpcOk p ins (by rw [hpcEq]; exact getInstr?_lt_length hget) hget
              have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
              refine ih _ _ (by dsimp only; rw [hfiNext]; omega)
                ⟨by rw [hfiNext]; omega, ?_, ?_, rfl⟩
              · rw [hfiNext, fnWordOff_succ m0.fns fi.toNat fn hfn]
                simp only [BitVec.toNat_add, bvsh32, hwiEq, BitVec.reduceToNat]; omega
              · intro j fn' hj hfn'
                rw [hfiNext] at hj
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
                · exact hprev j fn' hj hfn'
                · subst hj; rw [hfn] at hfn'; cases hfn'; exact hfnOk
        · c0_hfast_nogrp_nobound
          all_goals first
            | (bv_norm; exact hJ2 () m ⟨rfl, by omega⟩)
            | (apply hnotok fi.toNat fn hfn
               bv_norm
               simp only [fnOkBool, hlast, isTerminatorOp_char, hlop, Bool.and_eq_false_iff]
               left; right
               simp only [decide_eq_false_iff_not]
               omega)
    · have hfiEq : fi.toNat = numFns.toNat := by bv_omega
      have : moduleOkBool m0 = true := by
        rw [moduleOk_iff hv]
        intro j fn hfn
        exact hprev j fn (by have := getFn?_lt_length hfn; omega) hfn
      rw [this] at hQ; exact hQ

end

end LeanQbe.T.Examples.LeanKernel.Accel.SfiWrapC0
