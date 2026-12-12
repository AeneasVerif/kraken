/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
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
# FrameCalc WP Proofs for the `sfiWrap` Phase (`JitA64.EmitC0ProofsWrap`)

Architecture-free (`framecalc.check true`): `jea_instr_valid`, `jea_guard_ok`, `jea_jump_ok`,
`jea_module_ok`, `jea_emit_len`, `jea_pc_map`, `jea_wrap_fn`, `jea_wrap_mod` against their
`EmitC0Spec` contracts, plus the pure `emitMod` facts used by the top-level proof.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Helpers -/

private theorem decodeInstr0_eq (w : Nat) :
    decodeInstr0 w = Instr0.mk (w % 256) (w / 256 % 256) (w / 65536 % 256)
      (w / 16777216 % 256) (w / 4294967296 % 4294967296) := by
  change Instr0.mk (w % 256) (w >>> 8 % 256) (w >>> 16 % 256) (w >>> 24 % 256)
    (w >>> 32 % u32Mod) = _
  simp only [Nat.shiftRight_eq_div_pow]


private theorem opKind_lt30 (op : Nat) (h : 30 ≤ op) : opKind op = .bad := by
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

private theorem ble_succ_eq (a b : Nat) : Nat.ble (a + 1) b = decide (a < b) := by
  cases h : Nat.ble (a + 1) b
  · have : ¬ Nat.ble (a + 1) b = true := by simp [h]
    rw [Nat.ble_eq] at this; simp; omega
  · have := Nat.ble_eq.mp h; simp; omega

private theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · have : ¬ Nat.ble a b = true := by simp [h]
    rw [Nat.ble_eq] at this; simp; omega
  · have := Nat.ble_eq.mp h; simp; omega

private theorem beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · have := Nat.ne_of_beq_eq_false h; simp; omega
  · have := Nat.eq_of_beq_eq_true h; simp; omega

private theorem instrValidRaw_char (fns : List FlatFn0) (fn : FlatFn0) (ins : Instr0) :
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

private theorem bvf_op (w : BitVec 64) : (w % 256).toNat = w.toNat % 256 := by
  simp
private theorem bvsh8 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)).toNat = x.toNat / 256 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem bvsh16 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 16 : Nat) : Nat)).toNat = x.toNat / 65536 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem bvsh24 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 24 : Nat) : Nat)).toNat = x.toNat / 16777216 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
private theorem bvsh32 (x : BitVec 64) :
    (x >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = x.toNat / 4294967296 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## 2. Pure `emitMod` Facts -/

private theorem decodeFns_end {prog wordIdx totalWords remFns : Nat} {fns : List FlatFn0}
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

private theorem mem_getInstr {code : List Instr0} {ins : Instr0} (h : ins ∈ code) :
    ∃ pc, getInstr? code pc = some ins := by
  induction code with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨pc, hpc⟩ := ih h; exact ⟨pc + 1, hpc⟩

private theorem mem_getFn {fns : List FlatFn0} {fn : FlatFn0} (h : fn ∈ fns) :
    ∃ i, getFn? fns i = some fn := by
  induction fns with
  | nil => cases h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ih h; exact ⟨i + 1, hi⟩

private theorem decodeInstr0_fits (w : Nat) : Instr0Fits (decodeInstr0 w) := by
  rw [decodeInstr0_eq]; dsimp only [Instr0Fits, u32Mod]; omega

private theorem valid_fn_fits {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    ∀ fn ∈ m0.fns, fn.numArgs < 256 ∧ fn.numRegs < 256 ∧ ∀ ins ∈ fn.code, Instr0Fits ins := by
  intro fn hfn
  obtain ⟨i, hi⟩ := mem_getFn hfn
  obtain ⟨hna, hnr, -, -, -, -, hins⟩ := validModBytes_fn_props hv hi
  refine ⟨by dsimp only [maxRegs] at hnr; omega, by dsimp only [maxRegs] at hnr; omega, ?_⟩
  intro ins hmem
  obtain ⟨pc, hpc⟩ := mem_getInstr hmem
  rw [← (hins pc ins hpc).2]; exact decodeInstr0_fits _

private theorem valid_words_length {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) : (encodeMod0Words m0).length = progBs.length / 8 := by
  obtain ⟨hlen, hdec, -⟩ := hv
  obtain ⟨-, hge2, -, -, -, -, hfns⟩ := decodeMod0_encodeBytesU8_unpack hlen hdec
  have := decodeFns_end hfns
  simp only [encodeMod0Words, List.length_cons]; omega

private theorem valid_modFits {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
    ModFits m0 := by
  obtain ⟨hlenLt, -, -, -, -, -, -, -, hnfLt, houtLe, hmdLe⟩ := validModBytes_props hv
  have hwl := valid_words_length hv
  refine ⟨?_, ?_, hnfLt, ?_, valid_fn_fits hv⟩
  · dsimp only [maxBufLen, u32Mod] at *; omega
  · dsimp only [maxAllowedDepth, u32Mod] at *; omega
  · rw [hwl]; dsimp only [maxArenaLen, u32Mod] at *; omega

private theorem memOpWidth_le (op : Nat) : memOpWidth op ≤ 8 := by
  unfold memOpWidth; split <;> omega

private theorem emitLen_le (fns : List FlatFn0) (fn : FlatFn0) (ins : Instr0) :
    emitLen fns fn ins ≤ 2 := by
  unfold emitLen; split <;> omega

private theorem emitInstr_length_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (ins : Instr0) : (emitInstr fns fn pm ins).length ≤ 2 := by
  unfold emitInstr
  split
  · simp
  · split <;> simp

private theorem wrapCodeAux_length_le (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat)
    (code : List Instr0) : (wrapCodeAux fns fn pm code).length ≤ 2 * code.length + 1 := by
  induction code with
  | nil => simp [wrapCodeAux]
  | cons ins rest ih =>
    simp only [wrapCodeAux, List.length_append, List.length_cons]
    have := emitInstr_length_le fns fn pm ins
    omega

private theorem nthNat_lt {l : List Nat} {B : Nat} (h : ∀ v ∈ l, v < B) (hB : 0 < B) (i : Nat) :
    nthNat l i < B := by
  induction l generalizing i with
  | nil => cases i <;> exact hB
  | cons x xs ih =>
    cases i with
    | zero => exact h x (by simp)
    | succ k => exact ih (fun v hv => h v (by simp [hv])) k

private theorem emitInstr_fits (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) (ins : Instr0)
    (hi : Instr0Fits ins) (hpm : ∀ v ∈ pm, v < u32Mod) :
    ∀ x ∈ emitInstr fns fn pm ins, Instr0Fits x := by
  have hn := nthNat_lt hpm (by decide) ins.imm
  have hw := memOpWidth_le ins.op
  rcases hi with ⟨h1, h2, h3, h4, h5⟩
  unfold emitInstr
  split
  · simp [Instr0Fits, mkTrap, mkInstr0, opTrap]
  · split <;> simp [Instr0Fits, mkSfiCheckMem, mkSfiCheckDepth, mkInstr0,
      opSfiCheckMem, opSfiCheckDepth,
      h1, h2, h3, h4, h5, hn, u32Mod] <;>
      omega

private theorem wrapCodeAux_fits (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) :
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

private theorem buildPcMapAux_le (fns : List FlatFn0) (fn : FlatFn0) :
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

private theorem encodeFnsWords_length_mem {fns : List FlatFn0} {f : FlatFn0} (h : f ∈ fns) :
    f.code.length + 1 ≤ (encodeFnsWords fns).length := by
  induction fns with
  | nil => cases h
  | cons x rest ih =>
    simp only [encodeFnsWords, encodeFn0Words, List.length_append, List.length_cons,
      List.length_map]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem encodeFnsWords_wrap_le (all : List FlatFn0) :
    ∀ fns : List FlatFn0,
      (encodeFnsWords (fns.map (wrapFn all))).length ≤ 2 * (encodeFnsWords fns).length
  | [] => by simp [encodeFnsWords]
  | f :: rest => by
    simp only [List.map_cons, encodeFnsWords, List.length_append, encodeFn0Words,
      List.length_cons, List.length_map, wrapFn]
    have := wrapCodeAux_length_le all f (pcMap all f) f.code
    have := encodeFnsWords_wrap_le all rest
    omega

private theorem wrap_modFits {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0) :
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

private theorem trap_modFits : ModFits trapMod0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro fn hfn
  simp only [trapMod0, List.mem_singleton] at hfn
  subst hfn
  simp [Instr0Fits, mkTrap, mkInstr0, abiNumArgs, opTrap]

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
    (encodeMod0Words (emitMod progBs)).length ≤ 2 * (progBs.length / 8) + 4 := by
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

/-! ## 3. WP Proofs -/

private theorem iv_if_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]
private theorem iv_if_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

set_option hygiene false in
/-- Closes a `Q (1|0, ()) m` leaf of `jea_instr_valid` from `hbdef : <instrValidRaw> = b`. -/
local macro "iv_close" : tactic => `(tactic| (
  cases b
  all_goals first
    | exact hQ
    | (clear hQ hm hv hfit hlenLt hnfLt hnrMax
       try simp only [BitVec.toNat_eq, BitVec.toNat_umod, bvsh8, bvsh16, bvsh24, bvsh32,
         BitVec.reduceToNat] at *
       simp (disch := omega) only [iv_if_pos, iv_if_neg, getFn?_none_of_ge, decide_eq_true_eq,
         decide_eq_false_iff_not, Bool.false_eq_true, Bool.true_eq_false] at hbdef
       all_goals (exfalso; omega))))

set_option linter.unusedSimpArgs false in
theorem jea_instr_valid_wp (Γ : Env) (hFind : Γ.Has "lqb0_find_fn" lqb0FindFnSpec)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, jeaInstrValidSpec xs m Q X → Func.wp Γ jea_instr_valid_body xs m Q X := by
  rintro ⟨modPtr, numFns, nr, codeLen, w, ⟨⟩⟩ m Q X ⟨progBs, m0, fn, R, hv, hnf, hnr, hnrMax,
    hcl, hm, hQ⟩
  unfold Func.wp jea_instr_valid_body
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
  refine wp_call_find_fn hFind progBs m0 R modPtr _ rfl ?_ hv hlt hm fun off hoff => ?_
  · show (w >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = _
    rw [bvsh32]; omega
  c0_hfast_nogrp_nobound
  refine wp_call_load_le8 hLoad progBs R modPtr
    (8 * fnWordOff m0.fns (w.toNat / 4294967296 % 4294967296)) rfl ?_ hfit (by omega) hm
    fun hdr hhdr => ?_
  · subst hoff; simp [BitVec.toNat_mul]; omega
  c0_hfast_nogrp_nobound
  all_goals (rw [hcallee] at hbdef; iv_close)

private theorem isGuardedOp_char (op : Nat) :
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

private theorem wp_call_instr_valid {Γ : Env}
    (hValid : Γ.Has "jea_instr_valid" jeaInstrValidSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hnf : a2.val.toNat = m0.fns.length)
    (hnr : a3.val.toNat = fn.numRegs) (hnrMax : fn.numRegs ≤ maxRegs)
    (hcl : a4.val.toNat = fn.code.length) (hm : (Eq (progBs.At a1.val) ⋆ R) m)
    (w : BitVec 64) (hw : a5.val = w)
    (hk : wp Γ Q X (k ((if instrValidRaw m0.fns fn (decodeInstr0 w.toNat) then 1#64 else 0#64),
      ())) m) :
    wp Γ Q X (.call "jea_instr_valid" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hValid (a1.val, a2.val, a3.val, a4.val, a5.val, ()) m _ X
      ⟨progBs, m0, fn, R, hv, hnf, hnr, hnrMax, hcl, hm, hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

set_option linter.unusedSimpArgs false in
theorem jea_emit_len_wp (Γ : Env) (hValid : Γ.Has "jea_instr_valid" jeaInstrValidSpec) :
    ∀ xs m Q X, jeaEmitLenSpec xs m Q X → Func.wp Γ jea_emit_len_body xs m Q X := by
  rintro ⟨modPtr, numFns, nr, codeLen, w, ⟨⟩⟩ m Q X ⟨progBs, m0, fn, R, hv, hnf, hnr, hnrMax,
    hcl, hm, hQ⟩
  unfold Func.wp jea_emit_len_body
  have hwlt := w.isLt
  c0_hfast_nogrp_nobound
  refine wp_call_instr_valid hValid progBs m0 fn R hv hnf hnr hnrMax hcl hm w rfl ?_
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

private theorem jumpTargetOk_char (code : List Instr0) (ins : Instr0) :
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
theorem jea_jump_ok_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec) :
    ∀ xs m Q X, jeaJumpOkSpec xs m Q X → Func.wp Γ jea_jump_ok_body xs m Q X := by
  rintro ⟨modPtr, codeWi, codeLen, w, ⟨⟩⟩ m Q X ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hcl, hm, hQ⟩
  unfold Func.wp jea_jump_ok_body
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
    · -- imm ≥ codeLen
      have hge : fn.code.length ≤ w.toNat / 4294967296 % 4294967296 := by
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
        dsimp only [maxArenaLen] at hlenLt
        omega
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

private theorem guardAtOk_char (code : List Instr0) (pc : Nat) (ins : Instr0) :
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

private theorem decodeInstr0_eq_checkMem {x a b : Nat} (hx : x < 2 ^ 64) (ha : a < 256)
    (hb : b < 4294967296) :
    decodeInstr0 x = mkSfiCheckMem a b ↔ x = 27 + a * 65536 + b * 4294967296 := by
  rw [decodeInstr0_eq]
  simp only [mkSfiCheckMem, mkInstr0, opSfiCheckMem, Instr0.mk.injEq]
  omega

private theorem decodeInstr0_eq_checkDepth {x : Nat} (hx : x < 2 ^ 64) :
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

private theorem wp_call_mem_width {Γ : Env} (h : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} (op : BitVec 64) (hop : a.val = op)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (memOpWidth op.toNat), ())) m) :
    wp Γ Q X (.call "lqb0_mem_width" (as := [i64]) (bs := [i64]) (a, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, h (a.val, ()) m _ X (hop ▸ hk), fun _ _ h => h,
    fun _ _ _ _ h => h⟩

private theorem guard_cmp_iff (pw x : BitVec 64) (b : Nat) (hx : x.toNat < 256) (hb : b ≤ 8) :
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

set_option hygiene false in
/-- Normalizes the `BitVec` branch conditions to `Nat` and closes a `Q v m` leaf from `hQ`. -/
local macro "leaf_close" : tactic => `(tactic| (
  try simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bvsh8, bvsh16, bvsh24, bvsh32,
    BitVec.reduceToNat] at *
  simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true, decide_eq_false,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_and, Bool.false_and,
    ↓reduceIte] at hQ
  exact hQ))

set_option hygiene false in
/-- Normalizes the `BitVec` branch conditions to `Nat` (in all hypotheses). -/
local macro "bv_norm" : tactic => `(tactic| (
  try simp only [BitVec.toNat_eq, BitVec.le_def, BitVec.lt_def, BitVec.toNat_umod,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bvsh8, bvsh16, bvsh24, bvsh32,
    BitVec.reduceToNat] at *))

set_option linter.unusedSimpArgs false in
theorem jea_guard_ok_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hMemW : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec) :
    ∀ xs m Q X, jeaGuardOkSpec xs m Q X → Func.wp Γ jea_guard_ok_body xs m Q X := by
  rintro ⟨modPtr, codeWi, pc, w, ⟨⟩⟩ m Q X ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hpc, hm, hQ⟩
  unfold Func.wp jea_guard_ok_body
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
           dsimp only [maxArenaLen] at hlenLt
           omega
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
           dsimp only [maxArenaLen] at hlenLt
           omega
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

private theorem pcMap_step' (fns : List FlatFn0) (fn : FlatFn0) (acc : Nat) (code : List Instr0)
    {i : Nat} {ins : Instr0} (h : getInstr? code i = some ins) :
    nthNat (buildPcMapAux fns fn acc code) (i + 1) =
      nthNat (buildPcMapAux fns fn acc code) i + emitLen fns fn ins := by
  induction code generalizing acc i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero =>
      cases h
      cases rest <;> simp [buildPcMapAux, nthNat]
    | succ k =>
      simp only [buildPcMapAux, nthNat]
      exact ih (acc + emitLen fns fn x) h

private theorem nthNat_pcMap_zero (fns : List FlatFn0) (fn : FlatFn0) :
    nthNat (pcMap fns fn) 0 = 0 := by
  unfold pcMap; cases fn.code <;> rfl

private theorem nthNat_pcMap_le (fns : List FlatFn0) (fn : FlatFn0) (i : Nat) :
    nthNat (pcMap fns fn) i ≤ 2 * fn.code.length := by
  have h := nthNat_lt (l := pcMap fns fn) (B := 2 * fn.code.length + 1)
    (fun v hv => by have := buildPcMapAux_le fns fn fn.code 0 v hv; omega) (by omega) i
  omega

private theorem wp_call_emit_len {Γ : Env}
    (hEmitLen : Γ.Has "jea_emit_len" jeaEmitLenSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hnf : a2.val.toNat = m0.fns.length)
    (hnr : a3.val.toNat = fn.numRegs) (hnrMax : fn.numRegs ≤ maxRegs)
    (hcl : a4.val.toNat = fn.code.length) (hm : (Eq (progBs.At a1.val) ⋆ R) m)
    (w : BitVec 64) (hw : a5.val = w)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (emitLen m0.fns fn (decodeInstr0 w.toNat)), ())) m) :
    wp Γ Q X (.call "jea_emit_len" (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hEmitLen (a1.val, a2.val, a3.val, a4.val, a5.val, ()) m _ X
      ⟨progBs, m0, fn, R, hv, hnf, hnr, hnrMax, hcl, hm, hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem jea_pc_map_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hEmitLen : Γ.Has "jea_emit_len" jeaEmitLenSpec) :
    ∀ xs m Q X, jeaPcMapSpec xs m Q X → Func.wp Γ jea_pc_map_body xs m Q X := by
  rintro ⟨modPtr, numFns, nr, codeLen, codeWi, k, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fi, fn, R, hv, hfn, hnf, hnr, hcl, hcwi, hk, hm, hQ⟩
  unfold Func.wp jea_pc_map_body
  obtain ⟨hlenLt, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  obtain ⟨-, hnrMax, hoffLe, -, -, -, hins⟩ := validModBytes_fn_props hv hfn
  dsimp only [maxArenaLen] at hlenLt
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (acc, i, ()) m' =>
    i.toNat ≤ k.toNat ∧ acc = BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) i.toNat) ∧ m' = m
  c0_hfast_nogrp_nobound
  refine wp_loop_inv Inv (fun (_, i, ()) _ => k.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (acc, i, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨Nat.zero_le _, ?_, rfl⟩
    rw [show (0 : BitVec 64).toNat = 0 from rfl, nthNat_pcMap_zero]; rfl
  · rcases hInv with ⟨hik, hacc, hmEq⟩
    subst hmEq
    subst hacc
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hilt : i.toNat < k.toNat := by bv_omega
      obtain ⟨ins, hget⟩ := getInstr?_exists_of_lt (by omega : i.toNat < fn.code.length)
      have hdec := (hins _ ins hget).2
      refine wp_call_load_le8 hLoad progBs R modPtr (8 * (fnWordOff m0.fns fi + 1 + i.toNat)) rfl
        ?_ hfit (by omega) hm fun wv hwv => ?_
      · show ((codeWi + i) * 8).toNat = _
        simp only [BitVec.toNat_mul, BitVec.toNat_add, hcwi, BitVec.reduceToNat]
        omega
      refine wp_call_emit_len hEmitLen progBs m0 fn R hv hnf hnr hnrMax hcl hm wv rfl ?_
      rw [← hwv] at hdec
      rw [hdec]
      c0_hfast_nogrp_nobound
      have hinext : (i + 1).toNat = i.toNat + 1 := by bv_omega
      refine ih _ _ (by dsimp only; rw [hinext]; omega) ⟨by rw [hinext]; omega, ?_, rfl⟩
      rw [hinext]
      unfold pcMap
      rw [pcMap_step' m0.fns fn 0 fn.code hget]
      have h1 := nthNat_pcMap_le m0.fns fn i.toNat
      have h2 := emitLen_le m0.fns fn ins
      unfold pcMap at h1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · have hieq : i.toNat = k.toNat := by bv_omega
      rw [hieq]; exact hQ

private theorem getFn?_mem {fns : List FlatFn0} {j : Nat} {fn : FlatFn0}
    (h : getFn? fns j = some fn) :
    fn ∈ fns := by
  induction fns generalizing j with
  | nil => cases h
  | cons f rest ih =>
    cases j with
    | zero => cases h; simp
    | succ j => exact List.mem_cons_of_mem _ (ih h)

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

private theorem wp_call_guard_ok {Γ : Env} (hGuard : Γ.Has "jea_guard_ok" jeaGuardOkSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfn : getFn? m0.fns fi = some fn)
    (hcwi : a2.val.toNat = fnWordOff m0.fns fi + 1) (pcN : Nat) (hpcN : a3.val.toNat = pcN)
    (hpc : pcN < fn.code.length)
    (hm : (Eq (progBs.At a1.val) ⋆ R) m) (w : BitVec 64) (hw : a4.val = w)
    (hk : wp Γ Q X (k ((if guardAtOk fn.code pcN (decodeInstr0 w.toNat) then 1#64
      else 0#64), ())) m) :
    wp Γ Q X (.call "jea_guard_ok" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hGuard (a1.val, a2.val, a3.val, a4.val, ()) m _ X
      ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hpcN ▸ hpc, hm, hpcN ▸ hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_call_jump_ok {Γ : Env} (hJump : Γ.Has "jea_jump_ok" jeaJumpOkSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfn : getFn? m0.fns fi = some fn)
    (hcwi : a2.val.toNat = fnWordOff m0.fns fi + 1) (hcl : a3.val.toNat = fn.code.length)
    (hm : (Eq (progBs.At a1.val) ⋆ R) m) (w : BitVec 64) (hw : a4.val = w)
    (hk : wp Γ Q X (k ((if jumpTargetOk fn.code (decodeInstr0 w.toNat) then 1#64 else 0#64),
      ())) m) :
    wp Γ Q X (.call "jea_jump_ok" (as := [i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hJump (a1.val, a2.val, a3.val, a4.val, ()) m _ X
      ⟨progBs, m0, fi, fn, R, hv, hfn, hcwi, hcl, hm, hw ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem nsr (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

/-- Header fields of function `fi` as `BitVec` extractions of its loaded header word. -/
private theorem hdr_fields {progBs : List UInt8} {m0 : FlatMod0} (hv : ValidModBytes progBs m0)
    {fi : Nat} {fn : FlatFn0} (hfn : getFn? m0.fns fi = some fn) (hdr : BitVec 64)
    (hh : hdr.toNat = loadLE (bytesToNats progBs) (8 * fnWordOff m0.fns fi) 8) :
    hdr.toNat / 256 % 256 = fn.numRegs ∧ hdr.toNat / 4294967296 = fn.code.length ∧
      hdr.toNat % 256 = fn.numArgs := by
  obtain ⟨-, -, -, hna, hnr, hcl, -⟩ := validModBytes_fn_props hv hfn
  have hlt := hdr.isLt
  rw [← hh, nsr] at hnr hcl
  rw [← hh] at hna
  refine ⟨by simpa using hnr, ?_, hna⟩
  have : hdr.toNat / 2 ^ 32 < u32Mod := by dsimp only [u32Mod]; omega
  rw [Nat.mod_eq_of_lt this] at hcl
  simpa using hcl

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
theorem jea_module_ok_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hValid : Γ.Has "jea_instr_valid" jeaInstrValidSpec)
    (hGuard : Γ.Has "jea_guard_ok" jeaGuardOkSpec)
    (hJump : Γ.Has "jea_jump_ok" jeaJumpOkSpec) :
    ∀ xs m Q X, jeaModuleOkSpec xs m Q X → Func.wp Γ jea_module_ok_body xs m Q X := by
  rintro ⟨modPtr, numFns, ⟨⟩⟩ m Q X ⟨progBs, m0, R, hv, hnf, hm, hQ⟩
  unfold Func.wp jea_module_ok_body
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
      refine wp_call_load_le8 hLoad progBs R modPtr (8 * fnWordOff m0.fns fi.toNat) rfl ?_ hfit
        (by omega) hm fun hdr hhdr => ?_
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
        refine wp_call_load_le8 hLoad progBs R modPtr
          (8 * (fnWordOff m0.fns fi.toNat + 1 + (fn.code.length - 1))) rfl ?_ hfit (by omega) hm
          fun lw hlw => ?_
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
              refine wp_call_load_le8 hLoad progBs R modPtr
                (8 * (fnWordOff m0.fns fi.toNat + 1 + pc.toNat)) rfl ?_ hfit (by omega) hm
                fun wv hwv => ?_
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
              refine wp_call_instr_valid hValid progBs m0 fn R hv hnf hnrA hnrMax hclA hm wv rfl ?_
              rw [hdec]
              cases hb : instrValidRaw m0.fns fn ins <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> c0_hfast_nogrp_nobound
              all_goals try (exfalso; revert hc; decide)
              · apply hnotok fi.toNat fn hfn
                cases h : fnOkBool m0.fns fn
                · rfl
                · have := (fnOk_parts h _ _ hget).1; rw [hb] at this; cases this
              · refine wp_call_guard_ok hGuard progBs m0 fi.toNat fn R hv hfn
                  ?_ pc.toNat rfl hpcLt hm wv rfl ?_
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
                · refine wp_call_jump_ok hJump progBs m0 fi.toNat fn R hv hfn
                    ?_ hclA hm wv rfl ?_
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
            · -- inner loop exit
              have hpcEq : pc.toNat = fn.code.length := by bv_norm; omega
              have hfnOk : fnOkBool m0.fns fn = true := by
                refine fnOk_of_parts hpos hlast ?_ fun p ins hget => ?_
                · rw [isTerminatorOp_char, hlop]; simp only [decide_eq_true_eq]; omega
                · exact hpcOk p ins (by rw [hpcEq]; exact getInstr?_lt_length hget) hget
              have hfiNext : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
              refine ih _ _ (by dsimp only; rw [hfiNext]; omega)
                ⟨by rw [hfiNext]; omega, ?_, ?_, rfl⟩
              · rw [hfiNext, fnWordOff_succ m0.fns fi.toNat fn hfn]
                simp only [BitVec.toNat_add, bvsh32, hwiEq, BitVec.reduceToNat]
                omega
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
    · -- outer exit
      have hfiEq : fi.toNat = numFns.toNat := by bv_omega
      have : moduleOkBool m0 = true := by
        rw [moduleOk_iff hv]
        intro j fn hfn
        exact hprev j fn (by have := getFn?_lt_length hfn; omega) hfn
      rw [this] at hQ; exact hQ

/-! ### `jea_wrap_fn` helpers -/

private theorem enc_dec {x : Nat} (hx : x < 2 ^ 64) : encodeInstr0 (decodeInstr0 x) = x := by
  rw [decodeInstr0_eq]; simp only [encodeInstr0, u32Mod]; omega

private theorem enc_trap : encodeInstr0 mkTrap = 29 := rfl

private theorem enc_depth : encodeInstr0 mkSfiCheckDepth = 28 := rfl

private theorem enc_chk {a b : Nat} (ha : a < 256) (hb : b < 4294967296) :
    encodeInstr0 (mkSfiCheckMem a b) = 27 + a * 65536 + b * 4294967296 := by
  simp only [encodeInstr0, mkSfiCheckMem, mkInstr0, opSfiCheckMem, u32Mod]; omega

private theorem enc_imm {x pm : Nat} (_hx : x < 2 ^ 64) (hpm : pm < 4294967296) :
    encodeInstr0 { decodeInstr0 x with imm := pm } = x % 4294967296 + pm * 4294967296 := by
  rw [decodeInstr0_eq]; simp only [encodeInstr0, u32Mod]; omega

private theorem emitInstr_char (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) (ins : Instr0) :
    emitInstr fns fn pm ins =
      if instrValidRaw fns fn ins = false then [mkTrap]
      else if 17 ≤ ins.op ∧ ins.op ≤ 22 then [mkSfiCheckMem ins.src1 (memOpWidth ins.op), ins]
      else if ins.op = 25 then [mkSfiCheckDepth, ins]
      else if ins.op = 23 ∨ ins.op = 24 then [{ ins with imm := nthNat pm ins.imm }]
      else [ins] := by
  unfold emitInstr
  cases hvr : instrValidRaw fns fn ins
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases ins with ⟨op, d, s1, s2, imm⟩
    dsimp only
    by_cases hop : op < 30
    · iterate 30
        rcases op with _ | op
        · simp [opKind]
      omega
    · rw [opKind_lt30 _ (by omega)]
      simp only [show ¬ (17 ≤ op ∧ op ≤ 22) by omega, show ¬ op = 25 by omega,
        show ¬ (op = 23 ∨ op = 24) by omega, Bool.true_eq_false, ↓reduceIte]

private theorem wrapCodeAux_eq (fns : List FlatFn0) (fn : FlatFn0) (pm : List Nat) :
    ∀ code : List Instr0,
      wrapCodeAux fns fn pm code = code.flatMap (emitInstr fns fn pm) ++ [mkTrap]
  | [] => rfl
  | ins :: rest => by
    simp only [wrapCodeAux, List.flatMap_cons, List.append_assoc, wrapCodeAux_eq fns fn pm rest]

private theorem list_set_tail {α : Type} (pre ws : List α) (k : Nat) (v : α)
    (hk : pre.length = k) (hlt : k < ws.length) :
    (pre ++ ws.drop k).set k v = (pre ++ [v]) ++ ws.drop (k + 1) := by
  subst hk
  have hd : ws.drop pre.length = ws[pre.length] :: ws.drop (pre.length + 1) :=
    List.drop_eq_getElem_cons hlt
  rw [List.set_append_right _ _ (by omega), Nat.sub_self, hd]
  simp only [List.set_cons_zero, List.append_assoc, List.singleton_append]

private theorem list_set_head {α : Type} (ws X : List α) (wo : Nat) (v : α) (hlt : wo < ws.length) :
    (ws.take (wo + 1) ++ X).set wo v = ws.take wo ++ v :: X := by
  rw [List.set_append_left _ _ (by simp; omega), List.take_succ_eq_append_getElem hlt]
  rw [List.set_append_right _ _ (by simp; omega)]
  simp [List.length_take, show min wo ws.length = wo by omega]

private def wchunk (fns : List FlatFn0) (fn : FlatFn0) (mode0 : Bool) (ins : Instr0) : List Nat :=
  if mode0 then [encodeInstr0 ins] else (emitInstr fns fn (pcMap fns fn) ins).map encodeInstr0

private theorem wchunk_length_le (fns : List FlatFn0) (fn : FlatFn0) (mode0 : Bool) (ins : Instr0) :
    (wchunk fns fn mode0 ins).length ≤ 2 := by
  unfold wchunk; split
  · simp
  · simp only [List.length_map]; exact emitInstr_length_le _ _ _ _

private theorem flatMap_wchunk_length_le (fns : List FlatFn0) (fn : FlatFn0) (mode0 : Bool) :
    ∀ l : List Instr0, (l.flatMap (wchunk fns fn mode0)).length ≤ 2 * l.length
  | [] => by simp
  | x :: r => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := wchunk_length_le fns fn mode0 x
    have := flatMap_wchunk_length_le fns fn mode0 r
    omega

private theorem take_succ_of_getInstr {code : List Instr0} {pc : Nat} {ins : Instr0}
    (h : getInstr? code pc = some ins) : code.take (pc + 1) = code.take pc ++ [ins] := by
  induction code generalizing pc with
  | nil => cases h
  | cons x rest ih =>
    cases pc with
    | zero => cases h; simp
    | succ p => simp only [List.take_succ_cons, List.cons_append]; rw [ih h]

private theorem wp_store_ws {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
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

private theorem bv_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem chk_val (x : BitVec 64) (b : Nat) (hx : x.toNat < 256) (hb : b ≤ 8) :
    (27 + x * 65536 + BitVec.ofNat 64 b * 4294967296 : BitVec 64) =
      BitVec.ofNat 64 (27 + x.toNat * 65536 + b * 4294967296) := by
  have h := (guard_cmp_iff (27 + x * 65536 + BitVec.ofNat 64 b * 4294967296) x b hx hb).mp rfl
  apply BitVec.eq_of_toNat_eq
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem wp_call_pc_map {Γ : Env} (hPcMap : Γ.Has "jea_pc_map" jeaPcMapSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn : FlatFn0) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfn : getFn? m0.fns fi = some fn)
    (hnf : a2.val.toNat = m0.fns.length) (hnr : a3.val.toNat = fn.numRegs)
    (hcl : a4.val.toNat = fn.code.length) (hcwi : a5.val.toNat = fnWordOff m0.fns fi + 1)
    (kN : Nat) (hkN : a6.val.toNat = kN) (hk : kN ≤ fn.code.length)
    (hm : (Eq (progBs.At a1.val) ⋆ R) m)
    (hcont : wp Γ Q X (k (BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) kN), ())) m) :
    wp Γ Q X (.call "jea_pc_map" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hPcMap (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
      ⟨progBs, m0, fi, fn, R, hv, hfn, hnf, hnr, hcl, hcwi, hkN ▸ hk, hm, hkN ▸ hcont⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem enc_with (i : Instr0) (p : Nat) :
    encodeInstr0 { i with imm := p } =
      encodeInstr0 i % 4294967296 + p % 4294967296 * 4294967296 := by
  cases i; simp only [encodeInstr0, u32Mod]; omega

private theorem imm_val (x : BitVec 64) (p : Nat) (hp : p < 4294967296) :
    (x % 4294967296 + BitVec.ofNat 64 p * 4294967296 : BitVec 64) =
      BitVec.ofNat 64 (x.toNat % 4294967296 + p * 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  have h42 : (4294967296 : BitVec 64).toNat = 4294967296 := rfl
  have hx := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_umod, BitVec.toNat_mul, BitVec.toNat_ofNat, h42,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := p) (by omega),
    Nat.mod_eq_of_lt (a := p * 4294967296) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat % 4294967296 + p * 4294967296) (by omega)]

set_option hygiene false in
/-- `jea_wrap_fn`: one store, then loop back with the updated invariant (needs `hch`). -/
local macro "wf_fin1" : tactic => `(tactic| (
  refine wp_store_ws (A := Eq (progBs.At modPtr)) o o.toNat rfl rfl hpreLen (by omega)
    hmem fun m2 hm2 => ?_
  c0_hfast_nobound
  refine ih _ _ (by dsimp only; rw [hpcN]; omega) ⟨by rw [hpcN]; omega, ?_, ?_⟩
  · rw [hpcN, hPs, List.length_append, hch, hoN]; simp; omega
  · rw [hpcN, hPs, hch, hoN]; simpa [List.append_assoc] using hm2))

set_option hygiene false in
/-- `jea_wrap_fn`: two stores, then loop back with the updated invariant (needs `hch`). -/
local macro "wf_fin2" : tactic => `(tactic| (
  refine wp_store_ws (A := Eq (progBs.At modPtr)) o o.toNat rfl rfl hpreLen (by omega)
    hmem fun m2 hm2 => ?_
  c0_hfast_nobound
  refine wp_store_ws (A := Eq (progBs.At modPtr)) (o + 1) (o.toNat + 1) rfl hoN
    (by simp only [List.length_append, List.length_singleton, hpreLen])
    (by omega) hm2 fun m3 hm3 => ?_
  c0_hfast_nobound
  have hoN2 : (o + 2).toNat = o.toNat + 2 := by bv_omega
  refine ih _ _ (by dsimp only; rw [hpcN]; omega) ⟨by rw [hpcN]; omega, ?_, ?_⟩
  · rw [hpcN, hPs, List.length_append, hch, hoN2]; simp; omega
  · rw [hpcN, hPs, hch, hoN2]; simpa [List.append_assoc] using hm3))

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem jea_wrap_fn_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hMemW : Γ.Has "lqb0_mem_width" lqb0MemWidthSpec)
    (hValid : Γ.Has "jea_instr_valid" jeaInstrValidSpec)
    (hPcMap : Γ.Has "jea_pc_map" jeaPcMapSpec) :
    ∀ xs m Q X, jeaWrapFnSpec xs m Q X → Func.wp Γ jea_wrap_fn_body xs m Q X := by
  rintro ⟨modPtr, numFns, wi, wsPtr, wo, mode, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fi, fn, ws, R, hv, hfn, hnf, hwi, hcap, hws64, hm, hQ⟩
  unfold Func.wp jea_wrap_fn_body
  obtain ⟨hlenLt, -⟩ := validModBytes_props hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  dsimp only [maxArenaLen] at hlenLt
  obtain ⟨hnaLe, hnrMax, hoffLe, -, -, -, hins⟩ := validModBytes_fn_props hv hfn
  refine wp_call_load_le8 hLoad progBs (array64 wsPtr ws ⋆ R) modPtr (8 * fnWordOff m0.fns fi) rfl
    ?_ hfit (by omega) (by framecalc using hm) fun hdr hhdr => ?_
  · show (wi * 8).toNat = _
    simp only [BitVec.toNat_mul, hwi, BitVec.reduceToNat]; omega
  obtain ⟨hnrv, hclv, hnav⟩ := hdr_fields hv hfn hdr hhdr
  have hwsLen : wo.toNat + 2 * fn.code.length + 2 ≤ ws.length := hcap
  let P : Nat → List (BitVec 64) := fun pc =>
    ((fn.code.take pc).flatMap (wchunk m0.fns fn (mode == 0#64))).map (BitVec.ofNat 64)
  have hPlen : ∀ pc, (P pc).length ≤ 2 * pc := fun pc => by
    simp only [P, List.length_map]
    have := flatMap_wchunk_length_le m0.fns fn (mode == 0#64) (fn.code.take pc)
    simp only [List.length_take] at this; omega
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (o, pc, ()) m' =>
    pc.toNat ≤ fn.code.length ∧ o.toNat = wo.toNat + 1 + (P pc.toNat).length ∧
    (Eq (progBs.At modPtr) ⋆ array64 wsPtr ((ws.take (wo.toNat + 1) ++ P pc.toNat) ++
      ws.drop o.toNat) ⋆ R) m'
  c0_hfast_nogrp_nobound
  refine wp_loop_inv Inv (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
    (fun J hJ => ?_) (fun J (o, pc, ()) m' hInv ih => ?_)
  · c0_hfast_nogrp_nobound
    apply hJ
    refine ⟨Nat.zero_le _, ?_, ?_⟩
    · show (wo + 1).toNat = _
      simp only [P, BitVec.toNat_add, BitVec.reduceToNat, List.take_zero, List.flatMap_nil,
        List.map_nil, List.length_nil]
      omega
    · have ho : (wo + 1).toNat = wo.toNat + 1 := by bv_omega
      show (Eq (progBs.At modPtr) ⋆
        array64 wsPtr ((ws.take (wo.toNat + 1) ++ P (0 : BitVec 64).toNat) ++
        ws.drop (wo + 1).toNat) ⋆ R) m
      simp only [P, ho, show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.flatMap_nil,
        List.map_nil, List.append_nil, List.take_append_drop]
      exact hm
  · rcases hInv with ⟨hpcLe, hoEq, hmem⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hpcLt : pc.toNat < fn.code.length := by bv_norm; omega
      obtain ⟨ins, hget⟩ := getInstr?_exists_of_lt hpcLt
      have hdec := (hins _ ins hget).2
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * (fnWordOff m0.fns fi + 1 + pc.toNat)) rfl
        ?_ hfit (by omega) (by framecalc using hmem) fun wv hwv => ?_
      · show ((wi + 1 + pc) * 8).toNat = _
        simp only [BitVec.toNat_mul, BitVec.toNat_add, hwi, BitVec.reduceToNat]; omega
      rw [← hwv] at hdec
      have hinsEq : ins = decodeInstr0 wv.toNat := hdec.symm
      have hwvlt := wv.isLt
      have hPs : P (pc.toNat + 1) =
          P pc.toNat ++ (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) := by
        simp only [P, take_succ_of_getInstr hget, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_append]
      have hpcN : (pc + 1).toNat = pc.toNat + 1 := by bv_omega
      have hPl := hPlen pc.toNat
      have hpreLen : (ws.take (wo.toNat + 1) ++ P pc.toNat).length = o.toNat := by
        simp only [List.length_append, List.length_take]; omega
      have hoN : (o + 1).toNat = o.toNat + 1 := by bv_omega
      c0_hfast_nobound
      all_goals try (exfalso; contradiction)
      all_goals try (exfalso; revert hc; decide)
      all_goals first
        | (have hmode : mode = 0#64 := by assumption
           have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) = [wv] := by
             rw [hmode]; simp [wchunk, hinsEq, enc_dec hwvlt, bv_ofNat_toNat]
           refine wp_store_ws (A := Eq (progBs.At modPtr)) o o.toNat rfl rfl hpreLen (by omega)
             hmem fun m2 hm2 => ?_
           c0_hfast_nobound
           refine ih _ _ (by dsimp only; rw [hpcN]; omega) ⟨by rw [hpcN]; omega, ?_, ?_⟩
           · rw [hpcN, hPs, List.length_append, hch, hoN]; simp; omega
           · rw [hpcN, hPs, hch, hoN]
             simpa [List.append_assoc] using hm2)
        | skip
      have hmode : ¬ mode = 0#64 := by assumption
      have hmb : (mode == 0#64) = false := by simp [hmode]
      have hnrA : ((hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % 256).toNat =
          fn.numRegs := by
        simp only [BitVec.toNat_umod, bvsh8, BitVec.reduceToNat]; omega
      have hclA : (hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat =
          fn.code.length := by
        rw [bvsh32]; omega
      have hmem' : (Eq (progBs.At modPtr) ⋆ (array64 wsPtr ((ws.take (wo.toNat + 1) ++
          P pc.toNat) ++ ws.drop o.toNat) ⋆ R)) m' := by framecalc using hmem
      refine wp_call_instr_valid hValid progBs m0 fn _ hv hnf hnrA hnrMax hclA hmem' wv rfl ?_
      rw [← hinsEq]
      have hop : ins.op = wv.toNat % 256 := by rw [hinsEq, decodeInstr0_eq]
      have hs1 : ins.src1 = wv.toNat / 65536 % 256 := by rw [hinsEq, decodeInstr0_eq]
      have himm : ins.imm = wv.toNat / 4294967296 % 4294967296 := by
        rw [hinsEq, decodeInstr0_eq]
      have hencI : encodeInstr0 ins = wv.toNat := by rw [hinsEq, enc_dec hwvlt]
      cases hb : instrValidRaw m0.fns fn ins <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        c0_hfast_nobound
      all_goals try (exfalso; contradiction)
      all_goals try (exfalso; revert hc; decide)
      · have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) = [29#64] := by
          rw [hmb]; simp only [wchunk, emitInstr_char, hb, ↓reduceIte, List.map_cons,
            List.map_nil, enc_trap, Bool.false_eq_true]
        wf_fin1
      · refine wp_call_mem_width hMemW (wv % 256) rfl ?_
        c0_hfast_nobound
        have hwd := memOpWidth_le (wv.toNat % 256)
        have hx : ((wv >>> (OfNat.ofNat (OfNat.ofNat 16 : Nat) : Nat)) % 256).toNat =
            ins.src1 := by
          simp only [BitVec.toNat_umod, bvsh16, BitVec.reduceToNat]; omega
        have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) =
            [27 + (wv >>> (OfNat.ofNat (OfNat.ofNat 16 : Nat) : Nat)) % 256 * 65536 +
              BitVec.ofNat 64 (memOpWidth (wv % 256).toNat) * 4294967296, wv] := by
          rw [hmb, chk_val _ _ (by omega) (memOpWidth_le _), hx]
          bv_norm
          have hsrc1lt : ins.src1 < 256 := by omega
          have hmwlt : memOpWidth ins.op < 4294967296 :=
            Nat.lt_of_le_of_lt (memOpWidth_le _) (by decide)
          simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            hencI, bv_ofNat_toNat, ← hop, enc_chk hsrc1lt hmwlt]
        wf_fin2
      · have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) = [28#64, wv] := by
          bv_norm
          rw [hmb]
          simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            hencI, bv_ofNat_toNat, enc_depth]
        wf_fin2
      · have hvr := hb
        rw [instrValidRaw_char] at hvr
        have hop2 : ins.op = 23 ∨ ins.op = 24 := by bv_norm; omega
        simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true_eq] at hvr
        clear hop2
        have himmLe : ins.imm ≤ fn.code.length := by
          split at hvr <;> simp only [decide_eq_true_eq] at hvr <;> omega
        have hk32 : (wv >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = ins.imm := by
          rw [bvsh32]; omega
        refine wp_call_pc_map hPcMap progBs m0 fi fn
          (array64 wsPtr ((ws.take (wo.toNat + 1) ++ P pc.toNat) ++ ws.drop o.toNat) ⋆ R)
          hv hfn ?_ ?_ ?_ ?_ ins.imm ?_ himmLe ?_ ?_
        · exact hnf
        · exact hnrA
        · exact hclA
        · show (wi + 1).toNat = _
          simp only [BitVec.toNat_add, hwi, BitVec.reduceToNat]; omega
        · exact hk32
        · exact hmem'
        c0_hfast_nobound
        have hpmle := nthNat_pcMap_le m0.fns fn ins.imm
        have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) =
            [wv % 4294967296 +
              BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) ins.imm) * 4294967296] := by
          rw [hmb, imm_val _ _ (by omega)]
          bv_norm
          simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            enc_with, hencI]
          rw [Nat.mod_eq_of_lt (a := nthNat (pcMap m0.fns fn) ins.imm) (by omega)]
        wf_fin1
      · have hvr := hb
        rw [instrValidRaw_char] at hvr
        have hop2 : ins.op = 23 ∨ ins.op = 24 := by bv_norm; omega
        simp (disch := omega) only [iv_if_pos, iv_if_neg, decide_eq_true_eq] at hvr
        clear hop2
        have himmLe : ins.imm ≤ fn.code.length := by
          split at hvr <;> simp only [decide_eq_true_eq] at hvr <;> omega
        have hk32 : (wv >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = ins.imm := by
          rw [bvsh32]; omega
        refine wp_call_pc_map hPcMap progBs m0 fi fn
          (array64 wsPtr ((ws.take (wo.toNat + 1) ++ P pc.toNat) ++ ws.drop o.toNat) ⋆ R)
          hv hfn ?_ ?_ ?_ ?_ ins.imm ?_ himmLe ?_ ?_
        · exact hnf
        · exact hnrA
        · exact hclA
        · show (wi + 1).toNat = _
          simp only [BitVec.toNat_add, hwi, BitVec.reduceToNat]; omega
        · exact hk32
        · exact hmem'
        c0_hfast_nobound
        have hpmle := nthNat_pcMap_le m0.fns fn ins.imm
        have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) =
            [wv % 4294967296 +
              BitVec.ofNat 64 (nthNat (pcMap m0.fns fn) ins.imm) * 4294967296] := by
          rw [hmb, imm_val _ _ (by omega)]
          bv_norm
          simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            enc_with, hencI]
          rw [Nat.mod_eq_of_lt (a := nthNat (pcMap m0.fns fn) ins.imm) (by omega)]
        wf_fin1
      · have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) = [wv] := by
          bv_norm
          rw [hmb]
          simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            hencI, bv_ofNat_toNat]
        wf_fin1
      · exfalso; bv_norm; omega
      · exfalso; bv_norm; omega
      · exfalso; bv_norm; omega
      · have hch : (wchunk m0.fns fn (mode == 0#64) ins).map (BitVec.ofNat 64) = [wv] := by
          bv_norm
          rw [hmb]
          simp (disch := omega) only [wchunk, emitInstr_char, hb, iv_if_pos, iv_if_neg,
            Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            hencI, bv_ofNat_toNat]
        wf_fin1
    · have hpcEq : pc.toNat = fn.code.length := by bv_norm; omega
      rw [hpcEq] at hoEq hmem
      let fnOut := if mode = 0#64 then fn else wrapFn m0.fns fn
      have hfnOutNR : fnOut.numRegs = fn.numRegs := by
        dsimp only [fnOut]; split <;> rfl
      have hfnOutNA : fnOut.numArgs = fn.numArgs := by
        dsimp only [fnOut]; split <;> rfl
      have hfnOutLen : fnOut.code.length ≤ 2 * fn.code.length + 1 := by
        dsimp only [fnOut]; split
        · omega
        · exact wrapCodeAux_length_le m0.fns fn (pcMap m0.fns fn) fn.code
      have hPeqT : ∀ c : List Instr0,
          (c.flatMap (wchunk m0.fns fn true)).map (BitVec.ofNat 64) =
            c.map (fun i => BitVec.ofNat 64 (encodeInstr0 i)) := by
        intro c; induction c with
        | nil => rfl
        | cons x r ih => simp [wchunk, ih]
      have hPeqF : ∀ c : List Instr0,
          (c.flatMap (wchunk m0.fns fn false)).map (BitVec.ofNat 64) =
            (c.flatMap (emitInstr m0.fns fn (pcMap m0.fns fn))).map
              (fun i => BitVec.ofNat 64 (encodeInstr0 i)) := by
        intro c; induction c with
        | nil => rfl
        | cons x r ih => simp [wchunk, ih]
      refine wp_join_group (fun (o', ()) m'' =>
          o'.toNat = wo.toNat + 1 + fnOut.code.length ∧
          (Eq (progBs.At modPtr) ⋆
            array64 wsPtr ((ws.take (wo.toNat + 1) ++
              fnOut.code.map (fun i => BitVec.ofNat 64 (encodeInstr0 i))) ++
              ws.drop o'.toNat) ⋆ R) m'')
        (fun J2 (o', ()) m'' hJ2 => ?_) (fun J2 hJ2 => ?_)
      · obtain ⟨ho', hm''⟩ := hJ2
        rw [Blocks.get_here]
        c0_hfast_nogrp_nobound
        refine wp_store_vm_sep2 wo.toNat (by simp [Arg.val]; bv_omega)
          (by simp only [List.length_append, List.length_take, List.length_map, List.length_drop]
              omega)
          hm'' fun m3 hm3 => ?_
        c0_hfast_nogrp_nobound
        have hwoLt : wo.toNat < ws.length := by omega
        rw [List.append_assoc, list_set_head _ _ _ _ hwoLt] at hm3
        have hoNat : o'.toNat = wo.toNat + (fnOut.code.length + 1) := by omega
        rw [hoNat] at hm3
        have hna256 : fn.numArgs < 256 := by bv_norm; omega
        have hnr256 : fn.numRegs < 256 := by bv_norm; omega
        have hfncl : fnOut.code.length < u32Mod := by dsimp only [u32Mod]; omega
        have h1 : (hdr % (256 : BitVec 64)).toNat = fn.numArgs := by bv_norm; omega
        have h2 : ((hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % (256 : BitVec 64)).toNat =
            fn.numRegs := by
          bv_norm; omega
        have h3 : (o' - wo - (1 : BitVec 64)).toNat = fnOut.code.length := by bv_omega
        have hHdrWord : (hdr % (256 : BitVec 64) +
            (hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat)) % (256 : BitVec 64) *
              (256 : BitVec 64) +
            (o' - wo - (1 : BitVec 64)) * (4294967296 : BitVec 64)) =
            BitVec.ofNat 64 (fnOut.numArgs % 256 + 256 * (fnOut.numRegs % 256) +
              u32Mod * (fnOut.code.length % u32Mod)) := by
          apply BitVec.eq_of_toNat_eq
          rw [hfnOutNA, hfnOutNR, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
            BitVec.toNat_mul, h1, h2, h3, BitVec.toNat_ofNat]
          rw [show BitVec.toNat (256 : BitVec 64) = 256 from rfl,
            show BitVec.toNat (4294967296 : BitVec 64) = 4294967296 from rfl]
          dsimp only [u32Mod] at hfncl ⊢
          rw [Nat.mod_eq_of_lt hna256, Nat.mod_eq_of_lt hnr256, Nat.mod_eq_of_lt hfncl,
            Nat.mod_eq_of_lt (a := fn.numRegs * 256) (by omega),
            Nat.mod_eq_of_lt (a := fn.numArgs + fn.numRegs * 256) (by omega),
            Nat.mod_eq_of_lt (a := fnOut.code.length * 4294967296) (by omega),
            Nat.mod_eq_of_lt
              (a := (fn.numArgs + fn.numRegs * 256) + fnOut.code.length * 4294967296) (by omega),
            Nat.mod_eq_of_lt
              (a := fn.numArgs + 256 * fn.numRegs + 4294967296 * fnOut.code.length) (by omega)]
          omega
        change (Eq (progBs.At modPtr) ⋆ array64 wsPtr _ ⋆ R) m3 at hm3
        dsimp only [Arg.val] at hm3
        rw [show (hdr >>> (OfNat.ofNat 8 : Nat) : BitVec 64) =
            hdr >>> (OfNat.ofNat (OfNat.ofNat 8 : Nat) : Nat) from rfl] at hm3
        rw [hHdrWord] at hm3
        have hm3' : (Eq (progBs.At modPtr) ⋆
            array64 wsPtr (ws.take wo.toNat ++ (encodeFn0Words fnOut).map (BitVec.ofNat 64) ++
              ws.drop (wo.toNat + (encodeFn0Words fnOut).length)) ⋆ R) m3 := by
          simpa only [encodeFn0Words, List.map_cons, List.map_map, Function.comp_def,
            List.length_cons, List.length_map, List.cons_append, List.append_assoc,
            Nat.add_comm 1 fnOut.code.length] using hm3
        have hoEq' : o' = BitVec.ofNat 64 (wo.toNat + (encodeFn0Words fnOut).length) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [encodeFn0Words]; omega)]
          simp [encodeFn0Words]; omega
        rw [hoEq']
        exact hQ m3 hm3'
      · c0_hfast_nogrp_nobound
        · have hmode : ¬ mode = 0#64 := by assumption
          have hmb : (mode == 0#64) = false := by simp [hmode]
          have hPEnd : P fn.code.length =
              (fn.code.flatMap (emitInstr m0.fns fn (pcMap m0.fns fn))).map
                (fun i => BitVec.ofNat 64 (encodeInstr0 i)) := by
            dsimp only [P]; rw [List.take_length, hmb, hPeqF]
          have hlen1 : (ws.take (wo.toNat + 1) ++ P fn.code.length).length = o.toNat := by
            simp [List.length_take]; omega
          have hfnOutC :
              fnOut.code = fn.code.flatMap (emitInstr m0.fns fn (pcMap m0.fns fn)) ++ [mkTrap] :=
            by simp [fnOut, hmode, wrapFn, wrapCodeAux_eq]
          have hoLt : o.toNat < ws.length := by
            have : (P fn.code.length).length ≤ 2 * fn.code.length := hPlen fn.code.length
            omega
          have hW : P fn.code.length ++ [(29 : BitVec 64)] =
              fnOut.code.map (fun i => BitVec.ofNat 64 (encodeInstr0 i)) := by
            rw [hPEnd, hfnOutC, List.map_append]; rfl
          have hLenE : (P fn.code.length).length + 1 = fnOut.code.length := by
            have := congrArg List.length hW; simpa using this
          have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
          refine wp_store_ws (A := Eq (progBs.At modPtr)) o o.toNat rfl rfl hlen1 hoLt hmem
            fun m2 hm2 => ?_
          c0_hfast_nogrp_nobound
          refine hJ2 (o + 1, ()) m2 ⟨by rw [ho1, ← hLenE]; omega, ?_⟩
          dsimp only [Arg.val] at hm2
          simp only [List.append_assoc] at hm2 ⊢
          rw [← hW]
          simp only [List.append_assoc, ho1] at hm2 ⊢
          exact hm2
        · have hmode : mode = 0#64 := by assumption
          have hmb : (mode == 0#64) = true := by simp [hmode]
          have hPEnd : P fn.code.length = fn.code.map (fun i => BitVec.ofNat 64 (encodeInstr0 i)) :=
            by dsimp only [P]; rw [List.take_length, hmb, hPeqT]
          have hfnOutC : fnOut.code = fn.code := by simp [fnOut, hmode]
          refine hJ2 (o, ()) m' ⟨?_, ?_⟩
          · have hLenE : (P fn.code.length).length = fnOut.code.length := by
              have := congrArg List.length hPEnd; rw [hfnOutC]; simpa using this
            omega
          · rw [hfnOutC]; rwa [← hPEnd]

/-! ### `jea_wrap_mod` helpers & proof -/

private theorem encodeFnsWords_append (xs ys : List FlatFn0) :
    encodeFnsWords (xs ++ ys) = encodeFnsWords xs ++ encodeFnsWords ys := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp only [List.cons_append, encodeFnsWords, List.append_assoc, ih]

private theorem getFn?_take_succ {fns : List FlatFn0} {k : Nat} {fn : FlatFn0}
    (h : getFn? fns k = some fn) : fns.take (k + 1) = fns.take k ++ [fn] := by
  induction fns generalizing k with
  | nil => cases h
  | cons x rest ih =>
    cases k with
    | zero => cases h; simp
    | succ p => simp only [List.take_succ_cons, List.cons_append]; rw [ih h]

private theorem getFn?_map {f : FlatFn0 → FlatFn0} {fns : List FlatFn0} {k : Nat} {fn : FlatFn0}
    (h : getFn? fns k = some fn) : getFn? (fns.map f) k = some (f fn) := by
  induction fns generalizing k with
  | nil => cases h
  | cons x rest ih =>
    cases k with
    | zero => cases h; rfl
    | succ p => exact ih h

private theorem encodeFnsWords_take_le (fns : List FlatFn0) (k : Nat) :
    (encodeFnsWords (fns.take k)).length ≤ (encodeFnsWords fns).length := by
  conv => rhs; rw [← List.take_append_drop k fns, encodeFnsWords_append]
  simp

private theorem valid_hdr_words {progBs : List UInt8} {m0 : FlatMod0}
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

private theorem wp_call_wrap_fn {Γ : Env} (hWrapFn : Γ.Has "jea_wrap_fn" jeaWrapFnSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 a3 a4 a5 a6 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (progBs : List UInt8) (m0 : FlatMod0) (fi : Nat) (fn fnOut : FlatFn0)
    (ws : List (BitVec 64)) (R : Mem 64 → Prop)
    (hv : ValidModBytes progBs m0) (hfn : getFn? m0.fns fi = some fn)
    (hfnOut : fnOut = if a6.val = 0#64 then fn else wrapFn m0.fns fn)
    (hnf : a2.val.toNat = m0.fns.length) (hwi : a3.val.toNat = fnWordOff m0.fns fi)
    (hcap : a5.val.toNat + 2 * fn.code.length + 2 ≤ ws.length) (hws64 : 8 * ws.length ≤ 2 ^ 64)
    (hm : (Eq (progBs.At a1.val) ⋆ array64 a4.val ws ⋆ R) m)
    (hk : let words := encodeFn0Words fnOut
      ∀ m', (Eq (progBs.At a1.val) ⋆
        array64 a4.val (ws.take a5.val.toNat ++ words.map (BitVec.ofNat 64) ++
          ws.drop (a5.val.toNat + words.length)) ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 (a5.val.toNat + words.length), ())) m') :
    wp Γ Q X (.call "jea_wrap_fn" (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      (a1, a2, a3, a4, a5, a6, ()) k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X,
    hWrapFn (a1.val, a2.val, a3.val, a4.val, a5.val, a6.val, ()) m _ X
      ⟨progBs, m0, fi, fn, ws, R, hv, hfn, hnf, hwi, hcap, hws64, hm, hfnOut ▸ hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem jea_wrap_mod_wp (Γ : Env) (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hWrapFn : Γ.Has "jea_wrap_fn" jeaWrapFnSpec) :
    ∀ xs m Q X, jeaWrapModSpec xs m Q X → Func.wp Γ jea_wrap_mod_body xs m Q X := by
  rintro ⟨modPtr, wsPtr, mode, ⟨⟩⟩ m Q X ⟨progBs, m0, ws, R, hv, hwsCap, hws64, hm, hQ⟩
  unfold Func.wp jea_wrap_mod_body
  obtain ⟨hlenLt, hmod8, hge2, -, -, -, -, -, hnfLt, -, -⟩ := validModBytes_props hv
  obtain ⟨hw0, hw1⟩ := valid_hdr_words hv
  have hwl := valid_words_length hv
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have hws4 : 4 ≤ ws.length := by omega
  c0_hfast_nogrp_nobound
  refine wp_call_load_le8 hLoad progBs (array64 wsPtr ws ⋆ R) modPtr 0 rfl (by decide) hfit
    (by omega) (by framecalc using hm) fun w0 hw0v => ?_
  c0_hfast_nogrp_nobound
  refine wp_call_load_le8 hLoad progBs (array64 wsPtr ws ⋆ R) modPtr 8 rfl (by decide) hfit
    (by omega) (by framecalc using hm) fun w1 hw1v => ?_
  c0_hfast_nogrp_nobound
  have hm0 : (array64 wsPtr ws ⋆ (Eq (progBs.At modPtr) ⋆ R)) m := by framecalc using hm
  refine wp_store_vm 0 (by simp) (by omega) hm0 fun m1 hm1 => ?_
  c0_hfast_nogrp_nobound
  refine wp_store_vm 1 (by simp <;> decide) (by simp; omega) hm1 fun m2 hm2 => ?_
  c0_hfast_nogrp_nobound
  have hset2 : ∀ (a b : BitVec 64) (xs : List (BitVec 64)), 2 ≤ xs.length →
      (xs.set 0 a).set 1 b = [a, b] ++ xs.drop 2 := by
    intro a b xs hx; match xs, hx with | _ :: _ :: _, _ => rfl
  rw [hset2 _ _ ws (by omega)] at hm2
  have hw0eq : w0 = BitVec.ofNat 64 (lqb0Magic % u32Mod + u32Mod * (m0.fns.length % u32Mod)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw0v, hw0, BitVec.toNat_ofNat]
    have hlt := loadLE_lt (bytesToNats progBs) 0 8
    rw [← hw0, Nat.mod_eq_of_lt hlt]
  have hw1eq : w1 = BitVec.ofNat 64 (m0.outLen % u32Mod + u32Mod * (m0.maxDepth % u32Mod)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hw1v, hw1, BitVec.toNat_ofNat]
    have hlt := loadLE_lt (bytesToNats progBs) 8 8
    rw [← hw1, Nat.mod_eq_of_lt hlt]
  have hnfv : (w0 >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat = m0.fns.length := by
    rw [bvsh32, hw0v, hw0]
    dsimp only [lqb0Magic, u32Mod] at hnfLt ⊢
    omega
  let mOut : FlatMod0 := if mode = 0#64 then m0 else wrapMod0 m0
  let P : Nat → List (BitVec 64) := fun k =>
    [w0, w1] ++ (encodeFnsWords (mOut.fns.take k)).map (BitVec.ofNat 64)
  have hmOutLen : mOut.fns.length = m0.fns.length := by
    dsimp only [mOut]; split <;> simp [wrapMod0]
  have hPbound : ∀ k, (encodeFnsWords (mOut.fns.take k)).length ≤
      2 * (encodeFnsWords (m0.fns.take k)).length := by
    intro k
    dsimp only [mOut]
    split
    · omega
    · simp only [wrapMod0, ← List.map_take]
      exact encodeFnsWords_wrap_le m0.fns (m0.fns.take k)
  let Inv : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (wi, wo, fi, ()) m' =>
    fi.toNat ≤ m0.fns.length ∧
    wi.toNat = fnWordOff m0.fns fi.toNat ∧
    wo.toNat = (P fi.toNat).length ∧
    wo.toNat ≤ ws.length ∧
    (Eq (progBs.At modPtr) ⋆ array64 wsPtr (P fi.toNat ++ ws.drop wo.toNat) ⋆ R) m'
  refine wp_loop_inv Inv (fun (_, _, fi, ()) _ => m0.fns.length - fi.toNat)
    (fun J hJ => ?_) (fun J (wi, wo, fi, ()) m' hInv ih => ?_)
  · apply hJ
    refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_⟩
    · show (2 : BitVec 64).toNat = fnWordOff m0.fns 0
      rw [fnWordOff_zero]; rfl
    · show (2 : BitVec 64).toNat = (P 0).length
      simp [P, encodeFnsWords]
    · show (2 : BitVec 64).toNat ≤ ws.length
      simp only [BitVec.reduceToNat]; omega
    · show (Eq (progBs.At modPtr) ⋆ array64 wsPtr (P (0 : BitVec 64).toNat ++
          ws.drop (2 : BitVec 64).toNat) ⋆ R) m2
      have hP0 : P (0 : BitVec 64).toNat = [w0, w1] := by
        dsimp only [P]
        rw [show (0 : BitVec 64).toNat = 0 from rfl]
        simp [encodeFnsWords]
      rw [hP0, show (2 : BitVec 64).toNat = 2 from rfl]
      dsimp only [Arg.val] at hm2
      framecalc using hm2
  · rcases hInv with ⟨hfiLe, hwiEq, hwoEq, hwoWs, hmem⟩
    rw [Blocks.get_here]
    c0_hfast_nogrp_nobound
    · have hfiLt : fi.toNat < m0.fns.length := by bv_norm; omega
      obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
      obtain ⟨-, -, hoffLe, -, -, hclv, -⟩ := validModBytes_fn_props hv hfn
      refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi.toNat) rfl ?_ hfit
        (by omega) (by framecalc using hmem) fun hdr hhdr => ?_
      · show (wi * 8).toNat = _
        simp only [BitVec.toNat_mul, hwiEq, BitVec.reduceToNat]; omega
      obtain ⟨-, hcl, -⟩ := hdr_fields hv hfn hdr hhdr
      have hcapFn : wo.toNat + 2 * fn.code.length + 2 ≤ ws.length := by
        have h1 := hPbound fi.toNat
        have htk : (encodeFnsWords (m0.fns.take (fi.toNat + 1))).length =
            (encodeFnsWords (m0.fns.take fi.toNat)).length + 1 + fn.code.length := by
          rw [getFn?_take_succ hfn, encodeFnsWords_append]
          simp [encodeFnsWords, encodeFn0Words]; omega
        have htkLe := encodeFnsWords_take_le m0.fns (fi.toNat + 1)
        simp only [encodeMod0Words, List.length_cons] at hwl
        simp only [P, List.length_append, List.length_cons, List.length_nil, List.length_map]
          at hwoEq
        omega
      let fnOut := if mode = 0#64 then fn else wrapFn m0.fns fn
      refine wp_call_wrap_fn hWrapFn progBs m0 fi.toNat fn fnOut
        (P fi.toNat ++ ws.drop wo.toNat) R hv hfn rfl hnfv hwiEq ?_ ?_ hmem fun m3 hm3 => ?_
      · dsimp only [Arg.val]; simp only [List.length_append, List.length_drop]; omega
      · simp only [List.length_append, List.length_drop]; omega
      dsimp only [Arg.val] at hm3 ⊢
      c0_hfast_nogrp_nobound
      have hfnOut : getFn? mOut.fns fi.toNat = some fnOut := by
        dsimp only [mOut, fnOut]
        split
        · exact hfn
        · exact getFn?_map hfn
      have hPs : P (fi.toNat + 1) =
          P fi.toNat ++ (encodeFn0Words fnOut).map (BitVec.ofNat 64) := by
        simp only [P, getFn?_take_succ hfnOut, encodeFnsWords_append, encodeFnsWords,
          List.append_nil, List.map_append, List.append_assoc]
      have hPl : (P (fi.toNat + 1)).length = wo.toNat + (encodeFn0Words fnOut).length := by
        rw [hPs, List.length_append, hwoEq, List.length_map]
      have hwoNextLt : wo.toNat + (encodeFn0Words fnOut).length ≤ ws.length := by
        have : (encodeFn0Words fnOut).length ≤ 2 * fn.code.length + 2 := by
          dsimp only [fnOut]
          split
          · simp [encodeFn0Words]; omega
          · have := wrapCodeAux_length_le m0.fns fn (pcMap m0.fns fn) fn.code
            simp [encodeFn0Words, wrapFn]; omega
        omega
      dsimp only [u32Mod] at hnfLt
      have hfiN : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
      have hwiN : (wi + 1 + hdr >>> (OfNat.ofNat (OfNat.ofNat 32 : Nat) : Nat)).toNat =
          fnWordOff m0.fns (fi.toNat + 1) := by
        rw [fnWordOff_succ _ _ _ hfn]
        simp only [BitVec.toNat_add, bvsh32, hwiEq, BitVec.reduceToNat]
        omega
      have hwoN : (BitVec.ofNat 64 (wo.toNat + (encodeFn0Words fnOut).length)).toNat =
          (P (fi.toNat + 1)).length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hPl]
      have hArr : ((P fi.toNat ++ ws.drop wo.toNat).take wo.toNat ++
          (encodeFn0Words fnOut).map (BitVec.ofNat 64) ++
          (P fi.toNat ++ ws.drop wo.toNat).drop (wo.toNat + (encodeFn0Words fnOut).length)) =
          P (fi.toNat + 1) ++ ws.drop (wo.toNat + (encodeFn0Words fnOut).length) := by
        rw [List.take_left' hwoEq.symm, List.drop_append, ← hwoEq,
          List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
          List.drop_drop, hPs, List.append_assoc]
      refine ih _ _ (by dsimp only; rw [hfiN]; omega) ⟨by rw [hfiN]; omega, ?_, ?_, ?_, ?_⟩
      · rw [hfiN]; exact hwiN
      · rw [hfiN]; exact hwoN
      · rw [hwoN, hPl]; exact hwoNextLt
      · rw [hfiN, hwoN, hPl]
        rwa [hArr] at hm3
    · have hfiEq : fi.toNat = m0.fns.length := by bv_norm; omega
      rw [hfiEq] at hwoEq hmem
      have hPend : P m0.fns.length = (encodeMod0Words mOut).map (BitVec.ofNat 64) := by
        have htk : mOut.fns.take m0.fns.length = mOut.fns :=
          List.take_of_length_le (by omega)
        have hmMod : encodeMod0Words mOut =
            [lqb0Magic % u32Mod + u32Mod * (m0.fns.length % u32Mod),
             m0.outLen % u32Mod + u32Mod * (m0.maxDepth % u32Mod)] ++
              encodeFnsWords mOut.fns := by
          dsimp only [mOut]
          split
          · rfl
          · dsimp only [encodeMod0Words, wrapMod0]
            rw [List.length_map]
            rfl
        simp only [P, htk, hw0eq, hw1eq, hmMod, List.map_append, List.map_cons, List.map_nil]
      have hwoEnd : wo.toNat = (encodeMod0Words mOut).length := by
        rw [hwoEq, hPend, List.length_map]
      rw [hPend, hwoEnd] at hmem
      exact hQ m' hmem

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
