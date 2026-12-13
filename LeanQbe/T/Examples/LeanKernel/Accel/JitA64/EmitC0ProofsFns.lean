/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
import LeanQbe.T.Examples.LeanKernel.Accel.JitA64.ProofsEnc
import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsStepCall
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
# FrameCalc WP Proofs for the Layout/Driver Functions (`JitA64.EmitC0ProofsFns`)

Architecture-free (`framecalc.check true`): `jea_arm_len`, `jea_code_arm_len`, `jea_fn_start`,
and the nested driver loop `jea_emit_fns` against their `EmitC0Spec` contracts.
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

/-! ## 1. Pure Scratch-Word Decoding Lemmas -/

private theorem natShiftRight_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b :=
  Nat.shiftRight_eq_div_pow a b

private theorem fnWordOffAux_acc (fns : List FlatFn0) (acc i : Nat) :
    fnWordOffAux fns acc i = acc + fnWordOffAux fns 0 i := by
  induction fns generalizing acc i with
  | nil => cases i <;> simp [fnWordOffAux]
  | cons f rest ih =>
    cases i with
    | zero => simp [fnWordOffAux]
    | succ k =>
      simp only [fnWordOffAux]
      rw [ih, ih (0 + 1 + f.code.length)]
      omega

private theorem encodeFnsWords_drop (fns : List FlatFn0) (i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    ∃ rest, (encodeFnsWords fns).drop (fnWordOffAux fns 0 i) = encodeFn0Words fn ++ rest := by
  induction fns generalizing i with
  | nil => cases hfn
  | cons f fs ih =>
    cases i with
    | zero =>
      simp only [getFn?, Option.some.injEq] at hfn
      subst hfn
      exact ⟨encodeFnsWords fs, by simp [fnWordOffAux, encodeFnsWords]⟩
    | succ k =>
      simp only [getFn?] at hfn
      obtain ⟨r, hr⟩ := ih k hfn
      refine ⟨r, ?_⟩
      simp only [fnWordOffAux, encodeFnsWords]
      rw [fnWordOffAux_acc, show 0 + 1 + f.code.length + fnWordOffAux fs 0 k =
        (encodeFn0Words f).length + fnWordOffAux fs 0 k by simp [encodeFn0Words]; omega,
        List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, hr]

private theorem getFn?_mem {fns : List FlatFn0} {i : Nat} {fn : FlatFn0}
    (h : getFn? fns i = some fn) : fn ∈ fns := by
  induction fns generalizing i with
  | nil => cases h
  | cons f fs ih =>
    cases i with
    | zero => simp only [getFn?, Option.some.injEq] at h; subst h; simp
    | succ k => simp only [getFn?] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Word `j` of function `fi`'s encoding sits at `fnWordOff M.fns fi + j` of `ws`. -/
private theorem ws_fn_word {ws : List (BitVec 64)} {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hws : WsHolds ws M) (hfn : getFn? M.fns fi = some fn) {j : Nat}
    (hj : j < (encodeFn0Words fn).length) :
    fnWordOff M.fns fi + j < ws.length ∧
    fnWordOff M.fns fi + j < (encodeMod0Words M).length ∧
    ws[fnWordOff M.fns fi + j]?.getD 0#64 = BitVec.ofNat 64 ((encodeFn0Words fn)[j]'hj) := by
  obtain ⟨r, hr⟩ := encodeFnsWords_drop M.fns fi fn hfn
  have hE : (encodeMod0Words M).drop (fnWordOff M.fns fi) = encodeFn0Words fn ++ r := by
    simp only [encodeMod0Words, fnWordOff]
    rw [fnWordOffAux_acc, show 2 + fnWordOffAux M.fns 0 fi = fnWordOffAux M.fns 0 fi + 1 + 1 by
      omega]
    simpa using hr
  have hget : (encodeMod0Words M)[fnWordOff M.fns fi + j]? =
      some ((encodeFn0Words fn)[j]'hj) := by
    rw [← List.getElem?_drop, hE, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hlt : fnWordOff M.fns fi + j < (encodeMod0Words M).length := by
    exact (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨t, ht⟩ := hws
  have hlt' : fnWordOff M.fns fi + j < ws.length := by
    rw [← ht]; simp; omega
  refine ⟨hlt', hlt, ?_⟩
  rw [← ht, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hget]
  rfl

private theorem hdr_decode (na nr len : Nat) (hna : na < 256) (hnr : nr < 256)
    (hlen : len < u32Mod) :
    let h := BitVec.ofNat 64 ((na % 256) + 256 * (nr % 256) + u32Mod * (len % u32Mod))
    (h % 256).toNat = na ∧ ((h >>> 8) % 256).toNat = nr ∧ (h >>> 32).toNat = len := by
  intro h
  dsimp only [u32Mod] at hlen ⊢
  have hv : h.toNat = na + 256 * nr + 4294967296 * len := by
    simp only [h, BitVec.toNat_ofNat, u32Mod]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_umod, hv]; simp; omega
  · rw [BitVec.toNat_umod, BitVec.toNat_ushiftRight, hv]; simp [Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.toNat_ushiftRight, hv]; simp [Nat.shiftRight_eq_div_pow]; omega

private theorem instr_decode (ins : Instr0) (hf : Instr0Fits ins) :
    let w := BitVec.ofNat 64 (encodeInstr0 ins)
    (w % 256).toNat = ins.op ∧ (w >>> 32).toNat = ins.imm ∧ decodeInstr0 w.toNat = ins := by
  intro w
  rcases ins with ⟨op, dst, src1, src2, imm⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hf
  dsimp only [u32Mod] at h0 h1 h2 h3 h4
  have hv : w.toNat = op + 256 * dst + 65536 * src1 + 16777216 * src2 + 4294967296 * imm := by
    simp only [w, encodeInstr0, BitVec.toNat_ofNat, u32Mod]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_umod, hv]; simp; omega
  · rw [BitVec.toNat_ushiftRight, hv]; simp [Nat.shiftRight_eq_div_pow]; omega
  · rw [hv]; simp only [decodeInstr0, natShiftRight_eq, u32Mod, Instr0.mk.injEq]
    omega

private theorem instrArmLen_op (ins : Instr0) :
    instrArmLen { op := ins.op, dst := 0, src1 := 0, src2 := 0, imm := 0 } = instrArmLen ins := by
  rfl

private theorem pcOffsetAux_succ (acc : Nat) (code : List Instr0) (i : Nat)
    (hi : i < code.length) :
    pcOffsetAux acc code (i + 1) = pcOffsetAux acc code i + instrArmLen (code[i]'hi) := by
  induction code generalizing acc i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp [pcOffsetAux]; cases xs <;> rfl
    | succ k =>
      simp only [pcOffsetAux, List.getElem_cons_succ]
      exact ih _ k (by simpa using hi)

/-- Instruction word `pc` of function `fi`. -/
private theorem ws_instr_word {ws : List (BitVec 64)} {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hws : WsHolds ws M) (hfits : ModFits M) (hfn : getFn? M.fns fi = some fn) {pc : Nat}
    (hpc : pc < fn.code.length) :
    fnWordOff M.fns fi + 1 + pc < ws.length ∧
    fnWordOff M.fns fi + 1 + pc < u32Mod ∧
    ws[fnWordOff M.fns fi + 1 + pc]?.getD 0#64 = BitVec.ofNat 64 (encodeInstr0 (fn.code[pc]'hpc)) ∧
    Instr0Fits (fn.code[pc]'hpc) := by
  have hj : pc + 1 < (encodeFn0Words fn).length := by simp [encodeFn0Words]; omega
  obtain ⟨h1, h2, h3⟩ := ws_fn_word hws hfn hj
  have hfit := ((hfits.2.2.2.2 fn (getFn?_mem hfn)).2.2 _ (List.getElem_mem hpc))
  refine ⟨by omega, by have := hfits.2.2.2.1; omega, ?_, hfit⟩
  rw [show fnWordOff M.fns fi + 1 + pc = fnWordOff M.fns fi + (pc + 1) by omega, h3]
  simp [encodeFn0Words]

/-- Header word of function `fi`. -/
private theorem ws_hdr_word {ws : List (BitVec 64)} {M : FlatMod0} {fi : Nat} {fn : FlatFn0}
    (hws : WsHolds ws M) (hfits : ModFits M) (hfn : getFn? M.fns fi = some fn) :
    fnWordOff M.fns fi < ws.length ∧
    fnWordOff M.fns fi + 1 + fn.code.length < u32Mod ∧
    let h := ws[fnWordOff M.fns fi]?.getD 0#64
    (h % 256).toNat = fn.numArgs ∧ ((h >>> 8) % 256).toNat = fn.numRegs ∧
      (h >>> 32).toNat = fn.code.length := by
  have hj : 0 < (encodeFn0Words fn).length := by simp [encodeFn0Words]
  obtain ⟨h1, h2, h3⟩ := ws_fn_word hws hfn hj
  have hf := hfits.2.2.2.2 fn (getFn?_mem hfn)
  have hlenE := hfits.2.2.2.1
  have hend : fnWordOff M.fns fi + 1 + fn.code.length ≤ (encodeMod0Words M).length := by
    have hj' : fn.code.length < (encodeFn0Words fn).length := by simp [encodeFn0Words]
    have := (ws_fn_word hws hfn hj').2.1
    omega
  refine ⟨by simpa using h1, by omega, ?_⟩
  simp only [Nat.add_zero] at h3
  rw [h3]
  exact hdr_decode fn.numArgs fn.numRegs fn.code.length hf.1 hf.2.1 (by omega)

private theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hb => by have := Nat.le_of_ble_eq_true hb; omega

private theorem armLen_bin (o : Nat) (h1 : 3 ≤ o) (h2 : o ≤ 16) (h7 : o ≠ 7) (h14 : o ≠ 14)
    (h15 : o ≠ 15) (h16 : o ≠ 16) :
    instrArmLen { op := o, dst := 0, src1 := 0, src2 := 0, imm := 0 } = 7 := by
  have hb : Nat.ble o 16 = true := Nat.ble_eq.mpr h2
  simp only [instrArmLen, instrBodyArmLen, jitFuelPrefixLen, opKind,
    ble_false (show 2 < o by omega), hb]
  simp [h7, h14, h15, h16]

private theorem armLen_mem (o : Nat) (h1 : 17 ≤ o) (h2 : o ≤ 22) :
    instrArmLen { op := o, dst := 0, src1 := 0, src2 := 0, imm := 0 } = 7 := by
  simp only [instrArmLen, instrBodyArmLen, jitFuelPrefixLen, opKind,
    ble_false (show 2 < o by omega), ble_false (show 16 < o by omega)]
  by_cases h : o ≤ 19
  · simp [Nat.ble_eq.mpr h]
  · simp [ble_false (show 19 < o by omega), Nat.ble_eq.mpr h2]

private theorem armLen_hi (o : Nat) (h1 : 29 ≤ o) :
    instrArmLen { op := o, dst := 0, src1 := 0, src2 := 0, imm := 0 } = 4 := by
  obtain ⟨k, hk⟩ : ∃ k, o - 23 = k + 6 := ⟨o - 29, by omega⟩
  simp only [instrArmLen, instrBodyArmLen, jitFuelPrefixLen, opKind,
    ble_false (show 2 < o by omega), ble_false (show 16 < o by omega),
    ble_false (show 19 < o by omega), ble_false (show 22 < o by omega), hk]
  cases k <;> rfl

theorem jea_arm_len_wp (Γ : Env) :
    ∀ xs m Q X, jeaArmLenSpec xs m Q X → Func.wp Γ jea_arm_len_body xs m Q X := by
  rintro ⟨op, ⟨⟩⟩ m Q X hQ
  simp only [jeaArmLenSpec] at hQ
  unfold Func.wp jea_arm_len_body
  c0_hfast_nogrp_nobound
  all_goals first
    | (subst_vars; exact hQ)
    | (have a1 : 3 ≤ op.toNat := by bv_omega
       have a2 : op.toNat ≤ 16 := by bv_omega
       have a3 : op.toNat ≠ 7 := by bv_omega
       have a4 : op.toNat ≠ 14 := by bv_omega
       have a5 : op.toNat ≠ 15 := by bv_omega
       have a6 : op.toNat ≠ 16 := by bv_omega
       rw [armLen_bin _ a1 a2 a3 a4 a5 a6] at hQ; exact hQ)
    | (have a1 : 17 ≤ op.toNat := by bv_omega
       have a2 : op.toNat ≤ 22 := by bv_omega
       rw [armLen_mem _ a1 a2] at hQ; exact hQ)
    | (have a1 : 29 ≤ op.toNat := by bv_omega
       rw [armLen_hi _ a1] at hQ; exact hQ)

theorem jea_code_arm_len_wp (Γ : Env) (hArm : Γ.Has "jea_arm_len" jeaArmLenSpec) :
    ∀ xs m Q X, jeaCodeArmLenSpec xs m Q X → Func.wp Γ jea_code_arm_len_body xs m Q X := by
  rintro ⟨wsPtr, start, n, ⟨⟩⟩ m Q X ⟨ws, M, fi, fn, R, hws, hfits, hfn, hstart, hn, hm, hQ⟩
  unfold Func.wp jea_code_arm_len_body
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (acc, i, ()) m' =>
    i.toNat ≤ n.toNat ∧ acc = BitVec.ofNat 64 (pcOffsetAux 0 fn.code i.toNat) ∧ m' = m
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (_, i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (acc, i, ()) m' hInv ih => ?_)
    · fsteps
      tactic => exact ⟨Nat.zero_le _, by cases fn.code <;> rfl, rfl⟩
    · ftactic =>
        rename_i hi hacc hmEq
        subst hmEq
        rw [Blocks.get_here]
      fstep; fstep
      · fstep
        ftactic =>
          have hiLt : i.toNat < fn.code.length := by bv_omega
          obtain ⟨hwl, hwu, hw, hfit⟩ := ws_instr_word hws hfits hfn hiLt
          refine wp_load_vm (start.toNat + i.toNat) ?_ (by omega) hm fun v hv => ?_
          · change wsPtr + (start + i) * 8 = _
            dsimp only [u32Mod] at hwu
            bv_omega
          rw [hstart, hw] at hv
          subst hv
          obtain ⟨hop, _, _⟩ := instr_decode _ hfit
        fsteps
        ftactic =>
          refine call_step_of_has hArm ?_
          simp only [jeaArmLenSpec, vals, Arg.val]
          rw [hop, instrArmLen_op]
        fsteps
        · tactic => bv_omega
        · tactic =>
          have hnext : (i + 1).toNat = i.toNat + 1 := by bv_omega
          refine ⟨by bv_omega, ?_, rfl⟩
          rw [hacc, hnext, pcOffsetAux_succ _ _ _ hiLt, BitVec.ofNat_add_ofNat]
      · fsteps
        tactic =>
          have hin : i.toNat = n.toNat := by bv_omega
          rw [hacc, hin]; exact hQ

private theorem fnStartIdxAux_succ (acc : Nat) (fns : List FlatFn0) (i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    fnStartIdxAux acc fns (i + 1) = fnStartIdxAux acc fns i + fnArmLen fn := by
  induction fns generalizing acc i with
  | nil => cases hfn
  | cons f rest ih =>
    cases i with
    | zero =>
      simp only [getFn?, Option.some.injEq] at hfn
      subst hfn
      cases rest <;> rfl
    | succ k =>
      simp only [getFn?] at hfn
      exact ih (acc + fnArmLen f) k hfn

private theorem pcOffsetAux_full (acc : Nat) (code : List Instr0) :
    pcOffsetAux acc code code.length = acc + codeArmLen code := by
  induction code generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons, pcOffsetAux, codeArmLen, ih]; omega

theorem jea_fn_start_wp (Γ : Env) (hCode : Γ.Has "jea_code_arm_len" jeaCodeArmLenSpec) :
    ∀ xs m Q X, jeaFnStartSpec xs m Q X → Func.wp Γ jea_fn_start_body xs m Q X := by
  rintro ⟨wsPtr, fidx, ⟨⟩⟩ m Q X ⟨ws, M, R, hws, hfits, hle, hm, hQ⟩
  unfold Func.wp jea_fn_start_body
  let Inv : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (wi, acc, fi, ()) m' =>
    fi.toNat ≤ fidx.toNat ∧ wi.toNat = fnWordOff M.fns fi.toNat ∧
    acc = BitVec.ofNat 64 (fnStartIdx M fi.toNat) ∧ m' = m
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv Inv (fun (_, _, fi, ()) _ => fidx.toNat - fi.toNat)
        (fun J hJ => ?_) (fun J (wi, acc, fi, ()) m' hInv ih => ?_)
    · fsteps
      tactic =>
        refine ⟨Nat.zero_le _, ?_, ?_, rfl⟩
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, fnWordOff_zero]; rfl
        · rw [show (0 : BitVec 64).toNat = 0 from rfl]; unfold fnStartIdx; cases M.fns <;> rfl
    · ftactic =>
        rename_i hfi hwi hacc hmEq
        subst hmEq
        rw [Blocks.get_here]
      fstep; fstep
      · fstep
        ftactic =>
          have hfiLt : fi.toNat < M.fns.length := by bv_omega
          obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
          obtain ⟨hwl, hwu, _, _, hcl⟩ := ws_hdr_word hws hfits hfn
          refine wp_load_vm (fnWordOff M.fns fi.toNat) ?_ hwl hm fun v hv => ?_
          · change wsPtr + wi * 8 = _
            dsimp only [u32Mod] at hwu
            bv_omega
          rw [← hv] at hcl
        fsteps
        ftactic =>
          refine call_step_of_has hCode ?_
          simp only [jeaCodeArmLenSpec, vals, Arg.val]
          refine ⟨ws, M, fi.toNat, fn, R, hws, hfits, hfn, ?_, Nat.le_of_eq hcl, hm, ?_⟩
          · dsimp only [u32Mod] at hwu
            bv_omega
          rw [show pcOffsetAux 0 fn.code _ = pcOffsetAux 0 fn.code fn.code.length from
            congrArg _ hcl, pcOffsetAux_full]
        fsteps
        · tactic => bv_omega
        · tactic =>
            have hnext : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
            dsimp only [u32Mod] at hwu
            refine ⟨by bv_omega, ?_, ?_, rfl⟩
            · rw [hnext, fnWordOff_succ _ _ _ hfn, BitVec.toNat_add, BitVec.toNat_add, hwi]
              erw [hcl]
              rw [show (1 : BitVec 64).toNat = 1 from rfl]
              omega
            · rw [hacc, hnext]
              unfold fnStartIdx
              rw [fnStartIdxAux_succ _ _ _ _ hfn]
              unfold fnArmLen
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, jitFnPrologueLen, Nat.reducePow]
              rw [show (8 : BitVec 64).toNat = 8 from rfl]
              omega
      · fsteps
        tactic =>
          have hin : fi.toNat = fidx.toNat := by bv_omega
          rw [hacc, hin]; exact hQ

/-! ## 4. `jea_emit_fns` -/

private theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by framecalc using hm

private theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by framecalc using hm

private theorem sep_l_pull2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by framecalc using hm

private theorem valid_jmp {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (h : instrValidRaw fns fn ins = true) (hop : ins.op = 23 ∨ ins.op = 24) :
    ins.imm < fn.code.length := by
  unfold instrValidRaw at h
  rcases hop with hop | hop <;> rw [hop] at h <;> simp [opKind] at h <;> omega

private theorem valid_call {fns : List FlatFn0} {fn : FlatFn0} {ins : Instr0}
    (h : instrValidRaw fns fn ins = true) (hop : ins.op = 25) : ins.imm < fns.length := by
  unfold instrValidRaw at h
  rw [hop] at h
  cases hg : getFn? fns ins.imm with
  | none => simp [opKind, hg] at h
  | some f => exact getFn?_lt_length hg

private theorem refInstrWords_length (c t : Nat) (ins : Instr0) :
    (refInstrWords c t ins).length = instrArmLen ins := by
  rw [← instrArmLen_op]
  rcases ins with ⟨o, d, s1, s2, imm⟩
  match o with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
  | n + 30 =>
    rw [armLen_hi _ (show 29 ≤ n + 30 by omega)]
    simp [refInstrWords, refFuelPrefixWords, refInstrBodyWords]

private theorem refCodeWords_length (M : FlatMod0) (fi c : Nat) (code : List Instr0) :
    (refCodeWords M fi c code).length = codeArmLen code := by
  induction code generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [refCodeWords, List.length_append, refInstrWords_length, ih, codeArmLen]

private theorem refFnsWordsAux_length (M : FlatMod0) (fi c : Nat) (fns : List FlatFn0) :
    (refFnsWordsAux M fi c fns).length = fnsArmLen fns := by
  induction fns generalizing fi c with
  | nil => rfl
  | cons f fs ih =>
    simp only [refFnsWordsAux, List.length_append, refCodeWords_length, ih, fnsArmLen, fnArmLen,
      refPrologueWords, List.length_cons, List.length_nil, jitFnPrologueLen]

private theorem drop_getFn {fns : List FlatFn0} {i : Nat} {fn : FlatFn0}
    (h : getFn? fns i = some fn) : fns.drop i = fn :: fns.drop (i + 1) := by
  induction fns generalizing i with
  | nil => cases h
  | cons f fs ih =>
    cases i with
    | zero => simp only [getFn?, Option.some.injEq] at h; subst h; rfl
    | succ k => simp only [getFn?] at h; exact ih h

private theorem fnStartIdxAux_le (acc : Nat) (fns : List FlatFn0) (k : Nat) :
    fnStartIdxAux acc fns k ≤ acc + fnsArmLen fns := by
  induction fns generalizing acc k with
  | nil => cases k <;> simp [fnStartIdxAux]
  | cons f fs ih =>
    cases k with
    | zero => simp [fnStartIdxAux]
    | succ k => simp only [fnStartIdxAux, fnsArmLen]; have := ih (acc + fnArmLen f) k; omega

private theorem pcOffsetAux_le (acc : Nat) (code : List Instr0) (k : Nat) :
    pcOffsetAux acc code k ≤ acc + codeArmLen code := by
  induction code generalizing acc k with
  | nil => cases k <;> simp [pcOffsetAux]
  | cons f fs ih =>
    cases k with
    | zero => simp [pcOffsetAux]
    | succ k => simp only [pcOffsetAux, codeArmLen]; have := ih (acc + instrArmLen f) k; omega

private theorem codeArmLen_le {fns : List FlatFn0} {i : Nat} {fn : FlatFn0}
    (h : getFn? fns i = some fn) : codeArmLen fn.code ≤ fnsArmLen fns := by
  induction fns generalizing i with
  | nil => cases h
  | cons f fs ih =>
    cases i with
    | zero =>
      simp only [getFn?, Option.some.injEq] at h; subst h
      simp only [fnsArmLen, fnArmLen]; omega
    | succ k => simp only [getFn?] at h; have := ih h; simp only [fnsArmLen]; omega

private theorem ws_numFns {ws : List (BitVec 64)} {M : FlatMod0} (hws : WsHolds ws M)
    (hfits : ModFits M) :
    0 < ws.length ∧ ((ws[0]?.getD 0#64) >>> 32).toNat = M.fns.length := by
  obtain ⟨t, ht⟩ := hws
  have hl := hfits.2.2.1
  dsimp only [u32Mod] at hl
  refine ⟨by rw [← ht]; simp [encodeMod0Words], ?_⟩
  rw [← ht]
  simp only [encodeMod0Words, List.map_cons, List.cons_append, List.getElem?_cons_zero,
    Option.getD_some, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, lqb0Magic, u32Mod,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem instrStartIdx_le (M : FlatMod0) (fi k : Nat) :
    instrStartIdx M fi k ≤ 2 * totalArmInstrs M + 8 := by
  unfold instrStartIdx
  have h1 : fnStartIdx M fi ≤ totalArmInstrs M := fnStartIdxAux_le _ _ _
  cases h : getFn? M.fns fi with
  | none => simp only; unfold jitFnPrologueLen; omega
  | some fn =>
    simp only
    have := pcOffsetAux_le (fnStartIdx M fi + jitFnPrologueLen) fn.code k
    have := codeArmLen_le h
    unfold totalArmInstrs at *; unfold jitFnPrologueLen at *; omega

private theorem refTgt_jmp (M : FlatMod0) (fi : Nat) (ins : Instr0)
    (h : ins.op = 23 ∨ ins.op = 24) :
    refTgt M fi ins = instrStartIdx M fi ins.imm := by
  unfold refTgt; rcases h with h | h <;> rw [h] <;> rfl

private theorem refTgt_call (M : FlatMod0) (fi : Nat) (ins : Instr0) (h : ins.op = 25) :
    refTgt M fi ins = fnStartIdx M ins.imm := by
  unfold refTgt; rw [h]; rfl

private theorem refTgt_other (M : FlatMod0) (fi : Nat) (ins : Instr0) (h23 : ins.op ≠ 23)
    (h24 : ins.op ≠ 24) (h25 : ins.op ≠ 25) : refTgt M fi ins = 0 := by
  rcases ins with ⟨o, d, s1, s2, imm⟩
  simp only at h23 h24 h25
  match o with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 26 | 27 | 28 | 29 => rfl
  | 23 => exact absurd rfl h23
  | 24 => exact absurd rfl h24
  | 25 => exact absurd rfl h25
  | n + 30 =>
    obtain ⟨k, hk⟩ : ∃ k, n + 30 - 23 = k + 7 := ⟨n, by omega⟩
    simp only [refTgt, opKind, ble_false (show 2 < n + 30 by omega),
      ble_false (show 16 < n + 30 by omega), ble_false (show 19 < n + 30 by omega),
      ble_false (show 22 < n + 30 by omega), hk, Bool.false_eq_true, ite_false]

private theorem refTgt_le (M : FlatMod0) (fi : Nat) (ins : Instr0) :
    refTgt M fi ins ≤ 2 * totalArmInstrs M + 8 := by
  by_cases h1 : ins.op = 23 ∨ ins.op = 24
  · rw [refTgt_jmp _ _ _ h1]; exact instrStartIdx_le _ _ _
  · by_cases h2 : ins.op = 25
    · rw [refTgt_call _ _ _ h2]
      have : fnStartIdx M ins.imm ≤ totalArmInstrs M := fnStartIdxAux_le _ _ _
      omega
    · rw [refTgt_other _ _ _ (by omega) (by omega) h2]; omega

private theorem getInstr?_eq (code : List Instr0) (i : Nat) : getInstr? code i = code[i]? := by
  induction code generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with
    | zero => rfl
    | succ k => simp only [getInstr?, List.getElem?_cons_succ, ih]

theorem jea_emit_fns_wp (Γ : Env) (hPro : Γ.Has "jea_emit_prologue" jeaEmitPrologueSpec)
    (hInstr : Γ.Has "jea_emit_instr" jeaEmitInstrSpec) (hArm : Γ.Has "jea_arm_len" jeaArmLenSpec)
    (hCode : Γ.Has "jea_code_arm_len" jeaCodeArmLenSpec)
    (hFnStart : Γ.Has "jea_fn_start" jeaFnStartSpec) :
    ∀ xs m Q X, jeaEmitFnsSpec xs m Q X → Func.wp Γ jea_emit_fns_body xs m Q X := by
  rintro ⟨outPtr, wsPtr, ⟨⟩⟩ m Q X
    ⟨outBs, X0, ws, M, R, hws, ⟨hok, hfits⟩, htot, hout, hX0, hcap, hfit, hm, hQ⟩
  unfold Func.wp jea_emit_fns_body
  have hTotLen : (X0 ++ refFnsWords M).length = totalArmInstrs M := by
    simp only [List.length_append, hX0, refFnsWords, refFnsWordsAux_length, totalArmInstrs]
  obtain ⟨hws0, hnf⟩ := ws_numFns hws hfits
  have hnf' : (ws[0]'hws0 >>> 32).toNat = M.fns.length := by
    rw [← hnf, List.getElem?_eq_getElem hws0]; rfl
  have htotB : totalArmInstrs M < 2 ^ 25 := htot
  let InvO : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (fi, wi, cur, ()) m' =>
    fi.toNat ≤ M.fns.length ∧ wi.toNat = fnWordOff M.fns fi.toNat ∧
    cur.toNat = fnStartIdx M fi.toNat ∧
    ∃ (Y : List Nat) (outBs' : List UInt8), Y.length = cur.toNat ∧
      Y ++ refFnsWordsAux M fi.toNat cur.toNat (M.fns.drop fi.toNat) = X0 ++ refFnsWords M ∧
      outBs'.length = outBs.length ∧ OutWords outBs' Y ∧
      (Eq (outBs'.At outPtr) ⋆ array64 wsPtr ws ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv InvO (fun (fi, _, _, ()) _ => M.fns.length - fi.toNat)
        (fun J hJ => ?_) (fun J (fi, wi, cur, ()) m' hInv ih => ?_)
    · fsteps
      tactic =>
        refine ⟨Nat.zero_le _, ?_, ?_, X0, outBs, ?_, ?_, rfl, hout, hm⟩
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, fnWordOff_zero]; rfl
        · rw [show (0 : BitVec 64).toNat = 0 from rfl]; unfold fnStartIdx; cases M.fns <;> rfl
        · rw [hX0]; rfl
        · rfl
    · ftactic =>
        rename_i hfi hwi hcur Y outB hYl hYeq houtL hYout hm'
        rw [Blocks.get_here]
      fstep; fstep
      · fstep
        ftactic =>
          have hfiLt : fi.toNat < M.fns.length := by rw [← hnf']; exact hc
          obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
          obtain ⟨hwl, hwu, hna, hnr, hcl⟩ := ws_hdr_word hws hfits hfn
          obtain ⟨hfnOk, hnanr, _⟩ := jitModuleOk_getFn hok hfn
          have hnr256 := (hfits.2.2.2.2 fn (getFn?_mem hfn)).2.1
          have hdrop := drop_getFn hfn
          rw [hdrop] at hYeq
          have hLen := congrArg List.length hYeq
          simp only [refFnsWordsAux, List.length_append, refCodeWords_length,
            refFnsWordsAux_length, hTotLen, refPrologueWords, List.length_cons,
            List.length_nil] at hLen
          have hcap' : 4 * totalArmInstrs M ≤ outB.length := by omega
          refine wp_load_vm_sep2 (fnWordOff M.fns fi.toNat) ?_ hwl hm' fun v hv => ?_
          · change wsPtr + wi * 8 = _
            dsimp only [u32Mod] at hwu
            bv_omega
          rw [← hv] at hcl hna hnr
        fsteps
        ftactic =>
          refine call_step_of_has hPro ?_
          simp only [jeaEmitPrologueSpec, vals, Arg.val]
          change (v % 256).toNat ≤ (v >>> 8 % 256).toNat ∧ (v >>> 8 % 256).toNat < 256 ∧
            EmitPre outPtr cur.toNat (refPrologueWords (v % 256).toNat (v >>> 8 % 256).toNat) m' _
          rw [hna, hnr]
          refine ⟨hnanr, hnr256, outB, Y, array64 wsPtr ws ⋆ R, hYout, hYl, ?_, by omega,
            sep_assoc_r hm', fun outB2 m2 hl2 hout2 hm2 => ?_⟩
          · simp only [refPrologueWords, List.length_cons, List.length_nil]; omega
          have hcurB : cur.toNat + 8 + codeArmLen fn.code < 2 ^ 25 := by omega
          let InvI : Tup Val [i64, i64] → Mem 64 → Prop := fun (c, pc, ()) m'' =>
            pc.toNat ≤ fn.code.length ∧
            c.toNat = cur.toNat + 8 + pcOffsetAux 0 fn.code pc.toNat ∧
            ∃ (Y' : List Nat) (outB' : List UInt8), Y'.length = c.toNat ∧
              Y' ++ refCodeWords M fi.toNat c.toNat (fn.code.drop pc.toNat) ++
                refFnsWordsAux M (fi.toNat + 1) (cur.toNat + fnArmLen fn)
                  (M.fns.drop (fi.toNat + 1)) = X0 ++ refFnsWords M ∧
              outB'.length = outBs.length ∧ OutWords outB' Y' ∧
              (Eq (outB'.At outPtr) ⋆ array64 wsPtr ws ⋆ R) m''
        fsteps
        ftactic =>
          refine wp_loop_inv InvI (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
            (fun JI hJI => ?_) (fun JI (c, pc, ()) m3 hInvI ihI => ?_)
        · fsteps
          tactic =>
            have hc8 : (cur + 8).toNat = cur.toNat + 8 := by
              rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]; omega
            refine ⟨Nat.zero_le _, ?_, Y ++ refPrologueWords fn.numArgs fn.numRegs, outB2, ?_, ?_,
              by omega, hout2, sep_assoc_l hm2⟩
            · rw [hc8, show (0 : BitVec 64).toNat = 0 from rfl]; cases fn.code <;> rfl
            · simp only [List.length_append, refPrologueWords, List.length_cons, List.length_nil]
              omega
            · rw [hc8, show (0 : BitVec 64).toNat = 0 from rfl, List.drop_zero, ← hYeq, hcur]
              simp only [refFnsWordsAux, List.append_assoc, jitFnPrologueLen]
        · ftactic =>
            rename_i hpc hcEq Y3 outB3 hY3l hY3eq hout3L hY3out hm3
            rw [Blocks.get_here]
          fstep; fstep
          · fstep
            ftactic =>
              have hpcLt : pc.toNat < fn.code.length := by rw [← hcl]; exact hc
              obtain ⟨hil, hiu, hiw, hifit⟩ := ws_instr_word hws hfits hfn hpcLt
              obtain ⟨hop, himm, hdec⟩ := instr_decode _ hifit
              refine wp_load_vm_sep2 (fnWordOff M.fns fi.toNat + 1 + pc.toNat) ?_ hil hm3
                fun w hw => ?_
              · change wsPtr + (wi + 1 + pc) * 8 = _
                dsimp only [u32Mod] at hiu
                bv_omega
              rw [hiw] at hw
              subst hw
              have hdropc := List.drop_eq_getElem_cons hpcLt
              rw [hdropc] at hY3eq
              simp only [refCodeWords, List.append_assoc] at hY3eq
              have hLen3 := congrArg List.length hY3eq
              simp only [List.length_append, refInstrWords_length, refCodeWords_length,
                refFnsWordsAux_length, hTotLen] at hLen3
              have hTgtLe := refTgt_le M fi.toNat fn.code[pc.toNat]
              have hValid := (jitFnOk_at hfnOk (by
                rw [getInstr?_eq, List.getElem?_eq_getElem hpcLt])).1
              let PA : Tup Val [i64] → Mem 64 → Prop := fun (t, ()) m'' => m'' = m3 ∧
                t = (if fn.code[pc.toNat].op = 23 ∨ fn.code[pc.toNat].op = 24 then
                  BitVec.ofNat 64 (refTgt M fi.toNat fn.code[pc.toNat]) else 0)
              let PB : Tup Val [i64] → Mem 64 → Prop := fun (t, ()) m'' => m'' = m3 ∧
                t = BitVec.ofNat 64 (refTgt M fi.toNat fn.code[pc.toNat])
            fstep
            ftactic =>
              refine wp_join_group PA (fun JA (t, ()) mA hPA => ?_) (fun JA hJA => ?_)
            · ftactic =>
                rename_i hmA htA
                subst hmA
                rw [Blocks.get_here]
                refine wp_join_group PB (fun JB (t, ()) mB hPB => ?_) (fun JB hJB => ?_)
              · ftactic =>
                  rename_i hmB htB
                  subst hmB
                  subst htB
                  rw [Blocks.get_here]
                fsteps
                ftactic =>
                  refine call_step_of_has hInstr ?_
                  simp only [jeaEmitInstrSpec, vals, Arg.val]
                  rw [hdec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  refine ⟨outB3, Y3, array64 wsPtr ws ⋆ R, hY3out, hY3l, ?_, by omega,
                    sep_assoc_r hm3, fun outB4 m4 hl4 hout4 hm4 => ?_⟩
                  · rw [refInstrWords_length]; omega
                fsteps
                ftactic =>
                  refine call_step_of_has hArm ?_
                  simp only [jeaArmLenSpec, vals, Arg.val]
                  rw [hop, instrArmLen_op]
                fsteps
                · tactic => bv_omega
                · tactic =>
                    have hnext : (pc + 1).toNat = pc.toNat + 1 := by bv_omega
                    have hcN : (c + BitVec.ofNat 64 (instrArmLen fn.code[pc.toNat])).toNat =
                        c.toNat + instrArmLen fn.code[pc.toNat] := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    refine ⟨by omega, ?_, Y3 ++ refInstrWords c.toNat
                      (refTgt M fi.toNat fn.code[pc.toNat]) fn.code[pc.toNat], outB4, ?_, ?_,
                      by omega, hout4, sep_assoc_l hm4⟩
                    · rw [hcN, hnext, pcOffsetAux_succ _ _ _ hpcLt, hcEq]; omega
                    · simp only [List.length_append, refInstrWords_length]; omega
                    · rw [hcN, hnext]; simp only [List.append_assoc]; exact hY3eq
              · fsteps
                · ftactic =>
                    have h25' : fn.code[pc.toNat].op = 25 := by rw [← hop, hc]; rfl
                    have himmLt := valid_call hValid h25'
                    refine call_step_of_has hFnStart ?_
                    simp only [jeaFnStartSpec, vals, Arg.val]
                    refine ⟨ws, M, _, hws, hfits, ?_, sep_l_pull2 hm3, ?_⟩
                    · exact Nat.le_of_lt (himm ▸ himmLt)
                  fsteps
                  tactic =>
                    refine ⟨rfl, ?_⟩
                    rw [refTgt_call _ _ _ h25']
                    exact congrArg (fun k => BitVec.ofNat 64 (fnStartIdx M k)) himm
                · tactic =>
                    refine ⟨rfl, ?_⟩
                    by_cases h2324 : fn.code[pc.toNat].op = 23 ∨ fn.code[pc.toNat].op = 24
                    · rw [htA, ite_eq_left_of_eq_true _ _ (eq_true h2324)]
                    · have h25' : fn.code[pc.toNat].op ≠ 25 := fun h =>
                        hc (BitVec.eq_of_toNat_eq (by rw [hop, h]; rfl))
                      rw [htA, ite_eq_right_of_eq_false _ _ (eq_false h2324),
                        refTgt_other _ _ _ (by omega) (by omega) h25']
                      rfl
            · fsteps
              · ftactic =>
                  have h2324 : fn.code[pc.toNat].op = 23 ∨ fn.code[pc.toNat].op = 24 :=
                    Or.inl (by rw [← hop, hc]; rfl)
                  have himmLt := valid_jmp hValid h2324
                  refine call_step_of_has hCode ?_
                  simp only [jeaCodeArmLenSpec, vals, Arg.val]
                  refine ⟨ws, M, fi.toNat, fn, _, hws, hfits, hfn, ?_,
                    Nat.le_of_lt (himm ▸ himmLt), sep_l_pull2 hm3, ?_⟩
                  · dsimp only [u32Mod] at hwu
                    bv_omega
                fsteps
                tactic =>
                  refine ⟨rfl, ?_⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true h2324), refTgt_jmp _ _ _ h2324,
                    show pcOffsetAux 0 fn.code _ =
                      pcOffsetAux 0 fn.code fn.code[pc.toNat].imm from congrArg _ himm]
                  unfold instrStartIdx
                  rw [hfn]
                  simp only
                  rw [← hcur]
                  have hadd := pcOffsetAux_add 0 (cur.toNat + jitFnPrologueLen) fn.code
                    fn.code[pc.toNat].imm
                  rw [Nat.zero_add] at hadd
                  rw [hadd]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, jitFnPrologueLen]
                  rw [show (8 : BitVec 64).toNat = 8 from rfl]
                  omega
              · ftactic =>
                  have h2324 : fn.code[pc.toNat].op = 23 ∨ fn.code[pc.toNat].op = 24 :=
                    Or.inr (by rw [← hop, hc]; rfl)
                  have himmLt := valid_jmp hValid h2324
                  refine call_step_of_has hCode ?_
                  simp only [jeaCodeArmLenSpec, vals, Arg.val]
                  refine ⟨ws, M, fi.toNat, fn, _, hws, hfits, hfn, ?_,
                    Nat.le_of_lt (himm ▸ himmLt), sep_l_pull2 hm3, ?_⟩
                  · dsimp only [u32Mod] at hwu
                    bv_omega
                fsteps
                tactic =>
                  refine ⟨rfl, ?_⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true h2324), refTgt_jmp _ _ _ h2324,
                    show pcOffsetAux 0 fn.code _ =
                      pcOffsetAux 0 fn.code fn.code[pc.toNat].imm from congrArg _ himm]
                  unfold instrStartIdx
                  rw [hfn]
                  simp only
                  rw [← hcur]
                  have hadd := pcOffsetAux_add 0 (cur.toNat + jitFnPrologueLen) fn.code
                    fn.code[pc.toNat].imm
                  rw [Nat.zero_add] at hadd
                  rw [hadd]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, jitFnPrologueLen]
                  rw [show (8 : BitVec 64).toNat = 8 from rfl]
                  omega
              · tactic =>
                  rename_i h23
                  refine ⟨rfl, ?_⟩
                  have h2324 : ¬ (fn.code[pc.toNat].op = 23 ∨ fn.code[pc.toNat].op = 24) := by
                    rintro (h | h)
                    · exact h23 (BitVec.eq_of_toNat_eq (by rw [hop, h]; rfl))
                    · exact hc (BitVec.eq_of_toNat_eq (by rw [hop, h]; rfl))
                  rw [ite_eq_right_of_eq_false _ _ (eq_false h2324)]
          · fsteps
            · tactic => bv_omega
            · tactic =>
                have hpcEq : pc.toNat = fn.code.length := by
                  have : ¬ pc.toNat < fn.code.length := by rw [← hcl]; exact hc
                  omega
                have hnext : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
                dsimp only [u32Mod] at hwu
                have hcA : c.toNat = cur.toNat + fnArmLen fn := by
                  rw [hcEq, hpcEq, pcOffsetAux_full]; unfold fnArmLen jitFnPrologueLen; omega
                have hcN : c.toNat = fnStartIdx M (fi.toNat + 1) := by
                  rw [hcA, hcur]; unfold fnStartIdx; rw [fnStartIdxAux_succ _ _ _ _ hfn]
                refine ⟨by omega, ?_, by rw [hnext]; exact hcN, Y3, outB3, hY3l, ?_, hout3L,
                  hY3out, hm3⟩
                · rw [hnext, fnWordOff_succ _ _ _ hfn, BitVec.toNat_add, BitVec.toNat_add, hwi]
                  erw [hcl]
                  rw [show (1 : BitVec 64).toNat = 1 from rfl]
                  omega
                · rw [hpcEq, List.drop_eq_nil_of_le (Nat.le_refl _)] at hY3eq
                  simp only [refCodeWords, List.append_nil] at hY3eq
                  rw [hnext, hcA]; exact hY3eq
      · fsteps
        tactic =>
          have hfiEq : fi.toNat = M.fns.length := by
            have : ¬ fi.toNat < M.fns.length := by rw [← hnf']; exact hc
            omega
          rw [hfiEq, List.drop_eq_nil_of_le (Nat.le_refl _)] at hYeq
          simp only [refFnsWordsAux, List.append_nil] at hYeq
          rw [hYeq] at hYout
          exact hQ outB m' houtL hYout hm'

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitA64
