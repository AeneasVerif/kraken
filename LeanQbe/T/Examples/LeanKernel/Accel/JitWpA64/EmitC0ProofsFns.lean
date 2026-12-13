/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.EmitC0Spec
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.CoreVM.ProofsDecode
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
# FrameCalc WP Proofs for the Linear Table Builder & Driver (`JitWpA64.EmitC0ProofsFns`)

Architecture-free (`0` ISA semantics imports, `framecalc.check true`, `<= std3`):
proves `jwa_arm_len`, Pass 1 (`jwa_build_tables`), and Pass 2 (`jwa_emit_fns`) against
their `EmitC0Spec` contracts.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.Accel.JitA64
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Layout, Instruction-Offset, & Wire-Decode Lemmas -/

theorem fnInstrOffAux_succ (fns : List FlatFn0) (acc i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    fnInstrOffAux fns acc (i + 1) = fnInstrOffAux fns acc i + fn.code.length := by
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
      exact ih (acc + f.code.length) k hfn

theorem fnInstrOff_succ (fns : List FlatFn0) (i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    fnInstrOff fns (i + 1) = fnInstrOff fns i + fn.code.length :=
  fnInstrOffAux_succ fns 0 i fn hfn

theorem fnInstrOff_zero (fns : List FlatFn0) : fnInstrOff fns 0 = 0 := by
  cases fns <;> rfl

theorem fnInstrOffAux_all (fns : List FlatFn0) (acc : Nat) :
    fnInstrOffAux fns acc fns.length = acc + totalInstrs fns := by
  induction fns generalizing acc with
  | nil => simp [fnInstrOffAux, totalInstrs]
  | cons fn rest ih =>
    simp only [List.length_cons, fnInstrOffAux, totalInstrs, ih]
    omega

theorem fnInstrOff_all (fns : List FlatFn0) : fnInstrOff fns fns.length = totalInstrs fns := by
  unfold fnInstrOff
  simpa using fnInstrOffAux_all fns 0

theorem fnInstrOffAux_mono (fns : List FlatFn0) (acc : Nat) {j i : Nat} (hji : j ≤ i) :
    fnInstrOffAux fns acc j ≤ fnInstrOffAux fns acc i := by
  induction fns generalizing acc j i with
  | nil => cases j <;> cases i <;> simp [fnInstrOffAux]
  | cons fn rest ih =>
    cases j with
    | zero =>
      cases i with
      | zero => exact Nat.le_refl _
      | succ k =>
        simp only [fnInstrOffAux]
        have h0 := ih (acc + fn.code.length) (Nat.zero_le k)
        have hbase : acc ≤ fnInstrOffAux rest (acc + fn.code.length) 0 := by
          cases rest <;> simp [fnInstrOffAux]
        omega
    | succ j' =>
      cases i with
      | zero => omega
      | succ i' =>
        simp only [fnInstrOffAux]
        exact ih (acc + fn.code.length) (by omega)

theorem fnInstrOff_lt_of_lt {fns : List FlatFn0} {j i : Nat} {fn' : FlatFn0}
    (hji : j < i) (hfn : getFn? fns j = some fn') {p : Nat} (hp : p < fn'.code.length) :
    fnInstrOff fns j + p < fnInstrOff fns i := by
  have h1 := fnInstrOff_succ fns j fn' hfn
  have h2 := fnInstrOffAux_mono fns 0 (show j + 1 ≤ i by omega)
  dsimp only [fnInstrOff] at h1 ⊢
  omega

theorem fnInstrOff_bound {fns : List FlatFn0} {i : Nat} {fn : FlatFn0}
    (hfn : getFn? fns i = some fn) :
    fnInstrOff fns i + fn.code.length ≤ totalInstrs fns := by
  have hlt := getFn?_lt_length hfn
  have h1 := fnInstrOff_succ fns i fn hfn
  have h2 := fnInstrOffAux_mono fns 0 (show i + 1 ≤ fns.length by omega)
  rw [← fnInstrOff_all fns]
  dsimp only [fnInstrOff] at h1 ⊢
  omega

theorem decodeFns_end_words {prog wordIdx totalWords remFns : Nat} {fns : List FlatFn0}
    {endIdx : Nat} (h : decodeFns prog wordIdx totalWords remFns = some (fns, endIdx)) :
    endIdx = wordIdx + fns.length + totalInstrs fns := by
  induction remFns generalizing wordIdx fns with
  | zero =>
    simp only [decodeFns, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [totalInstrs]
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
          simp only [List.length_cons, totalInstrs, decodeInstrs_length]
          omega
        · cases h
      · cases h
    · cases h

theorem validModBytes_totalWords {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) :
    m0.fns.length + totalInstrs m0.fns + 2 = progBs.length / 8 := by
  obtain ⟨_, _, _, _, _, _, hfns⟩ := decodeMod0_encodeBytesU8_unpack hv.1 hv.2.1
  have h := decodeFns_end_words hfns
  omega

private theorem wpCodeArmLen_le (code : List Instr0) : wpCodeArmLen code ≤ 14 * code.length := by
  induction code with
  | nil => simp [wpCodeArmLen]
  | cons ins rest ih =>
    have h : wpInstrArmLen ins ≤ 14 := by
      unfold wpInstrArmLen; split <;> (try split) <;> omega
    simp only [wpCodeArmLen, List.length_cons]; omega

private theorem wpFnsArmLen_le (fns : List FlatFn0) :
    wpFnsArmLen fns ≤ 8 * fns.length + 14 * totalInstrs fns := by
  induction fns with
  | nil => simp [wpFnsArmLen, totalInstrs]
  | cons fn rest ih =>
    have h := wpCodeArmLen_le fn.code
    simp only [wpFnsArmLen, wpFnArmLen, wpFnPrologueLen, jitFnPrologueLen,
      List.length_cons, totalInstrs]
    omega

theorem validModBytes_wpTotalArmInstrs_lt {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) :
    wpTotalArmInstrs m0 < 2 ^ 30 := by
  have h1 := wpFnsArmLen_le m0.fns
  have h2 := validModBytes_totalWords hv
  have h3 := hv.1
  dsimp only [maxArenaLen] at h3
  unfold wpTotalArmInstrs wpEntryStubLen
  omega

theorem wpFnStartIdxAux_succ (acc : Nat) (fns : List FlatFn0) (i : Nat) (fn : FlatFn0)
    (hfn : getFn? fns i = some fn) :
    wpFnStartIdxAux acc fns (i + 1) = wpFnStartIdxAux acc fns i + wpFnArmLen fn := by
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
      exact ih (acc + wpFnArmLen f) k hfn

theorem wpFnStartIdxAux_all (acc : Nat) (fns : List FlatFn0) :
    wpFnStartIdxAux acc fns fns.length = acc + wpFnsArmLen fns := by
  induction fns generalizing acc with
  | nil => rfl
  | cons fn rest ih =>
    simp only [List.length_cons, wpFnStartIdxAux, ih, wpFnsArmLen]
    omega

theorem wpFnStartIdx_all (m : FlatMod0) : wpFnStartIdx m m.fns.length = wpTotalArmInstrs m :=
  wpFnStartIdxAux_all _ _

private theorem wpFnStartIdx_zero (m : FlatMod0) : wpFnStartIdx m 0 = wpEntryStubLen := by
  unfold wpFnStartIdx; cases m.fns <;> rfl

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

private theorem wpPcOffsetAux_succ (acc : Nat) (code : List Instr0) (i : Nat)
    (hi : i < code.length) :
    wpPcOffsetAux acc code (i + 1) = wpPcOffsetAux acc code i + wpInstrArmLen (code[i]'hi) := by
  induction code generalizing acc i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp [wpPcOffsetAux]; cases xs <;> rfl
    | succ k =>
      simp only [wpPcOffsetAux, List.getElem_cons_succ]
      exact ih _ k (by simpa using hi)

private theorem wpPcOffsetAux_full (acc : Nat) (code : List Instr0) :
    wpPcOffsetAux acc code code.length = acc + wpCodeArmLen code := by
  induction code generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons, wpPcOffsetAux, wpCodeArmLen, ih]; omega

private theorem wpPcOffsetAux_le (acc : Nat) (code : List Instr0) (k : Nat) :
    wpPcOffsetAux acc code k ≤ acc + wpCodeArmLen code := by
  induction code generalizing acc k with
  | nil => cases k <;> simp [wpPcOffsetAux]
  | cons x xs ih =>
    cases k with
    | zero => simp [wpPcOffsetAux]
    | succ j => have := ih (acc + wpInstrArmLen x) j; simp only [wpPcOffsetAux, wpCodeArmLen]; omega

private theorem wpFnStartIdxAux_le (acc : Nat) (fns : List FlatFn0) (k : Nat) :
    wpFnStartIdxAux acc fns k ≤ acc + wpFnsArmLen fns := by
  induction fns generalizing acc k with
  | nil => cases k <;> simp [wpFnStartIdxAux]
  | cons f fs ih =>
    cases k with
    | zero => simp [wpFnStartIdxAux]
    | succ j => have := ih (acc + wpFnArmLen f) j; simp only [wpFnStartIdxAux, wpFnsArmLen]; omega

private theorem wpFnStartIdx_bound_le {m : FlatMod0} {i : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns i = some fn) :
    wpFnStartIdx m i + wpFnArmLen fn ≤ wpTotalArmInstrs m := by
  have aux : ∀ (acc : Nat) (fns : List FlatFn0) (k : Nat),
      getFn? fns k = some fn →
      wpFnStartIdxAux acc fns k + wpFnArmLen fn ≤ acc + wpFnsArmLen fns := by
    intro acc fns
    induction fns generalizing acc with
    | nil => intro _ h; cases h
    | cons f rest ih =>
      intro k hk
      cases k with
      | zero => cases hk; simp only [wpFnStartIdxAux, wpFnsArmLen]; omega
      | succ j =>
        have := ih (acc + wpFnArmLen f) j hk
        simp only [wpFnStartIdxAux, wpFnsArmLen]; omega
  exact aux wpEntryStubLen m.fns i hfn

private theorem wpInstrStartIdx_zero {m : FlatMod0} {i : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns i = some fn) :
    wpInstrStartIdx m i 0 = wpFnStartIdx m i + wpFnPrologueLen := by
  unfold wpInstrStartIdx; rw [hfn]; dsimp only; cases fn.code <;> rfl

private theorem wpInstrStartIdx_succ {m : FlatMod0} {i pc : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns i = some fn) (hpc : pc < fn.code.length) :
    wpInstrStartIdx m i (pc + 1) = wpInstrStartIdx m i pc + wpInstrArmLen (fn.code[pc]'hpc) := by
  unfold wpInstrStartIdx; rw [hfn]; exact wpPcOffsetAux_succ _ fn.code pc hpc

private theorem wpInstrStartIdx_full {m : FlatMod0} {i : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns i = some fn) :
    wpInstrStartIdx m i fn.code.length = wpFnStartIdx m i + wpFnArmLen fn := by
  unfold wpInstrStartIdx wpFnArmLen; rw [hfn]; dsimp only
  rw [wpPcOffsetAux_full]; omega

private theorem wpInstrStartIdx_le_total {m : FlatMod0} {i pc : Nat} {fn : FlatFn0}
    (hfn : getFn? m.fns i = some fn) :
    wpInstrStartIdx m i pc ≤ wpTotalArmInstrs m := by
  have hb := wpFnStartIdx_bound_le hfn
  unfold wpInstrStartIdx; rw [hfn]; dsimp only
  have hp := wpPcOffsetAux_le (wpFnStartIdx m i + wpFnPrologueLen) fn.code pc
  unfold wpFnArmLen at hb; omega

private theorem wpInstrArmLen_op (ins : Instr0) :
    wpInstrArmLen { op := ins.op, dst := 0, src1 := 0, src2 := 0, imm := 0 } =
      wpInstrArmLen ins := rfl

private theorem ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr fun hb => by have := Nat.le_of_ble_eq_true hb; omega

private theorem wpArmLen_bin (o : Nat) (h1 : 3 ≤ o) (h2 : o ≤ 16) (h7 : o ≠ 7) (h14 : o ≠ 14)
    (h15 : o ≠ 15) (h16 : o ≠ 16) :
    wpInstrArmLen { op := o, dst := 0, src1 := 0, src2 := 0, imm := 0 } = 4 := by
  have hb : Nat.ble o 16 = true := Nat.ble_eq.mpr h2
  simp only [wpInstrArmLen, opKind, ble_false (show 2 < o by omega), hb]
  simp [h7, h14, h15, h16]

private theorem wpArmLen_mem (o : Nat) (h1 : 17 ≤ o) (h2 : o ≤ 22) :
    wpInstrArmLen { op := o, dst := 0, src1 := 0, src2 := 0, imm := 0 } = 4 := by
  simp only [wpInstrArmLen, opKind,
    ble_false (show 2 < o by omega), ble_false (show 16 < o by omega)]
  by_cases h : o ≤ 19
  · simp [Nat.ble_eq.mpr h]
  · simp [ble_false (show 19 < o by omega), Nat.ble_eq.mpr h2]

private theorem wpArmLen_hi (o : Nat) (h1 : 27 ≤ o) :
    wpInstrArmLen { op := o, dst := 0, src1 := 0, src2 := 0, imm := 0 } = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, o - 23 = k + 4 := ⟨o - 27, by omega⟩
  simp only [wpInstrArmLen, opKind,
    ble_false (show 2 < o by omega), ble_false (show 16 < o by omega),
    ble_false (show 19 < o by omega), ble_false (show 22 < o by omega), hk]
  rcases k with _ | _ | _ | k <;> rfl

/-! ## 2. `jwa_arm_len` WP Proof -/

theorem jwa_arm_len_wp (Γ : Env) :
    ∀ xs m Q X, jwaArmLenSpec xs m Q X → Func.wp Γ jwa_arm_len_body xs m Q X := by
  rintro ⟨op, ⟨⟩⟩ m Q X hQ
  simp only [jwaArmLenSpec] at hQ
  unfold Func.wp jwa_arm_len_body
  c0_hfast_nogrp_nobound
  all_goals first
    | (subst_vars; exact hQ)
    | (have a1 : 3 ≤ op.toNat := by bv_omega
       have a2 : op.toNat ≤ 16 := by bv_omega
       have a3 : op.toNat ≠ 7 := by bv_omega
       have a4 : op.toNat ≠ 14 := by bv_omega
       have a5 : op.toNat ≠ 15 := by bv_omega
       have a6 : op.toNat ≠ 16 := by bv_omega
       rw [wpArmLen_bin _ a1 a2 a3 a4 a5 a6] at hQ; exact hQ)
    | (have a1 : 17 ≤ op.toNat := by bv_omega
       have a2 : op.toNat ≤ 22 := by bv_omega
       rw [wpArmLen_mem _ a1 a2] at hQ; exact hQ)
    | (have a1 : 27 ≤ op.toNat := by bv_omega
       rw [wpArmLen_hi _ a1] at hQ; exact hQ)

/-! ## 3. Wire-Header & Instruction Field Extraction Helpers -/

private theorem wire_hdr_fields {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? m0.fns fi = some fn) {hdr : BitVec 64}
    (hhdr : hdr.toNat = loadLE (bytesToNats progBs) (8 * fnWordOff m0.fns fi) 8) :
    (hdr % 256).toNat = fn.numArgs ∧
    ((hdr >>> 8) % 256).toNat = fn.numRegs ∧
    (hdr >>> 32).toNat = fn.code.length ∧
    fn.numArgs ≤ fn.numRegs ∧ fn.numRegs < 256 := by
  obtain ⟨hnaNr, hnrMax, _, hna, hnr, hcl, _⟩ := validModBytes_fn_props hv hfn
  have hlt := hdr.isLt
  have hnr256 : fn.numRegs < 256 := by dsimp only [maxRegs] at hnrMax; omega
  refine ⟨?_, ?_, ?_, hnaNr, hnr256⟩
  · rw [BitVec.toNat_umod, show (256 : BitVec 64).toNat = 256 from rfl, hhdr, hna]
  · rw [BitVec.toNat_umod, BitVec.toNat_ushiftRight, show (256 : BitVec 64).toNat = 256 from rfl,
      hhdr, ← hnr]; rfl
  · rw [BitVec.toNat_ushiftRight, hhdr, ← hcl]
    have hdiv : Nat.shiftRight (loadLE (bytesToNats progBs) (8 * fnWordOff m0.fns fi) 8) 32 <
        u32Mod := by
      change loadLE (bytesToNats progBs) (8 * fnWordOff m0.fns fi) 8 >>> 32 < u32Mod
      rw [Nat.shiftRight_eq_div_pow]
      have h64 := loadLE_lt (bytesToNats progBs) (8 * fnWordOff m0.fns fi) 8
      dsimp only [u32Mod]; omega
    exact (Nat.mod_eq_of_lt hdiv).symm

private theorem getInstr?_eq_getElem {code : List Instr0} {pc : Nat} (hpc : pc < code.length) :
    getInstr? code pc = some (code[pc]'hpc) := by
  induction code generalizing pc with
  | nil => cases hpc
  | cons x xs ih =>
    cases pc with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ hpc)

private theorem wire_instr_fields {progBs : List UInt8} {m0 : FlatMod0}
    (hv : ValidModBytes progBs m0) {fi : Nat} {fn : FlatFn0}
    (hfn : getFn? m0.fns fi = some fn) {pc : Nat} (hpc : pc < fn.code.length)
    {w : BitVec 64}
    (hw : w.toNat = loadLE (bytesToNats progBs) (8 * (fnWordOff m0.fns fi + 1 + pc)) 8) :
    decodeInstr0 w.toNat = fn.code[pc]'hpc ∧
    (w % 256).toNat = (fn.code[pc]'hpc).op ∧
    (w >>> 32).toNat = (fn.code[pc]'hpc).imm := by
  obtain ⟨_, _, _, _, _, _, hins⟩ := validModBytes_fn_props hv hfn
  have hdec := (hins pc (fn.code[pc]'hpc) (getInstr?_eq_getElem hpc)).2
  rw [← hw] at hdec
  refine ⟨hdec, ?_, ?_⟩
  · rw [← hdec]; unfold decodeInstr0
    rw [BitVec.toNat_umod, show (256 : BitVec 64).toNat = 256 from rfl]
  · rw [← hdec]; unfold decodeInstr0
    rw [BitVec.toNat_ushiftRight]
    have hlt := w.isLt
    have hdiv : Nat.shiftRight w.toNat 32 < u32Mod := by
      change w.toNat >>> 32 < u32Mod
      rw [Nat.shiftRight_eq_div_pow]; dsimp only [u32Mod]; omega
    exact (Nat.mod_eq_of_lt hdiv).symm

/-! ## 4. Pass 1: Strictly-Linear `jwa_build_tables` WP Proof -/

theorem jwa_build_tables_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hArm : Γ.Has "jwa_arm_len" jwaArmLenSpec) :
    ∀ xs m Q X, jwaBuildTablesSpec xs m Q X → Func.wp Γ jwa_build_tables_body xs m Q X := by
  rintro ⟨modPtr, numFns, fnTblPtr, insTblPtr, ⟨⟩⟩ m Q X
    ⟨progBs, m0, fnTbl, insTbl, R, hv, hnf, hfnLen, hinsLen, hm, hQ⟩
  unfold Func.wp jwa_build_tables_body
  have htotLt := validModBytes_wpTotalArmInstrs_lt hv
  have hlenLt := hv.1
  have hmod8 := (validModBytes_props hv).2.1
  have hfit : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have htw := validModBytes_totalWords hv
  dsimp only [maxArenaLen] at hlenLt
  let InvO : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop := fun (wi, fi, ip, cur, ()) m' =>
    fi.toNat ≤ m0.fns.length ∧
    wi.toNat = fnWordOff m0.fns fi.toNat ∧
    ip.toNat = fnInstrOff m0.fns fi.toNat ∧
    cur.toNat = wpFnStartIdx m0 fi.toNat ∧
    ∃ (fnT insT : List (BitVec 64)),
      fnT.length = m0.fns.length ∧
      insT.length = totalInstrs m0.fns ∧
      (∀ k, k < fi.toNat → fnT[k]?.getD 0#64 = BitVec.ofNat 64 (wpFnStartIdx m0 k)) ∧
      (∀ j fn', j < fi.toNat → getFn? m0.fns j = some fn' →
        ∀ p, p < fn'.code.length →
          insT[fnInstrOff m0.fns j + p]?.getD 0#64 = BitVec.ofNat 64 (wpInstrStartIdx m0 j p)) ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnT ⋆ array64 insTblPtr insT ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv InvO (fun (_, fi, _, _, ()) _ => m0.fns.length - fi.toNat)
        (fun J hJ => ?_) (fun J (wi, fi, ip, cur, ()) m' hInv ih => ?_)
    · fsteps
      tactic =>
        refine ⟨Nat.zero_le _, ?_, ?_, ?_, fnTbl, insTbl, hfnLen, hinsLen,
          fun _ hk => by simp at hk, fun _ _ hj => by simp at hj, hm⟩
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, fnWordOff_zero]; rfl
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, fnInstrOff_zero]
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, wpFnStartIdx_zero]; rfl
    · ftactic =>
        rename_i hfi hwi hip hcur fnT insT hfnTL hinsTL hfnOk hinsOk hm'
        rw [Blocks.get_here]
      fstep; fstep
      · fstep
        ftactic =>
          have hfiLt : fi.toNat < m0.fns.length := by rw [← hnf]; exact hc
          obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
          obtain ⟨_, _, hoffLe, _, _, _, _⟩ := validModBytes_fn_props hv hfn
          have hfnBound := wpFnStartIdx_bound_le hfn
          have hipBound := fnInstrOff_bound hfn
          have hfnPos : fi.toNat < fnT.length := by omega
          refine wp_store_vm_sep2 (A := Eq (progBs.At modPtr)) fi.toNat ?_ hfnPos
            (by framecalc using hm') fun m1 hm1 => ?_
          · change fnTblPtr + fi * 8 = _
            bv_omega
          let fnT1 := fnT.set fi.toNat cur
          have hfnT1Len : fnT1.length = m0.fns.length := by simp [fnT1, hfnTL]
          have hfnT1Ok : ∀ k, k < fi.toNat + 1 →
              fnT1[k]?.getD 0#64 = BitVec.ofNat 64 (wpFnStartIdx m0 k) := by
            intro k hk
            by_cases hkeq : k = fi.toNat
            · subst hkeq
              rw [vm_set_getElem?_self hfnPos]
              exact BitVec.eq_of_toNat_eq (by rw [hcur, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)])
            · rw [vm_set_getElem?_ne (by omega)]
              exact hfnOk k (by omega)
        fsteps
        ftactic =>
          refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi.toNat) rfl ?_
            hfit (by omega) (by framecalc using hm1) fun hdr hhdr => ?_
          · change (wi * 8).toNat = _
            bv_omega
          obtain ⟨_, _, hcl, _, _⟩ := wire_hdr_fields hv hfn hhdr
        fsteps
        ftactic =>
          let InvI : Tup Val [i64, i64] → Mem 64 → Prop := fun (c, pc, ()) m'' =>
            pc.toNat ≤ fn.code.length ∧
            c.toNat = wpInstrStartIdx m0 fi.toNat pc.toNat ∧
            ∃ insT' : List (BitVec 64),
              insT'.length = totalInstrs m0.fns ∧
              (∀ j fn', j < fi.toNat → getFn? m0.fns j = some fn' →
                ∀ p, p < fn'.code.length →
                  insT'[fnInstrOff m0.fns j + p]?.getD 0#64 =
                    BitVec.ofNat 64 (wpInstrStartIdx m0 j p)) ∧
              (∀ p, p < pc.toNat →
                insT'[fnInstrOff m0.fns fi.toNat + p]?.getD 0#64 =
                  BitVec.ofNat 64 (wpInstrStartIdx m0 fi.toNat p)) ∧
              (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnT1 ⋆ array64 insTblPtr insT' ⋆ R) m''
          refine wp_loop_inv InvI (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
            (fun JI hJI => ?_) (fun JI (c, pc, ()) m2 hInvI ihI => ?_)
        · fsteps
          tactic =>
            have hc8 : (cur + 8).toNat = cur.toNat + 8 := by
              rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]
              unfold wpFnArmLen wpFnPrologueLen jitFnPrologueLen at hfnBound
              omega
            refine ⟨Nat.zero_le _, ?_, insT, hinsTL, hinsOk, fun _ hp => by simp at hp,
              by framecalc using hm1⟩
            rw [hc8, hcur, show (0 : BitVec 64).toNat = 0 from rfl, wpInstrStartIdx_zero hfn]
        · ftactic =>
            rename_i hpc hcEq insT2 hinsT2L hinsPrev hinsCur hm2
            rw [Blocks.get_here]
          fstep; fstep
          · fstep
            ftactic =>
              have hpcLt : pc.toNat < fn.code.length := by rw [← hcl]; exact hc
              have hinsPos : fnInstrOff m0.fns fi.toNat + pc.toNat < insT2.length := by omega
              have hmemIns : ((Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnT1) ⋆
                  array64 insTblPtr insT2 ⋆ R) m2 := by framecalc using hm2
              refine wp_store_vm_sep2 (A := Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnT1)
                (fnInstrOff m0.fns fi.toNat + pc.toNat) ?_ hinsPos hmemIns fun m3 hm3 => ?_
              · change insTblPtr + (ip + pc) * 8 = _
                bv_omega
              let insT3 := insT2.set (fnInstrOff m0.fns fi.toNat + pc.toNat) c
              have hcurLt : wpInstrStartIdx m0 fi.toNat pc.toNat < 2 ^ 64 := by
                have := wpInstrStartIdx_le_total (pc := pc.toNat) hfn; omega
              have hinsPrev3 : ∀ j fn', j < fi.toNat → getFn? m0.fns j = some fn' →
                  ∀ p, p < fn'.code.length →
                    insT3[fnInstrOff m0.fns j + p]?.getD 0#64 =
                      BitVec.ofNat 64 (wpInstrStartIdx m0 j p) := by
                intro j fn' hj hfn' p hp
                have hlt := fnInstrOff_lt_of_lt hj hfn' hp
                rw [vm_set_getElem?_ne (by omega)]
                exact hinsPrev j fn' hj hfn' p hp
              have hinsCur3 : ∀ p, p < pc.toNat + 1 →
                  insT3[fnInstrOff m0.fns fi.toNat + p]?.getD 0#64 =
                    BitVec.ofNat 64 (wpInstrStartIdx m0 fi.toNat p) := by
                intro p hp
                by_cases hpeq : p = pc.toNat
                · subst hpeq
                  rw [vm_set_getElem?_self hinsPos]
                  exact BitVec.eq_of_toNat_eq (by rw [hcEq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt hcurLt])
                · rw [vm_set_getElem?_ne (by omega)]
                  exact hinsCur p (by omega)
            fsteps
            ftactic =>
              refine wp_call_load_le8 hLoad progBs _ modPtr
                (8 * (fnWordOff m0.fns fi.toNat + 1 + pc.toNat)) rfl ?_ hfit (by omega)
                (by framecalc using hm3) fun w hw => ?_
              · change ((wi + 1 + pc) * 8).toNat = _
                bv_omega
              obtain ⟨_, hop, _⟩ := wire_instr_fields hv hfn hpcLt hw
            fsteps
            ftactic =>
              refine call_step_of_has hArm ?_
              simp only [jwaArmLenSpec, vals, Arg.val]
              rw [hop, wpInstrArmLen_op]
            fsteps
            · tactic => bv_omega
            · tactic =>
                have hnext : (pc + 1).toNat = pc.toNat + 1 := by bv_omega
                have hsucc := wpInstrStartIdx_succ hfn hpcLt
                have hle := wpInstrStartIdx_le_total (pc := pc.toNat + 1) hfn
                have hcN : (c + BitVec.ofNat 64 (wpInstrArmLen (fn.code[pc.toNat]'hpcLt))).toNat =
                    wpInstrStartIdx m0 fi.toNat (pc.toNat + 1) := by
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hcEq]
                  omega
                refine ⟨by omega, by rw [hnext]; exact hcN, insT3, by simp [insT3, hinsT2L],
                  hinsPrev3, by rw [hnext]; exact hinsCur3, by framecalc using hm3⟩
          · fsteps
            · tactic => bv_omega
            · tactic =>
                have hpcEq : pc.toNat = fn.code.length := by
                  have : ¬ pc.toNat < fn.code.length := by rw [← hcl]; exact hc
                  omega
                have hnext : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
                have hcEnd : c.toNat = wpFnStartIdx m0 (fi.toNat + 1) := by
                  rw [hcEq, hpcEq, wpInstrStartIdx_full hfn]
                  unfold wpFnStartIdx
                  rw [wpFnStartIdxAux_succ _ _ _ _ hfn]
                refine ⟨by omega, ?_, ?_, by rw [hnext]; exact hcEnd, fnT1, insT2, hfnT1Len,
                  hinsT2L, by rw [hnext]; exact hfnT1Ok, ?_, hm2⟩
                · rw [hnext, fnWordOff_succ _ _ _ hfn, BitVec.toNat_add, BitVec.toNat_add, hwi]
                  erw [hcl]
                  rw [show (1 : BitVec 64).toNat = 1 from rfl]
                  omega
                · rw [hnext, fnInstrOff_succ _ _ _ hfn, BitVec.toNat_add, hip]
                  erw [hcl]; omega
                · intro j fn' hj hfn' p hp
                  rw [hnext] at hj
                  by_cases hjeq : j = fi.toNat
                  · subst hjeq
                    have hfeq : fn' = fn := Option.some.inj (hfn'.symm.trans hfn)
                    subst hfeq
                    exact hinsCur p (by omega)
                  · exact hinsPrev j fn' (by omega) hfn' p hp
      · fsteps
        tactic =>
          have hfiEq : fi.toNat = m0.fns.length := by
            have : ¬ fi.toNat < m0.fns.length := by rw [← hnf]; exact hc
            omega
          have hcurEq : cur = BitVec.ofNat 64 (wpTotalArmInstrs m0) := by
            apply BitVec.eq_of_toNat_eq
            rw [hcur, hfiEq, wpFnStartIdx_all, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hcurEq]
          refine hQ fnT insT m' ⟨hfnTL, fun k hk => hfnOk k (by omega)⟩
            ⟨hinsTL, fun j fn' hfn' p hp =>
              hinsOk j fn' (by have := getFn?_lt_length hfn'; omega) hfn' p hp⟩ hm'

/-! ## 5. Pass 2: Strictly-Linear `jwa_emit_fns` WP Proof -/

private theorem wpRefInstrWords_length (c t : Nat) (ins : Instr0) :
    (wpRefInstrWords c t ins).length = wpInstrArmLen ins := by
  rw [← wpInstrArmLen_op]
  rcases ins with ⟨o, d, s1, s2, imm⟩
  match o with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => rfl
  | n + 30 =>
    rw [wpArmLen_hi _ (show 27 ≤ n + 30 by omega)]
    unfold wpRefInstrWords
    simp only [show n + 30 ≠ 0 by omega, show n + 30 ≠ 1 by omega, show n + 30 ≠ 2 by omega,
      show ¬ n + 30 ≤ 16 by omega, show ¬ n + 30 ≤ 22 by omega, show n + 30 ≠ 23 by omega,
      show n + 30 ≠ 24 by omega, show n + 30 ≠ 25 by omega, show n + 30 ≠ 26 by omega, ↓reduceIte]
    rfl

private theorem wpRefCodeWords_length (m : FlatMod0) (fi c : Nat) (code : List Instr0) :
    (wpRefCodeWords m fi c code).length = wpCodeArmLen code := by
  induction code generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [wpRefCodeWords, List.length_append, wpRefInstrWords_length, ih, wpCodeArmLen]

private theorem wpRefFnsWordsAux_length (m : FlatMod0) (fi c : Nat) (fns : List FlatFn0) :
    (wpRefFnsWordsAux m fi c fns).length = wpFnsArmLen fns := by
  induction fns generalizing fi c with
  | nil => rfl
  | cons f fs ih =>
    simp only [wpRefFnsWordsAux, List.length_append, wpRefCodeWords_length, ih, wpFnsArmLen,
      wpFnArmLen, wpRefPrologueWords, List.length_cons, List.length_nil, wpFnPrologueLen,
      jitFnPrologueLen]

private theorem drop_getFn {fns : List FlatFn0} {i : Nat} {fn : FlatFn0}
    (h : getFn? fns i = some fn) : fns.drop i = fn :: fns.drop (i + 1) := by
  induction fns generalizing i with
  | nil => cases h
  | cons f fs ih =>
    cases i with
    | zero => simp only [getFn?, Option.some.injEq] at h; subst h; rfl
    | succ k => simp only [getFn?] at h; exact ih h

private theorem wpRefTgt_jmp_in {m : FlatMod0} {fi cur : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? m.fns fi = some fn) (hop : ins.op = 23 ∨ ins.op = 24)
    (hlt : ins.imm < fn.code.length) :
    wpRefTgt m fi cur ins = wpInstrStartIdx m fi ins.imm := by
  unfold wpRefTgt wpJmpTarget
  rcases hop with h | h <;> rw [h] <;> simp [opKind, hfn, hlt]

private theorem wpRefTgt_call_in {m : FlatMod0} {fi cur : Nat} {ins : Instr0}
    (hop : ins.op = 25) (hlt : ins.imm < m.fns.length) :
    wpRefTgt m fi cur ins = wpFnStartIdx m ins.imm := by
  unfold wpRefTgt wpCallTarget
  rw [hop]; simp [opKind, hlt]

private theorem wpRefTgt_self {m : FlatMod0} {fi cur : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? m.fns fi = some fn)
    (hnotJmp : ¬ ((ins.op = 23 ∨ ins.op = 24) ∧ ins.imm < fn.code.length))
    (hnotCall : ¬ (ins.op = 25 ∧ ins.imm < m.fns.length)) :
    wpRefTgt m fi cur ins = cur := by
  rcases ins with ⟨o, d, s1, s2, imm⟩
  simp only at hnotJmp hnotCall
  match o with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 26 | 27 | 28 | 29 => rfl
  | 23 =>
    have hge : ¬ imm < fn.code.length := fun h => hnotJmp ⟨Or.inl rfl, h⟩
    unfold wpRefTgt wpJmpTarget; simp [opKind, hfn, hge]
  | 24 =>
    have hge : ¬ imm < fn.code.length := fun h => hnotJmp ⟨Or.inr rfl, h⟩
    unfold wpRefTgt wpJmpTarget; simp [opKind, hfn, hge]
  | 25 =>
    have hge : ¬ imm < m.fns.length := fun h => hnotCall ⟨rfl, h⟩
    unfold wpRefTgt wpCallTarget; simp [opKind, hge]
  | n + 30 =>
    obtain ⟨k, hk⟩ : ∃ k, n + 30 - 23 = k + 7 := ⟨n, by omega⟩
    unfold wpRefTgt
    simp only [opKind, ble_false (show 2 < n + 30 by omega),
      ble_false (show 16 < n + 30 by omega), ble_false (show 19 < n + 30 by omega),
      ble_false (show 22 < n + 30 by omega), hk, Bool.false_eq_true, ite_false]

private theorem wpRefTgt_le_total {m : FlatMod0} {fi cur : Nat} {fn : FlatFn0} {ins : Instr0}
    (hfn : getFn? m.fns fi = some fn) (hcur : cur ≤ wpTotalArmInstrs m) :
    wpRefTgt m fi cur ins ≤ wpTotalArmInstrs m := by
  by_cases hj : (ins.op = 23 ∨ ins.op = 24) ∧ ins.imm < fn.code.length
  · rw [wpRefTgt_jmp_in hfn hj.1 hj.2]; exact wpInstrStartIdx_le_total hfn
  · by_cases hc : ins.op = 25 ∧ ins.imm < m.fns.length
    · rw [wpRefTgt_call_in hc.1 hc.2]
      exact wpFnStartIdxAux_le wpEntryStubLen m.fns ins.imm
    · rw [wpRefTgt_self hfn hj hc]; exact hcur

theorem jwa_emit_fns_wp (Γ : Env)
    (hLoad : Γ.Has "lqb0_load_le" lqb0LoadLeSpec)
    (hPro : Γ.Has "jwa_emit_prologue" jwaEmitPrologueSpec)
    (hInstr : Γ.Has "jwa_emit_instr" jwaEmitInstrSpec)
    (hArm : Γ.Has "jwa_arm_len" jwaArmLenSpec) :
    ∀ xs m Q X, jwaEmitFnsSpec xs m Q X → Func.wp Γ jwa_emit_fns_body xs m Q X := by
  rintro ⟨modPtr, numFns, fnTblPtr, insTblPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨progBs, outBs, X0, fnTbl, insTbl, m0, R, hv, hnf, hfnTbl, hinsTbl, htot, hout, hX0, hcap,
      hfitOut, hm, hQ⟩
  unfold Func.wp jwa_emit_fns_body
  have hTotLen : (X0 ++ wpRefFnsWords m0).length = wpTotalArmInstrs m0 := by
    simp only [List.length_append, hX0, wpRefFnsWords, wpRefFnsWordsAux_length, wpTotalArmInstrs]
  have htotB : wpTotalArmInstrs m0 < 2 ^ 25 := htot
  have hlenLt := hv.1
  have hmod8 := (validModBytes_props hv).2.1
  have hfitMod : progBs.length ≤ 2 ^ 64 := by dsimp only [maxArenaLen] at hlenLt; omega
  have htw := validModBytes_totalWords hv
  dsimp only [maxArenaLen] at hlenLt
  let InvO : Tup Val [i64, i64, i64, i64] → Mem 64 → Prop := fun (fi, wi, ip, cur, ()) m' =>
    fi.toNat ≤ m0.fns.length ∧
    wi.toNat = fnWordOff m0.fns fi.toNat ∧
    ip.toNat = fnInstrOff m0.fns fi.toNat ∧
    cur.toNat = wpFnStartIdx m0 fi.toNat ∧
    ∃ (Y : List Nat) (outBs' : List UInt8),
      Y.length = cur.toNat ∧
      Y ++ wpRefFnsWordsAux m0 fi.toNat cur.toNat (m0.fns.drop fi.toNat) =
        X0 ++ wpRefFnsWords m0 ∧
      outBs'.length = outBs.length ∧
      wpOutWords outBs' Y ∧
      (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl ⋆ array64 insTblPtr insTbl ⋆
        Eq (outBs'.At outPtr) ⋆ R) m'
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv InvO (fun (fi, _, _, _, ()) _ => m0.fns.length - fi.toNat)
        (fun J hJ => ?_) (fun J (fi, wi, ip, cur, ()) m' hInv ih => ?_)
    · fsteps
      tactic =>
        refine ⟨Nat.zero_le _, ?_, ?_, ?_, X0, outBs, ?_, ?_, rfl, hout, hm⟩
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, fnWordOff_zero]; rfl
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, fnInstrOff_zero]
        · rw [show (0 : BitVec 64).toNat = 0 from rfl, wpFnStartIdx_zero]; rfl
        · rw [hX0]; rfl
        · rfl
    · ftactic =>
        rename_i hfi hwi hip hcur Y outB hYl hYeq houtL hYout hm'
        rw [Blocks.get_here]
      fstep; fstep
      · fstep
        ftactic =>
          have hfiLt : fi.toNat < m0.fns.length := by rw [← hnf]; exact hc
          obtain ⟨fn, hfn⟩ := getFn?_exists_of_lt hfiLt
          obtain ⟨_, _, hoffLe, _, _, _, _⟩ := validModBytes_fn_props hv hfn
          have hipBound := fnInstrOff_bound hfn
          have hdrop := drop_getFn hfn
          rw [hdrop] at hYeq
          have hLen := congrArg List.length hYeq
          simp only [wpRefFnsWordsAux, List.length_append, wpRefCodeWords_length,
            wpRefFnsWordsAux_length, hTotLen, wpRefPrologueWords, List.length_cons,
            List.length_nil] at hLen
          have hcap' : 4 * wpTotalArmInstrs m0 ≤ outB.length := by omega
          refine wp_call_load_le8 hLoad progBs _ modPtr (8 * fnWordOff m0.fns fi.toNat) rfl ?_
            hfitMod (by omega) (by framecalc using hm') fun hdr hhdr => ?_
          · change (wi * 8).toNat = _
            bv_omega
          obtain ⟨hna, hnr, hcl, hnanr, hnr256⟩ := wire_hdr_fields hv hfn hhdr
        fsteps
        ftactic =>
          refine call_step_of_has hPro ?_
          simp only [jwaEmitPrologueSpec, vals, Arg.val]
          change (hdr % 256).toNat ≤ (hdr >>> 8 % 256).toNat ∧ (hdr >>> 8 % 256).toNat < 256 ∧
            wpEmitPre outPtr cur.toNat
              (wpRefPrologueWords (hdr % 256).toNat (hdr >>> 8 % 256).toNat) m' _
          rw [hna, hnr]
          refine ⟨hnanr, hnr256, outB, Y,
            Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl ⋆ array64 insTblPtr insTbl ⋆ R,
            hYout, hYl, ?_, by omega, by framecalc using hm', fun outB2 m2 hl2 hout2 hm2 => ?_⟩
          · simp only [wpRefPrologueWords, List.length_cons, List.length_nil]; omega
          have hcurB : cur.toNat + 8 + wpCodeArmLen fn.code < 2 ^ 25 := by omega
          let InvI : Tup Val [i64, i64] → Mem 64 → Prop := fun (c, pc, ()) m'' =>
            pc.toNat ≤ fn.code.length ∧
            c.toNat = cur.toNat + 8 + wpPcOffsetAux 0 fn.code pc.toNat ∧
            ∃ (Y' : List Nat) (outB' : List UInt8),
              Y'.length = c.toNat ∧
              Y' ++ wpRefCodeWords m0 fi.toNat c.toNat (fn.code.drop pc.toNat) ++
                wpRefFnsWordsAux m0 (fi.toNat + 1) (cur.toNat + wpFnArmLen fn)
                  (m0.fns.drop (fi.toNat + 1)) = X0 ++ wpRefFnsWords m0 ∧
              outB'.length = outBs.length ∧
              wpOutWords outB' Y' ∧
              (Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl ⋆ array64 insTblPtr insTbl ⋆
                Eq (outB'.At outPtr) ⋆ R) m''
        fsteps
        ftactic =>
          refine wp_loop_inv InvI (fun (_, pc, ()) _ => fn.code.length - pc.toNat)
            (fun JI hJI => ?_) (fun JI (c, pc, ()) m3 hInvI ihI => ?_)
        · fsteps
          tactic =>
            have hc8 : (cur + 8).toNat = cur.toNat + 8 := by
              rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]; omega
            refine ⟨Nat.zero_le _, ?_, Y ++ wpRefPrologueWords fn.numArgs fn.numRegs, outB2,
              ?_, ?_, by omega, hout2, by framecalc using hm2⟩
            · rw [hc8, show (0 : BitVec 64).toNat = 0 from rfl]; cases fn.code <;> rfl
            · simp only [List.length_append, wpRefPrologueWords, List.length_cons,
                List.length_nil]
              omega
            · rw [hc8, show (0 : BitVec 64).toNat = 0 from rfl, List.drop_zero, ← hYeq, hcur]
              simp only [wpRefFnsWordsAux, List.append_assoc, wpFnPrologueLen, jitFnPrologueLen]
        · ftactic =>
            rename_i hpc hcEq Y3 outB3 hY3l hY3eq hout3L hY3out hm3
            rw [Blocks.get_here]
          fstep; fstep
          · fstep
            ftactic =>
              have hpcLt : pc.toNat < fn.code.length := by rw [← hcl]; exact hc
              refine wp_call_load_le8 hLoad progBs _ modPtr
                (8 * (fnWordOff m0.fns fi.toNat + 1 + pc.toNat)) rfl ?_ hfitMod (by omega)
                (by framecalc using hm3) fun w hw => ?_
              · change ((wi + 1 + pc) * 8).toNat = _
                bv_omega
              obtain ⟨hdec, hop, himm⟩ := wire_instr_fields hv hfn hpcLt hw
              have hdropc := List.drop_eq_getElem_cons hpcLt
              rw [hdropc] at hY3eq
              simp only [wpRefCodeWords, List.append_assoc] at hY3eq
              have hLen3 := congrArg List.length hY3eq
              simp only [List.length_append, wpRefInstrWords_length, wpRefCodeWords_length,
                wpRefFnsWordsAux_length, hTotLen] at hLen3
              have hTgtLe := wpRefTgt_le_total (cur := c.toNat) (ins := fn.code[pc.toNat]'hpcLt)
                hfn (by omega)
              let PB : Tup Val [i64] → Mem 64 → Prop := fun (t, ()) m'' =>
                m'' = m3 ∧
                t = BitVec.ofNat 64 (wpRefTgt m0 fi.toNat c.toNat (fn.code[pc.toNat]'hpcLt))
            fstep
            ftactic =>
              refine wp_join_group PB (fun JB (t, ()) mB hPB => ?_) (fun JB hJB => ?_)
            · ftactic =>
                rename_i hmB htB
                subst hmB
                subst htB
                rw [Blocks.get_here]
              fsteps
              ftactic =>
                refine call_step_of_has hInstr ?_
                simp only [jwaEmitInstrSpec, vals, Arg.val]
                rw [hdec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                refine ⟨outB3, Y3,
                  Eq (progBs.At modPtr) ⋆ array64 fnTblPtr fnTbl ⋆ array64 insTblPtr insTbl ⋆ R,
                  hY3out, hY3l, ?_, by omega, by framecalc using hm3,
                  fun outB4 m4 hl4 hout4 hm4 => ?_⟩
                · rw [wpRefInstrWords_length]; omega
              fsteps
              ftactic =>
                refine call_step_of_has hArm ?_
                simp only [jwaArmLenSpec, vals, Arg.val]
                rw [hop, wpInstrArmLen_op]
              fsteps
              · tactic => bv_omega
              · tactic =>
                  have hnext : (pc + 1).toNat = pc.toNat + 1 := by bv_omega
                  have hcN : (c + BitVec.ofNat 64 (wpInstrArmLen (fn.code[pc.toNat]'hpcLt))).toNat =
                      c.toNat + wpInstrArmLen (fn.code[pc.toNat]'hpcLt) := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  refine ⟨by omega, ?_, Y3 ++ wpRefInstrWords c.toNat
                    (wpRefTgt m0 fi.toNat c.toNat (fn.code[pc.toNat]'hpcLt))
                    (fn.code[pc.toNat]'hpcLt), outB4, ?_, ?_, by omega, hout4,
                    by framecalc using hm4⟩
                  · rw [hcN, hnext, wpPcOffsetAux_succ _ _ _ hpcLt, hcEq]; omega
                  · simp only [List.length_append, wpRefInstrWords_length]; omega
                  · rw [hcN, hnext]; simp only [List.append_assoc]; exact hY3eq
            · fsteps
              · ftactic =>
                  dsimp only [lift2] at *
                  simp only [show (32 : BitVec 64).toNat % 64 = 32 by decide] at *
                  have h2324 : (fn.code[pc.toNat]'hpcLt).op = 23 ∨
                      (fn.code[pc.toNat]'hpcLt).op = 24 :=
                    Or.inl (by rw [← hop]; bv_omega)
                  have himmLt : (fn.code[pc.toNat]'hpcLt).imm < fn.code.length := by
                    rw [← himm, ← hcl]; exact hc
                  have hpos : fnInstrOff m0.fns fi.toNat + (fn.code[pc.toNat]'hpcLt).imm <
                      insTbl.length := by rw [hinsTbl.1]; omega
                  refine wp_load_vm (base := insTblPtr) (xs := insTbl)
                    (fnInstrOff m0.fns fi.toNat + (fn.code[pc.toNat]'hpcLt).imm) ?_ hpos
                    (by framecalc using hm3) fun v hv => ?_
                  · change insTblPtr + (ip + (w >>> 32)) * 8 = _
                    bv_omega
                  · rw [hinsTbl.2 fi.toNat fn hfn _ himmLt] at hv
                    subst hv
                    c0_hfast_nogrp_nobound
                    exact hJB _ m3 ⟨rfl, by rw [wpRefTgt_jmp_in hfn h2324 himmLt]⟩
              · ftactic =>
                  dsimp only [lift2] at *
                  simp only [show (32 : BitVec 64).toNat % 64 = 32 by decide] at *
                  have hnotLt : ¬ (w >>> 32).toNat < (hdr >>> 32).toNat := by assumption
                  have hnot25 : ¬ w % 256 = 25 := by assumption
                  have hnotJ : ¬ (((fn.code[pc.toNat]'hpcLt).op = 23 ∨
                      (fn.code[pc.toNat]'hpcLt).op = 24) ∧
                      (fn.code[pc.toNat]'hpcLt).imm < fn.code.length) := by
                    rw [← himm, ← hcl]; intro h; exact hnotLt h.2
                  have hnotC : ¬ ((fn.code[pc.toNat]'hpcLt).op = 25 ∧
                      (fn.code[pc.toNat]'hpcLt).imm < m0.fns.length) := by
                    intro h; exact hnot25 (BitVec.eq_of_toNat_eq (by rw [hop, h.1]; rfl))
                  refine ⟨rfl, ?_⟩
                  rw [wpRefTgt_self hfn hnotJ hnotC]
                  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)])
              · ftactic =>
                  dsimp only [lift2] at *
                  simp only [show (32 : BitVec 64).toNat % 64 = 32 by decide] at *
                  have h2324 : (fn.code[pc.toNat]'hpcLt).op = 23 ∨
                      (fn.code[pc.toNat]'hpcLt).op = 24 :=
                    Or.inr (by rw [← hop]; bv_omega)
                  have himmLt : (fn.code[pc.toNat]'hpcLt).imm < fn.code.length := by
                    rw [← himm, ← hcl]; exact hc
                  have hpos : fnInstrOff m0.fns fi.toNat + (fn.code[pc.toNat]'hpcLt).imm <
                      insTbl.length := by rw [hinsTbl.1]; omega
                  refine wp_load_vm (base := insTblPtr) (xs := insTbl)
                    (fnInstrOff m0.fns fi.toNat + (fn.code[pc.toNat]'hpcLt).imm) ?_ hpos
                    (by framecalc using hm3) fun v hv => ?_
                  · change insTblPtr + (ip + (w >>> 32)) * 8 = _
                    bv_omega
                  · rw [hinsTbl.2 fi.toNat fn hfn _ himmLt] at hv
                    subst hv
                    c0_hfast_nogrp_nobound
                    exact hJB _ m3 ⟨rfl, by rw [wpRefTgt_jmp_in hfn h2324 himmLt]⟩
              · ftactic =>
                  dsimp only [lift2] at *
                  simp only [show (32 : BitVec 64).toNat % 64 = 32 by decide] at *
                  have hnotLt : ¬ (w >>> 32).toNat < (hdr >>> 32).toNat := by assumption
                  have hnot25 : ¬ w % 256 = 25 := by assumption
                  have hnotJ : ¬ (((fn.code[pc.toNat]'hpcLt).op = 23 ∨
                      (fn.code[pc.toNat]'hpcLt).op = 24) ∧
                      (fn.code[pc.toNat]'hpcLt).imm < fn.code.length) := by
                    rw [← himm, ← hcl]; intro h; exact hnotLt h.2
                  have hnotC : ¬ ((fn.code[pc.toNat]'hpcLt).op = 25 ∧
                      (fn.code[pc.toNat]'hpcLt).imm < m0.fns.length) := by
                    intro h; exact hnot25 (BitVec.eq_of_toNat_eq (by rw [hop, h.1]; rfl))
                  refine ⟨rfl, ?_⟩
                  rw [wpRefTgt_self hfn hnotJ hnotC]
                  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)])
              · ftactic =>
                  dsimp only [lift2] at *
                  simp only [show (32 : BitVec 64).toNat % 64 = 32 by decide] at *
                  have h25 : (fn.code[pc.toNat]'hpcLt).op = 25 := by rw [← hop]; bv_omega
                  have himmLt : (fn.code[pc.toNat]'hpcLt).imm < m0.fns.length := by
                    rw [← himm, ← hnf]; exact hc
                  have hpos : (fn.code[pc.toNat]'hpcLt).imm < fnTbl.length := by
                    rw [hfnTbl.1]; exact himmLt
                  refine wp_load_vm (base := fnTblPtr) (xs := fnTbl)
                    (fn.code[pc.toNat]'hpcLt).imm ?_ hpos
                    (by framecalc using hm3) fun v hv => ?_
                  · change fnTblPtr + (w >>> 32) * 8 = _
                    bv_omega
                  · rw [hfnTbl.2 _ himmLt] at hv
                    subst hv
                    c0_hfast_nogrp_nobound
                    exact hJB _ m3 ⟨rfl, by rw [wpRefTgt_call_in h25 himmLt]⟩
              · ftactic =>
                  dsimp only [lift2] at *
                  simp only [show (32 : BitVec 64).toNat % 64 = 32 by decide] at *
                  have hnot23 : ¬ w % 256 = 23 := by assumption
                  have hnot24 : ¬ w % 256 = 24 := by assumption
                  have hnotLt : ¬ (w >>> 32).toNat < numFns.toNat := by assumption
                  have hnotJ : ¬ (((fn.code[pc.toNat]'hpcLt).op = 23 ∨
                      (fn.code[pc.toNat]'hpcLt).op = 24) ∧
                      (fn.code[pc.toNat]'hpcLt).imm < fn.code.length) := by
                    rintro ⟨h | h, _⟩
                    · exact hnot23 (BitVec.eq_of_toNat_eq (by rw [hop, h]; rfl))
                    · exact hnot24 (BitVec.eq_of_toNat_eq (by rw [hop, h]; rfl))
                  have hnotC : ¬ ((fn.code[pc.toNat]'hpcLt).op = 25 ∧
                      (fn.code[pc.toNat]'hpcLt).imm < m0.fns.length) := by
                    rw [← himm, ← hnf]; intro h; exact hnotLt h.2
                  refine ⟨rfl, ?_⟩
                  rw [wpRefTgt_self hfn hnotJ hnotC]
                  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)])
              · ftactic =>
                  dsimp only [lift2] at *
                  simp only [show (32 : BitVec 64).toNat % 64 = 32 by decide] at *
                  have hnot23 : ¬ w % 256 = 23 := by assumption
                  have hnot24 : ¬ w % 256 = 24 := by assumption
                  have hnot25 : ¬ w % 256 = 25 := by assumption
                  have hnotJ : ¬ (((fn.code[pc.toNat]'hpcLt).op = 23 ∨
                      (fn.code[pc.toNat]'hpcLt).op = 24) ∧
                      (fn.code[pc.toNat]'hpcLt).imm < fn.code.length) := by
                    rintro ⟨h | h, _⟩
                    · exact hnot23 (BitVec.eq_of_toNat_eq (by rw [hop, h]; rfl))
                    · exact hnot24 (BitVec.eq_of_toNat_eq (by rw [hop, h]; rfl))
                  have hnotC : ¬ ((fn.code[pc.toNat]'hpcLt).op = 25 ∧
                      (fn.code[pc.toNat]'hpcLt).imm < m0.fns.length) := by
                    intro h; exact hnot25 (BitVec.eq_of_toNat_eq (by rw [hop, h.1]; rfl))
                  refine ⟨rfl, ?_⟩
                  rw [wpRefTgt_self hfn hnotJ hnotC]
                  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega)])
          · fsteps
            · tactic => bv_omega
            · tactic =>
                have hpcEq : pc.toNat = fn.code.length := by
                  have : ¬ pc.toNat < fn.code.length := by rw [← hcl]; exact hc
                  omega
                have hnext : (fi + 1).toNat = fi.toNat + 1 := by bv_omega
                have hcA : c.toNat = cur.toNat + wpFnArmLen fn := by
                  rw [hcEq, hpcEq, wpPcOffsetAux_full]
                  unfold wpFnArmLen wpFnPrologueLen jitFnPrologueLen; omega
                have hcN : c.toNat = wpFnStartIdx m0 (fi.toNat + 1) := by
                  rw [hcA, hcur]; unfold wpFnStartIdx
                  rw [wpFnStartIdxAux_succ _ _ _ _ hfn]
                refine ⟨by omega, ?_, ?_, by rw [hnext]; exact hcN, Y3, outB3, hY3l, ?_,
                  hout3L, hY3out, hm3⟩
                · rw [hnext, fnWordOff_succ _ _ _ hfn, BitVec.toNat_add, BitVec.toNat_add, hwi]
                  erw [hcl]
                  rw [show (1 : BitVec 64).toNat = 1 from rfl]
                  omega
                · rw [hnext, fnInstrOff_succ _ _ _ hfn, BitVec.toNat_add, hip]
                  erw [hcl]; omega
                · rw [hpcEq, List.drop_eq_nil_of_le (Nat.le_refl _)] at hY3eq
                  simp only [wpRefCodeWords, List.append_nil] at hY3eq
                  rw [hnext, hcA]; exact hY3eq
      · fsteps
        tactic =>
          have hfiEq : fi.toNat = m0.fns.length := by
            have : ¬ fi.toNat < m0.fns.length := by rw [← hnf]; exact hc
            omega
          rw [hfiEq, List.drop_eq_nil_of_le (Nat.le_refl _)] at hYeq
          simp only [wpRefFnsWordsAux, List.append_nil] at hYeq
          rw [hYeq] at hYout
          exact hQ outB m' houtL hYout hm'

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64
