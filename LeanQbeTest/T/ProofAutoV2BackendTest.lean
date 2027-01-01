/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Logic.PeelTactics
import LeanQbe.T.Logic.BvBitTactics
import LeanQbe.T.IselStepAttr
import LeanQbe.T.Amd64.IselStepRules
import LeanQbe.T.Amd64.IselLemmas4
import LeanQbe.T.Amd64.AsmV2.InstrSound
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Wasm.BinaryProv
import LeanQbe.T.Wasm.WasmTactics
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.IselStepAttr
meta import LeanQbe.T.Wasm.WasmTactics
meta import LeanQbe.T.Native.Std3Guard

/-!
# Backend & Determinism Proof Automation (`PA-V2-3`) Regression & Feature Test Suite

Exercises every `PA-V2-3` deliverable in unit-test format (`<= std3`, `0` sorry, `0` warnings):
1. `LeanQbe.T.Logic.PeelTactics`: `peel1` & `peel_det` across `Option.bind`/`Option.guard`,
   `Except`, `Sum`, `Bool`, and multi-hypothesis lockstep `[h1, h2]`.
2. `LeanQbe.T.Logic.BvBitTactics`: `bv_bit_grind` + `@[bv_bit_simp]` bit-slicing rules
   (`getLsbD_take`, `getLsbD_drop`, `getLsbD_replaceLow`).
3. `LeanQbe.T.IselStepAttr` & `LeanQbe.T.Amd64.IselStepRules`: `Reg64s`/`RegZmms` `@[grind =]`
   rules, `nolab_auto` over `emitClean`/`++`/`Option`, `isel_steps` + `isel_x64_frame`, and
   `AsmV2` `has_form_spec_auto` + `AsmV2Grind`.
4. `LeanQbe.T.Det.DetTactics` (`DetGrind` + `PeelTactics` re-export) &
   `LeanQbe.T.Wasm.BinaryProv` (`Reader.remaining_eq_toList_length` `@[grind hom]`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.ProofAutoV2BackendTest

open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Wasm
open LeanQbe.T.Native.Std3Guard
open scoped IselStep

/-! ## 1. `PeelTactics` (`peel1`, `peel_det`) -/

private def sampleOptChain (mx : Option Nat) (my : Option Nat) : Option Nat := do
  let x ← mx
  let _ ← Option.guard (fun n => n < 16) x
  let y ← my
  some (x + y)

theorem test_peel1_option_guard {mx my : Option Nat} {z : Nat}
    (h : sampleOptChain mx my = some z) :
    ∃ x y, mx = some x ∧ x < 16 ∧ my = some y ∧ z = x + y := by
  unfold sampleOptChain at h
  peel1 h => x hx; peel1 h => _ hlt; peel1 h => y hy
  simp only [Option.some.injEq] at h
  simp only [decide_eq_true_eq] at hlt
  exact ⟨x, y, rfl, hlt, rfl, h.symm⟩

private def sampleExceptChain (ea : Except String Nat) (eb : Except String Nat) :
    Except String Nat := do
  let a ← ea
  if a == 0 then throw "zero"
  let b ← eb
  pure (a + b)

theorem test_peel_det_lockstep {ea eb : Except String Nat} {r1 r2 : Nat}
    (h1 : sampleExceptChain ea eb = .ok r1) (h2 : sampleExceptChain ea eb = .ok r2) :
    r1 = r2 ∧ r1 > 0 := by
  unfold sampleExceptChain at h1 h2
  peel_det [h1, h2]
  simp only [Except.ok.injEq] at h1 h2
  subst h1; subst h2
  simp_all only [beq_iff_eq]
  exact ⟨trivial, by omega⟩

/-! ## 2. `BvBitTactics` (`bv_bit_grind`) -/

theorem test_bv_bit_grind_identities (hi lo : BitVec 32) (orig : BitVec 64) (b : BitVec 8) :
    ((hi ++ lo).take 32 = lo) ∧
    (((hi ++ lo).drop 32).setWidth 32 = hi) ∧
    ((orig.replaceLow b).setWidth 8 = b) ∧
    ((orig.replaceLow b).extractLsb' 8 24 = orig.extractLsb' 8 24) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_bit_grind

/-! ## 3. `Amd64` (`Reg64s` `[grind =]`, `nolab_auto`, `isel_steps`, `has_form_spec_auto`) -/

theorem test_reg64s_and_zmms_grind (rg : Reg64s) (zm : RegZmms) (r : Reg64) (m0 m1 : RegMm)
    (hr : r ≠ .r10 ∧ r ≠ .r11) (hm : m0 ≠ m1) (v10 v11 : BitVec 64) (z0 z1 : BitVec 512) :
    (((rg.set64 .r10 v10).set64 .r11 v11).get64 r = rg.get64 r) ∧
    (((rg.set64 .r10 v10).set64 .r11 v11).get64 .r10 = v10) ∧
    (((zm.set512 m0 z0).set512 m1 z1).get512 m0 = z0) := by
  grind

private def sampleEmitSeq (flag : Bool) (mi : Option Instr) (rd rs : Reg64) :
    Option (List Directive × FlagMask) := do
  let i0 ← mi
  let pre := if flag then [movI .r10 rs] else []
  some (emitClean (pre ++ [i0, movlI rd .r10]), maskNone)

theorem test_nolab_auto_seq {flag : Bool} {mi : Option Instr} {rd rs : Reg64}
    {c : List Directive} {cl : FlagMask} (h : sampleEmitSeq flag mi rd rs = some (c, cl)) :
    ∀ l, Kraken.Directive.label l ∉ c := by
  unfold sampleEmitSeq at h; nolab_auto h

theorem test_isel_steps_and_frame [Host] {E : Int64 → MachineData → Prop}
    (s : MachineData) (rd : Reg64) (hrd : rd ∉ x64Scratch) (v : BitVec 32) :
    _root_.Program.wp (emitClean [moviI .r10 (v.setWidth 64), movWI .W32 rd .r10])
      (OpPost1 (.bits 32) rd v maskNone s) E s := by
  have h10 := (ne_of_not_mem_x64Scratch hrd).1
  simp only [emitClean_cons, emitClean_nil]
  isel_steps
  refine ⟨(GprHolds.bits_iff .W32 _ _).2 ?_, rfl, ?_⟩
  · dsimp [Machine.getGpr]
    simp [BitVec.setWidth_setWidth_of_le]
  · isel_x64_frame

private theorem sampleAluMemSrc_ok :
    ([AluKind.add, .sub].all fun k =>
      [true, false].all fun a =>
        hasFormInChunks [ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5] (aluMemSrcDesc k a)) =
      true := by
  decide

theorem test_has_form_spec_auto_sample (isW8 : Bool) :
    hasFormSpec (aluMemSrcDesc .add isW8) = true := by
  has_form_spec_auto sampleAluMemSrc_ok [ruleChunk2, ruleChunk3, ruleChunk4, ruleChunk5]

/-! ## 4. `DetGrind` & `AsmV2Grind` -/

section DetAndAsmV2Auto
open scoped LeanQbe.T.DetGrind

theorem test_det_grind_pack (xs : List Nat) (i j v : Nat) (hj : j < i) (b : BitVec 64) :
    (xs.set i v)[j]? = xs[j]? ∧
    (b + BitVec.ofNat 64 4) + BitVec.ofNat 64 8 = b + BitVec.ofNat 64 12 ∧
    (encodeSpine (.vex3 false false false 1#5 true 0#4 0#2)).length = 3 := by
  grind

end DetAndAsmV2Auto

#assert_std3 LeanQbe.T.bv_getLsbD_ofNat_two_pow
#assert_std3 LeanQbe.T.bv_getLsbD_ofNat_two_pow_sub_one
#assert_std3 LeanQbe.T.Amd64.getLsbD_replaceLow
#assert_std3 LeanQbe.T.Amd64.opDiv_spec
#assert_std3 LeanQbe.T.Amd64.opAddc_spec
#assert_std3 LeanQbe.T.Amd64.opSubb_spec
#assert_std3 LeanQbe.T.Amd64.opMulw_spec
#assert_std3 LeanQbe.T.Amd64.AsmV2.hasFormSpec_aluImm
#assert_std3 test_peel1_option_guard
#assert_std3 test_peel_det_lockstep
#assert_std3 test_bv_bit_grind_identities
#assert_std3 test_reg64s_and_zmms_grind
#assert_std3 test_nolab_auto_seq
#assert_std3 test_isel_steps_and_frame
#assert_std3 test_has_form_spec_auto_sample
#assert_std3 test_det_grind_pack

end LeanQbeTest.T.ProofAutoV2BackendTest
