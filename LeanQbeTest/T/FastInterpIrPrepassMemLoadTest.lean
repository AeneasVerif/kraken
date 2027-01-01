/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.IrPrepassLemmas
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.FastInterp.IrPrepassLemmas
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Notation
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# FastInterp `IrPrepass` `memLoad` + `assumeBits` Unit Test & Axiom Audit

Verifies Tier-1 FastInterp PR-C (`FiPassKind.memLoad`, `FiPassKind.assumeBits`, `fiPrepassPasses`):
1. Differential `#guard` execution and bytecode inspection of `memLoadMod` across raw,
   `fiPrepassNoInl`, and zero-round-trip `compileFlat (fiPrepassNoInlTFlat ...)`: confirms
   store-to-load forwarding across a disjoint store (`po` vs `po + 8`) and redundant-load CSE
   eliminate all `.ld8` instructions while preserving exact `runFastInterpRc` outputs.
2. Differential `#guard` execution and bytecode inspection of `assumeBitsMod` under
   `runFiPasses [.assumeBits, .dceP]` (via `runFiPasses_tflatPass`): confirms both known-zero mask
   propagation (`(x & 0xff) & 0xffff -> x & 0xff`) and branch-implied `BitFact` elimination
   (`(y & 1) == 0 => y & ~1 -> y`) drop redundant `.andI` instructions with exact `rc` parity.
3. Single-line `#print axioms` audit (`<= std3`) on `IrPrepass` and `IrPrepassLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpIrPrepassMemLoadTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def countLd8 (code : Array Instr) : Nat :=
  code.foldl (fun acc ins => match ins with | .ld8 .. | .ld8d .. => acc + 1 | _ => acc) 0

private def countSt8 (code : Array Instr) : Nat :=
  code.foldl (fun acc ins => match ins with | .st8 .. | .st8d .. => acc + 1 | _ => acc) 0

private def countAndI (code : Array Instr) : Nat :=
  code.foldl (fun acc ins => match ins with | .andI .. => acc + 1 | _ => acc) 0

private def countTFlatAnd {rs : List Ty} : TFlat rs → Nat
  | .let_ (op := ⟨.and _, _⟩) k => 1 + countTFlatAnd k
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k | .callInd _ _ _ k => countTFlatAnd k
  | .stackalloc _ _ _ b k => countTFlatAnd b + countTFlatAnd k
  | .jnz _ t e => countTFlatAnd t + countTFlatAnd e
  | .group _ k => countTFlatAnd k
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => 0

/-! ## 1. `memLoad` in `fiPrepassPasses` (Disjoint Store Forwarding + Load CSE) -/

private def memLoadFn : Fn :=
  tqbe $mem_load_entry(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %short =b cultl %n, 16
    jnz %short, { ret 0 }, {
      %v0 =l add %l1, 42
      %v1 =l add %l2, 100
      %po8 =l add %po, 8
      store %v0, %po
      store %v1, %po8
      %a =l load %po
      %b =l load %po
      %c =l load %po8
      %ab =l add %a, %b
      %res =l add %ab, %c
      ret %res
    }
  }

private def memLoadMod : Module :=
  ⟨[memLoadFn], [], [], []⟩

private def memLoadExpected (l1 l2 n : BitVec 64) : BitVec 64 :=
  if BitVec.ult n 16#64 then 0#64 else (l1 + 42#64) + (l1 + 42#64) + (l2 + 100#64)

private def memLoadSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (_, l1, _, l2, po, n, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      po.toNat + n.toNat < 2 ^ 64 ∧
      (region po n.toNat ⋆ R) m ∧
      ∀ m', Q (memLoadExpected l1 l2 n, ()) m'

private def memLoadEnv : Env
  | "mem_load_entry", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      memLoadSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem memLoad_wf : memLoadFn.Wf := by t_wf_reify
private theorem memLoadMod_acyclic : memLoadMod.checkAcyclic = true := by t_kernel_rfl

private theorem memLoadMod_ok : ModuleOk memLoadEnv memLoadMod := by
  refine Module.moduleOk_of_checkAcyclic memLoadMod_acyclic
    (fun f hf => by simp [memLoadMod] at hf; subst hf; exact memLoad_wf) ?_
  intro f hf xs m Q X hc
  simp [memLoadMod] at hf; subst hf
  rcases xs with ⟨p1, l1, p2, l2, po, n, ⟨⟩⟩
  obtain ⟨R, hfit, hm, hQ⟩ := hc
  unfold Func.wp memLoadFn
  dsimp only [memLoadFn] at Q ⊢
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, liftCmp, CmpOp.evalBits, lift2]
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hlt' : BitVec.ult n 16#64 = true := hlt
    simpa [memLoadExpected, hlt'] using hQ m
  · have hn16 : 16 ≤ n.toNat := by
      have hf : BitVec.ult n 16#64 = false := hge
      simpa [BitVec.ult] using hf
    have hreg : region po n.toNat =
        (region po 16 ⋆ region (po + 16#64) (n.toNat - 16)) := by
      conv => lhs; rw [show n.toNat = 16 + (n.toNat - 16) by omega,
        region_split (n1 := 16) (by omega)]
    let Rf : Mem 64 → Prop := region (po + 16#64) (n.toNat - 16) ⋆ R
    have hm16 : (region po 16 ⋆ Rf) m := by
      rw [hreg] at hm; exact sep_cast hm (by dsimp only [Rf]; ac_rfl)
    obtain ⟨bsOut, hOutLen, hm_sep⟩ := region_sep_elim hm16
    obtain ⟨xs0, hxs0_len, hxs0_arr⟩ := region_to_array64 2 (by omega) ⟨bsOut, hOutLen, rfl⟩
    have hm_arr0 : (array64 po xs0 ⋆ Rf) m :=
      sep_mono (fun _ hf => by subst hf; exact hxs0_arr) hm_sep
    have hp0 : po + BitVec.ofNat 64 (8 * 0) = po := by simp
    obtain ⟨hok0, hm1⟩ := store_array64 (i := 0) (l1 + 42#64) (by omega) hm_arr0
    rw [hp0] at hok0 hm1
    let m1 := storeMem m i64 po (l1 + 42#64)
    obtain ⟨hok1, hm2⟩ := store_array64 (m := m1) (i := 1) (l2 + 100#64) (by simp [hxs0_len]) hm1
    let m2 := storeMem m1 i64 (po + 8#64) (l2 + 100#64)
    have hlen2 : ((xs0.set 0 (l1 + 42#64)).set 1 (l2 + 100#64)).length = 2 := by simp [hxs0_len]
    have hld0 := loadVal_array64 (i := 0) (by omega) hm2
    rw [hp0] at hld0
    have hld1 := loadVal_array64 (i := 1) (by omega) hm2
    refine ⟨hok0, hok1, _, hld0, _, hld0, _, hld1, ?_⟩
    rcases xs0 with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hxs0_len)
    have hfalse : BitVec.ult n 16#64 = false := hge
    simpa [memLoadExpected, hfalse] using hQ m2

private theorem memLoad_mem : memLoadFn ∈ memLoadMod.fns := by simp [memLoadMod]

private theorem memLoad_spec6At :
    Spec6At memLoadEnv memLoadMod memLoadFn (fun _ _ _ => True)
      (fun bs1 bs2 n rc _ =>
        rc = memLoadExpected (BitVec.ofNat 64 bs1.length) (BitVec.ofNat 64 bs2.length)
          (BitVec.ofNat 64 n)) := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  have hm := fiInitMem_to_regions (bs1 := bs1) (bs2 := bs2) (n := n) (by omega)
  have hpo_nat : (po bs1.length bs2.length).toNat = bs1.length + bs2.length := by
    unfold po; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn_nat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact memLoadMod_ok.ofModule.wp_mem memLoad_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem memLoad_mem),
      ⟨bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2,
        by rw [hpo_nat, hn_nat]; omega,
        by rw [hn_nat]; exact sep_cast hm (by unfold fiPtrOut at hm; ac_rfl),
        fun _ => rfl⟩⟩

#guard
  let mOpt := fiPrepassNoInl memLoadMod
  let fnsFlat := fiPrepassNoInlTFlat memLoadMod
  match hRaw : FastInterp.compile memLoadMod,
        hOpt : FastInterp.compile mOpt,
        hFlat : FastInterp.compileFlat memLoadMod.externs fnsFlat with
  | .ok pRaw, .ok pOpt, .ok pFlat =>
    let vRaw := Verified6.ofSpec memLoadMod_ok rfl memLoad_mem memLoad_spec6At hRaw
    let vOpt := Verified6.ofPrepassNoInlEq rfl memLoadMod_ok rfl memLoad_mem
      memLoad_spec6At hOpt
    let vFlat := Verified6.ofPrepassNoInlFlatEq rfl memLoadMod_ok rfl memLoad_mem
      memLoad_spec6At hFlat
    let optChecks :=
      countLd8 pRaw.code == 3 && countSt8 pRaw.code == 2 &&
      countLd8 pOpt.code == 0 && countSt8 pOpt.code == 2 &&
      pFlat == pOpt
    let cases : List (Nat × Nat × Nat) := [(3, 5, 8), (3, 5, 16), (11, 29, 64), (0, 7, 32)]
    optChecks && cases.all fun (k1, k2, wk) =>
      let b1 := toBA (List.replicate k1 0)
      let b2 := toBA (List.replicate k2 0)
      if h : b1.size + b2.size + wk < USize.size then
        let rRaw := runFastInterpRc vRaw b1 b2 wk trivial h
        let rOpt := runFastInterpRc vOpt b1 b2 wk trivial h
        let rFlat := runFastInterpRc vFlat b1 b2 wk trivial h
        let exp := UInt64.ofBitVec
          (memLoadExpected (BitVec.ofNat 64 k1) (BitVec.ofNat 64 k2) (BitVec.ofNat 64 wk))
        rRaw == exp && rOpt == exp && rFlat == exp
      else false
  | _, _, _ => false

/-! ## 2. `FiPassKind.assumeBits` (`runFiPasses [.assumeBits, .dceP]`) -/

private def assumeBitsFn : Fn :=
  tqbe $assume_bits_entry(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %m =l and %l1, 255
    %r1 =l and %m, 65535
    %b =l and %l2, 1
    %z =b ceql %b, 0
    jnz %z, {
      %r2 =l and %l2, 18446744073709551614
      %s1 =l add %r1, %r2
      ret %s1
    }, {
      %s2 =l add %r1, %l2
      ret %s2
    }
  }

private def assumeBitsMod : Module :=
  ⟨[assumeBitsFn], [], [], []⟩

private def assumeBitsExpected (l1 l2 : BitVec 64) : BitVec 64 :=
  (l1 &&& 255#64) + l2

private def assumeBitsEnv : Env
  | "assume_bits_entry",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun (_, l1, _, l2, _, _, ()) m Q _ => Q (assumeBitsExpected l1 l2, ()) m
  | _, _, _ => fun _ _ _ _ => False

private theorem assumeBitsFn_wf : assumeBitsFn.Wf := by t_wf_reify
private theorem assumeBitsMod_acyclic : assumeBitsMod.checkAcyclic = true := by t_kernel_rfl

private theorem bv64_and_255_65535 (x : BitVec 64) :
    (x &&& 255#64) &&& 65535#64 = x &&& 255#64 := by
  rw [BitVec.and_assoc]
  rfl

private theorem bv64_even_mask (y : BitVec 64) (h : (y &&& 1#64) = 0#64) :
    y &&& 18446744073709551614#64 = y := by
  have hsplit : (y &&& 18446744073709551614#64) ||| (y &&& 1#64) = y := by
    rw [← BitVec.and_or_distrib_left]
    exact BitVec.and_allOnes
  rw [h, BitVec.or_zero] at hsplit
  exact hsplit

private theorem assumeBitsMod_ok : ModuleOk assumeBitsEnv assumeBitsMod := by
  refine Module.moduleOk_of_checkAcyclic assumeBitsMod_acyclic
    (fun f hf => by simp [assumeBitsMod] at hf; subst hf; exact assumeBitsFn_wf) ?_
  intro f hf xs m Q X hc
  simp [assumeBitsMod] at hf; subst hf
  rcases xs with ⟨_, l1, _, l2, _, _, ⟨⟩⟩
  unfold Func.wp assumeBitsFn
  dsimp only [assumeBitsFn, assumeBitsEnv, assumeBitsExpected, i64] at Q hc ⊢
  dsimp only [wp, Op.wp, OpCode.wp, Arg.val, vals, liftCmp, CmpOp.evalBits, lift2, Ty.hasFloat]
  change (decide (l2 &&& 1#64 = 0#64) = true →
      Q (((l1 &&& 255#64) &&& 65535#64) + (l2 &&& 18446744073709551614#64), ()) m) ∧
    (decide (l2 &&& 1#64 = 0#64) = false →
      Q (((l1 &&& 255#64) &&& 65535#64) + l2, ()) m)
  rw [bv64_and_255_65535]
  refine ⟨fun hz => ?_, fun _ => hc⟩
  have hz' : (l2 &&& 1#64) = 0#64 := by simpa using hz
  rw [bv64_even_mask l2 hz']
  exact hc

private theorem assumeBitsFn_mem : assumeBitsFn ∈ assumeBitsMod.fns := by
  simp [assumeBitsMod]

private theorem assumeBits_spec6At :
    Spec6At assumeBitsEnv assumeBitsMod assumeBitsFn (fun _ _ _ => True)
      (fun bs1 bs2 _ rc _ =>
        rc = assumeBitsExpected (BitVec.ofNat 64 bs1.length) (BitVec.ofNat 64 bs2.length)) := by
  refine ⟨⟨rfl, rfl⟩, fun _ _ _ _ _ => ?_⟩
  exact assumeBitsMod_ok.ofModule.wp_mem assumeBitsFn_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem assumeBitsFn_mem), rfl⟩

private def abPasses : List FiPassKind := [.assumeBits, .dceP]

private def abTransFn (f : Fn) : Fn :=
  (⟨f.name, f.as, f.rs, runFiPasses abPasses f.as (reifyFunc f.body)⟩ : TFlatFn).toFn

private theorem abMod_ok : ModuleOk assumeBitsEnv (assumeBitsMod.mapFns abTransFn) :=
  Module.mapFns_ok assumeBitsMod_ok (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun f _ => Func.wf_of_denote (runFiPasses abPasses f.as (reifyFunc f.body)) rfl)
    (fun _ _ _ => (runFiPasses_tflatPass abPasses).fn_callsOk)
    (fun _ => (runFiPasses_tflatPass abPasses).fn_spec)

private theorem ab_spec6At :
    Spec6At assumeBitsEnv (assumeBitsMod.mapFns abTransFn) (abTransFn assumeBitsFn)
      (fun _ _ _ => True)
      (fun bs1 bs2 _ rc _ =>
        rc = assumeBitsExpected (BitVec.ofNat 64 bs1.length) (BitVec.ofNat 64 bs2.length)) :=
  Spec6At.mapFns assumeBitsFn_wf (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => (runFiPasses_tflatPass abPasses).fn_spec) assumeBits_spec6At

#guard
  let mAb := assumeBitsMod.mapFns abTransFn
  let tfRaw := reifyFunc assumeBitsFn.body
  let tfAb := runFiPasses abPasses assumeBitsFn.as tfRaw
  match hRaw : FastInterp.compile assumeBitsMod, hAb : FastInterp.compile mAb with
  | .ok pRaw, .ok pAb =>
    let vRaw := Verified6.ofSpec assumeBitsMod_ok rfl assumeBitsFn_mem assumeBits_spec6At hRaw
    let vAb := Verified6.ofSpec abMod_ok rfl (List.mem_map_of_mem assumeBitsFn_mem) ab_spec6At hAb
    -- IR-level `assumeBits` drops 4 -> 2 `.and` ops (`& 65535` via known-zero mask and
    -- `& ~1` via branch-implied `BitFact`); RB64 `OptPasses` already folds `& 65535` and
    -- fuses `& 1; ceql 0; jnz` into `.jntst` in `pRaw` (`2 -> 1` `.andI` in compiled bytecode).
    let optChecks := countTFlatAnd tfRaw == 4 && countTFlatAnd tfAb == 2 &&
      countAndI pRaw.code == 2 && countAndI pAb.code == 1
    let pairs : List (Nat × Nat) := [(0, 0), (300, 14), (300, 15), (511, 42), (511, 43)]
    optChecks && pairs.all fun (k1, k2) =>
      let b1 := toBA (List.replicate k1 0)
      let b2 := toBA (List.replicate k2 0)
      if h : b1.size + b2.size + 0 < USize.size then
        let rRaw := runFastInterpRc vRaw b1 b2 0 trivial h
        let rAb := runFastInterpRc vAb b1 b2 0 trivial h
        let exp := UInt64.ofBitVec
          (assumeBitsExpected (BitVec.ofNat 64 k1) (BitVec.ofNat 64 k2))
        rRaw == exp && rAb == exp
      else false
  | _, _ => false

/-! ## 3. Single-Line Axiom Audit (`<= std3`) -/

#assert_std3 LeanQbe.T.FastInterp.fiOptFlat_eq
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFlat_eq
#assert_std3 LeanQbe.T.FastInterp.stripPrefetchFlat_tflatPass
#assert_std3 LeanQbe.T.FastInterp.FiPassKind.apply_tflatPass
#assert_std3 LeanQbe.T.FastInterp.runFiPasses_tflatPass
#assert_std3 LeanQbe.T.FastInterp.fiOptFlat_tflatPass
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFlat_tflatPass
#assert_std3 LeanQbe.T.FastInterp.fiOptFlat_wfCheck
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFlat_wfCheck
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFnTFlat_wfCheck
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFn_wf
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFn_callsOk
#assert_std3 LeanQbe.T.FastInterp.fiPrepassFn_spec
#assert_std3 LeanQbe.T.FastInterp.fiPrepassNoInlTFlat_wfCheck
#assert_std3 LeanQbe.T.FastInterp.fiPrepassTFlat_wfCheck
#assert_std3 LeanQbe.T.FastInterp.compileFlat_fiPrepassNoInlTFlat
#assert_std3 LeanQbe.T.FastInterp.compileFlat_fiPrepassTFlat
#assert_std3 LeanQbe.T.FastInterp.fiPrepassNoInl_ok
#assert_std3 LeanQbe.T.FastInterp.fiPrepass_ok
#assert_std3 LeanQbe.T.FastInterp.Spec6At.fiPrepassNoInl
#assert_std3 LeanQbe.T.FastInterp.Spec6At.fiPrepass

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInl, ``LeanQbe.T.FastInterp.Verified6.ofPrepassEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepass,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlatEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassNoInlFlat,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassFlatEq,
  ``LeanQbe.T.FastInterp.Verified6.ofPrepassFlat,
  ``LeanQbe.T.Examples.FastInterp.bignumFiOpt_verified6_of_plan]
end LeanQbeTest.T.FastInterpIrPrepassMemLoadTest
