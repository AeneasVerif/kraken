/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Bitblast.DetReloc.Cfg
import LeanQbe.T.Examples.Bitblast.DetReloc.Check
import LeanQbe.T.Examples.Bitblast.DetReloc.CoreEnv
import LeanQbe.T.Examples.Bitblast.DetReloc.Placement
import LeanQbe.T.Examples.Bitblast.DetReloc.HdrReloc
import LeanQbe.T.Examples.Bitblast.DetReloc.PhaseReloc
import LeanQbe.T.Examples.Bitblast.DetReloc.BoundaryReloc
import LeanQbe.T.Examples.Bitblast.DetReloc.Exec
import LeanQbe.T.Examples.Bitblast.DetReloc.PreOverlay
import LeanQbe.T.FlatLemmas

/-!
# Bitblast `DetReloc` & Pre-Overlay Determinism Test Suite (`BitblastDetRelocTest`)

Smoke-checks all Bitblast PR-3b `DetReloc` deliverables:
1. `Cfg` / `Check`: `bvPreMarkCfg` (`54` fns) & `bvPostMarkCfg` (`7` helpers) `t_kernel_rfl`
   certificates (`CalleeRelocChecked`, `FnRelocLockstep`, `bbCoreModule_opsDet`).
2. `HdrReloc` / `PhaseReloc` / `BoundaryReloc`: `memRel_upgrade_marksPtr`,
   `bv_init_workspace_carve_reloc`, and `reloc` / `CalleeBoundaryReloc` proofs for
   `bv_eval_program`, `bv_coi_mark`, and `bv_dimacs_write`.
3. `PreOverlay`: `bv_solve_bytes_reloc_of_overlay`, `bv_solve_bytes_detOutcome_of_overlay`, and a
   concrete supermodule instantiation `bvStubMod` satisfying `BvKissatOverlayHyp`.
4. `#guard_msgs in #print axioms` strict `<= std3` verification.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BitblastDetRelocTest

open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.DetReloc

/-! ## 1. Certificate & Config Sanity Checks -/

example : bvPreMarkCfg.fieldRangesScalar = true := rfl
example : bvPostMarkCfg.fieldRangesScalar = true := rfl
example : bvPreMarkTbl.length = 54 := rfl
example : bvPostMarkTbl.length = 8 := rfl
example : bbCoreModule.fns.length = 63 := rfl

/-- Exported `Check`, `HdrReloc`, `PhaseReloc`, and `BoundaryReloc` certificate types match. -/
theorem bv_detreloc_exports_smoke :
    CalleeRelocChecked bvPreMarkCfg bvPreMarkTbl.lookup bbCoreModule ∧
    CalleeRelocChecked bvPostMarkCfg bbPostMarkHelperTbl.lookup bbCoreModule ∧
    bbCoreModule.opsDet = true :=
  ⟨bbPreMark_calleeRelocChecked, bbPostMark_calleeRelocChecked, bbCoreModule_opsDet⟩

example := @memRel_upgrade_marksPtr
example := @bv_init_workspace_carve_reloc
example := @bv_eval_program_reloc
example := @bv_eval_program_calleeBoundary
example := @bv_coi_mark_reloc
example := @bv_coi_mark_calleeBoundary
example := @bv_dimacs_write_reloc
example := @bv_dimacs_write_calleeBoundary
example := @bbPreMark_fnRelocLockstep
example := @bbPostMark_fnRelocLockstep

/-! ## 2. Concrete Supermodule Instantiation of `BvKissatOverlayHyp` -/

/-- Stub `kissat_solve_bytes` cleanly returning `0#64` without mutating memory, verifying that
`BvKissatOverlayHyp` is non-vacuously satisfiable by an executable supermodule `bvStubMod`. -/
def kissatStubFn : Fn :=
  ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
    fun _ _ _ => .ret (.imm 0#64, ())⟩

def bvStubMod : Module :=
  { bbCoreModule with fns := bbCoreModule.fns ++ [bvSolveBytesFn, kissatStubFn] }

theorem bvStubMod_namesNodup : bvStubMod.namesNodup := by
  show (bvStubMod.fns.map Fn.name).Nodup
  have h : bbCoreModule.fns = Validate.fns ++ Aig.fns ++ Tseitin.fns ++ OpsCore.fns ++
      OpsShiftMul.fns ++ OpsDivCpop.fns ++ (Driver.fns.take 5 ++ [Driver.fns[5]]) := by
    change bitblastFns.dropLast = _
    unfold bitblastFns
    rw [List.dropLast_append_of_ne_nil (by simp [Driver.fns, Driver.driver_fns])]
    rfl
  dsimp only [bvStubMod]
  rw [h, bvSolveBytesFn_eq]
  decide

theorem bvStubMod_overlay {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop} :
    BvKissatOverlayHyp bvStubMod progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit
      fuel R₁ R₂ := by
  intro d₁ d₂ dlen kcap dbs kw₁ kw₂ mk₁ mk₂ _ _ _ _ _ _ hkl₁ hkl₂ _ hm₁ hm₂
  have hlk : lookupFn bvStubMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] =
      some kissatStubFn.body :=
    lookupFn_of_mem bvStubMod_namesNodup (fn := kissatStubFn) (by simp [bvStubMod])
  refine ⟨1, 1, 0#64, kw₁, kw₂, mk₁, mk₂, ?_, ?_, ?_, hkl₁, hkl₂, hm₁, hm₂,
    fun _ => ⟨rfl, rfl, rfl⟩, fun h10 => by cases h10⟩
  · simp [bvStubMod, Fn.sig, kissatStubFn]
  · dsimp only [interpModule]; rw [hlk]; rfl
  · dsimp only [interpModule]; rw [hlk]; rfl

/-- Concrete `bv_solve_bytes_detOutcome_of_overlay` instantiation on `bvStubMod`. -/
theorem bvStubMod_detOutcome_reloc
    {progPtr₁ progPtr₂ workPtr₁ workPtr₂ fuel : BitVec 64}
    {progBytes workInit : List UInt8} {R₁ R₂ : Mem 64 → Prop} {m₁ m₂ : Mem 64}
    (hp_ne₁ : progPtr₁ ≠ 0#64) (hp_ne₂ : progPtr₂ ≠ 0#64)
    (hw_ne₁ : workPtr₁ ≠ 0#64) (hw_ne₂ : workPtr₂ ≠ 0#64)
    (halign₁ : 64 ∣ workPtr₁.toNat) (halign₂ : 64 ∣ workPtr₂.toNat)
    (h128 : 128 ≤ workInit.length)
    (hp_fit₁ : progPtr₁.toNat + progBytes.length + relocSlack < 2 ^ 64)
    (hp_fit₂ : progPtr₂.toNat + progBytes.length + relocSlack < 2 ^ 64)
    (hw_fit₁ : workPtr₁.toNat + workInit.length + relocSlack < 2 ^ 64)
    (hw_fit₂ : workPtr₂.toNat + workInit.length + relocSlack < 2 ^ 64)
    (htot56 : progBytes.length + workInit.length < 2 ^ 56)
    (hm₁ : (bytes progPtr₁ progBytes ⋆ bytes workPtr₁ workInit ⋆ R₁) m₁)
    (hm₂ : (bytes progPtr₂ progBytes ⋆ bytes workPtr₂ workInit ⋆ R₂) m₂) :
    let args₁ : Tup Val [i64, i64, i64, i64, i64] :=
      ⟨progPtr₁, BitVec.ofNat 64 progBytes.length, workPtr₁, BitVec.ofNat 64 workInit.length,
        fuel, ()⟩
    let args₂ : Tup Val [i64, i64, i64, i64, i64] :=
      ⟨progPtr₂, BitVec.ofNat 64 progBytes.length, workPtr₂, BitVec.ofNat 64 workInit.length,
        fuel, ()⟩
    (detOutcome bvStubMod ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₁ m₁).1 =
      (detOutcome bvStubMod ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₂ m₂).1 ∧
    BvRelocPost progPtr₁ progPtr₂ workPtr₁ workPtr₂ progBytes workInit fuel R₁ R₂
      (detOutcome bvStubMod ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₁ m₁).1.1
      (detOutcome bvStubMod ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₁ m₁).2
      (detOutcome bvStubMod ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Driver.bv_solve_bytes_body⟩ args₂ m₂).2 :=
  bv_solve_bytes_detOutcome_of_overlay bvStubMod_namesNodup
    (fun _ h => by simp [bvStubMod, h]) (by simp [bvStubMod])
    hp_ne₁ hp_ne₂ hw_ne₁ hw_ne₂ halign₁ halign₂ h128
    hp_fit₁ hp_fit₂ hw_fit₁ hw_fit₂ htot56 hm₁ hm₂ bvStubMod_overlay

/-! ## 3. Strict Axiom Audit (`<= std3`: `propext`, `Classical.choice`, `Quot.sound`) -/

end LeanQbeTest.T.BitblastDetRelocTest

namespace BvDetAx

open LeanQbe.T.Examples.Bitblast.DetReloc
open LeanQbeTest.T.BitblastDetRelocTest

public theorem pre : True := (fun _ => trivial) bbPreMark_calleeRelocChecked
public theorem post : True := (fun _ => trivial) bbPostMark_calleeRelocChecked
public theorem init : True := (fun _ => trivial) @bv_init_workspace_carve_reloc
public theorem eval : True := (fun _ => trivial) @bv_eval_program_calleeBoundary
public theorem coi : True := (fun _ => trivial) @bv_coi_mark_calleeBoundary
public theorem dimacs : True := (fun _ => trivial) @bv_dimacs_write_calleeBoundary
public theorem solve : True := (fun _ => trivial) @bv_solve_bytes_reloc_of_overlay
public theorem outcome : True := (fun _ => trivial) @bv_solve_bytes_detOutcome_of_overlay
public theorem stub : True := (fun _ => trivial) @bvStubMod_detOutcome_reloc

/-- info: 'BvDetAx.pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pre

/-- info: 'BvDetAx.post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms post

/-- info: 'BvDetAx.init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms init

/-- info: 'BvDetAx.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eval

/-- info: 'BvDetAx.coi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coi

/-- info: 'BvDetAx.dimacs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dimacs

/-- info: 'BvDetAx.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solve

/-- info: 'BvDetAx.outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outcome

/-- info: 'BvDetAx.stub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stub

end BvDetAx
