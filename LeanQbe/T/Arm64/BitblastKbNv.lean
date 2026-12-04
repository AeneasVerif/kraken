/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Logic.MemLemmas

/-!
# AAPCS64 Arm64 Kissat-Invoking `kbCert` Non-Vacuity Witness (`Arm64.BitblastKbNv`)

Lifts `Bitblast.Proofs.FullNvKb.bv_solve_bytes_nv_absorp_run_of_plan_cert` onto
`Bitblast.Build.Arm64.KLinked.kbCert.host` using `armInitState` / `armInitMem` with a `16 KiB`
(`16,384`-byte) payload window (`armInit16K`), proving `kb_arm64_nv_absorp_run` (`X0 = 20#64` and
`∀ prog, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat`) for `bv1Absorp` (`8,192` B work,
invoking `kissat_solve_bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.BitblastKbNv

open Std.Tactic.BVDecide Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.BitblastPlanFidelity
open LeanQbe.T.BenchmarkCertKit Kraken
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Kissat.Proofs.Full

private theorem armInitMem_entry_16K (n : Nat) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 16384) :
    armInitMem n bs =⋆
      Eq (bs.At 0x1000#64) ⋆ armTarget.Entry 0x1000#64 0x1234 n ⋆ Std.ExtHashMap.emp := by
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have h1 := Mem.At_append_sep (stackZeros n) bs (0x1000#64 - BitVec.ofNat 64 n)
    (by rw [hzs]; exact Nat.le_trans (Nat.add_le_add hn hbs) (by decide))
  have e1 : 0x1000#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 (stackZeros n).length = 0x1000#64 := by
    rw [hzs, BitVec.sub_add_cancel]
  rw [e1] at h1
  have h0 : (Eq (bs.At 0x1000#64) ⋆
      Eq ((stackZeros n).At (0x1000#64 - BitVec.ofNat 64 n)) ⋆
      Std.ExtHashMap.emp) (armInitMem n bs) := by
    rw [Std.ExtHashMap.sep_emp]
    refine sep_cast (show Eq (armInitMem n bs) (armInitMem n bs) from rfl) ?_
    change Eq ((stackZeros n ++ bs).At (0x1000#64 - BitVec.ofNat 64 n)) = _
    rw [h1, Std.ExtHashMap.sep_comm]
  have hsub : ∀ m, Eq ((stackZeros n).At (0x1000#64 - BitVec.ofNat 64 n)) m →
      armTarget.Entry 0x1000#64 0x1234 n m := by
    intro m hm
    dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds]
    simp only [region_zero, Std.ExtHashMap.sep_emp]
    exact ⟨stackZeros n, hzs, hm.symm⟩
  exact sep_mono_mid hsub h0

private noncomputable def armInit16K : TargetInit armTarget 2048 16384 where
  sp0 := armInit.sp0
  ra0 := armInit.ra0
  ret0 := armInit.ret0
  arg0 := armInit.arg0
  initState := armInit.initState
  get_sp := armInit.get_sp
  argsIn := armInit.argsIn
  raReg := armInit.raReg
  spEntry := armInit.spEntry
  mem_entry n bs {_} _ hn hbs := armInitMem_entry_16K n bs hn hbs
  retsIn_singleton := armInit.retsIn_singleton
  argsIn_singleton := armInit.argsIn_singleton

@[reducible] private noncomputable def arm64BenchAbi16K : BenchAbi where
  T := arm64BenchAbi.T
  L := arm64BenchAbi.L
  lt := arm64BenchAbi.lt
  hcl := arm64BenchAbi.hcl
  maxStack := 2048
  maxMem := 16384
  init := armInit16K
  legalSig_i64 := arm64BenchAbi.legalSig_i64
  assignArgs_i64 := arm64BenchAbi.assignArgs_i64
  argAt := arm64BenchAbi.argAt
  stackPre := arm64BenchAbi.stackPre
  exitSpOk := arm64BenchAbi.exitSpOk
  entryFrame := arm64BenchAbi.entryFrame
  exitFrame := arm64BenchAbi.exitFrame
  initExitFrame := arm64BenchAbi.initExitFrame
  calleeSavedOk := arm64BenchAbi.calleeSavedOk
  spRestored := arm64BenchAbi.spRestored
  retGpr := arm64BenchAbi.retGpr
  argsIn_1 := arm64BenchAbi.argsIn_1
  argsIn_2 := arm64BenchAbi.argsIn_2
  argsIn_3 := arm64BenchAbi.argsIn_3
  argsIn_5 := arm64BenchAbi.argsIn_5
  argsIn_6 := arm64BenchAbi.argsIn_6
  raReg_spEntry_of_stackPre := arm64BenchAbi.raReg_spEntry_of_stackPre
  entry_of_entryFrame := arm64BenchAbi.entry_of_entryFrame
  exitFrame_of_exit := arm64BenchAbi.exitFrame_of_exit
  initExitFrame_of_exit := arm64BenchAbi.initExitFrame_of_exit
  calleeSavedOk_of_restored := arm64BenchAbi.calleeSavedOk_of_restored
  spRestored_of_restored := arm64BenchAbi.spRestored_of_restored
  retGpr_eq_of_retsIn := arm64BenchAbi.retGpr_eq_of_retsIn
  arg0_eq_of_argsIn := arm64BenchAbi.arg0_eq_of_argsIn
  exitSpOk_of_spEntry := arm64BenchAbi.exitSpOk_of_spEntry

/-- Closed concrete-host AAPCS64 Arm64 Kissat-invoking UNSAT non-vacuity witness on
`KLinked.kbCert.host` for `nvAbsorpBytes` (`bv1Absorp` `¬((x &&& y) ||| x = x)`, `w = 1`,
`8,192` B workspace, `fuel = 1024`). -/
public theorem kb_arm64_nv_absorp_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    Eventually (armTarget.mach.step KLinked.kbCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState
        (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
        (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  bv_solve_bytes_nv_absorp_run_of_plan_cert arm64BenchAbi16K kissatUnsatPkg rfl rfl KLinked.kbCert
    kb_arm64_legalSigAll kb_arm64_bound_le (by rw [nvAbsorpSlabBytes_length]; decide)

end LeanQbe.T.Arm64.BitblastKbNv
