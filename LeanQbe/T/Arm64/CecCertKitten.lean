/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecCert
public import LeanQbe.T.Examples.Cec.KittenPlanBridge
import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.Logic.MemLemmas

/-!
# AAPCS64 Arm64 Tier-1 Kitten Non-Vacuity Certificate (`Arm64.CecCertKitten`)

Lifts `Cec.KittenPlanBridge.cec_check_bytes_nv_kitten_run_of_plan_cert` onto
`Cec.Build.Arm64.Linked.cecCert.host` using `armInitState` / `armInitMem` with a `1 MiB`
(`1,048,576`-byte) payload window (`armInit1M`), proving `cec_arm64_nv_kitten_run`
(`X0 = 20#64`, `MiterEquiv`, and post-state `nvKittenEvidence` inside the returned machine heap).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.CecCertKitten

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.CecCert LeanQbe.T.BenchmarkCertKit Kraken
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.KittenPlanBridge
open LeanQbe.T.Examples.Cec.Build.Arm64

private theorem armInitMem_entry_1M (n : Nat) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 1048576) :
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

private noncomputable def armInit1M : TargetInit armTarget 2048 1048576 where
  sp0 := armInit.sp0
  ra0 := armInit.ra0
  ret0 := armInit.ret0
  arg0 := armInit.arg0
  initState := armInit.initState
  get_sp := armInit.get_sp
  argsIn := armInit.argsIn
  raReg := armInit.raReg
  spEntry := armInit.spEntry
  mem_entry n bs {_} _ hn hbs := armInitMem_entry_1M n bs hn hbs
  retsIn_singleton := armInit.retsIn_singleton
  argsIn_singleton := armInit.argsIn_singleton

@[reducible] private noncomputable def arm64BenchAbi1M : BenchAbi where
  T := arm64BenchAbi.T
  L := arm64BenchAbi.L
  lt := arm64BenchAbi.lt
  hcl := arm64BenchAbi.hcl
  maxStack := 2048
  maxMem := 1048576
  init := armInit1M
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

/-- Closed concrete-host AAPCS64 Arm64 Tier-1 Kitten non-vacuity run on `Linked.cecCert.host` for
`nvKProbBs` (`2`-PI / `2`-gate equivalent miter, `520 KiB` workspace, empty hints), returning
`X0 = 20#64` with `MiterEquiv` and post-state `nvKittenEvidence m'`. -/
public theorem cec_arm64_nv_kitten_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, nvKittenEvidence m' ∧
          (st.data.dmem =⋆
            Eq m' ⋆
            region (0x1000#64 - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes") ⋆
            emp))
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes") nvKSlabBytes args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_kitten_run_of_plan_cert arm64BenchAbi1M Linked.cecCert cec_arm64_legalSigAll
    cec_arm64_bound_le_2048 (by rw [nvKSlabBytes_length]; decide)

end LeanQbe.T.Arm64.CecCertKitten
