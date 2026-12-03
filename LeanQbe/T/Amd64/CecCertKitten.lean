/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecCert
public import LeanQbe.T.Examples.Cec.KittenPlanBridge
import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.Logic.MemLemmas

/-!
# SysV x64 Tier-1 Kitten Non-Vacuity Certificate (`Amd64.CecCertKitten`)

Lifts `Cec.KittenPlanBridge.cec_check_bytes_nv_kitten_run_of_plan_cert` onto
`Cec.Build.Amd64.Linked.cecCert.host` using `x64InitState` / `x64InitMem` with a `1 MiB`
(`1,048,576`-byte) payload window (`x64Init1M`), proving `cec_x64_nv_kitten_run` (`%rax = 20#64`,
`MiterEquiv`, and post-state `nvKittenEvidence` inside the returned machine heap).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.CecCertKitten

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.CecCert LeanQbe.T.BenchmarkCertKit Kraken
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.KittenPlanBridge
open LeanQbe.T.Examples.Cec.Build.Amd64

private theorem x64InitMem_entry_1M (n : Nat) (ra : Int64) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 1048576) :
    x64InitMem n ra bs =⋆
      Eq (bs.At 0x1000#64) ⋆ x64Target.Entry 0x0ff8#64 ra n ⋆ Std.ExtHashMap.emp := by
  let raBytes : List UInt8 := Int.toBytes 8 ra.toBitVec.toInt
  have hra : raBytes.length = 8 := Int.toBytes_length 8 _
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have hsp : (0x0ff8#64 - BitVec.ofNat 64 n) + BitVec.ofNat 64 n = 0x0ff8#64 :=
    BitVec.sub_add_cancel _ _
  have h1000 : (0x0ff8#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x1000#64 := by decide
  have hlen1 : (stackZeros n).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hra]
    exact Nat.le_trans (Nat.add_le_add hn (Nat.add_le_add_left hbs 8)) (by decide)
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hra]
    exact Nat.le_trans (Nat.add_le_add_left hbs 8) (by decide)
  have h1 : Eq ((stackZeros n ++ (raBytes ++ bs)).At (0x0ff8#64 - BitVec.ofNat 64 n)) =
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
        Eq ((raBytes ++ bs).At 0x0ff8#64)) := by
    have e := Mem.At_append_sep (stackZeros n) (raBytes ++ bs) (0x0ff8#64 - BitVec.ofNat 64 n) hlen1
    rwa [hzs, hsp] at e
  have h2 : Eq ((raBytes ++ bs).At 0x0ff8#64) =
      (Eq (raBytes.At 0x0ff8#64) ⋆ Eq (bs.At 0x1000#64)) := by
    have e := Mem.At_append_sep raBytes bs 0x0ff8#64 hlen2
    rwa [hra, h1000] at e
  have hmem : (Eq (bs.At 0x1000#64) ⋆
      (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆ Eq (raBytes.At 0x0ff8#64)) ⋆
      Std.ExtHashMap.emp) (x64InitMem n ra bs) := by
    rw [Std.ExtHashMap.sep_emp]
    refine sep_cast (show Eq (x64InitMem n ra bs) (x64InitMem n ra bs) from rfl) ?_
    change Eq ((stackZeros n ++ raBytes ++ bs).At (0x0ff8#64 - BitVec.ofNat 64 n)) = _
    rw [List.append_assoc, h1, h2]
    ac_rfl
  have hsub : ∀ m, (Eq ((stackZeros n).At (0x0ff8#64 - BitVec.ofNat 64 n)) ⋆
      Eq (raBytes.At 0x0ff8#64)) m → x64Target.Entry 0x0ff8#64 ra n m := by
    intro m hm
    dsimp only [Target.Entry, x64Target, x64FrameTarget, x64FramePreds]
    exact sep_mono (fun _ hm' => ⟨stackZeros n, hzs, hm'.symm⟩) hm
  exact sep_mono_mid hsub hmem

private noncomputable def x64Init1M : TargetInit x64Target 2048 1048576 where
  sp0 := x64Init.sp0
  ra0 := x64Init.ra0
  ret0 := x64Init.ret0
  arg0 := x64Init.arg0
  initState := x64Init.initState
  get_sp := x64Init.get_sp
  argsIn := x64Init.argsIn
  raReg := x64Init.raReg
  spEntry := x64Init.spEntry
  mem_entry n bs {_} _ hn hbs := x64InitMem_entry_1M n 0x1234 bs hn hbs
  retsIn_singleton := x64Init.retsIn_singleton
  argsIn_singleton := x64Init.argsIn_singleton

@[reducible] private noncomputable def x64BenchAbi1M : BenchAbi where
  T := x64BenchAbi.T
  L := x64BenchAbi.L
  lt := x64BenchAbi.lt
  hcl := x64BenchAbi.hcl
  maxStack := 2048
  maxMem := 1048576
  init := x64Init1M
  legalSig_i64 := x64BenchAbi.legalSig_i64
  assignArgs_i64 := x64BenchAbi.assignArgs_i64
  argAt := x64BenchAbi.argAt
  stackPre := x64BenchAbi.stackPre
  exitSpOk := x64BenchAbi.exitSpOk
  entryFrame := x64BenchAbi.entryFrame
  exitFrame := x64BenchAbi.exitFrame
  initExitFrame := x64BenchAbi.initExitFrame
  calleeSavedOk := x64BenchAbi.calleeSavedOk
  spRestored := x64BenchAbi.spRestored
  retGpr := x64BenchAbi.retGpr
  argsIn_1 := x64BenchAbi.argsIn_1
  argsIn_2 := x64BenchAbi.argsIn_2
  argsIn_3 := x64BenchAbi.argsIn_3
  argsIn_5 := x64BenchAbi.argsIn_5
  argsIn_6 := x64BenchAbi.argsIn_6
  raReg_spEntry_of_stackPre := x64BenchAbi.raReg_spEntry_of_stackPre
  entry_of_entryFrame := x64BenchAbi.entry_of_entryFrame
  exitFrame_of_exit := x64BenchAbi.exitFrame_of_exit
  initExitFrame_of_exit := x64BenchAbi.initExitFrame_of_exit
  calleeSavedOk_of_restored := x64BenchAbi.calleeSavedOk_of_restored
  spRestored_of_restored := x64BenchAbi.spRestored_of_restored
  retGpr_eq_of_retsIn := x64BenchAbi.retGpr_eq_of_retsIn
  arg0_eq_of_argsIn := x64BenchAbi.arg0_eq_of_argsIn
  exitSpOk_of_spEntry := x64BenchAbi.exitSpOk_of_spEntry

/-- Closed concrete-host SysV x64 Tier-1 Kitten non-vacuity run on `Linked.cecCert.host` for
`nvKProbBs` (`2`-PI / `2`-gate equivalent miter, `520 KiB` workspace, empty hints), returning
`%rax = 20#64` with `MiterEquiv` and post-state `nvKittenEvidence m'`. -/
public theorem cec_x64_nv_kitten_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, nvKittenEvidence m' ∧
          (st.data.dmem =⋆
            Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆
            emp))
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvKSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_kitten_run_of_plan_cert x64BenchAbi1M Linked.cecCert cec_x64_legalSigAll
    cec_x64_bound_le_2048 (by rw [nvKSlabBytes_length]; decide)

end LeanQbe.T.Amd64.CecCertKitten
