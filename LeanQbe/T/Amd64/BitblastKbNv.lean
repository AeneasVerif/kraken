/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BitblastPlanFidelity
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.Examples.Kissat.Proofs.Full
import LeanQbe.T.Logic.MemLemmas

/-!
# SysV x64 Kissat-Invoking `kbCert` Non-Vacuity Witness (`Amd64.BitblastKbNv`)

Lifts `Bitblast.Proofs.FullNvKb.bv_solve_bytes_nv_absorp_run_of_plan_cert` onto
`Bitblast.Build.Amd64.KLinked.kbCert.host` using `x64InitState` / `x64InitMem` with a `16 KiB`
(`16,384`-byte) payload window (`x64Init16K`), proving `kb_x64_nv_absorp_run` (`%rax = 20#64` and
`∀ prog, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat`) for `bv1Absorp` (`8,192` B work,
invoking `kissat_solve_bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.BitblastKbNv

open Std.Tactic.BVDecide Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.BitblastPlanFidelity
open LeanQbe.T.BenchmarkCertKit Kraken
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Kissat.Proofs.Full

private theorem x64InitMem_entry_16K (n : Nat) (ra : Int64) (bs : List UInt8)
    (hn : n ≤ 2048) (hbs : bs.length ≤ 16384) :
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

private noncomputable def x64Init16K : TargetInit x64Target 2048 16384 where
  sp0 := x64Init.sp0
  ra0 := x64Init.ra0
  ret0 := x64Init.ret0
  arg0 := x64Init.arg0
  initState := x64Init.initState
  get_sp := x64Init.get_sp
  argsIn := x64Init.argsIn
  raReg := x64Init.raReg
  spEntry := x64Init.spEntry
  mem_entry n bs {_} _ hn hbs := x64InitMem_entry_16K n 0x1234 bs hn hbs
  retsIn_singleton := x64Init.retsIn_singleton
  argsIn_singleton := x64Init.argsIn_singleton

@[reducible] private noncomputable def x64BenchAbi16K : BenchAbi where
  T := x64BenchAbi.T
  L := x64BenchAbi.L
  lt := x64BenchAbi.lt
  hcl := x64BenchAbi.hcl
  maxStack := 2048
  maxMem := 16384
  init := x64Init16K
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

/-- Closed concrete-host SysV x64 Kissat-invoking UNSAT non-vacuity witness on
`KLinked.kbCert.host` for `nvAbsorpBytes` (`bv1Absorp` `¬((x &&& y) ||| x = x)`, `w = 1`,
`8,192` B workspace, `fuel = 1024`). -/
public theorem kb_x64_nv_absorp_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    Eventually (x64Target.mach.step KLinked.kbCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (x64Target.mach.mkState
        (x64Init.initState (KLinked.kbCert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
        (x64Target.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  bv_solve_bytes_nv_absorp_run_of_plan_cert x64BenchAbi16K kissatUnsatPkg rfl rfl KLinked.kbCert
    kb_x64_legalSigAll kb_x64_bound_le (by rw [nvAbsorpSlabBytes_length]; decide)

end LeanQbe.T.Amd64.BitblastKbNv
