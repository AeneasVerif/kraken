/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.Logic.MemLemmas

/-!
# Parameterized x86-64 Stack / Memory Init Windows (`Amd64.Examples.BenchWindow`)

Generalizes `x64InitMem_entry` (`2048 B` stack / `8192 B` mem) to arbitrary window sizes
`(maxStack, maxMem)` satisfying `maxStack + 8 + maxMem ≤ 2 ^ 64` while keeping `sp0`, `ra0`,
`ret0`, `arg0`, and `initState` definitionally equal to `x64Init`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.BenchWindow

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Amd64

public section

/-- Generalized `x64InitMem_entry` requiring only `n + 8 + bs.length ≤ 2 ^ 64`. -/
theorem x64InitMem_entry_of_add_le {n : Nat} {ra : Int64} {bs : List UInt8}
    (hfit : n + 8 + bs.length ≤ 2 ^ 64) :
    (Eq (bs.At 4096#64) ⋆ x64Target.Entry 4088#64 ra n ⋆ emp) (x64InitMem n ra bs) := by
  let raBytes := Int.toBytes 8 ra.toBitVec.toInt
  have hra : raBytes.length = 8 := Int.toBytes_length 8 ra.toBitVec.toInt
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have hsp : (4088#64 - BitVec.ofNat 64 n) + BitVec.ofNat 64 n = 4088#64 :=
    BitVec.sub_add_cancel _ _
  have h1000 : (4088#64 : BitVec 64) + BitVec.ofNat 64 8 = 4096#64 := by decide
  have hlen1 : (stackZeros n).length + (raBytes ++ bs).length ≤ 2 ^ 64 := by
    rw [hzs, List.length_append, hra]; omega
  have hlen2 : raBytes.length + bs.length ≤ 2 ^ 64 := by
    rw [hra]; omega
  have h1 := Mem.At_append_sep (stackZeros n) (raBytes ++ bs) (4088#64 - BitVec.ofNat 64 n) hlen1
  rw [hzs, hsp] at h1
  have h2 := Mem.At_append_sep raBytes bs 4088#64 hlen2
  rw [hra, h1000] at h2
  have hmem :
      (Eq (bs.At 4096#64) ⋆
        (Eq ((stackZeros n).At (4088#64 - BitVec.ofNat 64 n)) ⋆ Eq (raBytes.At 4088#64)) ⋆ emp)
        (x64InitMem n ra bs) := by
    rw [sep_emp]
    refine sep_cast (show Eq (x64InitMem n ra bs) (x64InitMem n ra bs) from rfl) ?_
    change Eq (((stackZeros n ++ raBytes) ++ bs).At (4088#64 - BitVec.ofNat 64 n)) = _
    rw [List.append_assoc, h1, h2]
    ac_rfl
  exact sep_mono_mid
    (fun _ hm => sep_mono (fun _ hm' => ⟨stackZeros n, hzs, hm'.symm⟩) hm) hmem

/-- `TargetInit x64Target maxStack maxMem` reusing `x64Init` for any `(maxStack, maxMem)` fit. -/
@[expose] def x64InitWindow (maxStack maxMem : Nat)
    (hfit : maxStack + 8 + maxMem ≤ 2 ^ 64 := by omega) :
    TargetInit x64Target maxStack maxMem :=
  TargetInit.withWindow x64Init maxStack maxMem
    (fun _ _ _ _ hn hbs => x64InitMem_entry_of_add_le (by omega))

/-- `BenchAbi` on `x64Target` for any `(maxStack, maxMem)` with `2048 ≤ maxStack`,
`8192 ≤ maxMem`. -/
@[expose] def x64BenchAbiWindow (maxStack maxMem : Nat)
    (hS : 2048 ≤ maxStack := by omega) (hM : 8192 ≤ maxMem := by omega)
    (hfit : maxStack + 8 + maxMem ≤ 2 ^ 64 := by omega) :
    BenchAbi :=
  BenchAbi.withWindow x64BenchAbi maxStack maxMem hS hM
    (fun _ _ _ _ hn hbs => x64InitMem_entry_of_add_le (by omega))

/-- Default `x64ArchTarget` (`2048 B` stack, `8192 B` mem). -/
@[expose] def x64ArchTarget : ArchClaimTarget := ⟨x64BenchAbi, inferInstance⟩

/-- `ArchClaimTarget` on `x64Target` for a `(maxStack, maxMem)` window. -/
@[expose] def x64ArchTargetWindow (maxStack maxMem : Nat)
    (hS : 2048 ≤ maxStack := by omega) (hM : 8192 ≤ maxMem := by omega)
    (hfit : maxStack + 8 + maxMem ≤ 2 ^ 64 := by omega) :
    ArchClaimTarget :=
  ArchClaimTarget.withWindow x64ArchTarget maxStack maxMem hS hM
    (fun _ _ _ _ hn hbs => x64InitMem_entry_of_add_le (by omega))

/-- `x64Init` extended to `2048 B` stack / `16384 B` mem (`BitblastKbNv*`). -/
@[expose] def x64Init16K : TargetInit x64Target 2048 16384 := x64InitWindow 2048 16384

/-- `x64Init` extended to `4096 B` stack / `1048576 B` mem (`CecCertKitten`, `CecNvTier2`). -/
@[expose] def x64Init1M : TargetInit x64Target 4096 1048576 := x64InitWindow 4096 1048576

/-- `x64BenchAbi` extended to `4096 B` stack / `8192 B` mem (`CecCert`, `CecFrontDoorCert`). -/
@[expose] def x64BenchAbi4K : BenchAbi := x64BenchAbiWindow 4096 8192

/-- `x64ArchTarget` extended to `4096 B` stack / `8192 B` mem (`CecFrontDoorCert`). -/
@[expose] def x64ArchTarget4K : ArchClaimTarget := x64ArchTargetWindow 4096 8192

end

end LeanQbe.T.Amd64.Examples.BenchWindow
