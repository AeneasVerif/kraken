/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ArchClaimBundle
public import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.Logic.MemLemmas

/-!
# Parameterized AAPCS64 Stack / Memory Init Windows (`Arm64.Examples.BenchWindow`)

Generalizes `armInitMem_entry` (`2048 B` stack / `8192 B` mem) to arbitrary window sizes
`(maxStack, maxMem)` satisfying `maxStack + maxMem ≤ 2 ^ 64` while keeping `sp0`, `ra0`,
`ret0`, `arg0`, and `initState` definitionally equal to `armInit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.BenchWindow

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.ArchClaimBundle
open LeanQbe.T.Arm64

public section

/-- Generalized `armInitMem_entry` requiring only `n + bs.length ≤ 2 ^ 64`. -/
theorem armInitMem_entry_of_add_le {n : Nat} {bs : List UInt8}
    (hfit : n + bs.length ≤ 2 ^ 64) :
    (Eq (bs.At 4096#64) ⋆ armTarget.Entry 4096#64 0x1234 n ⋆ emp) (armInitMem n bs) := by
  have hzs : (stackZeros n).length = n := stackZeros_length n
  have h1 := Mem.At_append_sep (stackZeros n) bs (4096#64 - BitVec.ofNat 64 n)
    (by rw [hzs]; exact hfit)
  have e1 : (4096#64 - BitVec.ofNat 64 n) + BitVec.ofNat 64 (stackZeros n).length = 4096#64 := by
    rw [hzs]; exact BitVec.sub_add_cancel _ _
  have h0 : (Eq (bs.At 4096#64) ⋆ Eq ((stackZeros n).At (4096#64 - BitVec.ofNat 64 n)) ⋆ emp)
      (armInitMem n bs) := by
    rw [sep_emp]
    refine sep_cast (show Eq (armInitMem n bs) (armInitMem n bs) from rfl) ?_
    change Eq ((stackZeros n ++ bs).At (4096#64 - BitVec.ofNat 64 n)) = _
    rw [h1, e1, sep_comm]
  have hsub : ∀ m, Eq ((stackZeros n).At (4096#64 - BitVec.ofNat 64 n)) m →
      armTarget.Entry 4096#64 0x1234 n m := by
    intro m hm
    change (region (4096#64 - BitVec.ofNat 64 n) n ⋆ region 4096#64 0) m
    rw [region_zero, sep_emp]
    exact ⟨stackZeros n, hzs, hm.symm⟩
  exact sep_mono_mid hsub h0

/-- `TargetInit armTarget maxStack maxMem` reusing `armInit` for any `(maxStack, maxMem)` fit. -/
@[expose] def armInitWindow (maxStack maxMem : Nat)
    (hfit : maxStack + maxMem ≤ 2 ^ 64 := by omega) :
    TargetInit armTarget maxStack maxMem :=
  TargetInit.withWindow armInit maxStack maxMem
    (fun _ _ _ _ hn hbs => armInitMem_entry_of_add_le (by omega))

/-- `BenchAbi` on `armTarget` for any `(maxStack, maxMem)` with `2048 ≤ maxStack`,
`8192 ≤ maxMem`. -/
@[expose] def arm64BenchAbiWindow (maxStack maxMem : Nat)
    (hS : 2048 ≤ maxStack := by omega) (hM : 8192 ≤ maxMem := by omega)
    (hfit : maxStack + maxMem ≤ 2 ^ 64 := by omega) :
    BenchAbi :=
  BenchAbi.withWindow arm64BenchAbi maxStack maxMem hS hM
    (fun _ _ _ _ hn hbs => armInitMem_entry_of_add_le (by omega))

/-- Default `arm64ArchTarget` (`2048 B` stack, `8192 B` mem). -/
@[expose] def arm64ArchTarget : ArchClaimTarget := ⟨arm64BenchAbi, inferInstance⟩

/-- `ArchClaimTarget` on `armTarget` for a `(maxStack, maxMem)` window. -/
@[expose] def arm64ArchTargetWindow (maxStack maxMem : Nat)
    (hS : 2048 ≤ maxStack := by omega) (hM : 8192 ≤ maxMem := by omega)
    (hfit : maxStack + maxMem ≤ 2 ^ 64 := by omega) :
    ArchClaimTarget :=
  ArchClaimTarget.withWindow arm64ArchTarget maxStack maxMem hS hM
    (fun _ _ _ _ hn hbs => armInitMem_entry_of_add_le (by omega))

/-- `armInit` extended to `2048 B` stack / `16384 B` mem (`BitblastKbNv*`). -/
@[expose] def armInit16K : TargetInit armTarget 2048 16384 := armInitWindow 2048 16384

/-- `armInit` extended to `4096 B` stack / `1048576 B` mem (`CecCertKitten`, `CecNvTier2`). -/
@[expose] def armInit1M : TargetInit armTarget 4096 1048576 := armInitWindow 4096 1048576

end

end LeanQbe.T.Arm64.Examples.BenchWindow
