/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Specification of `r2_mem_copy_bytes` (`Runtime.Spec.Containers.r2_mem_copy_bytes`)
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

/-- `r2_mem_copy_bytes(dst, src, len) -> ()`: copies `len` bytes from `src` into uninit `dst`. -/
@[expose] public def r2MemCopyBytesSpec : Spec [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m Q _ =>
  ∃ (srcData : List UInt8) (remCap : Nat) (R : Mem 64 → Prop),
    srcData.length = len.toNat ∧ len.toNat ≤ remCap ∧ remCap ≤ 2 ^ 64 ∧
    (bytes src srcData ⋆ region dst remCap ⋆ R) m ∧
    ∀ m',
      (bytes src srcData ⋆ bytes dst srcData ⋆
        region (dst + len) (remCap - len.toNat) ⋆ R) m' →
      Q () m'

public theorem r2MemCopyBytesSpec_xfree : Spec.XFree r2MemCopyBytesSpec := by xfree

end LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
