/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytes.Spec.Prog.Base
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import Kraken.Separation

/-!
# Shared `bv_c0` and `word8Array` `c0_load`/`c0_store` Rules (`LratBytes.Proofs.Lib.C0Rules`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LratBytes

open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.C0HeadStep

@[scoped bv_c0] public theorem bv_c0_list_length_nil {α : Type _} :
    ([] : List α).length = 0 := rfl

@[scoped bv_c0] public theorem bv_c0_list_length_cons {α : Type _} (x : α) (xs : List α) :
    (x :: xs).length = xs.length + 1 := List.length_cons

@[scoped bv_c0] public theorem bv_c0_list_length_set {α : Type _} (xs : List α) (i : Nat) (v : α) :
    (xs.set i v).length = xs.length := List.length_set

@[scoped bv_c0] public theorem bv_c0_hdrWords_length (c : WorkCfg) (pcur cur : BitVec 64) :
    (c.hdrWords pcur cur).length = 10 := rfl

@[scoped bv_c0] public theorem bv_c0_dimacsBound : dimacsBound = 2 ^ 28 := rfl

@[scoped c0_load] public theorem c0_load_word8Array_zero {a : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (word8Array a xs ⋆ R) m) (hi : 0 < xs.length) :
    loadVal m i64 a = some (xs[0]'hi) := by
  simpa using load_word8Array (i := 0) hi h

@[scoped c0_load] public theorem c0_load_word8Array_off {a off : BitVec 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} (h : (word8Array a xs ⋆ R) m)
    (hdiv : off.toNat % 8 = 0) (hi : off.toNat / 8 < xs.length) :
    loadVal m i64 (a + off) = some (xs[off.toNat / 8]'hi) := by
  have heq : BitVec.ofNat 64 (8 * (off.toNat / 8)) = off := by c0_bv_omega
  simpa [heq] using load_word8Array (i := off.toNat / 8) hi h

@[scoped c0_store] public theorem c0_store_word8Array_off {a off : BitVec 64}
    {xs : List (BitVec 64)} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (word8Array a xs ⋆ R) m) (hdiv : off.toNat % 8 = 0) (hi : off.toNat / 8 < xs.length) :
    storeOk m i64 (a + off) ∧
      (word8Array a (xs.set (off.toNat / 8) v) ⋆ R) (storeMem m i64 (a + off) v) := by
  have heq : BitVec.ofNat 64 (8 * (off.toNat / 8)) = off := by c0_bv_omega
  simpa [heq] using store_word8Array (i := off.toNat / 8) v hi h

end LeanQbe.T.Examples.LratBytes
