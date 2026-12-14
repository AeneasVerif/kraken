/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Coalesced Specifications for `AigStrash` (`Spec.AigStrash`)

Defines all `4` per-function `AigStrash` contracts matching `Src.AigStrash.cec_strash_fns`
1-to-1 (`0` `Proofs` imports, `0` theorems, `0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Spec.AigStrash

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Bitblast.Ref

/-- Working AIG + strash hash-table slice footprint for `cec_mk_and` / `cec_aig_{xor,or}`. -/
@[expose] public def strashStateMem (cxPtr : BitVec 64) (s : CecCtxState)
    (newW : List (BitVec 64)) (ht : List (BitVec 32)) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.ht ht

/-- Frame-preserving structural invariant for working AIG `(ng, newW, ht)`. -/
@[expose] public def StrashInv (s : CecCtxState) (newW : List (BitVec 64))
    (ht : List (BitVec 32)) (ng : Aig) : Prop :=
  NewAigInv s newW ng ∧ HtInv s newW ht

/-- All non-strash fields of `CecCtxState` unchanged across AIG gate creation (`new_len` only). -/
@[expose] public def StrashHdrPreserved (s s' : CecCtxState) : Prop :=
  { s with new_len := s'.new_len } = s' ∧ s.new_len.toNat ≤ s'.new_len.toNat

/-- Semantic equivalence of returned AIG literal `out` to `ng'.evalLit` of gate `(op a b)`
with `CEC_NONE` rejection when capacity is exceeded. -/
@[expose] public def MkAndPost (ng ng' : Aig) (lhs rhs out : UInt32) : Prop :=
  (lhs.toNat / 2 < ng.A + 1 + ng.nodes.size) ∧
  (rhs.toNat / 2 < ng.A + 1 + ng.nodes.size) ∧
  (out.toNat ≠ cecNone32.toNat →
    (out.toNat / 2 < ng'.A + 1 + ng'.nodes.size) ∧
    ∀ ρ : Nat → Bool,
      ng'.evalLit ρ out = (ng.evalLit ρ lhs && ng.evalLit ρ rhs))

/-- Forward `STRASH` range memory slice footprint (`cecCtxMem` + `orig` + `new` + `sub` + `ht`). -/
@[expose] public def strashStepMem (cxPtr : BitVec 64) (s : CecCtxState)
    (origW newW : List (BitVec 64)) (sub ht : List (BitVec 32)) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆
  array64 s.orig_aig origW ⋆
  array64 s.new_aig newW ⋆
  array (t := i32) s.subst sub ⋆
  array (t := i32) s.ht ht

/-- Deterministic complete strashed AND node insertion contract for `cec_mk_and(cx, lhs, rhs)`. -/
@[expose] public def cecMkAndSpec : Spec [i64, i32, i32] [i32] :=
  fun (cxPtr, lhs, rhs, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (ht : List (BitVec 32))
      (ng : Aig) (R : Mem 64 → Prop),
      StrashInv s newW ht ng ∧
      (strashStateMem cxPtr s newW ht ⋆ R) m ∧
      ∀ (out : BitVec 32) (s' : CecCtxState) (newW' : List (BitVec 64))
        (ht' : List (BitVec 32)) (ng' : Aig) m',
        StrashInv s' newW' ht' ng' →
        StrashHdrPreserved s s' →
        NgExtends ng ng' →
        (strashStateMem cxPtr s' newW' ht' ⋆ R) m' →
        (out ≠ cecNone32 →
          MkAndPost ng ng' (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) (UInt32.ofBitVec out)) →
        Q (out, ()) m'

/-- Strashed AIG XOR combinator contract for `cec_aig_xor(cx, a, b)`. -/
@[expose] public def cecAigXorSpec : Spec [i64, i32, i32] [i32] :=
  fun (cxPtr, a, b, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (ht : List (BitVec 32))
      (ng : Aig) (R : Mem 64 → Prop),
      StrashInv s newW ht ng ∧
      (a >>> 1).toNat < s.new_len.toNat ∧
      (b >>> 1).toNat < s.new_len.toNat ∧
      (strashStateMem cxPtr s newW ht ⋆ R) m ∧
      ∀ (out : BitVec 32) (s' : CecCtxState) (newW' : List (BitVec 64))
        (ht' : List (BitVec 32)) (ng' : Aig) m',
        StrashInv s' newW' ht' ng' →
        StrashHdrPreserved s s' →
        NgExtends ng ng' →
        (strashStateMem cxPtr s' newW' ht' ⋆ R) m' →
        (out ≠ cecNone32 →
          (out >>> 1).toNat < s'.new_len.toNat ∧
          ∀ ρ, ng'.evalLit ρ (UInt32.ofBitVec out) =
            xor (ng.evalLit ρ (UInt32.ofBitVec a)) (ng.evalLit ρ (UInt32.ofBitVec b))) →
        Q (out, ()) m'

/-- Strashed AIG OR combinator contract for `cec_aig_or(cx, a, b)`. -/
@[expose] public def cecAigOrSpec : Spec [i64, i32, i32] [i32] :=
  fun (cxPtr, a, b, ()) m Q _ =>
    ∃ (s : CecCtxState) (newW : List (BitVec 64)) (ht : List (BitVec 32))
      (ng : Aig) (R : Mem 64 → Prop),
      StrashInv s newW ht ng ∧
      (a >>> 1).toNat < s.new_len.toNat ∧
      (b >>> 1).toNat < s.new_len.toNat ∧
      (strashStateMem cxPtr s newW ht ⋆ R) m ∧
      ∀ (out : BitVec 32) (s' : CecCtxState) (newW' : List (BitVec 64))
        (ht' : List (BitVec 32)) (ng' : Aig) m',
        StrashInv s' newW' ht' ng' →
        StrashHdrPreserved s s' →
        NgExtends ng ng' →
        (strashStateMem cxPtr s' newW' ht' ⋆ R) m' →
        (out ≠ cecNone32 →
          (out >>> 1).toNat < s'.new_len.toNat ∧
          ∀ ρ, ng'.evalLit ρ (UInt32.ofBitVec out) =
            (ng.evalLit ρ (UInt32.ofBitVec a) || ng.evalLit ρ (UInt32.ofBitVec b))) →
        Q (out, ()) m'

/-- Forward non-speculative `STRASH` range execution contract (`0` `just_ref`). -/
@[expose] public def cecStrashStepSpec : Spec [i64, i32] [.bool] :=
  fun (cxPtr, stopNode, ()) m Q _ =>
    ∃ (s : CecCtxState) (origW newW : List (BitVec 64)) (sub ht : List (BitVec 32))
      (orig ng : Aig) (R : Mem 64 → Prop),
      OrigAigInv s origW orig ∧
      StrashInv s newW ht ng ∧
      SubstInv s sub ∧
      SubstOk orig ng (sub.map UInt32.ofBitVec).toArray s.cur.toNat ∧
      (strashStepMem cxPtr s origW newW sub ht ⋆ R) m ∧
      ∀ (ok : Bool) (s' : CecCtxState) (newW' : List (BitVec 64))
        (sub' ht' : List (BitVec 32)) (ng' : Aig) m',
        StrashInv s' newW' ht' ng' →
        SubstInv s' sub' →
        { s with cur := s'.cur, new_len := s'.new_len } = s' →
        SubstOk orig ng' (sub'.map UInt32.ofBitVec).toArray s'.cur.toNat →
        NgExtends ng ng' →
        (strashStepMem cxPtr s' origW newW' sub' ht' ⋆ R) m' →
        (ok = true → s'.cur = stopNode ∧ s.cur.toNat ≤ stopNode.toNat ∧
          stopNode.toNat ≤ s.orig_len.toNat) →
        Q (ok, ()) m'

/-- Canonical `4`-row `SpecEntry` table matching `Src.AigStrash.cec_strash_fns` 1-to-1. -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"cec_mk_and", [i64, i32, i32], [i32], cecMkAndSpec, true⟩
  , ⟨"cec_aig_xor", [i64, i32, i32], [i32], cecAigXorSpec, true⟩
  , ⟨"cec_aig_or", [i64, i32, i32], [i32], cecAigOrSpec, true⟩
  , ⟨"cec_strash_step", [i64, i32], [.bool], cecStrashStepSpec, true⟩ ]

end LeanQbe.T.Examples.Cec.Spec.AigStrash
