/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.Witness.Spec.Core
public import LeanQbe.T.Examples.Cec.IndInv.Model

/-!
# Inductive-Invariant Checker Pure State & Memory Footprints (`Cec/IndInv/Spec/Core.lean`)

Defines `IndInvCtxState`, `indInvCtxMem`, `iiPairsFlat`, `iiHdrWords`, `iiTail`, `iiPad64`,
`IndInvTailPtrs`, `IndInvCtxMatch`, `IiModelMatch`, `iiModelMem`, and the two top-level
contracts `iiBuildSpec` (`ii_build`) and `aigerIndInvCheckBytesSpec` (`aiger_indinv_check_bytes`).

Strictly pure (`0` theorems, `0` `meta import`, `0` `Src`/`Proofs` imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.IndInv.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec
open LeanQbe.T.Examples.Cec.IndInv

@[expose] public section

/-! ## 1. Pure Protocol Constants & Alignment Helper -/

def indInvAccept64 : BitVec 64 := 20#64
def indInvReject64 : BitVec 64 := 0#64
def indInvCtxBytesNat : Nat := 40

/-- Alignment padding applied to `work_ptr` in `ii_init` (`8` when `work_ptr = 0`, else
`(8 - work_ptr % 8) % 8`), ensuring an 8-byte aligned non-null work base even at base `0`. -/
def iiPad64 (wp : BitVec 64) : Nat :=
  if wp = 0#64 then 8 else (8 - wp.toNat % 8) % 8

/-- Little-endian `u32` value at byte offset `pos` of `bs` (`0` if out of bounds). -/
def rd32Val (bs : List UInt8) (pos : Nat) : UInt32 :=
  match rd32LE bs pos with
  | some (w, _) => w
  | none => 0

/-! ## 2. `IndInvCtxState` Footprint -/

/-- Pure record mirroring the `40`-byte `IndInvCtx` struct. -/
structure IndInvCtxState where
  gate0 : BitVec 64
  out0 : BitVec 64
  prop : BitVec 32
  n_clauses : BitVec 32
  n_lits : BitVec 32
  n_pi : BitVec 32
  n_gates : BitVec 32
  n_out : BitVec 32
  deriving DecidableEq, Repr

/-- The `2` leading `u64` words of `IndInvCtxState` (`[0, 16)` bytes). -/
def IndInvCtxState.u64s (ix : IndInvCtxState) : List (BitVec 64) :=
  [ ix.gate0, ix.out0 ]

/-- The `6` trailing `u32` words of `IndInvCtxState` (`[16, 40)` bytes). -/
def IndInvCtxState.u32s (ix : IndInvCtxState) : List (BitVec 32) :=
  [ ix.prop, ix.n_clauses, ix.n_lits, ix.n_pi, ix.n_gates, ix.n_out ]

/-- Separation-logic footprint of the `40`-byte `IndInvCtx` struct at `ixPtr`. -/
def indInvCtxMem (ixPtr : BitVec 64) (ix : IndInvCtxState) : Mem 64 → Prop :=
  array64 ixPtr ix.u64s ⋆ array (t := i32) (ixPtr + 16#64) ix.u32s

/-! ## 3. Word Views & Layout -/

/-- Flatten gate/output pairs into `[a_0, b_0, a_1, b_1, ...]` 32-bit words. -/
def iiPairsFlat (ps : List (UInt32 × UInt32)) : List (BitVec 32) :=
  ps.flatMap fun (a, b) => [a.toBitVec, b.toBitVec]

/-- The `5` `CEC2` header words `[magic, ver, n_pi, n_gates, n_out]`. -/
def iiHdrWords (nPi nG nO : Nat) : List (BitVec 32) :=
  [ 0x32434543#32, 2#32, BitVec.ofNat 32 nPi, BitVec.ofNat 32 nG, BitVec.ofNat 32 nO ]

/-- First byte after the reused witness-loader arena (`work_ptr + need`). -/
def iiTail (s : WcCtxState) : BitVec 64 :=
  s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s)

/-- Pointer equations and size facts established by `ii_setup`. -/
def IndInvTailPtrs (s : WcCtxState) (ix : IndInvCtxState) : Prop :=
  ix.gate0 = iiTail s + BitVec.ofNat 64 (indInvCtxBytesNat + 20) ∧
  ix.out0 = ix.gate0 + BitVec.ofNat 64 (8 * ix.n_gates.toNat) ∧
  (iiTail s).toNat + indInvCtxBytesNat + (20 + 8 * ix.n_gates.toNat + 8 * ix.n_out.toNat) ≤
    s.work_ptr.toNat + s.work_cap.toNat

/-- `IndInvCtx` fields match model `g` and parsed invariant `ci`. -/
def IndInvCtxMatch (ix : IndInvCtxState) (g : Aiger19) (ci : IndInv) : Prop :=
  ix.prop.toNat = ci.prop ∧
  ix.n_clauses.toNat = ci.clauses.length ∧
  ix.n_lits.toNat = ci.totalLits ∧
  ix.n_pi.toNat = IndInv.nPi g ∧
  ix.n_gates.toNat = IndInv.nGates g ci ∧
  ix.n_out.toNat = IndInv.nOut ci ∧
  IndInv.ok g ci = true

/-- Context fields match parsed model `g` (as established by `wc_load_aiger`). -/
def IiModelMatch (s : WcCtxState) (g : Aiger19) : Prop :=
  g.base.I = s.I.toNat ∧ g.base.L = s.L.toNat ∧ g.base.A = s.A.toNat ∧
  g.base.M = s.M.toNat ∧ g.badLits.size = s.n_bad.toNat ∧ g.cons.size = s.C.toNat ∧
  s.M.toNat ≤ wcAigerMaxMNat

/-- Loaded model arrays (`lnxt`, `lrst`, `bad`, `cons`, `ands`) of `g` in the witness arena. -/
def iiModelMem (s : WcCtxState) (g : Aiger19) : Mem 64 → Prop :=
  array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
  bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆
  array (t := i32) s.bad (wcU32List g.badLits) ⋆
  array (t := i32) s.cons (wcU32List g.cons) ⋆
  array (t := i32) s.ands (wcAndsFlat g.base.ands)

/-! ## 4. Top-Level Contracts -/

/-- Contract for `ii_build(aig_ptr, aig_len, inv_ptr, inv_len, work_ptr, work_cap)`. -/
def iiBuildSpec : Spec [i64, i64, i64, i64, i64, i64] [.bool, i64, i64] :=
  fun (aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ()) m Q _ =>
    ∃ (aigBs invBs workBs : List UInt8) (R : Mem 64 → Prop),
      aigBs.length = aigLen.toNat ∧
      invBs.length = invLen.toNat ∧
      workBs.length = workCap.toNat ∧
      (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs ⋆ R) m ∧
      ∀ (ok : Bool) (pp pl : BitVec 64) m',
        (ok = false →
          ∃ workBs' : List UInt8, workBs'.length = workCap.toNat ∧
            (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs' ⋆ R) m') →
        (ok = true →
          ∃ (g : Aiger19) (ci : IndInv) (p : CecProb) (pre post : List UInt8),
            parseAiger19 aigBs = some g ∧
            parseIndInv invBs g.base.L = some ci ∧
            indInvProb g ci = some p ∧
            pl.toNat = (encodeCecProbOf p).length ∧
            pp = workPtr + BitVec.ofNat 64 pre.length ∧
            pre.length + (encodeCecProbOf p).length + post.length = workCap.toNat ∧
            workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
            (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr pre ⋆
              bytesMem pp (encodeCecProbOf p) ⋆ bytesMem (pp + pl) post ⋆ R) m') →
        Q (ok, pp, pl, ()) m'

/-- Top-level 6-argument contract for `aiger_indinv_check_bytes`. -/
def aigerIndInvCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aigPtr, aigLen, invPtr, invLen, workPtr, workCap, ()) m Q _ =>
    ∃ (aigBs invBs workBs : List UInt8) (R : Mem 64 → Prop),
      aigBs.length = aigLen.toNat ∧
      invBs.length = invLen.toNat ∧
      workBs.length = workCap.toNat ∧
      (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = workCap.toNat →
        (res = indInvAccept64 ∨ res = indInvReject64) →
        (res = indInvAccept64 →
          ∃ (g : Aiger19) (ci : IndInv) (p : CecProb),
            parseAiger19 aigBs = some g ∧
            parseIndInv invBs g.base.L = some ci ∧
            indInvProb g ci = some p ∧
            MiterEquiv p.toMiter) →
        (bytesMem aigPtr aigBs ⋆ bytesMem invPtr invBs ⋆ bytesMem workPtr workBs' ⋆ R) m' →
        Q (res, ()) m'

end

end LeanQbe.T.Examples.Cec.IndInv.Spec
