/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.Witness.Spec.Core
public import LeanQbe.T.Examples.Cec.Seq.AigerBmc

/-!
# BMC Unroller Pure State & Memory Footprints (`Cec/Bmc/Spec/Core.lean`)

Defines `BmcDescState`, `bmcDescMem`, `BmcCtxState`, `bmcCtxMem`, the word-list view
`bmcPairsFlat`, the arena-tail layout predicate `BmcTailPtrs`, and the two top-level contracts
`bmcBuildSpec` (`bmc_build`) and `aigBmcSpec` (`aig_bmc`).

Strictly pure (`0` theorems, `0` `meta import`, `0` `Src`/`Proofs` imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Bmc.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Witness.Spec

@[expose] public section

/-! ## 1. Pure Protocol Constants -/

def bmcAccept64 : BitVec 64 := 20#64
def bmcSat64 : BitVec 64 := 10#64
def bmcReject64 : BitVec 64 := 0#64
def bmcDescBytesNat : Nat := 48
def bmcCtxBytesNat : Nat := 48

/-! ## 2. `BmcDescState` & `BmcCtxState` Footprints -/

/-- Pure record mirroring the `48`-byte `BmcDesc` struct. -/
structure BmcDescState where
  aig_ptr : BitVec 64
  aig_len : BitVec 64
  work_ptr : BitVec 64
  work_cap : BitVec 64
  prop : BitVec 32
  k : BitVec 32
  rsvd : BitVec 64
  deriving DecidableEq, Repr

/-- The `4` leading `u64` words of `BmcDescState` (`[0, 32)` bytes). -/
def BmcDescState.u64s (d : BmcDescState) : List (BitVec 64) :=
  [ d.aig_ptr, d.aig_len, d.work_ptr, d.work_cap ]

/-- Separation-logic footprint of `BmcDesc` at `descPtr`. -/
def bmcDescMem (descPtr : BitVec 64) (d : BmcDescState) : Mem 64 → Prop :=
  array64 descPtr d.u64s ⋆ array (t := i32) (descPtr + 32#64) [d.prop, d.k] ⋆
    array64 (descPtr + 40#64) [d.rsvd]

/-- Pure record mirroring the `48`-byte `BmcCtx` struct. -/
structure BmcCtxState where
  lm0 : BitVec 64
  lm1 : BitVec 64
  gate0 : BitVec 64
  out0 : BitVec 64
  n_pi : BitVec 32
  blk : BitVec 32
  prop : BitVec 32
  k : BitVec 32
  deriving DecidableEq, Repr

/-- The `4` `u64` words of `BmcCtxState` (`[0, 32)` bytes). -/
def BmcCtxState.u64s (b : BmcCtxState) : List (BitVec 64) :=
  [ b.lm0, b.lm1, b.gate0, b.out0 ]

/-- The `4` `u32` words of `BmcCtxState` (`[32, 48)` bytes). -/
def BmcCtxState.u32s (b : BmcCtxState) : List (BitVec 32) :=
  [ b.n_pi, b.blk, b.prop, b.k ]

/-- Separation-logic footprint of the `48`-byte `BmcCtx` struct at `bxPtr`. -/
def bmcCtxMem (bxPtr : BitVec 64) (b : BmcCtxState) : Mem 64 → Prop :=
  array64 bxPtr b.u64s ⋆ array (t := i32) (bxPtr + 32#64) b.u32s

/-! ## 3. Word Views & Layout -/

/-- Flatten gate/output pairs into `[a_0, b_0, a_1, b_1, ...]` 32-bit words. -/
def bmcPairsFlat (ps : List (UInt32 × UInt32)) : List (BitVec 32) :=
  ps.flatMap fun (a, b) => [a.toBitVec, b.toBitVec]

/-- The `5` `CEC2` header words `[magic, ver, n_pi, n_gates, n_out]`. -/
def bmcHdrWords (nPi nG nO : Nat) : List (BitVec 32) :=
  [ 0x32434543#32, 2#32, BitVec.ofNat 32 nPi, BitVec.ofNat 32 nG, BitVec.ofNat 32 nO ]

/-- First byte after the reused witness-loader arena (`work_ptr + need`; the C0 computes it as
`state + align8 L`). -/
def bmcTail (s : WcCtxState) : BitVec 64 :=
  s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s)

/-- Pointer equations and size facts established by `bmc_setup` (`nO = k + 1`). -/
def BmcTailPtrs (s : WcCtxState) (b : BmcCtxState) : Prop :=
  let nO := b.k.toNat + 1
  let nG := nO * b.blk.toNat
  b.lm0 = bmcTail s + BitVec.ofNat 64 bmcCtxBytesNat ∧
  b.lm1 = b.lm0 + BitVec.ofNat 64 (4 * s.L.toNat) ∧
  b.gate0 = b.lm1 + BitVec.ofNat 64 (4 * s.L.toNat + 20) ∧
  b.out0 = b.gate0 + BitVec.ofNat 64 (8 * nG) ∧
  (bmcTail s).toNat + bmcCtxBytesNat + 8 * s.L.toNat + (20 + 8 * nG + 8 * nO) ≤
    s.work_ptr.toNat + s.work_cap.toNat

/-- `BmcCtx` fields match model `g`, property `i` and bound `k`. -/
def BmcCtxMatch (b : BmcCtxState) (g : Aiger19) (i k : Nat) : Prop :=
  b.n_pi.toNat = Bmc.nPi g k ∧ b.blk.toNat = Bmc.blk g ∧ b.prop.toNat = i ∧ b.k.toNat = k ∧
  Bmc.ok g i k = true

/-- Context fields match parsed model `g` (as established by `wc_load_aiger`). -/
def WcModelMatch (s : WcCtxState) (g : Aiger19) : Prop :=
  g.base.I = s.I.toNat ∧ g.base.L = s.L.toNat ∧ g.base.A = s.A.toNat ∧
  g.base.M = s.M.toNat ∧ g.badLits.size = s.n_bad.toNat ∧ g.cons.size = s.C.toNat ∧
  s.M.toNat ≤ wcAigerMaxMNat

/-- Loaded model arrays (`lnxt`, `lrst`, `bad`, `cons`, `ands`) of `g` in the witness arena. -/
def bmcModelMem (s : WcCtxState) (g : Aiger19) : Mem 64 → Prop :=
  array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
  bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆
  array (t := i32) s.bad (wcU32List g.badLits) ⋆
  array (t := i32) s.cons (wcU32List g.cons) ⋆
  array (t := i32) s.ands (wcAndsFlat g.base.ands)

/-! ## 4. Top-Level Contracts -/

/-- Contract for `bmc_build(desc_ptr)`: on success returns `(true, cec2_ptr, cec2_len)` with the
canonical `CEC2` encoding of `bmcProb g prop k` stored at `cec2_ptr` inside the work buffer. -/
def bmcBuildSpec : Spec [i64] [.bool, i64, i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : BmcDescState) (aigBs workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      aigBs.length = d.aig_len.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (ok : Bool) (pp pl : BitVec 64) m',
        (ok = false →
          ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
            (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.work_ptr workBs' ⋆
              R) m') →
        (ok = true →
          ∃ (g : Aiger19) (p : CecProb) (pre post : List UInt8),
            parseAiger19 aigBs = some g ∧
            bmcProb g d.prop.toNat d.k.toNat = some p ∧
            pl.toNat = (encodeCecProbOf p).length ∧
            pp = d.work_ptr + BitVec.ofNat 64 pre.length ∧
            pre.length + (encodeCecProbOf p).length + post.length = d.work_cap.toNat ∧
            d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 ∧
            (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.work_ptr pre ⋆
              bytesMem pp (encodeCecProbOf p) ⋆ bytesMem (pp + pl) post ⋆ R) m') →
        Q (ok, pp, pl, ()) m'

/-- Top-level contract for `aig_bmc(desc_ptr, hints_ptr, hints_len)`. -/
def aigBmcSpec : Spec [i64, i64, i64] [i64] :=
  fun (descPtr, hintsPtr, hintsLen, ()) m Q _ =>
    ∃ (d : BmcDescState) (aigBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      aigBs.length = d.aig_len.toNat ∧
      hintsBs.length = hintsLen.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
        bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = d.work_cap.toNat →
        (res = bmcAccept64 ∨ res = bmcSat64 ∨ res = bmcReject64) →
        (res = bmcAccept64 →
          ∃ (g : Aiger19) (p : CecProb),
            parseAiger19 aigBs = some g ∧ bmcProb g d.prop.toNat d.k.toNat = some p ∧
            MiterEquiv p.toMiter) →
        (res = bmcSat64 →
          ∃ (g : Aiger19) (p : CecProb),
            parseAiger19 aigBs = some g ∧ bmcProb g d.prop.toNat d.k.toNat = some p ∧
            MiterNonEquiv p.toMiter) →
        (bmcDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' →
        Q (res, ()) m'

end

end LeanQbe.T.Examples.Cec.Bmc.Spec
