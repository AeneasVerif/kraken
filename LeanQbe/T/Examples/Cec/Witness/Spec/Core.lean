/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.Witness.Spec.Model

/-!
# Witness Checker Pure State & Memory Footprints (`Cec/Witness/Spec/Core.lean`)

Defines `WitDescState`, `witDescMem`, `WcCtxState`, `wcCtxMem`, scratch layout predicates
(`WcArenaPtrs`, `wcArenaMem`), and the top-level specification `aigCheckWitnessSpec`.

Strictly pure (`0` theorems, `0` `meta import`, `0` `Src`/`Proofs` imports, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Witness.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat)

@[expose] public section

/-! ## 1. Pure Protocol Constants -/

def wcAigerMaxMNat : Nat := 0x03FFFFFE
def wcSat64 : BitVec 64 := 10#64
def wcReject64 : BitVec 64 := 0#64
def wcDescBytesNat : Nat := 48
def wcCtxBytesNat : Nat := 168

/-! ## 2. `WitDescState` & `WcCtxState` Footprints -/

/-- Pure record mirroring the `48`-byte `WitDesc` struct (`6` `u64` fields). -/
structure WitDescState where
  aig_ptr : BitVec 64
  aig_len : BitVec 64
  wit_ptr : BitVec 64
  wit_len : BitVec 64
  work_ptr : BitVec 64
  work_cap : BitVec 64
  deriving DecidableEq

/-- Extract all `6` `u64` words of `WitDescState`. -/
def WitDescState.u64s (d : WitDescState) : List (BitVec 64) :=
  [ d.aig_ptr, d.aig_len, d.wit_ptr, d.wit_len, d.work_ptr, d.work_cap ]

/-- Separation-logic footprint of `WitDesc` at `descPtr`. -/
def witDescMem (descPtr : BitVec 64) (d : WitDescState) : Mem 64 → Prop :=
  array64 descPtr d.u64s

/-- Pure record mirroring the `168`-byte `WcCtx` struct (`15` `u64` + `12` `u32` fields). -/
structure WcCtxState where
  aig_ptr : BitVec 64
  aig_len : BitVec 64
  aig_pos : BitVec 64
  wit_ptr : BitVec 64
  wit_len : BitVec 64
  wit_pos : BitVec 64
  work_ptr : BitVec 64
  work_cap : BitVec 64
  lnxt : BitVec 64
  lrst : BitVec 64
  bad : BitVec 64
  cons : BitVec 64
  ands : BitVec 64
  val : BitVec 64
  state : BitVec 64
  M : BitVec 32
  I : BitVec 32
  L : BitVec 32
  O : BitVec 32
  A : BitVec 32
  B : BitVec 32
  C : BitVec 32
  J : BitVec 32
  F : BitVec 32
  n_bad : BitVec 32
  prop : BitVec 32
  _pad : BitVec 32
  deriving DecidableEq

/-- Extract the `15`-word `u64` prefix of `WcCtxState` (`[0, 120)` bytes). -/
def WcCtxState.u64s (s : WcCtxState) : List (BitVec 64) :=
  [ s.aig_ptr, s.aig_len, s.aig_pos
  , s.wit_ptr, s.wit_len, s.wit_pos
  , s.work_ptr, s.work_cap
  , s.lnxt, s.lrst, s.bad, s.cons, s.ands, s.val, s.state ]

/-- Extract the `12`-word `u32` suffix of `WcCtxState` (`[120, 168)` bytes). -/
def WcCtxState.u32s (s : WcCtxState) : List (BitVec 32) :=
  [ s.M, s.I, s.L, s.O, s.A, s.B, s.C, s.J, s.F, s.n_bad, s.prop, s._pad ]

/-- Separation-logic footprint of the `168`-byte `WcCtx` struct at `cxPtr`. -/
def wcCtxMem (cxPtr : BitVec 64) (s : WcCtxState) : Mem 64 → Prop :=
  array64 cxPtr s.u64s ⋆ array (t := i32) (cxPtr + 120#64) s.u32s

/-! ## 3. Scratch Arena Layout & Frame Footprint -/

/-- Total aligned scratch capacity required by `wc_layout` for context state `s`. -/
def wcNeedBytes (s : WcCtxState) : Nat :=
  wcCtxBytesNat +
  align8Nat (4 * s.L.toNat) +
  align8Nat s.L.toNat +
  align8Nat (4 * s.n_bad.toNat) +
  align8Nat (4 * s.C.toNat) +
  8 * s.A.toNat +
  align8Nat (s.M.toNat + 1) +
  align8Nat s.L.toNat

/-- Pointer equations established by `wc_layout`. -/
def WcArenaPtrs (s : WcCtxState) : Prop :=
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szAnds := 8 * s.A.toNat
  let szVal  := align8Nat (s.M.toNat + 1)
  s.lnxt = s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat ∧
  s.lrst = s.lnxt + BitVec.ofNat 64 szLnxt ∧
  s.bad  = s.lrst + BitVec.ofNat 64 szLrst ∧
  s.cons = s.bad  + BitVec.ofNat 64 szBad ∧
  s.ands = s.cons + BitVec.ofNat 64 szCons ∧
  s.val  = s.ands + BitVec.ofNat 64 szAnds ∧
  s.state = s.val + BitVec.ofNat 64 szVal ∧
  wcNeedBytes s ≤ s.work_cap.toNat

/-- Separation-logic footprint of the entire `work_ptr` scratch buffer after `wc_layout`. -/
def wcArenaMem (s : WcCtxState)
    (lnxt : List (BitVec 32)) (lrst : List UInt8)
    (bad cons ands : List (BitVec 32)) (val st : List UInt8) : Mem 64 → Prop :=
  let szLnxt := align8Nat (4 * s.L.toNat)
  let szLrst := align8Nat s.L.toNat
  let szBad  := align8Nat (4 * s.n_bad.toNat)
  let szCons := align8Nat (4 * s.C.toNat)
  let szVal  := align8Nat (s.M.toNat + 1)
  let szSt   := align8Nat s.L.toNat
  let need   := wcNeedBytes s
  wcCtxMem s.work_ptr s ⋆
  (array (t := i32) s.lnxt lnxt ⋆
  (region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (szLnxt - 4 * s.L.toNat) ⋆
  (bytesMem s.lrst lrst ⋆
  (region (s.lrst + BitVec.ofNat 64 s.L.toNat) (szLrst - s.L.toNat) ⋆
  (array (t := i32) s.bad bad ⋆
  (region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat)) (szBad - 4 * s.n_bad.toNat) ⋆
  (array (t := i32) s.cons cons ⋆
  (region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (szCons - 4 * s.C.toNat) ⋆
  (array (t := i32) s.ands ands ⋆
  (bytesMem s.val val ⋆
  (region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (szVal - (s.M.toNat + 1)) ⋆
  (bytesMem s.state st ⋆
  (region (s.state + BitVec.ofNat 64 s.L.toNat) (szSt - s.L.toNat) ⋆
  region (s.work_ptr + BitVec.ofNat 64 need) (s.work_cap.toNat - need))))))))))))))

/-- Context fields preserved across `wc_layout`. -/
def WcLayoutPreserves (s' s : WcCtxState) : Prop :=
  s'.aig_ptr = s.aig_ptr ∧ s'.aig_len = s.aig_len ∧ s'.aig_pos = s.aig_pos ∧
  s'.wit_ptr = s.wit_ptr ∧ s'.wit_len = s.wit_len ∧ s'.wit_pos = s.wit_pos ∧
  s'.work_ptr = s.work_ptr ∧ s'.work_cap = s.work_cap ∧
  s'.M = s.M ∧ s'.I = s.I ∧ s'.L = s.L ∧ s'.O = s.O ∧ s'.A = s.A ∧
  s'.B = s.B ∧ s'.C = s.C ∧ s'.J = s.J ∧ s'.F = s.F ∧
  s'.n_bad = s.n_bad

/-- Context matches a parsed `AigerHdr19`. -/
def WcHdrMatch (s : WcCtxState) (hdr : AigerHdr19) : Prop :=
  s.M.toNat = hdr.M ∧ s.I.toNat = hdr.I ∧ s.L.toNat = hdr.L ∧
  s.O.toNat = hdr.O ∧ s.A.toNat = hdr.A ∧
  s.B.toNat = hdr.B ∧ s.C.toNat = hdr.C ∧ s.J.toNat = hdr.J ∧ s.F.toNat = hdr.F ∧
  s.n_bad.toNat = (if hdr.B = 0 then hdr.O else hdr.B) ∧
  hdr.M ≤ wcAigerMaxMNat ∧ hdr.M = hdr.I + hdr.L + hdr.A

/-- Flatten gate/output pairs into `[a_0, b_0, a_1, b_1, ...]` 32-bit words. -/
def wcPairsFlat (ps : List (UInt32 × UInt32)) : List (BitVec 32) :=
  ps.flatMap fun (a, b) => [a.toBitVec, b.toBitVec]

/-- The `5` `CEC2` header words `[magic, ver, n_pi, n_gates, n_out]`. -/
def wcCec2HdrWords (nPi nG nO : Nat) : List (BitVec 32) :=
  [ 0x32434543#32, 2#32, BitVec.ofNat 32 nPi, BitVec.ofNat 32 nG, BitVec.ofNat 32 nO ]

/-- First byte after the reused witness-loader arena (`work_ptr + need`). -/
def wcArenaTail (s : WcCtxState) : BitVec 64 :=
  s.work_ptr + BitVec.ofNat 64 (wcNeedBytes s)

/-- Alignment padding regions separating the witness-loader arena sections. -/
def wcArenaPads (s : WcCtxState) : Mem 64 → Prop :=
  region (s.lnxt + BitVec.ofNat 64 (4 * s.L.toNat)) (align8Nat (4 * s.L.toNat) - 4 * s.L.toNat) ⋆
  region (s.lrst + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat) ⋆
  region (s.bad + BitVec.ofNat 64 (4 * s.n_bad.toNat))
    (align8Nat (4 * s.n_bad.toNat) - 4 * s.n_bad.toNat) ⋆
  region (s.cons + BitVec.ofNat 64 (4 * s.C.toNat)) (align8Nat (4 * s.C.toNat) - 4 * s.C.toNat) ⋆
  region (s.val + BitVec.ofNat 64 (s.M.toNat + 1)) (align8Nat (s.M.toNat + 1) - (s.M.toNat + 1)) ⋆
  region (s.state + BitVec.ofNat 64 s.L.toNat) (align8Nat s.L.toNat - s.L.toNat)

/-- Context fields match parsed model `g` (as established by `wc_load_aiger`). -/
def WcModelMatch (s : WcCtxState) (g : Aiger19) : Prop :=
  g.base.I = s.I.toNat ∧ g.base.L = s.L.toNat ∧ g.base.A = s.A.toNat ∧
  g.base.M = s.M.toNat ∧ g.badLits.size = s.n_bad.toNat ∧ g.cons.size = s.C.toNat ∧
  s.M.toNat ≤ wcAigerMaxMNat

/-- Loaded model arrays (`lnxt`, `lrst`, `bad`, `cons`, `ands`) of `g` in the witness arena. -/
def wcModelMem (s : WcCtxState) (g : Aiger19) : Mem 64 → Prop :=
  array (t := i32) s.lnxt (wcU32List g.base.latchNext) ⋆
  bytesMem s.lrst (wcRstBytes g.base.latchReset) ⋆
  array (t := i32) s.bad (wcU32List g.badLits) ⋆
  array (t := i32) s.cons (wcU32List g.cons) ⋆
  array (t := i32) s.ands (wcAndsFlat g.base.ands)

/-- Top-level contract for `aig_check_witness(desc_ptr)`. -/
def aigCheckWitnessSpec : Spec [i64] [i64] :=
  fun (descPtr, ()) m Q _ =>
    ∃ (d : WitDescState) (aigBs witBs workBs : List UInt8) (R : Mem 64 → Prop),
      descPtr ≠ 0#64 ∧
      aigBs.length = d.aig_len.toNat ∧
      witBs.length = d.wit_len.toNat ∧
      workBs.length = d.work_cap.toNat ∧
      (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
        bytesMem d.work_ptr workBs ⋆ R) m ∧
      ∀ (res : BitVec 64) (workBs' : List UInt8) m',
        workBs'.length = d.work_cap.toNat →
        (res = wcSat64 ∨ res = wcReject64) →
        (witDescMem descPtr d ⋆ bytesMem d.aig_ptr aigBs ⋆ bytesMem d.wit_ptr witBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' →
        (res = wcSat64 →
          ∃ (g : Aiger19) (w : Witness19) (t : Nat),
            parseAiger19 aigBs = some g ∧
            parseWitness19 witBs g.base.I g.base.L = some w ∧
            t + 1 ≤ w.frames.size ∧
            WitnessHits g w t ∧
            g.BadReachableAt w.prop t) →
        Q (res, ()) m'

end

end LeanQbe.T.Examples.Cec.Witness.Spec
