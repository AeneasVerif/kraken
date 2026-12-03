/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter

/-!
# Front-Door Pure Specification State & Memory Predicates (`Cec/FrontDoor/Spec/Core.lean`)

Defines pure protocol constants, `CecPairDescState`, `FdCtxState`, separation-logic footprints
(`cecPairDescMem`, `fdCtxMem`), functional scratch-table evaluators (`fdPiValArr`,
`fdRemap1LatchArr`, `fdRemapGoldLit`, `fdRemapImplLit`), and workspace layout predicates.

Strictly pure (`0` `Proofs` imports, `0` `Src` imports, `0` `HdrRecord` imports, `0` theorems,
`0` `meta import`, `P-Spec = 0`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.FrontDoor.Spec

open LeanQbe.T
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq

/-! ## 1. Pure Protocol Constants -/

@[expose] public def fdCec2Magic32 : BitVec 32 := 0x32434543#32
@[expose] public def fdCec2Version32 : BitVec 32 := 2#32
@[expose] public def fdRmapMagic32 : BitVec 32 := 0x31504D52#32
@[expose] public def fdRmapVersion32 : BitVec 32 := 1#32
@[expose] public def fdRmapFree32 : BitVec 32 := 0xFFFFFFFF#32
@[expose] public def fdRmapConst032 : BitVec 32 := 0xFFFFFFFE#32
@[expose] public def fdRmapConst132 : BitVec 32 := 0xFFFFFFFD#32
@[expose] public def fdNone32 : BitVec 32 := 0xFFFFFFFF#32
@[expose] public def fdAigerMaxMNat : Nat := 0x03FFFFFE
@[expose] public def fdCecMaxNodesNat : Nat := 0x04000000
@[expose] public def fdCecMaxOutNat : Nat := 65536
@[expose] public def fdAccept64 : BitVec 64 := 20#64
@[expose] public def fdSat64 : BitVec 64 := 10#64
@[expose] public def fdReject64 : BitVec 64 := 0#64
@[expose] public def fdPairDescBytesNat : Nat := 64
@[expose] public def fdCtxBytesNat : Nat := 200

/-! ## 2. Pure `CecPairDesc` & `FdCtx` States & Footprints -/

/-- Pure record mirroring the `64`-byte `CecPairDesc` struct (`8` `u64` fields). -/
public structure CecPairDescState where
  aig0_ptr : BitVec 64
  aig0_len : BitVec 64
  aig1_ptr : BitVec 64
  aig1_len : BitVec 64
  rmap_ptr : BitVec 64
  rmap_len : BitVec 64
  work_ptr : BitVec 64
  work_cap : BitVec 64
  deriving DecidableEq, Repr

/-- Extract all `8` `u64` words of `CecPairDescState`. -/
@[expose] public def CecPairDescState.u64s (d : CecPairDescState) : List (BitVec 64) :=
  [ d.aig0_ptr, d.aig0_len, d.aig1_ptr, d.aig1_len
  , d.rmap_ptr, d.rmap_len, d.work_ptr, d.work_cap ]

/-- Separation-logic footprint of `CecPairDesc` at `descPtr`. -/
@[expose] public def cecPairDescMem (descPtr : BitVec 64) (d : CecPairDescState) :
    Mem 64 → Prop :=
  array64 descPtr d.u64s

/-- Pure record mirroring the `200`-byte `FdCtx` struct (`17` `u64` + `16` `u32` fields). -/
public structure FdCtxState where
  aig0_ptr : BitVec 64
  aig0_len : BitVec 64
  pos0 : BitVec 64
  aig1_ptr : BitVec 64
  aig1_len : BitVec 64
  pos1 : BitVec 64
  rmap_ptr : BitVec 64
  rmap_len : BitVec 64
  work_ptr : BitVec 64
  work_cap : BitVec 64
  cec2_len : BitVec 64
  pi_val : BitVec 64
  remap1_latch : BitVec 64
  lnxt0 : BitVec 64
  out0 : BitVec 64
  lnxt1 : BitVec 64
  out1 : BitVec 64
  M0 : BitVec 32
  I0 : BitVec 32
  L0 : BitVec 32
  O0 : BitVec 32
  A0 : BitVec 32
  M1 : BitVec 32
  I1 : BitVec 32
  L1 : BitVec 32
  O1 : BitVec 32
  A1 : BitVec 32
  n_free : BitVec 32
  n_mapped : BitVec 32
  n_pi_const : BitVec 32
  n_pi_m : BitVec 32
  n_gates_m : BitVec 32
  n_out_m : BitVec 32
  deriving DecidableEq, Repr

/-- Extract the `17`-word `u64` prefix of `FdCtxState` (`[0, 136)` bytes). -/
@[expose] public def FdCtxState.u64s (s : FdCtxState) : List (BitVec 64) :=
  [ s.aig0_ptr, s.aig0_len, s.pos0
  , s.aig1_ptr, s.aig1_len, s.pos1
  , s.rmap_ptr, s.rmap_len, s.work_ptr, s.work_cap, s.cec2_len
  , s.pi_val, s.remap1_latch, s.lnxt0, s.out0, s.lnxt1, s.out1 ]

/-- Extract the `16`-word `u32` suffix of `FdCtxState` (`[136, 200)` bytes). -/
@[expose] public def FdCtxState.u32s (s : FdCtxState) : List (BitVec 32) :=
  [ s.M0, s.I0, s.L0, s.O0, s.A0
  , s.M1, s.I1, s.L1, s.O1, s.A1
  , s.n_free, s.n_mapped, s.n_pi_const
  , s.n_pi_m, s.n_gates_m, s.n_out_m ]

/-- Separation-logic footprint of the `200`-byte `FdCtx` struct at `cxPtr`. -/
@[expose] public def fdCtxMem (cxPtr : BitVec 64) (s : FdCtxState) : Mem 64 → Prop :=
  array64 cxPtr s.u64s ⋆ array (t := i32) (cxPtr + 136#64) s.u32s

/-! ## 3. Pure Scratch-Buffer Representation & Alignment Helpers -/

/-- Round `n` up to a multiple of `8`. -/
@[expose] public def align8Nat (n : Nat) : Nat := ((n + 7) / 8) * 8

/-- Little-endian 32-bit read at byte offset `off` from `bs`. -/
@[expose] public def fdRd32At (bs : List UInt8) (off : Nat) : UInt32 :=
  let b0 := (bs.getD off 0).toUInt32
  let b1 := (bs.getD (off + 1) 0).toUInt32
  let b2 := (bs.getD (off + 2) 0).toUInt32
  let b3 := (bs.getD (off + 3) 0).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

/-- Pure `pi_val[0 .. I0 - 1]` table (`CEC_NONE` or `0`/`1` per `rm.piConsts`). -/
@[expose] public def fdPiValList (rm : RMap) (I0 : Nat) : List (BitVec 32) :=
  List.ofFn fun i : Fin I0 =>
    match piConstLookup rm.piConsts i.val with
    | some true => 1#32
    | some false => 0#32
    | none => fdNone32

/-- Pure `remap1_latch[0 .. L1 - 1]` table matching `fd_fill_tables`. -/
@[expose] public def fdRemap1LatchList (I0 L0 : Nat) (rm : RMap) : List (BitVec 32) :=
  List.ofFn fun i : Fin rm.entries.size =>
    match rm.entries[i.val] with
    | .goldBit idx inv =>
      (UInt32.ofNat (2 * (I0 + 1 + idx)) ^^^ (if inv then 1 else 0)).toBitVec
    | .constVal true => 1#32
    | .constVal false => 0#32
    | .free =>
      (UInt32.ofNat (2 * (I0 + L0 + 1 + countFreeBefore rm.entries i.val))).toBitVec

/-- Number of non-free entries in `rm.entries`. -/
@[expose] public def fdNMapped (rm : RMap) : Nat :=
  rm.entries.size - rm.nFree

/-- Scratch-arena pointer equations and end-before-context bound established by
`fd_setup_layout`. -/
@[expose] public def FdArenaPtrs (s : FdCtxState) (ctxPtr : BitVec 64) : Prop :=
  s.pi_val = s.work_ptr + BitVec.ofNat 64 (align8Nat s.cec2_len.toNat) ∧
  s.remap1_latch = s.pi_val + BitVec.ofNat 64 (align8Nat (4 * s.I0.toNat)) ∧
  s.lnxt0 = s.remap1_latch + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)) ∧
  s.out0 = s.lnxt0 + BitVec.ofNat 64 (align8Nat (4 * s.L0.toNat)) ∧
  s.lnxt1 = s.out0 + BitVec.ofNat 64 (align8Nat (4 * s.O0.toNat)) ∧
  s.out1 = s.lnxt1 + BitVec.ofNat 64 (align8Nat (4 * s.L1.toNat)) ∧
  s.work_ptr.toNat + align8Nat s.cec2_len.toNat + align8Nat (4 * s.I0.toNat) +
    align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
    align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat) ≤ ctxPtr.toNat

/-- Check that `s`'s dimensions and buffer bounds match `(d, hdr0, hdr1, rm)`. -/
@[expose] public def FdLayoutWf (s : FdCtxState) (ctxPtr : BitVec 64)
    (aig0Bs aig1Bs rmapBs : List UInt8) : Prop :=
  s.aig0_len.toNat = aig0Bs.length ∧
  s.aig1_len.toNat = aig1Bs.length ∧
  s.rmap_len.toNat = rmapBs.length ∧
  s.aig0_ptr ≠ 0#64 ∧ s.aig1_ptr ≠ 0#64 ∧
  s.aig0_ptr.toNat + s.aig0_len.toNat < 2 ^ 64 ∧
  s.aig1_ptr.toNat + s.aig1_len.toNat < 2 ^ 64 ∧
  (s.rmap_len ≠ 0#64 → s.rmap_ptr ≠ 0#64 ∧ s.rmap_ptr.toNat + s.rmap_len.toNat < 2 ^ 64) ∧
  s.work_ptr ≠ 0#64 ∧ s.work_ptr.toNat % 8 = 0 ∧
  s.work_ptr.toNat + s.work_cap.toNat < 2 ^ 64 ∧
  s.work_ptr.toNat ≤ ctxPtr.toNat ∧
  (ctxPtr.toNat + fdCtxBytesNat ≤ s.work_ptr.toNat + s.work_cap.toNat ∧ FdArenaPtrs s ctxPtr)

/-- Scratch-arena separation footprint between `work_ptr` and `ctxPtr`, leaving trailing
`FdCtx` and alignment padding explicit. -/
@[expose] public def fdArenaMem (s : FdCtxState) (ctxPtr : BitVec 64)
    (cec2Bs : List UInt8) (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) :
    Mem 64 → Prop :=
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  bytesMem s.work_ptr cec2Bs ⋆
  (region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
  (array (t := i32) s.pi_val piVal ⋆
  (region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
  (array (t := i32) s.remap1_latch r1Latch ⋆
  (region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
  (array (t := i32) s.lnxt0 lnxt0 ⋆
  (region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
  (array (t := i32) s.out0 out0 ⋆
  (region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
  (array (t := i32) s.lnxt1 lnxt1 ⋆
  (region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
  (array (t := i32) s.out1 out1 ⋆
  (region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
  (region (BitVec.ofNat 64 scrEnd) (ctxPtr.toNat - scrEnd) ⋆
  (fdCtxMem ctxPtr s ⋆
  region (ctxPtr + BitVec.ofNat 64 fdCtxBytesNat)
    (s.work_ptr.toNat + s.work_cap.toNat - (ctxPtr.toNat + fdCtxBytesNat)))))))))))))))))

end LeanQbe.T.Examples.Cec.FrontDoor.Spec
