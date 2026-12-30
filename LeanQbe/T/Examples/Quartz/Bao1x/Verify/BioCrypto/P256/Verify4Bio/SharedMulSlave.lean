/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.BlockKit

/-!
# Shared 2-Core Distributed Multiplier Slave (`P256.Verify4Bio.SharedMulSlave`)

Exact `CoreIoExec` proofs for `fe_mul_2c_slave` and `fe_mul_2c_nodisp_slave`, shared
instruction-for-instruction between:
- **Core 1** (`pc = 0x0218` / `0x0254`, `DIST_FIFO = F0`, `ACK = 0x80`), and
- **Core 3** (`pc = 0x0008` / `0x0044`, `DIST_FIFO = F1`, `ACK = 0x200`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_1Bio
  (getSReg setSReg isWritableSReg getSReg_setSReg_same getSReg_setSReg_ne readWords
   readWords_length imemAgreeOutside bv32_even_and_not1)
open Kraken.RISCV

@[expose] public section

/-! ## 1. Pure 5×8-Limb Product Specification (`slaveProdWords`) -/

noncomputable def slaveProdWords (aHi b : L32) : L32 :=
  natToWords32 13 (words32Nat aHi * words32Nat b)

theorem slaveProdWords_length (aHi b : L32) : (slaveProdWords aHi b).length = 13 :=
  natToWords32_length 13 _

theorem words32Nat_slaveProdWords {aHi b : L32} (ha : aHi.length = 5) (hb : b.length = 8) :
    words32Nat (slaveProdWords aHi b) = words32Nat aHi * words32Nat b := by
  unfold slaveProdWords
  rw [words32Nat_natToWords32]
  have h1 : words32Nat aHi < 2 ^ 160 := by simpa [ha] using words32Nat_lt aHi
  have h2 : words32Nat b < 2 ^ 256 := by simpa [hb] using words32Nat_lt b
  have h3 : words32Nat aHi * words32Nat b < 2 ^ 160 * 2 ^ 256 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have h4 : 2 ^ 160 * 2 ^ 256 = 2 ^ (32 * 13) := by decide
  exact Nat.mod_eq_of_lt (by lia)

/-- Core/FIFO/base/ack configuration for the two identical slave cores (`isC1 = true` for Core 1,
`isC1 = false` for Core 3). -/
def slaveCid (isC1 : Bool) : CoreId := if isC1 then 1 else 3
def slaveFid (isC1 : Bool) : FifoId := if isC1 then 0 else 1
def slaveBase (isC1 : Bool) : Nat := if isC1 then 0x0218 else 0x0008
def slaveAck (isC1 : Bool) : BitVec 24 := if isC1 then 0x80#24 else 0x200#24

/-! ## 2. Exact Straight-Line Block Decodings (Certified by `by decide` for C1 & C3) -/

noncomputable def dispEntryOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  let f := slaveFid isC1
  let ack : Int64 := if isC1 then 0x80 else 0x200
  [(b + 0x00, .imm .addi .x2 .x2 (-64), 2), (b + 0x02, .sw .x1 .x2 52, 2),
   (b + 0x04, .fifoPop .x8 f, 2), (b + 0x06, .fifoPop .x9 f, 2),
   (b + 0x08, .fifoPop .x3 f, 2), (b + 0x0a, .fifoPop .x4 f, 2),
   (b + 0x0c, .swFifo f .x2 48, 4), (b + 0x10, .swFifo f .x2 0, 4),
   (b + 0x14, .swFifo f .x2 4, 4), (b + 0x18, .swFifo f .x2 8, 4),
   (b + 0x1c, .swFifo f .x2 12, 4), (b + 0x20, .swFifo f .x2 16, 4),
   (b + 0x24, .swFifo f .x2 20, 4), (b + 0x28, .swFifo f .x2 24, 4),
   (b + 0x2c, .swFifo f .x2 28, 4), (b + 0x30, .imm .addi .x13 .x0 ack, 4),
   (b + 0x34, .evSet .x13, 2), (b + 0x36, .bin .add .x12 .x0 .x2, 2)]

noncomputable def nodispEntryOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  [(b + 0x3c, .imm .addi .x2 .x2 (-64), 2), (b + 0x3e, .sw .x1 .x2 52, 2),
   (b + 0x40, .lw .x8 .x11 12, 2), (b + 0x42, .lw .x9 .x11 16, 2),
   (b + 0x44, .lw .x13 .x11 20, 2), (b + 0x46, .bin .add .x3 .x0 .x13, 2),
   (b + 0x48, .lw .x4 .x11 24, 4), (b + 0x4c, .lw .x13 .x11 28, 4),
   (b + 0x50, .sw .x13 .x2 48, 4)]

noncomputable def bodyInitOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  [(b + 0x54, .imm .addi .x6 .x0 0, 2), (b + 0x56, .imm .addi .x7 .x0 0, 2),
   (b + 0x58, .imm .addi .x26 .x0 0, 2), (b + 0x5a, .imm .addi .x5 .x0 0, 2),
   (b + 0x5c, .sw .x12 .x2 56, 2), (b + 0x5e, .imm .addi .x27 .x0 4, 2)]

noncomputable def dwmacA0Ops (pc : Nat) (ai wDst cIn cOut : Reg) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .bin .mul .x13 ai .x10, 4), (pc + 0x04, .bin .mulhu cOut ai .x10, 4),
   (pc + 0x08, .bin .add .x13 .x13 cIn, 2), (pc + 0x0a, .bin .add wDst wDst .x13, 2),
   (pc + 0x0c, .bin .sltu .x15 .x13 cIn, 4), (pc + 0x10, .bin .sltu .x13 wDst .x13, 4),
   (pc + 0x14, .bin .add cOut cOut .x15, 2), (pc + 0x16, .bin .add cOut cOut .x13, 2)]

noncomputable def p1aBodyOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  let f := slaveFid isC1
  [(b + 0x60, .lw .x10 .x12 0, 4), (b + 0x64, .bin .mul .x13 .x8 .x10, 4),
   (b + 0x68, .bin .mulhu .x1 .x8 .x10, 4), (b + 0x6c, .bin .add .x13 .x13 .x6, 2),
   (b + 0x6e, .fifoPush f .x13, 2), (b + 0x70, .bin .sltu .x15 .x13 .x6, 4),
   (b + 0x74, .bin .add .x1 .x1 .x15, 4)] ++
  dwmacA0Ops (b + 0x78) .x9 .x7 .x1 .x14 ++
  dwmacA0Ops (b + 0x90) .x3 .x26 .x14 .x1 ++
  dwmacA0Ops (b + 0xa8) .x4 .x5 .x1 .x14 ++
  [(b + 0xc0, .bin .add .x6 .x0 .x7, 2), (b + 0xc2, .bin .add .x7 .x0 .x26, 2),
   (b + 0xc4, .bin .add .x26 .x0 .x5, 2), (b + 0xc6, .bin .add .x5 .x0 .x14, 2),
   (b + 0xc8, .imm .addi .x12 .x12 4, 2), (b + 0xca, .imm .addi .x27 .x27 (-1), 2)]

noncomputable def p1bInitOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  [(b + 0xd0, .imm .addi .x11 .x2 32, 4), (b + 0xd4, .imm .addi .x27 .x0 4, 2),
   (b + 0xd6, .nop, 2)]

noncomputable def p1bBodyOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  [(b + 0xd8, .lw .x10 .x12 0, 4), (b + 0xdc, .bin .mul .x13 .x8 .x10, 4),
   (b + 0xe0, .bin .mulhu .x1 .x8 .x10, 4), (b + 0xe4, .bin .add .x13 .x13 .x6, 2),
   (b + 0xe6, .sw .x13 .x11 0, 2), (b + 0xe8, .bin .sltu .x15 .x13 .x6, 4),
   (b + 0xec, .bin .add .x1 .x1 .x15, 4)] ++
  dwmacA0Ops (b + 0xf0) .x9 .x7 .x1 .x14 ++
  dwmacA0Ops (b + 0x108) .x3 .x26 .x14 .x1 ++
  dwmacA0Ops (b + 0x120) .x4 .x5 .x1 .x14 ++
  [(b + 0x138, .bin .add .x6 .x0 .x7, 2), (b + 0x13a, .bin .add .x7 .x0 .x26, 2),
   (b + 0x13c, .bin .add .x26 .x0 .x5, 2), (b + 0x13e, .bin .add .x5 .x0 .x14, 2),
   (b + 0x140, .imm .addi .x12 .x12 4, 2), (b + 0x142, .imm .addi .x11 .x11 4, 2),
   (b + 0x144, .imm .addi .x27 .x27 (-1), 2), (b + 0x146, .nop, 2)]

noncomputable def p2aInitOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  [(b + 0x14c, .lw .x8 .x2 48, 2), (b + 0x14e, .lw .x12 .x2 56, 2),
   (b + 0x150, .imm .addi .x1 .x0 0, 2), (b + 0x152, .imm .addi .x27 .x0 4, 2),
   (b + 0x154, .imm .addi .x3 .x2 32, 4)]

noncomputable def p2aBodyOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  let f := slaveFid isC1
  [(b + 0x158, .lw .x10 .x12 0, 2), (b + 0x15a, .imm .addi .x12 .x12 4, 2),
   (b + 0x15c, .lw .x14 .x3 0, 4), (b + 0x160, .bin .mul .x13 .x8 .x10, 4),
   (b + 0x164, .bin .mulhu .x15 .x8 .x10, 4), (b + 0x168, .bin .add .x13 .x13 .x14, 4),
   (b + 0x16c, .bin .sltu .x14 .x13 .x14, 4), (b + 0x170, .bin .add .x13 .x13 .x1, 4),
   (b + 0x174, .bin .sltu .x1 .x13 .x1, 4), (b + 0x178, .fifoPush f .x13, 2),
   (b + 0x17a, .bin .add .x15 .x15 .x14, 2), (b + 0x17c, .bin .add .x1 .x15 .x1, 4),
   (b + 0x180, .imm .addi .x3 .x3 4, 2), (b + 0x182, .imm .addi .x27 .x27 (-1), 2)]

noncomputable def row7RegOps (pc : Nat) (f : FifoId) (bOfs : Int64) (paReg : Reg) :
    List (Nat × MegaMiniOp × Nat) :=
  [(pc + 0x00, .lw .x10 .x12 bOfs, 4), (pc + 0x04, .bin .mul .x13 .x8 .x10, 4),
   (pc + 0x08, .bin .mulhu .x15 .x8 .x10, 4), (pc + 0x0c, .bin .add .x13 .x13 paReg, 4),
   (pc + 0x10, .bin .sltu .x14 .x13 paReg, 4), (pc + 0x14, .bin .add .x13 .x13 .x1, 4),
   (pc + 0x18, .bin .sltu .x1 .x13 .x1, 4), (pc + 0x1c, .fifoPush f .x13, 2),
   (pc + 0x1e, .bin .add .x15 .x15 .x14, 2), (pc + 0x20, .bin .add .x1 .x15 .x1, 4)]

noncomputable def p2bEpilogueOps (isC1 : Bool) : List (Nat × MegaMiniOp × Nat) :=
  let b := slaveBase isC1
  let f := slaveFid isC1
  row7RegOps (b + 0x188) f 0 .x6 ++ row7RegOps (b + 0x1ac) f 4 .x7 ++
  row7RegOps (b + 0x1d0) f 8 .x26 ++ row7RegOps (b + 0x1f4) f 12 .x5 ++
  [(b + 0x218, .fifoPush f .x1, 2), (b + 0x21a, .lw .x1 .x2 52, 2),
   (b + 0x21c, .imm .addi .x2 .x2 64, 2)]

theorem cert_dispEntry (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1) 18 = some (dispEntryOps isC1) := by
  cases isC1 <;> decide

theorem cert_dispJump (isC1 : Bool) :
    checkJalAt (slaveCid isC1) (slaveBase isC1 + 0x38) .x0 28 2 = true := by
  cases isC1 <;> decide

theorem cert_nodispEntry (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x3c) 9 = some (nodispEntryOps isC1) := by
  cases isC1 <;> decide

theorem cert_bodyInit (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x54) 6 = some (bodyInitOps isC1) := by
  cases isC1 <;> decide

theorem cert_p1aBody (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x60) 37 = some (p1aBodyOps isC1) := by
  cases isC1 <;> decide

theorem cert_p1aBr (isC1 : Bool) :
    checkBranchAt (slaveCid isC1) (slaveBase isC1 + 0xcc) 1 .x27 .x0 (-108) 4 = true := by
  cases isC1 <;> decide

theorem cert_p1bInit (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0xd0) 3 = some (p1bInitOps isC1) := by
  cases isC1 <;> decide

theorem cert_p1bBody (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0xd8) 39 = some (p1bBodyOps isC1) := by
  cases isC1 <;> decide

theorem cert_p1bBr (isC1 : Bool) :
    checkBranchAt (slaveCid isC1) (slaveBase isC1 + 0x148) 1 .x27 .x0 (-112) 4 = true := by
  cases isC1 <;> decide

theorem cert_p2aInit (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x14c) 5 = some (p2aInitOps isC1) := by
  cases isC1 <;> decide

theorem cert_p2aBody (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x158) 14 = some (p2aBodyOps isC1) := by
  cases isC1 <;> decide

theorem cert_p2aBr (isC1 : Bool) :
    checkBranchAt (slaveCid isC1) (slaveBase isC1 + 0x184) 1 .x27 .x0 (-44) 4 = true := by
  cases isC1 <;> decide

theorem cert_p2bEpilogue (isC1 : Bool) :
    decodeMegaBlock (slaveCid isC1) (slaveBase isC1 + 0x188) 43 = some (p2bEpilogueOps isC1) := by
  cases isC1 <;> decide

theorem cert_ret (isC1 : Bool) :
    checkJalrAt (slaveCid isC1) (slaveBase isC1 + 0x21e) .x1 = true := by
  cases isC1 <;> decide

/-! ## 3. Pure Arithmetic Step Functions for Pass 1 & Pass 2 -/

noncomputable def p1Step (a3 a4 a5 a6 bj t1 t2 x26 t0 : W32) :
    W32 × W32 × W32 × W32 × W32 :=
  let o0 := a3 * bj + t1
  let c0 := mulhu32 a3 bj + if o0.ult t1 then 1#32 else 0#32
  let s1 := a4 * bj + c0
  let t2' := t2 + s1
  let c1 := mulhu32 a4 bj + (if s1.ult c0 then 1#32 else 0#32) +
    (if t2'.ult s1 then 1#32 else 0#32)
  let s2 := a5 * bj + c1
  let x26' := x26 + s2
  let c2 := mulhu32 a5 bj + (if s2.ult c1 then 1#32 else 0#32) +
    (if x26'.ult s2 then 1#32 else 0#32)
  let s3 := a6 * bj + c2
  let t0' := t0 + s3
  let c3 := mulhu32 a6 bj + (if s3.ult c2 then 1#32 else 0#32) +
    (if t0'.ult s3 then 1#32 else 0#32)
  (o0, t2', x26', t0', c3)

private theorem p1Step_exact (a3 a4 a5 a6 bj t1 t2 x26 t0 : W32) :
    let (o0, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    o0.toNat + 2 ^ 32 * words32Nat [t1', t2', x26', t0'] =
      words32Nat [a3, a4, a5, a6] * bj.toNat + words32Nat [t1, t2, x26, t0] := by
  dsimp only [p1Step, words32Nat]
  let c0 := mulhu32 a3 bj + if (a3 * bj + t1).ult t1 then 1#32 else 0#32
  let s1 := a4 * bj + c0
  let c1 := mulhu32 a4 bj + (if s1.ult c0 then 1#32 else 0#32) +
    (if (t2 + s1).ult s1 then 1#32 else 0#32)
  let s2 := a5 * bj + c1
  let c2 := mulhu32 a5 bj + (if s2.ult c1 then 1#32 else 0#32) +
    (if (x26 + s2).ult s2 then 1#32 else 0#32)
  have h0 := head_mac32_exact a3 bj t1
  have h1 := dwmac32_exact a4 bj t2 c0
  have h2 := dwmac32_exact a5 bj x26 c1
  have h3 := dwmac32_exact a6 bj t0 c2
  dsimp only at h0 h1 h2 h3
  grind

noncomputable def p2Step (a7 bj pa cin : W32) : W32 × W32 :=
  let s1 := a7 * bj + pa
  let c1 := if s1.ult pa then 1#32 else 0#32
  let lo := s1 + cin
  let c2 := if lo.ult cin then 1#32 else 0#32
  (lo, mulhu32 a7 bj + c1 + c2)

private theorem p2Step_exact (a7 bj pa cin : W32) :
    let (lo, cout) := p2Step a7 bj pa cin
    lo.toNat + cout.toNat * 2 ^ 32 = a7.toNat * bj.toNat + pa.toNat + cin.toNat :=
  row7_mac32_exact a7 bj pa cin

noncomputable def p1Run (a3 a4 a5 a6 : W32) :
    L32 → W32 × W32 × W32 × W32 → L32 × (W32 × W32 × W32 × W32)
  | [], st => ([], st)
  | bj :: rest, (t1, t2, x26, t0) =>
    let (o, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    let (os, st') := p1Run a3 a4 a5 a6 rest (t1', t2', x26', t0')
    (o :: os, st')

private theorem p1Run_exact (a3 a4 a5 a6 : W32) (bs : L32) (t1 t2 x26 t0 : W32) :
    let (os, (t1', t2', x26', t0')) := p1Run a3 a4 a5 a6 bs (t1, t2, x26, t0)
    os.length = bs.length ∧
    words32Nat (os ++ [t1', t2', x26', t0']) =
      words32Nat [a3, a4, a5, a6] * words32Nat bs + words32Nat [t1, t2, x26, t0] := by
  induction bs generalizing t1 t2 x26 t0 with
  | nil => simp [p1Run, words32Nat]
  | cons bj rest ih =>
    dsimp only [p1Run]
    have hs := p1Step_exact a3 a4 a5 a6 bj t1 t2 x26 t0
    rcases hst : p1Step a3 a4 a5 a6 bj t1 t2 x26 t0 with ⟨o, t1', t2', x26', t0'⟩
    rw [hst] at hs
    dsimp only at hs
    have ihr := ih t1' t2' x26' t0'
    rcases hrun : p1Run a3 a4 a5 a6 rest (t1', t2', x26', t0') with ⟨os, ⟨r1, r2, r3, r4⟩⟩
    rw [hrun] at ihr
    dsimp only at ihr ⊢
    refine ⟨by simp [ihr.1], ?_⟩
    rw [List.cons_append, words32Nat_cons, ihr.2, Nat.mul_add, ← Nat.add_assoc,
      Nat.add_comm o.toNat, Nat.add_assoc, hs,
      show words32Nat (bj :: rest) = bj.toNat + 2 ^ 32 * words32Nat rest from rfl,
      Nat.mul_add, Nat.mul_left_comm]
    lia

noncomputable def p2Run (a7 : W32) : L32 → L32 → W32 → L32 × W32
  | [], _, cin => ([], cin)
  | _, [], cin => ([], cin)
  | bj :: bs, pa :: pas, cin =>
    let (lo, cout) := p2Step a7 bj pa cin
    let (los, cfin) := p2Run a7 bs pas cout
    (lo :: los, cfin)

private theorem p2Run_exact (a7 : W32) (bs pas : L32) (hl : bs.length = pas.length) (cin : W32) :
    let (los, cfin) := p2Run a7 bs pas cin
    los.length = bs.length ∧
    words32Nat (los ++ [cfin]) = a7.toNat * words32Nat bs + words32Nat pas + cin.toNat := by
  induction bs generalizing pas cin with
  | nil =>
    cases pas with
    | nil => simp [p2Run, words32Nat]
    | cons _ _ => cases hl
  | cons bj bs' ih =>
    cases pas with
    | nil => cases hl
    | cons pa pas' =>
      dsimp only [p2Run]
      have hs := p2Step_exact a7 bj pa cin
      rcases hst : p2Step a7 bj pa cin with ⟨lo, cout⟩
      rw [hst] at hs
      dsimp only at hs
      have ihr := ih pas' (Nat.succ.inj hl) cout
      rcases hrun : p2Run a7 bs' pas' cout with ⟨los, cfin⟩
      rw [hrun] at ihr
      dsimp only at ihr ⊢
      refine ⟨by simp [ihr.1], ?_⟩
      simp only [List.cons_append, words32Nat_cons]
      grind

theorem slave_full_eq (a3 a4 a5 a6 a7 : W32) (b : L32) (hb : b.length = 8) :
    let bLo := b.take 4
    let bHi := b.drop 4
    let (paLo, stMid) := p1Run a3 a4 a5 a6 bLo (0#32, 0#32, 0#32, 0#32)
    let (paHi, (t1, t2, x26, t0)) := p1Run a3 a4 a5 a6 bHi stMid
    let (p2Lo, cMid) := p2Run a7 bLo paHi 0#32
    let (p2Hi, cFin) := p2Run a7 bHi [t1, t2, x26, t0] cMid
    paLo ++ p2Lo ++ p2Hi ++ [cFin] = slaveProdWords [a3, a4, a5, a6, a7] b := by
  dsimp only
  have h1 := p1Run_exact a3 a4 a5 a6 (b.take 4) 0#32 0#32 0#32 0#32
  rcases hr1 : p1Run a3 a4 a5 a6 (b.take 4) (0#32, 0#32, 0#32, 0#32) with ⟨paLo, ⟨m1, m2, m3, m4⟩⟩
  rw [hr1] at h1
  dsimp only at h1
  have h2 := p1Run_exact a3 a4 a5 a6 (b.drop 4) m1 m2 m3 m4
  rcases hr2 : p1Run a3 a4 a5 a6 (b.drop 4) (m1, m2, m3, m4) with ⟨paHi, ⟨t1, t2, x26, t0⟩⟩
  rw [hr2] at h2
  dsimp only at h2
  have hbLoL : (b.take 4).length = 4 := by simp [hb]
  have hbHiL : (b.drop 4).length = 4 := by simp [hb]
  have h3 := p2Run_exact a7 (b.take 4) paHi (by lia) 0#32
  rcases hr3 : p2Run a7 (b.take 4) paHi 0#32 with ⟨p2Lo, cMid⟩
  rw [hr3] at h3
  dsimp only at h3
  have h4 := p2Run_exact a7 (b.drop 4) [t1, t2, x26, t0] (by simp [hbHiL]) cMid
  rcases hr4 : p2Run a7 (b.drop 4) [t1, t2, x26, t0] cMid with ⟨p2Hi, cFin⟩
  rw [hr4] at h4
  dsimp only at h4
  apply words32Nat_inj
  · simp [h1.1, h3.1, h4.1, hbLoL, hbHiL, slaveProdWords_length]
  · rw [words32Nat_slaveProdWords (by rfl) hb]
    have hbSplit : words32Nat b = words32Nat (b.take 4) + 2 ^ 128 * words32Nat (b.drop 4) := by
      have h := words32Nat_append (b.take 4) (b.drop 4)
      rw [List.take_append_drop, hbLoL] at h
      exact h
    have haSplit : words32Nat [a3, a4, a5, a6, a7] =
        words32Nat [a3, a4, a5, a6] + 2 ^ 128 * a7.toNat := by
      simp [words32Nat]
      grind
    rw [words32Nat_append, words32Nat_append, words32Nat_append, hbSplit, haSplit]
    rw [words32Nat_append] at h1 h2 h3 h4
    simp only [h1.1, h2.1, h3.1, h4.1, hbLoL, hbHiL, List.length_append] at h1 h2 h3 h4 ⊢
    have h256 : 2 ^ (32 * (4 + 4)) = 2 ^ 128 * 2 ^ 128 := by decide
    have h384 : 2 ^ (32 * (4 + 4 + 4)) = 2 ^ 128 * (2 ^ 128 * 2 ^ 128) := by decide
    simp only [show 32 * 4 = 128 from rfl, h256, h384, words32Nat_cons,
      words32Nat_nil] at h1 h2 h3 h4 ⊢
    grind

/-! ## 4. Linear Micro-Block Evaluators (`stepC` / `stepPc`) -/

@[irreducible] private noncomputable def stepC (c : CSt) (rd : Reg) (v : W32) (sz : Nat) : CSt :=
  { setSReg c rd v with pc := c.pc + w32 sz }
@[irreducible] private noncomputable def stepPc (c : CSt) (sz : Nat) : CSt :=
  { c with pc := c.pc + w32 sz }

private theorem getSReg_stepC_same (c : CSt) {r : Reg} (hw : isWritableSReg r = true)
    (v : W32) (sz : Nat) : getSReg (stepC c r v sz) r = v := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_same c hw v]

private theorem getSReg_stepC_ne (c : CSt) {r1 r2 : Reg} (hne : r1 ≠ r2)
    (v : W32) (sz : Nat) : getSReg (stepC c r2 v sz) r1 = getSReg c r1 := by
  unfold stepC
  rw [getSReg_with_pc, getSReg_setSReg_ne c (Ne.symm hne) v]

private theorem getSReg_stepC_ne' (c : CSt) {r1 r2 : Reg} (hne : (r1 != r2) = true)
    (v : W32) (sz : Nat) : getSReg (stepC c r2 v sz) r1 = getSReg c r1 :=
  getSReg_stepC_ne c (reg_bne_ne hne) v sz

private theorem getSReg_stepC_ne_last {c : CSt} {r1 r2 : Reg} {v v' : W32} {sz : Nat}
    (hne : r1 ≠ r2) (h : getSReg c r1 = v') : getSReg (stepC c r2 v sz) r1 = v' :=
  (getSReg_stepC_ne c hne v sz).trans h

private theorem getSReg_stepPc (c : CSt) (r : Reg) (sz : Nat) :
    getSReg (stepPc c sz) r = getSReg c r := by
  unfold stepPc
  exact getSReg_with_pc c _ r

private def isPureMegaOp : MegaMiniOp → Bool
  | .bin _ _ _ _ | .imm _ _ _ _ | .nop | .fifoPush _ _ => true
  | _ => false

private theorem pre_of_all_pure {cid : CoreId} {ops : List (Nat × MegaMiniOp × Nat)}
    (h : ops.all (fun p => isPureMegaOp p.2.1) = true) :
    ∀ c im pops, MegaBlockPre cid ops c im pops := by
  induction ops with
  | nil =>
    intro _ _ _
    trivial
  | cons hd tl ih =>
    intro c im pops
    rcases hd with ⟨pc, op, sz⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases op with
    | bin _ _ _ _ | imm _ _ _ _ | nop | fifoPush _ _ => exact ⟨trivial, ih h.2 _ _ _⟩
    | _ => cases h.1
private theorem pre_step_lw {cid : CoreId} {pc sz : Nat} {rd base : Reg} {ofs : Int64}
    {ofs32 : W32} {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32}
    {bv v : W32} (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hloc : isLocalWordAddr (bv + ofs32))
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v)
    (hrest : MegaBlockPre cid rest (stepC c rd v sz) im pops) :
    MegaBlockPre cid ((pc, .lw rd base ofs, sz) :: rest) c im pops := by
  refine ⟨?_, ?_⟩
  · change isLocalWordAddr (getSReg c base + ofs.toBitVec.setWidth 32)
    rw [hb, hofs]
    exact hloc
  · unfold stepC at hrest
    change MegaBlockPre cid rest
      { setSReg c rd (im.readWord ((getSReg c base + ofs.toBitVec.setWidth 32).extractLsb' 2 10))
        with pc := c.pc + w32 sz } im pops
    rw [hb, hofs, hv]
    exact hrest

private theorem eval_step_bin {pc sz : Nat} {bop : MegaBinOp} {rd rs1 rs2 : Reg}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {v1 v2 : W32}
    (h1 : getSReg c rs1 = v1) (h2 : getSReg c rs2 = v2) :
    evalMegaBlock ((pc, .bin bop rd rs1 rs2, sz) :: rest) c im pops =
      let r := evalMegaBlock rest (stepC c rd (evalMegaBinOp bop v1 v2) sz) im pops
      (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2) := by
  subst h1 h2
  unfold stepC
  rfl

private theorem eval_step_imm {pc sz : Nat} {iop : MegaImmOp} {rd rs1 : Reg} {imm : Int64}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {v1 : W32}
    (h1 : getSReg c rs1 = v1) :
    evalMegaBlock ((pc, .imm iop rd rs1 imm, sz) :: rest) c im pops =
      let r := evalMegaBlock rest (stepC c rd (evalMegaImmOp c.pc iop v1 imm) sz) im pops
      (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2) := by
  subst h1
  unfold stepC
  rfl

private theorem eval_step_lw {pc sz : Nat} {rd base : Reg} {ofs : Int64} {ofs32 : W32}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {bv v : W32}
    (hb : getSReg c base = bv) (hofs : ofs.toBitVec.setWidth 32 = ofs32)
    (hv : im.readWord ((bv + ofs32).extractLsb' 2 10) = v) :
    evalMegaBlock ((pc, .lw rd base ofs, sz) :: rest) c im pops =
      let r := evalMegaBlock rest (stepC c rd v sz) im pops
      (r.1, r.2.1, r.2.2.1, (w32 pc, .pure) :: r.2.2.2) := by
  subst hb hofs hv
  unfold stepC
  rfl

private theorem eval_step_push {pc sz : Nat} {f : FifoId} {rs : Reg}
    {rest : List (Nat × MegaMiniOp × Nat)} {c : CSt} {im : Imem} {pops : L32} {v : W32}
    (h1 : getSReg c rs = v) :
    evalMegaBlock ((pc, .fifoPush f rs, sz) :: rest) c im pops =
      let r := evalMegaBlock rest (stepPc c sz) im pops
      (r.1, r.2.1, r.2.2.1, (w32 pc, .fifoPush f v) :: r.2.2.2) := by
  subst h1
  unfold stepPc
  rfl

private theorem eval_nil (c : CSt) (im : Imem) (pops : L32) :
    evalMegaBlock [] c im pops = (c, im, pops, []) := rfl

local macro "sreg" : tactic =>
  `(tactic| repeat first
    | apply (getSReg_stepPc _ _ _).trans
    | apply (getSReg_stepC_ne' _ rfl _ _).trans
    | (apply getSReg_stepC_ne_last; focus (first | assumption | (apply Ne.symm; assumption)))
    | exact getSReg_stepC_same _ rfl _ _
    | (apply getSReg_stepC_same; focus assumption)
    | exact (rfl : getSReg _ .x0 = 0#32)
    | assumption
    | rfl)

local macro "sframe" : tactic =>
  `(tactic| (repeat first
    | apply (getSReg_stepPc _ _ _).trans
    | (apply getSReg_stepC_ne_last; focus assumption)) <;> rfl)

local macro "msteps" : tactic =>
  `(tactic| repeat first
    | rw [eval_step_bin (by sreg) (by sreg)]
    | rw [eval_step_imm (by sreg)]
    | rw [eval_step_push (by sreg)])

private theorem w32_add_w32 (a b : Nat) : w32 a + w32 b = w32 (a + b) :=
  BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])

private theorem blk_pc {ops : List (Nat × MegaMiniOp × Nat)} {c0 : CSt} {im0 : Imem} {pops : L32}
    {pc n : Nat} (hpc : c0.pc = w32 pc) (hsz : blockBytes ops = n) :
    (evalMegaBlock ops c0 im0 pops).1.pc = w32 (pc + n) := by
  rw [evalMegaBlock_pc, hpc, hsz, w32_add_w32]

theorem bv32_add_neg1 (k : Nat) (hk : 1 ≤ k) (hlt : k < 2 ^ 32) :
    w32 k + (-1 : Int64).toBitVec.setWidth 32 = w32 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (-1 : Int64).toBitVec.setWidth 32 = w32 (2 ^ 32 - 1) from by decide,
    bv32_sub_toNat_of_le (by simp [BitVec.toNat_ofNat]; lia)]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by lia : k - 1 < 2 ^ 32)]

theorem slave_pc_even (isC1 : Bool) (off : Nat) (he : off % 2 = 0) (hl : off < 0x300) :
    w32 (slaveBase isC1 + off) &&& ~~~1#32 = w32 (slaveBase isC1 + off) := by
  apply bv32_even_and_not1 <;> cases isC1 <;> simp [slaveBase] <;> lia

theorem eval_dwmacA0 (cid : CoreId) (pc : Nat) (ai wDst cIn cOut : Reg)
    (c0 : CSt) (im0 : Imem) (pops : L32)
    (h1 : ai ≠ .x13 ∧ ai ≠ .x15 ∧ ai ≠ wDst ∧ ai ≠ cOut)
    (h2 : wDst ≠ .x13 ∧ wDst ≠ .x15 ∧ wDst ≠ cIn ∧ wDst ≠ cOut)
    (h3 : cIn ≠ .x13 ∧ cIn ≠ .x15 ∧ cIn ≠ cOut)
    (h4 : cOut ≠ .x13 ∧ cOut ≠ .x15 ∧ Reg.x10 ≠ .x13 ∧ Reg.x10 ≠ .x15 ∧
      Reg.x10 ≠ wDst ∧ Reg.x10 ≠ cOut)
    (hwW : isWritableSReg wDst = true) (hwC : isWritableSReg cOut = true)
    (hpc : c0.pc = w32 pc) :
    MegaBlockPre cid (dwmacA0Ops pc ai wDst cIn cOut) c0 im0 pops ∧
    let r := evalMegaBlock (dwmacA0Ops pc ai wDst cIn cOut) c0 im0 pops
    let vAi := getSReg c0 ai
    let vBj := getSReg c0 .x10
    let vW := getSReg c0 wDst
    let vCi := getSReg c0 cIn
    let s1 := vAi * vBj + vCi
    let lo := vW + s1
    let cout := mulhu32 vAi vBj + (if s1.ult vCi then 1#32 else 0#32) +
      (if lo.ult s1 then 1#32 else 0#32)
    r.1.pc = w32 (pc + 24) ∧ r.2.1 = im0 ∧ r.2.2.1 = pops ∧ commProj r.2.2.2 = [] ∧
    getSReg r.1 wDst = lo ∧ getSReg r.1 cOut = cout ∧
    ∀ reg, reg ≠ .x13 → reg ≠ .x15 → reg ≠ wDst → reg ≠ cOut →
      getSReg r.1 reg = getSReg c0 reg := by
  rcases h1 with ⟨ha13, ha15, haw, hac⟩
  rcases h2 with ⟨hw13, hw15, hwci, hwco⟩
  rcases h3 with ⟨hci13, hci15, hcico⟩
  rcases h4 with ⟨hco13, hco15, h1013, h1015, h10w, h10c⟩
  let vAi := getSReg c0 ai
  let vBj := getSReg c0 .x10
  let vW := getSReg c0 wDst
  let vCi := getSReg c0 cIn
  let s1 := vAi * vBj + vCi
  let lo := vW + s1
  let k1 : W32 := if s1.ult vCi then 1#32 else 0#32
  let k2 : W32 := if lo.ult s1 then 1#32 else 0#32
  let cout := mulhu32 vAi vBj + k1 + k2
  have hev : evalMegaBlock (dwmacA0Ops pc ai wDst cIn cOut) c0 im0 pops =
      (stepC (stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x13 (vAi * vBj) 4)
        cOut (mulhu32 vAi vBj) 4) .x13 s1 2) wDst lo 2) .x15 k1 4) .x13 k2 4)
        cOut (mulhu32 vAi vBj + k1) 2) cOut cout 2,
       im0, pops,
       [(w32 (pc + 0x00), .pure), (w32 (pc + 0x04), .pure), (w32 (pc + 0x08), .pure),
        (w32 (pc + 0x0a), .pure), (w32 (pc + 0x0c), .pure), (w32 (pc + 0x10), .pure),
        (w32 (pc + 0x14), .pure), (w32 (pc + 0x16), .pure)]) := by
    dsimp only [dwmacA0Ops]
    msteps
    rw [eval_nil]
    rfl
  refine ⟨pre_of_all_pure rfl _ _ _, blk_pc hpc rfl, ?_, ?_, ?_, ?_, ?_,
    fun reg hr13 hr15 hrW hrC => ?_⟩
  · rw [hev]
  · rw [hev]
  · rw [hev]
    rfl
  · rw [hev]
    sreg
  · rw [hev]
    sreg
  · rw [hev]
    sframe

theorem eval_row7Reg (cid : CoreId) (pc : Nat) (f : FifoId) (bOfs : Int64) (paReg : Reg)
    (c0 : CSt) (im0 : Imem) (pops : L32) (a7 bj pa cin bPtr : W32)
    (hpa : paReg ≠ .x10 ∧ paReg ≠ .x13 ∧ paReg ≠ .x14 ∧ paReg ≠ .x15 ∧ paReg ≠ .x1)
    (hpc : c0.pc = w32 pc) (hs0 : getSReg c0 .x8 = a7) (ha2 : getSReg c0 .x12 = bPtr)
    (hpaV : getSReg c0 paReg = pa) (hra : getSReg c0 .x1 = cin)
    (hloc : isLocalWordAddr (bPtr + bOfs.toBitVec.setWidth 32))
    (hbj : im0.readWord ((bPtr + bOfs.toBitVec.setWidth 32).extractLsb' 2 10) = bj) :
    MegaBlockPre cid (row7RegOps pc f bOfs paReg) c0 im0 pops ∧
    let r := evalMegaBlock (row7RegOps pc f bOfs paReg) c0 im0 pops
    let (lo, cout) := p2Step a7 bj pa cin
    r.1.pc = w32 (pc + 36) ∧ r.2.1 = im0 ∧ r.2.2.1 = pops ∧
    commProj r.2.2.2 = [.fifoPush f lo] ∧
    getSReg r.1 .x1 = cout ∧
    ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x1 →
      getSReg r.1 reg = getSReg c0 reg := by
  rcases hpa with ⟨hp10, hp13, hp14, hp15, hp1⟩
  let s1 := a7 * bj + pa
  let c1 : W32 := if s1.ult pa then 1#32 else 0#32
  let lo := s1 + cin
  let c2 : W32 := if lo.ult cin then 1#32 else 0#32
  let cout := mulhu32 a7 bj + c1 + c2
  have hev : evalMegaBlock (row7RegOps pc f bOfs paReg) c0 im0 pops =
      (stepC (stepC (stepPc (stepC (stepC (stepC (stepC (stepC (stepC (stepC c0 .x10 bj 4)
        .x13 (a7 * bj) 4) .x15 (mulhu32 a7 bj) 4) .x13 s1 4) .x14 c1 4)
        .x13 lo 4) .x1 c2 4) 2) .x15 (mulhu32 a7 bj + c1) 2) .x1 cout 4,
       im0, pops,
       [(w32 (pc + 0x00), .pure), (w32 (pc + 0x04), .pure), (w32 (pc + 0x08), .pure),
        (w32 (pc + 0x0c), .pure), (w32 (pc + 0x10), .pure), (w32 (pc + 0x14), .pure),
        (w32 (pc + 0x18), .pure), (w32 (pc + 0x1c), .fifoPush f lo),
        (w32 (pc + 0x1e), .pure), (w32 (pc + 0x20), .pure)]) := by
    dsimp only [row7RegOps]
    rw [eval_step_lw ha2 rfl hbj]
    msteps
    rw [eval_nil]
    rfl
  refine ⟨pre_step_lw ha2 rfl hloc hbj (pre_of_all_pure rfl _ _ _),
    blk_pc hpc rfl, ?_, ?_, ?_, ?_, fun reg hr10 hr13 hr14 hr15 hr1 => ?_⟩
  · rw [hev]
  · rw [hev]
  · rw [hev]
    rfl
  · rw [hev]
    sreg
  · rw [hev]
    sframe

theorem eval_p1Dwmac3 (cid : CoreId) (pc : Nat) (c0 : CSt) (im0 : Imem) (pops : L32)
    (a4 a5 a6 bj t2 x26 t0 c0In : W32)
    (hpc : c0.pc = w32 pc)
    (hs1 : getSReg c0 .x9 = a4) (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ha0 : getSReg c0 .x10 = bj) (ht2 : getSReg c0 .x7 = t2) (hx26 : getSReg c0 .x26 = x26)
    (ht0 : getSReg c0 .x5 = t0) (hra : getSReg c0 .x1 = c0In) :
    let ops := dwmacA0Ops pc .x9 .x7 .x1 .x14 ++ dwmacA0Ops (pc + 24) .x3 .x26 .x14 .x1 ++
      dwmacA0Ops (pc + 48) .x4 .x5 .x1 .x14
    MegaBlockPre cid ops c0 im0 pops ∧
    let r := evalMegaBlock ops c0 im0 pops
    let s1 := a4 * bj + c0In
    let t2' := t2 + s1
    let c1 := mulhu32 a4 bj + (if s1.ult c0In then 1#32 else 0#32) +
      (if t2'.ult s1 then 1#32 else 0#32)
    let s2 := a5 * bj + c1
    let x26' := x26 + s2
    let c2 := mulhu32 a5 bj + (if s2.ult c1 then 1#32 else 0#32) +
      (if x26'.ult s2 then 1#32 else 0#32)
    let s3 := a6 * bj + c2
    let t0' := t0 + s3
    let c3 := mulhu32 a6 bj + (if s3.ult c2 then 1#32 else 0#32) +
      (if t0'.ult s3 then 1#32 else 0#32)
    r.1.pc = w32 (pc + 72) ∧ r.2.1 = im0 ∧ r.2.2.1 = pops ∧ commProj r.2.2.2 = [] ∧
    getSReg r.1 .x7 = t2' ∧ getSReg r.1 .x26 = x26' ∧ getSReg r.1 .x5 = t0' ∧
    getSReg r.1 .x14 = c3 ∧
    ∀ reg, reg ≠ .x13 → reg ≠ .x15 → reg ≠ .x7 → reg ≠ .x26 → reg ≠ .x5 →
      reg ≠ .x1 → reg ≠ .x14 → getSReg r.1 reg = getSReg c0 reg := by
  obtain ⟨hp1, hpc1, him1, hpo1, hcm1, hw1, hc1, hfr1⟩ :=
    eval_dwmacA0 cid pc .x9 .x7 .x1 .x14 c0 im0 pops (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hpc
  let r1 := evalMegaBlock (dwmacA0Ops pc .x9 .x7 .x1 .x14) c0 im0 pops
  obtain ⟨hp2, hpc2, him2, hpo2, hcm2, hw2, hc2, hfr2⟩ :=
    eval_dwmacA0 cid (pc + 24) .x3 .x26 .x14 .x1 r1.1 r1.2.1 r1.2.2.1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1
  let r2 := evalMegaBlock (dwmacA0Ops (pc + 24) .x3 .x26 .x14 .x1) r1.1 r1.2.1 r1.2.2.1
  obtain ⟨hp3, hpc3, him3, hpo3, hcm3, hw3, hc3, hfr3⟩ :=
    eval_dwmacA0 cid (pc + 48) .x4 .x5 .x1 .x14 r2.1 r2.2.1 r2.2.2.1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc2
  have hpre : MegaBlockPre cid ((dwmacA0Ops pc .x9 .x7 .x1 .x14 ++
      dwmacA0Ops (pc + 24) .x3 .x26 .x14 .x1) ++
      dwmacA0Ops (pc + 48) .x4 .x5 .x1 .x14) c0 im0 pops := by
    rw [megaBlockPre_append, megaBlockPre_append, evalMegaBlock_append]
    exact ⟨⟨hp1, hp2⟩, hp3⟩
  refine ⟨hpre, ?_⟩
  rw [evalMegaBlock_append, evalMegaBlock_append]
  dsimp only
  have h10_1 := (hfr1 .x10 (by decide) (by decide) (by decide) (by decide)).trans ha0
  have h10_2 := (hfr2 .x10 (by decide) (by decide) (by decide) (by decide)).trans h10_1
  have h3_1 := (hfr1 .x3 (by decide) (by decide) (by decide) (by decide)).trans hgp
  have h4_1 := (hfr1 .x4 (by decide) (by decide) (by decide) (by decide)).trans htp
  have h4_2 := (hfr2 .x4 (by decide) (by decide) (by decide) (by decide)).trans h4_1
  have h26_1 := (hfr1 .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26
  have h5_1 := (hfr1 .x5 (by decide) (by decide) (by decide) (by decide)).trans ht0
  have h5_2 := (hfr2 .x5 (by decide) (by decide) (by decide) (by decide)).trans h5_1
  rw [hs1, ha0, ht2, hra] at hw1 hc1
  rw [h3_1, h10_1, h26_1, hc1] at hw2 hc2
  rw [h4_2, h10_2, h5_2, hc2] at hw3 hc3
  refine ⟨by rw [hpc3, show pc + 48 + 24 = pc + 72 by lia],
    him3.trans (him2.trans him1), hpo3.trans (hpo2.trans hpo1),
    by
      rw [commProj_append, commProj_append, hcm1, hcm2, hcm3]
      rfl,
    (hfr3 .x7 (by decide) (by decide) (by decide) (by decide)).trans
      ((hfr2 .x7 (by decide) (by decide) (by decide) (by decide)).trans hw1),
    (hfr3 .x26 (by decide) (by decide) (by decide) (by decide)).trans hw2,
    hw3, hc3, fun reg h13 h15 h7 h26 h5 h1 h14 => by
      rw [hfr3 reg h13 h15 h5 h14, hfr2 reg h13 h15 h26 h1, hfr1 reg h13 h15 h7 h14]⟩

theorem eval_p1a_tail (cid : CoreId) (pc : Nat) (c0 : CSt) (im0 : Imem) (pops : L32)
    (bPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hpc : c0.pc = w32 pc)
    (ha2 : getSReg c0 .x12 = bPtr) (hx27 : getSReg c0 .x27 = w32 k) :
    let tail : List (Nat × MegaMiniOp × Nat) :=
      [(pc, .bin .add .x6 .x0 .x7, 2), (pc + 2, .bin .add .x7 .x0 .x26, 2),
       (pc + 4, .bin .add .x26 .x0 .x5, 2), (pc + 6, .bin .add .x5 .x0 .x14, 2),
       (pc + 8, .imm .addi .x12 .x12 4, 2), (pc + 10, .imm .addi .x27 .x27 (-1), 2)]
    MegaBlockPre cid tail c0 im0 pops ∧
    let r := evalMegaBlock tail c0 im0 pops
    r.1.pc = w32 (pc + 12) ∧ r.2.1 = im0 ∧ r.2.2.1 = pops ∧ commProj r.2.2.2 = [] ∧
    getSReg r.1 .x6 = getSReg c0 .x7 ∧ getSReg r.1 .x7 = getSReg c0 .x26 ∧
    getSReg r.1 .x26 = getSReg c0 .x5 ∧ getSReg r.1 .x5 = getSReg c0 .x14 ∧
    getSReg r.1 .x12 = bPtr + 4#32 ∧ getSReg r.1 .x27 = w32 (k - 1) ∧
    ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x26 → reg ≠ .x5 → reg ≠ .x12 → reg ≠ .x27 →
      getSReg r.1 reg = getSReg c0 reg := by
  let tail : List (Nat × MegaMiniOp × Nat) :=
    [(pc, .bin .add .x6 .x0 .x7, 2), (pc + 2, .bin .add .x7 .x0 .x26, 2),
     (pc + 4, .bin .add .x26 .x0 .x5, 2), (pc + 6, .bin .add .x5 .x0 .x14, 2),
     (pc + 8, .imm .addi .x12 .x12 4, 2), (pc + 10, .imm .addi .x27 .x27 (-1), 2)]
  have hev : evalMegaBlock tail c0 im0 pops =
      (stepC (stepC (stepC (stepC (stepC (stepC c0 .x6 (0#32 + getSReg c0 .x7) 2)
        .x7 (0#32 + getSReg c0 .x26) 2) .x26 (0#32 + getSReg c0 .x5) 2)
        .x5 (0#32 + getSReg c0 .x14) 2) .x12 (bPtr + (4 : Int64).toBitVec.setWidth 32) 2)
        .x27 (w32 k + (-1 : Int64).toBitVec.setWidth 32) 2,
       im0, pops,
       [(w32 pc, .pure), (w32 (pc + 2), .pure), (w32 (pc + 4), .pure),
        (w32 (pc + 6), .pure), (w32 (pc + 8), .pure), (w32 (pc + 10), .pure)]) := by
    dsimp only [tail]
    msteps
    rw [eval_nil]
    rfl
  refine ⟨pre_of_all_pure rfl _ _ _, blk_pc hpc rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun reg h6 h7 h26 h5 h12 h27 => ?_⟩
  · rw [hev]
  · rw [hev]
  · rw [hev]
    rfl
  · rw [hev]
    rw [show getSReg _ .x6 = 0#32 + getSReg c0 .x7 by sreg, BitVec.zero_add]
  · rw [hev]
    rw [show getSReg _ .x7 = 0#32 + getSReg c0 .x26 by sreg, BitVec.zero_add]
  · rw [hev]
    rw [show getSReg _ .x26 = 0#32 + getSReg c0 .x5 by sreg, BitVec.zero_add]
  · rw [hev]
    rw [show getSReg _ .x5 = 0#32 + getSReg c0 .x14 by sreg, BitVec.zero_add]
  · rw [hev]
    rw [show getSReg _ .x12 = bPtr + (4 : Int64).toBitVec.setWidth 32 by sreg, i64w 4 4#32]
  · rw [hev]
    rw [show getSReg _ .x27 = w32 k + (-1 : Int64).toBitVec.setWidth 32 by sreg,
      bv32_add_neg1 k hk1 (by lia)]
  · rw [hev]
    sframe

theorem eval_p1a_body (isC1 : Bool) (c0 : CSt) (im0 : Imem)
    (a3 a4 a5 a6 bj t1 t2 x26 t0 bPtr : W32) (k : Nat) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : c0.pc = w32 (slaveBase isC1 + 0x60))
    (hs0 : getSReg c0 .x8 = a3) (hs1 : getSReg c0 .x9 = a4)
    (hgp : getSReg c0 .x3 = a5) (htp : getSReg c0 .x4 = a6)
    (ht1 : getSReg c0 .x6 = t1) (ht2 : getSReg c0 .x7 = t2)
    (hx26 : getSReg c0 .x26 = x26) (ht0 : getSReg c0 .x5 = t0)
    (ha2 : getSReg c0 .x12 = bPtr) (hx27 : getSReg c0 .x27 = w32 k)
    (hbLoc : isLocalWordAddr bPtr) (hbVal : im0.readWord (bPtr.extractLsb' 2 10) = bj) :
    MegaBlockPre (slaveCid isC1) (p1aBodyOps isC1) c0 im0 [] ∧
    let r := evalMegaBlock (p1aBodyOps isC1) c0 im0 []
    let (o0, t1', t2', x26', t0') := p1Step a3 a4 a5 a6 bj t1 t2 x26 t0
    r.1.pc = w32 (slaveBase isC1 + 0xcc) ∧ r.2.1 = im0 ∧
    commProj r.2.2.2 = [.fifoPush (slaveFid isC1) o0] ∧
    getSReg r.1 .x2 = getSReg c0 .x2 ∧
    getSReg r.1 .x8 = a3 ∧ getSReg r.1 .x9 = a4 ∧
    getSReg r.1 .x3 = a5 ∧ getSReg r.1 .x4 = a6 ∧
    getSReg r.1 .x6 = t1' ∧ getSReg r.1 .x7 = t2' ∧
    getSReg r.1 .x26 = x26' ∧ getSReg r.1 .x5 = t0' ∧
    getSReg r.1 .x12 = bPtr + 4#32 ∧ getSReg r.1 .x27 = w32 (k - 1) := by
  let b := slaveBase isC1
  let f := slaveFid isC1
  let head : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0x60, .lw .x10 .x12 0, 4), (b + 0x64, .bin .mul .x13 .x8 .x10, 4),
     (b + 0x68, .bin .mulhu .x1 .x8 .x10, 4), (b + 0x6c, .bin .add .x13 .x13 .x6, 2),
     (b + 0x6e, .fifoPush f .x13, 2), (b + 0x70, .bin .sltu .x15 .x13 .x6, 4),
     (b + 0x74, .bin .add .x1 .x1 .x15, 4)]
  let mid : List (Nat × MegaMiniOp × Nat) :=
    dwmacA0Ops (b + 0x78) .x9 .x7 .x1 .x14 ++
    dwmacA0Ops (b + 0x78 + 24) .x3 .x26 .x14 .x1 ++
    dwmacA0Ops (b + 0x78 + 48) .x4 .x5 .x1 .x14
  let tail : List (Nat × MegaMiniOp × Nat) :=
    [(b + 0xc0, .bin .add .x6 .x0 .x7, 2), (b + 0xc0 + 2, .bin .add .x7 .x0 .x26, 2),
     (b + 0xc0 + 4, .bin .add .x26 .x0 .x5, 2), (b + 0xc0 + 6, .bin .add .x5 .x0 .x14, 2),
     (b + 0xc0 + 8, .imm .addi .x12 .x12 4, 2), (b + 0xc0 + 10, .imm .addi .x27 .x27 (-1), 2)]
  have hsplit : p1aBodyOps isC1 = (head ++ mid) ++ tail := by
    simp only [p1aBodyOps, head, mid, tail, b, f, List.append_assoc]
  rw [hsplit, megaBlockPre_append, megaBlockPre_append]
  have hevAll : evalMegaBlock ((head ++ mid) ++ tail) c0 im0 [] =
      let rH := evalMegaBlock head c0 im0 []
      let rM := evalMegaBlock mid rH.1 rH.2.1 rH.2.2.1
      let rT := evalMegaBlock tail rM.1 rM.2.1 rM.2.2.1
      (rT.1, rT.2.1, rT.2.2.1, (rH.2.2.2 ++ rM.2.2.2) ++ rT.2.2.2) := by
    rw [evalMegaBlock_append, evalMegaBlock_append]
  rw [hevAll]
  have hbLoc0 : isLocalWordAddr (bPtr + 0#32) := by rwa [BitVec.add_zero]
  have hbVal0 : im0.readWord ((bPtr + 0#32).extractLsb' 2 10) = bj := by rwa [BitVec.add_zero]
  have hpreH : MegaBlockPre (slaveCid isC1) head c0 im0 [] :=
    pre_step_lw ha2 (i64w 0 0#32) hbLoc0 hbVal0 (pre_of_all_pure rfl _ _ _)
  let rH := evalMegaBlock head c0 im0 []
  let o0 := a3 * bj + t1
  let c0' := mulhu32 a3 bj + if o0.ult t1 then 1#32 else 0#32
  have hevH : rH =
      (stepC (stepC (stepPc (stepC (stepC (stepC (stepC c0 .x10 bj 4)
        .x13 (a3 * bj) 4) .x1 (mulhu32 a3 bj) 4) .x13 o0 2) 2)
        .x15 (if o0.ult t1 then 1#32 else 0#32) 4) .x1 c0' 4,
       im0, [],
       [(w32 (b + 0x60), .pure), (w32 (b + 0x64), .pure), (w32 (b + 0x68), .pure),
        (w32 (b + 0x6c), .pure), (w32 (b + 0x6e), .fifoPush f o0),
        (w32 (b + 0x70), .pure), (w32 (b + 0x74), .pure)]) := by
    dsimp only [rH, head]
    rw [eval_step_lw ha2 (i64w 0 0#32) hbVal0]
    msteps
    rw [eval_nil]
    rfl
  have hrH1 : rH.1 =
      stepC (stepC (stepPc (stepC (stepC (stepC (stepC c0 .x10 bj 4)
        .x13 (a3 * bj) 4) .x1 (mulhu32 a3 bj) 4) .x13 o0 2) 2)
        .x15 (if o0.ult t1 then 1#32 else 0#32) 4) .x1 c0' 4 := by
    rw [hevH]
  have hpcH : rH.1.pc = w32 (b + 0x78) := by
    rw [evalMegaBlock_pc, hpc]
    cases isC1 <;> decide
  have himH : rH.2.1 = im0 := by rw [hevH]
  have hcmH : commProj rH.2.2.2 = [.fifoPush f o0] := by
    rw [hevH]
    rfl
  have hHfr : ∀ reg, reg ≠ .x10 → reg ≠ .x13 → reg ≠ .x1 → reg ≠ .x15 →
      getSReg rH.1 reg = getSReg c0 reg := fun reg h10 h13 h1 h15 => by
    rw [hrH1]
    sframe
  have hH10 : getSReg rH.1 .x10 = bj := by
    rw [hrH1]
    sreg
  have hH1 : getSReg rH.1 .x1 = c0' := by
    rw [hrH1]
    sreg
  have hH9 := (hHfr .x9 (by decide) (by decide) (by decide) (by decide)).trans hs1
  have hH3 := (hHfr .x3 (by decide) (by decide) (by decide) (by decide)).trans hgp
  have hH4 := (hHfr .x4 (by decide) (by decide) (by decide) (by decide)).trans htp
  have hH7 := (hHfr .x7 (by decide) (by decide) (by decide) (by decide)).trans ht2
  have hH26 := (hHfr .x26 (by decide) (by decide) (by decide) (by decide)).trans hx26
  have hH5 := (hHfr .x5 (by decide) (by decide) (by decide) (by decide)).trans ht0
  have hH2 := hHfr .x2 (by decide) (by decide) (by decide) (by decide)
  have hH8 := (hHfr .x8 (by decide) (by decide) (by decide) (by decide)).trans hs0
  have hH12 := (hHfr .x12 (by decide) (by decide) (by decide) (by decide)).trans ha2
  have hH27 := (hHfr .x27 (by decide) (by decide) (by decide) (by decide)).trans hx27
  obtain ⟨hpreM, hpcM, himM, _, hcmM, hw7M, hw26M, hw5M, hw14M, hfrM⟩ :=
    eval_p1Dwmac3 (slaveCid isC1) (b + 0x78) rH.1 rH.2.1 rH.2.2.1 a4 a5 a6 bj t2 x26 t0 c0' hpcH
      hH9 hH3 hH4 hH10 hH7 hH26 hH5 hH1
  let rM := evalMegaBlock mid rH.1 rH.2.1 rH.2.2.1
  have hfrM' : ∀ r v, getSReg rH.1 r = v →
      r ≠ .x13 → r ≠ .x15 → r ≠ .x7 → r ≠ .x26 → r ≠ .x5 → r ≠ .x1 → r ≠ .x14 →
      getSReg rM.1 r = v := fun r _ hv h13 h15 h7 h26 h5 h1 h14 =>
    (hfrM r h13 h15 h7 h26 h5 h1 h14).trans hv
  have hfr2 := hfrM' .x2 _ hH2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfr8 := hfrM' .x8 _ hH8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfr9 := hfrM' .x9 _ hH9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfr3 := hfrM' .x3 _ hH3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfr4 := hfrM' .x4 _ hH4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfr12 := hfrM' .x12 _ hH12 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hfr27 := hfrM' .x27 _ hH27 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hpcM' : rM.1.pc = w32 (b + 0xc0) := by
    rw [show b + 0x78 + 72 = b + 0xc0 by lia] at hpcM
    exact hpcM
  obtain ⟨hpreT, hpcT, himT, _, hcmT, h6T, h7T, h26T, h5T, h12T, h27T, hfrT⟩ :=
    eval_p1a_tail (slaveCid isC1) (b + 0xc0) rM.1 rM.2.1 rM.2.2.1 bPtr k hk1 hk4 hpcM' hfr12 hfr27
  refine ⟨⟨⟨hpreH, hpreM⟩, by rw [evalMegaBlock_append]; exact hpreT⟩, ?_⟩
  refine ⟨by rw [show b + 0xc0 + 12 = b + 0xcc by lia] at hpcT; exact hpcT,
    himT.trans (himM.trans himH),
    by
      rw [commProj_append, commProj_append, hcmH, hcmM, hcmT]
      rfl,
    (hfrT .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr2,
    (hfrT .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr8,
    (hfrT .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr9,
    (hfrT .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr3,
    (hfrT .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hfr4,
    h6T.trans hw7M, h7T.trans hw26M, h26T.trans hw5M, h5T.trans hw14M, h12T, h27T⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
