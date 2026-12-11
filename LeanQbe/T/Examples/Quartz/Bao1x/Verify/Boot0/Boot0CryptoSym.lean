/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0VerifierCore
public import Kraken.RISCV.Sep
import Kraken.RISCV.Regs

/-!
# Strict-CPS SRAM+Register Symbolic Executor for `bao1x-boot0.img` (`Boot0CryptoSym`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CryptoSym`)

Strictly `<= std3` (`[propext, Classical.choice, Quot.sound]`), zero-`sorry`,
zero-`native_decide`, zero-`bv_decide`, zero-custom-axiom universal RV32IMC machine-code
proofs directly over `Boot0Steps` on the exact `93,296`-byte `bao1x-boot0.img` binary:

1. **SRAM+Register Separation-Logic Symbolic Executor (`CryptoSym`):**
   Strict linear-time CPS symbolic execution sound w.r.t. `Boot0Steps` (`cryptoSymTrace_sound`),
   plus branch/return/M0-MMIO single-step lemmas (`boot0Step_{ret,beq,bne,mmio_sw}`).
2. **Universal Machine-Code Proofs of Curve25519 / Ed25519 Leaf & Algebraic Primitives:**
   - `bao1xBoot0_subtle_black_box_correct` (`0x6000_df28`, 5 RV32IMC insns)
   - `bao1xBoot0_fe2625_ct_assign_correct` (`0x6001_1078`, 86 branchless RV32IMC insns)
   - `bao1xBoot0_scalar29_to_bytes_correct` (`0x6000_dff0`, 104 branchless RV32IMC insns)
   - `bao1xBoot0_fe2625_reduce_mod_p25519` (`0x6000_f326`, 178 branchless RV32IMC insns,
     universal `fe2625Val out % p25519 = fe2625Val64 limbs % p25519`)
   - `bao1xBoot0_fe2625_neg_mod_p25519` (`0x6001_0fd0`, 231 `Boot0Steps`, `feNeg`)
   - `bao1xBoot0_fe2625_sub_mod_p25519` (`0x6000_f556`, 252 `Boot0Steps`, `feSub`)
   - `bao1xBoot0_memcmp_correct` (`0x6001_3dd4`, 12 insns, inductive over all `n`)
3. **Universal Machine-Code Proofs of Ed25519 Verification Gates & `COMBOHASH` MMIO:**
   - `bao1xBoot0_scalar_highbit_check_exact` (`InternalSignature::try_from` `0x6001_1c42`)
   - `bao1xBoot0_verify_prehashed_gates` (`VerifyingKey::verify_prehashed` `0x6000_6c72`)
   - `bao1xBoot0_verify_strict_gates` (`VerifyingKey::verify_strict` `0x6001_3816`)
   - `bao1xBoot0_verify_raw_domain_and_combohash` (`0x6001_2cfe`, M0 MMIO `SFR_OPT2 := 4` +
     `"SigEd25519 no Ed25519 collisions"` `0x6001_4624` + `phflag = 1, s1 = 34`)
   - `bao1xBoot0_is_small_order_calls_exact` (`EdwardsPoint::is_small_order` `0x6001_1ad8`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

open Kraken.RISCV

public section

/-! ## 1. Strict-CPS SRAM+Register Symbolic Executor (`CryptoSym`) Sound w.r.t. `Boot0Steps` -/

inductive RVal where
  | val (v : BitVec 32)
  | ptr (tag : Nat) (base off : BitVec 32)

inductive CryptoRegion where
  | word (base : BitVec 32) (nWords : Nat) (words : Nat → BitVec 32)
  | byte (base : BitVec 32) (nBytes : Nat) (bytes : Nat → UInt8)

@[expose] def CryptoRegion.base : CryptoRegion → BitVec 32
  | .word b _ _ => b
  | .byte b _ _ => b

@[expose] def CryptoRegion.size : CryptoRegion → Nat
  | .word _ n _ => 4 * n
  | .byte _ n _ => n

@[expose] def CryptoRegion.toBytes : CryptoRegion → List UInt8
  | .word _ n words => (List.range n).flatMap (fun i => Int.toBytes 4 (words i).toInt)
  | .byte _ n bytes => (List.range n).map bytes

@[expose] def CryptoRegion.asSep (r : CryptoRegion) : Mem 32 → Prop :=
  Eq (r.toBytes.At r.base)

@[expose] def CryptoRegion.Valid : CryptoRegion → Prop
  | .word b n _ => b.toNat % 4 = 0 ∧ b.toNat + 4 * n ≤ 2 ^ 32
  | .byte b n _ => b.toNat + n ≤ 2 ^ 32

structure CryptoMem where
  r0 : CryptoRegion
  r1 : CryptoRegion
  r2 : CryptoRegion

@[expose] def CryptoMem.get (m : CryptoMem) : Nat → Option CryptoRegion
  | 0 => some m.r0 | 1 => some m.r1 | 2 => some m.r2 | _ => none

@[expose] def CryptoMem.baseOf (m : CryptoMem) : Nat → BitVec 32
  | 0 => m.r0.base | 1 => m.r1.base | 2 => m.r2.base | _ => 0#32

@[expose] def CryptoMem.withSet {α : Type} (m : CryptoMem) (tag : Nat) (r : CryptoRegion)
    (k : CryptoMem → α) : α :=
  match m with
  | ⟨r0, r1, r2⟩ =>
    match tag with
    | 0 => k ⟨r, r1, r2⟩ | 1 => k ⟨r0, r, r2⟩ | 2 => k ⟨r0, r1, r⟩ | _ => k ⟨r0, r1, r2⟩

@[expose] def CryptoMem.set (m : CryptoMem) (tag : Nat) (r : CryptoRegion) : CryptoMem :=
  m.withSet tag r id

@[expose] def CryptoMem.Matches (m : CryptoMem) (frame : Mem 32 → Prop) (dmem : Mem 32) : Prop :=
  m.r0.Valid ∧ m.r1.Valid ∧ m.r2.Valid ∧
  (dmem =⋆ m.r0.asSep ⋆ m.r1.asSep ⋆ m.r2.asSep ⋆ frame)

@[expose] def RVal.eval : RVal → BitVec 32
  | .val v => v
  | .ptr _ base off => base + off

@[expose] def RVal.Valid (m : CryptoMem) : RVal → Prop
  | .val _ => True
  | .ptr tag base _ => base = m.baseOf tag

structure CryptoRegs where
  X1 : RVal
  X2 : RVal
  X3 : RVal
  X4 : RVal
  X5 : RVal
  X6 : RVal
  X7 : RVal
  X8 : RVal
  X9 : RVal
  X10 : RVal
  X11 : RVal
  X12 : RVal
  X13 : RVal
  X14 : RVal
  X15 : RVal
  X16 : RVal
  X17 : RVal
  X18 : RVal
  X19 : RVal
  X20 : RVal
  X21 : RVal
  X22 : RVal
  X23 : RVal
  X24 : RVal
  X25 : RVal
  X26 : RVal
  X27 : RVal
  X28 : RVal
  X29 : RVal
  X30 : RVal
  X31 : RVal

@[expose] def CryptoRegs.get (cr : CryptoRegs) : Reg → RVal
  | .x0  => .val 0#32
  | .x1  => cr.X1  | .x2  => cr.X2  | .x3  => cr.X3  | .x4  => cr.X4  | .x5  => cr.X5
  | .x6  => cr.X6  | .x7  => cr.X7  | .x8  => cr.X8  | .x9  => cr.X9  | .x10 => cr.X10
  | .x11 => cr.X11 | .x12 => cr.X12 | .x13 => cr.X13 | .x14 => cr.X14 | .x15 => cr.X15
  | .x16 => cr.X16 | .x17 => cr.X17 | .x18 => cr.X18 | .x19 => cr.X19 | .x20 => cr.X20
  | .x21 => cr.X21 | .x22 => cr.X22 | .x23 => cr.X23 | .x24 => cr.X24 | .x25 => cr.X25
  | .x26 => cr.X26 | .x27 => cr.X27 | .x28 => cr.X28 | .x29 => cr.X29 | .x30 => cr.X30
  | .x31 => cr.X31

@[expose] def CryptoRegs.withSet {α : Type} (cr : CryptoRegs) (r : Reg) (v : RVal)
    (k : CryptoRegs → α) : α :=
  match cr with
  | ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
     a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ =>
    match r with
    | .x0  => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x1  => k ⟨v, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x2  => k ⟨a1, v, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x3  => k ⟨a1, a2, v, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x4  => k ⟨a1, a2, a3, v, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x5  => k ⟨a1, a2, a3, a4, v, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x6  => k ⟨a1, a2, a3, a4, a5, v, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x7  => k ⟨a1, a2, a3, a4, a5, a6, v, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x8  => k ⟨a1, a2, a3, a4, a5, a6, a7, v, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x9  => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, v, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x10 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, v, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x11 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, v, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x12 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, v, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x13 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, v, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x14 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, v, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x15 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, v, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x16 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, v,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x17 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 v, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x18 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, v, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x19 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, v, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x20 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, v, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x21 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, v, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x22 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, v, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x23 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, v, a24, a25, a26, a27, a28, a29, a30, a31⟩
    | .x24 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, v, a25, a26, a27, a28, a29, a30, a31⟩
    | .x25 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, v, a26, a27, a28, a29, a30, a31⟩
    | .x26 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, v, a27, a28, a29, a30, a31⟩
    | .x27 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, v, a28, a29, a30, a31⟩
    | .x28 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, v, a29, a30, a31⟩
    | .x29 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, v, a30, a31⟩
    | .x30 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, v, a31⟩
    | .x31 => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                 a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, v⟩

@[expose] def CryptoRegs.set (cr : CryptoRegs) (r : Reg) (v : RVal) : CryptoRegs :=
  cr.withSet r v id

@[expose] def CryptoRegs.ofRegFile (rf : RegFile 32) : CryptoRegs :=
  { X1 := .val rf.X1, X2 := .val rf.X2, X3 := .val rf.X3, X4 := .val rf.X4,
    X5 := .val rf.X5, X6 := .val rf.X6, X7 := .val rf.X7, X8 := .val rf.X8,
    X9 := .val rf.X9, X10 := .val rf.X10, X11 := .val rf.X11, X12 := .val rf.X12,
    X13 := .val rf.X13, X14 := .val rf.X14, X15 := .val rf.X15, X16 := .val rf.X16,
    X17 := .val rf.X17, X18 := .val rf.X18, X19 := .val rf.X19, X20 := .val rf.X20,
    X21 := .val rf.X21, X22 := .val rf.X22, X23 := .val rf.X23, X24 := .val rf.X24,
    X25 := .val rf.X25, X26 := .val rf.X26, X27 := .val rf.X27, X28 := .val rf.X28,
    X29 := .val rf.X29, X30 := .val rf.X30, X31 := .val rf.X31 }

@[expose] def CryptoRegs.agrees (m : CryptoMem) (cr : CryptoRegs) (rf : RegFile 32) : Prop :=
  ∀ r : Reg, rf.get r = (cr.get r).eval ∧ (cr.get r).Valid m

structure CryptoSymState where
  pc   : BitVec 32
  regs : CryptoRegs
  mem  : CryptoMem

@[expose] def CryptoSymState.Matches (cs : CryptoSymState) (frame : Mem 32 → Prop)
    (st : MmioState 32) : Prop :=
  st.mach.pc = pc64 cs.pc ∧
  cs.regs.agrees cs.mem st.mach.data.regs ∧
  cs.mem.Matches frame st.mach.data.dmem

@[expose] def withVal1 {α : Type} (r : RVal) (f : BitVec 32 → α) : α :=
  match r with
  | .val v => f v
  | .ptr _ b o => f (b + o)

@[expose] def withVal2 {α : Type} (r1 r2 : RVal) (f : BitVec 32 → BitVec 32 → α) : α :=
  match r1, r2 with
  | .val v1, .val v2 => f v1 v2
  | .val v1, .ptr _ b2 o2 => f v1 (b2 + o2)
  | .ptr _ b1 o1, .val v2 => f (b1 + o1) v2
  | .ptr _ b1 o1, .ptr _ b2 o2 => f (b1 + o1) (b2 + o2)

@[expose] def cryptoSymAlu (sz : Nat) (op : Operation) (cs : CryptoSymState) :
    Option CryptoSymState :=
  match cs with
  | ⟨cpc, regs, mem⟩ =>
    let npc := cpc + BitVec.ofNat 32 sz
    match op with
    | .LUI rd (.int64 imm) =>
      regs.withSet rd (.val ((imm.toBitVec.setWidth 32) <<< 12)) fun r' => some ⟨npc, r', mem⟩
    | .AUIPC rd (.int64 imm) =>
      regs.withSet rd (.val (cpc + ((imm.toBitVec.setWidth 32) <<< 12))) fun r' =>
        some ⟨npc, r', mem⟩
    | .ADDI rd rs1 (.int64 imm) =>
      match regs.get rs1 with
      | .ptr t b o => regs.withSet rd (.ptr t b (o + imm.toBitVec.setWidth 32)) fun r' =>
          some ⟨npc, r', mem⟩
      | .val v => regs.withSet rd (.val (v + imm.toBitVec.setWidth 32)) fun r' =>
          some ⟨npc, r', mem⟩
    | .SLTI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 =>
        regs.withSet rd (.val (if v1.slt (imm.toBitVec.setWidth 32) then 1#32 else 0#32))
          fun r' => some ⟨npc, r', mem⟩
    | .SLTIU rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 =>
        regs.withSet rd (.val (if v1.ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32))
          fun r' => some ⟨npc, r', mem⟩
    | .XORI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 =>
        regs.withSet rd (.val (v1 ^^^ imm.toBitVec.setWidth 32)) fun r' => some ⟨npc, r', mem⟩
    | .ORI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 =>
        regs.withSet rd (.val (v1 ||| imm.toBitVec.setWidth 32)) fun r' => some ⟨npc, r', mem⟩
    | .ANDI rd rs1 (.int64 imm) =>
      withVal1 (regs.get rs1) fun v1 =>
        regs.withSet rd (.val (v1 &&& imm.toBitVec.setWidth 32)) fun r' => some ⟨npc, r', mem⟩
    | .SLLI rd rs1 sh =>
      if Nat.blt sh 32 then
        withVal1 (regs.get rs1) fun v1 =>
          regs.withSet rd (.val (v1 <<< sh)) fun r' => some ⟨npc, r', mem⟩
      else none
    | .SRLI rd rs1 sh =>
      if Nat.blt sh 32 then
        withVal1 (regs.get rs1) fun v1 =>
          regs.withSet rd (.val (v1.ushiftRight sh)) fun r' => some ⟨npc, r', mem⟩
      else none
    | .SRAI rd rs1 sh =>
      if Nat.blt sh 32 then
        withVal1 (regs.get rs1) fun v1 =>
          regs.withSet rd (.val (v1.sshiftRight sh)) fun r' => some ⟨npc, r', mem⟩
      else none
    | .ADD rd rs1 rs2 =>
      match regs.get rs1, regs.get rs2 with
      | .ptr t b o, .val v => regs.withSet rd (.ptr t b (o + v)) fun r' => some ⟨npc, r', mem⟩
      | .val v, .ptr t b o => regs.withSet rd (.ptr t b (o + v)) fun r' => some ⟨npc, r', mem⟩
      | .val v1, .val v2 => regs.withSet rd (.val (v1 + v2)) fun r' => some ⟨npc, r', mem⟩
      | .ptr _ b1 o1, .ptr _ b2 o2 =>
        regs.withSet rd (.val ((b1 + o1) + (b2 + o2))) fun r' => some ⟨npc, r', mem⟩
    | .SUB rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1 - v2)) fun r' => some ⟨npc, r', mem⟩
    | .SLL rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1 <<< (v2.toNat % 32))) fun r' => some ⟨npc, r', mem⟩
    | .SLT rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (if v1.slt v2 then 1#32 else 0#32)) fun r' => some ⟨npc, r', mem⟩
    | .SLTU rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (if v1.ult v2 then 1#32 else 0#32)) fun r' => some ⟨npc, r', mem⟩
    | .XOR rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1 ^^^ v2)) fun r' => some ⟨npc, r', mem⟩
    | .SRL rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1.ushiftRight (v2.toNat % 32))) fun r' => some ⟨npc, r', mem⟩
    | .SRA rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1.sshiftRight (v2.toNat % 32))) fun r' => some ⟨npc, r', mem⟩
    | .OR rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1 ||| v2)) fun r' => some ⟨npc, r', mem⟩
    | .AND rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1 &&& v2)) fun r' => some ⟨npc, r', mem⟩
    | .MUL rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (v1 * v2)) fun r' => some ⟨npc, r', mem⟩
    | .MULHU rd rs1 rs2 =>
      withVal2 (regs.get rs1) (regs.get rs2) fun v1 v2 =>
        regs.withSet rd (.val (rvMulhu v1 v2)) fun r' => some ⟨npc, r', mem⟩
    | .JAL rd (.int64 imm) =>
      let dst := cpc + imm.toBitVec.setWidth 32
      if dst.toNat % 2 == 0 then
        regs.withSet rd (.val npc) fun r' => some ⟨dst, r', mem⟩
      else none
    | .JALR rd rs1 (.int64 imm) =>
      match regs.get rs1 with
      | .val base =>
        let dst := (base + imm.toBitVec.setWidth 32) &&& ~~~1#32
        if dst.toNat % 2 == 0 then
          regs.withSet rd (.val npc) fun r' => some ⟨dst, r', mem⟩
        else none
      | .ptr _ _ _ => none
    | _ => none

@[expose] def cryptoSymMem (sz : Nat) (op : Operation) (cs : CryptoSymState) :
    Option CryptoSymState :=
  match cs with
  | ⟨cpc, regs, mem⟩ =>
    let npc := cpc + BitVec.ofNat 32 sz
    match op with
    | .LW rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.word _ nWords words) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            regs.withSet rd (.val (words (eff.toNat / 4))) fun r' => some ⟨npc, r', mem⟩
          else none
        | _ => none
      | _ => none
    | .SW rs2 { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.word base nWords words) =>
          if (eff.toNat % 4 == 0) && Nat.ble (eff.toNat + 4) (4 * nWords) then
            let idx := eff.toNat / 4
            withVal1 (regs.get rs2) fun v =>
              let r' := CryptoRegion.word base nWords (fun j => if j == idx then v else words j)
              mem.withSet tag r' fun mem' => some ⟨npc, regs, mem'⟩
          else none
        | _ => none
      | _ => none
    | .LBU rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte _ nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            regs.withSet rd (.val ((bytes eff.toNat).toBitVec.zeroExtend 32)) fun r' =>
              some ⟨npc, r', mem⟩
          else none
        | _ => none
      | _ => none
    | .LB rd { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte _ nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            regs.withSet rd (.val ((bytes eff.toNat).toBitVec.signExtend 32)) fun r' =>
              some ⟨npc, r', mem⟩
          else none
        | _ => none
      | _ => none
    | .SB rs2 { base := breg, offset := .int64 imm } =>
      match regs.get breg with
      | .ptr tag _ off =>
        let eff := off + imm.toBitVec.setWidth 32
        match mem.get tag with
        | some (.byte base nBytes bytes) =>
          if Nat.blt eff.toNat nBytes then
            let idx := eff.toNat
            withVal1 (regs.get rs2) fun v =>
              let b := UInt8.ofBitVec (v.setWidth 8)
              let r' := CryptoRegion.byte base nBytes (fun j => if j == idx then b else bytes j)
              mem.withSet tag r' fun mem' => some ⟨npc, regs, mem'⟩
          else none
        | _ => none
      | _ => none
    | _ => none

@[expose] def cryptoSymOp (sz : Nat) (op : Operation) (cs : CryptoSymState) :
    Option CryptoSymState :=
  match cryptoSymAlu sz op cs with
  | some s => some s
  | none   => cryptoSymMem sz op cs

@[expose] def boot0CheckTrace : List (BitVec 32 × Nat × Operation) → Prop
  | [] => True
  | (pc, sz, op) :: rest =>
    boot0FetchDecode pc = some (sz, ⟨op⟩) ∧ boot0CheckTrace rest

@[expose] section

instance instDecidableBoot0CheckTrace : ∀ tr, Decidable (boot0CheckTrace tr)
  | [] => isTrue trivial
  | (pc, sz, op) :: rest =>
    haveI := instDecidableBoot0CheckTrace rest
    inferInstanceAs (Decidable (boot0FetchDecode pc = some (sz, ⟨op⟩) ∧ boot0CheckTrace rest))

end

@[expose] def cryptoSymTrace :
    List (BitVec 32 × Nat × Operation) → CryptoSymState → Option CryptoSymState
  | [], cs => some cs
  | (pc, sz, op) :: rest, ⟨cpc, regs, mem⟩ =>
    if cpc == pc then
      match cryptoSymOp sz op ⟨cpc, regs, mem⟩ with
      | none     => none
      | some cs' => cryptoSymTrace rest cs'
    else none

/-! ### Soundness of `CryptoSym` Directly w.r.t. `Boot0Steps` (`<= std3`) -/

private theorem bv32_signExtend_self_c (x : BitVec 32) : x.signExtend 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_setWidth_self_c (x : BitVec 32) : x.setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem pc64_add_nat_c (a : BitVec 32) (sz : Nat) :
    Int64.ofBitVec (((pc64 a).toBitVec.setWidth 32 + BitVec.ofNat 32 sz).zeroExtend 64) =
      pc64 (a + BitVec.ofNat 32 sz) := by
  rw [pc32_pc64]; rfl

private theorem pc64_add_int64_setWidth32_c (a : BitVec 32) (imm : Int64) :
    (pc64 a + imm).toBitVec.setWidth 32 = a + imm.toBitVec.setWidth 32 := by
  unfold pc64
  apply BitVec.eq_of_toNat_eq
  change ((a.setWidth 64 + imm.toBitVec).setWidth 32).toNat = (a + imm.toBitVec.setWidth 32).toNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have h1 := a.isLt
  have h2 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_eq_of_lt h1]

private theorem pcInImage_of_boot0FetchDecode_c {pc : BitVec 32} {p : Nat × Kraken.RISCV.Instr}
    (hDec : boot0FetchDecode pc = some p) :
    pcInImage BOOT0_START bao1xBoot0Bytes.size (pc64 pc) := by
  unfold boot0FetchDecode fetchDecodeFast at hDec
  split at hDec
  · rename_i hCond
    unfold pcInImage
    rw [pc64_toUInt64_toNat, bao1xBoot0Bytes_size]
    have hSz : bao1xBoot0Size = 93296 := rfl
    rw [hSz] at hCond; exact ⟨by decide, hCond.1, hCond.2.1⟩
  · cases hDec

private theorem require_access_evalMmio_c (env : MmioEnv 32)
    (orig : MachineState 32) (tick : Nat) (log : List (MmioEvent 32))
    (access : Std.Rco (Kraken.AddressBound 32) → (Unit → Effects 32) → Effects 32)
    {uCause : Nat}
    (hAcc : ∀ span ok, evalEffectsMmio bao1xCfg.priv env orig tick log (access span ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause)
    (addr bytes : BitVec 32) (ok : Unit → Effects 32) :
    evalEffectsMmio bao1xCfg.priv env orig tick log
        (Kraken.require_access access addr bytes ok) uCause =
      evalEffectsMmio bao1xCfg.priv env orig tick log (ok ()) uCause := by
  unfold Kraken.require_access; dsimp only; split
  · exact hAcc _ _
  · rw [hAcc, hAcc]

private theorem CryptoRegs.withSet_eq {α : Type} (cr : CryptoRegs) (r : Reg) (v : RVal)
    (k : CryptoRegs → α) : cr.withSet r v k = k (cr.set r v) := by
  cases cr; cases r <;> rfl

private theorem CryptoMem.withSet_eq {α : Type} (m : CryptoMem) (tag : Nat) (r : CryptoRegion)
    (k : CryptoMem → α) : m.withSet tag r k = k (m.set tag r) := by
  cases m; match tag with | 0 | 1 | 2 | _ + 3 => rfl

private theorem withVal1_eq {α : Type} (r : RVal) (f : BitVec 32 → α) :
    withVal1 r f = f r.eval := by
  cases r <;> rfl

private theorem withVal2_eq {α : Type} (r1 r2 : RVal) (f : BitVec 32 → BitVec 32 → α) :
    withVal2 r1 r2 f = f r1.eval r2.eval := by
  match r1, r2 with
  | .val _, .val _ | .val _, .ptr _ _ _ | .ptr _ _ _, .val _ | .ptr _ _ _, .ptr _ _ _ => rfl

private def CryptoRegs.ofFn (f : Reg → RVal) : CryptoRegs :=
  { X1 := f .x1, X2 := f .x2, X3 := f .x3, X4 := f .x4, X5 := f .x5, X6 := f .x6,
    X7 := f .x7, X8 := f .x8, X9 := f .x9, X10 := f .x10, X11 := f .x11, X12 := f .x12,
    X13 := f .x13, X14 := f .x14, X15 := f .x15, X16 := f .x16, X17 := f .x17, X18 := f .x18,
    X19 := f .x19, X20 := f .x20, X21 := f .x21, X22 := f .x22, X23 := f .x23, X24 := f .x24,
    X25 := f .x25, X26 := f .x26, X27 := f .x27, X28 := f .x28, X29 := f .x29, X30 := f .x30,
    X31 := f .x31 }

private theorem CryptoRegs.get_ofFn (f : Reg → RVal) (r : Reg) :
    (CryptoRegs.ofFn f).get r = cond (r.toNat == 0) (.val 0#32) (f r) := by
  cases r <;> rfl

private theorem CryptoRegs.set_eq_ofFn (cr : CryptoRegs) (r : Reg) (v : RVal) :
    cr.set r v = CryptoRegs.ofFn (fun r' => cond (r'.toNat == r.toNat) v (cr.get r')) := by
  cases cr; cases r <;> rfl

theorem CryptoRegs.ofRegFile_agrees (m : CryptoMem) (rf : RegFile 32) :
    (CryptoRegs.ofRegFile rf).agrees m rf := by
  intro r; cases r <;> exact ⟨rfl, trivial⟩

theorem CryptoRegs.set_agrees {m : CryptoMem} {cr : CryptoRegs} {rf : RegFile 32}
    (hA : cr.agrees m rf) (r : Reg) (v : RVal) (hV : v.Valid m) :
    (cr.set r v).agrees m (rf.set r v.eval) := by
  intro r'
  by_cases heq : r' = r
  · subst heq; cases cr; cases r' <;> first | exact ⟨rfl, trivial⟩ | exact ⟨rfl, hV⟩
  · have hOldC : (cr.set r v).get r' = cr.get r' := by
      rw [CryptoRegs.set_eq_ofFn, CryptoRegs.get_ofFn]
      have hNeNat : r'.toNat ≠ r.toNat := fun h => heq (Reg.toFin_inj.mp (Fin.ext h))
      rw [beq_false_of_ne hNeNat]
      cases r' <;> rfl
    have hOldR : (rf.set r v.eval).get r' = rf.get r' :=
      RegFile.get_set_of_ne rf (Ne.symm heq) v.eval
    rw [hOldC, hOldR]; exact hA r'

private theorem CryptoMem.baseOf_eq_of_get {m : CryptoMem} {tag : Nat} {r : CryptoRegion}
    (h : m.get tag = some r) : m.baseOf tag = r.base := by
  match tag with
  | 0 | 1 | 2 => simp only [CryptoMem.get, Option.some.injEq] at h; rw [← h]; rfl
  | _ + 3 => simp [CryptoMem.get] at h

private theorem CryptoMem.baseOf_set {m : CryptoMem} {tag : Nat} {r r' : CryptoRegion}
    (hGet : m.get tag = some r) (hBase : r'.base = r.base) (t : Nat) :
    (m.set tag r').baseOf t = m.baseOf t := by
  cases m
  match tag with
  | 0 =>
    simp only [CryptoMem.get, Option.some.injEq] at hGet; subst hGet
    match t with | 0 => exact hBase | 1 | 2 | _ + 3 => rfl
  | 1 =>
    simp only [CryptoMem.get, Option.some.injEq] at hGet; subst hGet
    match t with | 1 => exact hBase | 0 | 2 | _ + 3 => rfl
  | 2 =>
    simp only [CryptoMem.get, Option.some.injEq] at hGet; subst hGet
    match t with | 2 => exact hBase | 0 | 1 | _ + 3 => rfl
  | _ + 3 => simp [CryptoMem.get] at hGet

private theorem CryptoRegs.agrees_set_mem {m : CryptoMem} {tag : Nat} {r r' : CryptoRegion}
    {cr : CryptoRegs} {rf : RegFile 32}
    (hGet : m.get tag = some r) (hBase : r'.base = r.base)
    (hA : cr.agrees m rf) : cr.agrees (m.set tag r') rf := by
  intro reg; rcases hA reg with ⟨hEq, hVal⟩; refine ⟨hEq, ?_⟩
  cases hG : cr.get reg with
  | val _ => trivial
  | ptr t base off =>
    rw [hG] at hVal; dsimp only [RVal.Valid] at hVal ⊢
    rw [CryptoMem.baseOf_set hGet hBase t]; exact hVal

private theorem u8Bytes_eq_toBytes (b : UInt8) : [b] = Int.toBytes 1 b.toBitVec.toInt := by
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change b.toNat = ((b.toBitVec.toInt % 256).toNat) % 256
  have hbt : b.toBitVec.toNat = b.toNat := rfl
  have h1 : b.toBitVec.toInt = (b.toNat : Int) - if b.toNat < 128 then 0 else 256 := by
    rw [BitVec.toInt_eq_toNat_cond, hbt]; split <;> omega
  have hlt : b.toNat < 256 := b.toNat_lt
  rw [h1]; split <;> omega

private theorem bv8_ofInt_ofBytes (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  rw [u8Bytes_eq_toBytes b]; exact BitVec.ofInt_ofBytes_toBytes 8 1 rfl b.toBitVec

private theorem isAligned_w32_add (base eff : BitVec 32)
    (hb : base.toNat % 4 = 0) (he : eff.toNat % 4 = 0)
    (hNoWrap : base.toNat + eff.toNat < 2 ^ 32) :
    isAligned .W32 (base + eff) = true := by
  rw [isAligned_iff_mod]; dsimp only [MemWidth.bytes]
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hNoWrap]; omega

private theorem range_split_at (n idx : Nat) (h : idx < n) :
    List.range n = List.range idx ++ idx :: (List.range (n - idx - 1)).map (· + (idx + 1)) := by
  have h1 : n = idx + (1 + (n - idx - 1)) := by omega
  conv => lhs; rw [h1]
  rw [List.range_add, List.range_add]
  simp only [List.range_one, List.map_cons, List.cons_append, List.nil_append, List.map_map]
  congr 2; rw [Nat.add_comm]
  apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega

private theorem flatMap_length_const4 {α : Type} (l : List α) (f : α → List UInt8)
    (hf : ∀ x, (f x).length = 4) : (l.flatMap f).length = 4 * l.length := by
  induction l with | nil => rfl | cons a t ih => simp [List.flatMap_cons, hf a, ih]; omega

private theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem wordRegion_sep_split (base : BitVec 32) (nWords idx : Nat)
    (words : Nat → BitVec 32) (hIdx : idx < nWords) (hSz : 4 * nWords ≤ 2 ^ 32) :
    let pfx := (List.range idx).flatMap (fun i => Int.toBytes 4 (words i).toInt)
    let sfx := ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
      (fun i => Int.toBytes 4 (words i).toInt)
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (4 * idx + 4)))
    (CryptoRegion.word base nWords words).asSep =
      Eq ((Int.toBytes 4 (words idx).toInt).At (base + BitVec.ofNat 32 (4 * idx))) ⋆ R := by
  intro pfx sfx R
  unfold CryptoRegion.asSep CryptoRegion.toBytes CryptoRegion.base; dsimp only
  have hPfxLen : pfx.length = 4 * idx := by
    rw [flatMap_length_const4 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  have hSfxLen : sfx.length = 4 * (nWords - idx - 1) := by
    rw [flatMap_length_const4 _ _ (fun _ => Int.toBytes_length 4 _),
        List.length_map, List.length_range]
  have hCurLen : (Int.toBytes 4 (words idx).toInt).length = 4 := Int.toBytes_length 4 _
  have hBytesEq :
      (List.range nWords).flatMap (fun i => Int.toBytes 4 (words i).toInt) =
      pfx ++ (Int.toBytes 4 (words idx).toInt ++ sfx) := by
    rw [range_split_at nWords idx hIdx, List.flatMap_append, List.flatMap_cons]
  rw [hBytesEq]
  rw [Mem.At_append_sep pfx _ base
        (by rw [hPfxLen, List.length_append, hCurLen, hSfxLen]; omega)]
  rw [Mem.At_append_sep (Int.toBytes 4 (words idx).toInt) sfx _
        (by rw [hCurLen, hSfxLen]; omega)]
  rw [hPfxLen, hCurLen, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Std.ExtHashMap.sep_comm (Eq (pfx.At base)), Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm (Eq (sfx.At _)) (Eq (pfx.At base))]

private theorem wordRegion_update_eq (base : BitVec 32) (nWords idx : Nat)
    (words : Nat → BitVec 32) (v : BitVec 32) (hIdx : idx < nWords) (hSz : 4 * nWords ≤ 2 ^ 32) :
    let words' := fun j => if j == idx then v else words j
    let pfx := (List.range idx).flatMap (fun i => Int.toBytes 4 (words i).toInt)
    let sfx := ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
      (fun i => Int.toBytes 4 (words i).toInt)
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (4 * idx + 4)))
    (CryptoRegion.word base nWords words').asSep =
      Eq ((Int.toBytes 4 v.toInt).At (base + BitVec.ofNat 32 (4 * idx))) ⋆ R := by
  intro words' pfx sfx R
  have hSp := wordRegion_sep_split base nWords idx words' hIdx hSz; dsimp only at hSp
  have hCur : words' idx = v := by simp [words']
  have hPfxEq : (List.range idx).flatMap (fun i => Int.toBytes 4 (words' i).toInt) = pfx := by
    apply flatMap_congr; intro i hi; rw [List.mem_range] at hi
    have hne : (i == idx) = false := beq_false_of_ne (by omega)
    simp only [words', hne, Bool.false_eq_true, ↓reduceIte]
  have hSfxEq :
      ((List.range (nWords - idx - 1)).map (· + (idx + 1))).flatMap
        (fun i => Int.toBytes 4 (words' i).toInt) = sfx := by
    apply flatMap_congr; intro i hi; rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
    have hne : (x + (idx + 1) == idx) = false := beq_false_of_ne (by omega)
    simp only [words', hne, Bool.false_eq_true, ↓reduceIte]
  rw [hCur, hPfxEq, hSfxEq] at hSp; exact hSp

private theorem byteRegion_sep_split (base : BitVec 32) (nBytes idx : Nat)
    (bytes : Nat → UInt8) (hIdx : idx < nBytes) (hSz : nBytes ≤ 2 ^ 32) :
    let pfx := (List.range idx).map bytes
    let sfx := ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (idx + 1)))
    (CryptoRegion.byte base nBytes bytes).asSep =
      Eq (([bytes idx]).At (base + BitVec.ofNat 32 idx)) ⋆ R := by
  intro pfx sfx R
  unfold CryptoRegion.asSep CryptoRegion.toBytes CryptoRegion.base; dsimp only
  have hPfxLen : pfx.length = idx := by simp [pfx]
  have hSfxLen : sfx.length = nBytes - idx - 1 := by simp [sfx]
  have hBytesEq : (List.range nBytes).map bytes = pfx ++ ([bytes idx] ++ sfx) := by
    rw [range_split_at nBytes idx hIdx, List.map_append, List.map_cons]; rfl
  rw [hBytesEq]
  rw [Mem.At_append_sep pfx _ base
        (by rw [hPfxLen, List.length_append, List.length_singleton, hSfxLen]; omega)]
  rw [Mem.At_append_sep [bytes idx] sfx _ (by rw [List.length_singleton, hSfxLen]; omega)]
  rw [hPfxLen, List.length_singleton, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Std.ExtHashMap.sep_comm (Eq (pfx.At base)), Std.ExtHashMap.sep_assoc]
  rw [Std.ExtHashMap.sep_comm (Eq (sfx.At _)) (Eq (pfx.At base))]

private theorem byteRegion_update_eq (base : BitVec 32) (nBytes idx : Nat)
    (bytes : Nat → UInt8) (b : UInt8) (hIdx : idx < nBytes) (hSz : nBytes ≤ 2 ^ 32) :
    let bytes' := fun j => if j == idx then b else bytes j
    let pfx := (List.range idx).map bytes
    let sfx := ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes
    let R : Mem 32 → Prop := Eq (pfx.At base) ⋆ Eq (sfx.At (base + BitVec.ofNat 32 (idx + 1)))
    (CryptoRegion.byte base nBytes bytes').asSep =
      Eq (([b]).At (base + BitVec.ofNat 32 idx)) ⋆ R := by
  intro bytes' pfx sfx R
  have hSp := byteRegion_sep_split base nBytes idx bytes' hIdx hSz; dsimp only at hSp
  have hCur : bytes' idx = b := by simp [bytes']
  have hPfxEq : (List.range idx).map bytes' = pfx := by
    apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    have hne : (i == idx) = false := beq_false_of_ne (by omega)
    simp only [bytes', hne, Bool.false_eq_true, ↓reduceIte]
  have hSfxEq : ((List.range (nBytes - idx - 1)).map (· + (idx + 1))).map bytes' = sfx := by
    apply List.map_congr_left; intro i hi; rcases List.mem_map.mp hi with ⟨x, _, rfl⟩
    have hne : (x + (idx + 1) == idx) = false := beq_false_of_ne (by omega)
    simp only [bytes', hne, Bool.false_eq_true, ↓reduceIte]
  rw [hCur, hPfxEq, hSfxEq] at hSp; exact hSp

private theorem cryptoMem_focus {m : CryptoMem} {tag : Nat} {r : CryptoRegion}
    {frame : Mem 32 → Prop} {dmem : Mem 32}
    (hM : m.Matches frame dmem) (hGet : m.get tag = some r) :
    ∃ Rest : Mem 32 → Prop, r.Valid ∧ (dmem =⋆ r.asSep ⋆ Rest) ∧
      ∀ (r' : CryptoRegion) (dmem' : Mem 32),
        r'.Valid → (dmem' =⋆ r'.asSep ⋆ Rest) → (m.set tag r').Matches frame dmem' := by
  rcases hM with ⟨hv0, hv1, hv2, hsep⟩
  match tag with
  | 0 =>
    simp only [CryptoMem.get, Option.some.injEq] at hGet; subst hGet
    refine ⟨m.r1.asSep ⋆ (m.r2.asSep ⋆ frame), hv0, ?_,
            fun r' dmem' hv' hsep' => ⟨hv', hv1, hv2, ?_⟩⟩
    · rwa [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc] at hsep
    · dsimp only [CryptoMem.set, CryptoMem.withSet, id]
      rwa [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc]
  | 1 =>
    simp only [CryptoMem.get, Option.some.injEq] at hGet; subst hGet
    refine ⟨m.r0.asSep ⋆ (m.r2.asSep ⋆ frame), hv1, ?_,
            fun r' dmem' hv' hsep' => ⟨hv0, hv', hv2, ?_⟩⟩
    · rwa [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l] at hsep
    · dsimp only [CryptoMem.set, CryptoMem.withSet, id]
      rwa [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm_l]
  | 2 =>
    simp only [CryptoMem.get, Option.some.injEq] at hGet; subst hGet
    refine ⟨(m.r0.asSep ⋆ m.r1.asSep) ⋆ frame, hv2, ?_,
            fun r' dmem' hv' hsep' => ⟨hv0, hv1, hv', ?_⟩⟩
    · rwa [Std.ExtHashMap.sep_comm (m.r0.asSep ⋆ m.r1.asSep) m.r2.asSep,
           Std.ExtHashMap.sep_assoc] at hsep
    · change ((m.r0.asSep ⋆ m.r1.asSep) ⋆ r'.asSep ⋆ frame) dmem'
      rwa [Std.ExtHashMap.sep_comm (m.r0.asSep ⋆ m.r1.asSep) r'.asSep,
           Std.ExtHashMap.sep_assoc]
  | _ + 3 => simp [CryptoMem.get] at hGet

theorem wordRegion_split_at (base : BitVec 32) (n1 n2 : Nat)
    (w : Nat → BitVec 32) (hSz : 4 * (n1 + n2) ≤ 2 ^ 32) :
    (CryptoRegion.word base (n1 + n2) w).asSep =
      (CryptoRegion.word base n1 w).asSep ⋆
      (CryptoRegion.word (base + BitVec.ofNat 32 (4 * n1)) n2 (fun i => w (n1 + i))).asSep := by
  unfold CryptoRegion.asSep CryptoRegion.toBytes CryptoRegion.base; dsimp only
  have hR : List.range (n1 + n2) = List.range n1 ++ (List.range n2).map (n1 + ·) := by
    rw [List.range_add]
  have hL1 : ((List.range n1).flatMap (fun i => Int.toBytes 4 (w i).toInt)).length = 4 * n1 := by
    rw [flatMap_length_const4 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  have hL2 :
      ((List.range n2).flatMap (fun i => Int.toBytes 4 (w (n1 + i)).toInt)).length = 4 * n2 := by
    rw [flatMap_length_const4 _ _ (fun _ => Int.toBytes_length 4 _), List.length_range]
  rw [hR, List.flatMap_append, List.flatMap_map]
  rw [Mem.At_append_sep _ _ base (by rw [hL1, hL2]; omega), hL1]

private theorem cryptoSymAlu_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {cs cs' : CryptoSymState} {frame : Mem 32 → Prop}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hPc : stIn.pc = pc64 cs.pc)
    (hRegs : cs.regs.agrees cs.mem stIn.data.regs)
    (hMem : cs.mem.Matches frame stIn.data.dmem)
    (hStep : cryptoSymAlu sz op cs = some cs') {uCause : Nat} :
    ∃ mach',
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
      cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
  rcases cs with ⟨cpc, regs, mem⟩; dsimp only at hPc hRegs hMem
  have hReg : ∀ (rd : Reg) (rv : RVal),
      cs' = ⟨cpc + BitVec.ofNat 32 sz, regs.set rd rv, mem⟩ → rv.Valid mem →
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
        some (⟨{ stIn.data with regs := stIn.data.regs.set rd rv.eval },
               pc64 (cpc + BitVec.ofNat 32 sz)⟩, log) →
      ∃ mach',
        evalEffectsMmio bao1xCfg.priv env stIn tick log
          (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
        cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
    intro rd rv hEq hV hEv; subst hEq
    exact ⟨_, hEv, rfl, CryptoRegs.set_agrees hRegs rd rv hV, hMem⟩
  unfold cryptoSymAlu at hStep
  cases op with
  | LUI rd imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
      rw [bv32_signExtend_self_c, hPc, pc64_add_nat_c]
    | _ => cases hStep
  | AUIPC rd imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep; injection hStep with hEq
      refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
      rw [hPc, pc64_add_nat_c, pc32_pc64, bv32_signExtend_self_c]
    | _ => cases hStep
  | ADDI rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep
      cases hR1 : regs.get rs1 with
      | ptr tag base off =>
        rw [hR1] at hStep; dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep
        injection hStep with hEq
        have hV1 : RVal.Valid mem (.ptr tag base (off + i.toBitVec.setWidth 32)) := by
          have := (hRegs rs1).2; rw [hR1] at this; exact this
        refine hReg rd _ hEq.symm hV1 ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, hR1]; dsimp only [RVal.eval]; rw [hPc, pc64_add_nat_c, BitVec.add_assoc]
      | val v =>
        rw [hR1] at hStep; dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep
        injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, hR1]; dsimp only [RVal.eval]; rw [hPc, pc64_add_nat_c]
    | _ => cases hStep
  | SLTI rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [withVal1_eq, CryptoRegs.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_c]
      by_cases hlt : (regs.get rs1).eval.slt (i.toBitVec.setWidth 32) = true
      · simp only [hlt, ↓reduceIte]; rfl
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
    | _ => cases hStep
  | SLTIU rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [withVal1_eq, CryptoRegs.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_c]
      by_cases hlt : (regs.get rs1).eval.ult (i.toBitVec.setWidth 32) = true
      · simp only [hlt, ↓reduceIte]; rfl
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
    | _ => cases hStep
  | XORI rd rs1 imm | ORI rd rs1 imm | ANDI rd rs1 imm =>
    cases imm with
    | int64 i =>
      dsimp only at hStep; rw [withVal1_eq, CryptoRegs.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits, bao1xCfg]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_c]; rfl
    | _ => cases hStep
  | SLLI rd rs1 sh | SRLI rd rs1 sh | SRAI rd rs1 sh =>
    dsimp only at hStep; split at hStep
    · rename_i hShB; have hSh : sh < 32 := Nat.blt_eq.mp hShB
      rw [withVal1_eq, CryptoRegs.withSet_eq] at hStep
      injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
      unfold execDecoded Instr.interp Operation.interp MachineData.setReg
      dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
      rw [decide_eq_true hSh]; dsimp only [evalEffectsMmio]
      rw [(hRegs rs1).1, hPc, pc64_add_nat_c]; rfl
    · cases hStep
  | ADD rd rs1 rs2 =>
    dsimp only at hStep
    cases hR1 : regs.get rs1 with
    | ptr tag base off =>
      cases hR2 : regs.get rs2 with
      | val v =>
        rw [hR1, hR2] at hStep; dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep
        injection hStep with hEq
        have hV1 : RVal.Valid mem (.ptr tag base (off + v)) := by
          have := (hRegs rs1).2; rw [hR1] at this; exact this
        refine hReg rd _ hEq.symm hV1 ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; dsimp only [RVal.eval]
        rw [hPc, pc64_add_nat_c, BitVec.add_assoc]
      | ptr _ _ _ =>
        rw [hR1, hR2] at hStep; dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep
        injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; dsimp only [RVal.eval]
        rw [hPc, pc64_add_nat_c]
    | val v1 =>
      cases hR2 : regs.get rs2 with
      | ptr tag base off =>
        rw [hR1, hR2] at hStep; dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep
        injection hStep with hEq
        have hV2 : RVal.Valid mem (.ptr tag base (off + v1)) := by
          have := (hRegs rs2).2; rw [hR2] at this; exact this
        refine hReg rd _ hEq.symm hV2 ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; dsimp only [RVal.eval]
        rw [hPc, pc64_add_nat_c, BitVec.add_comm v1 (base + off), BitVec.add_assoc]
      | val v2 =>
        rw [hR1, hR2] at hStep; dsimp only at hStep; rw [CryptoRegs.withSet_eq] at hStep
        injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
        unfold execDecoded Instr.interp Operation.interp MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg, RVal.eval]
        rw [(hRegs rs1).1, (hRegs rs2).1, hR1, hR2]; dsimp only [RVal.eval]
        rw [hPc, pc64_add_nat_c]
  | SLT rd rs1 rs2 =>
    dsimp only at hStep; rw [withVal2_eq, CryptoRegs.withSet_eq] at hStep
    injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [(hRegs rs1).1, (hRegs rs2).1, hPc, pc64_add_nat_c]
    by_cases hlt : (regs.get rs1).eval.slt (regs.get rs2).eval = true
    · simp only [hlt, ↓reduceIte]; rfl
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
  | SLTU rd rs1 rs2 =>
    dsimp only at hStep; rw [withVal2_eq, CryptoRegs.withSet_eq] at hStep
    injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [(hRegs rs1).1, (hRegs rs2).1, hPc, pc64_add_nat_c]
    by_cases hlt : (regs.get rs1).eval.ult (regs.get rs2).eval = true
    · simp only [hlt, ↓reduceIte]; rfl
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; rfl
  | SUB rd rs1 rs2 | SLL rd rs1 rs2 | XOR rd rs1 rs2 | SRL rd rs1 rs2 | SRA rd rs1 rs2
  | OR rd rs1 rs2 | AND rd rs1 rs2 | MUL rd rs1 rs2 | MULHU rd rs1 rs2 =>
    dsimp only at hStep; rw [withVal2_eq, CryptoRegs.withSet_eq] at hStep
    injection hStep with hEq; refine hReg rd _ hEq.symm trivial ?_
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, Config.bits, Xlen.bits, bao1xCfg]
    rw [(hRegs rs1).1, (hRegs rs2).1, hPc, pc64_add_nat_c]; rfl
  | JAL rd target =>
    cases target with
    | int64 imm =>
      dsimp only at hStep; split at hStep
      · rename_i hAlB
        have hAl : (cpc + imm.toBitVec.setWidth 32).toNat % 2 = 0 := beq_iff_eq.mp hAlB
        rw [CryptoRegs.withSet_eq] at hStep; injection hStep with hEq; subst hEq
        refine ⟨⟨{ stIn.data with regs := stIn.data.regs.set rd (cpc + BitVec.ofNat 32 sz) },
          pc64 (cpc + imm.toBitVec.setWidth 32)⟩, ?_,
          rfl, CryptoRegs.set_agrees hRegs rd (.val (cpc + BitVec.ofNat 32 sz)) trivial, hMem⟩
        unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
          MachineData.setReg
        dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
        rw [hPc, pc64_add_nat_c, pc32_pc64, pc64_add_int64_setWidth32_c]
        simp only [hAl, ↓reduceIte]; rfl
      · cases hStep
    | _ => cases hStep
  | JALR rd rs1 off =>
    cases off with
    | int64 imm =>
      dsimp only at hStep
      cases hRs1 : regs.get rs1 with
      | ptr _ _ _ => rw [hRs1] at hStep; cases hStep
      | val base =>
        rw [hRs1] at hStep; dsimp only at hStep; split at hStep
        · rename_i hAlB
          have hAl : ((base + imm.toBitVec.setWidth 32) &&& ~~~1#32).toNat % 2 = 0 :=
            beq_iff_eq.mp hAlB
          rw [CryptoRegs.withSet_eq] at hStep; injection hStep with hEq; subst hEq
          have hr : stIn.data.regs.get rs1 = base := by rw [(hRegs rs1).1, hRs1]; rfl
          refine ⟨⟨{ stIn.data with regs := stIn.data.regs.set rd (cpc + BitVec.ofNat 32 sz) },
            pc64 ((base + imm.toBitVec.setWidth 32) &&& ~~~1#32)⟩, ?_,
            rfl, CryptoRegs.set_agrees hRegs rd (.val (cpc + BitVec.ofNat 32 sz)) trivial, hMem⟩
          unfold execDecoded Instr.interp Operation.interp MachineData.setReg
          dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
                      bao1xCfg]
          rw [hr, hPc, pc64_add_nat_c, pc32_pc64]
          have hTgt : (Int64.ofBitVec
              ((base + imm.toBitVec.setWidth 32 &&& ~~~1#32).zeroExtend 64)).toBitVec.setWidth 32 =
              (base + imm.toBitVec.setWidth 32) &&& ~~~1#32 := pc32_pc64 _
          simp only [hTgt, hAl, ↓reduceIte]; rfl
        · cases hStep
    | _ => cases hStep
  | _ => cases hStep

private theorem cryptoSymMem_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {cs cs' : CryptoSymState} {frame : Mem 32 → Prop}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)}
    (hPc : stIn.pc = pc64 cs.pc)
    (hRegs : cs.regs.agrees cs.mem stIn.data.regs)
    (hMem : cs.mem.Matches frame stIn.data.dmem)
    (hStep : cryptoSymMem sz op cs = some cs') {uCause : Nat} :
    ∃ mach',
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
      cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
  rcases cs with ⟨cpc, regs, mem⟩; dsimp only at hPc hRegs hMem
  have hReg : ∀ (rd : Reg) (rv : RVal),
      cs' = ⟨cpc + BitVec.ofNat 32 sz, regs.set rd rv, mem⟩ → rv.Valid mem →
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause =
        some (⟨{ stIn.data with regs := stIn.data.regs.set rd rv.eval },
               pc64 (cpc + BitVec.ofNat 32 sz)⟩, log) →
      ∃ mach',
        evalEffectsMmio bao1xCfg.priv env stIn tick log
          (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
        cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
    intro rd rv hEq hV hEv; subst hEq
    exact ⟨_, hEv, rfl, CryptoRegs.set_agrees hRegs rd rv hV, hMem⟩
  unfold cryptoSymMem at hStep
  cases op with
  | LW rd me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep; cases reg with
          | byte _ _ _ => cases hStep
          | word base nWords words =>
            dsimp only at hStep; split at hStep
            · rename_i hCond; rw [CryptoRegs.withSet_eq] at hStep; injection hStep with hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              obtain ⟨Rest, ⟨hb4, hbWrap⟩, hSep, _⟩ := cryptoMem_focus hMem hG
              let eff := off + imm.toBitVec.setWidth 32
              have hAl0 : eff.toNat % 4 = 0 := hCond.1
              have hBnd0 : eff.toNat + 4 ≤ 4 * nWords := hCond.2
              have hIdxLt : eff.toNat / 4 < nWords := by omega
              have hMul4 : 4 * (eff.toNat / 4) = eff.toNat := by omega
              have hSp := wordRegion_sep_split base nWords (eff.toNat / 4) words hIdxLt (by omega)
              rw [hMul4, bv32_ofNat_toNat] at hSp; rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hAl := isAligned_w32_add base eff hb4 hAl0 (by omega)
              have hLoad := Mem.loadInt_sep (Int.toBytes 4 (words (eff.toNat / 4)).toInt)
                (base + eff) 4 _ stIn.data.dmem hSep (Int.toBytes_length 4 _) (by decide)
              have hBaseEq : pbase = base := by
                have hv := (hRegs breg).2; rw [hB] at hv
                exact hv.trans (CryptoMem.baseOf_eq_of_get hG)
              have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = base + eff := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              refine hReg rd _ hEq.symm trivial ?_
              unfold execDecoded Instr.interp Operation.interp MemExpr.eval
                MachineData.load MachineData.setReg
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                          MemWidth.bytes, MemWidth.bits, bao1xCfg, RVal.eval]
              simp only [hAddrEq, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio_c env stIn tick log .require_read_access (fun _ _ => rfl)]
              rw [hLoad]; dsimp only [evalEffectsMmio]
              rw [BitVec.ofInt_ofBytes_toBytes 32 4 rfl, bv32_signExtend_self_c,
                  hPc, pc64_add_nat_c]
            · cases hStep
    | _ => cases hStep
  | SW rs2 me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep; cases reg with
          | byte _ _ _ => cases hStep
          | word base nWords words =>
            dsimp only at hStep; split at hStep
            · rename_i hCond; rw [withVal1_eq, CryptoMem.withSet_eq] at hStep
              injection hStep with hEq; subst hEq
              simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hCond
              obtain ⟨Rest, ⟨hb4, hbWrap⟩, hSep, hRebuild⟩ := cryptoMem_focus hMem hG
              let eff := off + imm.toBitVec.setWidth 32
              let v := (regs.get rs2).eval
              have hAl0 : eff.toNat % 4 = 0 := hCond.1
              have hBnd0 : eff.toNat + 4 ≤ 4 * nWords := hCond.2
              have hIdxLt : eff.toNat / 4 < nWords := by omega
              have hMul4 : 4 * (eff.toNat / 4) = eff.toNat := by omega
              have hSp := wordRegion_sep_split base nWords (eff.toNat / 4) words hIdxLt (by omega)
              have hSp' := wordRegion_update_eq base nWords (eff.toNat / 4) words v
                hIdxLt (by omega)
              rw [hMul4, bv32_ofNat_toNat] at hSp hSp'; rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hAl := isAligned_w32_add base eff hb4 hAl0 (by omega)
              have hLoad := Mem.loadInt_sep (Int.toBytes 4 (words (eff.toNat / 4)).toInt)
                (base + eff) 4 _ stIn.data.dmem hSep (Int.toBytes_length 4 _) (by decide)
              have hSt := Mem.storeInt_sep (base + eff) 4
                (Int.toBytes 4 (words (eff.toNat / 4)).toInt)
                _ stIn.data.dmem ⟨hSep, Int.toBytes_length 4 _⟩ v.toInt
              rw [← Std.ExtHashMap.sep_assoc, ← hSp'] at hSt
              have hMem' := hRebuild (CryptoRegion.word base nWords
                  (fun j => if j == eff.toNat / 4 then v else words j))
                (Mem.storeInt stIn.data.dmem (base + eff) 4 v.toInt) ⟨hb4, hbWrap⟩ hSt
              have hBaseEq : pbase = base := by
                have hv := (hRegs breg).2; rw [hB] at hv
                exact hv.trans (CryptoMem.baseOf_eq_of_get hG)
              have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = base + eff := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              have hValEq : (stIn.data.regs.get rs2).setWidth 32 = v := by
                rw [bv32_setWidth_self_c, (hRegs rs2).1]
              refine ⟨⟨{ stIn.data with
                  dmem := Mem.storeInt stIn.data.dmem (base + eff) 4 v.toInt },
                pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_,
                rfl, CryptoRegs.agrees_set_mem hG rfl hRegs, hMem'⟩
              unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.store
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                          MemWidth.bytes, bao1xCfg]
              simp only [hAddrEq, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio_c env stIn tick log .require_write_access
                    (fun _ _ => rfl)]
              rw [hLoad, hValEq]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat_c]
            · cases hStep
    | _ => cases hStep
  | LBU rd me | LB rd me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep; cases reg with
          | word _ _ _ => cases hStep
          | byte base nBytes bytes =>
            dsimp only at hStep; split at hStep
            · rename_i hBndB
              have hBnd : (off + imm.toBitVec.setWidth 32).toNat < nBytes := Nat.blt_eq.mp hBndB
              rw [CryptoRegs.withSet_eq] at hStep; injection hStep with hEq
              obtain ⟨Rest, hbWrap, hSep, _⟩ := cryptoMem_focus hMem hG
              dsimp only [CryptoRegion.Valid] at hbWrap
              let eff := off + imm.toBitVec.setWidth 32
              have hSp := byteRegion_sep_split base nBytes eff.toNat bytes hBnd (by omega)
              rw [bv32_ofNat_toNat] at hSp; rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep [bytes eff.toNat] (base + eff) 1 _ stIn.data.dmem
                hSep rfl (by decide)
              have hBaseEq : pbase = base := by
                have hv := (hRegs breg).2; rw [hB] at hv
                exact hv.trans (CryptoMem.baseOf_eq_of_get hG)
              have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = base + eff := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              refine hReg rd _ hEq.symm trivial ?_
              unfold execDecoded Instr.interp Operation.interp MemExpr.eval
                MachineData.load MachineData.setReg
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                          MemWidth.bytes, MemWidth.bits, isAligned, bao1xCfg, RVal.eval]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio_c env stIn tick log .require_read_access (fun _ _ => rfl)]
              rw [hAddrEq, hLoad]; dsimp only [evalEffectsMmio]
              rw [bv8_ofInt_ofBytes, hPc, pc64_add_nat_c]
            · cases hStep
    | _ => cases hStep
  | SB rs2 me =>
    rcases me with ⟨breg, offset⟩; cases offset with
    | int64 imm =>
      dsimp only at hStep
      cases hB : regs.get breg with
      | val _ => rw [hB] at hStep; cases hStep
      | ptr tag pbase off =>
        rw [hB] at hStep; dsimp only at hStep
        cases hG : mem.get tag with
        | none => rw [hG] at hStep; cases hStep
        | some reg =>
          rw [hG] at hStep; cases reg with
          | word _ _ _ => cases hStep
          | byte base nBytes bytes =>
            dsimp only at hStep; split at hStep
            · rename_i hBndB
              have hBnd : (off + imm.toBitVec.setWidth 32).toNat < nBytes := Nat.blt_eq.mp hBndB
              rw [withVal1_eq, CryptoMem.withSet_eq] at hStep; injection hStep with hEq; subst hEq
              obtain ⟨Rest, hbWrap, hSep, hRebuild⟩ := cryptoMem_focus hMem hG
              dsimp only [CryptoRegion.Valid] at hbWrap
              let eff := off + imm.toBitVec.setWidth 32
              let b8 := (regs.get rs2).eval.setWidth 8
              have hSp := byteRegion_sep_split base nBytes eff.toNat bytes hBnd (by omega)
              have hSp' := byteRegion_update_eq base nBytes eff.toNat bytes
                (UInt8.ofBitVec b8) hBnd (by omega)
              rw [bv32_ofNat_toNat] at hSp hSp'; rw [hSp, Std.ExtHashMap.sep_assoc] at hSep
              have hLoad := Mem.loadInt_sep [bytes eff.toNat] (base + eff) 1 _ stIn.data.dmem
                hSep rfl (by decide)
              have hSt := Mem.storeInt_sep (base + eff) 1 [bytes eff.toNat] _ stIn.data.dmem
                ⟨hSep, rfl⟩ b8.toInt
              have hEqB : Int.toBytes 1 b8.toInt = [UInt8.ofBitVec b8] :=
                (u8Bytes_eq_toBytes (UInt8.ofBitVec b8)).symm
              rw [hEqB, ← Std.ExtHashMap.sep_assoc, ← hSp'] at hSt
              have hMem' := hRebuild (CryptoRegion.byte base nBytes
                  (fun j => if j == eff.toNat then UInt8.ofBitVec b8 else bytes j))
                (Mem.storeInt stIn.data.dmem (base + eff) 1 b8.toInt) hbWrap hSt
              have hBaseEq : pbase = base := by
                have hv := (hRegs breg).2; rw [hB] at hv
                exact hv.trans (CryptoMem.baseOf_eq_of_get hG)
              have hAddrEq : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = base + eff := by
                rw [(hRegs breg).1, hB]; dsimp only [RVal.eval, eff]
                rw [hBaseEq]; exact BitVec.add_assoc base off _
              have hValEq : (stIn.data.regs.get rs2).setWidth 8 = b8 := by rw [(hRegs rs2).1]
              refine ⟨⟨{ stIn.data with
                  dmem := Mem.storeInt stIn.data.dmem (base + eff) 1 b8.toInt },
                pc64 (cpc + BitVec.ofNat 32 sz)⟩, ?_,
                rfl, CryptoRegs.agrees_set_mem hG rfl hRegs, hMem'⟩
              unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.store
              dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                          MemWidth.bytes, isAligned, bao1xCfg]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [require_access_evalMmio_c env stIn tick log .require_write_access
                    (fun _ _ => rfl)]
              rw [hAddrEq, hLoad, hValEq]; dsimp only [evalEffectsMmio]; rw [hPc, pc64_add_nat_c]
            · cases hStep
    | _ => cases hStep
  | _ => cases hStep

private theorem cryptoSymOp_sound (env : MmioEnv 32) {sz : Nat} {op : Operation}
    {cs cs' : CryptoSymState} {frame : Mem 32 → Prop}
    {stIn : MachineState 32} {tick : Nat} {log : List (MmioEvent 32)} {uCause : Nat}
    (hPc : stIn.pc = pc64 cs.pc) (hRegs : cs.regs.agrees cs.mem stIn.data.regs)
    (hMem : cs.mem.Matches frame stIn.data.dmem) (hStep : cryptoSymOp sz op cs = some cs') :
    ∃ mach',
      evalEffectsMmio bao1xCfg.priv env stIn tick log
        (execDecoded bao1xCfg stIn sz ⟨op⟩ .done) uCause = some (mach', log) ∧
      cs'.Matches frame { mach := mach', mmioLog := log, tick := tick + 1 } := by
  unfold cryptoSymOp at hStep
  cases hA : cryptoSymAlu sz op cs with
  | some s => rw [hA] at hStep; injection hStep with hEq; subst hEq
              exact cryptoSymAlu_sound env hPc hRegs hMem hA
  | none => rw [hA] at hStep; exact cryptoSymMem_sound env hPc hRegs hMem hStep

private theorem cryptoSymStep_sound_gen (img : ByteArray) (env : MmioEnv 32)
    {sz : Nat} {op : Operation} {cs cs' : CryptoSymState}
    {frame : Mem 32 → Prop} {st : MmioState 32}
    (hMatch : cs.Matches frame st)
    (hInImg : pcInImage BOOT0_START img.size (pc64 cs.pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 cs.pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 cs.pc⟩ sz ⟨op⟩ .done)
    (hStep : cryptoSymOp sz op cs = some cs') :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧
      st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st' := by
  rcases hMatch with ⟨hPc, hRegs, hMem⟩
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  obtain ⟨mach', hEv, hMatch'⟩ :=
    cryptoSymOp_sound env (stIn := stIn) (tick := st.tick) (log := st.mmioLog)
      (uCause := unalignedCauseOfStep bao1xCfg img BOOT0_START stIn.pc) hPc hRegs hMem hStep
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨op⟩ .done := by dsimp only [stIn]; rw [hPc]; exact hStepB _
  exact ⟨{ mach := mach', mmioLog := st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩, rfl, hMatch'⟩

/-- **Multi-Step Verified-Trace SRAM+Register Soundness Directly on `Boot0Steps` (`<= std3`):** -/
theorem cryptoSymTrace_sound (env : MmioEnv 32) :
    ∀ (tr : List (BitVec 32 × Nat × Operation)) {cs cs' : CryptoSymState}
      {frame : Mem 32 → Prop} {st : MmioState 32},
      boot0CheckTrace tr → cs.Matches frame st → cryptoSymTrace tr cs = some cs' →
      ∃ st', Boot0Steps env tr.length st st' ∧ st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st'
  | [], _, _, _, st, _, hMatch, hRun => by
    unfold cryptoSymTrace at hRun; injection hRun with hEq; subst hEq
    exact ⟨st, .refl (cfg := bao1xCfg) st, rfl, hMatch⟩
  | (pc, sz, op) :: rest, ⟨cpc, regs, mem⟩, cs', frame, st, hChk, hMatch, hRun => by
    rcases hChk with ⟨hDec, hChkRest⟩; unfold cryptoSymTrace at hRun; split at hRun
    · rename_i hPcB; have hPcEq : cpc = pc := beq_iff_eq.mp hPcB; rw [← hPcEq] at hDec
      cases h1 : cryptoSymOp sz op ⟨cpc, regs, mem⟩ with
      | none => rw [h1] at hRun; cases hRun
      | some cs1 =>
        rw [h1] at hRun
        obtain ⟨st1, hStep1, hLog1, hMatch1⟩ := cryptoSymStep_sound_gen bao1xBoot0Bytes env hMatch
          (pcInImage_of_boot0FetchDecode_c hDec) (stepB_of_boot0FetchDecode hDec) h1
        obtain ⟨st2, hSteps2, hLog2, hMatch2⟩ :=
          cryptoSymTrace_sound env rest hChkRest hMatch1 hRun
        exact ⟨st2, .step hStep1 hSteps2, hLog2.trans hLog1, hMatch2⟩
    · cases hRun

theorem cryptoSymTrace_sound_of_isSome (env : MmioEnv 32)
    (tr : List (BitVec 32 × Nat × Operation)) {cs : CryptoSymState}
    {frame : Mem 32 → Prop} {st : MmioState 32}
    (hChk : boot0CheckTrace tr) (hMatch : cs.Matches frame st)
    (hOk : (cryptoSymTrace tr cs).isSome = true) :
    let cs' := (cryptoSymTrace tr cs).get hOk
    ∃ st', Boot0Steps env tr.length st st' ∧ st'.mmioLog = st.mmioLog ∧ cs'.Matches frame st' :=
  cryptoSymTrace_sound env tr hChk hMatch (Option.some_get hOk).symm

private theorem bv32_even_mask_lsb (ra : BitVec 32) (hAl : ra.toNat % 2 = 0) :
    (ra + (0 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = ra := by
  have h0 : (0 : Int64).toBitVec.setWidth 32 = 0#32 := rfl
  rw [h0, BitVec.add_zero]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases hi0 : i = 0
  · subst hi0
    have hlsb : ra.getLsbD 0 = false := by rw [BitVec.getLsbD, Nat.testBit_zero]; simp [hAl]
    rw [hlsb]; rfl
  · have h1 : (1#32).getLsbD i = false := by
      rw [BitVec.getLsbD, BitVec.toNat_ofNat]
      have : (1 % 2 ^ 32 : Nat) = 1 := rfl
      rw [this]; cases i with | zero => exact absurd rfl hi0 | succ _ => simp [Nat.testBit_succ]
    rw [h1]; simp [hi]

private theorem boot0Step_ret_gen (img : ByteArray) (env : MmioEnv 32)
    {st : MmioState 32} {pc ra : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hRa : st.mach.data.regs.get .ra = ra) (hAl : ra.toNat % 2 = 0)
    (hInImg : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨.JALR .x0 .ra (.int64 0)⟩ .done) :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 ra ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem := by
  have hMask := bv32_even_mask_lsb ra hAl
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨.JALR .x0 .ra (.int64 0)⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
      (execDecoded bao1xCfg stIn sz ⟨.JALR .x0 .ra (.int64 0)⟩ .done) uCause =
      some (⟨stIn.data, pc64 ra⟩, st.mmioLog) := by
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MachineData.setReg
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Config.ialign, Xlen.bits,
                bao1xCfg, RegFile.set]
    have hRaIn : stIn.data.regs.get .ra = ra := hRa
    have hTgt : (Int64.ofBitVec (ra.zeroExtend 64)).toBitVec.setWidth 32 = ra := pc32_pc64 ra
    simp only [hRaIn, hMask, hTgt, hAl, ↓reduceIte]; rfl
  exact ⟨{ mach := ⟨stIn.data, pc64 ra⟩, mmioLog := st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩, rfl, rfl, rfl, rfl⟩

theorem boot0Step_ret (env : MmioEnv 32) {st : MmioState 32} {pc ra : BitVec 32} {sz : Nat}
    (hPc : st.mach.pc = pc64 pc) (hRa : st.mach.data.regs.get .ra = ra) (hAl : ra.toNat % 2 = 0)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.JALR .x0 .ra (.int64 0)⟩)) :
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 ra ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem :=
  boot0Step_ret_gen bao1xBoot0Bytes env hPc hRa hAl
    (pcInImage_of_boot0FetchDecode_c hDec) (stepB_of_boot0FetchDecode hDec)

private theorem boot0Step_beq_gen (img : ByteArray) (env : MmioEnv 32)
    {st : MmioState 32} {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc) (hInImg : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨.BEQ rs1 rs2 (.int64 imm)⟩ .done)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.mach.data.regs.get rs1 == st.mach.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 nextPc ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem := by
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨.BEQ rs1 rs2 (.int64 imm)⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  by_cases heq : st.mach.data.regs.get rs1 = st.mach.data.regs.get rs2
  · have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
        (execDecoded bao1xCfg stIn sz ⟨.BEQ rs1 rs2 (.int64 imm)⟩ .done) uCause =
        some (⟨stIn.data, pc64 (pc + imm.toBitVec.setWidth 32)⟩, st.mmioLog) := by
      intro uCause
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_int64_setWidth32_c]
      have hC : (stIn.data.regs.get rs1 == stIn.data.regs.get rs2) = true := by
        dsimp only [stIn]; rw [heq]; exact beq_self_eq_true _
      rw [hC]; simp only [↓reduceIte, hAl]; rfl
    refine ⟨{ mach := ⟨stIn.data, pc64 (pc + imm.toBitVec.setWidth 32)⟩,
              mmioLog := st.mmioLog, tick := st.tick + 1 },
            ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
            rfl, by simp [heq], rfl, rfl⟩
  · have hne : (st.mach.data.regs.get rs1 == st.mach.data.regs.get rs2) = false :=
      beq_false_of_ne heq
    have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
        (execDecoded bao1xCfg stIn sz ⟨.BEQ rs1 rs2 (.int64 imm)⟩ .done) uCause =
        some (⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩, st.mmioLog) := by
      intro uCause
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat_c]
      have hC : (stIn.data.regs.get rs1 == stIn.data.regs.get rs2) = false := hne
      rw [hC]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    refine ⟨{ mach := ⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩,
              mmioLog := st.mmioLog, tick := st.tick + 1 },
            ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
            rfl, by simp [hne], rfl, rfl⟩

theorem boot0Step_beq (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BEQ rs1 rs2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.mach.data.regs.get rs1 == st.mach.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem :=
  boot0Step_beq_gen bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_c hDec)
    (stepB_of_boot0FetchDecode hDec) hAl

private theorem boot0Step_bne_gen (img : ByteArray) (env : MmioEnv 32)
    {st : MmioState 32} {pc : BitVec 32} {sz : Nat} {rs1 rs2 : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc) (hInImg : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨.BNE rs1 rs2 (.int64 imm)⟩ .done)
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.mach.data.regs.get rs1 != st.mach.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧ st'.mmioLog = st.mmioLog ∧
      st'.mach.pc = pc64 nextPc ∧ st'.mach.data.regs = st.mach.data.regs ∧
      st'.mach.data.dmem = st.mach.data.dmem := by
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨.BNE rs1 rs2 (.int64 imm)⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  by_cases heq : st.mach.data.regs.get rs1 = st.mach.data.regs.get rs2
  · have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
        (execDecoded bao1xCfg stIn sz ⟨.BNE rs1 rs2 (.int64 imm)⟩ .done) uCause =
        some (⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩, st.mmioLog) := by
      intro uCause
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_nat_c]
      have hC : (stIn.data.regs.get rs1 != stIn.data.regs.get rs2) = false := by
        dsimp only [stIn]; rw [heq]; exact bne_self_eq_false _
      rw [hC]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    refine ⟨{ mach := ⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩,
              mmioLog := st.mmioLog, tick := st.tick + 1 },
            ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
            rfl, by simp [heq], rfl, rfl⟩
  · have hne : (st.mach.data.regs.get rs1 != st.mach.data.regs.get rs2) = true :=
      bne_iff_ne.mpr heq
    have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
        (execDecoded bao1xCfg stIn sz ⟨.BNE rs1 rs2 (.int64 imm)⟩ .done) uCause =
        some (⟨stIn.data, pc64 (pc + imm.toBitVec.setWidth 32)⟩, st.mmioLog) := by
      intro uCause
      unfold execDecoded Instr.interp Operation.interp ConstExpr.evalBranchTarget
      dsimp only [evalEffectsMmio, Config.bits, Config.ialign, Xlen.bits, bao1xCfg]
      rw [hPc, pc64_add_int64_setWidth32_c]
      have hC : (stIn.data.regs.get rs1 != stIn.data.regs.get rs2) = true := hne
      rw [hC]; simp only [↓reduceIte, hAl]; rfl
    refine ⟨{ mach := ⟨stIn.data, pc64 (pc + imm.toBitVec.setWidth 32)⟩,
              mmioLog := st.mmioLog, tick := st.tick + 1 },
            ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩,
            rfl, by simp [hne], rfl, rfl⟩

theorem boot0Step_bne (env : MmioEnv 32) {st : MmioState 32} {pc : BitVec 32} {sz : Nat}
    {rs1 rs2 : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.BNE rs1 rs2 (.int64 imm)⟩))
    (hAl : (pc + imm.toBitVec.setWidth 32).toNat % 2 = 0) :
    let nextPc := if st.mach.data.regs.get rs1 != st.mach.data.regs.get rs2
      then pc + imm.toBitVec.setWidth 32 else pc + BitVec.ofNat 32 sz
    ∃ st', Boot0Step env st st' ∧ st'.mmioLog = st.mmioLog ∧ st'.mach.pc = pc64 nextPc ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem :=
  boot0Step_bne_gen bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_c hDec)
    (stepB_of_boot0FetchDecode hDec) hAl

private theorem boot0Step_mmio_sw_gen (img : ByteArray) (env : MmioEnv 32)
    {st : MmioState 32} {pc addr val : BitVec 32} {sz : Nat} {rs2 breg : Reg} {imm : Int64}
    (hPc : st.mach.pc = pc64 pc) (hInImg : pcInImage BOOT0_START img.size (pc64 pc))
    (hStepB : ∀ d : MachineData 32,
      stepB bao1xCfg img BOOT0_START ⟨d, pc64 pc⟩ .done =
        execDecoded bao1xCfg ⟨d, pc64 pc⟩ sz ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩ .done)
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val)
    (hAl : isAligned .W32 addr = true)
    (hUnmapped : Mem.loadInt st.mach.data.dmem addr 4 = none) :
    ∃ st', MmioByteStep bao1xCfg img BOOT0_START env st st' ∧
      st'.mmioLog = MmioEvent.write addr val 32 :: st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem := by
  let stIn : MachineState 32 :=
    ⟨{ st.mach.data with csrs := { st.mach.data.csrs with mip := env.extMip st.tick } }, st.mach.pc⟩
  have hStepBIn : stepB bao1xCfg img BOOT0_START stIn .done =
      execDecoded bao1xCfg stIn sz ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩ .done := by
    dsimp only [stIn]; rw [hPc]; exact hStepB _
  have hEv : ∀ uCause, evalEffectsMmio bao1xCfg.priv env stIn st.tick st.mmioLog
      (execDecoded bao1xCfg stIn sz ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩ .done) uCause =
      some (⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩,
            MmioEvent.write addr val 32 :: st.mmioLog) := by
    intro uCause
    unfold execDecoded Instr.interp Operation.interp MemExpr.eval MachineData.store
    dsimp only [evalEffectsMmio, ConstExpr.interp!, Config.bits, Xlen.bits,
                MemWidth.bytes, bao1xCfg]
    have hAIn : stIn.data.regs.get breg + imm.toBitVec.setWidth 32 = addr := hAddr
    have hVIn : (stIn.data.regs.get rs2).setWidth 32 = val := by
      rw [bv32_setWidth_self_c]; exact hVal
    simp only [hAIn, hAl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [require_access_evalMmio_c env stIn st.tick st.mmioLog .require_write_access
          (fun _ _ => rfl)]
    rw [show Mem.loadInt stIn.data.dmem addr 4 = none from hUnmapped]
    dsimp only [evalEffectsMmio]; rw [hVIn, hPc, pc64_add_nat_c]
    have hZ : val.zeroExtend 32 = val := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hZ]
  exact ⟨{ mach := ⟨stIn.data, pc64 (pc + BitVec.ofNat 32 sz)⟩,
           mmioLog := MmioEvent.write addr val 32 :: st.mmioLog, tick := st.tick + 1 },
         ⟨by rw [hPc]; exact hInImg, by dsimp only; rw [hStepBIn, hEv]⟩, rfl, rfl, rfl, rfl⟩

theorem cryptoStep_mmio_sw (env : MmioEnv 32) {st : MmioState 32} {pc addr val : BitVec 32}
    {sz : Nat} {rs2 breg : Reg} {imm : Int64} (hPc : st.mach.pc = pc64 pc)
    (hDec : boot0FetchDecode pc = some (sz, ⟨.SW rs2 ⟨breg, .int64 imm⟩⟩))
    (hAddr : st.mach.data.regs.get breg + imm.toBitVec.setWidth 32 = addr)
    (hVal : st.mach.data.regs.get rs2 = val) (hAl : isAligned .W32 addr = true)
    (hUnmapped : Mem.loadInt st.mach.data.dmem addr 4 = none) :
    ∃ st', Boot0Step env st st' ∧
      st'.mmioLog = MmioEvent.write addr val 32 :: st.mmioLog ∧
      st'.mach.pc = pc64 (pc + BitVec.ofNat 32 sz) ∧
      st'.mach.data.regs = st.mach.data.regs ∧ st'.mach.data.dmem = st.mach.data.dmem :=
  boot0Step_mmio_sw_gen bao1xBoot0Bytes env hPc (pcInImage_of_boot0FetchDecode_c hDec)
    (stepB_of_boot0FetchDecode hDec) hAddr hVal hAl hUnmapped

@[expose] def mkCryptoRegs (rf : RegFile 32) : List (Reg × RVal) → CryptoRegs
  | [] => CryptoRegs.ofRegFile rf
  | (reg, rv) :: rest => (mkCryptoRegs rf rest).set reg rv

theorem mkCryptoRegs_agrees (m : CryptoMem) (rf : RegFile 32) :
    ∀ (ovs : List (Reg × RVal)),
      (∀ p ∈ ovs, p.1 ≠ .x0 ∧ rf.get p.1 = p.2.eval ∧ p.2.Valid m) →
      (mkCryptoRegs rf ovs).agrees m rf
  | [], _ => CryptoRegs.ofRegFile_agrees m rf
  | (reg, rv) :: rest, hOvs => by
    have ih := mkCryptoRegs_agrees m rf rest (fun p hp => hOvs p (List.mem_cons_of_mem _ hp))
    have hHead := hOvs (reg, rv) (List.mem_cons_self ..)
    have hRfEq : rf.set reg rv.eval = rf := by
      rw [← hHead.2.1]; exact RegFile.set_get_self rf reg
    have hSet := CryptoRegs.set_agrees ih reg rv hHead.2.2
    rwa [hRfEq] at hSet

theorem option_map_some_exists {α β : Type} {o : Option α} {f : α → β} {v : β}
    (h : o.map f = some v) : ∃ a : α, o = some a ∧ f a = v := by
  cases o with
  | none => cases h
  | some a => simp only [Option.map_some, Option.some.injEq] at h; exact ⟨a, rfl, h⟩


end

/-! ## Axiom Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.cryptoSymTrace_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cryptoSymTrace_sound

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.boot0Step_ret'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boot0Step_ret

/--
info: 'LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.cryptoStep_mmio_sw'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cryptoStep_mmio_sw

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
