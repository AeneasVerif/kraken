/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Core0FieldOps
import Kraken.RISCV.Regs

/-!
# Core 0 Utility & I/O Subroutines (`P256.Ecdsa3Bio.Core0Utils`)

Machine-code `C0Reach` (`CTByteSem` `CtProfile.bao1x`) + `CoreIoExec 0` contracts for:
- `fe_cneg_p` (`0x610..0x664`) → `P256FieldMath.feCnegP`
- `c0_cmov8` (`0x7de..0x7f6`) → branchless 8-word conditional move
- `c0_pop16_8` / `c0_pop16_n` (`0x7a8..0x7b6`) → `CoreIoExec 0` FIFO 0 pop loop
- `c0_push19_8` (`0x7b6..0x7c4`) → `CoreIoExec 0` FIFO 3 push loop
- `c0_wait_ev` (`0x7c4..0x7cc`) → `CoreIoExec 0` event mask/wait/clear
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

/-! ## 1. `fe_cneg_p` (`0x610..0x664`) -/

/-- Exact `CtProfile.bao1x` leakage trace of `fe_cneg_p` (`0x610..0x664`). -/
noncomputable def feCnegPLeak (out src retPc : BitVec 32) : LeakTrace 32 :=
  [ .fetch 0x610#32 4
  , .fetch 0x614#32 2, .load src .W32, .fetch 0x616#32 2, .fetch 0x618#32 2, .store out .W32
  , .fetch 0x61a#32 2, .load (src + 4#32) .W32, .fetch 0x61c#32 2
  , .fetch 0x61e#32 2, .store (out + 4#32) .W32
  , .fetch 0x620#32 2, .load (src + 8#32) .W32, .fetch 0x622#32 2
  , .fetch 0x624#32 2, .store (out + 8#32) .W32
  , .fetch 0x626#32 2, .load (src + 12#32) .W32, .fetch 0x628#32 2, .fetch 0x62a#32 2
  , .fetch 0x62c#32 2, .store (out + 12#32) .W32
  , .fetch 0x62e#32 2, .load (src + 16#32) .W32, .fetch 0x630#32 4
  , .fetch 0x634#32 2, .fetch 0x636#32 2, .fetch 0x638#32 2, .store (out + 16#32) .W32
  , .fetch 0x63a#32 2, .load (src + 20#32) .W32, .fetch 0x63c#32 4
  , .fetch 0x640#32 2, .fetch 0x642#32 2, .fetch 0x644#32 2, .store (out + 20#32) .W32
  , .fetch 0x646#32 2, .load (src + 24#32) .W32, .fetch 0x648#32 4
  , .fetch 0x64c#32 2, .fetch 0x64e#32 2, .fetch 0x650#32 2
  , .fetch 0x652#32 2, .store (out + 24#32) .W32
  , .fetch 0x654#32 4, .fetch 0x658#32 2, .load (src + 28#32) .W32
  , .fetch 0x65a#32 2, .fetch 0x65c#32 2, .fetch 0x65e#32 2
  , .fetch 0x660#32 2, .store (out + 28#32) .W32
  , .fetch 0x662#32 2, .jalr retPc ]

private noncomputable def feCnegPBlock : List (Nat × Instr) :=
  [ (4, ⟨.SUB .x8 .x0 .x12⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 0 }⟩), (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 4 }⟩), (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 4 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 8 }⟩), (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 8 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 12 }⟩), (2, ⟨.XOR .x13 .x13 .x8⟩)
  , (2, ⟨.ADD .x13 .x13 .x12⟩), (2, ⟨.SW .x13 { base := .x10, offset := .int64 12 }⟩)
  , (2, ⟨.LW .x15 { base := .x11, offset := .int64 16 }⟩), (4, ⟨.SLTU .x14 .x13 .x12⟩)
  , (2, ⟨.XOR .x15 .x15 .x8⟩), (2, ⟨.ADD .x15 .x15 .x14⟩)
  , (2, ⟨.SW .x15 { base := .x10, offset := .int64 16 }⟩)
  , (2, ⟨.LW .x13 { base := .x11, offset := .int64 20 }⟩), (4, ⟨.SLTU .x14 .x15 .x14⟩)
  , (2, ⟨.XOR .x13 .x13 .x8⟩), (2, ⟨.ADD .x13 .x13 .x14⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 20 }⟩)
  , (2, ⟨.LW .x15 { base := .x11, offset := .int64 24 }⟩), (4, ⟨.SLTU .x14 .x13 .x14⟩)
  , (2, ⟨.ADD .x14 .x14 .x12⟩), (2, ⟨.XOR .x15 .x15 .x8⟩), (2, ⟨.ADD .x15 .x15 .x14⟩)
  , (2, ⟨.SW .x15 { base := .x10, offset := .int64 24 }⟩)
  , (4, ⟨.SLTU .x14 .x15 .x14⟩), (2, ⟨.LW .x13 { base := .x11, offset := .int64 28 }⟩)
  , (2, ⟨.SUB .x12 .x12 .x14⟩), (2, ⟨.XOR .x13 .x13 .x8⟩), (2, ⟨.SUB .x13 .x13 .x12⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 28 }⟩)
  , (2, ⟨.JALR .x0 .x1 (.int64 0)⟩) ]

private theorem feCnegPBlock_ok :
    checkPureBlockHws (c0TextHws.drop (0x610 / 2)) feCnegPBlock = true := by
  decide +kernel

/-- Pure 8-limb output of `fe_cneg_p` (`0x610..0x664`). -/
def feCnegPLimbs (x0 x1 x2 x3 x4 x5 x6 x7 neg : BitVec 32) : List (BitVec 32) :=
  let m := 0#32 - neg
  let z0 := x0 ^^^ m
  let z1 := x1 ^^^ m
  let z2 := x2 ^^^ m
  let z3 := (x3 ^^^ m) + neg
  let c3 : BitVec 32 := if z3.ult neg then 1#32 else 0#32
  let z4 := (x4 ^^^ m) + c3
  let c4 : BitVec 32 := if z4.ult c3 then 1#32 else 0#32
  let z5 := (x5 ^^^ m) + c4
  let c5 : BitVec 32 := if z5.ult c4 then 1#32 else 0#32
  let c5n := c5 + neg
  let z6 := (x6 ^^^ m) + c5n
  let c6 : BitVec 32 := if z6.ult c5n then 1#32 else 0#32
  let d7 := neg - c6
  let z7 := (x7 ^^^ m) - d7
  [z0, z1, z2, z3, z4, z5, z6, z7]

private theorem feCnegP_nat_one
    {x0 x1 x2 x3 x4 x5 x6 x7 z0 z1 z2 z3 c3 z4 c4 z5 c5 c5n z6 c6 d7 z7 b7 : Nat}
    (hx : x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7 < p256)
    (hz0 : z0 = 2 ^ 32 - 1 - x0) (hz1 : z1 = 2 ^ 32 - 1 - x1) (hz2 : z2 = 2 ^ 32 - 1 - x2)
    (hx0 : x0 < 2 ^ 32) (hx1 : x1 < 2 ^ 32) (hx2 : x2 < 2 ^ 32) (hx3 : x3 < 2 ^ 32)
    (hx4 : x4 < 2 ^ 32) (hx5 : x5 < 2 ^ 32) (hx6 : x6 < 2 ^ 32) (hx7 : x7 < 2 ^ 32)
    (hz3 : z3 < 2 ^ 32) (hz4 : z4 < 2 ^ 32) (hz5 : z5 < 2 ^ 32) (hz6 : z6 < 2 ^ 32)
    (hz7 : z7 < 2 ^ 32)
    (e3 : z3 + c3 * 2 ^ 32 = (2 ^ 32 - 1 - x3) + 1)
    (e4 : z4 + c4 * 2 ^ 32 = (2 ^ 32 - 1 - x4) + c3)
    (e5 : z5 + c5 * 2 ^ 32 = (2 ^ 32 - 1 - x5) + c4)
    (hc5n : c5n = c5 + 1)
    (e6 : z6 + c6 * 2 ^ 32 = (2 ^ 32 - 1 - x6) + c5n)
    (hd7 : d7 + c6 = 1)
    (e7 : z7 + d7 = (2 ^ 32 - 1 - x7) + b7 * 2 ^ 32) :
    z0 + 2 ^ 32 * z1 + 2 ^ 64 * z2 + 2 ^ 96 * z3 +
      2 ^ 128 * z4 + 2 ^ 160 * z5 + 2 ^ 192 * z6 + 2 ^ 224 * z7 =
    p256 - (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7) := by
  have hp : (p256 : Int) = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by decide
  have hsumI : (z0 : Int) + 2 ^ 32 * z1 + 2 ^ 64 * z2 + 2 ^ 96 * z3 +
      2 ^ 128 * z4 + 2 ^ 160 * z5 + 2 ^ 192 * z6 + 2 ^ 224 * z7 +
      (x0 + 2 ^ 32 * x1 + 2 ^ 64 * x2 + 2 ^ 96 * x3 +
      2 ^ 128 * x4 + 2 ^ 160 * x5 + 2 ^ 192 * x6 + 2 ^ 224 * x7) =
      (p256 : Int) + b7 * 2 ^ 256 := by
    have i0 : (z0 : Int) + x0 = 2 ^ 32 - 1 := by omega
    have i1 : (z1 : Int) + x1 = 2 ^ 32 - 1 := by omega
    have i2 : (z2 : Int) + x2 = 2 ^ 32 - 1 := by omega
    have i3 : (z3 : Int) + c3 * 2 ^ 32 + x3 = 2 ^ 32 := by omega
    have i4 : (z4 : Int) + c4 * 2 ^ 32 + x4 = 2 ^ 32 - 1 + c3 := by omega
    have i5 : (z5 : Int) + c5 * 2 ^ 32 + x5 = 2 ^ 32 - 1 + c4 := by omega
    have i6 : (z6 : Int) + c6 * 2 ^ 32 + x6 = 2 ^ 32 - 1 + c5 + 1 := by omega
    have i7 : (z7 : Int) + d7 + x7 = 2 ^ 32 - 1 + b7 * 2 ^ 32 := by omega
    have id7 : (d7 : Int) + c6 = 1 := by omega
    grind
  have hlt : z0 + 2 ^ 32 * z1 + 2 ^ 64 * z2 + 2 ^ 96 * z3 +
      2 ^ 128 * z4 + 2 ^ 160 * z5 + 2 ^ 192 * z6 + 2 ^ 224 * z7 < 2 ^ 256 := by omega
  have hp_lt := p256_lt_pow256
  omega

theorem feCnegPLimbs_eval8 (x0 x1 x2 x3 x4 x5 x6 x7 neg : BitVec 32)
    (hneg : neg = 0#32 ∨ neg = 1#32)
    (hlt : eval8 [x0, x1, x2, x3, x4, x5, x6, x7] < p256) :
    eval8 (feCnegPLimbs x0 x1 x2 x3 x4 x5 x6 x7 neg) =
      feCnegP (eval8 [x0, x1, x2, x3, x4, x5, x6, x7]) (neg == 1#32) := by
  rcases hneg with rfl | rfl
  · simp [feCnegPLimbs, feCnegP, BitVec.ult]
  · simp only [feCnegPLimbs, feCnegP, beq_self_eq_true, ↓reduceIte]
    rw [eval8_8] at hlt
    rw [eval8_8, eval8_8]
    generalize hz3 : (x3 ^^^ (0#32 - 1#32)) + 1#32 = z3
    generalize hc3 : (if z3.ult 1#32 then 1#32 else 0#32) = c3
    generalize hz4 : (x4 ^^^ (0#32 - 1#32)) + c3 = z4
    generalize hc4 : (if z4.ult c3 then 1#32 else 0#32) = c4
    generalize hz5 : (x5 ^^^ (0#32 - 1#32)) + c4 = z5
    generalize hc5 : (if z5.ult c4 then 1#32 else 0#32) = c5
    generalize hc5n : c5 + 1#32 = c5n
    generalize hz6 : (x6 ^^^ (0#32 - 1#32)) + c5n = z6
    generalize hc6 : (if z6.ult c5n then 1#32 else 0#32) = c6
    generalize hd7 : 1#32 - c6 = d7
    generalize hz7 : (x7 ^^^ (0#32 - 1#32)) - d7 = z7
    have e3 : z3.toNat + c3.toNat * 2 ^ 32 = (2 ^ 32 - 1 - x3.toNat) + 1 := by
      rw [← hc3, bv32_ult_toNat, ← hz3, ← bv32_xor_allOnes x3]
      exact bv32_add_carry (x3 ^^^ (0#32 - 1#32)) 1#32
    have e4 : z4.toNat + c4.toNat * 2 ^ 32 = (2 ^ 32 - 1 - x4.toNat) + c3.toNat := by
      rw [← hc4, bv32_ult_toNat, ← hz4, ← bv32_xor_allOnes x4]
      exact bv32_add_carry (x4 ^^^ (0#32 - 1#32)) c3
    have e5 : z5.toNat + c5.toNat * 2 ^ 32 = (2 ^ 32 - 1 - x5.toNat) + c4.toNat := by
      rw [← hc5, bv32_ult_toNat, ← hz5, ← bv32_xor_allOnes x5]
      exact bv32_add_carry (x5 ^^^ (0#32 - 1#32)) c4
    have hc5_le : c5.toNat ≤ 1 := by rw [← hc5, bv32_ult_toNat]; split <;> omega
    have hc5n' : c5n.toNat = c5.toNat + 1 := by
      rw [← hc5n, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
      omega
    have e6 : z6.toNat + c6.toNat * 2 ^ 32 = (2 ^ 32 - 1 - x6.toNat) + c5n.toNat := by
      rw [← hc6, bv32_ult_toNat, ← hz6, ← bv32_xor_allOnes x6]
      exact bv32_add_carry (x6 ^^^ (0#32 - 1#32)) c5n
    have hc6_le : c6.toNat ≤ 1 := by rw [← hc6, bv32_ult_toNat]; split <;> omega
    have hd7' : d7.toNat + c6.toNat = 1 := by
      rw [← hd7, BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl]
      omega
    have e7 : z7.toNat + d7.toNat =
        (2 ^ 32 - 1 - x7.toNat) + (if (x7 ^^^ (0#32 - 1#32)).ult d7 then 1 else 0) * 2 ^ 32 := by
      rw [← hz7, ← bv32_xor_allOnes x7]
      exact bv32_sub_borrow (x7 ^^^ (0#32 - 1#32)) d7
    exact feCnegP_nat_one hlt (bv32_xor_allOnes x0) (bv32_xor_allOnes x1) (bv32_xor_allOnes x2)
      x0.isLt x1.isLt x2.isLt x3.isLt x4.isLt x5.isLt x6.isLt x7.isLt
      z3.isLt z4.isLt z5.isLt z6.isLt z7.isLt e3 e4 e5 hc5n' e6 hd7' e7

/-- **Verified `fe_cneg_p` (`0x610..0x664`):** branchlessly computes `neg ? (p256 - x) : x` at
`out` with aliasing-safe `SlotCompat out src`. -/
theorem feCnegP_reach {d : MachineData 32} {out src neg retPc : BitVec 32}
    {xs old : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = out) (ha1 : d.regs.get .x11 = src) (ha2 : d.regs.get .x12 = neg)
    (hra : d.regs.get .x1 = retPc)
    (halO : out.toNat % 4 = 0) (halS : src.toNat % 4 = 0) (hret : retPc.toNat % 2 = 0)
    (hc : SlotCompat out src) (hneg : neg = 0#32 ∨ neg = 1#32)
    (hxs : xs.length = 8) (hold : old.length = 8) (hlt : eval8 xs < p256)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes old).At out) ⋆ R)
    (hS : HasWords32 d.dmem src xs) :
    ∃ zs dm' r',
      zs.length = 8 ∧
      eval8 zs = feCnegP (eval8 xs) (neg == 1#32) ∧
      (dm' =⋆ Eq ((words32ToBytes zs).At out) ⋆ R) ∧
      r'.get .x10 = out ∧ r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧
      r'.get .x5 = d.regs.get .x5 ∧ r'.get .x6 = d.regs.get .x6 ∧ r'.get .x7 = d.regs.get .x7 ∧
      C0Reach ⟨d, Int64.ofNat 0x610⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (feCnegPLeak out src retPc) := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3,
    _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hxs
  have hfit : ∀ ws : List (BitVec 32), ws.length = 8 → 4 * ws.length ≤ 2 ^ 32 := fun _ h => by omega
  have halK : ∀ k, k % 4 = 0 → (src + BitVec.ofNat 32 k).toNat % 4 = 0 := fun k hk => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hneS : ∀ i j : Nat, i < 8 → j < 8 → i < j →
      ∀ (dm : Mem 32) (v w : BitVec 32), HasWord32 dm (src + BitVec.ofNat 32 (4 * j)) w →
        HasWord32 (Mem.storeInt dm (out + BitVec.ofNat 32 (4 * i)) 4 v.toInt)
          (src + BitVec.ofNat 32 (4 * j)) w := fun i j hi hj hij dm v w hw =>
    hasWord32_storeInt_of_ne_aligned hw (halK (4 * j) (by omega))
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (slotCompat_ne_gt hc hi hj hij)
  have heval := feCnegPLimbs_eval8 x0 x1 x2 x3 x4 x5 x6 x7 neg hneg hlt
  unfold feCnegPLimbs at heval
  dsimp only at heval
  generalize hm_eq : (0#32 : BitVec 32) - neg = m at heval
  generalize hz0 : x0 ^^^ m = z0 at heval
  generalize hz1 : x1 ^^^ m = z1 at heval
  generalize hz2 : x2 ^^^ m = z2 at heval
  generalize hx3m : x3 ^^^ m = x3m
  generalize hz3 : x3m + neg = z3
  generalize hc3 : (if z3.ult neg then 1#32 else 0#32) = c3
  generalize hx4m : x4 ^^^ m = x4m
  generalize hz4 : x4m + c3 = z4
  generalize hc4 : (if z4.ult c3 then 1#32 else 0#32) = c4
  generalize hx5m : x5 ^^^ m = x5m
  generalize hz5 : x5m + c4 = z5
  generalize hc5 : (if z5.ult c4 then 1#32 else 0#32) = c5
  generalize hc5n : c5 + neg = c5n
  generalize hx6m : x6 ^^^ m = x6m
  generalize hz6 : x6m + c5n = z6
  generalize hc6 : (if z6.ult c5n then 1#32 else 0#32) = c6
  generalize hd7 : neg - c6 = d7
  generalize hx7m : x7 ^^^ m = x7m
  generalize hz7 : x7m - d7 = z7
  have heval' : eval8 [z0, z1, z2, z3, z4, z5, z6, z7] =
      feCnegP (eval8 [x0, x1, x2, x3, x4, x5, x6, x7]) (neg == 1#32) := by
    rw [← hz7, ← hx7m, ← hd7, ← hc6, ← hz6, ← hx6m, ← hc5n, ← hc5, ← hz5, ← hx5m,
      ← hc4, ← hz4, ← hx4m, ← hc3, ← hz3, ← hx3m]
    exact heval
  let r0 := d.regs.set .x8 m
  have s0 := C0Reach.step_alu (d := d) (regs' := r0)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 0) (pc := 0x610)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r0, ha2, hm_eq])
  have s1 := C0Reach.step_lw (d := { d with regs := r0 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 1) (pc := 0x614)
      (by decide) (by decide) (by decide)) (by simp [r0, ha1]) (by simpa using hS 0 (by simp)) halS
  let r1 := (r0.set .x13 x0).set .x13 z0
  have s2 := C0Reach.step_alu (d := { d with regs := r0.set .x13 x0 }) (regs' := r1)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 2) (pc := 0x616)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r1, r0, hz0])
  have ⟨hm0, s3⟩ := C0Reach.step_sw_words (d := { d with regs := r1 }) (ws := old) (R := R)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 3) (pc := 0x618)
      (by decide) (by decide) (by decide)) hmem (k := 0) (by omega) (hfit _ hold) halO
    (by simp [r1, r0, ha0])
  have hr1_13 : r1.get .x13 = z0 := by simp [r1]
  let dm0 := Mem.storeInt d.dmem (out + BitVec.ofNat 32 (4 * 0)) 4 z0.toInt
  let w0s := old.set 0 z0
  have hS0 : ∀ j (hj : j < 8), 0 < j → HasWord32 dm0 (src + BitVec.ofNat 32 (4 * j))
      ([x0, x1, x2, x3, x4, x5, x6, x7][j]'(by simp; omega)) :=
    fun j hj hij => hneS 0 j (by omega) hj hij _ _ _ (hS j (by simp; omega))
  have s4 := C0Reach.step_lw (d := { d with regs := r1, dmem := dm0 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 4) (pc := 0x61a)
      (by decide) (by decide) (by decide)) (by simp [r1, r0, ha1])
    (hS0 1 (by omega) (by omega)) (halK 4 rfl)
  let r2 := (r1.set .x13 x1).set .x13 z1
  have s5 := C0Reach.step_alu (d := { d with regs := r1.set .x13 x1, dmem := dm0 }) (regs' := r2)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 5) (pc := 0x61c)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r2, r1, r0, hz1])
  have ⟨hm1, s6⟩ := C0Reach.step_sw_words (d := { d with regs := r2, dmem := dm0 }) (ws := w0s)
    (R := R) (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 6) (pc := 0x61e)
      (by decide) (by decide) (by decide)) (by simpa only [hr1_13] using hm0) (k := 1)
    (by simp [w0s, hold]) (hfit _ (by simp [w0s, hold])) halO (by simp [r2, r1, r0, ha0])
  have hr2_13 : r2.get .x13 = z1 := by simp [r2]
  let dm1 := Mem.storeInt dm0 (out + BitVec.ofNat 32 (4 * 1)) 4 z1.toInt
  let w1s := w0s.set 1 z1
  have hS1 : ∀ j (hj : j < 8), 1 < j → HasWord32 dm1 (src + BitVec.ofNat 32 (4 * j))
      ([x0, x1, x2, x3, x4, x5, x6, x7][j]'(by simp; omega)) :=
    fun j hj hij => hneS 1 j (by omega) hj hij _ _ _ (hS0 j hj (by omega))
  have s7 := C0Reach.step_lw (d := { d with regs := r2, dmem := dm1 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 7) (pc := 0x620)
      (by decide) (by decide) (by decide)) (by simp [r2, r1, r0, ha1])
    (hS1 2 (by omega) (by omega)) (halK 8 rfl)
  let r3 := (r2.set .x13 x2).set .x13 z2
  have s8 := C0Reach.step_alu (d := { d with regs := r2.set .x13 x2, dmem := dm1 }) (regs' := r3)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 8) (pc := 0x622)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r3, r2, r1, r0, hz2])
  have ⟨hm2, s9⟩ := C0Reach.step_sw_words (d := { d with regs := r3, dmem := dm1 }) (ws := w1s)
    (R := R) (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 9) (pc := 0x624)
      (by decide) (by decide) (by decide)) (by simpa only [hr2_13] using hm1) (k := 2)
    (by simp [w1s, w0s, hold]) (hfit _ (by simp [w1s, w0s, hold])) halO
    (by simp [r3, r2, r1, r0, ha0])
  have hr3_13 : r3.get .x13 = z2 := by simp [r3]
  let dm2 := Mem.storeInt dm1 (out + BitVec.ofNat 32 (4 * 2)) 4 z2.toInt
  let w2s := w1s.set 2 z2
  have hS2 : ∀ j (hj : j < 8), 2 < j → HasWord32 dm2 (src + BitVec.ofNat 32 (4 * j))
      ([x0, x1, x2, x3, x4, x5, x6, x7][j]'(by simp; omega)) :=
    fun j hj hij => hneS 2 j (by omega) hj hij _ _ _ (hS1 j hj (by omega))
  have s10 := C0Reach.step_lw (d := { d with regs := r3, dmem := dm2 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 10) (pc := 0x626)
      (by decide) (by decide) (by decide)) (by simp [r3, r2, r1, r0, ha1])
    (hS2 3 (by omega) (by omega)) (halK 12 rfl)
  let r4a := (r3.set .x13 x3).set .x13 x3m
  have s11 := C0Reach.step_alu (d := { d with regs := r3.set .x13 x3, dmem := dm2 }) (regs' := r4a)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 11) (pc := 0x628)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r4a, r3, r2, r1, r0, hx3m])
  let r4 := r4a.set .x13 z3
  have s12 := C0Reach.step_alu (d := { d with regs := r4a, dmem := dm2 }) (regs' := r4)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 12) (pc := 0x62a)
      (by decide) (by decide) (by decide))
      (by simp [c0EvalAluOp, r4, r4a, r3, r2, r1, r0, ha2, hz3])
  have ⟨hm3, s13⟩ := C0Reach.step_sw_words (d := { d with regs := r4, dmem := dm2 }) (ws := w2s)
    (R := R) (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok
      (k := 13) (pc := 0x62c)
      (by decide) (by decide) (by decide)) (by simpa only [hr3_13] using hm2) (k := 3)
    (by simp [w2s, w1s, w0s, hold]) (hfit _ (by simp [w2s, w1s, w0s, hold])) halO
    (by simp [r4, r4a, r3, r2, r1, r0, ha0])
  have hr4_13 : r4.get .x13 = z3 := by simp [r4]
  let dm3 := Mem.storeInt dm2 (out + BitVec.ofNat 32 (4 * 3)) 4 z3.toInt
  let w3s := w2s.set 3 z3
  have hS3 : ∀ j (hj : j < 8), 3 < j → HasWord32 dm3 (src + BitVec.ofNat 32 (4 * j))
      ([x0, x1, x2, x3, x4, x5, x6, x7][j]'(by simp; omega)) :=
    fun j hj hij => hneS 3 j (by omega) hj hij _ _ _ (hS2 j hj (by omega))
  have s14 := C0Reach.step_lw (d := { d with regs := r4, dmem := dm3 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 14) (pc := 0x62e)
      (by decide) (by decide) (by decide)) (by simp [r4, r4a, r3, r2, r1, r0, ha1])
    (hS3 4 (by omega) (by omega)) (halK 16 rfl)
  let r5a := (r4.set .x15 x4).set .x14 c3
  have s15 := C0Reach.step_alu (d := { d with regs := r4.set .x15 x4, dmem := dm3 }) (regs' := r5a)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 15) (pc := 0x630)
      (by decide) (by decide) (by decide))
      (by simp [c0EvalAluOp, r5a, r4, r4a, r3, r2, r1, r0, ha2, hc3])
  let r5b := r5a.set .x15 x4m
  have s16 := C0Reach.step_alu (d := { d with regs := r5a, dmem := dm3 }) (regs' := r5b)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 16) (pc := 0x634)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r5b, r5a, r4, r4a, r3, r2, r1, r0, hx4m])
  let r5 := r5b.set .x15 z4
  have s17 := C0Reach.step_alu (d := { d with regs := r5b, dmem := dm3 }) (regs' := r5)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 17) (pc := 0x636)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r5, r5b, r5a, hz4])
  have ⟨hm4, s18⟩ := C0Reach.step_sw_words (d := { d with regs := r5, dmem := dm3 }) (ws := w3s)
    (R := R) (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok
      (k := 18) (pc := 0x638)
      (by decide) (by decide) (by decide)) (by simpa only [hr4_13] using hm3) (k := 4)
    (by simp [w3s, w2s, w1s, w0s, hold]) (hfit _ (by simp [w3s, w2s, w1s, w0s, hold])) halO
    (by simp [r5, r5b, r5a, r4, r4a, r3, r2, r1, r0, ha0])
  have hr5_15 : r5.get .x15 = z4 := by simp [r5]
  let dm4 := Mem.storeInt dm3 (out + BitVec.ofNat 32 (4 * 4)) 4 z4.toInt
  let w4s := w3s.set 4 z4
  have hS4 : ∀ j (hj : j < 8), 4 < j → HasWord32 dm4 (src + BitVec.ofNat 32 (4 * j))
      ([x0, x1, x2, x3, x4, x5, x6, x7][j]'(by simp; omega)) :=
    fun j hj hij => hneS 4 j (by omega) hj hij _ _ _ (hS3 j hj (by omega))
  have s19 := C0Reach.step_lw (d := { d with regs := r5, dmem := dm4 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 19) (pc := 0x63a)
      (by decide) (by decide) (by decide)) (by simp [r5, r5b, r5a, r4, r4a, r3, r2, r1, r0, ha1])
    (hS4 5 (by omega) (by omega)) (halK 20 rfl)
  let r6a := (r5.set .x13 x5).set .x14 c4
  have s20 := C0Reach.step_alu (d := { d with regs := r5.set .x13 x5, dmem := dm4 }) (regs' := r6a)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 20) (pc := 0x63c)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r6a, r5, r5b, r5a, hc4])
  let r6b := r6a.set .x13 x5m
  have s21 := C0Reach.step_alu (d := { d with regs := r6a, dmem := dm4 }) (regs' := r6b)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 21) (pc := 0x640)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r6b, r6a, r5, r5b, r5a, r4, r4a, r3, r2, r1, r0, hx5m])
  let r6 := r6b.set .x13 z5
  have s22 := C0Reach.step_alu (d := { d with regs := r6b, dmem := dm4 }) (regs' := r6)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 22) (pc := 0x642)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r6, r6b, r6a, hz5])
  have ⟨hm5, s23⟩ := C0Reach.step_sw_words (d := { d with regs := r6, dmem := dm4 }) (ws := w4s)
    (R := R) (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok
      (k := 23) (pc := 0x644)
      (by decide) (by decide) (by decide)) (by simpa only [hr5_15] using hm4) (k := 5)
    (by simp [w4s, w3s, w2s, w1s, w0s, hold]) (hfit _ (by simp [w4s, w3s, w2s, w1s, w0s, hold]))
    halO (by simp [r6, r6b, r6a, r5, r5b, r5a, r4, r4a, r3, r2, r1, r0, ha0])
  have hr6_13 : r6.get .x13 = z5 := by simp [r6]
  let dm5 := Mem.storeInt dm4 (out + BitVec.ofNat 32 (4 * 5)) 4 z5.toInt
  let w5s := w4s.set 5 z5
  have hS5 : ∀ j (hj : j < 8), 5 < j → HasWord32 dm5 (src + BitVec.ofNat 32 (4 * j))
      ([x0, x1, x2, x3, x4, x5, x6, x7][j]'(by simp; omega)) :=
    fun j hj hij => hneS 5 j (by omega) hj hij _ _ _ (hS4 j hj (by omega))
  have hr6_base : ∀ r, r ≠ .x8 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → r6.get r = d.regs.get r :=
    fun r h8 h13 h14 h15 => by
      simp [r6, r6b, r6a, r5, r5b, r5a, r4, r4a, r3, r2, r1, r0, RegFile.get_set_of_ne,
        h8.symm, h13.symm, h14.symm, h15.symm]
  have hr6_8 : r6.get .x8 = m := by simp [r6, r6b, r6a, r5, r5b, r5a, r4, r4a, r3, r2, r1, r0]
  have hr6_14 : r6.get .x14 = c4 := by simp [r6, r6b, r6a]
  have s24 := C0Reach.step_lw (d := { d with regs := r6, dmem := dm5 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 24) (pc := 0x646)
      (by decide) (by decide) (by decide))
    (by rw [hr6_base .x11 (by decide) (by decide) (by decide) (by decide), ha1]; rfl)
    (hS5 6 (by omega) (by omega)) (halK 24 rfl)
  let r7a := (r6.set .x15 x6).set .x14 c5
  have s25 := C0Reach.step_alu (d := { d with regs := r6.set .x15 x6, dmem := dm5 }) (regs' := r7a)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 25) (pc := 0x648)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7a, hr6_13, hr6_14, hc5])
  let r7b := r7a.set .x14 c5n
  have s26 := C0Reach.step_alu (d := { d with regs := r7a, dmem := dm5 }) (regs' := r7b)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 26) (pc := 0x64c)
      (by decide) (by decide) (by decide))
    (by
      simp [c0EvalAluOp, r7b, r7a, hr6_base .x12 (by decide) (by decide) (by decide) (by decide),
        ha2, hc5n])
  let r7c := r7b.set .x15 x6m
  have s27 := C0Reach.step_alu (d := { d with regs := r7b, dmem := dm5 }) (regs' := r7c)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 27) (pc := 0x64e)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7c, r7b, r7a, hr6_8, hx6m])
  let r7 := r7c.set .x15 z6
  have s28 := C0Reach.step_alu (d := { d with regs := r7c, dmem := dm5 }) (regs' := r7)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 28) (pc := 0x650)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r7, r7c, r7b, hz6])
  have ⟨hm6, s29⟩ := C0Reach.step_sw_words (d := { d with regs := r7, dmem := dm5 }) (ws := w5s)
    (R := R) (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok
      (k := 29) (pc := 0x652)
      (by decide) (by decide) (by decide)) (by simpa only [hr6_13] using hm5) (k := 6)
    (by simp [w5s, w4s, w3s, w2s, w1s, w0s, hold])
    (hfit _ (by simp [w5s, w4s, w3s, w2s, w1s, w0s, hold])) halO
    (by
      simp [r7, r7c, r7b, r7a, hr6_base .x10 (by decide) (by decide) (by decide) (by decide), ha0])
  have hr7_15 : r7.get .x15 = z6 := by simp [r7]
  let dm6 := Mem.storeInt dm5 (out + BitVec.ofNat 32 (4 * 6)) 4 z6.toInt
  let w6s := w5s.set 6 z6
  have hS6 : HasWord32 dm6 (src + BitVec.ofNat 32 (4 * 7)) x7 :=
    hneS 6 7 (by omega) (by omega) (by omega) _ _ _ (hS5 7 (by omega) (by omega))
  let r8a := r7.set .x14 c6
  have s30 := C0Reach.step_alu (d := { d with regs := r7, dmem := dm6 }) (regs' := r8a)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 30) (pc := 0x654)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r8a, r7, r7c, r7b, hc6])
  have s31 := C0Reach.step_lw (d := { d with regs := r8a, dmem := dm6 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 31) (pc := 0x658)
      (by decide) (by decide) (by decide))
    (by
      simp [r8a, r7, r7c, r7b, r7a, hr6_base .x11 (by decide) (by decide) (by decide) (by decide),
        ha1])
    hS6 (halK 28 rfl)
  let r8b := (r8a.set .x13 x7).set .x12 d7
  have s32 := C0Reach.step_alu (d := { d with regs := r8a.set .x13 x7, dmem := dm6 }) (regs' := r8b)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 32) (pc := 0x65a)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r8b, r8a, r7, r7c, r7b, r7a,
      hr6_base .x12 (by decide) (by decide) (by decide) (by decide), ha2, hd7])
  let r8c := r8b.set .x13 x7m
  have s33 := C0Reach.step_alu (d := { d with regs := r8b, dmem := dm6 }) (regs' := r8c)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 33) (pc := 0x65c)
      (by decide) (by decide) (by decide))
    (by simp [c0EvalAluOp, r8c, r8b, r8a, r7, r7c, r7b, r7a, hr6_8, hx7m])
  let r8 := r8c.set .x13 z7
  have s34 := C0Reach.step_alu (d := { d with regs := r8c, dmem := dm6 }) (regs' := r8)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 34) (pc := 0x65e)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r8, r8c, r8b, hz7])
  have ⟨hm7, s35⟩ := C0Reach.step_sw_words (d := { d with regs := r8, dmem := dm6 }) (ws := w6s)
    (R := R) (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok
      (k := 35) (pc := 0x660)
      (by decide) (by decide) (by decide)) (by simpa only [hr7_15] using hm6) (k := 7)
    (by simp [w6s, w5s, w4s, w3s, w2s, w1s, w0s, hold])
    (hfit _ (by simp [w6s, w5s, w4s, w3s, w2s, w1s, w0s, hold])) halO
    (by simp [r8, r8c, r8b, r8a, r7, r7c, r7b, r7a,
      hr6_base .x10 (by decide) (by decide) (by decide) (by decide), ha0])
  have hr8_13 : r8.get .x13 = z7 := by simp [r8]
  let dm7 := Mem.storeInt dm6 (out + BitVec.ofNat 32 (4 * 7)) 4 z7.toInt
  have s36 := C0Reach.step_jalr (d := { d with regs := r8, dmem := dm7 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) feCnegPBlock_ok (k := 36) (pc := 0x662)
      (by decide) (by decide) (by decide))
  have hr8_base : ∀ r, r ≠ .x8 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      r8.get r = d.regs.get r := fun r h8 h12 h13 h14 h15 => by
    simp [r8, r8c, r8b, r8a, r7, r7c, r7b, r7a, RegFile.get_set_of_ne, h12.symm, h13.symm,
      h14.symm, h15.symm, hr6_base r h8 h13 h14 h15]
  have hlist : w6s.set 7 z7 = [z0, z1, z2, z3, z4, z5, z6, z7] := by
    rcases old with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3,
      _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try simp at hold
    rfl
  have hra8 : r8.get .x1 = retPc := by
    rw [hr8_base .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hra]
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨[z0, z1, z2, z3, z4, z5, z6, z7], dm7, r8, rfl, heval',
    by simpa only [hr8_13, hlist] using hm7,
    by rw [hr8_base .x10 (by decide) (by decide) (by decide) (by decide) (by decide), ha0], hra8,
    hr8_base .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
    hr8_base .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
    hr8_base .x6 (by decide) (by decide) (by decide) (by decide) (by decide),
    hr8_base .x7 (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  rw [hr1_13] at s3
  rw [hr2_13] at s6
  rw [hr3_13] at s9
  rw [hr4_13] at s13
  rw [hr5_15] at s18
  rw [hr6_13] at s23
  rw [hr7_15] at s29
  rw [hr8_13] at s35
  have hall :=
    s0.trans_eq (c0_nextPc_eq_state (by decide))
    (s1.trans_eq (c0_nextPc_eq_state (by decide))
    (s2.trans_eq (c0_nextPc_eq_state (by decide))
    (s3.trans_eq (c0_nextPc_eq_state (by decide))
    (s4.trans_eq (c0_nextPc_eq_state (by decide))
    (s5.trans_eq (c0_nextPc_eq_state (by decide))
    (s6.trans_eq (c0_nextPc_eq_state (by decide))
    (s7.trans_eq (c0_nextPc_eq_state (by decide))
    (s8.trans_eq (c0_nextPc_eq_state (by decide))
    (s9.trans_eq (c0_nextPc_eq_state (by decide))
    (s10.trans_eq (c0_nextPc_eq_state (by decide))
    (s11.trans_eq (c0_nextPc_eq_state (by decide))
    (s12.trans_eq (c0_nextPc_eq_state (by decide))
    (s13.trans_eq (c0_nextPc_eq_state (by decide))
    (s14.trans_eq (c0_nextPc_eq_state (by decide))
    (s15.trans_eq (c0_nextPc_eq_state (by decide))
    (s16.trans_eq (c0_nextPc_eq_state (by decide))
    (s17.trans_eq (c0_nextPc_eq_state (by decide))
    (s18.trans_eq (c0_nextPc_eq_state (by decide))
    (s19.trans_eq (c0_nextPc_eq_state (by decide))
    (s20.trans_eq (c0_nextPc_eq_state (by decide))
    (s21.trans_eq (c0_nextPc_eq_state (by decide))
    (s22.trans_eq (c0_nextPc_eq_state (by decide))
    (s23.trans_eq (c0_nextPc_eq_state (by decide))
    (s24.trans_eq (c0_nextPc_eq_state (by decide))
    (s25.trans_eq (c0_nextPc_eq_state (by decide))
    (s26.trans_eq (c0_nextPc_eq_state (by decide))
    (s27.trans_eq (c0_nextPc_eq_state (by decide))
    (s28.trans_eq (c0_nextPc_eq_state (by decide))
    (s29.trans_eq (c0_nextPc_eq_state (by decide))
    (s30.trans_eq (c0_nextPc_eq_state (by decide))
    (s31.trans_eq (c0_nextPc_eq_state (by decide))
    (s32.trans_eq (c0_nextPc_eq_state (by decide))
    (s33.trans_eq (c0_nextPc_eq_state (by decide))
    (s34.trans_eq (c0_nextPc_eq_state (by decide))
    (s35.trans_eq (c0_nextPc_eq_state (by decide)) s36)))))))))))))))))))))))))))))))))))
  refine hall.cast (by simp only [hra8, hretEq, RegFile.set_x0]) ?_
  simp only [feCnegPLeak, hra8, hretEq, List.cons_append, List.nil_append,
    show out + BitVec.ofNat 32 (4 * 0) = out by simp]
  rfl

/-! ## 2. `c0_cmov8` (`0x7de..0x7f6`) -/

/-- Exact `CtProfile.bao1x` leakage of one `c0_cmov8` iteration (`0x7e0..0x7f2`). -/
noncomputable def c0Cmov8IterLeak (dst src : BitVec 32) (i : Nat) : LeakTrace 32 :=
  let off := BitVec.ofNat 32 (4 * i)
  [ .fetch 0x7e0#32 2, .load (dst + off) .W32
  , .fetch 0x7e2#32 2, .load (src + off) .W32
  , .fetch 0x7e4#32 2, .fetch 0x7e6#32 2, .fetch 0x7e8#32 2
  , .fetch 0x7ea#32 2, .store (dst + off) .W32
  , .fetch 0x7ec#32 2, .fetch 0x7ee#32 2, .fetch 0x7f0#32 2
  , .fetch 0x7f2#32 2, .branch (i < 7) ]

/-- Exact `CtProfile.bao1x` leakage trace of `c0_cmov8` (`0x7de..0x7f6`). -/
noncomputable def c0Cmov8Leak (dst src retPc : BitVec 32) : LeakTrace 32 :=
  [.fetch 0x7de#32 2] ++
  (List.range 8).flatMap (c0Cmov8IterLeak dst src) ++
  [.fetch 0x7f4#32 2, .jalr retPc]

private noncomputable def c0Cmov8Block : List (Nat × Instr) :=
  [ (2, ⟨.ADDI .x12 .x0 (.int64 8)⟩)
  , (2, ⟨.LW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.LW .x14 { base := .x11, offset := .int64 0 }⟩)
  , (2, ⟨.XOR .x14 .x14 .x13⟩), (2, ⟨.AND .x14 .x14 .x8⟩), (2, ⟨.XOR .x13 .x13 .x14⟩)
  , (2, ⟨.SW .x13 { base := .x10, offset := .int64 0 }⟩)
  , (2, ⟨.ADDI .x10 .x10 (.int64 4)⟩), (2, ⟨.ADDI .x11 .x11 (.int64 4)⟩)
  , (2, ⟨.ADDI .x12 .x12 (.int64 (-1))⟩), (2, ⟨.BNE .x12 .x0 (.int64 (-18))⟩)
  , (2, ⟨.JALR .x0 .x1 (.int64 0)⟩) ]

private theorem c0Cmov8Block_ok :
    checkPureBlockHws (c0TextHws.drop (0x7de / 2)) c0Cmov8Block = true := by
  decide +kernel

private theorem bv32_cmov_sel (dst src mask : BitVec 32)
    (hm : mask = 0#32 ∨ mask = 0xffffffff#32) :
    dst ^^^ ((src ^^^ dst) &&& mask) = if mask = 0xffffffff#32 then src else dst := by
  rcases hm with rfl | rfl
  · simp
  · have hall : (0xffffffff#32 : BitVec 32) = BitVec.allOnes 32 := rfl
    simp only [↓reduceIte, hall, BitVec.and_allOnes]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_xor]
    cases dst[i] <;> cases src[i] <;> rfl

private theorem c0Cmov8_loop_aux (k : Nat) (hk : k ≤ 8) :
    ∀ {d : MachineData 32} {dst src mask : BitVec 32}
      {ds ss : List (BitVec 32)} {R : Mem 32 → Prop}
      (hds : ds.length = 8) (hss : ss.length = 8),
      dst.toNat % 4 = 0 → src.toNat % 4 = 0 →
      SlotCompat dst src → (mask = 0#32 ∨ mask = 0xffffffff#32) →
      d.regs.get .x10 = dst + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x11 = src + BitVec.ofNat 32 (4 * (8 - k)) →
      d.regs.get .x12 = BitVec.ofNat 32 k → d.regs.get .x8 = mask →
      (d.dmem =⋆ Eq ((words32ToBytes ds).At dst) ⋆ R) →
      (∀ j (hj : j < 8), 8 - k ≤ j →
        HasWord32 d.dmem (src + BitVec.ofNat 32 (4 * j)) (ss[j]'(by omega))) →
      let outWs := ds.take (8 - k) ++
        (if mask = 0xffffffff#32 then ss.drop (8 - k) else ds.drop (8 - k))
      ∃ dm' r',
        (dm' =⋆ Eq ((words32ToBytes outWs).At dst) ⋆ R) ∧
        r'.get .x1 = d.regs.get .x1 ∧ r'.get .x2 = d.regs.get .x2 ∧ r'.get .x8 = mask ∧
        C0Reach ⟨d, Int64.ofNat (if k = 0 then 0x7f4 else 0x7e0)⟩
          ⟨{ d with regs := r', dmem := dm' }, Int64.ofNat 0x7f4⟩
          (((List.range k).map (fun t => 8 - k + t)).flatMap (c0Cmov8IterLeak dst src)) := by
  induction k with
  | zero =>
    intro d dst src mask ds ss R hds hss _ _ _ _ _ _ _ hs0 hmem _
    have hdd : ds.drop 8 = [] := List.drop_of_length_le (by omega)
    have hds' : ss.drop 8 = [] := List.drop_of_length_le (by omega)
    have htd : ds.take 8 = ds := List.take_of_length_le (by omega)
    simp only [Nat.sub_zero, hdd, hds', htd, ite_self, List.append_nil, List.range_zero,
      List.map_nil, List.flatMap_nil, ↓reduceIte]
    exact ⟨d.dmem, d.regs, hmem, rfl, rfl, hs0, C0Reach.refl _⟩
  | succ k' ih =>
    intro d dst src mask ds ss R hds hss halD halS hc hmask ha0 ha1 ha2 hs0 hmem hS
    let i := 7 - k'
    have hi : i < 8 := by omega
    have hi_eq : 8 - (k' + 1) = i := by omega
    have hi1 : i + 1 = 8 - k' := by omega
    rw [hi_eq] at ha0 ha1
    let di := ds[i]'(by omega)
    let si := ss[i]'(by omega)
    let sel := if mask = 0xffffffff#32 then si else di
    have hD : HasWord32 d.dmem (dst + BitVec.ofNat 32 (4 * i)) di :=
      hasWords32_of_sep hmem (by omega) i (by omega)
    have halDi : (dst + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have halSi : (src + BitVec.ofNat 32 (4 * i)).toNat % 4 = 0 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have s0 := C0Reach.step_lw (d := d)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 1) (pc := 0x7e0)
        (by decide) (by decide) (by decide)) (by simp [ha0]) hD halDi
    let r0 := d.regs.set .x13 di
    have s1 := C0Reach.step_lw (d := { d with regs := r0 })
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 2) (pc := 0x7e2)
        (by decide) (by decide) (by decide)) (by simp [r0, ha1]) (hS i hi (by omega)) halSi
    let r1 := r0.set .x14 si
    let r2 := r1.set .x14 (si ^^^ di)
    have s2 := C0Reach.step_alu (d := { d with regs := r1 }) (regs' := r2)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 3) (pc := 0x7e4)
        (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r2, r1, r0])
    let r3 := r2.set .x14 ((si ^^^ di) &&& mask)
    have s3 := C0Reach.step_alu (d := { d with regs := r2 }) (regs' := r3)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 4) (pc := 0x7e6)
        (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r3, r2, r1, r0, hs0])
    let r4 := r3.set .x13 sel
    have s4 := C0Reach.step_alu (d := { d with regs := r3 }) (regs' := r4)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 5) (pc := 0x7e8)
        (by decide) (by decide) (by decide))
      (by simp [c0EvalAluOp, r4, r3, r2, r1, r0, sel, bv32_cmov_sel di si mask hmask])
    have ⟨hm1, s5⟩ := C0Reach.step_sw_words (d := { d with regs := r4 }) (ws := ds) (R := R)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 6) (pc := 0x7ea)
        (by decide) (by decide) (by decide)) hmem (k := i) (by omega) (by omega) halD
      (by simp [r4, r3, r2, r1, r0, ha0])
    have hr4_13 : r4.get .x13 = sel := by simp [r4]
    let dm1 := Mem.storeInt d.dmem (dst + BitVec.ofNat 32 (4 * i)) 4 sel.toInt
    have hadd4 : ∀ base : BitVec 32,
        base + BitVec.ofNat 32 (4 * i) + 4#32 = base + BitVec.ofNat 32 (4 * (8 - k')) :=
      fun base => by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (4#32 : BitVec 32).toNat = 4 from rfl,
          BitVec.toNat_ofNat]
        omega
    have hsub1 : BitVec.ofNat 32 (k' + 1) + 4294967295#32 = BitVec.ofNat 32 k' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (4294967295#32 : BitVec 32).toNat = 2 ^ 32 - 1 from rfl, BitVec.toNat_ofNat]
      omega
    let r5 := r4.set .x10 (dst + BitVec.ofNat 32 (4 * (8 - k')))
    have s6 := C0Reach.step_alu (d := { d with regs := r4, dmem := dm1 }) (regs' := r5)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 7) (pc := 0x7ec)
        (by decide) (by decide) (by decide))
      (by simp [c0EvalAluOp, r5, r4, r3, r2, r1, r0, ha0, hadd4])
    let r6 := r5.set .x11 (src + BitVec.ofNat 32 (4 * (8 - k')))
    have s7 := C0Reach.step_alu (d := { d with regs := r5, dmem := dm1 }) (regs' := r6)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 8) (pc := 0x7ee)
        (by decide) (by decide) (by decide))
      (by simp [c0EvalAluOp, r6, r5, r4, r3, r2, r1, r0, ha1, hadd4])
    let r7 := r6.set .x12 (BitVec.ofNat 32 k')
    have s8 := C0Reach.step_alu (d := { d with regs := r6, dmem := dm1 }) (regs' := r7)
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 9) (pc := 0x7f0)
        (by decide) (by decide) (by decide))
      (by simp [c0EvalAluOp, r7, r6, r5, r4, r3, r2, r1, r0, ha2, hsub1])
    have s9 := C0Reach.step_bne (d := { d with regs := r7, dmem := dm1 })
      (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 10) (pc := 0x7f2)
        (by decide) (by decide) (by decide)) (by decide)
    have hr7_12 : r7.get .x12 = BitVec.ofNat 32 k' := by simp [r7]
    have htaken : (r7.get .x12 != r7.get .x0) = decide (i < 7) := by
      rw [hr7_12, RegFile.get_x0]
      by_cases h7 : i < 7
      · simp only [h7, decide_true, bne_iff_ne, ne_eq]
        intro heq
        have hn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32).toNat = 0 from rfl] at hn
        omega
      · have hk0 : k' = 0 := by omega
        subst hk0
        decide
    have hS1 : ∀ j (hj : j < 8), 8 - k' ≤ j →
        HasWord32 dm1 (src + BitVec.ofNat 32 (4 * j)) (ss[j]'(by omega)) :=
      fun j hj hge => hasWord32_storeInt_of_ne_aligned (hS j hj (by omega))
        (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) halDi
        (slotCompat_ne_gt hc hi hj (by omega))
    obtain ⟨dm2, r8, hm2, h8ra, h8sp, h8s0, srest⟩ := ih (by omega)
      (d := { d with regs := r7, dmem := dm1 }) (ds := ds.set i sel)
      (by simp [hds]) hss halD halS hc hmask (by simp [r7, r6, r5]) (by simp [r7, r6])
      hr7_12 (by simp [r7, r6, r5, r4, r3, r2, r1, r0, hs0])
      (by simpa only [hr4_13] using hm1) hS1
    have hlenS : (ds.set i sel).length = 8 := by simp [hds]
    have houtEq : (ds.set i sel).take (8 - k') ++
        (if mask = 0xffffffff#32 then ss.drop (8 - k') else (ds.set i sel).drop (8 - k')) =
        ds.take i ++ (if mask = 0xffffffff#32 then ss.drop i else ds.drop i) := by
      rw [← hi1, List.take_succ_eq_append_getElem (by omega),
        List.take_set_of_le (Nat.le_refl i), List.getElem_set_self (by omega),
        List.drop_set_of_lt (Nat.lt_succ_self i), List.append_assoc]
      split
      · rename_i hm
        simp only [sel, hm, ↓reduceIte, List.singleton_append]
        rw [← List.drop_eq_getElem_cons (by omega)]
      · rename_i hm
        simp only [sel, hm, ↓reduceIte, List.singleton_append]
        rw [← List.drop_eq_getElem_cons (by omega)]
    have hbrPc : (if (r7.get .x12 != r7.get .x0) = true then
          Int64.ofBitVec (((Int64.ofNat 0x7f2 + -18).toBitVec.setWidth 32).zeroExtend 64)
        else Int64.ofBitVec
          (((Int64.ofNat 0x7f2).toBitVec.setWidth 32 + 2#32).zeroExtend 64)) =
        Int64.ofNat (if k' = 0 then 0x7f4 else 0x7e0) := by
      rw [htaken]
      by_cases hk0 : k' = 0
      · subst hk0; simp only [i, show ¬ (8 - 1 < 7) by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte]; decide
      · simp only [hk0, show i < 7 by omega, decide_true, ↓reduceIte]; decide
    have hrange : (List.range (k' + 1)).map (fun t => i + t) =
        i :: (List.range k').map (fun t => 8 - k' + t) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro t _
      dsimp only [Function.comp]
      omega
    refine ⟨dm2, r8, ?_,
      by rw [h8ra]; simp [r7, r6, r5, r4, r3, r2, r1, r0],
      by rw [h8sp]; simp [r7, r6, r5, r4, r3, r2, r1, r0], h8s0, ?_⟩
    · rw [hi_eq]
      simpa only [houtEq] using hm2
    rw [hr4_13] at s5
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    rw [hi_eq, hrange, List.flatMap_cons]
    have h1 :=
      s0.trans_eq (c0_nextPc_eq_state (by decide))
      (s1.trans_eq (c0_nextPc_eq_state (by decide))
      (s2.trans_eq (c0_nextPc_eq_state (by decide))
      (s3.trans_eq (c0_nextPc_eq_state (by decide))
      (s4.trans_eq (c0_nextPc_eq_state (by decide))
      (s5.trans_eq (c0_nextPc_eq_state (by decide))
      (s6.trans_eq (c0_nextPc_eq_state (by decide))
      (s7.trans_eq (c0_nextPc_eq_state (by decide))
      (s8.trans_eq (c0_nextPc_eq_state (by decide)) s9))))))))
    refine (h1.trans_eq (by rw [hbrPc]) srest).cast rfl ?_
    simp only [c0Cmov8IterLeak, htaken, List.cons_append, List.nil_append]
    rfl

/-- **Verified `c0_cmov8` (`0x7de..0x7f6`):** branchless 8-word conditional move into `dst` (`a0`)
from `src` (`a1`) controlled by `s0 ∈ {0, 0xffffffff}`. -/
theorem c0Cmov8_reach {d : MachineData 32} {dst src mask retPc : BitVec 32}
    {ds ss : List (BitVec 32)} {R : Mem 32 → Prop}
    (ha0 : d.regs.get .x10 = dst) (ha1 : d.regs.get .x11 = src)
    (hs0 : d.regs.get .x8 = mask) (hra : d.regs.get .x1 = retPc)
    (halD : dst.toNat % 4 = 0) (halS : src.toNat % 4 = 0) (hret : retPc.toNat % 2 = 0)
    (hc : SlotCompat dst src) (hmask : mask = 0#32 ∨ mask = 0xffffffff#32)
    (hds : ds.length = 8) (hss : ss.length = 8)
    (hmem : d.dmem =⋆ Eq ((words32ToBytes ds).At dst) ⋆ R)
    (hS : HasWords32 d.dmem src ss) :
    let outWs := if mask = 0xffffffff#32 then ss else ds
    ∃ dm' r',
      (dm' =⋆ Eq ((words32ToBytes outWs).At dst) ⋆ R) ∧
      r'.get .x1 = retPc ∧ r'.get .x2 = d.regs.get .x2 ∧ r'.get .x8 = mask ∧
      C0Reach ⟨d, Int64.ofNat 0x7de⟩
        ⟨{ d with regs := r', dmem := dm' }, Int64.ofBitVec (retPc.zeroExtend 64)⟩
        (c0Cmov8Leak dst src retPc) := by
  let r0 := d.regs.set .x12 8#32
  have s0 := C0Reach.step_alu (d := d) (regs' := r0)
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 0) (pc := 0x7de)
      (by decide) (by decide) (by decide)) (by simp [c0EvalAluOp, r0])
  obtain ⟨dm1, r1, hm1, h1ra, h1sp, h1s0, sloop⟩ := c0Cmov8_loop_aux 8 (Nat.le_refl 8)
    (d := { d with regs := r0 }) hds hss halD halS hc hmask (by simp [r0, ha0])
    (by simp [r0, ha1]) (by simp [r0]) (by simp [r0, hs0]) hmem (fun j hj _ => hS j (by omega))
  have sret := C0Reach.step_jalr (d := { d with regs := r1, dmem := dm1 })
    (c0_fetch_nth (by rw [c0TextHws_length]; decide) c0Cmov8Block_ok (k := 11) (pc := 0x7f4)
      (by decide) (by decide) (by decide))
  have hra1 : r1.get .x1 = retPc := by rw [h1ra]; simp [r0, hra]
  have hretEq := bv32_jalr_even_self retPc hret
  refine ⟨dm1, r1, by simpa using hm1, hra1, by rw [h1sp]; simp [r0], h1s0, ?_⟩
  have hall := s0.trans_eq (c0_nextPc_eq_state (by decide)) (sloop.trans_eq rfl sret)
  refine hall.cast (by simp only [hra1, hretEq, RegFile.set_x0]) ?_
  have hmap : (List.range 8).map (fun t => 8 - 8 + t) = List.range 8 := by decide
  rw [hmap]
  simp only [c0Cmov8Leak, hra1, hretEq, List.cons_append, List.nil_append]
  rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio
