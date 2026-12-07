module

import LeanQbe.T.Examples.FiatCrypto.Dettman.Dettman
import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Math
import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Math
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.FiatCrypto.Dettman.Dettman
meta import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Math
meta import LeanQbe.T.Examples.FiatCrypto.Poly1305.Fe44Math
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `#guard`, Differential `.asm` Parity, & `#assert_std3` Tests (`DettmanPolyMathTest`)

1. Instruction-level `UInt64` x86-64 register-machine transcriptions of:
   - `$SCRATCH/fiat_crypto_study/refs/fiat_amd64/`
     `fiat_secp256k1_dettman_mul__seed0000000081311827_ratio11348.asm` (`188` insns)
   - `$SCRATCH/fiat_crypto_study/refs/fiat_amd64/`
     `fiat_poly1305_carry_mul__seed0000000114232298_ratio11045.asm` (`75` insns)
2. Concrete `#guard` golden vectors (cross-checked against x86-64 silicon execution) and 128-vector
   differential parity fuzzing across `Tight`, `Loose`, single-bit, and PRNG inputs for
   `Dettman.mulmod`, `Dettman.squaremod`, `fe52_{mul,sqr,add,sub,carry}`, and
   `fe44_{mul,sqr,add,sub,carry}`.
3. `#assert_std3` on all 130 public theorems across `Dettman.lean`, `Fe52Math.lean`, and
   `Fe44Math.lean`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCrypto.DettmanPolyMathTest

open LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.FiatCrypto.Dettman
open LeanQbe.T.Examples.FiatCrypto.Secp256k1
open LeanQbe.T.Examples.FiatCrypto.Poly1305

/-! ## 1. Pure `UInt64` x86-64 BMI2/ADX Register Machine for Reference `.asm` Parity -/

meta section

private inductive Reg64 where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | rsp
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

private def Reg64.idx : Reg64 → Nat
  | .rax => 0 | .rbx => 1 | .rcx => 2 | .rdx => 3
  | .rsi => 4 | .rdi => 5 | .rbp => 6 | .rsp => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

private structure AsmSt where
  regs : Array UInt64
  mem : List (UInt64 × UInt64)
  cf : UInt64
  of : UInt64

private def AsmSt.reg (st : AsmSt) (r : Reg64) : UInt64 :=
  st.regs.getD r.idx 0

private def AsmSt.setReg (st : AsmSt) (r : Reg64) (v : UInt64) : AsmSt :=
  { st with regs := st.regs.set! r.idx v }

private def AsmSt.load (st : AsmSt) (addr : UInt64) : UInt64 :=
  match st.mem.find? (fun kv => kv.1 == addr) with
  | some (_, v) => v
  | none => 0

private def AsmSt.store (st : AsmSt) (addr val : UInt64) : AsmSt :=
  { st with mem := (addr, val) :: st.mem.filter (fun kv => kv.1 != addr) }

private def AsmSt.clearFlags (st : AsmSt) : AsmSt :=
  { st with cf := 0, of := 0 }

private def AsmSt.execXor (st : AsmSt) (dst : Reg64) (rhs : UInt64) : AsmSt :=
  { (st.setReg dst (st.reg dst ^^^ rhs)) with cf := 0, of := 0 }

private def AsmSt.execMulx (st : AsmSt) (hiDst loDst : Reg64) (src : UInt64) : AsmSt :=
  let prod : Nat := (st.reg .rdx).toNat * src.toNat
  let lo : UInt64 := UInt64.ofNat (prod % 2 ^ 64)
  let hi : UInt64 := UInt64.ofNat ((prod / 2 ^ 64) % 2 ^ 64)
  (st.setReg loDst lo).setReg hiDst hi

private def AsmSt.execImul (st : AsmSt) (dst : Reg64) (src imm : UInt64) : AsmSt :=
  let prod : Nat := src.toNat * imm.toNat
  { (st.setReg dst (UInt64.ofNat (prod % 2 ^ 64))) with cf := 0, of := 0 }

private def AsmSt.execAdd (st : AsmSt) (dst : Reg64) (rhs : UInt64) : AsmSt :=
  let s : Nat := (st.reg dst).toNat + rhs.toNat
  let c : UInt64 := if s >= 2 ^ 64 then 1 else 0
  { (st.setReg dst (UInt64.ofNat (s % 2 ^ 64))) with cf := c, of := 0 }

private def AsmSt.execAdc (st : AsmSt) (dst : Reg64) (rhs : UInt64) : AsmSt :=
  let s : Nat := (st.reg dst).toNat + rhs.toNat + st.cf.toNat
  let c : UInt64 := if s >= 2 ^ 64 then 1 else 0
  { (st.setReg dst (UInt64.ofNat (s % 2 ^ 64))) with cf := c, of := 0 }

private def AsmSt.execAdcx (st : AsmSt) (dst : Reg64) (rhs : UInt64) : AsmSt :=
  let s : Nat := (st.reg dst).toNat + rhs.toNat + st.cf.toNat
  let c : UInt64 := if s >= 2 ^ 64 then 1 else 0
  { (st.setReg dst (UInt64.ofNat (s % 2 ^ 64))) with cf := c }

private def AsmSt.execAdox (st : AsmSt) (dst : Reg64) (rhs : UInt64) : AsmSt :=
  let s : Nat := (st.reg dst).toNat + rhs.toNat + st.of.toNat
  let o : UInt64 := if s >= 2 ^ 64 then 1 else 0
  { (st.setReg dst (UInt64.ofNat (s % 2 ^ 64))) with of := o }

private def AsmSt.execShrd (st : AsmSt) (dst : Reg64) (hi cnt : UInt64) : AsmSt :=
  let c : Nat := cnt.toNat % 64
  let wide : Nat := hi.toNat * 2 ^ 64 + (st.reg dst).toNat
  st.setReg dst (UInt64.ofNat ((wide / 2 ^ c) % 2 ^ 64))

private def AsmSt.execBzhi (st : AsmSt) (dst : Reg64) (src idxOp : UInt64) : AsmSt :=
  let nbits : Nat := idxOp.toNat % 256
  let masked : Nat := if nbits >= 64 then src.toNat else src.toNat % 2 ^ nbits
  st.setReg dst (UInt64.ofNat masked)

private def AsmSt.initCall (aLimbs bLimbs : List Nat) : AsmSt :=
  let st0 : AsmSt := {
    regs := Array.replicate 16 0
    mem := []
    cf := 0
    of := 0
  }
  let st1 := (((st0.setReg .rdi 0x1000).setReg .rsi 0x2000).setReg .rdx 0x3000).setReg .rsp 0x8000
  let st2 := (List.range aLimbs.length).foldl (fun s i =>
    s.store (0x2000 + UInt64.ofNat (8 * i)) (UInt64.ofNat (aLimbs.getD i 0))) st1
  (List.range bLimbs.length).foldl (fun s i =>
    s.store (0x3000 + UInt64.ofNat (8 * i)) (UInt64.ofNat (bLimbs.getD i 0))) st2

/-- Faithful 188-instruction transcription of
    `fiat_secp256k1_dettman_mul__seed0000000081311827_ratio11348.asm`. -/
private def asmSecp256k1DettmanMul (a b : Fe52) : Fe52 :=
  let st := AsmSt.initCall a.toList b.toList
  let st := st.setReg .rax (st.reg .rdx)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x20))
  let st := st.execMulx .r11 .r10 (st.load (st.reg .rax + 0x0))
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x0))
  let st := st.execMulx .r8 .rcx (st.load (st.reg .rsi + 0x18))
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x10))
  let st := st.store (st.reg .rsp - 0x80) (st.reg .rbx)
  let st := st.execMulx .rbx .r9 (st.load (st.reg .rax + 0x10))
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x8))
  let st := st.store (st.reg .rsp - 0x78) (st.reg .rbp)
  let st := st.store (st.reg .rsp - 0x70) (st.reg .r12)
  let st := st.execMulx .r12 .rbp (st.load (st.reg .rsi + 0x10))
  let st := st.execXor .rdx (st.reg .rdx)
  let st := st.execAdox .rcx (st.reg .rbp)
  let st := st.execAdox .r12 (st.reg .r8)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x20))
  let st := st.execMulx .rbp .r8 (st.load (st.reg .rax + 0x20))
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x8))
  let st := st.store (st.reg .rsp - 0x68) (st.reg .r13)
  let st := st.store (st.reg .rsp - 0x60) (st.reg .r14)
  let st := st.execMulx .r14 .r13 (st.load (st.reg .rsi + 0x18))
  let st := st.execAdcx .r10 (st.reg .r13)
  let st := st.execAdcx .r14 (st.reg .r11)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x8))
  let st := st.execMulx .r13 .r11 (st.load (st.reg .rax + 0x10))
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x18))
  let st := st.store (st.reg .rsp - 0x58) (st.reg .r15)
  let st := st.store (st.reg .rsp - 0x50) (st.reg .rdi)
  let st := st.execMulx .rdi .r15 (st.load (st.reg .rsi + 0x0))
  let st := st.execAdd .rcx (st.reg .r11)
  let st := st.execAdcx .r13 (st.reg .r12)
  let st := st.execAdd .rcx (st.reg .r15)
  let st := st.execAdcx .rdi (st.reg .r13)
  let st := st.setReg .rdx (0x1000003d10 : UInt64)
  let st := st.execMulx .r11 .r12 (st.reg .r8)
  let st := st.execAdd .r12 (st.reg .rcx)
  let st := st.execAdcx .rdi (st.reg .r11)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x18))
  let st := st.execMulx .r13 .r15 (st.load (st.reg .rsi + 0x8))
  let st := st.setReg .rdx (st.reg .r12)
  let st := st.execShrd .rdx (st.reg .rdi) (52 : UInt64)
  let st := st.execXor .r8 (st.reg .r8)
  let st := st.execAdox .r10 (st.reg .r9)
  let st := st.execAdox .rbx (st.reg .r14)
  let st := st.execAdcx .r10 (st.reg .r15)
  let st := st.execAdcx .r13 (st.reg .rbx)
  let st := st.setReg .r9 (st.reg .rdx)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x0))
  let st := st.execMulx .rcx .r14 (st.load (st.reg .rax + 0x20))
  let st := st.execXor .rdx (st.reg .rdx)
  let st := st.execAdox .r10 (st.reg .r14)
  let st := st.execAdox .rcx (st.reg .r13)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x8))
  let st := st.execMulx .r11 .r8 (st.load (st.reg .rsi + 0x20))
  let st := st.execAdcx .r9 (st.reg .r10)
  let st := st.execAdc .rcx (0x0 : UInt64)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x10))
  let st := st.execMulx .r15 .rdi (st.load (st.reg .rsi + 0x18))
  let st := st.clearFlags
  let st := st.execAdox .r8 (st.reg .rdi)
  let st := st.execAdox .r15 (st.reg .r11)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x10))
  let st := st.execMulx .r13 .rbx (st.load (st.reg .rax + 0x18))
  let st := st.setReg .rdx (0x1000003d10000 : UInt64)
  let st := st.execMulx .r10 .r14 (st.reg .rbp)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x8))
  let st := st.execMulx .r11 .rbp (st.load (st.reg .rax + 0x20))
  let st := st.execAdcx .r14 (st.reg .r9)
  let st := st.execAdcx .rcx (st.reg .r10)
  let st := st.setReg .rdx (0xfffffffffffff : UInt64)
  let st := st.setReg .r9 (st.reg .r14)
  let st := st.setReg .r9 ((st.reg .r9) &&& (st.reg .rdx))
  let st := st.execAdox .r8 (st.reg .rbx)
  let st := st.execAdox .r13 (st.reg .r15)
  let st := st.setReg .rdi (0xffffffffffff : UInt64)
  let st := st.setReg .r15 (st.reg .r9)
  let st := st.setReg .r15 ((st.reg .r15) &&& (st.reg .rdi))
  let st := st.execAdox .r8 (st.reg .rbp)
  let st := st.execAdox .r11 (st.reg .r13)
  let st := st.execShrd .r14 (st.reg .rcx) (52 : UInt64)
  let st := st.clearFlags
  let st := st.execAdox .r14 (st.reg .r8)
  let st := st.setReg .rbx (0x0 : UInt64)
  let st := st.execAdox .r11 (st.reg .rbx)
  let st := st.setReg .r10 (st.reg .r14)
  let st := st.setReg .r10 ((st.reg .r10) &&& (st.reg .rdx))
  let st := st.setReg .r10 ((st.reg .r10) <<< (4 : UInt64))
  let st := st.setReg .r9 ((st.reg .r9) >>> (48 : UInt64))
  let st := st.setReg .r10 (st.reg .r10 + st.reg .r9)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x0))
  let st := st.execMulx .rcx .rbp (st.load (st.reg .rsi + 0x0))
  let st := st.setReg .rdx (0x1000003d1 : UInt64)
  let st := st.execMulx .r8 .r13 (st.reg .r10)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x18))
  let st := st.execMulx .r10 .r9 (st.load (st.reg .rsi + 0x18))
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x20))
  let st := st.execMulx .rdi .rbx (st.load (st.reg .rax + 0x10))
  let st := st.execXor .rdx (st.reg .rdx)
  let st := st.execAdox .rbx (st.reg .r9)
  let st := st.execAdox .r10 (st.reg .rdi)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x20))
  let st := st.execMulx .rdi .r9 (st.load (st.reg .rsi + 0x10))
  let st := st.execAdcx .rbx (st.reg .r9)
  let st := st.execAdcx .rdi (st.reg .r10)
  let st := st.execShrd .r14 (st.reg .r11) (52 : UInt64)
  let st := st.execAdd .r14 (st.reg .rbx)
  let st := st.execAdc .rdi (0x0 : UInt64)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x0))
  let st := st.execMulx .r10 .r11 (st.load (st.reg .rsi + 0x8))
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x0))
  let st := st.execMulx .rbx .r9 (st.load (st.reg .rax + 0x8))
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x10))
  let st := st.store (st.reg .rsp - 0x48) (st.reg .r15)
  let st := st.store (st.reg .rsp - 0x40) (st.reg .rdi)
  let st := st.execMulx .rdi .r15 (st.load (st.reg .rax + 0x0))
  let st := st.execXor .rdx (st.reg .rdx)
  let st := st.execAdox .r11 (st.reg .r9)
  let st := st.execAdox .rbx (st.reg .r10)
  let st := st.execAdcx .r13 (st.reg .rbp)
  let st := st.execAdcx .rcx (st.reg .r8)
  let st := st.setReg .rbp (st.load (st.reg .rsp - 0x40))
  let st := st.setReg .r8 (st.reg .r14)
  let st := st.execShrd .r8 (st.reg .rbp) (52 : UInt64)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x8))
  let st := st.execMulx .r10 .rbp (st.load (st.reg .rsi + 0x8))
  let st := st.setReg .rdx (st.reg .r13)
  let st := st.execShrd .rdx (st.reg .rcx) (52 : UInt64)
  let st := st.execXor .r9 (st.reg .r9)
  let st := st.execAdox .rdx (st.reg .r11)
  let st := st.execAdox .rbx (st.reg .r9)
  let st := st.setReg .r11 (st.reg .rdx)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x18))
  let st := st.execMulx .r9 .rcx (st.load (st.reg .rax + 0x20))
  let st := st.execAdcx .r15 (st.reg .rbp)
  let st := st.execAdcx .r10 (st.reg .rdi)
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x18))
  let st := st.execMulx .rbp .rdi (st.load (st.reg .rsi + 0x20))
  let st := st.execXor .rdx (st.reg .rdx)
  let st := st.execAdox .rdi (st.reg .rcx)
  let st := st.execAdox .r9 (st.reg .rbp)
  let st := st.execAdcx .r8 (st.reg .rdi)
  let st := st.execAdc .r9 (0x0 : UInt64)
  let st := st.setReg .rcx (0xfffffffffffff : UInt64)
  let st := st.setReg .r14 ((st.reg .r14) &&& (st.reg .rcx))
  let st := st.setReg .rdx (st.load (st.reg .rax + 0x10))
  let st := st.execMulx .rdi .rbp (st.load (st.reg .rsi + 0x0))
  let st := st.execAdox .r15 (st.reg .rbp)
  let st := st.execAdox .rdi (st.reg .r10)
  let st := st.setReg .rdx (0x1000003d10 : UInt64)
  let st := st.execMulx .rbp .r10 (st.reg .r14)
  let st := st.execAdcx .r10 (st.reg .r11)
  let st := st.execAdcx .rbx (st.reg .rbp)
  let st := st.setReg .r11 (st.reg .r10)
  let st := st.execShrd .r11 (st.reg .rbx) (52 : UInt64)
  let st := st.setReg .r10 ((st.reg .r10) &&& (st.reg .rcx))
  let st := st.execMulx .rbp .r14 (st.reg .r8)
  let st := st.setReg .r8 (0x1000003d10000 : UInt64)
  let st := st.setReg .rdx (st.reg .r9)
  let st := st.execMulx .rbx .r9 (st.reg .r8)
  let st := st.execAdox .r11 (st.reg .r15)
  let st := st.setReg .rdx (0x0 : UInt64)
  let st := st.execAdox .rdi (st.reg .rdx)
  let st := st.execAdcx .r14 (st.reg .r11)
  let st := st.execAdcx .rdi (st.reg .rbp)
  let st := st.setReg .r15 (st.reg .r14)
  let st := st.execShrd .r15 (st.reg .rdi) (52 : UInt64)
  let st := st.setReg .rbp (st.load (st.reg .rsp - 0x50))
  let st := st.store (st.reg .rbp + 0x8) (st.reg .r10)
  let st := st.setReg .r12 ((st.reg .r12) &&& (st.reg .rcx))
  let st := st.setReg .r12 (st.reg .r12 + st.reg .r15)
  let st := st.execAdox .r9 (st.reg .r12)
  let st := st.execAdox .rbx (st.reg .rdx)
  let st := st.setReg .r13 ((st.reg .r13) &&& (st.reg .rcx))
  let st := st.store (st.reg .rbp + 0x0) (st.reg .r13)
  let st := st.setReg .r14 ((st.reg .r14) &&& (st.reg .rcx))
  let st := st.setReg .r10 (st.reg .r9)
  let st := st.execShrd .r10 (st.reg .rbx) (52 : UInt64)
  let st := st.store (st.reg .rbp + 0x10) (st.reg .r14)
  let st := st.execAdd .r10 (st.load (st.reg .rsp - 0x48))
  let st := st.setReg .r9 ((st.reg .r9) &&& (st.reg .rcx))
  let st := st.store (st.reg .rbp + 0x20) (st.reg .r10)
  let st := st.store (st.reg .rbp + 0x18) (st.reg .r9)
  let st := st.setReg .rbx (st.load (st.reg .rsp - 0x80))
  let st := st.setReg .rbp (st.load (st.reg .rsp - 0x78))
  let st := st.setReg .r12 (st.load (st.reg .rsp - 0x70))
  let st := st.setReg .r13 (st.load (st.reg .rsp - 0x68))
  let st := st.setReg .r14 (st.load (st.reg .rsp - 0x60))
  let st := st.setReg .r15 (st.load (st.reg .rsp - 0x58))
  ⟨(st.load 0x1000).toNat, (st.load 0x1008).toNat, (st.load 0x1010).toNat,
   (st.load 0x1018).toNat, (st.load 0x1020).toNat⟩

/-- Faithful 75-instruction transcription of
    `fiat_poly1305_carry_mul__seed0000000114232298_ratio11045.asm`. -/
private def asmPoly1305CarryMul (a b : Fe44) : Fe44 :=
  let st := AsmSt.initCall a.toList b.toList
  let st := st.execImul .rax (st.load (st.reg .rdx + 0x10)) (0xa : UInt64)
  let st := st.setReg .r10 (st.reg .rdx)
  let st := st.setReg .rdx (st.load (st.reg .rdx + 0x0))
  let st := st.execMulx .rcx .r11 (st.load (st.reg .rsi + 0x10))
  let st := st.execImul .rdx (st.load (st.reg .r10 + 0x10)) (0x5 : UInt64)
  let st := st.setReg .r8 (st.reg .rdx)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x8))
  let st := st.store (st.reg .rsp - 0x80) (st.reg .rbx)
  let st := st.execMulx .rbx .r9 (st.reg .rax)
  let st := st.execImul .rdx (st.load (st.reg .r10 + 0x8)) (0xa : UInt64)
  let st := st.store (st.reg .rsp - 0x78) (st.reg .rbp)
  let st := st.execMulx .rbp .rax (st.load (st.reg .rsi + 0x10))
  let st := st.clearFlags
  let st := st.execAdox .rax (st.reg .r9)
  let st := st.execAdox .rbx (st.reg .rbp)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x0))
  let st := st.execMulx .rbp .r9 (st.load (st.reg .r10 + 0x0))
  let st := st.execAdcx .rax (st.reg .r9)
  let st := st.execAdcx .rbp (st.reg .rbx)
  let st := st.setReg .rdx (st.reg .rax)
  let st := st.execShrd .rdx (st.reg .rbp) (44 : UInt64)
  let st := st.setReg .rbx (st.reg .rdx)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x10))
  let st := st.execMulx .rbp .r9 (st.reg .r8)
  let st := st.setReg .rdx (st.load (st.reg .r10 + 0x0))
  let st := st.store (st.reg .rsp - 0x70) (st.reg .r12)
  let st := st.execMulx .r12 .r8 (st.load (st.reg .rsi + 0x8))
  let st := st.execXor .rdx (st.reg .rdx)
  let st := st.execAdox .r9 (st.reg .r8)
  let st := st.execAdox .r12 (st.reg .rbp)
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x0))
  let st := st.execMulx .r8 .rbp (st.load (st.reg .r10 + 0x8))
  let st := st.execAdcx .r9 (st.reg .rbp)
  let st := st.execAdcx .r8 (st.reg .r12)
  let st := st.clearFlags
  let st := st.execAdox .r9 (st.reg .rbx)
  let st := st.setReg .rdx (0x0 : UInt64)
  let st := st.execAdox .r8 (st.reg .rdx)
  let st := st.setReg .rbx (st.reg .r9)
  let st := st.execShrd .rbx (st.reg .r8) (43 : UInt64)
  let st := st.setReg .r12 (0x1 : UInt64)
  let st := st.setReg .rbp ((st.load (st.reg .r10 + 0x8)) <<< ((st.reg .r12) &&& 63))
  let st := st.setReg .rdx (st.load (st.reg .rsi + 0x8))
  let st := st.execMulx .r12 .r8 (st.reg .rbp)
  let st := st.execAdd .r11 (st.reg .r8)
  let st := st.execAdcx .r12 (st.reg .rcx)
  let st := st.setReg .rdx (st.load (st.reg .r10 + 0x10))
  let st := st.execMulx .rbp .rcx (st.load (st.reg .rsi + 0x0))
  let st := st.clearFlags
  let st := st.execAdox .r11 (st.reg .rcx)
  let st := st.execAdox .rbp (st.reg .r12)
  let st := st.execAdcx .r11 (st.reg .rbx)
  let st := st.execAdc .rbp (0x0 : UInt64)
  let st := st.setReg .rdx (st.reg .r11)
  let st := st.execShrd .rdx (st.reg .rbp) (43 : UInt64)
  let st := st.setReg .rbx (0x2b : UInt64)
  let st := st.execBzhi .r8 (st.reg .r11) (st.reg .rbx)
  let st := st.setReg .r12 (st.reg .rdx + 4 * st.reg .rdx)
  let st := st.setReg .rcx (0xfffffffffff : UInt64)
  let st := st.setReg .rax ((st.reg .rax) &&& (st.reg .rcx))
  let st := st.setReg .rax (st.reg .rax + st.reg .r12)
  let st := st.setReg .r11 (st.reg .rax)
  let st := st.setReg .r11 ((st.reg .r11) &&& (st.reg .rcx))
  let st := st.store (st.reg .rdi + 0x0) (st.reg .r11)
  let st := st.setReg .rax ((st.reg .rax) >>> (44 : UInt64))
  let st := st.execBzhi .rbp (st.reg .r9) (st.reg .rbx)
  let st := st.setReg .rax (st.reg .rax + st.reg .rbp)
  let st := st.execBzhi .r9 (st.reg .rax) (st.reg .rbx)
  let st := st.setReg .rax ((st.reg .rax) >>> (43 : UInt64))
  let st := st.store (st.reg .rdi + 0x8) (st.reg .r9)
  let st := st.setReg .rax (st.reg .rax + st.reg .r8)
  let st := st.store (st.reg .rdi + 0x10) (st.reg .rax)
  let st := st.setReg .rbx (st.load (st.reg .rsp - 0x80))
  let st := st.setReg .rbp (st.load (st.reg .rsp - 0x78))
  let st := st.setReg .r12 (st.load (st.reg .rsp - 0x70))
  ⟨(st.load 0x1000).toNat, (st.load 0x1008).toNat, (st.load 0x1010).toNat⟩

/-! ## 2. Hardware-Verified `#guard` Golden Vectors (`secp256k1` & `Poly1305`) -/

-- SECP[0]: Maximal Tight boundary (0x1ffffffffffffe^4, 0x1fffffffffffe)
private def secpTightMax : Fe52 :=
  ⟨0x1ffffffffffffe, 0x1ffffffffffffe, 0x1ffffffffffffe, 0x1ffffffffffffe, 0x1fffffffffffe⟩

#guard fe52_mul secpTightMax secpTightMax ==
  ⟨0x1e7f003a202f, 0x4000, 0x0, 0x0, 0x1000000000000⟩
#guard asmSecp256k1DettmanMul secpTightMax secpTightMax ==
  ⟨0x1e7f003a202f, 0x4000, 0x0, 0x0, 0x1000000000000⟩
#guard fe52_sqr secpTightMax == fe52_mul secpTightMax secpTightMax
#guard Dettman.mulmod secp256k1Params secpTightMax.toList secpTightMax.toList ==
  [0x1e7f003a202f, 0x4000, 0x0, 0x0, 0x1000000000000]
#guard Dettman.squaremod secp256k1Params secpTightMax.toList ==
  [0x1e7f003a202f, 0x4000, 0x0, 0x0, 0x1000000000000]

-- SECP[1]: Maximal Loose boundary (magnitude 8: 0xfffffffffffff0^4, 0xffffffffffff0)
private def secpLooseMax : Fe52 :=
  ⟨0xfffffffffffff0, 0xfffffffffffff0, 0xfffffffffffff0, 0xfffffffffffff0, 0xffffffffffff0⟩

#guard fe52_mul secpLooseMax secpLooseMax ==
  ⟨0x79fff0e88fc2f, 0x100000, 0x0, 0x0, 0x1000000000000⟩
#guard asmSecp256k1DettmanMul secpLooseMax secpLooseMax ==
  ⟨0x79fff0e88fc2f, 0x100000, 0x0, 0x0, 0x1000000000000⟩
#guard fe52_sqr secpLooseMax == fe52_mul secpLooseMax secpLooseMax
#guard fe52_carry secpLooseMax == ⟨0xf0000392f, 0x0, 0x0, 0x0, 0x1000000000000⟩

-- SECP[2]: Silicon golden vector #2
private def secpGoldA2 : Fe52 :=
  ⟨0x4b0ec76d006659, 0x1a50d59c0aa2fb, 0x1ecd02ed7c0d8f, 0x86b3d3cdbe02f7, 0x1da7f69933b45⟩
private def secpGoldB2 : Fe52 :=
  ⟨0xbb9b7e9a31a5f3, 0xae21208265795e, 0x981e8c1fa7ca7, 0x844c269e76fa2, 0x28e2c987ddb54⟩

#guard fe52_mul secpGoldA2 secpGoldB2 ==
  ⟨0x25addbe0d3322, 0x5317db97ac4a0, 0xb26a7e71be5d4, 0x314c44e39726c, 0xf043622f0a6d⟩
#guard asmSecp256k1DettmanMul secpGoldA2 secpGoldB2 == fe52_mul secpGoldA2 secpGoldB2

-- SECP[3]: Silicon golden vector #3
private def secpGoldA3 : Fe52 :=
  ⟨0x716e1e6ced878b, 0x7b27a7886a4ab, 0x2b4c36d0db8b96, 0xc78fb373ffc71c, 0x69ba126cd7db9⟩
private def secpGoldB3 : Fe52 :=
  ⟨0xb87021349903e9, 0xba91e47f620b3c, 0xf305b0c0fc956d, 0x39b81de71b855b, 0xbffff0cbd72e4⟩

#guard fe52_mul secpGoldA3 secpGoldB3 ==
  ⟨0x21377a87f3f4b, 0xf8815477d130, 0x17fa366ffa515, 0x350cea764edec, 0x4a92da399760⟩
#guard asmSecp256k1DettmanMul secpGoldA3 secpGoldB3 == fe52_mul secpGoldA3 secpGoldB3

-- SECP edge vectors: 0, 1, p - 1
private def secpZero : Fe52 := ⟨0, 0, 0, 0, 0⟩
private def secpOne : Fe52 := ⟨1, 0, 0, 0, 0⟩
private def secpMinusOne : Fe52 :=
  ⟨0xffffefffffc2e, 0xfffffffffffff, 0xfffffffffffff, 0xfffffffffffff, 0x0ffffffffffff⟩

#guard fe52_mul secpZero secpLooseMax == secpZero
#guard fe52_mul secpOne secpMinusOne == secpMinusOne
#guard eval52 (fe52_sqr secpMinusOne) % p_secp256k1 == 1

-- POLY[0]: Official fiat-c Tight boundary (0x100000000000, 0x80000000000, 0x80000000000)
private def polyTightMax : Fe44 := ⟨0x100000000000, 0x80000000000, 0x80000000000⟩

#guard fe44_mul polyTightMax polyTightMax == ⟨0x2d, 0xf, 0xc⟩
#guard asmPoly1305CarryMul polyTightMax polyTightMax == ⟨0x2d, 0xf, 0xc⟩
#guard fe44_sqr polyTightMax == ⟨0x2d, 0xf, 0xc⟩

-- POLY[1]: Official fiat-c Loose boundary (0x300000000000, 0x180000000000, 0x180000000000)
private def polyLooseMax : Fe44 := ⟨0x300000000000, 0x180000000000, 0x180000000000⟩

#guard fe44_mul polyLooseMax polyLooseMax == ⟨0x195, 0x87, 0x6c⟩
#guard asmPoly1305CarryMul polyLooseMax polyLooseMax == ⟨0x195, 0x87, 0x6c⟩
#guard fe44_sqr polyLooseMax == ⟨0x195, 0x87, 0x6c⟩
#guard fe44_carry polyLooseMax == ⟨0xf, 0x3, 0x3⟩

-- POLY[2]: Silicon golden vector #2
private def polyGoldA2 : Fe44 := ⟨0x1947686fd229, 0x1e50e28cba8, 0x15ae244a0af5⟩
private def polyGoldB2 : Fe44 := ⟨0x2bfca240c7fb, 0x13c2bf77b436, 0x159192d268f7⟩

#guard fe44_mul polyGoldA2 polyGoldB2 == ⟨0x367b608d17d, 0x3c663a54efb, 0x5ce62e01fa6⟩
#guard asmPoly1305CarryMul polyGoldA2 polyGoldB2 == fe44_mul polyGoldA2 polyGoldB2

-- POLY[3]: Silicon golden vector #3
private def polyGoldA3 : Fe44 := ⟨0x11f7d258efdc, 0xe8e567a9450, 0x15c42a966fbc⟩
private def polyGoldB3 : Fe44 := ⟨0x2d75501bad50, 0xa42d0ad0f5a, 0x137d9becb807⟩

#guard fe44_mul polyGoldA3 polyGoldB3 == ⟨0xb5824d83e66, 0x366d8d938c2, 0x7715323694f⟩
#guard asmPoly1305CarryMul polyGoldA3 polyGoldB3 == fe44_mul polyGoldA3 polyGoldB3

-- POLY edge vectors: 0, 1, p - 1
private def polyZero : Fe44 := ⟨0, 0, 0⟩
private def polyOne : Fe44 := ⟨1, 0, 0⟩
private def polyMinusOne : Fe44 := ⟨0xffffffffffa, 0x7ffffffffff, 0x7ffffffffff⟩

#guard fe44_mul polyZero polyLooseMax == polyZero
#guard fe44_mul polyOne polyMinusOne == polyMinusOne
#guard eval44 (fe44_sqr polyMinusOne) % p_poly1305 == 1

/-! ## 3. Differential Fuzzing Suite (`fe52`/`Dettman` & `fe44` vs Reference x86-64 `.asm`) -/

private def nextRng (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

private def genLooseFe52 (s : UInt64) : Fe52 × UInt64 :=
  let m52 : Nat := 16 * 0xfffffffffffff + 1
  let m48 : Nat := 16 * 0xffffffffffff + 1
  let s0 := nextRng s; let l0 := s0.toNat % m52
  let s1 := nextRng s0; let l1 := s1.toNat % m52
  let s2 := nextRng s1; let l2 := s2.toNat % m52
  let s3 := nextRng s2; let l3 := s3.toNat % m52
  let s4 := nextRng s3; let l4 := s4.toNat % m48
  (⟨l0, l1, l2, l3, l4⟩, s4)

private def genLooseFe44 (s : UInt64) : Fe44 × UInt64 :=
  let s0 := nextRng s; let l0 := s0.toNat % (0x300000000000 + 1)
  let s1 := nextRng s0; let l1 := s1.toNat % (0x180000000000 + 1)
  let s2 := nextRng s1; let l2 := s2.toNat % (0x180000000000 + 1)
  (⟨l0, l1, l2⟩, s2)

private def checkSecpOne (a b : Fe52) : Bool :=
  let m := fe52_mul a b
  let mAsm := asmSecp256k1DettmanMul a b
  let sq := fe52_sqr a
  let sqAsm := asmSecp256k1DettmanMul a a
  let ta := fe52_carry a
  let tb := fe52_carry b
  let lhsDiff := fe52_mul (fe52_add ta tb) (fe52_sub ta tb)
  let rhsDiff := fe52_carry (fe52_sub (fe52_sqr ta) (fe52_sqr tb))
  (m == mAsm) &&
  (sq == sqAsm) &&
  (Dettman.mulmod secp256k1Params a.toList b.toList == mAsm.toList) &&
  (Dettman.squaremod secp256k1Params a.toList == sqAsm.toList) &&
  (eval52 m % p_secp256k1 == (eval52 a * eval52 b) % p_secp256k1) &&
  (eval52 lhsDiff % p_secp256k1 == eval52 rhsDiff % p_secp256k1)

private def checkPolyOne (a b : Fe44) : Bool :=
  let m := fe44_mul a b
  let mAsm := asmPoly1305CarryMul a b
  let sq := fe44_sqr a
  let sqAsm := asmPoly1305CarryMul a a
  let ta := fe44_carry a
  let tb := fe44_carry b
  let lhsDiff := fe44_mul (fe44_add ta tb) (fe44_sub ta tb)
  let rhsDiff := fe44_carry (fe44_sub (fe44_sqr ta) (fe44_sqr tb))
  (m == mAsm) &&
  (sq == sqAsm) &&
  (eval44 m % p_poly1305 == (eval44 a * eval44 b) % p_poly1305) &&
  (eval44 lhsDiff % p_poly1305 == eval44 rhsDiff % p_poly1305)

private def runSecpDifferentialSuite (iters : Nat) : Bool := Id.run do
  let mut s : UInt64 := 0x9e3779b97f4a7c15
  for i in [0:iters] do
    let (a, s1) := genLooseFe52 s
    let (b, s2) := genLooseFe52 s1
    s := s2
    let a' := if i < 5 then
      ⟨if i == 0 then 1 <<< 51 else 0,
       if i == 1 then 1 <<< 51 else 0,
       if i == 2 then 1 <<< 51 else 0,
       if i == 3 then 1 <<< 51 else 0,
       if i == 4 then 1 <<< 47 else 0⟩
    else a
    if !checkSecpOne a' b then
      return false
  return true

private def runPolyDifferentialSuite (iters : Nat) : Bool := Id.run do
  let mut s : UInt64 := 0xbf58476d1ce4e5b9
  for i in [0:iters] do
    let (a, s1) := genLooseFe44 s
    let (b, s2) := genLooseFe44 s1
    s := s2
    let a' := if i < 3 then
      ⟨if i == 0 then 1 <<< 43 else 0,
       if i == 1 then 1 <<< 42 else 0,
       if i == 2 then 1 <<< 42 else 0⟩
    else a
    if !checkPolyOne a' b then
      return false
  return true

#guard runSecpDifferentialSuite 128 == true
#guard runPolyDifferentialSuite 128 == true
#guard secp256k1DettmanMulLowerKOps.length == 48

end

/-! ## 4. Strict `<= std3` Axiom Assertions on Every Public Theorem (`130/130`) -/

#assert_std3 Dettman.ceilDiv_zero
#assert_std3 Dettman.ceilDiv_lower
#assert_std3 Dettman.ceilDiv_upper
#assert_std3 Dettman.ceilDiv_mono
#assert_std3 Dettman.ceilDiv_mul_self
#assert_std3 Dettman.pow2_mod_pow2_of_le
#assert_std3 Dettman.pow2_div_pow2_of_le
#assert_std3 Dettman.weightNat_zero
#assert_std3 Dettman.weightNat_pos
#assert_std3 Dettman.weightNat_props
#assert_std3 Dettman.weightNat_s_small
#assert_std3 Dettman.weightNat_s_big
#assert_std3 Dettman.weightNat_lt_width
#assert_std3 Dettman.assocEval_nil
#assert_std3 Dettman.assocEval_cons
#assert_std3 Dettman.assocEval_append
#assert_std3 Dettman.assocEval_map_mul
#assert_std3 Dettman.assocEval_map_mul_snd
#assert_std3 Dettman.assocEval_mul
#assert_std3 Dettman.assocEval_square
#assert_std3 Dettman.natEq_iff
#assert_std3 Dettman.natEq_self
#assert_std3 Dettman.assocEval_addAtWeight
#assert_std3 Dettman.assocEval_dedupWeights
#assert_std3 Dettman.assocEval_carry
#assert_std3 Dettman.assocEval_borrow
#assert_std3 Dettman.assocEval_splitOne
#assert_std3 Dettman.reduction_rule_nat
#assert_std3 Dettman.assocEval_reduceOne
#assert_std3 Dettman.length_addToNth
#assert_std3 Dettman.posEval_replicate_zero
#assert_std3 Dettman.posEval_addToNth
#assert_std3 Dettman.place_fst_lt
#assert_std3 Dettman.weight_place
#assert_std3 Dettman.length_fromAssoc
#assert_std3 Dettman.posEval_fromAssoc
#assert_std3 Dettman.posEval_posCarry
#assert_std3 Dettman.posEval_simpleEncode
#assert_std3 Dettman.weight_multiples_full
#assert_std3 Dettman.mod_quotient_zero
#assert_std3 Dettman.DettmanParams.c_correct
#assert_std3 Dettman.eval_carry_from_position
#assert_std3 Dettman.eval_carry_reduce
#assert_std3 Dettman.reduction_divides
#assert_std3 Dettman.eval_carry_reduce_rw
#assert_std3 Dettman.eval_carry_chain
#assert_std3 Dettman.eval_carry_reduce_chain
#assert_std3 Dettman.eval_move_to_weight_s
#assert_std3 Dettman.eval_carry_reduce_s
#assert_std3 Dettman.eval_reduce_carry_borrow
#assert_std3 Dettman.length_mulmod
#assert_std3 Dettman.length_squaremod
#assert_std3 Dettman.eval_mulmod
#assert_std3 Dettman.eval_squaremod
#assert_std3 Dettman.eval_mulmod_int
#assert_std3 Dettman.eval_squaremod_int
#assert_std3 Dettman.secp256k1_modulus_eq
#assert_std3 Dettman.secp256k1_weight_eq
#assert_std3 Dettman.secp256k1_eval_mulmod
#assert_std3 Dettman.secp256k1_eval_squaremod
#assert_std3 Dettman.mulmod_secp256k1_eq_schedule
#assert_std3 Dettman.DettmanMag52.mono
#assert_std3 Dettman.DettmanFiatOut52.toTight
#assert_std3 Dettman.dettman_secp256k1_mulmod_bounds
#assert_std3 Dettman.secp256k1_lowerK_no_d_mul_k_or_shr_d
#assert_std3 Secp256k1.eval52_eq_posEval
#assert_std3 Secp256k1.Fe52Mag.iff_dettmanMag
#assert_std3 Secp256k1.Fe52FiatOut.iff_dettmanFiatOut
#assert_std3 Secp256k1.Fe52Mag.mono
#assert_std3 Secp256k1.Fe52Tight.toLoose
#assert_std3 Secp256k1.Fe52FiatOut.toTight
#assert_std3 Secp256k1.Fe52Reduced.toFiatOut
#assert_std3 Secp256k1.Fe52Reduced.l4_lt_pow49
#assert_std3 Secp256k1.Fe52Reduced.toTight
#assert_std3 Secp256k1.fe52ReduceCore_bounds_and_dag
#assert_std3 Secp256k1.fe52_mul_toList_eq_schedule
#assert_std3 Secp256k1.fe52_mul_eq_dettman
#assert_std3 Secp256k1.fe52_mul_eval_mod
#assert_std3 Secp256k1.fe52_mul_eval_mod_int
#assert_std3 Secp256k1.fe52_mul_bounds_and_dag
#assert_std3 Secp256k1.fe52_mul_bounds_of_loose
#assert_std3 Secp256k1.fe52_mul_bounds_of_tight
#assert_std3 Secp256k1.fe52_sqr_eq_mul
#assert_std3 Secp256k1.fe52_sqr_eval_mod
#assert_std3 Secp256k1.fe52_sqr_eval_mod_int
#assert_std3 Secp256k1.fe52_sqr_bounds_and_dag
#assert_std3 Secp256k1.fe52_sqr_bounds_of_loose
#assert_std3 Secp256k1.fe52_add_eval
#assert_std3 Secp256k1.fe52_add_eval_mod
#assert_std3 Secp256k1.fe52_add_mag
#assert_std3 Secp256k1.fe52_add_bounds_of_tight
#assert_std3 Secp256k1.eval52_balance
#assert_std3 Secp256k1.fe52_sub_no_underflow
#assert_std3 Secp256k1.fe52_sub_eval_eq
#assert_std3 Secp256k1.fe52_sub_eval_mod_nat
#assert_std3 Secp256k1.fe52_sub_eval_mod_int
#assert_std3 Secp256k1.fe52_sub_bounds_of_tight
#assert_std3 Secp256k1.fe52_carry_eval_eq
#assert_std3 Secp256k1.fe52_carry_eval_mod
#assert_std3 Secp256k1.fe52_carry_bounds_and_dag
#assert_std3 Secp256k1.fe52_carry_bounds_of_loose
#assert_std3 Poly1305.poly1305_weights
#assert_std3 Poly1305.eval44_eq_posEval
#assert_std3 Poly1305.Fe44CarryOut.toTight
#assert_std3 Poly1305.Fe44Tight.toLoose
#assert_std3 Poly1305.fe44CarryReduceCore_eval_eq
#assert_std3 Poly1305.fe44CarryReduceCore_bounds_and_dag
#assert_std3 Poly1305.fe44_mul_eval_mod
#assert_std3 Poly1305.fe44_mul_eval_mod_int
#assert_std3 Poly1305.fe44_mul_bounds_and_dag
#assert_std3 Poly1305.fe44_mul_bounds_of_loose
#assert_std3 Poly1305.fe44_mul_bounds_of_tight
#assert_std3 Poly1305.fe44_sqr_eq_mul
#assert_std3 Poly1305.fe44_sqr_eval_mod
#assert_std3 Poly1305.fe44_sqr_eval_mod_int
#assert_std3 Poly1305.fe44_sqr_bounds_and_dag
#assert_std3 Poly1305.fe44_sqr_bounds_of_loose
#assert_std3 Poly1305.fe44_carry_eval_mod
#assert_std3 Poly1305.fe44_carry_eval_mod_int
#assert_std3 Poly1305.fe44_carry_bounds_and_dag
#assert_std3 Poly1305.fe44_carry_bounds_of_loose
#assert_std3 Poly1305.fe44_add_eval
#assert_std3 Poly1305.fe44_add_eval_mod
#assert_std3 Poly1305.fe44_add_bounds_of_tight
#assert_std3 Poly1305.eval44_balance
#assert_std3 Poly1305.fe44_sub_no_underflow
#assert_std3 Poly1305.fe44_sub_eval_eq
#assert_std3 Poly1305.fe44_sub_eval_mod_nat
#assert_std3 Poly1305.fe44_sub_eval_mod_int
#assert_std3 Poly1305.fe44_sub_bounds_of_tight

end LeanQbeTest.T.FiatCrypto.DettmanPolyMathTest
