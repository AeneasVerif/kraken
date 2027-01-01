module

import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.IselCore
import LeanQbe.T.Amd64.Isel
import LeanQbe.T.Amd64.IselLemmas3
import LeanQbe.T.Amd64.IselLemmas4
import LeanQbe.T.Amd64.IselLemmas5
import LeanQbe.T.Amd64.AsmV2.ElfLower
import LeanQbe.T.Examples.Bignum
import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51
import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXProg
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.RegaTestKit
import LeanQbeTest.T.X64DirPreds
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.IselCore
meta import LeanQbe.T.Amd64.Isel
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbe.T.Examples.Bignum
meta import LeanQbe.T.Examples.BignumProg
meta import LeanQbe.T.Examples.FiatCrypto.Sat.SatK
meta import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe51
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256ADX
meta import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXProg
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.RegaTestKit
meta import LeanQbeTest.T.X64DirPreds

/-!
# Fiat-Crypto Wave-2 x86-64 Codegen Tests (`X1` / `X2` / `X3a` / `X4`)

Regression and encoding tests for:
1. `X1`: Unconditional `.mulxFast` on unlocked `.umulw` (`mul4x4`, `fe51_{mul,sqr}`,
   `p256_{mul,sqr}`, and standalone flag-free `umulw`).
2. `X2`: `opMulwIns` `.mulxFast` `%rdx`-coalescing (1-insn direct, 2-insn dst=`%rdx`, 4-insn
   no-`.r11` GPR×GPR, 2-insn `.rdx`×imm, 2-insn constant fold) + AsmV2 encoding.
3. `X3a`: Plain `add`/`sub` for `.addc`/`.subb` with `cin = .imm false` (zero `xorl %r10d,%r10d`
   on `fe51_{mul,sqr}`, `addMod25519`, `subMod25519`; dual `adcx`/`adox` chains preserved on
   `mul4x4`, `p256_{mul,sqr}`).
4. `X4`: 1–2 insn immediate-count `fshr`/`fshl` via `shrd`/`shld` + `x64OpScr` scratch-constant
   preservation across immediate funnel shifts + AsmV2 encoding.
5. `#assert_std3` axiom audit on `opFunnel_imm_clob_wp`, `opFunnel_spec`, `opFunnel_zero32_spec`,
   `opAddc_spec`, `opSubb_spec`, `opMulw_spec`, `x64Gpr_opScr_spec`, `x64GprSpec`, `x64GprSpecExt`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FiatCodegenX1X4Test

open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Curve25519
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbeTest.T.RegaTestKit LeanQbeTest.T.X64DirPreds

/-! ## Helpers -/

meta def isMulDir : Directive → Bool
  | .instr (.regular _ _ (.mul _)) => true
  | _ => false

meta def isAdcxDir : Directive → Bool
  | .instr (.regular _ _ (.adcx _ _)) => true
  | _ => false

meta def isAdoxDir : Directive → Bool
  | .instr (.regular _ _ (.adox _ _)) => true
  | _ => false

meta def isAdcDir : Directive → Bool
  | .instr (.regular _ _ (.adc _ _)) => true
  | _ => false

meta def isSbbDir : Directive → Bool
  | .instr (.regular _ _ (.sbb _ _)) => true
  | _ => false

meta def isAddDir : Directive → Bool
  | .instr (.regular _ _ (.add _ _)) => true
  | _ => false

meta def isSubDir : Directive → Bool
  | .instr (.regular _ _ (.sub _ _)) => true
  | _ => false

meta def isShrdDir : Directive → Bool
  | .instr (.regular _ _ (.shrd _ _ _)) => true
  | _ => false

meta def isShldDir : Directive → Bool
  | .instr (.regular _ _ (.shld _ _ _)) => true
  | _ => false

meta def isXorR10Dir : Directive → Bool
  | .instr (.regular _ .W32 (.xor (.reg (.low .r10 .W32)) (.regOrMem (.reg (.low .r10 .W32))))) =>
    true
  | _ => false

meta def asmV2Ok (entry : Sym) (ds : List Directive) : Bool :=
  (AsmV2.lowerDirectives [entry] ds false false).isOk

meta def seqEncOk (insns : List Instr) : Bool :=
  let ds := [.label "t"] ++ emitClean insns ++ [.instr (insI .ret)]
  asmV2Ok "t" ds

/-! ## 1. `X1`: Unconditional `.mulxFast` on Flag-Free & Fiat-Crypto Kernels -/

/-- Minimal standalone `.umulw 64` with zero live flags. -/
meta def bareUmulwFn : Fn :=
  ⟨"bare_umulw", [i64, i64], [i64], fun _ _ (a, b, ()) =>
    .let_ (.mk (.umulw 64) (.var a, .var b, ())) fun (lo, hi, ()) =>
      .let_ (.mk (.add i64) (.var lo, .var hi, ())) fun (s, ()) =>
        .ret (.var s, ())⟩

meta def bareUmulwCode : List Directive := x64Code [bareUmulwFn]
meta def mul4x4Code : List Directive := x64Code [mul4x4Fn]
meta def fe51MulCode : List Directive := x64Code [fe51MulFn]
meta def fe51SqrCode : List Directive := x64Code [fe51SqrFn]
meta def p256MulCode : List Directive := x64Code [p256MulFn]
meta def p256SqrCode : List Directive := x64Code [p256SqrFn]
meta def addModCode : List Directive := x64Code [addMod25519Fn]
meta def subModCode : List Directive := x64Code [subMod25519Fn]

#guard x64Chk [bareUmulwFn]
#guard countDirs isMulxDir bareUmulwCode == 1 && countDirs isMulDir bareUmulwCode == 0
#guard asmV2Ok "bare_umulw" bareUmulwCode

#guard x64Chk [mul4x4Fn]
#guard countDirs isMulxDir mul4x4Code == 16 && countDirs isMulDir mul4x4Code == 0
#guard countDirs isAdcxDir mul4x4Code == 12 && countDirs isAdoxDir mul4x4Code == 12
#guard countDirs isSetccDir mul4x4Code == 0
#guard asmV2Ok mul4x4Fn.name mul4x4Code

#guard x64Chk [fe51MulFn]
#guard countDirs isMulxDir fe51MulCode == 25 && countDirs isMulDir fe51MulCode == 0
#guard countDirs isXorR10Dir fe51MulCode == 0
#guard asmV2Ok fe51MulFn.name fe51MulCode

#guard x64Chk [fe51SqrFn]
#guard countDirs isMulxDir fe51SqrCode == 15 && countDirs isMulDir fe51SqrCode == 0
#guard countDirs isXorR10Dir fe51SqrCode == 0
#guard asmV2Ok fe51SqrFn.name fe51SqrCode

#guard x64Chk [p256MulFn]
#guard countDirs isMulxDir p256MulCode == 20 && countDirs isMulDir p256MulCode == 0
#guard countDirs isAdcxDir p256MulCode == 22 && countDirs isAdoxDir p256MulCode == 20
#guard asmV2Ok p256MulFn.name p256MulCode

#guard x64Chk [p256SqrFn]
#guard countDirs isMulxDir p256SqrCode == 14 && countDirs isMulDir p256SqrCode == 0
#guard countDirs isAdcxDir p256SqrCode == 15 && countDirs isAdoxDir p256SqrCode == 13
#guard asmV2Ok p256SqrFn.name p256SqrCode

/-! ## 2. `X2`: `opMulwIns` `.mulxFast` `%rdx`-Coalescing & AsmV2 Encoding -/

meta def checkMulxCase (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rlo rhi : Reg64)
    (wantLen : Nat) (wantMulx : Nat) : Bool :=
  match opMulwIns w false pa pb (.gpr rlo) (.gpr rhi) .mulxFast with
  | some (insns, clob) =>
    insns.length == wantLen &&
    clob == maskNone &&
    countDirs isMulxDir (emitClean insns) == wantMulx &&
    seqEncOk insns
  | none => false

-- 1 insn when either source is already in `%rdx`
#guard checkMulxCase .W64 (.gpr .rdx) (.gpr .rcx) .rax .r8 1 1
#guard checkMulxCase .W64 (.gpr .rcx) (.gpr .rdx) .rax .r8 1 1
#guard checkMulxCase .W32 (.gpr .rdx) (.gpr .rcx) .rax .r8 1 1
#guard checkMulxCase .W32 (.gpr .rcx) (.gpr .rdx) .rax .r8 1 1

-- 2 insns when `%rdx` is a destination (no save/restore of `%rdx`)
#guard checkMulxCase .W64 (.gpr .rdi) (.gpr .rsi) .rdx .r8 2 1
#guard checkMulxCase .W64 (.gpr .rdi) (.gpr .rsi) .r8 .rdx 2 1
#guard checkMulxCase .W32 (.gpr .rdi) (.gpr .rsi) .rdx .r8 2 1
#guard checkMulxCase .W32 (.gpr .rdi) (.gpr .rsi) .r8 .rdx 2 1

-- 4 insns for general GPR×GPR (no `.r11` copy!)
#guard checkMulxCase .W64 (.gpr .rdi) (.gpr .rsi) .rax .rcx 4 1
#guard checkMulxCase .W32 (.gpr .rdi) (.gpr .rsi) .rax .rcx 4 1

-- 2 insns when `%rdx` × imm (load imm into `.r11`, direct `mulx`, no `%rdx` save/restore)
#guard checkMulxCase .W64 (.gpr .rdx) (.imm 19#64) .rax .rcx 2 1
#guard checkMulxCase .W64 (.imm 19#64) (.gpr .rdx) .rax .rcx 2 1

-- 2 insns for imm × imm constant fold (0 `mulx`)
#guard checkMulxCase .W64 (.imm 19#64) (.imm 38#64) .rax .rcx 2 0
#guard checkMulxCase .W32 (.imm 19#32) (.imm 38#32) .rax .rcx 2 0

/-! ## 3. `X3a`: Plain `add`/`sub` on `cin = .imm false` -/

meta def checkPlainAddc (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Bool :=
  match opAddcIns w pa pb (.imm false) (.gpr rd) (.flag .c) .default with
  | some (insns, _) =>
    let ds := emitClean insns
    countDirs isAddDir ds == 1 && countDirs isAdcDir ds == 0 &&
    countDirs isXorR10Dir ds == 0 && seqEncOk insns
  | none => false

meta def checkPlainSubb (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Bool :=
  match opSubbIns w pa pb (.imm false) (.gpr rd) (.flag .c) with
  | some (insns, _) =>
    let ds := emitClean insns
    countDirs isSubDir ds == 1 && countDirs isSbbDir ds == 0 &&
    countDirs isXorR10Dir ds == 0 && seqEncOk insns
  | none => false

#guard checkPlainAddc .W64 (.gpr .rax) (.gpr .rcx) .rax
#guard checkPlainAddc .W64 (.gpr .rdi) (.gpr .rsi) .rax
#guard checkPlainAddc .W64 (.gpr .rax) (.imm 19#64) .rax
#guard checkPlainAddc .W32 (.gpr .rax) (.gpr .rcx) .rax

#guard checkPlainSubb .W64 (.gpr .rax) (.gpr .rcx) .rax
#guard checkPlainSubb .W64 (.gpr .rdi) (.gpr .rsi) .rax
#guard checkPlainSubb .W64 (.gpr .rax) (.imm 19#64) .rax
#guard checkPlainSubb .W32 (.gpr .rax) (.gpr .rcx) .rax

#guard x64Chk [addMod25519Fn] && countDirs isXorR10Dir addModCode == 0
#guard x64Chk [subMod25519Fn] && countDirs isXorR10Dir subModCode == 0
#guard asmV2Ok addMod25519Fn.name addModCode && asmV2Ok subMod25519Fn.name subModCode

/-! ## 4. `X4`: 1–2 Insn Immediate `fshr`/`fshl` via `shrd`/`shld` & `x64OpScr` -/

meta def checkFunnelImm (w : Width) (isRight : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (cnt : BitVec w.bits)
    (rd : Reg64) (wantLen : Nat) : Bool :=
  match opFunnelIns w isRight pa pb (.imm cnt) rd with
  | some (insns, _) =>
    let ds := emitClean insns
    let shCnt := if isRight then countDirs isShrdDir ds else countDirs isShldDir ds
    insns.length == wantLen && shCnt == 1 && seqEncOk insns
  | none => false

-- `fshr(hi, lo, 51)`: dstArg = pb (lo), srcArg = pa (hi)
#guard checkFunnelImm .W64 true (.gpr .rcx) (.gpr .rax) 51#64 .rax 1
#guard checkFunnelImm .W64 true (.gpr .rsi) (.gpr .rdi) 51#64 .rax 2
#guard checkFunnelImm .W64 true (.gpr .rax) (.gpr .rdi) 51#64 .rax 3
#guard checkFunnelImm .W32 true (.gpr .rcx) (.gpr .rax) 13#32 .rax 1
#guard checkFunnelImm .W32 true (.gpr .rsi) (.gpr .rdi) 13#32 .rax 2
#guard checkFunnelImm .W32 true (.gpr .rax) (.gpr .rdi) 13#32 .rax 3

-- `fshl(hi, lo, 13)`: dstArg = pa (hi), srcArg = pb (lo)
#guard checkFunnelImm .W64 false (.gpr .rax) (.gpr .rcx) 13#64 .rax 1
#guard checkFunnelImm .W64 false (.gpr .rdi) (.gpr .rsi) 13#64 .rax 2
#guard checkFunnelImm .W64 false (.gpr .rdi) (.gpr .rax) 13#64 .rax 3
#guard checkFunnelImm .W32 false (.gpr .rax) (.gpr .rcx) 13#32 .rax 1

-- `x64OpScr` scratch-constant cache preservation across immediate `fshr`/`fshl`
meta def testScr : List (Reg64 × BitVec 64) :=
  [(.r10, 0x7ffffffffffff#64), (.r11, 19#64)]

#guard match x64OpScr testScr (.fshr 64) (.gpr .rcx, .gpr .rax, .imm 51#64, ())
    (.gpr .rax, ()) .default with
  | some (ds, _, scr') => ds.length == 1 && scr' == testScr
  | none => false

#guard match x64OpScr testScr (.fshr 64) (.gpr .rsi, .gpr .rdi, .imm 51#64, ())
    (.gpr .rax, ()) .default with
  | some (ds, _, scr') => ds.length == 2 && scr' == testScr
  | none => false

#guard match x64OpScr testScr (.fshr 64) (.gpr .rax, .gpr .rdi, .imm 51#64, ())
    (.gpr .rax, ()) .default with
  | some (ds, _, scr') => ds.length == 3 && scr' == [(.r10, 0x7ffffffffffff#64)]
  | none => false

#guard match x64OpScr testScr (.fshl 64) (.gpr .rdi, .gpr .rsi, .imm 13#64, ())
    (.gpr .rax, ()) .default with
  | some (ds, _, scr') => ds.length == 2 && scr' == testScr
  | none => false

/-- End-to-end compiled `fshr 64` imm51 + `fshl 64` imm13 kernel (Curve25519 carry pattern). -/
meta def funnelImmFn : Fn :=
  ⟨"funnel_imm_carry", [i64, i64], [i64], fun _ _ (hi, lo, ()) =>
    .let_ (.mk (.fshr 64) (.var hi, .var lo, .imm 51#64, ())) fun (r, ()) =>
      .let_ (.mk (.fshl 64) (.var r, .var lo, .imm 13#64, ())) fun (o, ()) =>
        .ret (.var o, ())⟩

meta def funnelImmCode : List Directive := x64Code [funnelImmFn]

#guard x64Chk [funnelImmFn]
#guard countDirs isShrdDir funnelImmCode == 1 && countDirs isShldDir funnelImmCode == 1
#guard asmV2Ok "funnel_imm_carry" funnelImmCode

/-! ## 5. Strict `#assert_std3` Formal Axiom Audit -/

#assert_std3 LeanQbe.T.Amd64.opFunnel_imm_clob_wp
#assert_std3 LeanQbe.T.Amd64.opFunnel_spec
#assert_std3 LeanQbe.T.Amd64.opFunnel_zero32_spec
#assert_std3 LeanQbe.T.Amd64.opAddc_spec
#assert_std3 LeanQbe.T.Amd64.opSubb_spec
#assert_std3 LeanQbe.T.Amd64.opMulw_spec
#assert_std3 LeanQbe.T.Amd64.x64Gpr_opScr_spec
#assert_std3 LeanQbe.T.Amd64.x64GprSpec
#assert_std3 LeanQbe.T.Amd64.x64GprSpecExt

end LeanQbeTest.T.FiatCodegenX1X4Test
