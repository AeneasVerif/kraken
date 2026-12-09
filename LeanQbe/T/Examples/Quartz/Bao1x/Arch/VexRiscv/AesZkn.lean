/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Types
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv RV32 `Zknd`/`Zkne` AES-Zkn Accelerator V2
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AesZkn`)

Clean 3-tier (`QExpr` / `QEExpr` / `QFns`) algebraic $\text{GF}(2^8)/\langle x^8+x^4+x^3+x+1\rangle$
Quartz V2 staging module owning **exact `64` FF** (`romOut` `32` + `m2wCalc` `32`):
- Totalized `AesOp` 2-bit enum (`esi`, `dsi`, `esmi`, `dsmi`) + `aesCtrlOf`.
  - Shared $\text{GF}(2^8)$ `let fn` telescope (`xtime8`, `gfSq8`, `gfMul8`, `gfInv8`) +
  `aesSBox`/`aesInvSBox`.
- Stage 1 `romAddr`, Stage 2 `romSeq` (**preserving silicon's unconditional reload `.en(1'h1)`**
  per Spec §5!), Stage 3 `aesPost`, Stage 3→4 `calcSeq` (`!wbStuck`-gated), and unified `qAesZkn`.

Strictly RTL + `.Wf` proofs (`<= std3`), zero warnings.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AesZkn

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv

/-! ## 1. Totalized `AesOp` Enum & Hardware Struct Schemas (`64` FF Exact) -/

public section

-- Totalized RV32 `Zknd`/`Zkne` operation encoding (`bit 1 = mix`, `bit 0 = dec`).
quartz_enum! (width := 2) AesOp where
  | esi  := 0  -- aes32esi  (mix = 0, dec = 0)
  | dsi  := 1  -- aes32dsi  (mix = 0, dec = 1)
  | esmi := 2  -- aes32esmi (mix = 1, dec = 0)
  | dsmi := 3  -- aes32dsmi (mix = 1, dec = 1)

-- Complete `AesZkn` owned sequential state (`32 + 32 = 64` FF exact).
quartz_struct! AesZknState where
  romOut  : BitVec 32
  m2wCalc : BitVec 32

-- Stage-1 ROM address input bundle.
quartz_struct! AesRomAddrIn where
  op  : AesOp
  bs  : BitVec 2
  rs2 : BitVec 32

-- Stage-3 post-processing input bundle.
quartz_struct! AesPostIn where
  op      : AesOp
  bs      : BitVec 2
  rs1     : BitVec 32
  romData : BitVec 32

-- Unified `AesZkn` pipeline input bundle (`Ex` feeds Stage 1→2 `romOut`; `Mem` feeds Stage 3→4
-- `m2wCalc`).
quartz_struct! AesZknIn where
  exOp    : AesOp
  exBs    : BitVec 2
  exRs2   : BitVec 32
  memOp   : AesOp
  memBs   : BitVec 2
  memRs1  : BitVec 32
  wbStuck : BitVec 1

-- Unified `AesZkn` output bundle (`romOut` for MEM, `m2wCalc` for WB).
quartz_struct! AesZknOut where
  romOut  : BitVec 32
  m2wCalc : BitVec 32

end

@[expose] public section

/-! ## 2. Tier-1 Leaf Combinators (`QExpr`): `aesCtrlOf`, `rotl8`, `selectByte32`, `romAddr` -/

section LeafCombinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Project `(AesOp, bs)` into shared `AesZknCtrl` (`mix`, `dec`, `bs`). -/
def aesCtrlOf (op : QExpr var fn AesOp.qtype) (bs : QExpr var fn (.bits 2)) :
    QEExpr var fn AesZknCtrl :=
  (quartz|
    let op := $op
    let mix := match op with | AesOp.esmi | AesOp.dsmi => true | _ => false
    let dec := match op with | AesOp.dsi  | AesOp.dsmi => true | _ => false
    { mix := mix, dec := dec, bs := $bs : AesZknCtrl })

/-- Constant-distance 8-bit left rotation. -/
@[reducible] def rotl8 (k : Nat) (x : QExpr var fn (.bits 8)) : QExpr var fn (.bits 8) :=
  match k with
  | 1 => (quartz| $x[6:0] ++ $x[7:7])
  | 2 => (quartz| $x[5:0] ++ $x[7:6])
  | 3 => (quartz| $x[4:0] ++ $x[7:5])
  | 4 => (quartz| $x[3:0] ++ $x[7:4])
  | 6 => (quartz| $x[1:0] ++ $x[7:2])
  | _ => x

/-- 4-way byte selector `w[8*bs +: 8]`. -/
@[reducible] def selectByte32 (bs : QExpr var fn (.bits 2)) (w : QExpr var fn (.bits 32)) :
    QExpr var fn (.bits 8) :=
  qMux4 bs (quartz| $w[7:0]) (quartz| $w[15:8]) (quartz| $w[23:16]) (quartz| $w[31:24])

/-- NIST FIPS-197 inverse affine map `r1(x) ^ r3(x) ^ r6(x) ^ 0x05`. -/
@[reducible] def aesInvAff (x : QExpr var fn (.bits 8)) : QExpr var fn (.bits 8) :=
  (quartz| $rotl8(1, $x) ^^^ $rotl8(3, $x) ^^^ $rotl8(6, $x) ^^^ 0x05#8)

/-- Stage-1 ROM address: `romAddr[8:0] = {op == dsmi, rs2[8*bs +: 8]}`. -/
@[reducible] def romAddrExpr (op : QExpr var fn AesOp.qtype) (bs : QExpr var fn (.bits 2))
    (rs2 : QExpr var fn (.bits 32)) : QExpr var fn (.bits 9) :=
  (quartz| ($op == AesOp.dsmi) ++ $selectByte32($bs, $rs2))

end LeafCombinators

/-! ## 3. Tier-2/3 $\text{GF}(2^8)$ Telescope & AES Pipeline Kernels -/

/-- Reusable $\text{GF}(2^8)$ `let fn` telescope binding `xtime8`, `gfMul8`, `gfInv8`. -/
def withAesGf256 {var fn} {a b : QType}
    (k : fn (.bits 8) (.bits 8) → fn (.pair (.bits 8) (.bits 8)) (.bits 8) →
         fn (.bits 8) (.bits 8) → QFns var fn a b) : QFns var fn a b :=
  (quartz|
    let fn xtime8 (a : .bits 8) : .bits 8 :=
      (a[6:0] ++ 0#1) ^^^ (if a[7] then 0x1b#8 else 0#8)
    let fn gfSq8 (a : .bits 8) : .bits 8 :=
      let hi := 0#1 ++ a[7] ++ 0#1 ++ a[6] ++ 0#1 ++ a[5] ++ 0#1 ++ a[4]
      let s3 := xtime8(xtime8(hi)) ^^^ zext(8, a[3])
      let s2 := xtime8(xtime8(s3)) ^^^ zext(8, a[2])
      let s1 := xtime8(xtime8(s2)) ^^^ zext(8, a[1])
      xtime8(xtime8(s1)) ^^^ zext(8, a[0])
    let fn gfMul8 (ab : .pair (.bits 8) (.bits 8)) : .bits 8 :=
      let (a0, b) := ab
      let a1 := xtime8(a0); let a2 := xtime8(a1); let a3 := xtime8(a2)
      let a4 := xtime8(a3); let a5 := xtime8(a4); let a6 := xtime8(a5); let a7 := xtime8(a6)
      (if b[0] then a0 else 0#8) ^^^ (if b[1] then a1 else 0#8) ^^^
      (if b[2] then a2 else 0#8) ^^^ (if b[3] then a3 else 0#8) ^^^
      (if b[4] then a4 else 0#8) ^^^ (if b[5] then a5 else 0#8) ^^^
      (if b[6] then a6 else 0#8) ^^^ (if b[7] then a7 else 0#8)
    let fn gfInv8 (x : .bits 8) : .bits 8 :=
      let x2   := gfSq8(x)
      let x3   := gfMul8(x2, x)
      let x12  := gfSq8(gfSq8(x3))
      let x15  := gfMul8(x12, x3)
      let x240 := gfSq8(gfSq8(gfSq8(gfSq8(x15))))
      let x252 := gfMul8(x240, x12)
      gfMul8(x252, x2)
    $(k xtime8 gfMul8 gfInv8))

/-- Reusable 2-stage barrel byte-rotator `ROTL32(w, 8 * bs)` `let fn` telescope. -/
def withRotl32Bytes {var fn} {a b : QType}
    (k : fn (.pair (.bits 2) (.bits 32)) (.bits 32) → QFns var fn a b) : QFns var fn a b :=
  (quartz|
    let fn rotl_bytes (arg : .pair (.bits 2) (.bits 32)) : .bits 32 :=
      let (bs, w) := arg
      let s1 := if bs[0] then (w[23:0] ++ w[31:24]) else w
      if bs[1] then (s1[15:0] ++ s1[31:16]) else s1
    $(k rotl_bytes))

/-- CSE-factored NIST FIPS-197 forward affine map `y ^ r1 ^ r2 ^ r3 ^ r4 ^ 0x63`. -/
def aesFwdAffBody {var fn} (y : QExpr var fn (.bits 8)) : QEExpr var fn (.bits 8) :=
  (quartz|
    let t1 := $y ^^^ $rotl8(1, $y)
    t1 ^^^ $rotl8(2, t1) ^^^ $rotl8(4, $y) ^^^ 0x63#8)

/-- CSE-factored FIPS-197 `InvMixColumns` column `{0x0b·s, 0x0d·s, 0x09·s, 0x0e·s}`. -/
def aesInvMixColWordBody {var fn} (xtime8 : fn (.bits 8) (.bits 8)) (s : QExpr var fn (.bits 8)) :
    QEExpr var fn (.bits 32) :=
  (quartz|
    let s2  := xtime8($s); let s4 := xtime8(s2); let s8 := xtime8(s4)
    let s81 := s8 ^^^ $s;  let s84 := s8 ^^^ s4
    (s81 ^^^ s2) ++ (s84 ^^^ $s) ++ s81 ++ (s84 ^^^ s2))

/-- Stage-2 combinational 512×32 AES T-table word (pure $\text{GF}(2^8)$, zero tables). -/
def aesRomWordBody {var fn} (xtime8 gfInv8 : fn (.bits 8) (.bits 8))
    (addr : QExpr var fn (.bits 9)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let x   := $addr[7:0]
    let y   := gfInv8(x)
    let sb  := $aesFwdAffBody(y)
    let ia  := $aesInvAff(x)
    let isb := gfInv8(ia)
    let sb2 := xtime8(sb)
    let wordLo := isb ++ (sb2 ^^^ sb) ++ sb2 ++ sb
    let wordHi := $(aesInvMixColWordBody xtime8 (quartz| isb))
    if $addr[8] then wordHi else wordLo)

/-- Stage-3 post-processor: factored T-table lane select + `ROTL32(8*bs)` + XOR `rs1`. -/
def aesPostBody {var fn} (rotlBytes : fn (.pair (.bits 2) (.bits 32)) (.bits 32))
    (op : QExpr var fn AesOp.qtype) (bs : QExpr var fn (.bits 2))
    (rs1 rom : QExpr var fn (.bits 32)) : QEExpr var fn (.bits 32) :=
  (quartz|
    let op := $op; let rom := $rom
    let mix := match op with | AesOp.esmi | AesOp.dsmi => true | _ => false
    let dec := match op with | AesOp.dsi  | AesOp.dsmi => true | _ => false
    let b0 := rom[7:0]; let b1 := rom[15:8]; let b2 := rom[23:16]; let b3 := rom[31:24]
    let loByte  := if mix == dec then b0 else (if dec then b3 else b1)
    let hiBytes := if mix then (if dec then rom[31:8] else b2 ++ b0 ++ b0) else 0#24
    rotlBytes($bs, hiBytes ++ loByte) ^^^ $rs1)

/-! ## 4. Standalone Primitives & Sequential Modules (`64` FF Exact) -/

def qGfMul8 : QCombModule (.pair (.bits 8) (.bits 8)) (.bits 8) where
  name := "gfMul8"
  body := fun _ _ => withAesGf256 fun _ gfMul8 _ => (quartz| fn gfMul8(ab) := gfMul8(ab))

def qGfInv8 : QCombModule (.bits 8) (.bits 8) where
  name := "gfInv8"
  body := fun _ _ => withAesGf256 fun _ _ gfInv8 => (quartz| fn gfInv8(x) := gfInv8(x))

def qAesSBox : QCombModule (.bits 8) (.bits 8) where
  name := "aesSBox"
  body := fun _ _ => withAesGf256 fun _ _ gfInv8 =>
    (quartz| fn aesSBox(x) := let y := gfInv8(x); $aesFwdAffBody(y))

def qAesInvSBox : QCombModule (.bits 8) (.bits 8) where
  name := "aesInvSBox"
  body := fun _ _ => withAesGf256 fun _ _ gfInv8 =>
    (quartz| fn aesInvSBox(x) := let ia := $aesInvAff(x); gfInv8(ia))

def qRomAddr : QCombModule AesRomAddrIn.qtype (.bits 9) :=
  mkComb "aes_rom_addr" fun inp => romAddrExpr (quartz| inp.op) (quartz| inp.bs) (quartz| inp.rs2)

/-- Stage-2 `romSeq` (`32` FF): preserves silicon's unconditional reload (`.en(1'h1)`) per Spec §5.
-/
def qRomSeq : QSeqModule (.bits 9) (.bits 32) (.bits 32) :=
  mkSeq "aes_rom_seq" <|
    withAesGf256 fun xtime8 _ gfInv8 =>
      (quartz|
        fn aes_rom_seq (arg : .pair (.bits 32) (.bits 9)) : .pair (.bits 32) (.bits 32) :=
          let (curRom, addr) := arg
          let nextRom := $(aesRomWordBody xtime8 gfInv8 (quartz| addr))
          (nextRom, curRom))

def qAesPost : QCombModule AesPostIn.qtype (.bits 32) where
  name := "aes_post"
  body := fun _ _ =>
    withRotl32Bytes fun rotlBytes =>
      (quartz|
        fn aes_post (inp : AesPostIn.qtype) : .bits 32 :=
          $(aesPostBody rotlBytes (quartz| inp.op) (quartz| inp.bs) (quartz| inp.rs1) (quartz|
            inp.romData)))

/-- Unified `AesZkn` sequential pipeline (`64` FF exact: unconditional `romOut` + `!wbStuck`-gated
  `m2wCalc`). -/
def qAesZkn : QSeqModule AesZknIn.qtype AesZknState.qtype AesZknOut.qtype :=
  mkSeq "aes_zkn" <|
    withAesGf256 fun xtime8 _ gfInv8 =>
    withRotl32Bytes fun rotlBytes =>
      (quartz|
        fn aes_zkn (arg : .pair AesZknState.qtype AesZknIn.qtype) :
            .pair AesZknState.qtype AesZknOut.qtype :=
          let (st, inp) := arg
          -- Spec §5 guardrail: `romOut` reloads unconditionally (`.en(1'h1)` in silicon)
          let addr    := $romAddrExpr(inp.exOp, inp.exBs, inp.exRs2)
          let romNext := $(aesRomWordBody xtime8 gfInv8 (quartz| addr))
          let calcNext :=
            $(aesPostBody rotlBytes (quartz| inp.memOp) (quartz| inp.memBs) (quartz| inp.memRs1)
              (quartz| st.romOut))
          let st' : AesZknState.qtype := {
            romOut  := romNext,
            m2wCalc := if !inp.wbStuck then calcNext else st.m2wCalc
          }
          let out : AesZknOut.qtype := { romOut := st.romOut, m2wCalc := st.m2wCalc }
          (st', out))

/-! ## 5. Exact Flop-Count, Zero-Padding, & `.Wf` Proofs (`<= std3`) -/

theorem aesZkn_layout_checks :
    AesOp.qtype.size = 2 ∧
    AesZknState.qtype.size = 64 ∧
    AesZknState.qtype.hasNoPadding = true := by
  decide

theorem qGfMul8_wf     : qGfMul8.Wf := by
  dsimp only [QCombModule.Wf, qGfMul8,
    withAesGf256]; quartz_wf
theorem qGfInv8_wf     : qGfInv8.Wf := by
  dsimp only [QCombModule.Wf, qGfInv8,
    withAesGf256]; quartz_wf
theorem qAesSBox_wf    : qAesSBox.Wf := by
  dsimp only [QCombModule.Wf, qAesSBox, withAesGf256,
    aesFwdAffBody]; quartz_wf
theorem qAesInvSBox_wf : qAesInvSBox.Wf := by
  dsimp only [QCombModule.Wf, qAesInvSBox,
    withAesGf256]; quartz_wf
theorem qRomAddr_wf    : qRomAddr.Wf := by
  dsimp only [QCombModule.Wf, qRomAddr,
    mkComb]; quartz_wf
theorem qRomSeq_wf     : qRomSeq.Wf := by
  dsimp only [QSeqModule.Wf, qRomSeq, mkSeq,
    withAesGf256, aesRomWordBody, aesFwdAffBody, aesInvMixColWordBody]; quartz_wf
theorem qAesPost_wf    : qAesPost.Wf := by
  dsimp only [QCombModule.Wf, qAesPost,
    withRotl32Bytes, aesPostBody]; quartz_wf
theorem qAesZkn_wf     : qAesZkn.Wf := by
  dsimp only [QSeqModule.Wf, qAesZkn, mkSeq,
    withAesGf256, withRotl32Bytes, aesRomWordBody, aesFwdAffBody, aesInvMixColWordBody,
      aesPostBody]; quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.AesZkn
