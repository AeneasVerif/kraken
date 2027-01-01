/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.ImageDataP384
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384Math
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384CurveMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384DerSec1Spec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.StaticCertsP384
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384.P384VerifyProof

/-!
# End-to-End BaoWeb Host VexRiscv RV32IMAC P-384 ECDSA Verifier (`BioCrypto.P384.EndToEnd`)

Top-level public auditor entrypoint for BaoWeb's NIST P-384 pre-hashed DER ECDSA verifier
(`LeanQbe/T/Examples/Quartz/Bao1x/Bio/Firmware/P384/p384_verify.rs`, compiled RV32IMAC image
`4,264 B .text + 748 B .rodata = 5,012 B`, load address `0x6009_0000`, SHA-256
`4573dd985438ea8578001747a0e6335cde51994176d6080ae9440d1619b53515`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384

open Kraken.RISCV
open LeanQbe.T.Examples.FiatCrypto.P384Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

/-! ## 1. Algebraic FIPS 186-4 Verification Predicate -/

/-- Pure algebraic FIPS 186-4 pre-hashed NIST P-384 ECDSA verification relation over byte lists
`(sec1, prehash, der)` (for 48-byte prehashes). -/
def P384Fips1864Valid (sec1 prehash der : List UInt8) : Prop :=
  ∃ Q r s,
    parseSec1PubkeySpec sec1 = some Q ∧
    parseDerSigSpec der = some (r, s) ∧
    (AffPt.pt (fromMont Q.1) (fromMont Q.2)).onCurve ∧
    1 ≤ r ∧ r < n384 ∧ 1 ≤ s ∧ s < n384 ∧
    shamirVerifyMont Q
      ((beBytesVal prehash % n384 * scInv s) % n384)
      ((r * scInv s) % n384) = some r

private theorem bool_ite_zero_iff (b : Bool) : (if b then 0#32 else 1#32) = 0#32 ↔ b = true := by
  cases b <;> decide

private theorem bool_ite_mem_01 (b : Bool) :
    (if b then 0#32 else 1#32) = 0#32 ∨ (if b then 0#32 else 1#32) = 1#32 := by
  cases b <;> simp

/-! ## 2. Headline 1: Static Decode, Opcode Hygiene & `.rodata` Certificates -/

/-- Complete static certificate bundle for the pinned `5,012`-byte BaoWeb P-384 RV32IMAC image. -/
def P384StaticCerts : Prop :=
  p384Bytes.size = 5012 ∧
  checkP384TextRange 0 p384TextSize 1500 = true ∧
  p384RodataFe12 RO_N = N_FE ∧
  p384RodataFe12 RO_ZERO = ZERO_FE ∧
  p384RodataFe12 RO_P = P_FE ∧
  p384RodataFe12 RO_R2_MOD_P = R2_MOD_P_FE ∧
  p384RodataFe12 RO_P_PLUS_1_DIV_4 = P_PLUS_1_DIV_4_FE ∧
  p384RodataFe12 RO_R_MOD_P = R_MOD_P_FE ∧
  p384RodataFe12 RO_ONE = ONE_FE ∧
  p384RodataFe12 RO_R2_MOD_N = R2_MOD_N_FE ∧
  p384RodataFe12 RO_GX_MONT = GX_MONT_FE ∧
  p384RodataFe12 RO_GY_MONT = GY_MONT_FE ∧
  p384RodataFe12 RO_P_MINUS_2 = P_MINUS_2_FE ∧
  p384RodataFe12 RO_N_MINUS_2 = N_MINUS_2_FE ∧
  p384RodataFe12 RO_R_MOD_N = R_MOD_N_FE ∧
  p384RodataFe12 RO_B_MONT = B_MONT_FE

theorem p384_static_certs : P384StaticCerts :=
  ⟨p384Bytes_size, p384_text_all_valid_rv32imc, p384_rodata_constants_exact⟩

/-! ## 3. Headline 2: Curve, Montgomery, SEC1 & DER Algebraic Bridge -/

/-- Pure-algebraic NIST P-384 curve, Montgomery Jacobian, SEC1, DER, and FIPS 186-4 bridge. -/
def P384CurveAlgebraBridge : Prop :=
  (AffPt.pt Gx Gy).onCurve ∧
  (∀ P : JacPt, jacEqOrInf (jacFromMont (ptDoubleMont P)) (jacDouble (jacFromMont P))) ∧
  (∀ (P : JacPt) (Q : Nat × Nat), P.canonical → Q.1 < p384 ∧ Q.2 < p384 →
    jacEqOrInf (jacFromMont (ptAddMixedMont P Q))
      (jacAdd (jacFromMont P) ⟨fromMont Q.1, fromMont Q.2, 1⟩)) ∧
  (∀ (P : JacPt), P.canonical →
    match jacToAffineMont P with
    | none => P.Z = 0
    | some (xm, ym) =>
      P.Z ≠ 0 ∧ xm < p384 ∧ ym < p384 ∧
      (fromMont xm, fromMont ym) = jacToAffPair (jacFromMont P)) ∧
  (∀ (sec1 : List UInt8) (Q : Nat × Nat), parseSec1PubkeySpec sec1 = some Q →
    Q.1 < p384 ∧ Q.2 < p384 ∧ (AffPt.pt (fromMont Q.1) (fromMont Q.2)).onCurve) ∧
  (∀ (x y : Nat), (AffPt.pt x y).onCurve →
    parseSec1PubkeySpec (0x04 :: (natToBe48 x ++ natToBe48 y)) = some (toMont x, toMont y)) ∧
  (∀ (der : List UInt8) (r s : Nat), parseDerSigSpec der = some (r, s) →
    1 ≤ r ∧ r < n384 ∧ 1 ≤ s ∧ s < n384) ∧
  (∀ sec1 prehash der,
    verifyP384PrehashDerSpec sec1 prehash der = true ↔
      prehash.length = 48 ∧ P384Fips1864Valid sec1 prehash der) ∧
  parseSec1PubkeySpec katPubkeyGUncomp = some (toMont Gx, toMont Gy)

theorem p384_curve_algebra_bridge : P384CurveAlgebraBridge :=
  ⟨G_onCurve, jacFromMont_ptDoubleMont, fun _ _ hP hQ => jacFromMont_ptAddMixedMont hP hQ,
   fun _ hP => jacToAffineMont_sound hP, fun _ _ h => parseSec1PubkeySpec_onCurve h,
   fun _ _ h => parseSec1PubkeySpec_uncomp h, fun _ _ _ h => parseDerSigSpec_range h,
   verifyP384PrehashDerSpec_iff, katPubkeyGUncomp_parse⟩

/-! ## 4. Headline 3 & 4: `verify_p384_prehash_der` & `_start` End-to-End Liftings -/

/-- Complete RV32IMAC end-to-end verification of `verify_p384_prehash_der` (`0x6009_053c`,
peak stack `2,928 B` = `732` words) directly over `Kraken.RISCV.byteStep1 .rv32imacM p384Bytes`. -/
theorem p384_verify_end_to_end {st0 : MachineState 32}
    {ra sp pSec pPre pDer : BitVec 32} {secLen derLen : Nat}
    {secBs preBs derBs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_VERIFY_P384_PREHASH_DER)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2928 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pSec) (hA1 : st0.data.regs.get .a1 = BitVec.ofNat 32 secLen)
    (hA2 : st0.data.regs.get .a2 = pPre)
    (hA3 : st0.data.regs.get .a3 = pDer) (hA4 : st0.data.regs.get .a4 = BitVec.ofNat 32 derLen)
    (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 732 wsSp ⋆
      ((P384Region.byte pSec secLen secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆
      ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      (st1.data.regs.get .a0 = 0#32 ∨ st1.data.regs.get .a0 = 1#32) ∧
      (st1.data.regs.get .a0 = 0#32 ↔
        P384Fips1864Valid ((List.range secLen).map secBs)
          ((List.range 48).map preBs) ((List.range derLen).map derBs)) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 732 wsSp' ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨steps, st1, wsSp', hSteps, hPc1, hRa1, hA0_1, hAbi, hMem1⟩ :=
    verify_p384_prehash_der_spec hPc hRa hRaAl hSp hSpAl hSpGe
      hA0 hA1 hA2 hA3 hA4 hSecWrap hPreWrap hDerNz hDerWrap hMem
  exact ⟨steps, st1, wsSp', hSteps, hPc1, hRa1, hA0_1 ▸ bool_ite_mem_01 _,
    by
      rw [hA0_1, bool_ite_zero_iff, verifyP384PrehashDerSpec_iff]
      exact ⟨(·.2), fun h => ⟨by simp, h⟩⟩,
    hAbi, hMem1⟩

/-- Complete RV32IMAC end-to-end verification of firmware entry point `_start` (`0x6009_0000`,
peak stack `2,944 B` = `736` words). -/
theorem p384_start_end_to_end {st0 : MachineState 32}
    {ra sp pSec pPre pDer : BitVec 32} {secLen derLen : Nat}
    {secBs preBs derBs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_START)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2944 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pSec) (hA1 : st0.data.regs.get .a1 = BitVec.ofNat 32 secLen)
    (hA2 : st0.data.regs.get .a2 = pPre)
    (hA3 : st0.data.regs.get .a3 = pDer) (hA4 : st0.data.regs.get .a4 = BitVec.ofNat 32 derLen)
    (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 736 wsSp ⋆
      ((P384Region.byte pSec secLen secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆
      ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .ra = ra ∧
      (st1.data.regs.get .a0 = 0#32 ∨ st1.data.regs.get .a0 = 1#32) ∧
      (st1.data.regs.get .a0 = 0#32 ↔
        P384Fips1864Valid ((List.range secLen).map secBs)
          ((List.range 48).map preBs) ((List.range derLen).map derBs)) ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 736 wsSp' ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨steps, st1, wsSp', hSteps, hPc1, hRa1, hA0_1, hAbi, hMem1⟩ :=
    start_spec hPc hRa hRaAl hSp hSpAl hSpGe
      hA0 hA1 hA2 hA3 hA4 hSecWrap hPreWrap hDerNz hDerWrap hMem
  exact ⟨steps, st1, wsSp', hSteps, hPc1, hRa1, hA0_1 ▸ bool_ite_mem_01 _,
    by
      rw [hA0_1, bool_ite_zero_iff, verifyP384PrehashDerSpec_iff]
      exact ⟨(·.2), fun h => ⟨by simp, h⟩⟩,
    hAbi, hMem1⟩

/-! ## 5. Headline 5: Strict SEC1 & ASN.1 DER Canonical Rejection -/

/-- Any non-canonical or malformed SEC1 public key or ASN.1 DER signature is unconditionally
rejected (`a0 = 1#32`) by `_start` without panicking or reading out-of-bounds. -/
theorem p384_strict_canonical_rejection {st0 : MachineState 32}
    {ra sp pSec pPre pDer : BitVec 32} {secLen derLen : Nat}
    {secBs preBs derBs : Nat → UInt8} {wsSp : Nat → BitVec 32} {frame : Mem 32 → Prop}
    (hPc : st0.pc = p384Pc64 PC_START)
    (hRa : st0.data.regs.get .ra = ra) (hRaAl : ra.toNat % 2 = 0)
    (hSp : st0.data.regs.get .sp = sp) (hSpAl : sp.toNat % 4 = 0) (hSpGe : 2944 ≤ sp.toNat)
    (hA0 : st0.data.regs.get .a0 = pSec) (hA1 : st0.data.regs.get .a1 = BitVec.ofNat 32 secLen)
    (hA2 : st0.data.regs.get .a2 = pPre)
    (hA3 : st0.data.regs.get .a3 = pDer) (hA4 : st0.data.regs.get .a4 = BitVec.ofNat 32 derLen)
    (hSecWrap : pSec.toNat + secLen < 2 ^ 32)
    (hPreWrap : pPre.toNat + 48 ≤ 2 ^ 32)
    (hDerNz : 0 < pDer.toNat) (hDerWrap : pDer.toNat + derLen < 2 ^ 32)
    (hMem : st0.data.dmem =⋆ stackSep sp 736 wsSp ⋆
      ((P384Region.byte pSec secLen secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆
      ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))))
    (hBad : parseSec1PubkeySpec ((List.range secLen).map secBs) = none ∨
      parseDerSigSpec ((List.range derLen).map derBs) = none) :
    ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 ra ∧
      st1.data.regs.get .a0 = 1#32 ∧
      P384AbiPreserved st0.data.regs st1.data.regs ∧
      st1.data.dmem =⋆ stackSep sp 736 wsSp' ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame)))) := by
  obtain ⟨steps, st1, wsSp', hSteps, hPc1, _, hA0_01, hIff, hAbi, hMem1⟩ :=
    p384_start_end_to_end hPc hRa hRaAl hSp hSpAl hSpGe
      hA0 hA1 hA2 hA3 hA4 hSecWrap hPreWrap hDerNz hDerWrap hMem
  refine ⟨steps, st1, wsSp', hSteps, hPc1, hA0_01.resolve_left fun h0 => ?_, hAbi, hMem1⟩
  rcases hIff.mp h0 with ⟨_, _, _, hQ, hRS, _⟩
  rcases hBad with hNoQ | hNoRS <;> simp_all

/-! ## 6. Headline 6: Constructive Non-Vacuity Witness -/

private theorem flatMap_toBytes4_len (n : Nat) (ws : Nat → BitVec 32) :
    ((List.range n).flatMap (fun i => Int.toBytes 4 (ws i).toInt)).length = 4 * n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Int.toBytes_length]
    omega

private theorem list_map_range_getD (xs : List UInt8) :
    (List.range xs.length).map (fun i => xs.getD i 0) = xs := by
  apply List.ext_get (by simp)
  intro i _ h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Constructive non-vacuity witness inhabiting every precondition of `p384_start_end_to_end`. -/
theorem p384_nonvacuity_witness :
    ∃ (st0 st1 : MachineState 32) (steps : Nat),
      st0.pc = p384Pc64 PC_START ∧
      P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 0x20008000#32 ∧
      (st1.data.regs.get .a0 = 0#32 ∨ st1.data.regs.get .a0 = 1#32) ∧
      (st1.data.regs.get .a0 = 0#32 ↔
        P384Fips1864Valid katPubkeyGUncomp katPrehash2G katDerSig2G) ∧
      P384AbiPreserved st0.data.regs st1.data.regs := by
  let base : BitVec 32 := 0x60090000#32
  let sp : BitVec 32 := 0x60090b80#32
  let ra : BitVec 32 := 0x20008000#32
  let pSec : BitVec 32 := 0x60090b80#32
  let pPre : BitVec 32 := 0x60090be1#32
  let pDer : BitVec 32 := 0x60090c11#32
  let ws0 : Nat → BitVec 32 := fun _ => 0#32
  let secBs : Nat → UInt8 := fun i => katPubkeyGUncomp.getD i 0
  let preBs : Nat → UInt8 := fun i => katPrehash2G.getD i 0
  let derBs : Nat → UInt8 := fun i => katDerSig2G.getD i 0
  let bStk := (P384Region.word base 736 ws0).toBytes
  let bSec := (P384Region.byte pSec katPubkeyGUncomp.length secBs).toBytes
  let bPre := (P384Region.byte pPre 48 preBs).toBytes
  let bDer := (P384Region.byte pDer katDerSig2G.length derBs).toBytes
  let padLen : Nat := 0x497 - katDerSig2G.length
  let bPad := List.replicate padLen (0 : UInt8)
  let bRo := (P384Region.word P384_RODATA_BASE (p384RodataSize / 4) p384RodataWord).toBytes
  have hDerLen : katDerSig2G.length ≤ 112 := by decide +kernel
  have hLStk : bStk.length = 2944 := by simpa [bStk,
      P384Region.toBytes] using flatMap_toBytes4_len 736 ws0
  have hLSec : bSec.length = 97 := by simp [bSec, P384Region.toBytes, katPubkeyGUncomp_len]
  have hLPre : bPre.length = 48 := by simp [bPre, P384Region.toBytes]
  have hLDer : bDer.length = katDerSig2G.length := by simp [bDer, P384Region.toBytes]
  have hLPad : bPad.length = padLen := List.length_replicate
  have hLRo : bRo.length = 748 := by
    simpa [bRo, P384Region.toBytes, p384RodataSize] using flatMap_toBytes4_len 187 p384RodataWord
  let mAll : Mem 32 := (bStk ++ (bSec ++ (bPre ++ (bDer ++ (bPad ++ bRo))))).At base
  let pPad : BitVec 32 := pDer + BitVec.ofNat 32 katDerSig2G.length
  have hA4 : pPad + BitVec.ofNat 32 padLen = P384_RODATA_BASE := by
    dsimp only [pPad]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show katDerSig2G.length + padLen = 0x497 by omega]
    decide
  have hSepAll : mAll =⋆ stackSep sp 736 ws0 ⋆
      ((P384Region.byte pSec katPubkeyGUncomp.length secBs).asSep ⋆
      ((P384Region.byte pPre 48 preBs).asSep ⋆
      ((P384Region.byte pDer katDerSig2G.length derBs).asSep ⋆
      (P384RodataSep ⋆ Eq (bPad.At pPad))))) := by
    have hEq : Eq mAll = Eq (bStk.At base) ⋆ (Eq (bSec.At pSec) ⋆ (Eq (bPre.At pPre) ⋆
        (Eq (bDer.At pDer) ⋆ (Eq (bPad.At pPad) ⋆ Eq (bRo.At P384_RODATA_BASE))))) := by
      dsimp only [mAll]
      rw [Mem.At_append_sep bStk _ base (by
          simp [hLStk, hLSec, hLPre, hLDer, hLPad, hLRo]
          omega),
        hLStk, show base + BitVec.ofNat 32 2944 = pSec by decide,
        Mem.At_append_sep bSec _ pSec (by
            simp [hLSec, hLPre, hLDer, hLPad, hLRo]
            omega),
        hLSec, show pSec + BitVec.ofNat 32 97 = pPre by decide,
        Mem.At_append_sep bPre _ pPre (by
            simp [hLPre, hLDer, hLPad, hLRo]
            omega),
        hLPre, show pPre + BitVec.ofNat 32 48 = pDer by decide,
        Mem.At_append_sep bDer _ pDer (by
            simp [hLDer, hLPad, hLRo]
            omega), hLDer,
        Mem.At_append_sep bPad bRo pPad (by
            simp [hLPad, hLRo]
            omega), hLPad, hA4]
    rw [show stackSep sp 736 ws0 = Eq (bStk.At base) by
          unfold stackSep P384Region.asSep P384Region.base
          rw [show sp - BitVec.ofNat 32 (4 * 736) = base by decide],
        show P384RodataSep = Eq (bRo.At P384_RODATA_BASE) from rfl,
        Std.ExtHashMap.sep_comm (Eq (bRo.At P384_RODATA_BASE)) (Eq (bPad.At pPad))]
    exact (congrFun hEq mAll).mp rfl
  let rf0 : RegFile 32 :=
    { X1 := ra, X2 := sp, X10 := pSec, X11 := BitVec.ofNat 32 katPubkeyGUncomp.length,
      X12 := pPre, X13 := pDer, X14 := BitVec.ofNat 32 katDerSig2G.length }
  let st0 : MachineState 32 := ⟨⟨rf0, mAll, {}⟩, p384Pc64 PC_START⟩
  obtain ⟨steps, st1, _, hSteps, hPc1, _, hA0_01, hIff, hAbi, _⟩ :=
    p384_start_end_to_end (st0 := st0) (ra := ra) (sp := sp) (pSec := pSec)
      (pPre := pPre) (pDer := pDer) (secLen := katPubkeyGUncomp.length)
      (derLen := katDerSig2G.length) (secBs := secBs) (preBs := preBs) (derBs := derBs)
      (wsSp := ws0) (frame := Eq (bPad.At pPad))
      rfl rfl (by decide) rfl (by decide) (by decide) rfl rfl rfl rfl rfl
      (by
        rw [katPubkeyGUncomp_len]
        decide) (by decide) (by decide)
      (by
        change 0x60090c11 + katDerSig2G.length < 2 ^ 32
        omega) hSepAll
  rw [list_map_range_getD katPubkeyGUncomp,
    show (List.range 48).map preBs = katPrehash2G by
      rw [← katPrehash2G_len]
      exact list_map_range_getD _,
    list_map_range_getD katDerSig2G] at hIff
  exact ⟨st0, st1, steps, rfl, hSteps, hPc1, hA0_01, hIff, hAbi⟩

/-! ## 7. Unified Crown-Jewel Entrypoint (`p384_end_to_end_verified`) -/

/-- Single unified auditor headline composing all static certs, curve algebra, universal RV32IMAC
liftings of `verify_p384_prehash_der` and `_start`, and constructive non-vacuity. -/
theorem p384_end_to_end_verified :
    P384StaticCerts ∧
    P384CurveAlgebraBridge ∧
    (∀ (st0 : MachineState 32) (ra sp pSec pPre pDer : BitVec 32) (secLen derLen : Nat)
        (secBs preBs derBs : Nat → UInt8) (wsSp : Nat → BitVec 32) (frame : Mem 32 → Prop),
      st0.pc = p384Pc64 PC_VERIFY_P384_PREHASH_DER →
      st0.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      st0.data.regs.get .sp = sp → sp.toNat % 4 = 0 → 2928 ≤ sp.toNat →
      st0.data.regs.get .a0 = pSec → st0.data.regs.get .a1 = BitVec.ofNat 32 secLen →
      st0.data.regs.get .a2 = pPre →
      st0.data.regs.get .a3 = pDer → st0.data.regs.get .a4 = BitVec.ofNat 32 derLen →
      pSec.toNat + secLen < 2 ^ 32 → pPre.toNat + 48 ≤ 2 ^ 32 →
      0 < pDer.toNat → pDer.toNat + derLen < 2 ^ 32 →
      (st0.data.dmem =⋆ stackSep sp 732 wsSp ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) →
      ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
        st1.pc = p384Pc64 ra ∧ st1.data.regs.get .ra = ra ∧
        (st1.data.regs.get .a0 = 0#32 ∨ st1.data.regs.get .a0 = 1#32) ∧
        (st1.data.regs.get .a0 = 0#32 ↔
          P384Fips1864Valid ((List.range secLen).map secBs)
            ((List.range 48).map preBs) ((List.range derLen).map derBs)) ∧
        P384AbiPreserved st0.data.regs st1.data.regs ∧
        st1.data.dmem =⋆ stackSep sp 732 wsSp' ⋆
          ((P384Region.byte pSec secLen secBs).asSep ⋆
          ((P384Region.byte pPre 48 preBs).asSep ⋆
          ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) ∧
    (∀ (st0 : MachineState 32) (ra sp pSec pPre pDer : BitVec 32) (secLen derLen : Nat)
        (secBs preBs derBs : Nat → UInt8) (wsSp : Nat → BitVec 32) (frame : Mem 32 → Prop),
      st0.pc = p384Pc64 PC_START →
      st0.data.regs.get .ra = ra → ra.toNat % 2 = 0 →
      st0.data.regs.get .sp = sp → sp.toNat % 4 = 0 → 2944 ≤ sp.toNat →
      st0.data.regs.get .a0 = pSec → st0.data.regs.get .a1 = BitVec.ofNat 32 secLen →
      st0.data.regs.get .a2 = pPre →
      st0.data.regs.get .a3 = pDer → st0.data.regs.get .a4 = BitVec.ofNat 32 derLen →
      pSec.toNat + secLen < 2 ^ 32 → pPre.toNat + 48 ≤ 2 ^ 32 →
      0 < pDer.toNat → pDer.toNat + derLen < 2 ^ 32 →
      (st0.data.dmem =⋆ stackSep sp 736 wsSp ⋆
        ((P384Region.byte pSec secLen secBs).asSep ⋆
        ((P384Region.byte pPre 48 preBs).asSep ⋆
        ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) →
      ∃ steps st1 wsSp', P384SafeSteps steps st0 st1 ∧
        st1.pc = p384Pc64 ra ∧ st1.data.regs.get .ra = ra ∧
        (st1.data.regs.get .a0 = 0#32 ∨ st1.data.regs.get .a0 = 1#32) ∧
        (st1.data.regs.get .a0 = 0#32 ↔
          P384Fips1864Valid ((List.range secLen).map secBs)
            ((List.range 48).map preBs) ((List.range derLen).map derBs)) ∧
        P384AbiPreserved st0.data.regs st1.data.regs ∧
        st1.data.dmem =⋆ stackSep sp 736 wsSp' ⋆
          ((P384Region.byte pSec secLen secBs).asSep ⋆
          ((P384Region.byte pPre 48 preBs).asSep ⋆
          ((P384Region.byte pDer derLen derBs).asSep ⋆ (P384RodataSep ⋆ frame))))) ∧
    (∃ (st0 st1 : MachineState 32) (steps : Nat),
      st0.pc = p384Pc64 PC_START ∧
      P384SafeSteps steps st0 st1 ∧
      st1.pc = p384Pc64 0x20008000#32 ∧
      (st1.data.regs.get .a0 = 0#32 ∨ st1.data.regs.get .a0 = 1#32) ∧
      (st1.data.regs.get .a0 = 0#32 ↔
        P384Fips1864Valid katPubkeyGUncomp katPrehash2G katDerSig2G) ∧
      P384AbiPreserved st0.data.regs st1.data.regs) :=
  ⟨p384_static_certs, p384_curve_algebra_bridge,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ => p384_verify_end_to_end,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ => p384_start_end_to_end,
   p384_nonvacuity_witness⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P384
