/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheck
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Examples.Crypto.Sha256.Cert
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.Native.Realize
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Examples.Crypto.Sha256.Cert
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainHints

/-!
# Closed AArch64 `byteSem` Realization & Instruction Census for SHA-256 (`Sha256Arm64Test`)

Zero `hbuild` hypotheses, `0` x86-64 imports, strictly `<= std3`:
1. `sha256Arm64Cert`: verified AArch64 compiler certificate for `sha256Unit.mod`.
2. `sha256Arm64Img`: kernel-validated `Nat`-literal image (`arm64_image_check`).
3. `sha256Arm64Real : Realization Arm64.Native.byteSem sha256Unit`: closed host-free AArch64
   byte-fetching realization checked for `abiClean` (`x18`/`d8–d15`/raw-data cleanliness) and
   `noLitAddrProg` (`0` literal pools).
4. Official NIST FIPS 180-4 digest theorems (`""`, `"abc"`, 2-block 448-bit) and operational
   reflection (`returns_pinned_of_byteSem`) under AArch64 `byteSem`, audited with `#assert_std3`.
5. AArch64 instruction census decoding `sha256Arm64Img.image.text` directly via `ArmXmlSpec` +
   `decodeToKraken`, verifying hardware `REV`, `EXTR`/`ROR` + shifted `EOR_s`, `0` literal pools,
   `0` undecoded words, and `0` variable-latency `UDIV`/`SDIV`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Sha256Arm64Test

open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Sha256
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.ImageCheck
open LeanQbe.T.Arm64.Native

/-! ## 1. Closed Host-Free AArch64 `Realization byteSem sha256Unit` -/

open scoped LeanQbe.T in
linked_seg_cert! sha256Arm64Cert
  armTarget armLayout armLegalTarget armLabelClean sha256FlatMod
  (hints := live) (chunkSize := 1) (staged := true) (compile := false)

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_image_check sha256Arm64Img := sha256Arm64Cert.code exports ["sha256_compress"]

theorem sha256_arm64_abiClean : abiClean sha256Arm64Cert.code = true := by
  t_kernel_rfl

theorem sha256_arm64_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + sha256Arm64Img.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf sha256Arm64Img.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog]
  t_kernel_rfl

private noncomputable def sha256Arm64RealRaw : Realization byteSem sha256Unit :=
  realizeLinked sha256Unit sha256Arm64Cert (by decide)
    sha256Arm64Img.image ["sha256_compress"]
    (ImageOk.of_checkValidNat (checkImageCore_validNat sha256Arm64Img.core))
    (imageHostOf sha256Arm64Img.core) sha256Arm64Img.hosts
    sha256_arm64_abiClean sha256_arm64_noLitAddr

theorem sha256Arm64Real_lift :
    ∀ {fn abi dom post}, fn ∈ (["sha256_compress"] : List Sym) →
      QbeCallSpec sha256Unit fn abi dom post →
      sha256Arm64Img.image.Spec byteSem dom fn abi post :=
  sha256Arm64RealRaw.lift

@[native_realization] def sha256Arm64Real : Realization byteSem sha256Unit :=
  Realization.mk sha256Arm64Img.image ["sha256_compress"] sha256Arm64Real_lift

theorem sha256_arm64_byteSem_spec :
    sha256Arm64Img.image.Spec byteSem sha256CompressDom "sha256_compress"
      sha256CompressAbi sha256CompressPost :=
  sha256Real_spec sha256Arm64Real List.mem_cons_self

theorem sha256_arm64_byteSem_consistent :
    ¬ QbeCallSpec sha256Unit "sha256_compress" sha256CompressAbi sha256CompressDom
        (fun _ _ => False) :=
  sha256Real_consistent sha256Arm64Real List.mem_cons_self

theorem sha256_arm64_byteSem_exists_returns (init : State) (blk : List UInt8)
    (hblk : blk.length = 64) :
    ∃ obs,
      sha256Arm64Img.image.Returns byteSem "sha256_compress" sha256CompressAbi
        #[init.toLEBytes, blk] obs ∧
      sha256CompressProc.Returns #[init.toLEBytes, blk] obs ∧
      obs.rc = 0#64 ∧
      obs.outs = #[(compressBytes init blk).toLEBytes] :=
  sha256Real_exists_returns sha256Arm64Real List.mem_cons_self init blk hblk

theorem sha256_arm64_nist_empty :
    ∃ obs,
      sha256Arm64Img.image.Returns byteSem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vecEmptyBlock0] obs ∧
      obs.rc = 0#64 ∧
      (State.ofLEBytes obs.outs[0]!).toBEBytes = vecEmptyExpected :=
  sha256Real_nist_empty sha256Arm64Real List.mem_cons_self

theorem sha256_arm64_nist_abc :
    ∃ obs,
      sha256Arm64Img.image.Returns byteSem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vecAbcBlock0] obs ∧
      obs.rc = 0#64 ∧
      (State.ofLEBytes obs.outs[0]!).toBEBytes = vecAbcExpected :=
  sha256Real_nist_abc sha256Arm64Real List.mem_cons_self

theorem sha256_arm64_nist_448 :
    ∃ obs0 obs1,
      sha256Arm64Img.image.Returns byteSem "sha256_compress" sha256CompressAbi
        #[H0.toLEBytes, vec448Block0] obs0 ∧
      sha256Arm64Img.image.Returns byteSem "sha256_compress" sha256CompressAbi
        #[obs0.outs[0]!, vec448Block1] obs1 ∧
      obs0.rc = 0#64 ∧ obs1.rc = 0#64 ∧
      (State.ofLEBytes obs1.outs[0]!).toBEBytes = vec448Expected :=
  sha256Real_nist_448 sha256Arm64Real List.mem_cons_self

theorem sha256_arm64_returns_pinned_of_byteSem (init : State) (blk : List UInt8)
    (hblk : blk.length = 64) (obs : NativeObs)
    (hret : sha256Arm64Img.image.Returns byteSem "sha256_compress" sha256CompressAbi
      #[init.toLEBytes, blk] obs) :
    sha256Arm64Img.image.Returns (pinnedSem (imageHostOf sha256Arm64Img.core))
      "sha256_compress" sha256CompressAbi #[init.toLEBytes, blk] obs :=
  returns_pinned_of_byteSem
    (spec_of_linkedCert sha256Unit sha256Arm64Cert (by decide)
      (ImageOk.of_checkValidNat (checkImageCore_validNat sha256Arm64Img.core))
      sha256Arm64Img.hosts List.mem_cons_self sha256Compress_callSpec)
    (sha256CompressDom_mk (State.toLEBytes_length init) hblk)
    sha256_arm64_noLitAddr hret

/-! ## 2. Strict `<= std3` Axiom Assertions -/

#assert_std3 sha256_arm64_abiClean
#assert_std3 sha256_arm64_noLitAddr
#assert_std3 sha256Arm64Real
#assert_std3 sha256_arm64_byteSem_spec
#assert_std3 sha256_arm64_byteSem_consistent
#assert_std3 sha256_arm64_byteSem_exists_returns
#assert_std3 sha256_arm64_nist_empty
#assert_std3 sha256_arm64_nist_abc
#assert_std3 sha256_arm64_nist_448
#assert_std3 sha256_arm64_returns_pinned_of_byteSem

/-- Exported `True` witness bundling all AArch64 `byteSem` theorems for `audit_axioms`. -/
public theorem sha256_arm64_std3_bundle : True := by
  have _ := sha256Arm64Real
  have _ := @sha256_arm64_byteSem_spec
  have _ := @sha256_arm64_byteSem_consistent
  have _ := @sha256_arm64_byteSem_exists_returns
  have _ := @sha256_arm64_nist_empty
  have _ := @sha256_arm64_nist_abc
  have _ := @sha256_arm64_nist_448
  have _ := @sha256_arm64_returns_pinned_of_byteSem
  exact True.intro

/-! ## 3. AArch64 Instruction Census (`REV`, `EXTR`/`EOR_s`, `0` Divisions, `0` Pools) -/

structure Arm64Census where
  totalInsns : Nat := 0
  textBytes  : Nat := 0
  poolWords  : Nat := 0
  undecoded  : Nat := 0
  rev        : Nat := 0
  extrRor    : Nat := 0
  eorShifted : Nat := 0
  eorPlain   : Nat := 0
  bitLogic   : Nat := 0
  addSub     : Nat := 0
  loads      : Nat := 0
  stores     : Nat := 0
  branches   : Nat := 0
  divs       : Nat := 0
  deriving Repr, DecidableEq

def arm64Census (lit : ImageLit) : Arm64Census :=
  let txt := lit.image.text
  (List.range (lit.codeEnd / 4)).foldl
      (init := { textBytes := txt.size, poolWords := lit.pool.length }) fun c idx =>
    let off := 4 * idx
    let word := AsmV2.readU32LE txt off
    match (decodeWord word).bind (decodeToKraken txt off) with
    | none => { c with undecoded := c.undecoded + 1 }
    | some ⟨_, op⟩ =>
      let c := { c with totalInsns := c.totalInsns + 1 }
      match op with
      | .REV .. | .REV16 .. => { c with rev := c.rev + 1 }
      | .EXTR .. | .RORV .. => { c with extrRor := c.extrRor + 1 }
      | .EOR_s _ _ sr =>
        if sr.amount == 0 then { c with eorPlain := c.eorPlain + 1 }
        else { c with eorShifted := c.eorShifted + 1 }
      | .EOR_i .. => { c with eorPlain := c.eorPlain + 1 }
      | .AND_s .. | .AND_i .. | .ANDS_s .. | .ANDS_i ..
      | .ORR_s .. | .ORR_i .. | .ORN_s .. =>
        { c with bitLogic := c.bitLogic + 1 }
      | .ADD_s .. | .ADD_e .. | .ADDS_s .. | .ADDS_e ..
      | .SUB_s .. | .SUB_e .. | .SUBS_s .. | .SUBS_e .. =>
        { c with addSub := c.addSub + 1 }
      | .LDR .. | .LDUR .. | .LDP .. | .LDRB .. | .LDRH .. | .LDRSW .. =>
        { c with loads := c.loads + 1 }
      | .STR .. | .STUR .. | .STP .. | .STRB .. | .STRH .. =>
        { c with stores := c.stores + 1 }
      | .B_cond .. | .CBZ .. | .CBNZ .. | .TBZ .. | .TBNZ ..
      | .B .. | .BL .. | .BR .. | .BLR .. =>
        { c with branches := c.branches + 1 }
      | .UDIV .. | .SDIV .. =>
        { c with divs := c.divs + 1 }
      | _ => c

def sha256Arm64Stats : Arm64Census :=
  arm64Census sha256Arm64Img

#guard sha256Arm64Stats.undecoded == 0
#guard sha256Arm64Stats.rev >= 1
#guard sha256Arm64Stats.divs == 0
#guard sha256Arm64Img.codeEnd == 4 * sha256Arm64Stats.totalInsns
#guard sha256Arm64Stats.extrRor + sha256Arm64Stats.eorShifted > 0

meta section

#eval show IO Unit from do
  let s := sha256Arm64Stats
  IO.println (s!"[Sha256Arm64Test] AArch64 byteSem OK: {s.totalInsns} insns ({s.textBytes} B), " ++
    s!"rev={s.rev}, extr/ror={s.extrRor}, eor_shift={s.eorShifted}, eor={s.eorPlain}, " ++
    s!"and/orr={s.bitLogic}, add/sub={s.addSub}, ldr/ldp={s.loads}, str/stp={s.stores}, " ++
    s!"branches={s.branches}, divs={s.divs}, poolWords={s.poolWords}, undecoded={s.undecoded}")

end

end LeanQbeTest.T.Sha256Arm64Test
