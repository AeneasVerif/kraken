/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Cec.Seq.AigToBvp1
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
public import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
public import LeanQbe.T.Examples.Native.BvWordsEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Baochip-1x BIO Tier-0 Silicon Miter Composition Core (`BioZeroGapCore`)

Pure-Lean `<= std3` (`0` `LeanQbeAttest`, `0` `MetaM`, `0` custom axioms, `0` netlist excerpts)
composition core instantiating `ZeroGapGeneric.ChipZeroGapSpec` for the fabricated `11,849`-FF
Baochip-1x BIO subsystem (`qBioBdmaSiliconWrap`):

1. **Hex Digest & `W2AG` `SizedBytes` Bridge:** `bioNetlistSha256Bytes` pinning
   `BioArtifacts.bioNetlistSha256`, plus `bioBdmaQuartzPkgSb_eq_of_fast` /
   `bioBdmaQuartzPkgSb_eq_of_fnLits`.
2. **Exact `1,039`-Bit `BioFunctionalPins` PI Theorem (`canonicalBioPiLit_ok`) & `1,297`-Bit
   Connected PO Theorem (`projBioOut_getLsbD_eq_srcBit`):** proves non-vacuity
   (`bioFunctionalPins_nonEmpty` via `QType.default`) and exact agreement of the `3` DFT/BIST
   functional zero ties (`test_se`, `cmatpg`, `cmbist`) and all `1,036` unconstrained PIs
   (including disconnected `sramtrm[2:0]`, which has `0` internal fanout in both RTL and silicon)
   plus all `1,297` modeled connected POs (`797` external + `500` blackbox-cut).
3. **Parameterized Composition Theorems (`bio_zero_gap_live`, `bio_zero_gap_live_of_mulCut`,
   `bio_zero_gap_live_with_aigCuts`, `<= std3`):** specialize `ZeroGapGeneric.chip_zero_gap_live`
   and `MulCutAigBridge.chip_zero_gap_live_with_aigCuts` to `bioZeroGapSpec` (note: these Tier-0
   theorems are parameterized over native checker postconditions and shard-equivalence hypotheses;
   concrete ground instantiation on `bio_netlist_redacted.v` lives in Tier-1 `BioLiveWholeBlock`).
4. **ARiSCA-to-`BVP1` Lane Soundness Bridge (`bvp1_unsat_of_ariscaSpec1_fast`, `<= std3`):**
   bridges `NativeAriscaCheck.ariscaProc` (`spec = 1`, `33×33→64` signed multipliers) directly into
   `LiveMulCutSbBundle.hArisca` (`∀ prog, BVProgInit.parse sb.toList = some prog → prog.Unsat`)
   for direct discharge of Shard 47 (`mul_rd_ff_256`) via `MulCutNative` v2 (`MCL1`).
5. **Compact `O(1)` `SizedBytes` Boundary-Slice Specializations (`bioMww*_of_slice`,
   `bioEmap*_of_slice`)** delegating to `ZeroGapSlice`.

## Explicit BIO Trusted Computing Base (TCB) & Scope

Every consumer of `BioZeroGapCert` should account for the following explicit TCB boundaries:
- **`VSP1` (`ByteSpanNetlistSat`) is a byte-span/ELAG consistency check, not a Verilog parser:**
  it checks contiguous byte-span partitioning of SHA-256-pinned `bio_netlist_redacted.v` and
  internal structural consistency of `(w, v)` against `ELAG` (it does not parse Verilog syntax,
  require every statement to have a `VSP1` record, or semantically bind `instIdx` to `v.spans`;
  see `VerilogSpanNative.Spec`). The Lean netlist elaborator (`Parser`, `Hier`, `ClockTrace`,
  `Elab`, `BioElab`, `emitElabAigWitness`) and `BioCells` therefore remain in the front-end TCB
  (cross-checked end-to-end against `qBioBdmaSiliconWrap` via CEC and ARiSCA).
- **`D-MB-CDN` async-reset modeling (`3,348` FFs):** multi-bit `MB2`/`MB4` composite wrappers
  (`3,348` of `3,845` async FFs: `3,713` async-clear + `132` async-preset) follow the documented
  async-override model in `BioCells`.
- **Undriven outputs & CTS clock aliasing:** `BioElab.tieUndrivenBioModOutputs` ties `55`
  synthesis-undriven top-level output bits (`32` `bio_gpio_*__pu` omitted from `BioBdmaOut`; `23`
  `axim`/`ahbm` bits modeled as `0`), and `BioElab` aliases post-CTS `clock_opt_cts_*` branches to
  their root clocks.
- **Additional non-Quartz harness/elaboration zero ties (`385` bits):** beyond the `3`
  `BioFunctionalPins` bits (`test_se`, `cmatpg`, `cmbist`), `385` non-Quartz DFT/BIST inputs
  (`ScanCompression_mode_in`, `Internal_scan_in`, `77` `test_si*`, `306` `rbif_bioram1kx32_*`
  BIST pins) are held `0` by the elaboration harness and `encodePhysPiOfEmap` (`0xFFFFFFFF ↦ 0`).
- **Explicit blackbox cuts (`202` unprojected netlist POs):** `1 × CM7AAB_DW_640` (`peri_axi2ahb`)
  peripheral bridge (`144` dynamic cut POs inside `BioBdmaOut`, `135` constant tie-off cut POs
  checked separately outside `BioZeroGapCert`, `31` allowlisted clock/scan/CTS cut inputs),
  `4 × bioram1kx32` (`1024 × 32`) behavioral RAM models (`4` `.clk` pins modeled by clock ticks),
  and `32` undriven `bio_gpio_*__pu` bits (`1,499 - 1,297 = 202`).
- **Functional-mode scope vs ATPG/DFT proofs:** `BioFunctionalPins` constrains `cmatpg = 0` for
  normal functional traces (distinct from `BioBdmaQuirkProps`'s `cmatpg = 1` ATPG/DFT theorems).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore

open LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigToBvp1
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
open LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Native.BvWordsEncode
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdma
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards

/-! ## 1. Hex Digest Pinning & `BioWholeBlockShards` `SizedBytes` Bridges (`<= std3`) -/

public section

/-- Decode one ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`) into `0..15`. -/
@[expose] def bioHexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Structurally recursive hex-character-pair decoder into bytes (`<= std3`, zero `WF`). -/
@[expose] def bioHexCharsToBytesAux : Option Char → List Char → List UInt8
  | _, [] => []
  | none, c :: rest => bioHexCharsToBytesAux (some c) rest
  | some hi, lo :: rest =>
      UInt8.ofNat (bioHexNibble hi * 16 + bioHexNibble lo) :: bioHexCharsToBytesAux none rest

/-- Convert a 64-character SHA-256 hex digest string into its 32-byte `List UInt8`. -/
@[expose] def bioHexToBytes32 (hex : String) : List UInt8 :=
  bioHexCharsToBytesAux none hex.toList

/-- Cryptographically pinned 32-byte SHA-256 digest of `bio_netlist_redacted.v`. -/
@[expose] def bioNetlistSha256Bytes : List UInt8 :=
  bioHexToBytes32 bioNetlistSha256

theorem bioNetlistSha256Bytes_length : bioNetlistSha256Bytes.length = 32 := by decide

theorem bioBdmaQuartzPkgSb_eq_of_fast (pkgSb : SizedBytes)
    (hLen : Nat.blt (8 * pkgSb.len) 4294967296 = true)
    (hEq : encodeModWordPkgSizedFast bioBdmaModWordPkg = pkgSb) :
    pkgSb = bioBdmaQuartzPkgSb :=
  modWordPkgSb_eq_of_fast bioBdmaModWordPkg pkgSb hLen hEq

theorem bioBdmaQuartzPkgSb_eq_of_fnLits (pkgSb : SizedBytes) (fnLits : List SizedBytes)
    (hLen : Nat.blt (8 * pkgSb.len) 4294967296 = true)
    (hMap : bioBdmaModWordPkg.fns.toList.map encodeModWordFnSizedFast = fnLits)
    (hConcat : sbConcatFast (encodeModWordPkgHdrSized bioBdmaModWordPkg.fns.size)
      (sbConcatListFast fnLits) = pkgSb) :
    pkgSb = bioBdmaQuartzPkgSb :=
  modWordPkgSb_eq_of_fnLits bioBdmaModWordPkg pkgSb fnLits hLen hMap hConcat

/-! ## 2. Exact `BioFunctionalPins` PI Map & `projBioOut` PO Map (`<= std3`) -/

/-- Functional-mode physical pin precondition for `qBioBdmaSiliconWrap` (`1,039`-bit
`BioBdmaSiliconWrapIn`): DFT scan enable (`test_se = 0`), ATPG mode (`cmatpg = 0`), and RAM BIST
mode (`cmbist = 0`). The disconnected `sramtrm[2:0]` port (`0` internal connections in both RTL
and fabricated silicon) is intentionally left unconstrained so arbitrary SoC trim values satisfy
`BioFunctionalPins`. -/
@[expose] def BioFunctionalPins (wInp : BioBdmaSiliconWrapIn.qtype.interp) : Prop :=
  let (test_se, (_, (_, cmatpg, cmbist, _, _), ()), ()) := wInp
  test_se = 0#1 ∧ cmatpg = 0#1 ∧ cmbist = 0#1

/-- Non-vacuity witness for `BioFunctionalPins`: `QType.default` (all zeros) satisfies every
functional-mode pin tie (`<= std3`). -/
theorem bioFunctionalPins_nonEmpty :
    ∃ inp : BioBdmaSiliconWrapIn.qtype.interp, BioFunctionalPins inp :=
  ⟨BioBdmaSiliconWrapIn.qtype.default, rfl, rfl, rfl⟩

/-- Canonical `MWW1` root PI literal for bit `k < 1039` of `BioBdmaSiliconWrapIn`:
constant `0` for the `3` DFT/BIST functional-mode zero-tie bits (`cmbist` at `1031`, `cmatpg` at
`1032`, `test_se` at `1038`) and identity literal `UInt32.ofNat (2 * (k + 1))` for all other
`1,036` bits (`4` clock ticks + `1,029` functional/cut PIs + `3` disconnected `sramtrm` bits). -/
@[expose] def canonicalBioPiLit (k : Nat) : UInt32 :=
  if k == 1031 || k == 1032 || k == 1038 then 0
  else UInt32.ofNat (2 * (k + 1))

private theorem bv_append_getLsbD_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) {k : Nat}
    (hk : k < n) : (hi ++ lo).getLsbD k = lo.getLsbD k := by
  simp only [BitVec.getLsbD_append, hk, ↓reduceIte]

private theorem bv_append_getLsbD_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) {k : Nat}
    (hk : n ≤ k) : (hi ++ lo).getLsbD k = hi.getLsbD (k - n) := by
  simp only [BitVec.getLsbD_append, show ¬ k < n by omega, ↓reduceIte]

private theorem bv_append_zero_getLsbD {m : Nat} (a : BitVec m) (k : Nat) :
    (a ++ 0#0).getLsbD k = a.getLsbD k := by
  simp only [BitVec.getLsbD_append, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]

private theorem evalPiLit_zero {nIn : Nat} (bv : BitVec nIn) : evalPiLit bv 0 = false := by
  unfold evalPiLit; rfl

private theorem evalPiLit_ofNat_2mul {nIn : Nat} (bv : BitVec nIn) {tgt : Nat}
    (h32 : 2 * (tgt + 1) < 2 ^ 32) :
    evalPiLit bv (UInt32.ofNat (2 * (tgt + 1))) = bv.getLsbD tgt := by
  unfold evalPiLit
  have hN : (UInt32.ofNat (2 * (tgt + 1))).toNat = 2 * (tgt + 1) := by
    change (BitVec.ofNat 32 (2 * (tgt + 1))).toNat = _; rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h32
  have hDiv : (UInt32.ofNat (2 * (tgt + 1)) >>> 1).toNat = tgt + 1 := by
    rw [UInt32.toNat_shiftRight, hN, show (1 : UInt32).toNat % 32 = 1 from rfl,
      Nat.shiftRight_eq_div_pow]; omega
  have hAnd : (UInt32.ofNat (2 * (tgt + 1)) &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt32.ofNat (2 * (tgt + 1)) &&& 1).toNat = 0
    rw [UInt32.toNat_and, hN, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  rw [hDiv, hAnd]
  simp

private def bioFuncTailFs : QStruct :=
  match BioBdmaFuncIn.qtype with
  | .struct _ (_ :: _ :: _ :: _ :: rest) => rest
  | _ => []

private theorem bioFuncTailFs_size : QType.sizeStruct bioFuncTailFs = 1028 := by decide

private theorem bioFunctionalPins_zeroBits (wInp : BioBdmaSiliconWrapIn.qtype.interp)
    (hPins : BioFunctionalPins wInp) :
    let bv := BioBdmaSiliconWrapIn.qtype.pack wInp
    bv.getLsbD 1031 = false ∧ bv.getLsbD 1032 = false ∧ bv.getLsbD 1038 = false := by
  rcases wInp with ⟨test_se, ⟨ticks, ⟨reset_n, cmatpg, cmbist, sramtrm, rest⟩, ⟨⟩⟩, ⟨⟩⟩
  rcases hPins with ⟨hSe, hAtpg, hBist⟩
  subst hSe; subst hAtpg; subst hBist
  let ticksPack : BitVec BioClockTicks.qtype.size := BioClockTicks.qtype.pack ticks
  let restPack : BitVec (QType.sizeStruct bioFuncTailFs) := QType.packStruct bioFuncTailFs rest
  have hTW : QType.sizeStruct bioFuncTailFs = 1028 := bioFuncTailFs_size
  have hTicksSz : BioClockTicks.qtype.size = 4 := by decide
  change
    let bv :=
      (0#1 : BitVec 1) ++ ((ticksPack ++
        ((reset_n ++ ((0#1 : BitVec 1) ++ ((0#1 : BitVec 1) ++
          (sramtrm ++ restPack)))) ++ 0#0)) ++ 0#0)
    bv.getLsbD 1031 = false ∧ bv.getLsbD 1032 = false ∧ bv.getLsbD 1038 = false
  dsimp only
  have h1038 :
      ((0#1 : BitVec 1) ++ ((ticksPack ++
        ((reset_n ++ ((0#1 : BitVec 1) ++ ((0#1 : BitVec 1) ++
          (sramtrm ++ restPack)))) ++ 0#0)) ++ 0#0)).getLsbD 1038 = false := by
    rw [bv_append_getLsbD_hi _ _ (by omega)]
    have h0 :
        1038 - (BioClockTicks.qtype.size +
          (1 + (1 + (1 + (3 + QType.sizeStruct bioFuncTailFs))) + 0) + 0) = 0 := by omega
    rw [h0]; rfl
  have hLo : ∀ k < 1033,
      ((0#1 : BitVec 1) ++ ((ticksPack ++
        ((reset_n ++ ((0#1 : BitVec 1) ++ ((0#1 : BitVec 1) ++
          (sramtrm ++ restPack)))) ++ 0#0)) ++ 0#0)).getLsbD k =
      ((0#1 : BitVec 1) ++ ((0#1 : BitVec 1) ++ (sramtrm ++ restPack))).getLsbD k := by
    intro k hk
    rw [bv_append_getLsbD_lo _ _ (by omega), bv_append_zero_getLsbD,
      bv_append_getLsbD_lo _ _ (by omega), bv_append_zero_getLsbD,
      bv_append_getLsbD_lo _ _ (by omega)]
  refine ⟨?_, ?_, h1038⟩
  · rw [hLo 1031 (by omega), bv_append_getLsbD_lo _ _ (by omega),
      bv_append_getLsbD_hi _ _ (by omega)]
    rw [show 1031 - (3 + QType.sizeStruct bioFuncTailFs) = 0 by omega]; rfl
  · rw [hLo 1032 (by omega), bv_append_getLsbD_hi _ _ (by omega)]
    rw [show 1032 - (1 + (3 + QType.sizeStruct bioFuncTailFs)) = 0 by omega]; rfl

/-- Exact `1,039`-bit PI-literal agreement theorem for `BioBdmaSiliconWrapIn` under
`BioFunctionalPins` (`<= std3`). -/
theorem canonicalBioPiLit_ok (k : Nat) (hk : k < BioBdmaSiliconWrapIn.qtype.size) :
    (canonicalBioPiLit k >>> 1).toNat ≤ BioBdmaSiliconWrapIn.qtype.size ∧
    ∀ wInp : BioBdmaSiliconWrapIn.qtype.interp, BioFunctionalPins wInp →
      evalPiLit (BioBdmaSiliconWrapIn.qtype.pack wInp) (canonicalBioPiLit k) =
        (BioBdmaSiliconWrapIn.qtype.pack wInp).getLsbD k := by
  have hSz : BioBdmaSiliconWrapIn.qtype.size = 1039 := by decide
  by_cases hZ : k = 1031 ∨ k = 1032 ∨ k = 1038
  · have hLit : canonicalBioPiLit k = 0 := by
      unfold canonicalBioPiLit
      rcases hZ with rfl | rfl | rfl <;> rfl
    rw [hLit]
    refine ⟨by decide, fun wInp hPins => ?_⟩
    rw [evalPiLit_zero]
    have hBits := bioFunctionalPins_zeroBits wInp hPins
    rcases hZ with rfl | rfl | rfl
    · exact hBits.1.symm
    · exact hBits.2.1.symm
    · exact hBits.2.2.symm
  · simp only [not_or] at hZ
    have hCond : (k == 1031 || k == 1032 || k == 1038) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨hZ.1, hZ.2.1⟩, hZ.2.2⟩
    have hLit : canonicalBioPiLit k = UInt32.ofNat (2 * (k + 1)) := by
      unfold canonicalBioPiLit; rw [hCond]; rfl
    rw [hLit]
    have h32 : 2 * (k + 1) < 2 ^ 32 := by omega
    have hN : (UInt32.ofNat (2 * (k + 1))).toNat = 2 * (k + 1) := by
      change (BitVec.ofNat 32 (2 * (k + 1))).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h32
    have hDiv : (UInt32.ofNat (2 * (k + 1)) >>> 1).toNat = k + 1 := by
      rw [UInt32.toNat_shiftRight, hN, show (1 : UInt32).toNat % 32 = 1 from rfl,
        Nat.shiftRight_eq_div_pow]; omega
    refine ⟨by omega, fun wInp _ => evalPiLit_ofNat_2mul _ h32⟩

/-- Connected-output projection for `BioBdmaOut` (`1,297` bits = `797` external + `500` cut):
every single bit of `BioBdmaOut` maps 1-to-1 to an elaborated silicon PO in order `0 .. 1296`. -/
@[expose] def projBioOut (out : BioBdmaOut.qtype.interp) : BitVec 1297 :=
  BioBdmaOut.qtype.pack out

/-- Canonical source-bit index map for `BioBdmaOut` (`id` on `0 .. 1296`). -/
@[expose] def bioOutSrcBit (j : Nat) : Nat := j

/-- Bit-exact output-projection agreement (`<= std3`, holds by `rfl`). -/
theorem projBioOut_getLsbD_eq_srcBit (out : BioBdmaOut.qtype.interp) (j : Fin 1297) :
    (BioBdmaOut.qtype.pack out).getLsbD (bioOutSrcBit j.val) =
      (projBioOut out).getLsbD j.val :=
  rfl

/-! ## 3. BIO `ChipZeroGapSpec` & Parameterized Composition Theorems (`<= std3`) -/

/-- Baochip-1x BIO (`bio_bdma`, `11,849` FFs, `1,039` PIs, `1,297` connected POs) instantiation
of the generic Tier-0 `ChipZeroGapSpec` record (`<= std3`). -/
@[expose] def bioZeroGapSpec : ChipZeroGapSpec where
  In            := BioBdmaSiliconWrapIn.qtype
  State         := BioBdmaState.qtype
  Out           := BioBdmaOut.qtype
  nConnPo       := 1297
  mod           := qBioBdmaSiliconWrap
  hModWf        := qBioBdmaSiliconWrap_wf
  pkg           := bioBdmaModWordPkg
  callees       := bioBdmaSiliconWrapCallees
  hPkgRoot      := bioBdmaModWordPkg_root
  hCallees      := bioBdmaModWordPkg_calleesOk
  pkgSb         := bioBdmaQuartzPkgSb
  hPkgParse     := bioBdmaQuartzPkgSb_parse
  pinPred       := BioFunctionalPins
  hPinNonEmpty  := bioFunctionalPins_nonEmpty
  projOut       := projBioOut
  piLitFn       := canonicalBioPiLit
  hPiLitOk      := canonicalBioPiLit_ok
  poSrcBit      := bioOutSrcBit
  hPoSrcOk      := projBioOut_getLsbD_eq_srcBit
  h32           := by decide
  netlistSha256 := bioNetlistSha256Bytes

/-- **Baochip-1x BIO Silicon Certificate (`BioZeroGapCert`):**
conjunction of `Nonempty (BijectiveRMap 11849 rmap)`, non-vacuous `∃ inp, BioFunctionalPins inp`,
`QSeqSiliconStepEquiv` for `qBioBdmaSiliconWrap` on `siliconStepOfElabWire`, SHA-256 pinning of
`nlBs` to `bioNetlistSha256`, and syntactic byte-span `ByteSpanNetlistSat` on `nlBs` (subject to
the BIO TCB scope documented in the module header). -/
abbrev BioZeroGapCert
    (nlBs vspWitBs : List UInt8)
    (w : ElabAigWire) (poMap : Array Nat) (hFlopSz : w.nFlop = BioBdmaState.qtype.size)
    (encodePhysPi : BioBdmaSiliconWrapIn.qtype.interp → Bits w.nPi)
    (rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size)
    (invBit : Fin BioBdmaState.qtype.size → Bool) : Prop :=
  ChipZeroGapCert bioZeroGapSpec nlBs vspWitBs w poMap hFlopSz encodePhysPi rmap invBit

/-- **Parameterized Multi-Cut BIO Composition Theorem (`bio_zero_gap_live`, `<= std3`):**
Specializes `ZeroGapGeneric.chip_zero_gap_live` to `bioZeroGapSpec`, composing kernel
`BijectiveRMap 11849`, native checker postconditions, plain-shard equivalences (`hPlainEquiv`),
and `0..N` `LiveMulCutSbBundle` multiplier cuts (`cutBundles`) into `BioZeroGapCert`. -/
theorem bio_zero_gap_live
    (covCap : Nat)
    (rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size)
    (invBit : Fin BioBdmaState.qtype.size → Bool)
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb : SizedBytes)
    (hPkgEq : pkgSb = bioBdmaQuartzPkgSb)
    (origHdr20Sb origBodySb : SizedBytes)
    (origOutCount totalEnt : Nat)
    (plainSbShards : List (SizedBytes × SizedBytes × SizedBytes))
    (cutBundles : List LiveMulCutSbBundle)
    (oW oE oM oV oCov : NativeOutputs)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOutValid : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)), t.2.2.Valid)
    (hAlign : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)), t.2.2.toList.length % 4 = 0)
    (hOrigIdxLen : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)), ∀ subProb,
      parseCecProb t.1.toList = some subProb → t.2.1.toList.length = 4 * subProb.orig.nodes.size)
    (hTrimPosts : ∀ t ∈ (plainSbShards ++ cutBundles.map (·.shard)),
      ∃ obs : NativeObs,
        trimWitnessPost #[origSb.toList, t.1.toList, t.2.1.toList ++ t.2.2.toList] obs ∧
        obs.rc = 1#64)
    (hEntEq :
      (sbConcatList ((plainSbShards ++ cutBundles.map (·.shard)).map (·.2.2))).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList ((plainSbShards ++ cutBundles.map (·.shard)).map (·.2.2))) = coverSb)
    (hCoverPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 oCov))
    (hPlainEquiv : ∀ t ∈ plainSbShards, ∀ subProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = 1297 ∧
      (rdU32At wordWitSb.toList 28).toNat = BioBdmaState.qtype.size ∧
      (rdU32At wordWitSb.toList 32).toNat = BioBdmaState.qtype.size ∧
      (rdU32At wordWitSb.toList 36).toNat = BioBdmaOut.qtype.size)
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oV))
    (hBioSha : sha256Digest nlSb.toList = bioNetlistSha256Bytes)
    (hEmapDims : rdWord emapSb.toList 3 = BioBdmaState.qtype.size ∧ rdWord emapSb.toList 4 = 1297)
    (hOrigA : BioBdmaSiliconWrapIn.qtype.size + BioBdmaState.qtype.size ≤
      (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < BioBdmaSiliconWrapIn.qtype.size,
      mwwRootInLit wordWitSb.toList k = canonicalBioPiLit k)
    (hMwwInSt : ∀ g < BioBdmaState.qtype.size,
      mwwRootInLit wordWitSb.toList (BioBdmaSiliconWrapIn.qtype.size + g) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ BioBdmaSiliconWrapIn.qtype.size)
    (hEmapFlop : ∀ u : Fin BioBdmaState.qtype.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + (rmap u).val)) ^^^
          (if invBit u then 1 else 0))
    (hRmapAgree : ∀ u : Fin BioBdmaState.qtype.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u)
    (hPoIdxEq : ∀ j : Fin 1297, mwwPoIdxAt wordWitSb.toList j.val = bioOutSrcBit j.val) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = BioBdmaState.qtype.size),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      BioZeroGapCert nlSb.toList vspSb.toList w emap.poMap hFlopSz
        (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit :=
  chip_zero_gap_live bioZeroGapSpec covCap rmap invBit hBij
    nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb hPkgEq
    origHdr20Sb origBodySb origOutCount totalEnt plainSbShards cutBundles
    oW oE oM oV oCov hOrigHdrV hOrigBodyV hOrigSplit hOrigHdrLen hOrigOutEq
    hOutValid hAlign hOrigIdxLen hTrimPosts hEntEq hCovSplit hCoverPost hPlainEquiv
    hModWordPost hWordHdr hElabPost hEmapPost hVspPost hBioSha
    hEmapDims hOrigA hMwwInPi hMwwInSt hEmapPiBnd hEmapFlop hRmapAgree hPoIdxEq

/-- **Named-Cut Variant (`bio_zero_gap_live_of_mulCut`, `<= std3`):**
Separates `nonMulSbShards` (`hNonMulEquiv`) from a single named multiplier-cut shard
`mulCutSbShard` (`hMulCutEquiv`), delegating to `bio_zero_gap_live` with `cutBundles := []`. -/
theorem bio_zero_gap_live_of_mulCut
    (covCap : Nat)
    (rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size)
    (invBit : Fin BioBdmaState.qtype.size → Bool)
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb : SizedBytes)
    (hPkgEq : pkgSb = bioBdmaQuartzPkgSb)
    (origHdr20Sb origBodySb : SizedBytes)
    (origOutCount totalEnt : Nat)
    (nonMulSbShards : List (SizedBytes × SizedBytes × SizedBytes))
    (mulCutSbShard : SizedBytes × SizedBytes × SizedBytes)
    (oW oE oM oV oCov : NativeOutputs)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOutValid : ∀ t ∈ (nonMulSbShards ++ [mulCutSbShard]), t.2.2.Valid)
    (hAlign : ∀ t ∈ (nonMulSbShards ++ [mulCutSbShard]), t.2.2.toList.length % 4 = 0)
    (hOrigIdxLen : ∀ t ∈ (nonMulSbShards ++ [mulCutSbShard]), ∀ subProb,
      parseCecProb t.1.toList = some subProb → t.2.1.toList.length = 4 * subProb.orig.nodes.size)
    (hTrimPosts : ∀ t ∈ (nonMulSbShards ++ [mulCutSbShard]),
      ∃ obs : NativeObs,
        trimWitnessPost #[origSb.toList, t.1.toList, t.2.1.toList ++ t.2.2.toList] obs ∧
        obs.rc = 1#64)
    (hEntEq :
      (sbConcatList ((nonMulSbShards ++ [mulCutSbShard]).map (·.2.2))).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList ((nonMulSbShards ++ [mulCutSbShard]).map (·.2.2))) = coverSb)
    (hCoverPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 oCov))
    (hNonMulEquiv : ∀ t ∈ nonMulSbShards, ∀ subProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = 1297 ∧
      (rdU32At wordWitSb.toList 28).toNat = BioBdmaState.qtype.size ∧
      (rdU32At wordWitSb.toList 32).toNat = BioBdmaState.qtype.size ∧
      (rdU32At wordWitSb.toList 36).toNat = BioBdmaOut.qtype.size)
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oV))
    (hBioSha : sha256Digest nlSb.toList = bioNetlistSha256Bytes)
    (hEmapDims : rdWord emapSb.toList 3 = BioBdmaState.qtype.size ∧ rdWord emapSb.toList 4 = 1297)
    (hOrigA : BioBdmaSiliconWrapIn.qtype.size + BioBdmaState.qtype.size ≤
      (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < BioBdmaSiliconWrapIn.qtype.size,
      mwwRootInLit wordWitSb.toList k = canonicalBioPiLit k)
    (hMwwInSt : ∀ g < BioBdmaState.qtype.size,
      mwwRootInLit wordWitSb.toList (BioBdmaSiliconWrapIn.qtype.size + g) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ BioBdmaSiliconWrapIn.qtype.size)
    (hEmapFlop : ∀ u : Fin BioBdmaState.qtype.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + (rmap u).val)) ^^^
          (if invBit u then 1 else 0))
    (hRmapAgree : ∀ u : Fin BioBdmaState.qtype.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u)
    (hPoIdxEq : ∀ j : Fin 1297, mwwPoIdxAt wordWitSb.toList j.val = bioOutSrcBit j.val)
    (hMulCutEquiv : ∀ subProb : CecProb,
      parseCecProb mulCutSbShard.1.toList = some subProb → MiterEquiv subProb.toMiter) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = BioBdmaState.qtype.size),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      BioZeroGapCert nlSb.toList vspSb.toList w emap.poMap hFlopSz
        (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit := by
  have hAllEquiv : ∀ t ∈ (nonMulSbShards ++ [mulCutSbShard]), ∀ subProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter := by
    intro t ht subProb hParse
    rcases List.mem_append.mp ht with hNM | hM
    · exact hNonMulEquiv t hNM subProb hParse
    · rcases List.mem_singleton.mp hM with rfl
      exact hMulCutEquiv subProb hParse
  exact bio_zero_gap_live covCap rmap invBit hBij
    nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb hPkgEq
    origHdr20Sb origBodySb origOutCount totalEnt
    (nonMulSbShards ++ [mulCutSbShard]) []
    oW oE oM oV oCov hOrigHdrV hOrigBodyV hOrigSplit hOrigHdrLen hOrigOutEq
    (by simpa [List.append_nil] using hOutValid)
    (by simpa [List.append_nil] using hAlign)
    (by simpa [List.append_nil] using hOrigIdxLen)
    (by simpa [List.append_nil] using hTrimPosts)
    (by simpa [List.append_nil] using hEntEq)
    (by simpa [List.append_nil] using hCovSplit)
    hCoverPost hAllEquiv
    hModWordPost hWordHdr hElabPost hEmapPost hVspPost hBioSha
    hEmapDims hOrigA hMwwInPi hMwwInSt hEmapPiBnd hEmapFlop hRmapAgree hPoIdxEq

/-- **Parameterized ARiSCA AIG-Cut BIO Composition Theorem (`bio_zero_gap_live_with_aigCuts`,
`<= std3`):**
Specializes `MulCutAigBridge.chip_zero_gap_live_with_aigCuts` to `bioZeroGapSpec`, accepting
`0..N` `LiveAigCutSbBundle` and `0..M` `LiveMulCutSbBundle` multiplier-cut bundles alongside
plain-shard equivalences (`hPlainEquiv`) to produce `BioZeroGapCert`. -/
theorem bio_zero_gap_live_with_aigCuts
    (covCap : Nat)
    (rmap : Fin BioBdmaState.qtype.size → Fin BioBdmaState.qtype.size)
    (invBit : Fin BioBdmaState.qtype.size → Bool)
    (hBij : BijectiveRMap BioBdmaState.qtype.size rmap)
    (nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb : SizedBytes)
    (hPkgEq : pkgSb = bioBdmaQuartzPkgSb)
    (origHdr20Sb origBodySb : SizedBytes)
    (origOutCount totalEnt : Nat)
    (plainSbShards : List (SizedBytes × SizedBytes × SizedBytes))
    (aigCutBundles : List LiveAigCutSbBundle)
    (bvpCutBundles : List LiveMulCutSbBundle)
    (oW oE oM oV oCov : NativeOutputs)
    (hOrigHdrV : origHdr20Sb.Valid) (hOrigBodyV : origBodySb.Valid)
    (hOrigSplit : sbConcat origHdr20Sb origBodySb = origSb)
    (hOrigHdrLen : 20 ≤ origHdr20Sb.len)
    (hOrigOutEq : (rdU32At origHdr20Sb.toList 16).toNat = origOutCount)
    (hOutValid : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)), t.2.2.Valid)
    (hAlign : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)), t.2.2.toList.length % 4 = 0)
    (hOrigIdxLen : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)), ∀ subProb,
      parseCecProb t.1.toList = some subProb → t.2.1.toList.length = 4 * subProb.orig.nodes.size)
    (hTrimPosts : ∀ t ∈ ((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
      bvpCutBundles.map (·.shard)),
      ∃ obs : NativeObs,
        trimWitnessPost #[origSb.toList, t.1.toList, t.2.1.toList ++ t.2.2.toList] obs ∧
        obs.rc = 1#64)
    (hEntEq :
      (sbConcatList (((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
        bvpCutBundles.map (·.shard)).map (·.2.2))).len / 4 = totalEnt)
    (hCovSplit : sbConcat (SizedBytes.ofList (encodeCoverHdr origOutCount totalEnt))
      (sbConcatList (((plainSbShards ++ aigCutBundles.map (·.shardSb)) ++
        bvpCutBundles.map (·.shard)).map (·.2.2))) = coverSb)
    (hCoverPost : NativeProc.post (maskCoverProc covCap) (sizedInputs #[coverSb])
      (NativeObs.mk 1#64 oCov))
    (hPlainEquiv : ∀ t ∈ plainSbShards, ∀ subProb,
      parseCecProb t.1.toList = some subProb → MiterEquiv subProb.toMiter)
    (hModWordPost : NativeProc.post modWordToMiterCheckProc
      (sizedInputs #[pkgSb, origSb, wordWitSb]) (NativeObs.mk 1#64 oW))
    (hWordHdr : (rdU32At wordWitSb.toList 24).toNat = 1297 ∧
      (rdU32At wordWitSb.toList 28).toNat = BioBdmaState.qtype.size ∧
      (rdU32At wordWitSb.toList 32).toNat = BioBdmaState.qtype.size ∧
      (rdU32At wordWitSb.toList 36).toNat = BioBdmaOut.qtype.size)
    (hElabPost : NativeProc.post elabAigCheckProc (sizedInputs #[elabSb]) (NativeObs.mk 1#64 oE))
    (hEmapPost : NativeProc.post elabToMiterCheckProc (sizedInputs #[elabSb, origSb, emapSb])
      (NativeObs.mk 1#64 oM))
    (hVspPost : NativeProc.post verilogSpanCheckProc (sizedInputs #[nlSb, elabSb, vspSb])
      (NativeObs.mk 1#64 oV))
    (hBioSha : sha256Digest nlSb.toList = bioNetlistSha256Bytes)
    (hEmapDims : rdWord emapSb.toList 3 = BioBdmaState.qtype.size ∧ rdWord emapSb.toList 4 = 1297)
    (hOrigA : BioBdmaSiliconWrapIn.qtype.size + BioBdmaState.qtype.size ≤
      (rdU32At origSb.toList 8).toNat)
    (hMwwInPi : ∀ k < BioBdmaSiliconWrapIn.qtype.size,
      mwwRootInLit wordWitSb.toList k = canonicalBioPiLit k)
    (hMwwInSt : ∀ g < BioBdmaState.qtype.size,
      mwwRootInLit wordWitSb.toList (BioBdmaSiliconWrapIn.qtype.size + g) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + g)))
    (hEmapPiBnd : ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ BioBdmaSiliconWrapIn.qtype.size)
    (hEmapFlop : ∀ u : Fin BioBdmaState.qtype.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + (rmap u).val)) ^^^
          (if invBit u then 1 else 0))
    (hRmapAgree : ∀ u : Fin BioBdmaState.qtype.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (rmap u).val ∧ ((rw &&& 1) != 0) = invBit u)
    (hPoIdxEq : ∀ j : Fin 1297, mwwPoIdxAt wordWitSb.toList j.val = bioOutSrcBit j.val) :
    ∃ (w : ElabAigWire) (emap : ElabToMiterMap) (hFlopSz : w.nFlop = BioBdmaState.qtype.size),
      parseElabAigWire elabSb.toList = some w ∧
      parseElabToMiterMap emapSb.toList = some emap ∧
      BioZeroGapCert nlSb.toList vspSb.toList w emap.poMap hFlopSz
        (encodePhysPiOfEmap emap.piMap w.nPi) rmap invBit :=
  chip_zero_gap_live_with_aigCuts bioZeroGapSpec covCap rmap invBit hBij
    nlSb elabSb pkgSb origSb emapSb vspSb wordWitSb coverSb hPkgEq
    origHdr20Sb origBodySb origOutCount totalEnt plainSbShards aigCutBundles bvpCutBundles
    oW oE oM oV oCov hOrigHdrV hOrigBodyV hOrigSplit hOrigHdrLen hOrigOutEq
    hOutValid hAlign hOrigIdxLen hTrimPosts hEntEq hCovSplit hCoverPost hPlainEquiv
    hModWordPost hWordHdr hElabPost hEmapPost hVspPost hBioSha
    hEmapDims hOrigA hMwwInPi hMwwInSt hEmapPiBnd hEmapFlop hRmapAgree hPoIdxEq

/-! ## 4. Kernel-Fast Combinational `AigerSeq.Wf` & ARiSCA-to-`BVP1` Lane Bridge (`<= std3`) -/

/-- Linear kernel-fast checker for topological sorted AND gates of a combinational `AigerSeq`. -/
@[expose] def checkAndsWfGo : Nat → List (UInt32 × UInt32) → Bool
  | _, [] => true
  | bound, (a, b) :: rest =>
    Nat.blt (a >>> 1).toNat bound && Nat.blt (b >>> 1).toNat bound &&
    Nat.ble a.toNat b.toNat && checkAndsWfGo (bound + 1) rest

/-- Kernel-fast well-formedness checker for a combinational (`L = 0`) `AigerSeq`. -/
@[expose] def checkCombAigerWf (g : AigerSeq) : Bool :=
  (g.L == 0) && g.latchNext.isEmpty && g.latchReset.isEmpty &&
  Nat.ble g.M 0x03FFFFFE && (g.outs.size == g.O) && (g.ands.size == g.A) &&
  g.outs.toList.all (fun l => Nat.ble l.toNat (2 * g.M + 1)) &&
  checkAndsWfGo (g.I + 1) g.ands.toList

private theorem checkAndsWfGo_sound :
    ∀ (gs : List (UInt32 × UInt32)) (bound : Nat),
      checkAndsWfGo bound gs = true →
      ∀ (j : Nat) (hj : j < gs.length),
        ((gs[j]'hj).1 >>> 1).toNat < bound + j ∧
        ((gs[j]'hj).2 >>> 1).toNat < bound + j ∧
        (gs[j]'hj).1.toNat ≤ (gs[j]'hj).2.toNat
  | [], _, _, j, hj => by simp at hj
  | (a, b) :: rest, bound, hChk, j, hj => by
    simp only [checkAndsWfGo, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hChk
    rcases hChk with ⟨⟨⟨hA, hB⟩, hLe⟩, hRest⟩
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      exact ⟨hA, hB, hLe⟩
    | succ j' =>
      have hR := checkAndsWfGo_sound rest (bound + 1) hRest j' (by simp at hj; omega)
      simp only [List.getElem_cons_succ, show bound + (j' + 1) = bound + 1 + j' by omega]
      exact hR

/-- Soundness of `checkCombAigerWf` (`<= std3`). -/
theorem checkCombAigerWf_sound {g : AigerSeq} (h : checkCombAigerWf g = true) :
    g.Wf ∧ g.L = 0 := by
  unfold checkCombAigerWf at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero,
    Nat.ble_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hL0, hLn0⟩, hLr0⟩, hMle⟩, hOsz⟩, hAsz⟩, hOuts⟩, hAnds⟩
  refine ⟨⟨hMle, by omega, by omega, hOsz, hAsz, fun i hi => by omega,
    fun j hj => hOuts g.outs[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hj)),
    fun j hj => ?_⟩, hL0⟩
  have hj' : j < g.ands.toList.length := by simpa using hj
  have hS := checkAndsWfGo_sound g.ands.toList (g.I + 1) hAnds j hj'
  have hGet : g.ands.toList[j]'hj' = g.ands[j]'hj := by simp
  rw [hGet] at hS
  rw [hL0, Nat.add_zero]; exact hS

/-- Take up to `k` words from `ws` in one linear pass (returning `(chunk, tail)`). -/
@[expose] def bvWordsTake128 : Nat → List Nat → List Nat × List Nat
  | 0, ws => ([], ws)
  | k + 1, ws =>
    match ws with
    | [] => ([], [])
    | w :: rest =>
      let p := bvWordsTake128 k rest
      (w :: p.1, p.2)

/-- Linearly pack a small (`≤ 128`-word) chunk of 32-bit words into a `Nat`. -/
@[expose] def bvWordsChunkVal : List Nat → Nat
  | [] => 0
  | w :: rest => w + bvWordsChunkVal rest * 4294967296

/-- Partition `ws` into `≤ chunkSz`-word `(len, val)` chunks in one linear pass. -/
@[expose] def bvWordsToChunks (chunkSz : Nat) : Nat → List Nat → List (Nat × Nat)
  | 0, ws => if ws.isEmpty then [] else [(ws.length, bvWordsChunkVal ws)]
  | _ + 1, [] => []
  | fuel + 1, w :: rest =>
    let p := bvWordsTake128 chunkSz (w :: rest)
    (p.1.length, bvWordsChunkVal p.1) :: bvWordsToChunks chunkSz fuel p.2

/-- One pairwise Karatsuba merge pass over `(nWords, val)` chunks using `fastPow2Aux 32`. -/
@[expose] def bvWordsMergePass : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | [x] => [x]
  | (n1, v1) :: (n2, v2) :: rest =>
    (n1 + n2, v1 + v2 * fastPow2Aux 32 (32 * n1)) :: bvWordsMergePass rest

/-- Linear fallback reduction over `(nWords, val)` chunks (pure structural recursion). -/
@[expose] def bvWordsMergeLinear : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (n, v) :: rest =>
    let p := bvWordsMergeLinear rest
    (n + p.1, v + p.2 * fastPow2Aux 32 (32 * n))

/-- Balanced Karatsuba tree reduction over `(nWords, val)` chunks (`d = 16` handles `2^23`). -/
@[expose] def bvWordsMergeTree : Nat → List (Nat × Nat) → Nat × Nat
  | 0, xs => bvWordsMergeLinear xs
  | d + 1, xs =>
    match xs with
    | [] => (0, 0)
    | [x] => x
    | _ :: _ :: _ => bvWordsMergeTree d (bvWordsMergePass xs)

/-- Take up to `k` gate pairs from `gs` in one linear pass (returning `(chunk, tail)`). -/
@[expose] def gatePairsTake : Nat → List (UInt32 × UInt32) →
    List (UInt32 × UInt32) × List (UInt32 × UInt32)
  | 0, gs => ([], gs)
  | k + 1, gs =>
    match gs with
    | [] => ([], [])
    | g :: rest =>
      let p := gatePairsTake k rest
      (g :: p.1, p.2)

/-- Precomputed `2 ^ 320` constant for packing one 10-word (`40`-byte) `BVP1` gate pair. -/
@[expose] def bvpGateShift : Nat :=
  2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

/-- Directly pack a small (`≤ 128`-gate) chunk of `AigerSeq` AND gates into `(10*k, natVal)`
matching `emitGateNodesAux` without materializing a `290k`-word `List Nat`. -/
@[expose] def gateNodeChunkVal (mapLit : UInt32 → Nat) :
    Nat → List (UInt32 × UInt32) → Nat × Nat
  | _, [] => (0, 0)
  | base, (la, lb) :: rest =>
    let p := gateNodeChunkVal mapLit (base + 2) rest
    let w10 := bvWordsChunkVal
      [ BVProgInit.opAnd, 1, mapLit la, mapLit lb, 0
      , BVProgInit.opNot, 1, base, 0, 0 ]
    (10 + p.1, w10 + p.2 * bvpGateShift)

/-- Partition AND gates into `≤ chunkSz`-gate `(nWords, val)` chunks directly. -/
@[expose] def gateChunksGo (mapLit : UInt32 → Nat) (chunkSz : Nat) :
    Nat → Nat → List (UInt32 × UInt32) → List (Nat × Nat)
  | 0, base, gs => if gs.isEmpty then [] else [gateNodeChunkVal mapLit base gs]
  | _ + 1, _, [] => []
  | fuel + 1, base, g :: rest =>
    let p := gatePairsTake chunkSz (g :: rest)
    gateNodeChunkVal mapLit base p.1 ::
      gateChunksGo mapLit chunkSz fuel (base + 2 * p.1.length) p.2

/-- Direct gate-chunked `AigerSeq` pair → `SizedBytes` `BVP1` encoder (`O(m)` chunking, max
kernel recursion depth `≤ 256`, zero large intermediate `List Nat`). -/
@[expose] def encodeAigPairToBvp1SbFast (gA gB : AigerSeq) : Option SizedBytes :=
  if gA.L != 0 || gB.L != 0 || gA.I != gB.I || gA.O != gB.O ||
     gA.O == 0 || gA.O > 128 ||
     gA.outs.size != gA.O || gB.outs.size != gB.O ||
     gA.ands.size != gA.A || gB.ands.size != gB.A then
    none
  else
    let nI := gA.I
    let baseA := 2 * (nI + 1)
    let baseB := baseA + 2 * gA.A
    let baseOutA := baseB + 2 * gB.A
    let mapA : UInt32 → Nat := fun l => l.toNat
    let mapB : UInt32 → Nat := rightLitNode nI gA.A
    match gA.outs.toList, gB.outs.toList with
    | lA0 :: restA, lB0 :: restB =>
      let (wsOutA, lhsNode, next1) := emitOutChainAux mapA (mapA lA0) 1 baseOutA restA
      let (wsOutB, rhsNode, next2) := emitOutChainAux mapB (mapB lB0) 1 next1 restB
      let eqNode := next2
      let rootNode := next2 + 1
      let nNodes := next2 + 2
      if nNodes ≥ BVProgInit.u32Bound || nI ≥ BVProgInit.u32Bound then none
      else
        let pre :=
          [ BVProgInit.bvpMagic, BVProgInit.bvpVersion
          , nI, nNodes, 2, rootNode, 0, 0 ] ++
          emitVarTableAux nI 0 ++ [0, 1] ++
          [ BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0 ] ++
          emitPiNodesAux nI 0
        let suf := wsOutA ++ wsOutB ++
          [ BVProgInit.opEq, 1, lhsNode, rhsNode, 0
          , BVProgInit.opBNot, 1, eqNode, 0, 0 ]
        let chPre := bvWordsToChunks 128 (pre.length / 128 + 1) pre
        let chA := gateChunksGo mapA 128 (gA.A / 128 + 1) baseA gA.ands.toList
        let chB := gateChunksGo mapB 128 (gB.A / 128 + 1) baseB gB.ands.toList
        let chSuf := bvWordsToChunks 128 (suf.length / 128 + 1) suf
        let merged := bvWordsMergeTree 16 (chPre ++ chA ++ chB ++ chSuf)
        some ⟨4 * merged.1, merged.2 + fastPow2Aux 32 (32 * merged.1)⟩
    | _, _ => none

private theorem bvWordsTake128_append : ∀ (k : Nat) (ws : List Nat),
    (bvWordsTake128 k ws).1 ++ (bvWordsTake128 k ws).2 = ws
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, w :: rest => by
    simp only [bvWordsTake128, List.cons_append]
    exact congrArg (w :: ·) (bvWordsTake128_append k rest)

private theorem bvWordsChunkVal_append : ∀ (a b : List Nat),
    bvWordsChunkVal (a ++ b) = bvWordsChunkVal a + bvWordsChunkVal b * 2 ^ (32 * a.length)
  | [], b => by simp [bvWordsChunkVal]
  | w :: tl, b => by
    simp only [List.cons_append, bvWordsChunkVal, List.length_cons]
    rw [bvWordsChunkVal_append tl b, Nat.add_mul, Nat.mul_assoc,
      show (4294967296 : Nat) = 2 ^ 32 from rfl, ← Nat.pow_add,
      show 32 * tl.length + 32 = 32 * (tl.length + 1) by omega, Nat.add_assoc]

private theorem bvWordsBodyEncode0_eq_chunkVal : ∀ (ws : List Nat),
    ws.foldr (fun w acc => w + (acc <<< 32)) 0 = bvWordsChunkVal ws
  | [] => rfl
  | w :: rest => by
    rw [List.foldr_cons, bvWordsBodyEncode0_eq_chunkVal rest, Nat.shiftLeft_eq]
    rfl

private theorem bvWordsBodyEncode_eq_chunkVal : ∀ (fuel : Nat) (ws : List Nat),
    bvWordsBodyEncode ws fuel = bvWordsChunkVal ws
  | 0, ws => by
    unfold bvWordsBodyEncode
    cases ws with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil => simp [bvWordsChunkVal]
      | cons b rest => exact bvWordsBodyEncode0_eq_chunkVal (a :: b :: rest)
  | fuel + 1, ws => by
    cases ws with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil => simp [bvWordsBodyEncode, bvWordsChunkVal]
      | cons b rest =>
        simp only [bvWordsBodyEncode]
        let ws' := a :: b :: rest
        rw [bvWordsBodyEncode_eq_chunkVal fuel (ws'.take (ws'.length / 2)),
          bvWordsBodyEncode_eq_chunkVal fuel (ws'.drop (ws'.length / 2)),
          Nat.shiftLeft_eq]
        have hTkLen : (ws'.take (ws'.length / 2)).length = ws'.length / 2 := by
          rw [List.length_take]; omega
        have hApp := bvWordsChunkVal_append (ws'.take (ws'.length / 2)) (ws'.drop (ws'.length / 2))
        rw [List.take_append_drop, hTkLen] at hApp
        exact hApp.symm

private def evalChunks : List (Nat × Nat) → Nat × Nat
  | [] => (0, 0)
  | (n, v) :: rest =>
    let p := evalChunks rest
    (n + p.1, v + p.2 * 2 ^ (32 * n))

private theorem evalChunks_singleton (n v : Nat) : evalChunks [(n, v)] = (n, v) := by
  simp only [evalChunks, Nat.add_zero, Nat.zero_mul]

private theorem evalChunks_cons (n v : Nat) (rest : List (Nat × Nat)) :
    evalChunks ((n, v) :: rest) =
      (n + (evalChunks rest).1, v + (evalChunks rest).2 * 2 ^ (32 * n)) := rfl

private theorem evalChunks_bvWordsToChunks (chunkSz : Nat) : ∀ (fuel : Nat) (ws : List Nat),
    evalChunks (bvWordsToChunks chunkSz fuel ws) = (ws.length, bvWordsChunkVal ws)
  | 0, [] => rfl
  | 0, w :: rest => by
    have h0 : bvWordsToChunks chunkSz 0 (w :: rest) =
        [((w :: rest).length, bvWordsChunkVal (w :: rest))] := rfl
    rw [h0, evalChunks_singleton]
  | _ + 1, [] => rfl
  | fuel + 1, w :: rest => by
    have h1 : bvWordsToChunks chunkSz (fuel + 1) (w :: rest) =
        let p := bvWordsTake128 chunkSz (w :: rest)
        (p.1.length, bvWordsChunkVal p.1) :: bvWordsToChunks chunkSz fuel p.2 :=
      bvWordsToChunks.eq_3 chunkSz fuel w rest
    rw [h1]
    dsimp only
    rw [evalChunks_cons,
      evalChunks_bvWordsToChunks chunkSz fuel (bvWordsTake128 chunkSz (w :: rest)).2]
    have hApp := bvWordsTake128_append chunkSz (w :: rest)
    have hLen : (bvWordsTake128 chunkSz (w :: rest)).1.length +
        (bvWordsTake128 chunkSz (w :: rest)).2.length = (w :: rest).length := by
      rw [← List.length_append, hApp]
    have hVal : bvWordsChunkVal (bvWordsTake128 chunkSz (w :: rest)).1 +
        bvWordsChunkVal (bvWordsTake128 chunkSz (w :: rest)).2 *
          2 ^ (32 * (bvWordsTake128 chunkSz (w :: rest)).1.length) =
        bvWordsChunkVal (w :: rest) := by
      rw [← bvWordsChunkVal_append, hApp]
    exact Prod.ext hLen hVal

private theorem evalChunks_mergePass : ∀ (xs : List (Nat × Nat)),
    32 * (evalChunks xs).1 < 2 ^ 32 →
    evalChunks (bvWordsMergePass xs) = evalChunks xs
  | [], _ => rfl
  | [_], _ => rfl
  | (n1, v1) :: (n2, v2) :: rest, hLt => by
    simp only [evalChunks] at hLt
    have hRestLt : 32 * (evalChunks rest).1 < 2 ^ 32 := by omega
    have hN1Lt : 32 * n1 < 2 ^ 32 := by omega
    simp only [bvWordsMergePass, evalChunks]
    rw [evalChunks_mergePass rest hRestLt, fastPow2Aux_eq 32 (32 * n1) hN1Lt]
    apply Prod.ext <;> dsimp only
    · omega
    · rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
        show 32 * n2 + 32 * n1 = 32 * (n1 + n2) by omega, Nat.add_assoc]

private theorem bvWordsMergeLinear_eq : ∀ (xs : List (Nat × Nat)),
    32 * (evalChunks xs).1 < 2 ^ 32 →
    bvWordsMergeLinear xs = evalChunks xs
  | [], _ => rfl
  | (n1, v1) :: rest, hLt => by
    simp only [evalChunks] at hLt
    have hSub : 32 * (evalChunks rest).1 < 2 ^ 32 := by omega
    simp only [bvWordsMergeLinear, evalChunks]
    rw [bvWordsMergeLinear_eq rest hSub, fastPow2Aux_eq 32 (32 * n1) (by omega)]

private theorem bvWordsMergeTree_eq_evalChunks : ∀ (d : Nat) (xs : List (Nat × Nat)),
    32 * (evalChunks xs).1 < 2 ^ 32 →
    bvWordsMergeTree d xs = evalChunks xs
  | 0, xs, hLt => bvWordsMergeLinear_eq xs hLt
  | d + 1, [], _ => rfl
  | d + 1, [(n, v)], _ => by simp [bvWordsMergeTree, evalChunks]
  | d + 1, x :: y :: rest, hLt => by
    simp only [bvWordsMergeTree]
    have hM := evalChunks_mergePass (x :: y :: rest) hLt
    rw [bvWordsMergeTree_eq_evalChunks d _ (by rw [hM]; exact hLt), hM]

private theorem gatePairsTake_append : ∀ (k : Nat) (gs : List (UInt32 × UInt32)),
    (gatePairsTake k gs).1 ++ (gatePairsTake k gs).2 = gs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, g :: rest => by
    simp only [gatePairsTake, List.cons_append]
    exact congrArg (g :: ·) (gatePairsTake_append k rest)

private theorem emitGateNodesAux_append (mapLit : UInt32 → Nat) :
    ∀ (base : Nat) (a b : List (UInt32 × UInt32)),
      emitGateNodesAux mapLit base (a ++ b) =
        emitGateNodesAux mapLit base a ++ emitGateNodesAux mapLit (base + 2 * a.length) b
  | _, [], _ => by simp [emitGateNodesAux]
  | base, (la, lb) :: rest, b => by
    simp only [List.cons_append, emitGateNodesAux, List.length_cons]
    rw [emitGateNodesAux_append mapLit (base + 2) rest b,
      show base + 2 + 2 * rest.length = base + 2 * (rest.length + 1) by omega]

private theorem gateNodeChunkVal_eq (mapLit : UInt32 → Nat) :
    ∀ (base : Nat) (gs : List (UInt32 × UInt32)),
      gateNodeChunkVal mapLit base gs =
        ((emitGateNodesAux mapLit base gs).length,
         bvWordsChunkVal (emitGateNodesAux mapLit base gs))
  | _, [] => rfl
  | base, (la, lb) :: rest => by
    simp only [gateNodeChunkVal, emitGateNodesAux]
    rw [gateNodeChunkVal_eq mapLit (base + 2) rest]
    let w10 := [ BVProgInit.opAnd, 1, mapLit la, mapLit lb, 0
               , BVProgInit.opNot, 1, base, 0, 0 ]
    have hApp := bvWordsChunkVal_append w10 (emitGateNodesAux mapLit (base + 2) rest)
    have hPow : 2 ^ (32 * w10.length) = bvpGateShift := by
      rw [show 32 * w10.length = 320 from rfl, ← fastPow2Aux_eq 32 320 (by omega)]; rfl
    have hCons : w10 ++ emitGateNodesAux mapLit (base + 2) rest =
        BVProgInit.opAnd :: 1 :: mapLit la :: mapLit lb :: 0 ::
        BVProgInit.opNot :: 1 :: base :: 0 :: 0 ::
        emitGateNodesAux mapLit (base + 2) rest := rfl
    rw [hCons, hPow] at hApp
    exact Prod.ext (by simp only [List.length_cons]; omega) hApp.symm

private theorem evalChunks_append : ∀ (xs ys : List (Nat × Nat)),
    evalChunks (xs ++ ys) =
      ((evalChunks xs).1 + (evalChunks ys).1,
       (evalChunks xs).2 + (evalChunks ys).2 * 2 ^ (32 * (evalChunks xs).1))
  | [], ys => by simp [evalChunks]
  | (n, v) :: rest, ys => by
    simp only [List.cons_append, evalChunks]
    rw [evalChunks_append rest ys]
    refine Prod.ext (by omega) ?_
    dsimp only
    rw [Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
      show 32 * (evalChunks rest).1 + 32 * n = 32 * (n + (evalChunks rest).1) by omega,
      Nat.add_assoc]

private theorem evalChunks_gateChunksGo (mapLit : UInt32 → Nat) (chunkSz : Nat) :
    ∀ (fuel base : Nat) (gs : List (UInt32 × UInt32)),
      evalChunks (gateChunksGo mapLit chunkSz fuel base gs) =
        ((emitGateNodesAux mapLit base gs).length,
         bvWordsChunkVal (emitGateNodesAux mapLit base gs))
  | 0, _, [] => rfl
  | 0, base, g :: rest => by
    have h0 : gateChunksGo mapLit chunkSz 0 base (g :: rest) =
        [gateNodeChunkVal mapLit base (g :: rest)] := rfl
    rw [h0, evalChunks_singleton, gateNodeChunkVal_eq]
  | _ + 1, _, [] => rfl
  | fuel + 1, base, g :: rest => by
    have h1 : gateChunksGo mapLit chunkSz (fuel + 1) base (g :: rest) =
        let p := gatePairsTake chunkSz (g :: rest)
        gateNodeChunkVal mapLit base p.1 ::
          gateChunksGo mapLit chunkSz fuel (base + 2 * p.1.length) p.2 := rfl
    rw [h1]; dsimp only
    rw [gateNodeChunkVal_eq, evalChunks_cons, evalChunks_gateChunksGo]
    have hApp : emitGateNodesAux mapLit base (g :: rest) =
        emitGateNodesAux mapLit base (gatePairsTake chunkSz (g :: rest)).1 ++
          emitGateNodesAux mapLit (base + 2 * (gatePairsTake chunkSz (g :: rest)).1.length)
            (gatePairsTake chunkSz (g :: rest)).2 := by
      rw [← emitGateNodesAux_append, gatePairsTake_append]
    exact Prod.ext (by rw [hApp, List.length_append]) (by rw [hApp, bvWordsChunkVal_append])

private theorem evalChunks_mergePass_fst : ∀ (ys : List (Nat × Nat)),
    (evalChunks (bvWordsMergePass ys)).1 = (evalChunks ys).1
  | [] => rfl
  | [_] => rfl
  | (n1, _) :: (n2, _) :: rest => by
    simp only [bvWordsMergePass, evalChunks]
    have h := evalChunks_mergePass_fst rest; omega

private theorem bvWordsMergeTree_fst : ∀ (d : Nat) (xs : List (Nat × Nat)),
    (bvWordsMergeTree d xs).1 = (evalChunks xs).1
  | 0, [] => rfl
  | 0, (n, _) :: rest => by
    have ih := bvWordsMergeTree_fst 0 rest
    simp only [bvWordsMergeTree, bvWordsMergeLinear, evalChunks] at ih ⊢
    rw [ih]
  | _ + 1, [] => rfl
  | _ + 1, [(_, _)] => by simp [bvWordsMergeTree, evalChunks]
  | d + 1, x :: y :: rest => by
    simp only [bvWordsMergeTree]
    rw [bvWordsMergeTree_fst d, evalChunks_mergePass_fst]

private theorem encodeAigPairToBvp1SbFast_sound {gA gB : AigerSeq} {bvpSb : SizedBytes}
    (hEncBvp : encodeAigPairToBvp1SbFast gA gB = some bvpSb)
    (hBvpLen : Nat.blt (8 * bvpSb.len) 4294967296 = true) :
    ∃ ws : List Nat, encodeAigPairToBvp1 gA gB = some ws ∧
      bvpSb = ⟨4 * ws.length, bvWordsEncodeSplit ws⟩ := by
  unfold encodeAigPairToBvp1SbFast at hEncBvp
  unfold encodeAigPairToBvp1
  split at hEncBvp
  · cases hEncBvp
  · rename_i hCond
    rw [ite_eq_right_iff.mpr fun h => absurd h hCond]
    cases hOA : gA.outs.toList with
    | nil => rw [hOA] at hEncBvp; cases hEncBvp
    | cons lA0 restA =>
      cases hOB : gB.outs.toList with
      | nil => rw [hOA, hOB] at hEncBvp; cases hEncBvp
      | cons lB0 restB =>
        rw [hOA, hOB] at hEncBvp; dsimp only at hEncBvp ⊢
        split at hEncBvp
        · cases hEncBvp
        · rename_i hLim
          rw [ite_eq_right_iff.mpr fun h => absurd h hLim]
          simp only [Option.some.injEq] at hEncBvp
          let nI := gA.I; let baseA := 2 * (nI + 1)
          let baseB := baseA + 2 * gA.A; let baseOutA := baseB + 2 * gB.A
          let mapA : UInt32 → Nat := fun l => l.toNat
          let mapB : UInt32 → Nat := rightLitNode nI gA.A
          let outA := emitOutChainAux mapA (mapA lA0) 1 baseOutA restA
          let outB := emitOutChainAux mapB (mapB lB0) 1 outA.2.2 restB
          let pre := [BVProgInit.bvpMagic, BVProgInit.bvpVersion, nI, outB.2.2 + 2, 2,
            outB.2.2 + 1, 0, 0] ++ emitVarTableAux nI 0 ++ [0, 1] ++
            [BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] ++ emitPiNodesAux nI 0
          let suf := outA.1 ++ outB.1 ++
            [BVProgInit.opEq, 1, outA.2.1, outB.2.1, 0, BVProgInit.opBNot, 1, outB.2.2, 0, 0]
          let gA_ws := emitGateNodesAux mapA baseA gA.ands.toList
          let gB_ws := emitGateNodesAux mapB baseB gB.ands.toList
          let ws := pre ++ gA_ws ++ gB_ws ++ suf
          let chPre := bvWordsToChunks 128 (pre.length / 128 + 1) pre
          let chA := gateChunksGo mapA 128 (gA.A / 128 + 1) baseA gA.ands.toList
          let chB := gateChunksGo mapB 128 (gB.A / 128 + 1) baseB gB.ands.toList
          let chSuf := bvWordsToChunks 128 (suf.length / 128 + 1) suf
          let chunks := chPre ++ chA ++ chB ++ chSuf
          have hEvalCh : evalChunks chunks = (ws.length, bvWordsChunkVal ws) := by
            simp only [chunks, chPre, chA, chB, chSuf, ws, gA_ws, gB_ws, evalChunks_append,
              evalChunks_bvWordsToChunks, evalChunks_gateChunksGo, List.length_append,
              bvWordsChunkVal_append]
          have hTreeLen : (bvWordsMergeTree 16 chunks).1 = ws.length := by
            rw [bvWordsMergeTree_fst, hEvalCh]
          have hWsLt : 32 * ws.length < 2 ^ 32 := by
            have hB := Nat.blt_eq.mp hBvpLen; rw [← hEncBvp] at hB
            change 8 * (4 * (bvWordsMergeTree 16 chunks).1) < 4294967296 at hB
            rw [hTreeLen] at hB; omega
          have hTreeEq : bvWordsMergeTree 16 chunks = (ws.length, bvWordsChunkVal ws) := by
            rw [bvWordsMergeTree_eq_evalChunks 16 chunks (by rw [hEvalCh]; exact hWsLt), hEvalCh]
          refine ⟨ws, ?_, ?_⟩
          · simp only [ws, pre, suf, gA_ws, gB_ws, List.append_assoc]; rfl
          · rw [← hEncBvp]
            change SizedBytes.mk (4 * (bvWordsMergeTree 16 chunks).1)
                ((bvWordsMergeTree 16 chunks).2 +
                  fastPow2Aux 32 (32 * (bvWordsMergeTree 16 chunks).1)) =
              ⟨4 * ws.length, bvWordsEncodeSplit ws⟩
            rw [hTreeEq]; dsimp only [bvWordsEncodeSplit]
            rw [bvWordsBodyEncode_eq_chunkVal ws.length ws,
              fastPow2Aux_eq 32 (32 * ws.length) hWsLt, Nat.shiftLeft_eq, Nat.one_mul]

private theorem u32_shr1_toNat (l : UInt32) : (l >>> 1).toNat = l.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl,
    Nat.shiftRight_eq_div_pow]

private theorem u32_and1_toNat (l : UInt32) : (l &&& 1).toNat = l.toNat % 2 := by
  change (l.toBitVec &&& (1#32 : BitVec 32)).toNat = l.toNat % 2
  rw [BitVec.toNat_and]; exact Nat.and_one_is_mod l.toNat

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_xor_even_toNat (x : Nat) (bit : UInt32)
    (hx : 2 * x + 1 < 2 ^ 32) (hbit : (bit &&& 1) = bit) :
    (UInt32.ofNat (2 * x) ^^^ bit).toNat = 2 * x + bit.toNat := by
  have hMod : bit.toNat = bit.toNat % 2 := by rw [← u32_and1_toNat, hbit]
  have hBit : bit = 0 ∨ bit = 1 := by
    rcases Nat.mod_two_eq_zero_or_one bit.toNat with h0 | h1
    · left; exact u32_eq_of_toNat (by change bit.toNat = 0; omega)
    · right; exact u32_eq_of_toNat (by change bit.toNat = 1; omega)
  have hOf : (UInt32.ofNat (2 * x)).toNat = 2 * x := by
    change (BitVec.ofNat 32 (2 * x)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rcases hBit with rfl | rfl
  · rw [UInt32.toNat_xor, hOf, show (0 : UInt32).toNat = 0 from rfl, Nat.xor_zero, Nat.add_zero]
  · rw [UInt32.toNat_xor, hOf, show (1 : UInt32).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro j
    cases j with
    | zero => simp [Nat.testBit_zero]
    | succ j' =>
      rw [Nat.testBit_xor, show (1 : Nat).testBit (j' + 1) = false by simp [Nat.testBit_succ],
        Bool.xor_false]
      simp [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega, show (2 * x) / 2 = x by omega]

private def ivOfAssign (assign : BVProgInit.Assignment) (i : Nat) : Bool :=
  (BVProgInit.BVExpr.eval assign (BVProgInit.BVExpr.var (w := 1) i)).getLsbD 0

private theorem bvExpr_eval_var1_ofAssign (assign : BVProgInit.Assignment) (i : Nat) :
    BVProgInit.BVExpr.eval assign (BVProgInit.BVExpr.var (w := 1) i) =
      BitVec.ofBool (ivOfAssign assign i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp [ivOfAssign]

private def NodeHasVal (assign : BVProgInit.Assignment)
    (nodes : BVProgInit.BinTree BVProgInit.ProgNode) (idx : Nat) (b : Bool) : Prop :=
  ∃ e : BVProgInit.BVExpr 1,
    nodes.get? idx = some (.bv 1 e) ∧ BVProgInit.BVExpr.eval assign e = BitVec.ofBool b

private theorem parseNodes_split (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) :
    ∀ (m n idx : Nat) (nodes ndFin : BVProgInit.BinTree BVProgInit.ProgNode)
      (ws1 ws2 rest : List Nat),
      ws1.length = 5 * m →
      BVProgInit.parseNodes vars cwords (m + n) idx nodes (ws1 ++ ws2) = some (ndFin, rest) →
      ∃ nd1, BVProgInit.parseNodes vars cwords m idx nodes ws1 = some (nd1, []) ∧
        BVProgInit.parseNodes vars cwords n (idx + m) nd1 ws2 = some (ndFin, rest)
  | 0, n, idx, nodes, ndFin, ws1, ws2, rest, hLen, hP => by
    have hNil : ws1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil
    exact ⟨nodes, rfl, by simpa using hP⟩
  | m + 1, n, idx, nodes, ndFin, ws1, ws2, rest, hLen, hP => by
    rcases ws1 with _ | ⟨op, _ | ⟨w, _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩⟩⟩
    · simp at hLen
    · simp at hLen; omega
    · simp at hLen; omega
    · simp at hLen; omega
    · simp at hLen; omega
    · simp only [List.cons_append, Nat.succ_add] at hP
      unfold BVProgInit.parseNodes at hP
      cases hU : (BVProgInit.isU32 op && BVProgInit.isU32 w && BVProgInit.isU32 a &&
          BVProgInit.isU32 b && BVProgInit.isU32 c)
      · rw [hU] at hP; cases hP
      · rw [hU] at hP
        cases hD : BVProgInit.decodeNode vars cwords nodes op w a b c
        · rw [hD] at hP; cases hP
        · next nd =>
          rw [hD] at hP
          have hTlLen : tl.length = 5 * m := by simp at hLen; omega
          obtain ⟨nd1, h1, h2⟩ :=
            parseNodes_split vars cwords m n (idx + 1) (nodes.insert idx nd) ndFin tl ws2 rest
              hTlLen hP
          refine ⟨nd1, ?_, by rw [show idx + (m + 1) = idx + 1 + m by omega]; exact h2⟩
          unfold BVProgInit.parseNodes
          rw [hU, hD]; exact h1

private theorem parseVars_emitVarTable_only :
    ∀ (k i : Nat) (acc vars : BVProgInit.BinTree BVProgInit.VarEntry) (rest rest1 : List Nat),
      i + k < BVProgInit.u32Bound →
      (∀ j < i, acc.get? j = some ⟨j, 1⟩) →
      BVProgInit.parseVars k i acc (emitVarTableAux k i ++ rest) = some (vars, rest1) →
      rest1 = rest ∧ ∀ j < i + k, vars.get? j = some ⟨j, 1⟩
  | 0, i, acc, vars, rest, rest1, _, hAcc, hP => by
    simp only [emitVarTableAux, List.nil_append, BVProgInit.parseVars, Option.some.injEq,
      Prod.mk.injEq] at hP
    rcases hP with ⟨rfl, rfl⟩
    exact ⟨rfl, hAcc⟩
  | k + 1, i, acc, vars, rest, rest1, hLt, hAcc, hP => by
    simp only [emitVarTableAux, List.cons_append, BVProgInit.parseVars] at hP
    cases hU : (BVProgInit.isU32 i && BVProgInit.isU32 1)
    · rw [hU] at hP; cases hP
    · rw [hU] at hP
      have hAcc' : ∀ j < i + 1, (acc.insert i ⟨i, 1⟩).get? j = some ⟨j, 1⟩ := fun j hj => by
        by_cases hji : j = i
        · subst hji
          exact CircuitLib.RadixTree.radixTree_get?_insert_same acc ⟨j, 1⟩ (by omega)
        · rw [CircuitLib.RadixTree.radixTree_get?_insert_ne acc ⟨i, 1⟩ (by omega) (by omega)
            (Ne.symm hji)]
          exact hAcc j (by omega)
      have hRec := parseVars_emitVarTable_only k (i + 1) (acc.insert i ⟨i, 1⟩) vars rest rest1
        (by omega) hAcc' hP
      exact ⟨hRec.1, fun j hj => hRec.2 j (by omega)⟩

private theorem emitPiNodesAux_len : ∀ k i, (emitPiNodesAux k i).length = 5 * (2 * k)
  | 0, _ => rfl
  | k + 1, i => by simp [emitPiNodesAux, emitPiNodesAux_len k (i + 1)]; omega

private theorem emitGateNodesAux_len (mapLit : UInt32 → Nat) :
    ∀ base gs, (emitGateNodesAux mapLit base gs).length = 5 * (2 * gs.length)
  | _, [] => rfl
  | base, _ :: rest => by
    simp [emitGateNodesAux, emitGateNodesAux_len mapLit (base + 2) rest]; omega

private theorem emitOutChainAux_len (mapLit : UInt32 → Nat) :
    ∀ acc accW nextIdx outs,
      (emitOutChainAux mapLit acc accW nextIdx outs).1.length = 5 * outs.length ∧
      (emitOutChainAux mapLit acc accW nextIdx outs).2.2 = nextIdx + outs.length
  | _, _, _, [] => ⟨rfl, by simp [emitOutChainAux]⟩
  | acc, accW, nextIdx, l :: rest => by
    have hR := emitOutChainAux_len mapLit nextIdx (accW + 1) (nextIdx + 1) rest
    rcases hCh : emitOutChainAux mapLit nextIdx (accW + 1) (nextIdx + 1) rest with
      ⟨rWs, rFin, rNext⟩
    rw [hCh] at hR
    dsimp only at hR
    dsimp only [emitOutChainAux]
    rw [hCh]
    dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact ⟨by omega, by omega⟩

private theorem decodeNode_const1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (idx val : Nat) (h : cwords.get? idx = some val) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opConst 1 idx 0 0 =
      some (.bv 1 (.const (BitVec.ofNat 1 val))) := by
  change (match BVProgInit.readConstNatAux cwords idx 1 0 with
    | some v => some (BVProgInit.ProgNode.bv 1 (.const (BitVec.ofNat 1 v)))
    | none => none) = _
  simp [BVProgInit.readConstNatAux, h]

private theorem decodeNode_var1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (i : Nat) (h : vars.get? i = some ⟨i, 1⟩) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opVar 1 i 0 0 =
      some (.bv 1 (.var i)) := by
  change (match vars.get? i with
    | some ve => match Nat.beq ve.width 1 with
      | true => some (BVProgInit.ProgNode.bv 1 (.var ve.bvIdx))
      | false => none
    | none => none) = _
  rw [h]; rfl

private theorem decodeNode_not1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (a : Nat) (e : BVProgInit.BVExpr 1) (h : nodes.get? a = some (.bv 1 e)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opNot 1 a 0 0 =
      some (.bv 1 (.un .not e)) := by
  change BVProgInit.mkBvUn nodes 1 a .not = _
  simp [BVProgInit.mkBvUn, h]

private theorem decodeNode_and1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (a b : Nat) (eA eB : BVProgInit.BVExpr 1)
    (hA : nodes.get? a = some (.bv 1 eA)) (hB : nodes.get? b = some (.bv 1 eB)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opAnd 1 a b 0 =
      some (.bv 1 (.bin eA .and eB)) := by
  change BVProgInit.mkBvBin nodes 1 a b .and = _
  simp [BVProgInit.mkBvBin, hA, hB]

private theorem decodeNode_append1 (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (accW a b : Nat) (eL : BVProgInit.BVExpr 1) (eR : BVProgInit.BVExpr accW)
    (hA : nodes.get? a = some (.bv 1 eL)) (hB : nodes.get? b = some (.bv accW eR)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opAppend (accW + 1) a b 0 =
      some (.bv (accW + 1) (.append eL eR (by omega))) := by
  change (match nodes.get? a, nodes.get? b with
    | some (.bv wa lhs), some (.bv wb rhs) =>
      if h : accW + 1 = wa + wb then some (BVProgInit.ProgNode.bv (accW + 1) (.append lhs rhs h))
      else none
    | _, _ => none) = _
  rw [hA, hB]
  simp [show accW + 1 = 1 + accW by omega]

private theorem decodeNode_eq (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (w a b : Nat) (eA eB : BVProgInit.BVExpr w)
    (hA : nodes.get? a = some (.bv w eA)) (hB : nodes.get? b = some (.bv w eB)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opEq 1 a b 0 =
      some (.bool (.literal (.bin eA .eq eB))) := by
  change BVProgInit.mkPredBin nodes 1 a b .eq = _
  simp [BVProgInit.mkPredBin, hA, hB]

private theorem decodeNode_bnot (vars : BVProgInit.BinTree BVProgInit.VarEntry)
    (cwords : BVProgInit.BinTree Nat) (nodes : BVProgInit.BinTree BVProgInit.ProgNode)
    (a : Nat) (x : BVProgInit.BVLogicalExpr) (h : nodes.get? a = some (.bool x)) :
    BVProgInit.decodeNode vars cwords nodes BVProgInit.opBNot 1 a 0 0 =
      some (.bool (.not x)) := by
  change (match nodes.get? a with
    | some (.bool y) => some (BVProgInit.ProgNode.bool (.not y))
    | _ => none) = _
  rw [h]

private theorem parseNodes_emitPiNodes_only (assign : BVProgInit.Assignment)
    (vars : BVProgInit.BinTree BVProgInit.VarEntry) (cwords : BVProgInit.BinTree Nat) :
    ∀ (k i : Nat) (nodes nodes' : BVProgInit.BinTree BVProgInit.ProgNode),
      2 + 2 * (i + k) < BVProgInit.u32Bound →
      (∀ j < i + k, vars.get? j = some ⟨j, 1⟩) →
      BVProgInit.parseNodes vars cwords (2 * k) (2 + 2 * i) nodes (emitPiNodesAux k i) =
        some (nodes', []) →
      (∀ m < 2 + 2 * i, nodes'.get? m = nodes.get? m) ∧
      (∀ j, i ≤ j → j < i + k →
        NodeHasVal assign nodes' (2 + 2 * j) (ivOfAssign assign j) ∧
        NodeHasVal assign nodes' (2 + 2 * j + 1) (!(ivOfAssign assign j)))
  | 0, i, nodes, nodes', _, _, hP => by
    simp only [emitPiNodesAux, BVProgInit.parseNodes, Option.some.injEq,
      Prod.mk.injEq] at hP
    rcases hP with ⟨rfl, _⟩
    exact ⟨fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | k + 1, i, nodes, nodes', hLt, hVars, hP => by
    unfold emitPiNodesAux at hP
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] at hP
    unfold BVProgInit.parseNodes at hP
    cases hU1 : (BVProgInit.isU32 BVProgInit.opVar && BVProgInit.isU32 1 &&
        BVProgInit.isU32 i && BVProgInit.isU32 0 && BVProgInit.isU32 0)
    · rw [hU1] at hP; cases hP
    · rw [hU1] at hP
      have hDec1 := decodeNode_var1 vars cwords nodes i (hVars i (by omega))
      rw [hDec1] at hP
      let n1 := nodes.insert (2 + 2 * i) (.bv 1 (.var i))
      have hG1 : n1.get? (2 + 2 * i) = some (.bv 1 (.var i)) :=
        CircuitLib.RadixTree.radixTree_get?_insert_same nodes _ (by omega)
      dsimp only at hP
      unfold BVProgInit.parseNodes at hP
      cases hU2 : (BVProgInit.isU32 BVProgInit.opNot && BVProgInit.isU32 1 &&
          BVProgInit.isU32 (2 + 2 * i) && BVProgInit.isU32 0 && BVProgInit.isU32 0)
      · rw [hU2] at hP; cases hP
      · rw [hU2] at hP
        have hDec2 := decodeNode_not1 vars cwords n1 (2 + 2 * i) (.var i) hG1
        rw [hDec2] at hP; dsimp only at hP
        let n2 := n1.insert (2 + 2 * i + 1) (.bv 1 (.un .not (.var i)))
        have hP' : BVProgInit.parseNodes vars cwords (2 * k) (2 + 2 * (i + 1)) n2
            (emitPiNodesAux k (i + 1)) = some (nodes', []) := by
          simpa [n2, show 2 + 2 * i + 1 + 1 = 2 + 2 * (i + 1) by omega] using hP
        have ⟨hPres, hRec⟩ := parseNodes_emitPiNodes_only assign vars cwords k (i + 1) n2 nodes'
          (by omega) (fun j hj => hVars j (by omega)) hP'
        have hN2a : n2.get? (2 + 2 * i) = some (.bv 1 (.var i)) := by
          rw [CircuitLib.RadixTree.radixTree_get?_insert_ne n1 _ (by omega) (by omega)
            (by omega)]
          exact hG1
        have hN2b : n2.get? (2 + 2 * i + 1) = some (.bv 1 (.un .not (.var i))) :=
          CircuitLib.RadixTree.radixTree_get?_insert_same n1 _ (by omega)
        refine ⟨fun m hm => ?_, fun j hj1 hj2 => ?_⟩
        · rw [hPres m (by omega),
            CircuitLib.RadixTree.radixTree_get?_insert_ne n1 _ (by omega) (by omega) (by omega),
            CircuitLib.RadixTree.radixTree_get?_insert_ne nodes _ (by omega) (by omega) (by omega)]
        · by_cases hji : j = i
          · subst hji
            refine ⟨⟨.var j, by rw [hPres _ (by omega), hN2a], bvExpr_eval_var1_ofAssign assign j⟩,
              ⟨.un .not (.var j), by rw [hPres _ (by omega), hN2b], ?_⟩⟩
            change ~~~(BVProgInit.BVExpr.eval assign (.var j)) = _
            rw [bvExpr_eval_var1_ofAssign assign j]
            cases ivOfAssign assign j <;> rfl
          · exact hRec j (by omega) (by omega)

private theorem parseNodes_emitGateNodes_only (assign : BVProgInit.Assignment)
    (vars : BVProgInit.BinTree BVProgInit.VarEntry) (cwords : BVProgInit.BinTree Nat)
    (g : Bitblast.Ref.Aig) (hWf : g.Wf) (ρ : Nat → Bool)
    (mapLit : UInt32 → Nat) (base0 : Nat)
    (hMapGate : ∀ (k : Nat) (_hk : k < g.nodes.size) (bit : UInt32), (bit &&& 1) = bit →
      mapLit (UInt32.ofNat (2 * (g.A + 1 + k)) ^^^ bit) = base0 + 2 * k + bit.toNat) :
    ∀ (d : Nat) (gs : List (UInt32 × UInt32))
      (nodes nodes' : BVProgInit.BinTree BVProgInit.ProgNode),
      gs = g.nodes.toList.drop d →
      d ≤ g.nodes.size →
      base0 + 2 * g.nodes.size < BVProgInit.u32Bound →
      (∀ l : UInt32, (l >>> 1).toNat < g.A + 1 + d →
        mapLit l < base0 + 2 * d ∧ NodeHasVal assign nodes (mapLit l) (g.evalLit ρ l)) →
      BVProgInit.parseNodes vars cwords (2 * gs.length) (base0 + 2 * d) nodes
          (emitGateNodesAux mapLit (base0 + 2 * d) gs) = some (nodes', []) →
      (∀ m < base0 + 2 * d, nodes'.get? m = nodes.get? m) ∧
      (∀ l : UInt32, (l >>> 1).toNat < g.A + 1 + g.nodes.size →
        mapLit l < base0 + 2 * g.nodes.size ∧ NodeHasVal assign nodes' (mapLit l) (g.evalLit ρ l))
  | d, [], nodes, nodes', hDrop, hdLe, hLim, hInv, hP => by
    have hdEq : d = g.nodes.size := by
      have hL := congrArg List.length hDrop
      simp only [List.length_nil, List.length_drop, Array.length_toList] at hL; omega
    subst hdEq
    simp only [List.length_nil, Nat.mul_zero, emitGateNodesAux, BVProgInit.parseNodes,
      Option.some.injEq, Prod.mk.injEq] at hP
    rcases hP with ⟨rfl, _⟩
    exact ⟨fun _ _ => rfl, hInv⟩
  | d, (la, lb) :: rest, nodes, nodes', hDrop, hdLe, hLim, hInv, hP => by
    have hdLt : d < g.nodes.size := by
      have hL := congrArg List.length hDrop
      simp only [List.length_cons, List.length_drop, Array.length_toList] at hL; omega
    have hGateAt : g.nodes[d]'hdLt = (la, lb) := by
      have hC : g.nodes.toList.drop d = g.nodes[d]'hdLt :: g.nodes.toList.drop (d + 1) :=
        List.drop_eq_getElem_cons (by simpa using hdLt)
      rw [hC] at hDrop; exact (List.cons.inj hDrop).1.symm
    have hRestDrop : rest = g.nodes.toList.drop (d + 1) := by
      have hC : g.nodes.toList.drop d = g.nodes[d]'hdLt :: g.nodes.toList.drop (d + 1) :=
        List.drop_eq_getElem_cons (by simpa using hdLt)
      rw [hC] at hDrop; exact (List.cons.inj hDrop).2
    have ⟨hLaLt, hLbLt⟩ := hWf d hdLt
    rw [hGateAt] at hLaLt hLbLt
    have ⟨hMaLt, eA, hGetA, hEvA⟩ := hInv la hLaLt
    have ⟨hMbLt, eB, hGetB, hEvB⟩ := hInv lb hLbLt
    unfold emitGateNodesAux at hP
    simp only [List.length_cons] at hP
    rw [show 2 * (rest.length + 1) = (2 * rest.length + 1) + 1 by omega] at hP
    unfold BVProgInit.parseNodes at hP
    cases hU1 : (BVProgInit.isU32 BVProgInit.opAnd && BVProgInit.isU32 1 &&
        BVProgInit.isU32 (mapLit la) && BVProgInit.isU32 (mapLit lb) && BVProgInit.isU32 0)
    · rw [hU1] at hP; cases hP
    · rw [hU1] at hP
      have hDec1 := decodeNode_and1 vars cwords nodes (mapLit la) (mapLit lb) eA eB hGetA hGetB
      rw [hDec1] at hP; dsimp only at hP
      let n1 := nodes.insert (base0 + 2 * d) (.bv 1 (.bin eA .and eB))
      have hG1 : n1.get? (base0 + 2 * d) = some (.bv 1 (.bin eA .and eB)) :=
        CircuitLib.RadixTree.radixTree_get?_insert_same nodes _ (by omega)
      unfold BVProgInit.parseNodes at hP
      cases hU2 : (BVProgInit.isU32 BVProgInit.opNot && BVProgInit.isU32 1 &&
          BVProgInit.isU32 (base0 + 2 * d) && BVProgInit.isU32 0 && BVProgInit.isU32 0)
      · rw [hU2] at hP; cases hP
      · rw [hU2] at hP
        have hDec2 := decodeNode_not1 vars cwords n1 (base0 + 2 * d) (.bin eA .and eB) hG1
        rw [hDec2] at hP; dsimp only at hP
        let n2 := n1.insert (base0 + 2 * d + 1) (.bv 1 (.un .not (.bin eA .and eB)))
        have hEvNode : g.evalNode ρ (g.A + 1 + d) = (g.evalLit ρ la && g.evalLit ρ lb) := by
          rw [Bitblast.Ref.Aig.evalNode_gate hWf ρ hdLt, hGateAt]
        have hInvNext : ∀ l : UInt32, (l >>> 1).toNat < g.A + 1 + (d + 1) →
            mapLit l < base0 + 2 * (d + 1) ∧ NodeHasVal assign n2 (mapLit l) (g.evalLit ρ l) := by
          intro l hl
          by_cases hPrev : (l >>> 1).toNat < g.A + 1 + d
          · obtain ⟨hML, eL, hGL, hEvL⟩ := hInv l hPrev
            refine ⟨by omega, eL, ?_, hEvL⟩
            rw [CircuitLib.RadixTree.radixTree_get?_insert_ne n1 _ (by omega) (by omega) (by omega),
              CircuitLib.RadixTree.radixTree_get?_insert_ne nodes _ (by omega) (by omega)
                (by omega)]
            exact hGL
          · have hVarEq : (l >>> 1).toNat = g.A + 1 + d := by omega
            have hMod := u32_and1_toNat l
            have hSh := u32_shr1_toNat l
            have hBit : (l &&& 1) = 0 ∨ (l &&& 1) = 1 := by
              rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
              · left; exact u32_eq_of_toNat (by change (l &&& 1).toNat = 0; omega)
              · right; exact u32_eq_of_toNat (by change (l &&& 1).toNat = 1; omega)
            have hLRec : l = UInt32.ofNat (2 * (g.A + 1 + d)) ^^^ (l &&& 1) := by
              have hSz : l.toNat < 2 ^ 32 := l.toNat_lt_size
              apply u32_eq_of_toNat
              rw [u32_xor_even_toNat (g.A + 1 + d) (l &&& 1) (by omega)
                (by rcases hBit with h | h <;> rw [h] <;> rfl)]
              omega
            rcases hBit with hb0 | hb1
            · have hM : mapLit l = base0 + 2 * d := by
                rw [hLRec, hb0, hMapGate d hdLt 0 rfl]; simp
              refine ⟨by omega, .bin eA .and eB, ?_, ?_⟩
              · rw [hM, CircuitLib.RadixTree.radixTree_get?_insert_ne n1 _ (by omega)
                  (by omega) (by omega)]
                exact hG1
              · change (BVProgInit.BVExpr.eval assign eA &&& BVProgInit.BVExpr.eval assign eB) =
                  BitVec.ofBool (g.evalLit ρ l)
                rw [hEvA, hEvB, show g.evalLit ρ l = (g.evalLit ρ la && g.evalLit ρ lb) by
                  change (g.evalNode ρ (l >>> 1).toNat ^^ ((l &&& 1) != 0)) = _
                  rw [hVarEq, hEvNode, hb0]; simp]
                cases g.evalLit ρ la <;> cases g.evalLit ρ lb <;> rfl
            · have hM : mapLit l = base0 + 2 * d + 1 := by
                rw [hLRec, hb1, hMapGate d hdLt 1 rfl]; rfl
              refine ⟨by omega, .un .not (.bin eA .and eB), ?_, ?_⟩
              · rw [hM]; exact CircuitLib.RadixTree.radixTree_get?_insert_same n1 _ (by omega)
              · change ~~~(BVProgInit.BVExpr.eval assign eA &&& BVProgInit.BVExpr.eval assign eB) =
                  BitVec.ofBool (g.evalLit ρ l)
                rw [hEvA, hEvB, show g.evalLit ρ l = !(g.evalLit ρ la && g.evalLit ρ lb) by
                  change (g.evalNode ρ (l >>> 1).toNat ^^ ((l &&& 1) != 0)) = _
                  rw [hVarEq, hEvNode, hb1]; simp]
                cases g.evalLit ρ la <;> cases g.evalLit ρ lb <;> rfl
        have hP' : BVProgInit.parseNodes vars cwords (2 * rest.length) (base0 + 2 * (d + 1)) n2
            (emitGateNodesAux mapLit (base0 + 2 * (d + 1)) rest) = some (nodes', []) := by
          simpa [n2, show base0 + 2 * d + 1 + 1 = base0 + 2 * (d + 1) by omega,
            show base0 + 2 * d + 2 = base0 + 2 * (d + 1) by omega] using hP
        have ⟨hPres, hRec⟩ := parseNodes_emitGateNodes_only assign vars cwords g hWf ρ mapLit
          base0 hMapGate (d + 1) rest n2 nodes' hRestDrop (by omega) hLim hInvNext hP'
        refine ⟨fun m hm => ?_, hRec⟩
        rw [hPres m (by omega),
          CircuitLib.RadixTree.radixTree_get?_insert_ne n1 _ (by omega) (by omega) (by omega),
          CircuitLib.RadixTree.radixTree_get?_insert_ne nodes _ (by omega) (by omega) (by omega)]

private theorem parseNodes_emitOutChain_only (assign : BVProgInit.Assignment)
    (vars : BVProgInit.BinTree BVProgInit.VarEntry) (cwords : BVProgInit.BinTree Nat)
    (mapLit : UInt32 → Nat) (evalLitFn : UInt32 → Bool) :
    ∀ (outs : List UInt32) (accNode accW nextIdx : Nat)
      (nodes nodes' : BVProgInit.BinTree BVProgInit.ProgNode) (accE : BVProgInit.BVExpr accW),
      accNode < nextIdx →
      nextIdx + outs.length < BVProgInit.u32Bound →
      nodes.get? accNode = some (.bv accW accE) →
      (∀ l ∈ outs, mapLit l < nextIdx ∧ NodeHasVal assign nodes (mapLit l) (evalLitFn l)) →
      let res := emitOutChainAux mapLit accNode accW nextIdx outs
      BVProgInit.parseNodes vars cwords outs.length nextIdx nodes res.1 = some (nodes', []) →
      (∀ m < nextIdx, nodes'.get? m = nodes.get? m) ∧
      res.2.1 < res.2.2 ∧
      ∃ finE : BVProgInit.BVExpr (accW + outs.length),
        nodes'.get? res.2.1 = some (.bv (accW + outs.length) finE) ∧
        (∀ b < accW, (BVProgInit.BVExpr.eval assign finE).getLsbD b =
          (BVProgInit.BVExpr.eval assign accE).getLsbD b) ∧
        (∀ (k : Nat) (hk : k < outs.length),
          (BVProgInit.BVExpr.eval assign finE).getLsbD (accW + k) = evalLitFn (outs[k]'hk))
  | [], accNode, accW, nextIdx, nodes, nodes', accE, hAccLt, _, hGetAcc, _, hP => by
    simp only [emitOutChainAux, List.length_nil, BVProgInit.parseNodes, Option.some.injEq,
      Prod.mk.injEq] at hP
    rcases hP with ⟨rfl, _⟩
    exact ⟨fun _ _ => rfl, hAccLt, accE, hGetAcc, fun _ _ => rfl, fun _ hk => by simp at hk⟩
  | l :: rest, accNode, accW, nextIdx, nodes, nodes', accE, hAccLt, hLim, hGetAcc, hOuts, hP => by
    have ⟨hMlLt, eL, hGetL, hEvL⟩ := hOuts l List.mem_cons_self
    dsimp only [emitOutChainAux] at hP ⊢
    rcases hCh : emitOutChainAux mapLit nextIdx (accW + 1) (nextIdx + 1) rest with
      ⟨restWs, finNode, finNext⟩
    rw [hCh] at hP
    simp only [List.cons_append, List.nil_append, List.length_cons] at hP
    unfold BVProgInit.parseNodes at hP
    cases hU : (BVProgInit.isU32 BVProgInit.opAppend && BVProgInit.isU32 (accW + 1) &&
        BVProgInit.isU32 (mapLit l) && BVProgInit.isU32 accNode && BVProgInit.isU32 0)
    · rw [hU] at hP; cases hP
    · rw [hU] at hP
      let appE : BVProgInit.BVExpr (accW + 1) := .append eL accE (by omega)
      have hDec := decodeNode_append1 vars cwords nodes accW (mapLit l) accNode eL accE
        hGetL hGetAcc
      rw [hDec] at hP; dsimp only at hP
      let n1 := nodes.insert nextIdx (.bv (accW + 1) appE)
      have hG1 : n1.get? nextIdx = some (.bv (accW + 1) appE) :=
        CircuitLib.RadixTree.radixTree_get?_insert_same nodes _ (by omega)
      have hOutsR : ∀ x ∈ rest,
          mapLit x < nextIdx + 1 ∧ NodeHasVal assign n1 (mapLit x) (evalLitFn x) := by
        intro x hx
        have ⟨hMx, eX, hGX, hEvX⟩ := hOuts x (List.mem_cons_of_mem l hx)
        refine ⟨by omega, eX, ?_, hEvX⟩
        rw [CircuitLib.RadixTree.radixTree_get?_insert_ne nodes _ (by omega) (by omega) (by omega)]
        exact hGX
      have hLim' : nextIdx + (rest.length + 1) < BVProgInit.u32Bound := by
        simpa [List.length_cons] using hLim
      have hRec := parseNodes_emitOutChain_only assign vars cwords mapLit evalLitFn
        rest nextIdx (accW + 1) (nextIdx + 1) n1 nodes' appE
        (by omega) (by omega) hG1 hOutsR (by rw [hCh]; exact hP)
      rw [hCh] at hRec
      rcases hRec with ⟨hPres, hFinLt, finE, hGetFin, hLow, hHi⟩
      have hW : accW + 1 + rest.length = accW + (l :: rest).length := by
        simp only [List.length_cons]; omega
      have hCast : ∀ {m n : Nat} (heq : m = n) (e : BVProgInit.BVExpr m),
          BVProgInit.ProgNode.bv n (heq ▸ e) = BVProgInit.ProgNode.bv m e := by
        intro m n heq e; subst heq; rfl
      have hCastEv : ∀ {m n : Nat} (heq : m = n) (e : BVProgInit.BVExpr m) (b : Nat),
          (BVProgInit.BVExpr.eval assign (heq ▸ e)).getLsbD b =
            (BVProgInit.BVExpr.eval assign e).getLsbD b := by
        intro m n heq e b; subst heq; rfl
      refine ⟨fun m hm => ?_, hFinLt, hW ▸ finE, ?_, fun b hb => ?_, fun k hk => ?_⟩
      · rw [hPres m (by omega),
          CircuitLib.RadixTree.radixTree_get?_insert_ne nodes _ (by omega) (by omega) (by omega)]
      · rw [hCast hW finE]; exact hGetFin
      · rw [hCastEv hW finE b, hLow b (by omega)]
        have hEq1 : (BVProgInit.BVExpr.eval assign appE).getLsbD b =
            (BitVec.ofBool (evalLitFn l) ++ BVProgInit.BVExpr.eval assign accE).getLsbD b := by
          simp only [appE, BVProgInit.BVExpr.eval, hEvL]
          have hC : ∀ {p q : Nat} (hq : p = q) (v : BitVec p),
              (hq ▸ v).getLsbD b = v.getLsbD b := by
            intro p q hq v; subst hq; rfl
          exact hC _ _
        rw [hEq1, bv_append_getLsbD_lo _ _ hb]
      · cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hCastEv hW finE accW, hLow accW (by omega)]
          have hEq1 : (BVProgInit.BVExpr.eval assign appE).getLsbD accW =
              (BitVec.ofBool (evalLitFn l) ++ BVProgInit.BVExpr.eval assign accE).getLsbD accW := by
            simp only [appE, BVProgInit.BVExpr.eval, hEvL]
            have hC : ∀ {p q : Nat} (hq : p = q) (v : BitVec p),
                (hq ▸ v).getLsbD accW = v.getLsbD accW := by
              intro p q hq v; subst hq; rfl
            exact hC _ _
          rw [hEq1, bv_append_getLsbD_hi _ _ (Nat.le_refl _), Nat.sub_self]
          cases evalLitFn l <;> rfl
        | succ k' =>
          simp only [List.getElem_cons_succ, show accW + (k' + 1) = (accW + 1) + k' by omega]
          rw [hCastEv hW finE ((accW + 1) + k')]
          exact hHi k' (by simp at hk; omega)

private theorem piInv_of_emitPiNodes (assign : BVProgInit.Assignment) (nI : Nat)
    (nd0 ndPi : BVProgInit.BinTree BVProgInit.ProgNode)
    (hNd0 : nd0.get? 0 = some (.bv 1 (.const 0#1)) ∧ nd0.get? 1 = some (.bv 1 (.const 1#1)))
    (hPresPi : ∀ m < 2, ndPi.get? m = nd0.get? m)
    (hPiVals : ∀ j, 0 ≤ j → j < nI →
      NodeHasVal assign ndPi (2 + 2 * j) (ivOfAssign assign j) ∧
      NodeHasVal assign ndPi (2 + 2 * j + 1) (!(ivOfAssign assign j)))
    (g : AigerSeq) (hLg : g.L = 0) (hIg : g.I = nI) (ρ : Nat → Bool)
    (hρ : ∀ k, 1 ≤ k → k ≤ g.I → ρ k = ivOfAssign assign (k - 1))
    (mp : UInt32 → Nat)
    (hMp : ∀ l : UInt32, (l >>> 1).toNat < g.I + 1 → mp l = l.toNat)
    (l : UInt32) (hl : (l >>> 1).toNat < g.toAig.A + 1 + 0) :
    mp l < 2 * (nI + 1) ∧ NodeHasVal assign ndPi (mp l) (g.toAig.evalLit ρ l) := by
  have hAt : (l >>> 1).toNat < nI + 1 := by
    simp only [AigerSeq.toAig, hLg, Nat.add_zero] at hl; omega
  have hSh := u32_shr1_toNat l; have hMod := u32_and1_toNat l
  rw [hMp l (by omega)]
  refine ⟨by omega, ?_⟩
  by_cases hv0 : l.toNat / 2 = 0
  · rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
    · have hl0 : l = 0 := u32_eq_of_toNat (by change l.toNat = 0; omega)
      subst hl0; change NodeHasVal assign ndPi 0 (g.toAig.evalLit ρ 0)
      exact ⟨.const 0#1, by rw [hPresPi 0 (by omega), hNd0.1],
        by simp [BVProgInit.BVExpr.eval, Bitblast.Ref.Aig.evalLit, Bitblast.Ref.Aig.evalNode_zero]⟩
    · have hl1 : l = 1 := u32_eq_of_toNat (by change l.toNat = 1; omega)
      subst hl1; change NodeHasVal assign ndPi 1 (g.toAig.evalLit ρ 1)
      exact ⟨.const 1#1, by rw [hPresPi 1 (by omega), hNd0.2],
        by simp [BVProgInit.BVExpr.eval, Bitblast.Ref.Aig.evalLit, Bitblast.Ref.Aig.evalNode_zero]⟩
  · have ⟨hEven, hOdd⟩ := hPiVals (l.toNat / 2 - 1) (Nat.zero_le _) (by omega)
    have hEvNd : g.toAig.evalNode ρ (l >>> 1).toNat = ivOfAssign assign (l.toNat / 2 - 1) := by
      rw [Bitblast.Ref.Aig.evalNode_atom g.toAig ρ (by omega)
        (by simp [AigerSeq.toAig, hLg]; omega), hSh]
      exact hρ (l.toNat / 2) (by omega) (by omega)
    rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
    · have hB0 : ((l &&& 1) != 0) = false := by
        rw [u32_eq_of_toNat (a := l &&& 1) (b := 0) (by change (l &&& 1).toNat = 0; omega)]; rfl
      rw [show l.toNat = 2 + 2 * (l.toNat / 2 - 1) by omega,
        Bitblast.Ref.Aig.evalLit, hEvNd, hB0, Bool.xor_false]
      exact hEven
    · have hB1 : ((l &&& 1) != 0) = true := by
        rw [u32_eq_of_toNat (a := l &&& 1) (b := 1) (by change (l &&& 1).toNat = 1; omega)]; rfl
      rw [show l.toNat = 2 + 2 * (l.toNat / 2 - 1) + 1 by omega,
        Bitblast.Ref.Aig.evalLit, hEvNd, hB1, Bool.xor_true]
      exact hOdd

/-- **Combinational Equivalence → `BVP1` UNSAT (`bvp1_unsat_of_encodeAigPair_evalComb_eq`,
`<= std3`):**
Exact converse of `AigToBvp1.evalComb_eq_of_encodeAigPairToBvp1_unsat`: whenever well-formed
combinational (`L = 0`) AIGs `(gA, gB)` evaluate identically on every input valuation, the
canonical `BVP1` word stream produced by `encodeAigPairToBvp1 gA gB` parses to an UNSAT formula. -/
theorem bvp1_unsat_of_encodeAigPair_evalComb_eq {gA gB : AigerSeq} {ws : List Nat}
    (hWfA : gA.Wf) (hWfB : gB.Wf)
    (hEnc : encodeAigPairToBvp1 gA gB = some ws)
    (hEq : ∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv)
    {prog : BVProgInit.BVLogicalExpr}
    (hParse : BVProgInit.parseWords ws = some prog) :
    prog.Unsat := by
  intro assign
  let iv := ivOfAssign assign
  unfold encodeAigPairToBvp1 at hEnc
  split at hEnc
  · cases hEnc
  · next hCond =>
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, not_or,
      Decidable.not_not, Nat.not_lt] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hLA, hLB⟩, hI⟩, hO⟩, hOne0⟩, hOle128⟩, hOutSzA⟩, hOutSzB⟩,
      hAndSzA⟩, hAndSzB⟩
    dsimp only at hEnc
    rcases hOutsA : gA.outs.toList with _ | ⟨lA0, restA⟩
    · rw [hOutsA] at hEnc; cases hEnc
    · rcases hOutsB : gB.outs.toList with _ | ⟨lB0, restB⟩
      · rw [hOutsA, hOutsB] at hEnc; cases hEnc
      · rw [hOutsA, hOutsB] at hEnc; dsimp only at hEnc
        let nI := gA.I
        let baseA := 2 * (nI + 1)
        let baseB := baseA + 2 * gA.A
        let baseOutA := baseB + 2 * gB.A
        let mapA : UInt32 → Nat := fun l => l.toNat
        let mapB : UInt32 → Nat := rightLitNode nI gA.A
        rcases hChA : emitOutChainAux mapA (mapA lA0) 1 baseOutA restA with
          ⟨wsOutA, lhsNode, next1⟩
        rcases hChB : emitOutChainAux mapB (mapB lB0) 1 next1 restB with
          ⟨wsOutB, rhsNode, next2⟩
        rw [hChA, hChB] at hEnc; dsimp only at hEnc
        split at hEnc
        · cases hEnc
        · next hLim =>
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hLim
          rcases hLim with ⟨hNodesU, hIU⟩
          simp only [Option.some.injEq] at hEnc
          subst hEnc
          have hLenA := emitOutChainAux_len mapA (mapA lA0) 1 baseOutA restA
          rw [hChA] at hLenA; dsimp only at hLenA
          obtain ⟨hLenA1, hNext1⟩ := hLenA
          have hLenB := emitOutChainAux_len mapB (mapB lB0) 1 next1 restB
          rw [hChB] at hLenB; dsimp only at hLenB
          obtain ⟨hLenB1, hNext2⟩ := hLenB
          have hBaseA : baseA = 2 * (nI + 1) := rfl
          have hBaseB : baseB = baseA + 2 * gA.A := rfl
          have hBaseOutA : baseOutA = baseB + 2 * gB.A := rfl
          have hASzA : gA.toAig.nodes.size = gA.A := hAndSzA
          have hASzB : gB.toAig.nodes.size = gB.A := hAndSzB
          have hRestALen : 1 + restA.length = gA.O := by
            have := congrArg List.length hOutsA; simp at this; omega
          have hRestBLen : 1 + restB.length = gB.O := by
            have := congrArg List.length hOutsB; simp at this; omega
          -- Unwrap `parseWords`
          unfold BVProgInit.parseWords at hParse
          simp only [List.cons_append, List.nil_append, List.append_assoc] at hParse
          split at hParse
          · rcases hPV : BVProgInit.parseVars nI 0 .empty
              (emitVarTableAux nI 0 ++ (0 :: 1 :: _)) with _ | ⟨vars, rest1⟩
            · rw [hPV] at hParse; cases hParse
            · rw [hPV] at hParse
              have ⟨hR1, hVarsGet⟩ := parseVars_emitVarTable_only nI 0 .empty vars _ rest1
                (by omega) (fun _ h => absurd h (Nat.not_lt_zero _)) hPV
              subst hR1
              simp only [BVProgInit.parseCwords, BVProgInit.isU32,
                show Nat.blt 0 BVProgInit.u32Bound = true by decide,
                show Nat.blt 1 BVProgInit.u32Bound = true by decide] at hParse
              let cw := ((BVProgInit.RadixTree.empty.insert 0 0).insert 1 1)
              rcases hPN : BVProgInit.parseNodes vars cw (next2 + 2) 0 .empty _ with
                _ | ⟨nodesFin, tailRem⟩
              · rw [hPN] at hParse; cases hParse
              · rw [hPN] at hParse
                cases tailRem with
                | cons _ _ => cases hParse
                | nil =>
                  -- Split `parseNodes` into 6 clean segments
                  have hSplit1 := parseNodes_split vars cw 2 next2 0 .empty nodesFin
                    [BVProgInit.opConst, 1, 0, 0, 0, BVProgInit.opConst, 1, 1, 0, 0] _ []
                    rfl (by simpa [Nat.add_comm, List.cons_append, List.nil_append,
                      List.append_assoc] using hPN)
                  obtain ⟨nd0, hP0, hP1⟩ := hSplit1
                  have hNd0_0 : nd0.get? 0 = some (.bv 1 (.const 0#1)) ∧
                      nd0.get? 1 = some (.bv 1 (.const 1#1)) := by
                    have hC0 : cw.get? 0 = some 0 := by
                      rw [CircuitLib.RadixTree.radixTree_get?_insert_ne _ _ (by decide)
                        (by decide) (by decide),
                        CircuitLib.RadixTree.radixTree_get?_insert_same _ _ (by decide)]
                    have hC1 : cw.get? 1 = some 1 :=
                      CircuitLib.RadixTree.radixTree_get?_insert_same _ _ (by decide)
                    have hU0 : (BVProgInit.isU32 BVProgInit.opConst && BVProgInit.isU32 1 &&
                        BVProgInit.isU32 0 && BVProgInit.isU32 0 && BVProgInit.isU32 0) = true :=
                      by decide
                    have hU1 : (BVProgInit.isU32 BVProgInit.opConst && BVProgInit.isU32 1 &&
                        BVProgInit.isU32 1 && BVProgInit.isU32 0 && BVProgInit.isU32 0) = true :=
                      by decide
                    unfold BVProgInit.parseNodes at hP0
                    rw [hU0, decodeNode_const1 vars cw .empty 0 0 hC0] at hP0; dsimp only at hP0
                    unfold BVProgInit.parseNodes at hP0
                    rw [hU1, decodeNode_const1 vars cw _ 1 1 hC1] at hP0
                    simp only [BVProgInit.parseNodes, Option.some.injEq, Prod.mk.injEq] at hP0
                    rcases hP0 with ⟨rfl, _⟩
                    exact ⟨by rw [CircuitLib.RadixTree.radixTree_get?_insert_ne _ _ (by decide)
                        (by decide) (by decide),
                        CircuitLib.RadixTree.radixTree_get?_insert_same _ _ (by decide)],
                      CircuitLib.RadixTree.radixTree_get?_insert_same _ _ (by decide)⟩
                  have hSplit2 := parseNodes_split vars cw (2 * nI) (next2 - 2 * nI) 2 nd0 nodesFin
                    (emitPiNodesAux nI 0) _ [] (emitPiNodesAux_len nI 0)
                    (by rw [show 2 * nI + (next2 - 2 * nI) = next2 by omega]
                        simpa [List.append_assoc] using hP1)
                  obtain ⟨ndPi, hPPi, hP2⟩ := hSplit2
                  have ⟨hPresPi, hPiVals⟩ := parseNodes_emitPiNodes_only assign vars cw nI 0 nd0
                    ndPi (by omega) (by simpa using hVarsGet) (by simpa using hPPi)
                  rw [show 2 + 2 * nI = baseA by omega] at hP2
                  have hSplit3 := parseNodes_split vars cw (2 * gA.ands.toList.length)
                    (next2 - 2 * nI - 2 * gA.A) baseA ndPi nodesFin
                    (emitGateNodesAux mapA baseA gA.ands.toList) _ []
                    (emitGateNodesAux_len mapA baseA gA.ands.toList)
                    (by rw [show 2 * gA.ands.toList.length + (next2 - 2 * nI - 2 * gA.A) =
                            next2 - 2 * nI by simp; omega]
                        simpa [List.append_assoc] using hP2)
                  obtain ⟨ndA, hPA, hP3⟩ := hSplit3
                  let ρA := AigerSeq.aigEnv (fun i : Fin gA.I => iv i.val) (Bits.zero gA.L)
                  let ρB := AigerSeq.aigEnv (fun i : Fin gB.I => iv i.val) (Bits.zero gB.L)
                  have hWfAigA : gA.toAig.Wf := fun j hj => by
                    have hS := hWfA.ands_wf j hj
                    simp only [AigerSeq.toAig]; exact ⟨hS.1, hS.2.1⟩
                  have hWfAigB : gB.toAig.Wf := fun j hj => by
                    have hS := hWfB.ands_wf j hj
                    simp only [AigerSeq.toAig]; exact ⟨hS.1, hS.2.1⟩
                  have hρA : ∀ k, 1 ≤ k → k ≤ gA.I → ρA k = iv (k - 1) := fun k h1 h2 => by
                    simp [ρA, AigerSeq.aigEnv, h1, h2]
                  have hρB : ∀ k, 1 ≤ k → k ≤ gB.I → ρB k = iv (k - 1) := fun k h1 h2 => by
                    simp [ρB, AigerSeq.aigEnv, h1, h2]
                  have hMapAGate : ∀ (k : Nat) (hk : k < gA.toAig.nodes.size) (bit : UInt32),
                      (bit &&& 1) = bit →
                      mapA (UInt32.ofNat (2 * (gA.toAig.A + 1 + k)) ^^^ bit) =
                        baseA + 2 * k + bit.toNat := by
                    intro k hk bit hbit
                    dsimp [mapA, baseA, AigerSeq.toAig] at hk ⊢
                    rw [u32_xor_even_toNat (gA.I + gA.L + 1 + k) bit
                      (by unfold BVProgInit.u32Bound at hNodesU; omega) hbit]
                    omega
                  have hGateA := parseNodes_emitGateNodes_only assign vars cw gA.toAig hWfAigA ρA
                    mapA baseA hMapAGate 0 gA.ands.toList ndPi ndA rfl (Nat.zero_le _)
                    (by omega)
                    (piInv_of_emitPiNodes assign nI nd0 ndPi hNd0_0
                      (fun m hm => hPresPi m (by omega))
                      (fun j h1 h2 => hPiVals j h1 (by omega))
                      gA hLA rfl ρA hρA mapA fun _ _ => rfl)
                    (by simpa [Nat.mul_zero, Nat.add_zero] using hPA)
                  have ⟨hPresA, hValsA⟩ := hGateA
                  rw [show baseA + 2 * gA.ands.toList.length = baseB by simp; omega] at hP3
                  have hSplit4 := parseNodes_split vars cw (2 * gB.ands.toList.length)
                    (restA.length + restB.length + 2) baseB ndA nodesFin
                    (emitGateNodesAux mapB baseB gB.ands.toList) _ []
                    (emitGateNodesAux_len mapB baseB gB.ands.toList)
                    (by rw [show 2 * gB.ands.toList.length + (restA.length + restB.length + 2) =
                            next2 - 2 * nI - 2 * gA.A by simp; omega]
                        simpa [List.append_assoc, mapB, baseB, baseA, nI, Nat.add_comm] using hP3)
                  obtain ⟨ndB, hPB, hP4⟩ := hSplit4
                  have hMapBGate : ∀ (k : Nat) (hk : k < gB.toAig.nodes.size) (bit : UInt32),
                      (bit &&& 1) = bit →
                      mapB (UInt32.ofNat (2 * (gB.toAig.A + 1 + k)) ^^^ bit) =
                        baseB + 2 * k + bit.toNat := by
                    intro k hk bit hbit
                    dsimp [mapB, rightLitNode, baseB, baseA, AigerSeq.toAig] at hk ⊢
                    have hV := u32_xor_even_toNat (gB.I + gB.L + 1 + k) bit
                      (by unfold BVProgInit.u32Bound at hNodesU; omega) hbit
                    rw [hV]
                    have hGe : ¬ (2 * (gB.I + gB.L + 1 + k) + bit.toNat < 2 * (nI + 1)) := by omega
                    simp only [hGe, ↓reduceIte]; omega
                  have hPiInvB : ∀ l : UInt32, (l >>> 1).toNat < gB.toAig.A + 1 + 0 →
                      mapB l < baseB ∧ NodeHasVal assign ndA (mapB l) (gB.toAig.evalLit ρB l) := by
                    intro l hl
                    have hMp : ∀ l' : UInt32, (l' >>> 1).toNat < gB.I + 1 → mapB l' = l'.toNat := by
                      intro l' hl'
                      have hSh : (l' >>> 1).toNat = l'.toNat / 2 := by
                        rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl,
                          Nat.shiftRight_eq_div_pow]
                      dsimp [mapB, rightLitNode]
                      have hLt2 : l'.toNat < 2 * (nI + 1) := by omega
                      simp only [hLt2, ↓reduceIte]
                    have ⟨hML, eL, hGL, hEvL⟩ := piInv_of_emitPiNodes assign nI nd0 ndPi hNd0_0
                      (fun m hm => hPresPi m (by omega))
                      (fun j h1 h2 => hPiVals j h1 (by omega))
                      gB hLB hI.symm ρB hρB mapB hMp l hl
                    refine ⟨by omega, eL, ?_, hEvL⟩
                    rw [hPresA (mapB l) (by omega)]; exact hGL
                  have hGateB := parseNodes_emitGateNodes_only assign vars cw gB.toAig hWfAigB ρB
                    mapB baseB hMapBGate 0 gB.ands.toList ndA ndB rfl (Nat.zero_le _)
                    (by omega) hPiInvB
                    (by simpa [Nat.mul_zero, Nat.add_zero] using hPB)
                  have ⟨hPresB, hValsB⟩ := hGateB
                  rw [show baseB + 2 * gB.ands.toList.length = baseOutA by simp; omega] at hP4
                  have hSplit5 := parseNodes_split vars cw restA.length (restB.length + 2)
                    baseOutA ndB nodesFin wsOutA _ [] hLenA1
                    (by rw [show restA.length + (restB.length + 2) =
                            restA.length + restB.length + 2 by omega]
                        simpa [List.append_assoc] using hP4)
                  obtain ⟨ndOutA, hPOutA, hP5⟩ := hSplit5
                  rw [show baseOutA + restA.length = next1 by omega] at hP5
                  have hSplit6 := parseNodes_split vars cw restB.length 2 next1 ndOutA nodesFin
                    wsOutB _ [] hLenB1 (by simpa [List.append_assoc] using hP5)
                  obtain ⟨ndOutB, hPOutB, hPTail⟩ := hSplit6
                  -- Bound & evaluate outputs of `gA` and `gB`
                  have hOutMem : ∀ (g : AigerSeq) (hWfg : g.Wf) (hLg : g.L = 0)
                      (l : UInt32), l ∈ g.outs.toList →
                      (l >>> 1).toNat < g.toAig.A + 1 + g.toAig.nodes.size := by
                    intro g hWfg hLg l hl
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
                    have hj' : j < g.outs.size := by simpa using hj
                    have hB := hWfg.outs_bd j hj'
                    have hSh := u32_shr1_toNat (g.outs[j]'hj')
                    simp only [AigerSeq.toAig, AigerSeq.M, hWfg.ands_sz, hLg, Nat.add_zero] at hB ⊢
                    simpa using (show (g.outs[j]'hj' >>> 1).toNat < g.I + 1 + g.A by omega)
                  have hOutMemA : ∀ l ∈ lA0 :: restA,
                      (l >>> 1).toNat < gA.toAig.A + 1 + gA.toAig.nodes.size :=
                    fun l hl => hOutMem gA hWfA hLA l (hOutsA ▸ hl)
                  have hOutMemB : ∀ l ∈ lB0 :: restB,
                      (l >>> 1).toNat < gB.toAig.A + 1 + gB.toAig.nodes.size :=
                    fun l hl => hOutMem gB hWfB hLB l (hOutsB ▸ hl)
                  have ⟨hLA0Lt, eA0, hGetA0, hEvA0⟩ := hValsA lA0 (hOutMemA lA0 List.mem_cons_self)
                  have hGetA0B : ndB.get? (mapA lA0) = some (.bv 1 eA0) := by
                    rw [hPresB _ (by omega)]; exact hGetA0
                  have hRestAInv : ∀ l ∈ restA, mapA l < baseOutA ∧
                      NodeHasVal assign ndB (mapA l) (gA.toAig.evalLit ρA l) := by
                    intro l hl
                    have ⟨hML, eL, hGL, hEvL⟩ := hValsA l (hOutMemA l (List.mem_cons_of_mem _ hl))
                    refine ⟨by omega, eL, ?_, hEvL⟩
                    rw [hPresB _ (by omega)]; exact hGL
                  have hOutARes := parseNodes_emitOutChain_only assign vars cw mapA
                    (fun l => gA.toAig.evalLit ρA l) restA (mapA lA0) 1 baseOutA ndB ndOutA eA0
                    (by omega) (by omega) hGetA0B hRestAInv
                    (by rw [hChA]; exact hPOutA)
                  rw [hChA] at hOutARes
                  rcases hOutARes with ⟨hPresOA, hLhsLt, finEA, hGetLhs, hLhsLow, hLhsHi⟩
                  have ⟨hLB0Lt, eB0, hGetB0, hEvB0⟩ := hValsB lB0 (hOutMemB lB0 List.mem_cons_self)
                  have hGetB0A : ndOutA.get? (mapB lB0) = some (.bv 1 eB0) := by
                    rw [hPresOA _ (by omega)]; exact hGetB0
                  have hRestBInv : ∀ l ∈ restB, mapB l < next1 ∧
                      NodeHasVal assign ndOutA (mapB l) (gB.toAig.evalLit ρB l) := by
                    intro l hl
                    have ⟨hML, eL, hGL, hEvL⟩ := hValsB l (hOutMemB l (List.mem_cons_of_mem _ hl))
                    refine ⟨by omega, eL, ?_, hEvL⟩
                    rw [hPresOA _ (by omega)]; exact hGL
                  have hOutBRes := parseNodes_emitOutChain_only assign vars cw mapB
                    (fun l => gB.toAig.evalLit ρB l) restB (mapB lB0) 1 next1 ndOutA ndOutB eB0
                    (by omega) (by omega) hGetB0A hRestBInv
                    (by rw [hChB]; exact hPOutB)
                  rw [hChB] at hOutBRes
                  rcases hOutBRes with ⟨hPresOB, hRhsLt, finEB, hGetRhs, hRhsLow, hRhsHi⟩
                  -- Tail: `opEq` + `opBNot`
                  have hW1 : 1 + restA.length = gA.O := hRestALen
                  have hW2 : 1 + restB.length = gA.O := by omega
                  let eA : BVProgInit.BVExpr gA.O := hW1 ▸ finEA
                  let eB : BVProgInit.BVExpr gA.O := hW2 ▸ finEB
                  have hCastN : ∀ {p q : Nat} (hq : p = q) (e : BVProgInit.BVExpr p),
                      BVProgInit.ProgNode.bv q (hq ▸ e) = BVProgInit.ProgNode.bv p e := by
                    intro p q hq e; subst hq; rfl
                  have hCastB : ∀ {p q : Nat} (hq : p = q) (e : BVProgInit.BVExpr p) (b : Nat),
                      (BVProgInit.BVExpr.eval assign (hq ▸ e)).getLsbD b =
                        (BVProgInit.BVExpr.eval assign e).getLsbD b := by
                    intro p q hq e b; subst hq; rfl
                  have hGetLhsFin : ndOutB.get? lhsNode = some (.bv gA.O eA) := by
                    rw [hPresOB _ hLhsLt, hCastN hW1 finEA]; exact hGetLhs
                  have hGetRhsFin : ndOutB.get? rhsNode = some (.bv gA.O eB) := by
                    rw [hCastN hW2 finEB]; exact hGetRhs
                  have hPTail' : BVProgInit.parseNodes vars cw 2 next2 ndOutB
                      [BVProgInit.opEq, 1, lhsNode, rhsNode, 0,
                       BVProgInit.opBNot, 1, next2, 0, 0] = some (nodesFin, []) := by
                    simpa [show next1 + restB.length = next2 by omega] using hPTail
                  have hDecEq := decodeNode_eq vars cw ndOutB gA.O lhsNode rhsNode eA eB
                    hGetLhsFin hGetRhsFin
                  let ndEq := ndOutB.insert next2 (.bool (.literal (.bin eA .eq eB)))
                  have hGEq : ndEq.get? next2 = some (.bool (.literal (.bin eA .eq eB))) :=
                    CircuitLib.RadixTree.radixTree_get?_insert_same ndOutB _ (by omega)
                  have hDecNot := decodeNode_bnot vars cw ndEq next2
                    (.literal (.bin eA .eq eB)) hGEq
                  cases hUT1 : (BVProgInit.isU32 BVProgInit.opEq && BVProgInit.isU32 1 &&
                      BVProgInit.isU32 lhsNode && BVProgInit.isU32 rhsNode && BVProgInit.isU32 0)
                  · simp only [BVProgInit.parseNodes, hUT1] at hPTail'; cases hPTail'
                  · cases hUT2 : (BVProgInit.isU32 BVProgInit.opBNot && BVProgInit.isU32 1 &&
                        BVProgInit.isU32 next2 && BVProgInit.isU32 0 && BVProgInit.isU32 0)
                    · simp only [BVProgInit.parseNodes, hUT1, hDecEq, hUT2] at hPTail'
                      cases hPTail'
                    · simp only [BVProgInit.parseNodes, hUT1, hDecEq, hUT2] at hPTail'
                      change (match BVProgInit.decodeNode vars cw ndEq BVProgInit.opBNot 1
                          next2 0 0 with
                        | some node => some (ndEq.insert (next2 + 1) node, [])
                        | none => none) = some (nodesFin, []) at hPTail'
                      rw [hDecNot] at hPTail'
                      simp only [Option.some.injEq, Prod.mk.injEq] at hPTail'
                      rcases hPTail' with ⟨rfl, _⟩
                      have hRootGet : (ndEq.insert (next2 + 1)
                          (.bool (.not (.literal (.bin eA .eq eB))))).get? (next2 + 1) =
                          some (.bool (.not (.literal (.bin eA .eq eB)))) :=
                        CircuitLib.RadixTree.radixTree_get?_insert_same ndEq _ (by omega)
                      dsimp only at hParse
                      rw [hRootGet] at hParse
                      cases Option.some.inj hParse
                      simp only [BVProgInit.BVLogicalExpr.eval, BVProgInit.BVPred.eval,
                        BVProgInit.BVBinPred.eval, Bool.not_eq_false', beq_iff_eq]
                      apply BitVec.eq_of_getLsbD_eq
                      intro k hk
                      have hCombAt : ∀ (g : AigerSeq) (ρ : Nat → Bool) (k : Nat),
                          ρ = AigerSeq.aigEnv (fun i : Fin g.I => iv i.val) (Bits.zero g.L) →
                          k < g.O → g.outs.size = g.O →
                          (g.evalComb iv).getD k false = g.toAig.evalLit ρ (g.outs.getD k 0) := by
                        intro g ρ k hρ hk hSz
                        have hkl : k < (g.evalComb iv).length := by simp [AigerSeq.evalComb, hk]
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl,
                          Option.getD_some, hρ]; simp [AigerSeq.evalComb, AigerSeq.evalLit]
                      have hOutAt : ∀ (g : AigerSeq) (ρ : Nat → Bool) (l0 : UInt32)
                          (rest : List UInt32) (hOuts : g.outs.toList = l0 :: rest)
                          (hSz : g.outs.size = g.O) (w : Nat) (hOw : w = g.O)
                          (hW : 1 + rest.length = w)
                          (finE : BVProgInit.BVExpr (1 + rest.length))
                          (e0 : BVProgInit.BVExpr 1),
                          BVProgInit.BVExpr.eval assign e0 = BitVec.ofBool (g.toAig.evalLit ρ l0) →
                          (∀ b < 1, (BVProgInit.BVExpr.eval assign finE).getLsbD b =
                            (BVProgInit.BVExpr.eval assign e0).getLsbD b) →
                          (∀ j (hj : j < rest.length),
                            (BVProgInit.BVExpr.eval assign finE).getLsbD (1 + j) =
                              g.toAig.evalLit ρ (rest[j]'hj)) →
                          ∀ b < w, (BVProgInit.BVExpr.eval assign (hW ▸ finE)).getLsbD b =
                            g.toAig.evalLit ρ (g.outs.getD b 0) := by
                        intro g ρ l0 rest hOuts hSz w hOw hW finE e0 hE0 hLo hHi b hb
                        have hb' : b < g.outs.size := by omega
                        have hGetD : g.outs.getD b 0 = (l0 :: rest)[b]'(by simp; omega) := by
                          simp only [Array.getD, hb', ↓reduceDIte]; change g.outs[b]'hb' = _
                          have h1 : g.outs[b]'hb' = g.outs.toList[b]'(by simpa using hb') := rfl
                          rw [h1]; simp [hOuts]
                        rw [hGetD, hCastB hW finE b]
                        cases b with
                        | zero =>
                          simp only [List.getElem_cons_zero]
                          rw [hLo 0 (by decide), hE0]; cases g.toAig.evalLit ρ l0 <;> rfl
                        | succ b' =>
                          simp only [List.getElem_cons_succ]
                          rw [show (BVProgInit.BVExpr.eval assign finE).getLsbD (b' + 1) =
                            (BVProgInit.BVExpr.eval assign finE).getLsbD (1 + b') from
                            congrArg _ (by omega)]
                          exact hHi b' (by omega)
                      have hEqK : (gA.evalComb iv).getD k false =
                          (gB.evalComb iv).getD k false := by rw [hEq iv]
                      rw [hCombAt gA ρA k rfl hk hOutSzA,
                        hCombAt gB ρB k rfl (by omega) hOutSzB] at hEqK
                      rw [hOutAt gA ρA lA0 restA hOutsA hOutSzA gA.O rfl hW1 finEA eA0 hEvA0
                            hLhsLow hLhsHi k hk,
                        hOutAt gB ρB lB0 restB hOutsB hOutSzB gA.O hO hW2 finEB eB0 hEvB0
                            hRhsLow hRhsHi k hk, hEqK]
          · cases hParse

private theorem bvp1_unsat_of_fast_and_combEq {gA gB : AigerSeq} {bvpSb : SizedBytes}
    (hWA : gA.Wf) (hWB : gB.Wf)
    (hBvpLen : Nat.blt (8 * bvpSb.len) 4294967296 = true)
    (hEncBvp : encodeAigPairToBvp1SbFast gA gB = some bvpSb)
    (hCombEq : ∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv) :
    ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse bvpSb.toList = some prog → prog.Unsat := by
  obtain ⟨ws, hE, hSbEq⟩ := encodeAigPairToBvp1SbFast_sound hEncBvp hBvpLen
  subst hSbEq
  obtain ⟨prog0, hParse0, _⟩ := evalComb_eq_of_encodeAigPairToBvp1_unsat hWA hWB hE
  have hPos : 0 < (sizedInputs #[⟨4 * ws.length, bvWordsEncodeSplit ws⟩]).size := by
    simp [sizedInputs]
  have hToList : (SizedBytes.mk (4 * ws.length) (bvWordsEncodeSplit ws)).toList =
      BVProgInit.wordsToBytesLE ws := by
    simpa [sizedInputs] using
      sizedInputs_wordsToBytesLE ws (bvWordsEncodeSplit ws) (parseWords_allU32 hParse0) rfl hPos
  intro prog hParse
  rw [hToList, parseInit_wordsToBytesLE hParse0] at hParse
  cases Option.some.inj hParse
  exact bvp1_unsat_of_encodeAigPair_evalComb_eq hWA hWB hE hCombEq hParse0

/-- **End-to-End ARiSCA `spec = 1` → `LiveMulCutSbBundle.hArisca` Bridge
(`bvp1_unsat_of_ariscaSpec1_fast`, `<= std3`):**
Combines two verified `ariscaProc` (`spec = 1`, signed multiplier) postconditions on `(gA, gB)`
(encoded via Karatsuba-fast `encodeAigerSeqSizedFast`) with `encodeAigPairToBvp1SbFast gA gB =
some bvpSb` directly into `∀ prog, BVProgInit.parse bvpSb.toList = some prog → prog.Unsat`,
discharging `LiveMulCutSbBundle.hArisca` without external Wasm solvers or kernel byte decoding! -/
theorem bvp1_unsat_of_ariscaSpec1_fast {workG workI : Nat}
    {gA gB : AigerSeq} {aigSbG artSbG aigSbI artSbI bvpSb : SizedBytes}
    {oG oI : NativeOutputs}
    (hWfA : checkCombAigerWf gA = true) (hWfB : checkCombAigerWf gB = true)
    (hI : gA.I = gB.I) (hO : gA.O = gB.O)
    (hOLt : gA.O < 2 ^ 32)
    (hAigGLen : Nat.blt (8 * aigSbG.len) 4294967296 = true)
    (hAigILen : Nat.blt (8 * aigSbI.len) 4294967296 = true)
    (hBvpLen : Nat.blt (8 * bvpSb.len) 4294967296 = true)
    (hEncG : encodeAigerSeqSizedFast gA = aigSbG)
    (hEncI : encodeAigerSeqSizedFast gB = aigSbI)
    (hEncBvp : encodeAigPairToBvp1SbFast gA gB = some bvpSb)
    (hArtLenG : 12 ≤ artSbG.len) (hArtLenI : 12 ≤ artSbI.len)
    (hSpecG : sbWord32 artSbG 2 = 1) (hSpecI : sbWord32 artSbI 2 = 1)
    (hPostG : NativeProc.post (ariscaProc workG) (sizedInputs #[aigSbG, artSbG])
      (NativeObs.mk 20#64 oG))
    (hPostI : NativeProc.post (ariscaProc workI) (sizedInputs #[aigSbI, artSbI])
      (NativeObs.mk 20#64 oI)) :
    ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse bvpSb.toList = some prog → prog.Unsat := by
  have ⟨hWA, hLA⟩ := checkCombAigerWf_sound hWfA
  have ⟨hWB, hLB⟩ := checkCombAigerWf_sound hWfB
  have hAigGT : aigSbG.toList = encodeAigerSeq gA :=
    (encodeAigerSeqSizedFast_valid_toList gA (hEncG ▸ hAigGLen)).2 |> fun h => hEncG ▸ h
  have hAigIT : aigSbI.toList = encodeAigerSeq gB :=
    (encodeAigerSeqSizedFast_valid_toList gB (hEncI ▸ hAigILen)).2 |> fun h => hEncI ▸ h
  have hCombEq : ∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv :=
    aigerSeq_evalComb_eq_of_ariscaSpec1_posts hWA hWB hLA hLB hI hO hOLt
      hAigGT hAigIT hArtLenG hArtLenI hSpecG hSpecI hPostG hPostI
  exact bvp1_unsat_of_fast_and_combEq hWA hWB hBvpLen hEncBvp hCombEq

/-- Remap primary-input variables `1 .. nI` via `invPerm` (`0`-based), leaving constant `0` and
internal AND-gate variables `> nI` untouched. -/
@[expose] def remapPiLit (nI : Nat) (invPerm : Array Nat) (l : UInt32) : UInt32 :=
  let v := (l >>> 1).toNat
  if Nat.ble 1 v && Nat.ble v nI then
    UInt32.ofNat (2 * (invPerm.getD (v - 1) 0 + 1)) ^^^ (l &&& 1)
  else l

/-- Remap one AND-gate input pair via `invPerm` and normalize `a' ≤ b'`. -/
@[expose] def remapAndPair (nI : Nat) (invPerm : Array Nat) (p : UInt32 × UInt32) :
    UInt32 × UInt32 :=
  let a' := remapPiLit nI invPerm p.1
  let b' := remapPiLit nI invPerm p.2
  if Nat.ble a'.toNat b'.toNat then (a', b') else (b', a')

/-- Canonicalize primary-input ordering of a combinational (`L = 0`) `AigerSeq` by applying
`invPerm` to every PI literal and re-sorting each AND gate's two inputs (`a' ≤ b'`). -/
@[expose] def permuteAigPis (invPerm : Array Nat) (g : AigerSeq) : AigerSeq :=
  { I := g.I, L := 0, O := g.O, A := g.A
  , latchNext := #[], latchReset := #[]
  , outs := g.outs.map (remapPiLit g.I invPerm)
  , ands := g.ands.map (remapAndPair g.I invPerm) }

/-- Tail-recursive kernel-fast equality checker for `gP.ands = g.ands.map (remapAndPair ...)`. -/
@[expose] def checkPermuteAndsGo (nI : Nat) (invPerm : Array Nat) :
    List (UInt32 × UInt32) → List (UInt32 × UInt32) → Bool
  | [], [] => true
  | p :: ps, q :: qs =>
    let r := remapAndPair nI invPerm p
    (r.1 == q.1) && (r.2 == q.2) && checkPermuteAndsGo nI invPerm ps qs
  | _, _ => false

/-- Kernel-fast `O(1)`-stack checker for `permuteAigPis invPerm g = gP`. -/
@[expose] def checkPermuteAigPis (invPerm : Array Nat) (g gP : AigerSeq) : Bool :=
  (gP.I == g.I) && (gP.L == 0) && (gP.O == g.O) && (gP.A == g.A) &&
  gP.latchNext.isEmpty && gP.latchReset.isEmpty &&
  (gP.outs.toList == g.outs.toList.map (remapPiLit g.I invPerm)) &&
  checkPermuteAndsGo g.I invPerm g.ands.toList gP.ands.toList

private theorem checkPermuteAndsGo_sound (nI : Nat) (invPerm : Array Nat) :
    ∀ (ps qs : List (UInt32 × UInt32)),
      checkPermuteAndsGo nI invPerm ps qs = true →
      ps.map (remapAndPair nI invPerm) = qs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [checkPermuteAndsGo] at h
  | _ :: _, [], h => by simp [checkPermuteAndsGo] at h
  | p :: ps, q :: qs, h => by
    simp only [checkPermuteAndsGo, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨h1, h2⟩, hRest⟩
    simp only [List.map_cons, checkPermuteAndsGo_sound nI invPerm ps qs hRest]
    exact congrArg (· :: qs) (Prod.ext h1 h2)

private theorem permuteAigPis_eq_of_check {invPerm : Array Nat} {g gP : AigerSeq}
    (h : checkPermuteAigPis invPerm g gP = true) :
    permuteAigPis invPerm g = gP := by
  unfold checkPermuteAigPis at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hI, hL⟩, hO⟩, hA⟩, hLn⟩, hLr⟩, hOuts⟩, hAnds⟩
  cases gP with
  | mk I L O A ln lr outs ands =>
    dsimp only at hI hL hO hA hLn hLr hOuts hAnds
    subst hI hL hO hA
    have hLnE : ln = #[] := Array.ext' (List.eq_nil_of_length_eq_zero (by simpa using hLn))
    have hLrE : lr = #[] := Array.ext' (List.eq_nil_of_length_eq_zero (by simpa using hLr))
    subst hLnE hLrE
    have hOutsE : g.outs.map (remapPiLit g.I invPerm) = outs := by
      apply Array.ext'; rw [Array.toList_map, ← hOuts]
    have hAndsE : g.ands.map (remapAndPair g.I invPerm) = ands := by
      apply Array.ext'; rw [Array.toList_map]
      exact checkPermuteAndsGo_sound g.I invPerm g.ands.toList ands.toList hAnds
    simp only [permuteAigPis, hOutsE, hAndsE]

/-- Kernel-fast check that `invPerm` maps `< n` into `< n` with left inverse `fwdPerm`. -/
@[expose] def checkPiPermInv (n : Nat) (fwdPerm invPerm : Array Nat) : Bool :=
  (List.range n).all fun i =>
    let j := invPerm.getD i 0
    Nat.blt j n && (fwdPerm.getD j 0 == i)

private theorem checkPiPermInv_sound {n : Nat} {fwdPerm invPerm : Array Nat}
    (h : checkPiPermInv n fwdPerm invPerm = true) :
    ∀ i < n, invPerm.getD i 0 < n ∧ fwdPerm.getD (invPerm.getD i 0) 0 = i := by
  intro i hi
  unfold checkPiPermInv at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  exact h i hi

private theorem remapPiLit_shift_and (nI : Nat) (invPerm : Array Nat) (l : UInt32)
    (hBnd : ∀ i < nI, invPerm.getD i 0 < nI) (h32 : 2 * nI + 1 < 2 ^ 32)
    (hLo : 1 ≤ (l >>> 1).toNat) (hHi : (l >>> 1).toNat ≤ nI) :
    ((remapPiLit nI invPerm l) >>> 1).toNat = invPerm.getD ((l >>> 1).toNat - 1) 0 + 1 ∧
    ((remapPiLit nI invPerm l) &&& 1) = (l &&& 1) := by
  unfold remapPiLit
  have hCond : (Nat.ble 1 (l >>> 1).toNat && Nat.ble (l >>> 1).toNat nI) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨hLo, hHi⟩
  dsimp only; rw [hCond]; simp only [↓reduceIte]
  let x := invPerm.getD ((l >>> 1).toNat - 1) 0 + 1
  have hxLt : x ≤ nI := by have := hBnd ((l >>> 1).toNat - 1) (by omega); omega
  have hBitId : ((l &&& 1) &&& 1) = (l &&& 1) :=
    u32_eq_of_toNat (by rw [u32_and1_toNat, u32_and1_toNat]; omega)
  have hMod := u32_and1_toNat l
  have hXor := u32_xor_even_toNat x (l &&& 1) (by omega) hBitId
  exact ⟨by rw [u32_shr1_toNat, hXor]; omega,
    u32_eq_of_toNat (by rw [u32_and1_toNat, hXor]; omega)⟩

/-- Semantic soundness of `permuteAigPis` on combinational (`L = 0`) AIGs (`<= std3`). -/
theorem permuteAigPis_evalComb {invPerm : Array Nat} {g : AigerSeq}
    (hWf : g.Wf) (hL0 : g.L = 0) (hWfP : (permuteAigPis invPerm g).Wf)
    (hBnd : ∀ i < g.I, invPerm.getD i 0 < g.I) (iv : Nat → Bool) :
    (permuteAigPis invPerm g).evalComb iv = g.evalComb (fun i => iv (invPerm.getD i 0)) := by
  let g' := permuteAigPis invPerm g
  let ρ' := AigerSeq.aigEnv (fun i : Fin g'.I => iv i.val) (Bits.zero g'.L)
  let ρ := AigerSeq.aigEnv (fun i : Fin g.I => iv (invPerm.getD i.val 0)) (Bits.zero g.L)
  have hWfAig : g.toAig.Wf := fun j hj => by
    have hS := hWf.ands_wf j hj; simp only [AigerSeq.toAig]; exact ⟨hS.1, hS.2.1⟩
  have hWfAigP : g'.toAig.Wf := fun j hj => by
    have hS := hWfP.ands_wf j hj; simp only [AigerSeq.toAig]; exact ⟨hS.1, hS.2.1⟩
  have hA0 : g'.toAig.A = g.I := by simp [g', permuteAigPis, AigerSeq.toAig]
  have hA1 : g.toAig.A = g.I := by simp [AigerSeq.toAig, hL0]
  have h32 : 2 * g.I + 1 < 2 ^ 32 := by
    have := hWf.m_le; unfold AigerSeq.M at this; omega
  have evalPiLit : ∀ l : UInt32, 1 ≤ (l >>> 1).toNat → (l >>> 1).toNat ≤ g.I →
      g'.toAig.evalLit ρ' (remapPiLit g.I invPerm l) = g.toAig.evalLit ρ l := by
    intro l hLo hHi
    have ⟨hSh, hAnd⟩ := remapPiLit_shift_and g.I invPerm l hBnd h32 hLo hHi
    unfold Bitblast.Ref.Aig.evalLit
    rw [hSh, hAnd]
    have hxLt : invPerm.getD ((l >>> 1).toNat - 1) 0 < g.I :=
      hBnd ((l >>> 1).toNat - 1) (by omega)
    rw [Bitblast.Ref.Aig.evalNode_atom g'.toAig ρ' (by omega) (by rw [hA0]; omega),
      Bitblast.Ref.Aig.evalNode_atom g.toAig ρ hLo (by rw [hA1]; omega)]
    have hρ' : ρ' (invPerm.getD ((l >>> 1).toNat - 1) 0 + 1) =
        iv (invPerm.getD ((l >>> 1).toNat - 1) 0) := by
      dsimp only [ρ', AigerSeq.aigEnv]
      have hc : 1 ≤ invPerm.getD ((l >>> 1).toNat - 1) 0 + 1 ∧
          invPerm.getD ((l >>> 1).toNat - 1) 0 + 1 ≤ g'.I :=
        ⟨by omega, by change invPerm.getD ((l >>> 1).toNat - 1) 0 + 1 ≤ g.I; omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      simp only [Nat.add_sub_cancel]
    have hρ : ρ (l >>> 1).toNat = iv (invPerm.getD ((l >>> 1).toNat - 1) 0) := by
      dsimp only [ρ, AigerSeq.aigEnv]
      have hc : 1 ≤ (l >>> 1).toNat ∧ (l >>> 1).toNat ≤ g.I := ⟨hLo, hHi⟩
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    rw [hρ', hρ]
  have hGateEq : ∀ j < g.ands.size,
      g'.toAig.evalNode ρ' (g.I + 1 + j) = g.toAig.evalNode ρ (g.I + 1 + j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      have evalLit_step : ∀ l : UInt32, (l >>> 1).toNat < g.I + 1 + j →
          g'.toAig.evalLit ρ' (remapPiLit g.I invPerm l) = g.toAig.evalLit ρ l := by
        intro l hl
        by_cases hPi : 1 ≤ (l >>> 1).toNat ∧ (l >>> 1).toNat ≤ g.I
        · exact evalPiLit l hPi.1 hPi.2
        · have hCond : (Nat.ble 1 (l >>> 1).toNat && Nat.ble (l >>> 1).toNat g.I) = false := by
            cases h1 : Nat.ble 1 (l >>> 1).toNat <;> cases h2 : Nat.ble (l >>> 1).toNat g.I
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩ hPi
          have hRem : remapPiLit g.I invPerm l = l := by
            unfold remapPiLit; dsimp only; rw [hCond]; rfl
          rw [hRem]
          unfold Bitblast.Ref.Aig.evalLit
          by_cases hv0 : (l >>> 1).toNat = 0
          · rw [hv0, Bitblast.Ref.Aig.evalNode_zero, Bitblast.Ref.Aig.evalNode_zero]
          · have hkLt : (l >>> 1).toNat - (g.I + 1) < j := by omega
            have hEqNd := ih ((l >>> 1).toNat - (g.I + 1)) hkLt (by omega)
            rw [show g.I + 1 + ((l >>> 1).toNat - (g.I + 1)) = (l >>> 1).toNat by omega] at hEqNd
            rw [hEqNd]
      have hjP : j < g'.toAig.nodes.size := by simp [g', permuteAigPis, AigerSeq.toAig, hj]
      have hEvG := Bitblast.Ref.Aig.evalNode_gate hWfAig ρ (by simpa [AigerSeq.toAig] using hj)
      have hEvP := Bitblast.Ref.Aig.evalNode_gate hWfAigP ρ' hjP
      rw [hA1] at hEvG
      rw [hA0] at hEvP
      have hWfJ := hWf.ands_wf j hj
      rw [hL0, Nat.add_zero] at hWfJ
      rw [hEvP, hEvG]
      have hNdP : g'.toAig.nodes[j]'hjP =
          (let a' := remapPiLit g.I invPerm (g.ands[j]'hj).1
           let b' := remapPiLit g.I invPerm (g.ands[j]'hj).2
           if Nat.ble a'.toNat b'.toNat then (a', b') else (b', a')) := by
        simp [g', permuteAigPis, remapAndPair, AigerSeq.toAig]
      have hNdG : g.toAig.nodes[j]'(by simpa [AigerSeq.toAig] using hj) = g.ands[j]'hj := rfl
      rw [hNdP, hNdG]
      dsimp only
      split
      · rw [evalLit_step (g.ands[j]'hj).1 hWfJ.1, evalLit_step (g.ands[j]'hj).2 hWfJ.2.1]
      · rw [evalLit_step (g.ands[j]'hj).2 hWfJ.2.1, evalLit_step (g.ands[j]'hj).1 hWfJ.1,
          Bool.and_comm]
  have evalLit_all : ∀ l : UInt32, (l >>> 1).toNat < g.I + 1 + g.ands.size →
      g'.toAig.evalLit ρ' (remapPiLit g.I invPerm l) = g.toAig.evalLit ρ l := by
    intro l hl
    by_cases hPi : 1 ≤ (l >>> 1).toNat ∧ (l >>> 1).toNat ≤ g.I
    · exact evalPiLit l hPi.1 hPi.2
    · have hCond : (Nat.ble 1 (l >>> 1).toNat && Nat.ble (l >>> 1).toNat g.I) = false := by
        cases h1 : Nat.ble 1 (l >>> 1).toNat <;> cases h2 : Nat.ble (l >>> 1).toNat g.I
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩ hPi
      have hRem : remapPiLit g.I invPerm l = l := by
        unfold remapPiLit; dsimp only; rw [hCond]; rfl
      rw [hRem]
      unfold Bitblast.Ref.Aig.evalLit
      by_cases hv0 : (l >>> 1).toNat = 0
      · rw [hv0, Bitblast.Ref.Aig.evalNode_zero, Bitblast.Ref.Aig.evalNode_zero]
      · have hEqNd := hGateEq ((l >>> 1).toNat - (g.I + 1)) (by omega)
        rw [show g.I + 1 + ((l >>> 1).toNat - (g.I + 1)) = (l >>> 1).toNat by omega] at hEqNd
        rw [hEqNd]
  apply List.ext_getElem
  · simp [AigerSeq.evalComb, permuteAigPis]
  · intro k hk1 hk2
    simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit]
    have hOsz := hWf.outs_sz
    have hkO : k < g.outs.size := by simp [AigerSeq.evalComb, permuteAigPis] at hk1; omega
    have hGetP : g'.outs.getD k 0 = remapPiLit g.I invPerm (g.outs[k]'hkO) := by
      simp [g', permuteAigPis, Array.getD, hkO]
    have hGetG : g.outs.getD k 0 = g.outs[k]'hkO := by simp [Array.getD, hkO]
    rw [hGetP, hGetG]
    have hOutBd : (g.outs[k]'hkO >>> 1).toNat < g.I + 1 + g.ands.size := by
      have hB := hWf.outs_bd k hkO
      have hSh : (g.outs[k]'hkO >>> 1).toNat = (g.outs[k]'hkO).toNat / 2 := by
        rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl,
          Nat.shiftRight_eq_div_pow]
      unfold AigerSeq.M at hB; rw [hL0, ← hWf.ands_sz] at hB; omega
    exact evalLit_all (g.outs[k]'hkO) hOutBd

/-- **PI-Permutation-Invariant ARiSCA `spec = 1` → `LiveMulCutSbBundle.hArisca` Bridge
(`bvp1_unsat_of_ariscaSpec1_perm_fast`, `<= std3`):**
Allows `slicePairCoiComb` cones `(gA, gB)` with arbitrary shared PI ordering to be canonicalized
via `permuteAigPis invPerm` before verified `ariscaProc` (`spec = 1`), lifting bit-for-bit
equivalence back through kernel-checked `checkPiPermInv` directly into `BVP1` UNSAT! -/
theorem bvp1_unsat_of_ariscaSpec1_perm_fast {workG workI : Nat}
    {gA gB gAp gBp : AigerSeq} {fwdPerm invPerm : Array Nat}
    {aigSbG artSbG aigSbI artSbI bvpSb : SizedBytes}
    {oG oI : NativeOutputs}
    (hWfA : checkCombAigerWf gA = true) (hWfB : checkCombAigerWf gB = true)
    (hWfAp : checkCombAigerWf gAp = true) (hWfBp : checkCombAigerWf gBp = true)
    (hEqApChk : checkPermuteAigPis invPerm gA gAp = true)
    (hEqBpChk : checkPermuteAigPis invPerm gB gBp = true)
    (hPerm : checkPiPermInv gA.I fwdPerm invPerm = true)
    (hI : gA.I = gB.I) (hO : gA.O = gB.O)
    (hOLt : gA.O < 2 ^ 32)
    (hAigGLen : Nat.blt (8 * aigSbG.len) 4294967296 = true)
    (hAigILen : Nat.blt (8 * aigSbI.len) 4294967296 = true)
    (hBvpLen : Nat.blt (8 * bvpSb.len) 4294967296 = true)
    (hEncG : encodeAigerSeqSizedFast gAp = aigSbG)
    (hEncI : encodeAigerSeqSizedFast gBp = aigSbI)
    (hEncBvp : encodeAigPairToBvp1SbFast gA gB = some bvpSb)
    (hArtLenG : 12 ≤ artSbG.len) (hArtLenI : 12 ≤ artSbI.len)
    (hSpecG : sbWord32 artSbG 2 = 1) (hSpecI : sbWord32 artSbI 2 = 1)
    (hPostG : NativeProc.post (ariscaProc workG) (sizedInputs #[aigSbG, artSbG])
      (NativeObs.mk 20#64 oG))
    (hPostI : NativeProc.post (ariscaProc workI) (sizedInputs #[aigSbI, artSbI])
      (NativeObs.mk 20#64 oI)) :
    ∀ prog : BVProgInit.BVLogicalExpr, BVProgInit.parse bvpSb.toList = some prog → prog.Unsat := by
  have ⟨hWA, hLA⟩ := checkCombAigerWf_sound hWfA
  have ⟨hWB, hLB⟩ := checkCombAigerWf_sound hWfB
  have ⟨hWAp, hLAp⟩ := checkCombAigerWf_sound hWfAp
  have ⟨hWBp, hLBp⟩ := checkCombAigerWf_sound hWfBp
  have hEqAp : permuteAigPis invPerm gA = gAp := permuteAigPis_eq_of_check hEqApChk
  have hEqBp : permuteAigPis invPerm gB = gBp := permuteAigPis_eq_of_check hEqBpChk
  have hPermS := checkPiPermInv_sound hPerm
  have hIP : gAp.I = gBp.I := by rw [← hEqAp, ← hEqBp]; exact hI
  have hOP : gAp.O = gBp.O := by rw [← hEqAp, ← hEqBp]; exact hO
  have hOLtP : gAp.O < 2 ^ 32 := by rw [← hEqAp]; exact hOLt
  have hAigGT : aigSbG.toList = encodeAigerSeq gAp :=
    (encodeAigerSeqSizedFast_valid_toList gAp (hEncG ▸ hAigGLen)).2 |> fun h => hEncG ▸ h
  have hAigIT : aigSbI.toList = encodeAigerSeq gBp :=
    (encodeAigerSeqSizedFast_valid_toList gBp (hEncI ▸ hAigILen)).2 |> fun h => hEncI ▸ h
  have hPermCombEq : ∀ iv : Nat → Bool, gAp.evalComb iv = gBp.evalComb iv :=
    aigerSeq_evalComb_eq_of_ariscaSpec1_posts hWAp hWBp hLAp hLBp hIP hOP hOLtP
      hAigGT hAigIT hArtLenG hArtLenI hSpecG hSpecI hPostG hPostI
  have hEvalIndep : ∀ (g : AigerSeq) (iv1 iv2 : Nat → Bool),
      (∀ i < g.I, iv1 i = iv2 i) → g.evalComb iv1 = g.evalComb iv2 := by
    intro g iv1 iv2 hEqIv
    have hFn : (fun i : Fin g.I => iv1 i.val) = (fun i : Fin g.I => iv2 i.val) :=
      funext fun i => hEqIv i.val i.isLt
    simp only [AigerSeq.evalComb, AigerSeq.evalLit, hFn]
  have hCombEq : ∀ iv : Nat → Bool, gA.evalComb iv = gB.evalComb iv := by
    intro iv
    let iv' : Nat → Bool := fun j => iv (fwdPerm.getD j 0)
    have hEqA : gA.evalComb iv = gAp.evalComb iv' := by
      rw [← hEqAp, permuteAigPis_evalComb hWA hLA (hEqAp ▸ hWAp) (fun i hi => (hPermS i hi).1) iv']
      exact hEvalIndep gA _ _ fun i hi => by dsimp only [iv']; rw [(hPermS i hi).2]
    have hEqB : gB.evalComb iv = gBp.evalComb iv' := by
      rw [← hEqBp, permuteAigPis_evalComb hWB hLB (hEqBp ▸ hWBp)
        (fun i hi => hI ▸ (hPermS i (hI ▸ hi)).1) iv']
      exact hEvalIndep gB _ _ fun i hi => by dsimp only [iv']; rw [(hPermS i (hI ▸ hi)).2]
    rw [hEqA, hEqB, hPermCombEq iv']
  exact bvp1_unsat_of_fast_and_combEq hWA hWB hBvpLen hEncBvp hCombEq

/-! ## 5. BIO `SizedBytes` Slice-to-Boundary Bridge Specializations (`<= std3`) -/

theorem bioMwwHdr_of_split {hdr40Sb restSb wordWitSb : SizedBytes}
    (hV1 : hdr40Sb.Valid) (hV2 : restSb.Valid) (hSp : sbConcat hdr40Sb restSb = wordWitSb)
    (hLen : 40 ≤ hdr40Sb.len)
    (h24 : (rdU32At hdr40Sb.toList 24).toNat = 1297)
    (h28 : (rdU32At hdr40Sb.toList 28).toNat = BioBdmaState.qtype.size)
    (h32 : (rdU32At hdr40Sb.toList 32).toNat = BioBdmaState.qtype.size)
    (h36 : (rdU32At hdr40Sb.toList 36).toNat = BioBdmaOut.qtype.size) :
    (rdU32At wordWitSb.toList 24).toNat = 1297 ∧
    (rdU32At wordWitSb.toList 28).toNat = BioBdmaState.qtype.size ∧
    (rdU32At wordWitSb.toList 32).toNat = BioBdmaState.qtype.size ∧
    (rdU32At wordWitSb.toList 36).toNat = BioBdmaOut.qtype.size :=
  mwwHdr_of_split_gen hV1 hV2 hSp hLen h24 h28 h32 h36

theorem bioMwwStOff_of_words {wordWitSb : SizedBytes}
    {nFns nFr nSl rootFrOff4 rootBase rootSlOff rootInLitOff preLen : Nat}
    (hW4 : (rdU32At wordWitSb.toList 4).toNat = nFns)
    (hW8 : (rdU32At wordWitSb.toList 8).toNat = nFr)
    (hW12 : (rdU32At wordWitSb.toList 12).toNat = nSl)
    (hFrOff : mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4 = rootFrOff4)
    (hRootBase : (rdU32At wordWitSb.toList rootFrOff4).toNat = rootBase)
    (hSlOff : mwwSlotMetaOff nFns nFr + 12 * rootBase = rootSlOff)
    (hRootInOff : (rdU32At wordWitSb.toList rootSlOff).toNat = rootInLitOff)
    (hEq : mwwSlotLitsOff nFns nFr nSl + 4 * (rootInLitOff + BioBdmaSiliconWrapIn.qtype.size) =
      preLen) :
    let nFns' := (rdU32At wordWitSb.toList 4).toNat; let nFr' := (rdU32At wordWitSb.toList 8).toNat
    let nSl' := (rdU32At wordWitSb.toList 12).toNat
    let rootBase' :=
      (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns' + 8 * (nFr' - 1) + 4)).toNat
    mwwSlotLitsOff nFns' nFr' nSl' + 4 * (mwwSlotLitOff wordWitSb.toList nFns' nFr' rootBase' +
      BioBdmaSiliconWrapIn.qtype.size) = preLen :=
  mwwStOff_of_words_gen hW4 hW8 hW12 hFrOff hRootBase hSlOff hRootInOff hEq

theorem bioMwwRootInPi_of_slice {wordWitSb prePiSb piSb postPiSb : SizedBytes}
    (hPre : prePiSb.Valid) (hPi : piSb.Valid) (hPost : postPiSb.Valid)
    (hSplit : sbConcat prePiSb (sbConcat piSb postPiSb) = wordWitSb)
    (hOffEq :
      let nFns := (rdU32At wordWitSb.toList 4).toNat; let nFr := (rdU32At wordWitSb.toList 8).toNat
      let nSl := (rdU32At wordWitSb.toList 12).toNat
      let rootBase := (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4)).toNat
      mwwSlotLitsOff nFns nFr nSl + 4 * mwwSlotLitOff wordWitSb.toList nFns nFr rootBase =
        prePiSb.len)
    (hPiLen : 4 * BioBdmaSiliconWrapIn.qtype.size ≤ piSb.len)
    (hChk : checkSbWords piSb (fun k w => w == canonicalBioPiLit k) 0
      BioBdmaSiliconWrapIn.qtype.size = true) :
    ∀ k < BioBdmaSiliconWrapIn.qtype.size,
      mwwRootInLit wordWitSb.toList k = canonicalBioPiLit k :=
  mwwRootInPi_of_slice_gen hPre hPi hPost hSplit hOffEq hPiLen hChk

theorem bioMwwRootInSt_of_slice {wordWitSb preStSb stSb postStSb : SizedBytes}
    (hPre : preStSb.Valid) (hSt : stSb.Valid) (hPost : postStSb.Valid)
    (hSplit : sbConcat preStSb (sbConcat stSb postStSb) = wordWitSb)
    (hOffEq :
      let nFns := (rdU32At wordWitSb.toList 4).toNat; let nFr := (rdU32At wordWitSb.toList 8).toNat
      let nSl := (rdU32At wordWitSb.toList 12).toNat
      let rootBase := (rdU32At wordWitSb.toList (mwwFrameMetaOff nFns + 8 * (nFr - 1) + 4)).toNat
      mwwSlotLitsOff nFns nFr nSl + 4 * (mwwSlotLitOff wordWitSb.toList nFns nFr rootBase +
        BioBdmaSiliconWrapIn.qtype.size) = preStSb.len)
    (hStLen : 4 * BioBdmaState.qtype.size ≤ stSb.len)
    (hChk : checkSbWords stSb
      (fun g w => w == UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + g))) 0
      BioBdmaState.qtype.size = true) :
    ∀ g < BioBdmaState.qtype.size,
      mwwRootInLit wordWitSb.toList (BioBdmaSiliconWrapIn.qtype.size + g) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + g)) :=
  mwwRootInSt_of_slice_gen hPre hSt hPost hSplit hOffEq hStLen hChk

theorem bioMwwPoIdx_of_slice {wordWitSb prePoSb poSb postPoSb : SizedBytes}
    (hPre : prePoSb.Valid) (hPo : poSb.Valid) (hPost : postPoSb.Valid)
    (hSplit : sbConcat prePoSb (sbConcat poSb postPoSb) = wordWitSb)
    (hOffEq : mwwPoIdxOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
      (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
      (rdU32At wordWitSb.toList 20).toNat = prePoSb.len)
    (hPoLen : 4 * 1297 ≤ poSb.len)
    (hChk : checkSbWords poSb (fun j w => w.toNat == bioOutSrcBit j) 0 1297 = true) :
    ∀ j : Fin 1297, mwwPoIdxAt wordWitSb.toList j.val = bioOutSrcBit j.val :=
  mwwPoIdx_of_slice_gen hPre hPo hPost hSplit hOffEq hPoLen hChk

theorem bioMwwRmap_of_slice {wordWitSb preRmSb rmSb : SizedBytes} {fwd inv : PackedPerm16k}
    (hPermChk : PackedPerm16k.checkPermBijective BioBdmaState.qtype.size fwd inv = true)
    (invMask : Nat) (hPre : preRmSb.Valid) (hRm : rmSb.Valid)
    (hSplit : sbConcat preRmSb rmSb = wordWitSb)
    (hOffEq : mwwRmapOff (rdU32At wordWitSb.toList 4).toNat (rdU32At wordWitSb.toList 8).toNat
      (rdU32At wordWitSb.toList 12).toNat (rdU32At wordWitSb.toList 16).toNat
      (rdU32At wordWitSb.toList 20).toNat (rdU32At wordWitSb.toList 24).toNat = preRmSb.len)
    (hRmLen : 4 * BioBdmaState.qtype.size ≤ rmSb.len)
    (hChk : checkSbWords rmSb
      (fun u w => (w >>> 1).toNat == fwd.get u && ((w &&& 1) != 0) == invMask.testBit u) 0
      BioBdmaState.qtype.size = true) :
    ∀ u : Fin BioBdmaState.qtype.size,
      let rw := mwwRmapWordAt wordWitSb.toList u.val
      (rw >>> 1).toNat = (PackedPerm16k.permFn hPermChk u).val ∧
      ((rw &&& 1) != 0) = invMask.testBit u.val :=
  mwwRmap_of_slice_gen hPermChk invMask hPre hRm hSplit hOffEq hRmLen hChk

theorem bioEmapPiBnd_of_slice {emapSb hdr24Sb piSb restSb : SizedBytes} {nPi : Nat}
    (hHdr : hdr24Sb.Valid) (hPi : piSb.Valid) (hRest : restSb.Valid)
    (hSplit : sbConcat hdr24Sb (sbConcat piSb restSb) = emapSb)
    (hHdrLen : hdr24Sb.len = 24) (hnPi : rdWord emapSb.toList 2 = nPi) (hPiLen : 4 * nPi ≤ piSb.len)
    (hChk : checkSbWords piSb
      (fun _ w => w == 0xFFFFFFFF || decide ((w >>> 1).toNat ≤ BioBdmaSiliconWrapIn.qtype.size))
      0 nPi = true) :
    ∀ i < rdWord emapSb.toList 2,
      let ml := rd32At emapSb.toList (4 * (offEmapPi + i))
      ml ≠ 0xFFFFFFFF → (ml >>> 1).toNat ≤ BioBdmaSiliconWrapIn.qtype.size :=
  emapPiBnd_of_slice_gen hHdr hPi hRest hSplit hHdrLen hnPi hPiLen hChk

theorem bioEmapFlop_of_slice {emapSb preFlSb flSb restSb : SizedBytes} {nPi : Nat}
    {fwd inv : PackedPerm16k}
    (hPermChk : PackedPerm16k.checkPermBijective BioBdmaState.qtype.size fwd inv = true)
    (invMask : Nat) (hPre : preFlSb.Valid) (hFl : flSb.Valid) (hRest : restSb.Valid)
    (hSplit : sbConcat preFlSb (sbConcat flSb restSb) = emapSb)
    (hnPi : rdWord emapSb.toList 2 = nPi) (hPreLen : preFlSb.len = 4 * offEmapFlop nPi)
    (hFlLen : 4 * BioBdmaState.qtype.size ≤ flSb.len)
    (hChk : checkSbWords flSb
      (fun u w => w == (UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 + fwd.get u)) ^^^
        (if invMask.testBit u then 1 else 0)))
      0 BioBdmaState.qtype.size = true) :
    ∀ u : Fin BioBdmaState.qtype.size,
      rd32At emapSb.toList (4 * (offEmapFlop (rdWord emapSb.toList 2) + u.val)) =
        UInt32.ofNat (2 * (BioBdmaSiliconWrapIn.qtype.size + 1 +
          (PackedPerm16k.permFn hPermChk u).val)) ^^^
          (if invMask.testBit u.val then 1 else 0) :=
  emapFlop_of_slice_gen hPermChk invMask hPre hFl hRest hSplit hnPi hPreLen hFlLen hChk

#assert_std3 bioNetlistSha256Bytes_length
#assert_std3 bioBdmaQuartzPkgSb_eq_of_fast
#assert_std3 bioBdmaQuartzPkgSb_eq_of_fnLits
#assert_std3 bioFunctionalPins_nonEmpty
#assert_std3 canonicalBioPiLit_ok
#assert_std3 projBioOut_getLsbD_eq_srcBit
#assert_std3 bio_zero_gap_live
#assert_std3 bio_zero_gap_live_of_mulCut
#assert_std3 bio_zero_gap_live_with_aigCuts
#assert_std3 checkCombAigerWf_sound
#assert_std3 bvp1_unsat_of_encodeAigPair_evalComb_eq
#assert_std3 bvp1_unsat_of_ariscaSpec1_fast
#assert_std3 permuteAigPis_evalComb
#assert_std3 bvp1_unsat_of_ariscaSpec1_perm_fast
#assert_std3 bioMwwHdr_of_split
#assert_std3 bioMwwStOff_of_words
#assert_std3 bioMwwRootInPi_of_slice
#assert_std3 bioMwwRootInSt_of_slice
#assert_std3 bioMwwPoIdx_of_slice
#assert_std3 bioMwwRmap_of_slice
#assert_std3 bioEmapPiBnd_of_slice
#assert_std3 bioEmapFlop_of_slice

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
