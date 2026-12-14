/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
public import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
public import LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
public import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
public import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
public import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Seq.AigToBvp1
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Native.AriscaCheck
import Tier1.Host.CecX64
import Tier1.Host.AriscaCheckX64
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
import LeanQbe.T.Amd64.Examples.NativeElabAig
import LeanQbe.T.Amd64.Examples.NativeWordAig
import LeanQbe.T.Amd64.Examples.NativeShardCover
import LeanQbe.T.Amd64.Examples.NativeMulCut
meta import Lean
meta import LeanQbeAttest
meta import Tier1.PostKit
meta import Bao1xNetlist.JitCecCore
meta import Bao1xBioNetlist.BioNetlistLocate
meta import Bao1xBioNetlist.BioElab
meta import LeanQbe.T.Examples.Quartz.Bao1x.Netlist.Layer4Core
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top.TopSiliconTransfer
meta import Tier1.Host.CecX64
meta import Tier1.Host.AriscaCheckX64
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import LeanQbe.T.Amd64.Examples.NativeVerilogSpan
meta import LeanQbe.T.Amd64.Examples.NativeElabAig
meta import LeanQbe.T.Amd64.Examples.NativeWordAig
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
meta import LeanQbe.T.Amd64.Examples.NativeMulCut
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Cert
meta import LeanQbe.T.Examples.Cec.ElabAigNative.Emit
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.Cert
meta import LeanQbe.T.Examples.Cec.VerilogSpanNative.SiliconEmit
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Cec.MulCutNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.Cert
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModSound
meta import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModEmit
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Examples.Native.CecProc
meta import LeanQbe.T.Examples.Native.AriscaCheck
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.Seq.AigToBvp1
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
meta import LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
meta import LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
meta import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
meta import LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
meta import LeanQbe.T.Native.Std3Guard

/-!
# Live-Silicon Whole-Block Baochip-1x BIO (`11,849` FF + `1,297` PO) Ground Theorem Builder
(`BioLiveWholeBlock`)

Opt-in live-silicon whole-block theorem module (NOT in `defaultTargets` in `tier1/lakefile.toml`
so CI builds netlist-free placeholder targets without external silicon files).

When built with `BAOCHIP_BIO_NETLIST_DIR` pointing at fabricated `bio_netlist_redacted.v`
(`9,992,158` B, SHA-256 `1e563262…04c7ef`), executes **`8` verified x86-64 JIT images**
in-process (`NativeHmacHkdf`, `NativeVerilogSpan`, `NativeElabAig`, `NativeWordAig`,
`NativeShardCover`, `NativeMulCut`, `Tier1.Host.CecX64`, `Tier1.Host.AriscaCheckX64`):
1. **`NativeHmacHkdf` (`sha256HashProc` × `1`):** fail-closed SHA-256 verification of
   `bio_netlist_redacted.v` against `BioArtifacts.bioNetlistSha256`.
2. **Kernel `BijectiveRMap 11849` (`RMapBijectivity.PackedPerm16k`):** proves
   `Live.bijective_rmap_11849 : BijectiveRMap 11849 Live.rmap` directly in Lean's kernel
   (`<= std3`, `0` `_native_obs`).
3. **`NativeWordAig` (`modWordToMiterCheckProc` × `1`):** verifies the `59`-module
   `BioWholeBlockShards.bioBdmaModWordPkg` against the left half of `origCec2BA` (`13,146`
   outputs = `11,849` FFs + `1,297` POs; `3` DFT/BIST ties `test_se`/`cmatpg`/`cmbist`,
   disconnected `sramtrm[2:0]` unconstrained).
4. **`NativeElabAig` (`elabAigCheckProc` × `1` + `elabToMiterCheckProc` × `1`):** verifies the
   `11,849`-FF `ELAG` v1 lowering and `EMAP` right-half linkage into `origCec2BA`.
5. **`NativeVerilogSpan` (`verilogSpanCheckProc` × `1`):** certifies `VSP1` raw Verilog byte-span
   satisfaction directly over SHA-256-pinned `bio_netlist_redacted.v`.
6. **`NativeShardCover` (`trimWitnessProc` × `47` + `maskCoverProc` × `1`):** certifies every
   COI-trimmed `CEC2` shard and `13,146 / 13,146` output coverage.
7. **`Tier1.Host.CecX64` (`cecProc` × `46` non-mul shards + `1` `mul_rd_256_shell` + `1` standalone
   `po_bridge_tieoffs_135` `rc = 20` + `1` negative-control mutant `mut_po_irq0` `rc = 10` SAT):**
   discharges all `46` non-mul whole-block shards (`12,890` outs) and the `256`-output multiplier
   enable-chain shell.
8. **`NativeMulCut` (`aigCutSubstCheckProc` × `2` + `mulCutLinkCheckProc` `MCL1` × `1`) +
   `Tier1.Host.AriscaCheckX64` (`ariscaProc` × `8`, `spec = 1`, `64 MiB` workspace):** closes
   Shard 47 (`mul_rd_ff_256`, `4 × 64 = 256` multiplier `rd` flops) unconditionally via
   `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast` and `ZeroGapGeneric.LiveMulCutSbBundle`
   (scratch ART v1.5 certificates generated on demand by an untrusted external `arisca_runner`
   into `$BIO_MUL_CERT_DIR` / `$TMPDIR` and checked in-process by verified `ariscaProc`).
9. Invokes `BioZeroGapCore.bio_zero_gap_live`,
   `BioZeroGapTransfer.bioZeroGapCert_inherits_all_top_props`, and
   `BioZeroGapTransfer.bioZeroGapCert_inherits_top_props` to declare explicit, source-typed,
   unconditional `Live.bio_silicon_verified`,
   `Live.bio_silicon_inherits_all_top_props : BioSiliconAllTopProps BioFunctionalPins
   Live.siliconStep Live.bijective_rmap_11849 Live.invBit` (all 11 lifted `TopDatasheetLift` +
   `TopImemLoadLift` properties), and compatibility alias `Live.bio_silicon_inherits_top_props`
   (`47 / 47` shards = `13,146 / 13,146` outputs, `<= std3` + `111` `_native_obs` ONLY, zero
   `hMulCut` hypothesis).

## Explicit TCB & Standalone Theorem Scope
- See `BioZeroGapCore.lean` for the complete BIO TCB ledger (`VSP1` syntactic span check leaves
  `BioElab`/`BioCells` in the TCB; `D-MB-CDN` async override on `3,348` FFs;
  `tieUndrivenBioModOutputs`; CTS aliasing; `385` non-Quartz harness zero-ties; `CM7AAB_DW_640` cut;
  `4 × bioram1kx32` behavioral RAM models; functional-mode `BioFunctionalPins` with `cmatpg = 0`).
- `Live.po_bridge_tieoffs_135_unsat_post` is a **standalone** verified x86-64 `cecProc`
  postcondition (`rc = 20#64`) over the COI-trimmed 135-output `peri_axi2ahb` functional tie-off
  miter constructed directly from `gImplRaw`; it is not linked via `EMAP` into `BioZeroGapCert`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 200000000

namespace Bao1xBioNetlist.BioLiveWholeBlock

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigToBvp1
open LeanQbe.T.Examples.Cec.ElabAigNative
open LeanQbe.T.Examples.Cec.VerilogSpanNative
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Cec.Netlist.SiliconMiterBridge
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapGeneric
open LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.RMapBuilder
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open LeanQbe.T.Examples.Cec.Netlist.RMapBijectivity
open LeanQbe.T.Examples.Cec.Netlist.NativeWitnessEmit
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Backend.WordAigNative
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.BioBdmaTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockShards
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioWholeBlockAlign
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapTransfer
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.Top
open Layer4Core
open JitCecCore
open BioNetlistLocate
open Bao1xBioNetlist.BioElab

public section

/-- Lift a verified `sha256HashProc` execution postcondition directly into
`sha256Digest msgSb.toList = expected` (`<= std3`, zero kernel decoding of `msgSb`). -/
theorem bioSha256Digest_eq_of_runExecPost (msgSb outSb : SizedBytes) (rc : BitVec 64)
    (expected : List UInt8)
    (hPost : NativeProc.post sha256HashProc (sizedInputs #[msgSb])
      (NativeObs.mk rc (sizedOutputs #[outSb])))
    (hOut : outSb.toList = expected) :
    sha256Digest msgSb.toList = expected := by
  have hEq : (sizedOutputs #[outSb])[0]! = sha256Digest (sizedInputs #[msgSb])[0]! :=
    hPost.2.2.2
  have hO0 : (sizedOutputs #[outSb])[0]! = outSb.toList := by simp [sizedOutputs]
  have hI0 : (sizedInputs #[msgSb])[0]! = msgSb.toList := by simp [sizedInputs]
  rw [hO0, hI0] at hEq
  exact hEq.symm.trans hOut

end

/-! ## 1. Low-Level `MetaM` Proof & `SizedBytes` Slicing Helpers -/

meta section

private def cecWorkCapBio : Nat := 0x8000000
private def ariscaWorkCapBio : Nat := 64 * 1024 * 1024
private def maskCoverCapBio : Nat := 16384
private def liveNs : Name := `Bao1xBioNetlist.BioLiveWholeBlock.Live

private abbrev mkSbLit : ByteArray → Lean.Expr := Tier1.PostKit.mkSbLit
private abbrev mkDefEqRefl : Lean.Expr → Lean.Expr → Lean.Expr → Lean.Expr :=
  Tier1.PostKit.mkDefEqRefl
private abbrev mkSbValidProof : Lean.Expr → Lean.Expr := Tier1.PostKit.mkSbValidProof
private abbrev buildListForallGen := Tier1.PostKit.buildListForallGen

private def destructNativePost (hPost : Lean.Expr) (nIns : Nat) :
    MetaM (Array Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost nIns
  return (parts.inSbs, parts.outsE)

private def addCheckedThm (ns : Name) (tag : String) (val : Lean.Expr) : MetaM Lean.Expr :=
  Core.withCurrHeartbeats do
    let nm := ns ++ Name.mkSimple s!"_chk_{tag}"
    addDecl <| .thmDecl { name := nm, levelParams := [], type := ← inferType val, value := val }
    return mkConst nm

private def addDeclHB (d : Declaration) : MetaM Unit :=
  Core.withCurrHeartbeats <| addDecl d

private def rdU32BA (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

private def mkBltLen (sbE : Lean.Expr) : Lean.Expr :=
  mkDefEqRefl (mkConst ``Bool)
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) sbE))
      (mkNatLit 4294967296))
    (mkConst ``Bool.true)

private def mkAllBltLen (bsE : Lean.Expr) : Lean.Expr :=
  let sbTy := mkConst ``SizedBytes
  let lam := mkLambda `b .default sbTy
    (mkApp2 (mkConst ``Nat.blt)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) (mkBVar 0)))
      (mkNatLit 4294967296))
  mkDefEqRefl (mkConst ``Bool)
    (mkApp3 (mkConst ``List.all [.zero]) sbTy bsE lam) (mkConst ``Bool.true)

private def mkSbConcatEq (a b full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_eq_of_fast)
    #[a, b, full, mkBltLen a,
      mkDefEqRefl (mkConst ``SizedBytes) (mkApp2 (mkConst ``sbConcatFast) a b) full]

private def mkSbConcat3Eq (a b c full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat3_eq_of_fast)
    #[a, b, c, full, mkBltLen a, mkBltLen b,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp2 (mkConst ``sbConcatFast) b c)) full]

private def mkSbConcatListEq (bsE full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcatList_eq_of_fast)
    #[bsE, full, mkAllBltLen bsE,
      mkDefEqRefl (mkConst ``SizedBytes) (mkApp (mkConst ``sbConcatListFast) bsE) full]

private def mkSbConcatAndListEq (a bsE full : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``sbConcat_sbConcatList_eq_of_fast)
    #[a, bsE, full, mkBltLen a, mkAllBltLen bsE,
      mkDefEqRefl (mkConst ``SizedBytes)
        (mkApp2 (mkConst ``sbConcatFast) a (mkApp (mkConst ``sbConcatListFast) bsE)) full]

private def mkChunkedListExpr (ty : Lean.Expr) (elems : Array Lean.Expr)
    (chunkSz : Nat := 256) : Lean.Expr :=
  let nilE := mkApp (mkConst ``List.nil [.zero]) ty
  let consC := mkApp (mkConst ``List.cons [.zero]) ty
  let appC := mkApp (mkConst ``List.append [.zero]) ty
  let n := elems.size
  let nChunks := (n + chunkSz - 1) / chunkSz
  let rec buildChunks (ci : Nat) : Lean.Expr :=
    if ci ≥ nChunks then nilE
    else
      let lo := ci * chunkSz
      let hi := min n (lo + chunkSz)
      let chunk := Id.run do
        let mut acc := nilE
        for off in [0:(hi - lo)] do
          let idx := hi - 1 - off
          acc := mkApp2 consC elems[idx]! acc
        return acc
      if ci + 1 ≥ nChunks then chunk
      else mkApp2 appC chunk (buildChunks (ci + 1))
  termination_by nChunks - ci
  buildChunks 0

private def mkCombAigerSeqExpr (g : AigerSeq) : MetaM Lean.Expr := do
  let u32Ty := mkConst ``UInt32
  let pairTy ← mkAppM ``Prod #[u32Ty, u32Ty]
  let lrTy := mkConst ``LatchReset
  let mkU32 (v : UInt32) : Lean.Expr := mkApp (mkConst ``UInt32.ofNat) (mkNatLit v.toNat)
  let mkArr (ty : Lean.Expr) (es : Array Lean.Expr) : Lean.Expr :=
    mkApp2 (mkConst ``Array.mk [.zero]) ty (mkChunkedListExpr ty es)
  let emptyU32 := mkArr u32Ty #[]
  let emptyLr := mkArr lrTy #[]
  let outsE := mkArr u32Ty (g.outs.map mkU32)
  let andsE := mkArr pairTy (g.ands.map fun (a, b) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) u32Ty u32Ty (mkU32 a) (mkU32 b))
  return mkAppN (mkConst ``AigerSeq.mk)
    #[ mkNatLit g.I, mkNatLit g.L, mkNatLit g.O, mkNatLit g.A
     , emptyU32, emptyLr, outsE, andsE ]

private def peelIteWithElse (g : AigerSeq) (lit qLit : UInt32) : Option (UInt32 × UInt32) := do
  if (lit &&& 1) != 1 then none
  let base := g.I + g.L + 1
  let v := (lit >>> 1).toNat
  if v < base then none
  let (na, nb) := g.ands.getD (v - base) (0, 0)
  if (na &&& 1) != 1 || (nb &&& 1) != 1 then none
  let va := (na >>> 1).toNat; let vb := (nb >>> 1).toNat
  if va < base || vb < base then none
  let (a1, a2) := g.ands.getD (va - base) (0, 0)
  let (b1, b2) := g.ands.getD (vb - base) (0, 0)
  let matchPair (x1 x2 y1 y2 : UInt32) : Option (UInt32 × UInt32) :=
    match if x1 == qLit then some x2 else if x2 == qLit then some x1 else none with
    | none => none
    | some nc =>
      let c := nc ^^^ 1
      if y1 == c then some (c, y2) else if y2 == c then some (c, y1) else none
  matchPair a1 a2 b1 b2 <|> matchPair b1 b2 a1 a2

private partial def peelGoldEnableChain (g : AigerSeq) (lit qLit : UInt32)
    (acc : Array UInt32 := #[]) : Array UInt32 × UInt32 :=
  match peelIteWithElse g lit qLit with
  | some (c, t) => peelGoldEnableChain g t qLit (acc.push c)
  | none => (acc, lit)

private def buildBioGoldMulShellAndLanes (gGold : AigerSeq) (mulGoldIdxs : Array Nat) :
    Except String (AigerSeq × AigerSeq) := do
  let nCut := mulGoldIdxs.size
  if nCut != 256 then .error s!"expected 256 BIO mul_rd latches, got {nCut}"
  let mut enChains : Array (Array UInt32) := Array.mkEmpty nCut
  let mut dLits : Array UInt32 := Array.mkEmpty nCut
  for k in [0:nCut] do
    let gIdx := mulGoldIdxs[k]!
    let (ens, dLit) := peelGoldEnableChain gGold (gGold.latchNext.getD gIdx 0)
      (UInt32.ofNat (2 * (gGold.I + 1 + gIdx)))
    if ens.isEmpty then .error s!"failed to peel enable ITE on BIO mul_rd latch #{k}"
    enChains := enChains.push ens; dLits := dLits.push dLit
  let newI := gGold.I + nCut
  let shiftLit (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    if v ≤ gGold.I then l else UInt32.ofNat (2 * (v + nCut)) ^^^ (l &&& 1)
  let mut newAnds : Array (UInt32 × UInt32) := gGold.ands.map fun (a, b) =>
    let a' := shiftLit a; let b' := shiftLit b; if a' ≤ b' then (a', b') else (b', a')
  let emitAnd (ands : Array (UInt32 × UInt32)) (a b : UInt32) :=
    if a == 0 || b == 0 || a == (b ^^^ 1) then (ands, (0 : UInt32))
    else if a == 1 then (ands, b)
    else if b == 1 || a == b then (ands, a)
    else
      let outLit := UInt32.ofNat (2 * (newI + gGold.L + 1 + ands.size))
      (ands.push (if a ≤ b then (a, b) else (b, a)), outLit)
  let emitIte (ands : Array (UInt32 × UInt32)) (c t f : UInt32) :=
    let (a1, ct) := emitAnd ands c t; let (a2, ncf) := emitAnd a1 (c ^^^ 1) f
    let (a3, nd) := emitAnd a2 (ct ^^^ 1) (ncf ^^^ 1); (a3, nd ^^^ 1)
  let mut newLatchNext := gGold.latchNext.map shiftLit
  for k in [0:nCut] do
    let gIdx := mulGoldIdxs[k]!; let qSh := UInt32.ofNat (2 * (newI + 1 + gIdx))
    let mut cur := UInt32.ofNat (2 * (gGold.I + k + 1)); let ens := enChains[k]!
    for idxRev in [0:ens.size] do
      let (ands', iteL) := emitIte newAnds (shiftLit ens[ens.size - 1 - idxRev]!) cur qSh
      newAnds := ands'; cur := iteL
    newLatchNext := newLatchNext.set! gIdx cur
  .ok ({ I := newI, L := gGold.L, O := gGold.O, A := newAnds.size
       , latchNext := newLatchNext, latchReset := gGold.latchReset
       , outs := gGold.outs.map shiftLit, ands := newAnds }
      , { gGold with O := nCut, outs := dLits })

private def buildBioImplMulShellAndLanes (lowered : LoweredBioModule) (gGoldI gGoldO : Nat)
    (implPiToGoldPi goldPoToImplPo : Array (Option Nat))
    (mulImplIdxs : Array Nat) (fullRMap : RMap) : Except String (AigerSeq × AigerSeq) := do
  let nCut := mulImplIdxs.size
  if nCut != 256 then .error s!"expected 256 BIO mul_rd impl flops, got {nCut}"
  let nl := lowered.elabNet; let baseNet := nl.numNets
  let mut newPiIds := nl.piIds; let mut newFlops := nl.flops
  let mut lanePoSigs : Array NetSig := Array.mkEmpty nCut; let mut shellPiMap := implPiToGoldPi
  for k in [0:nCut] do
    let u := mulImplIdxs[k]!
    match fullRMap.entries.getD u .free with
    | .goldBit _ false => pure ()
    | other => .error s!"unexpected BIO mul_rd RMap #{k}: {repr other}"
    let f := nl.flops[u]!
    lanePoSigs := lanePoSigs.push f.dSig
    newPiIds := newPiIds.push (baseNet + k)
    newFlops := newFlops.set! u { f with dSig := .net (baseNet + k) }
    shellPiMap := shellPiMap.push (some (gGoldI + k))
  let nlShell : ElabNetlist :=
    { nl with numNets := baseNet + nCut, piIds := newPiIds, flops := newFlops }
  if !SiliconAlign.fastCheckElabWf nlShell then .error "fastCheckElabWf failed on BIO nlShell"
  let some gShRaw := fastElabToAigerSeq nlShell | .error "fastElabToAigerSeq failed on BIO nlShell"
  let gSh ← remapImplAigerToGoldIo gShRaw (gGoldI + nCut) gGoldO shellPiMap goldPoToImplPo
    lowered.piBitKeysMsb lowered.domains.size
  let nlLanes : ElabNetlist := { nl with poSigs := lanePoSigs }
  if !SiliconAlign.fastCheckElabWf nlLanes then .error "fastCheckElabWf failed on BIO nlLanes"
  let some gLnRaw := fastElabToAigerSeq nlLanes | .error "fastElabToAigerSeq failed on BIO nlLanes"
  let gLn ← remapImplAigerToGoldIo gLnRaw gGoldI nCut implPiToGoldPi ((Array.range nCut).map some)
    lowered.piBitKeysMsb lowered.domains.size
  .ok (gSh, gLn)

private def mkNatArrExpr (ns : Array Nat) : Lean.Expr :=
  let natTy := mkConst ``Nat
  mkApp2 (mkConst ``Array.mk [.zero]) natTy (mkChunkedListExpr natTy (ns.map mkNatLit))

private def evalCombU64 (g : AigerSeq) (piBits : Array Bool) : UInt64 := Id.run do
  let nI := g.I
  let mut vals : Array Bool := Array.replicate (nI + 1 + g.ands.size) false
  for i in [0:nI] do
    vals := vals.set! (i + 1) (piBits.getD i false)
  for idx in [0:g.ands.size] do
    let (a, b) := g.ands[idx]!
    let va := vals.getD (a >>> 1).toNat false ^^ ((a &&& 1) == 1)
    let vb := vals.getD (b >>> 1).toNat false ^^ ((b &&& 1) == 1)
    vals := vals.set! (nI + 1 + idx) (va && vb)
  let mut out : UInt64 := 0
  for j in [0:g.outs.size] do
    let l := g.outs[j]!
    if vals.getD (l >>> 1).toNat false ^^ ((l &&& 1) == 1) then
      out := out ||| ((1 : UInt64) <<< j.toUInt64)
  return out

private def findMul33PiPerm (g : AigerSeq) : Except String (Array Nat × Array Nat) := do
  if g.I != 66 || g.O != 64 then
    .error s!"findMul33PiPerm: expected 66->64, got {g.I}->{g.O}"
  let evalPair (i j : Nat) : UInt64 :=
    let bs := (Array.replicate 66 false).set! i true |>.set! j true
    evalCombU64 g bs
  let mut b0A? : Option Nat := none
  let mut b0B? : Option Nat := none
  for i in [0:66] do
    if b0A?.isSome then break
    for j in [i+1:66] do
      if evalPair i j == 1 then
        b0A? := some i; b0B? := some j; break
  let (some b0A, some b0B) := (b0A?, b0B?)
    | .error "findMul33PiPerm: could not locate bit-0 pair (product = 1)"
  let probeOp (unitPi : Nat) : Except String (Array Nat) := do
    let mut bits : Array Nat := Array.replicate 33 0
    let mut seen : Array Bool := Array.replicate 33 false
    for j in [0:66] do
      let v := evalPair unitPi j
      if v == 0xffffffff00000000 then
        bits := bits.set! 32 j; seen := seen.set! 32 true
      else if v != 0 && (v &&& (v - 1)) == 0 then
        let mut pos := 0
        for k in [0:32] do
          if v == ((1 : UInt64) <<< k.toUInt64) then pos := k; break
        if v == ((1 : UInt64) <<< pos.toUInt64) then
          bits := bits.set! pos j; seen := seen.set! pos true
    unless seen.all id do .error "findMul33PiPerm: incomplete 33-bit operand probe"
    .ok bits
  let opA ← probeOp b0B
  let opB ← probeOp b0A
  let fwd := opA ++ opB
  let mut inv : Array Nat := Array.replicate 66 0
  let mut used : Array Bool := Array.replicate 66 false
  for c in [0:66] do
    let old := fwd[c]!
    if old >= 66 || used[old]! then .error "findMul33PiPerm: non-bijective PI permutation"
    used := used.set! old true
    inv := inv.set! old c
  .ok (fwd, inv)

private def resolveAriscaRunner : IO String := do
  if let some p ← IO.getEnv "BIO_ARISCA_RUNNER" then
    if !p.isEmpty then
      unless ← (System.FilePath.mk p).pathExists do
        throw <| IO.userError s!"BioLiveWholeBlock: BIO_ARISCA_RUNNER=`{p}` does not exist"
      return p
  for cand in ([ "tools/arisca/arisca_runner", "../tools/arisca/arisca_runner"
               , "native/arisca_runner", "../native/arisca_runner" ] : List System.FilePath) do
    if ← cand.pathExists then return cand.toString
  let out ← IO.Process.output { cmd := "sh", args := #["-c", "command -v arisca_runner"] }
  let found := out.stdout.trimAscii.toString
  if out.exitCode == 0 && !found.isEmpty then return found
  throw <| IO.userError
    "BioLiveWholeBlock: set BIO_ARISCA_RUNNER or BIO_MUL_CERT_DIR to close Shard 47"

private def resolveCertDir : IO System.FilePath := do
  if let some p ← IO.getEnv "BIO_MUL_CERT_DIR" then
    if !p.isEmpty then return p
  let tmpBase := match ← IO.getEnv "TMPDIR" with
    | some t => if t.isEmpty then "/tmp" else t
    | none => "/tmp"
  return (System.FilePath.mk tmpBase) / "bio_w3_wholeblock_mul_certs"

private def ensureScratchSpec1Cert (certDir : System.FilePath) (tag : String) (cone : AigerSeq) :
    IO (ByteArray × ByteArray) := do
  IO.FS.createDirAll certDir
  let aigBA := ByteArray.mk (encodeAigerSeq cone).toArray
  let aigPath := certDir / s!"{tag}.aig"
  let artPath := certDir / s!"{tag}_s1.art"
  let mut needGen := !(← artPath.pathExists)
  if !needGen then
    if ← aigPath.pathExists then
      let prev ← IO.FS.readBinFile aigPath
      if prev != aigBA then needGen := true
    else needGen := true
  if needGen then
    IO.FS.writeBinFile aigPath aigBA
    let runner ← resolveAriscaRunner
    let out ← IO.Process.output
      { cmd := runner
      , args := #["--aig", aigPath.toString, "--spec", "1", "--art-out", artPath.toString] }
    unless out.exitCode == 0 do
      throw <| IO.userError s!"arisca_runner failed on {tag} (rc={out.exitCode}): {out.stderr}"
  let artBA ← IO.FS.readBinFile artPath
  return (aigBA, artBA)

private def wordsToByteArrayLE (ws : List Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (4 * ws.length)
  for w in ws do
    out := out.push (UInt8.ofNat (w &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 8) &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 16) &&& 0xFF))
    out := out.push (UInt8.ofNat ((w >>> 24) &&& 0xFF))
  return out

private def mkPackedPermExpr (p : PackedPerm16k) : Lean.Expr :=
  mkAppN (mkConst ``PackedPerm16k.mk)
    #[mkNatLit p.c0, mkNatLit p.c1, mkNatLit p.c2, mkNatLit p.c3,
      mkNatLit p.c4, mkNatLit p.c5, mkNatLit p.c6, mkNatLit p.c7]

private def declareKernelBijectiveRMap11849 (ns : Name) (fullRMap : RMap) :
    MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let (fwd, inv) ← IO.ofExcept <| PackedPerm16k.rmapToCheckedPerm fullRMap 11849
  let fwdNm := ns ++ `rmapFwd; let invNm := ns ++ `rmapInv
  let chkNm := ns ++ `rmap_checked; let rmapNm := ns ++ `rmap
  let bijNm := ns ++ `bijective_rmap_11849
  let permTy := mkConst ``PackedPerm16k
  addDeclHB <| .defnDecl
    { name := fwdNm, levelParams := [], type := permTy, value := mkPackedPermExpr fwd
    , hints := .regular 0, safety := .safe }
  addDeclHB <| .defnDecl
    { name := invNm, levelParams := [], type := permTy, value := mkPackedPermExpr inv
    , hints := .regular 0, safety := .safe }
  let nE := mkNatLit 11849
  let chkApp := mkApp3 (mkConst ``PackedPerm16k.checkPermBijective)
    nE (mkConst fwdNm) (mkConst invNm)
  addDeclHB <| .thmDecl
    { name := chkNm, levelParams := [], type := ← mkEq chkApp (mkConst ``Bool.true)
    , value := ← mkEqRefl (mkConst ``Bool.true) }
  let rmapVal := mkAppN (mkConst ``PackedPerm16k.permFn)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
  let finN := mkApp (mkConst ``Fin) stateSzE
  addDeclHB <| .defnDecl
    { name := rmapNm, levelParams := [], type := ← mkArrow finN finN, value := rmapVal
    , hints := .abbrev, safety := .safe }
  let bijVal := mkAppN (mkConst ``PackedPerm16k.bijectiveRMap_of_checkedPerm)
    #[nE, mkConst fwdNm, mkConst invNm, mkConst chkNm]
  let bijTy := mkApp2 (mkConst ``BijectiveRMap) stateSzE (mkConst rmapNm)
  addDeclHB <| .defnDecl
    { name := bijNm, levelParams := [], type := bijTy, value := bijVal
    , hints := .regular 0, safety := .safe }
  return (mkConst rmapNm, mkConst bijNm, mkConst fwdNm, mkConst invNm, mkConst chkNm)

private def packInvBitMask (rm : RMap) : Nat := Id.run do
  let mut mask : Nat := 0
  for u in [0:rm.entries.size] do
    match rm.entries.getD u .free with
    | .goldBit _ true => mask := mask ||| (1 <<< u)
    | _ => pure ()
  return mask

private def findMutantCexHints (p : CecProb) : Option ByteArray := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let total := nPi + 1 + nG
  let mut vals : Array UInt64 := Array.replicate total 0
  let mut rng : UInt64 := 0x9E3779B97F4A7C15
  let nextRand (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
  for round in [0:32] do
    vals := vals.set! 0 0
    for k in [0:nPi] do
      rng := nextRand rng
      let w : UInt64 :=
        if round == 0 then rng ||| nextRand rng
        else if round == 1 then rng &&& nextRand rng
        else rng
      vals := vals.set! (k + 1) w
    for i in [0:nG] do
      let (la, lb) := p.orig.nodes[i]!
      let va := vals.getD (la >>> 1).toNat 0
      let vb := vals.getD (lb >>> 1).toNat 0
      let ea := if (la &&& 1) == 1 then ~~~va else va
      let eb := if (lb &&& 1) == 1 then ~~~vb else vb
      vals := vals.set! (nPi + 1 + i) (ea &&& eb)
    let mut diff : UInt64 := 0
    for (l1, l2) in p.outs do
      let v1 := vals.getD (l1 >>> 1).toNat 0
      let v2 := vals.getD (l2 >>> 1).toNat 0
      let e1 := if (l1 &&& 1) == 1 then ~~~v1 else v1
      let e2 := if (l2 &&& 1) == 1 then ~~~v2 else v2
      diff := diff ||| (e1 ^^^ e2)
    if diff != 0 then
      let mut lane : Nat := 0
      for b in [0:64] do
        if ((diff >>> b.toUInt64) &&& 1) == 1 then lane := b; break
      let nWords := (nPi + 31) / 32
      let mut piWords : Array UInt32 := Array.replicate nWords 0
      for k in [0:nPi] do
        let w := vals.getD (k + 1) 0
        if ((w >>> lane.toUInt64) &&& 1) == 1 then
          let wi := k / 32
          let bit := (1 : UInt32) <<< (k % 32).toUInt32
          piWords := piWords.set! wi (piWords[wi]! ||| bit)
      return some (ByteArray.mk (encodeCecHints [.cexPi piWords]).toArray)
  return none

/-! ## 2. Phased Live-Silicon Zero-Gap Attestation Pipeline (Phases 1–5) -/

private structure Phase1State where
  t0      : Nat
  tSha    : Nat
  nlBytes : ByteArray

private structure Phase2State where
  lowered    : LoweredBioModule
  fullRMap   : RMap
  piAl       : BioPiAlignment
  poAl       : BioPoAlignment
  rmapC      : Lean.Expr
  bijC       : Lean.Expr
  rmapFwdC   : Lean.Expr
  rmapInvC   : Lean.Expr
  rmapChkC   : Lean.Expr
  elabWireBA : ByteArray
  elagWire   : ElabAigWire
  gImplRaw   : AigerSeq
  hElabPost  : Lean.Expr
  hVspPost   : Lean.Expr
  tElabAig   : Nat

private structure MulLaneData where
  gGold   : AigerSeq
  gImpl   : AigerSeq
  gGoldP  : AigerSeq
  gImplP  : AigerSeq
  fwdPerm : Array Nat
  invPerm : Array Nat
  gAigBA  : ByteArray
  gArtBA  : ByteArray
  iAigBA  : ByteArray
  iArtBA  : ByteArray
  bvpBA   : ByteArray

private structure Phase3State where
  gGold        : AigerSeq
  pkgBA        : ByteArray
  mwwBA        : ByteArray
  emapBA       : ByteArray
  bundle       : FullMiterTrimBundle
  hSh47        : bundle.shards.size = 47
  shellTw      : TrimShardWitness
  goldCutBA    : ByteArray
  implCutBA    : ByteArray
  cutsAndSubBA : ByteArray
  bvpLanesBA   : ByteArray
  linkWitBA    : ByteArray
  mulLanes     : Array MulLaneData
  brTieTw      : TrimShardWitness
  mutTw        : TrimShardWitness
  mutHintsBA   : ByteArray
  tGoldMs      : Nat
  tPrep        : Nat

private structure Phase4State where
  hModWordPost  : Lean.Expr
  hEmapPost     : Lean.Expr
  trimPrfs      : Array Lean.Expr
  hCoverPost    : Lean.Expr
  hGoldCutPost  : Lean.Expr
  hImplCutPost  : Lean.Expr
  hMulLinkPost  : Lean.Expr
  cecPrfs       : Array Lean.Expr
  hShellCecPost : Lean.Expr
  arPostPrfs    : Array Lean.Expr
  tBound        : Nat
  tCover        : Nat
  tMulCut       : Nat
  tCec          : Nat
  tAr           : Nat

/-- Phase 1: Fail-closed locate + verified x86-64 SHA-256 attestation of `bio_netlist_redacted.v`.
-/
private def phase1AttestNetlistSha256 : MetaM Phase1State := do
  let t0 ← IO.monoMsNow
  let nlPath ← bioNetlistPath
  let nlBytes ← IO.FS.readBinFile nlPath
  if isPlaceholderBytes nlBytes then
    throwError "BioLiveWholeBlock: refusing to run on in-repo placeholder `{nlPath}`"
  unless nlBytes.size == bioNetlistSize do
    throwError "BioLiveWholeBlock: size mismatch {nlBytes.size} != {bioNetlistSize}"
  let (res, hPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[nlBytes] {}
  unless res.rc == 1 && res.outputs.size == 1 do
    throwError "BioLiveWholeBlock: sha256HashProc failed (rc={res.rc}, nOut={res.outputs.size})"
  let gotBA := res.outputs[0]!
  unless gotBA.toList == bioNetlistSha256Bytes do
    throwError "BioLiveWholeBlock: SHA-256 mismatch against pinned BioArtifacts.bioNetlistSha256"
  let parts ← Core.withCurrHeartbeats <| Tier1.PostKit.destructNativePost hPost 1 (some 1)
  let msgSb := parts.inSbs[0]!
  let outSb := (parts.outSbs?.getD #[])[0]!
  let expectedE := mkConst ``bioNetlistSha256Bytes
  let hOut := Tier1.PostKit.mkSbToListEqOfList outSb expectedE
  let prf := mkApp6 (mkConst ``bioSha256Digest_eq_of_runExecPost)
    msgSb outSb parts.rcE expectedE hPost hOut
  let bytesNm := liveNs ++ `bioNetlist_bytes
  addDeclHB <| .defnDecl
    { name := bytesNm, levelParams := [], type := mkConst ``SizedBytes, value := msgSb
    , hints := .regular 0, safety := .safe }
  let thmTy ← mkEq
    (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst bytesNm)))
    expectedE
  addDeclHB <| .thmDecl
    { name := liveNs ++ `bioNetlist_sha256_verified, levelParams := []
    , type := thmTy, value := prf }
  let tSha := (← IO.monoMsNow) - t0
  IO.println s!"  [Phase 1] SHA-256 attested in {tSha} ms"
  return { t0, tSha, nlBytes }

/-- Phase 2: Elaborate `11,849`-FF `bio_bdma` + kernel `BijectiveRMap 11849` + `ELAG` + `VSP1`. -/
private def phase2ElabAndAttestFrontend (st1 : Phase1State) : MetaM Phase2State := do
  let rawDesign ← IO.ofExcept <| parseDesign (String.fromUTF8! st1.nlBytes)
  let (classified, _, _) ← IO.ofExcept <| classifyBioDesign rawDesign true
  let some rawTop := rawDesign.findModule? bioTopModName
    | throwError "BioLiveWholeBlock: top module `{bioTopModName}` not found"
  let cfg := bioTopHarnessCfg rawTop true true false
  let lowered ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified bioTopModName cfg
  let (_, rmBase) ← IO.ofExcept <| buildBio11849RMap lowered.report
  let piAl ← IO.ofExcept <|
    buildBioPiAlignment lowered.elabBase lowered.domains lowered.piBitKeysMsb
  let poAl ← IO.ofExcept <| buildBioPoAlignment lowered.poBitKeysMsb
  if !poAl.unexpectedImplPos.isEmpty || poAl.mappedGoldPoCount != 1297 ||
      poAl.bridgeFuncTieOffs.size != 135 || poAl.excludedBridgeNonFuncCount != 31 then
    throwError "BioLiveWholeBlock: PO/bridge tie-off alignment check failed"
  let funcTies := piAl.goldPiConsts.filter fun (k, _) => k == 1031 || k == 1032 || k == 1038
  unless funcTies.length == 3 do
    throwError "BioLiveWholeBlock: expected 3 DFT/BIST ties, got {funcTies.length}"
  let fullRMap : RMap := { rmBase with piConsts := funcTies }
  unless checkBijectivePermRMap fullRMap 11849 do
    throwError "BioLiveWholeBlock: checkBijectivePermRMap(11849) failed"
  let (rmapC, bijC, rmapFwdC, rmapInvC, rmapChkC) ←
    declareKernelBijectiveRMap11849 liveNs fullRMap
  let tElab0 ← IO.monoMsNow
  let (gImplRaw, elagWire) ← IO.ofExcept <| emitElabAigWitness lowered.elabNet
  let elabWireBA := fastEncodeElabAigWireBA elagWire
  let (elabRes, hElabPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``elabAigCheckProc) #[elabWireBA] {}
  unless elabRes.rc == 1 do
    throwError "BioLiveWholeBlock: elabAigCheckProc returned rc={elabRes.rc} (expected 1)"
  let (elabSbs, elabOutsE) ← Core.withCurrHeartbeats <| destructNativePost hElabPost 1
  let elabSb := elabSbs[0]!
  let elabBytesNm := liveNs ++ `elabAigWire_bytes
  addDeclHB <| .defnDecl
    { name := elabBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := elabSb
    , hints := .regular 0, safety := .safe }
  let elabThmTy ← mkEq
    (mkApp (mkConst ``checkElabAigWire) (mkApp (mkConst ``SizedBytes.toList) (mkConst elabBytesNm)))
    (mkConst ``Bool.true)
  addDeclHB <| .thmDecl
    { name := liveNs ++ `elab_aig_11849_verified, levelParams := []
    , type := elabThmTy
    , value := mkApp3 (mkConst ``checkElabAigWire_of_runExecPost) elabSb elabOutsE hElabPost }
  let vspBA ← IO.ofExcept <|
    emitElabVerilogSpanWitnessBA st1.nlBytes lowered.elabNet elagWire elabWireBA
  let (vspRes, hVspPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``verilogSpanCheckProc) #[st1.nlBytes, elabWireBA, vspBA] {}
  unless vspRes.rc == 1 do
    throwError "BioLiveWholeBlock: verilogSpanCheckProc returned rc={vspRes.rc} (expected 1)"
  let tElabAig := (← IO.monoMsNow) - tElab0
  IO.println s!"  [Phase 2] Elab + BijectiveRMap 11849 + ELAG + VSP1 OK in {tElabAig} ms"
  return {
    lowered, fullRMap, piAl, poAl, rmapC, bijC, rmapFwdC, rmapInvC, rmapChkC,
    elabWireBA, elagWire, gImplRaw, hElabPost, hVspPost, tElabAig
  }

/-- Phase 3: Lower Gold `qBioBdmaSiliconWrap` (`59` modular fns) + `MWW1` + `EMAP` + `47` shards +
`po_bridge_tieoffs_135` + live mutant `mut_po_irq0`. -/
private def phase3PrepareWitnesses (st1 : Phase1State) (st2 : Phase2State) : MetaM Phase3State := do
  let poIdxs : Array Nat := Array.range 1297
  let mut poMap : Array Nat := Array.mkEmpty 1297
  for j in [0:1297] do
    let some implPo := st2.poAl.goldPoToImplPo.getD j none
      | throwError "BioLiveWholeBlock: missing impl PO for Gold PO {j}"
    poMap := poMap.push implPo
  let pkgBA := encodeModWordPkgBA bioBdmaModWordPkg
  let tGold0 ← IO.monoMsNow
  let (gGold, mwwBA) ← IO.ofExcept <| buildBaochipModWordToMiterWitnessBA bioBdmaModWordPkg
    BioBdmaSiliconWrapIn.qtype.size BioBdmaState.qtype.size BioBdmaOut.qtype.size
    {} st2.fullRMap poIdxs
  let tGoldMs := (← IO.monoMsNow) - tGold0
  let gImpl ← IO.ofExcept <| remapImplAigerToGoldIo st2.gImplRaw gGold.I gGold.O
    st2.piAl.implPiToGoldPi st2.poAl.goldPoToImplPo st2.lowered.piBitKeysMsb
    st2.lowered.domains.size
  let (nonMulShards, poShards, mulShard) ← IO.ofExcept <| buildBioWave3CecShards st2.fullRMap
  let all47Specs := nonMulShards ++ poShards ++ #[mulShard]
  let bundle ← IO.ofExcept <| buildFullMiterAndTrimShards gGold gImpl st2.fullRMap all47Specs
  if hSh : bundle.shards.size != 47 then
    throwError "BioLiveWholeBlock: expected 47 trimmed shards, got {bundle.shards.size}"
  else
  have hSh47 : bundle.shards.size = 47 := by simpa using hSh
  let (_, emapBA) ← IO.ofExcept <| emitElabToMiterWitnessFromRemapBA
    st2.elagWire gImpl bundle.origProb gGold.I st2.piAl.implPiToGoldPi st2.fullRMap poMap gGold.A
  -- Prepare Shard 47 (`mul_rd_ff_256`, 4 x 64 = 256 FFs): MulCut v2 + shell + 4 ARiSCA lanes
  let mut mulGoldIdxs : Array Nat := Array.mkEmpty 256
  for c in [0:4] do
    let idxs ← IO.ofExcept <|
      selectPathRangeIndices BioBdmaState.qtype ["cores", toString c, "pcpi_mul", "rd"]
    mulGoldIdxs := mulGoldIdxs ++ idxs
  let mulImplIdxs ← IO.ofExcept <| goldLatchesToImplLatches st2.fullRMap 11849 mulGoldIdxs
  let (gGoldShell, gGoldLanes) ← IO.ofExcept <| buildBioGoldMulShellAndLanes gGold mulGoldIdxs
  let (gImplShell, gImplLanes) ← IO.ofExcept <|
    buildBioImplMulShellAndLanes st2.lowered gGold.I gGold.O
      st2.piAl.implPiToGoldPi st2.poAl.goldPoToImplPo mulImplIdxs st2.fullRMap
  let mul47Tw := bundle.shards[46]'(by rw [hSh47]; decide)
  let (pG, goldCutBA, pI, implCutBA) ← IO.ofExcept <|
    NativeWitnessEmit.buildMulCutWitnessOnSubProb gGold gImpl gGoldShell gGoldLanes
      gImplShell gImplLanes st2.fullRMap mulImplIdxs mul47Tw.subProb
  let (shellOrigProb, shellOutsArr, shellLatchOutIdx) ←
    IO.ofExcept <| NativeWitnessEmit.fastBuildStepMiterProb gGoldShell gImplShell st2.fullRMap
  let shellOutIdxs := mulImplIdxs.filterMap fun u => shellLatchOutIdx.getD u none
  let shellTw ← IO.ofExcept <|
    trimCecProbShard "mul_rd_256_shell" shellOrigProb shellOutsArr shellOutIdxs
  let certDir ← resolveCertDir
  let mut bvpBatch : Array ByteArray := Array.mkEmpty 4
  let mut laneSlices : Array (Nat × Nat) := Array.mkEmpty 4
  let mut mulLanes : Array MulLaneData := Array.mkEmpty 4
  for c in [0:4] do
    let lo := 64 * c
    laneSlices := laneSlices.push (lo, 64)
    let lanePoIdxs := (Array.range 64).map (· + lo)
    let lSp ← IO.ofExcept <| slicePairCoiComb gGoldLanes gImplLanes st2.fullRMap #[] lanePoIdxs
    if lSp.gGold.I != 66 || lSp.gImpl.I != 66 || lSp.gGold.O != 64 || lSp.gImpl.O != 64 then
      throwError "BioLiveWholeBlock: unexpected mul lane {c} dims"
    let some ws := encodeAigPairToBvp1 lSp.gGold lSp.gImpl
      | throwError "BioLiveWholeBlock: encodeAigPairToBvp1 failed on mul lane {c}"
    let bvpBA := wordsToByteArrayLE ws
    bvpBatch := bvpBatch.push bvpBA
    let (fwdPerm, invPerm) ← IO.ofExcept <| findMul33PiPerm lSp.gGold
    let gGoldP := permuteAigPis invPerm lSp.gGold
    let gImplP := permuteAigPis invPerm lSp.gImpl
    let (gAigBA, gArtBA) ← ensureScratchSpec1Cert certDir s!"wb_gold_mul{c}_p" gGoldP
    let (iAigBA, iArtBA) ← ensureScratchSpec1Cert certDir s!"wb_impl_mul{c}_p" gImplP
    mulLanes := mulLanes.push
      { gGold := lSp.gGold, gImpl := lSp.gImpl, gGoldP, gImplP, fwdPerm, invPerm
      , gAigBA, gArtBA, iAigBA, iArtBA, bvpBA }
  let (cutsAndSubBA, bvpLanesBA, linkWitBA) ← IO.ofExcept <|
    NativeWitnessEmit.buildMulCutLinkWitness gGold gImpl gGoldLanes gImplLanes st2.fullRMap
      mul47Tw shellTw pG pI goldCutBA implCutBA laneSlices bvpBatch
  let brTieProb ← IO.ofExcept <|
    buildBridgeTieOffCecProb st2.gImplRaw st2.poAl.bridgeFuncTieOffs
  let brTieOuts := brTieProb.outs.toArray
  let brTieTw ← IO.ofExcept <|
    trimCecProbShard "po_bridge_tieoffs_135" brTieProb brTieOuts (Array.range brTieOuts.size)
  let some irqIdx := (buildPathBitIndexMap BioBdmaOut.qtype).get? (["irq"], 0)
    | throwError "BioLiveWholeBlock: missing irq[0] in BioBdmaOut"
  let gGoldMut : AigerSeq :=
    { gGold with outs := gGold.outs.set! irqIdx (gGold.outs.getD irqIdx 0 ^^^ 1) }
  let (mutProb, mutOutsArr, _) ← IO.ofExcept <| fastBuildStepMiterProb gGoldMut gImpl st2.fullRMap
  let mutTw ← IO.ofExcept <| trimCecProbShard "mut_po_irq0" mutProb mutOutsArr #[irqIdx]
  let some mutHintsBA := findMutantCexHints mutTw.subProb
    | throwError "BioLiveWholeBlock: could not find CEX hint for mut_po_irq0"
  let tPrep := (← IO.monoMsNow) - st1.t0
  IO.println <| s!"  [Phase 3] Gold W2AG (A={gGold.A}) + 47 shards + MulCut + EMAP + mut OK " ++
    s!"({tPrep} ms)"
  return {
    gGold, pkgBA, mwwBA, emapBA, bundle, hSh47, shellTw, goldCutBA, implCutBA,
    cutsAndSubBA, bvpLanesBA, linkWitBA, mulLanes, brTieTw, mutTw, mutHintsBA, tGoldMs, tPrep
  }

/-- Phase 4: Execute verified x86-64 JIT checkers (`MWW1`, `EMAP`, `47 × trimWitnessProc`,
`maskCoverProc`, `2 × aigCutSubstCheckProc`, `mulCutLinkCheckProc`, `46 × non-mul + 1 × shell +
1 × bridge tie-offs + 1 × mutant cecProc`, `8 × ariscaProc`). -/
private def phase4RunJitChecks (st2 : Phase2State) (st3 : Phase3State) : MetaM Phase4State := do
  let tBound0 ← IO.monoMsNow
  let (mwRes, hModWordPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``modWordToMiterCheckProc) #[st3.pkgBA, st3.bundle.origCec2BA, st3.mwwBA] {}
  unless mwRes.rc == 1 do
    throwError "BioLiveWholeBlock: modWordToMiterCheckProc returned rc={mwRes.rc} (expected 1)"
  let (emapRes, hEmapPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``elabToMiterCheckProc) #[st2.elabWireBA, st3.bundle.origCec2BA, st3.emapBA] {}
  unless emapRes.rc == 1 do
    throwError "BioLiveWholeBlock: elabToMiterCheckProc returned rc={emapRes.rc} (expected 1)"
  let tBound := (← IO.monoMsNow) - tBound0
  let tCover0 ← IO.monoMsNow
  let trimBatch := st3.bundle.shards.map fun tw =>
    #[st3.bundle.origCec2BA, tw.subCec2BA, tw.witBA]
  let trimResults ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExecBatch (mkConst ``trimWitnessProc) trimBatch {}
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty 47
  for i in [0:47] do
    unless (trimResults[i]!).1.rc == 1 do
      throwError "BioLiveWholeBlock: trimWitnessProc shard {i} rc={(trimResults[i]!).1.rc}"
    trimPrfs := trimPrfs.push (trimResults[i]!).2
  let (covRes, hCoverPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkApp (mkConst ``maskCoverProc) (mkNatLit maskCoverCapBio)) #[st3.bundle.coverBA] {}
  unless covRes.rc == 1 do
    throwError "BioLiveWholeBlock: maskCoverProc returned rc={covRes.rc} (expected 1)"
  let tCover := (← IO.monoMsNow) - tCover0
  let tCut0 ← IO.monoMsNow
  let cutResults ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExecBatch
    (mkConst ``aigCutSubstCheckProc) #[#[st3.goldCutBA], #[st3.implCutBA]] {}
  for i in [0:2] do
    unless (cutResults[i]!).1.rc == 1 do
      throwError "BioLiveWholeBlock: aigCutSubstCheckProc {i} rc={(cutResults[i]!).1.rc}"
  let hGoldCutPost := (cutResults[0]!).2
  let hImplCutPost := (cutResults[1]!).2
  let (linkRes, hMulLinkPost) ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExec
    (mkConst ``mulCutLinkCheckProc) #[st3.cutsAndSubBA, st3.bvpLanesBA, st3.linkWitBA] {}
  unless linkRes.rc == 1 do
    throwError "BioLiveWholeBlock: mulCutLinkCheckProc returned rc={linkRes.rc} (expected 1)"
  let tMulCut := (← IO.monoMsNow) - tCut0
  let tCec0 ← IO.monoMsNow
  let mut cecBatch : Array (Array ByteArray) := Array.mkEmpty 49
  let mut cecWant : Array UInt64 := Array.mkEmpty 49
  for i in [0:46] do
    if hlt : i < st3.bundle.shards.size then
      cecBatch := cecBatch.push #[(st3.bundle.shards[i]'hlt).subCec2BA, ByteArray.empty]
      cecWant := cecWant.push 20
  cecBatch := cecBatch.push #[st3.brTieTw.subCec2BA, ByteArray.empty]
  cecWant := cecWant.push 20
  cecBatch := cecBatch.push #[st3.mutTw.subCec2BA, st3.mutHintsBA]
  cecWant := cecWant.push 10
  cecBatch := cecBatch.push #[st3.shellTw.subCec2BA, ByteArray.empty]
  cecWant := cecWant.push 20
  let cecProcE := mkApp (mkConst ``cecProc) (mkNatLit cecWorkCapBio)
  let cecResults ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExecBatch cecProcE cecBatch {}
  let mut cecPrfs : Array Lean.Expr := Array.mkEmpty 48
  for i in [0:49] do
    let got := (cecResults[i]!).1.rc; let want := cecWant[i]!
    unless got == want do
      throwError "BioLiveWholeBlock: cecProc item {i} returned rc={got} (expected {want})"
    if i < 48 then cecPrfs := cecPrfs.push (cecResults[i]!).2
  let hShellCecPost := (cecResults[48]!).2
  let tCec := (← IO.monoMsNow) - tCec0
  let tAr0 ← IO.monoMsNow
  let mut arBatch : Array (Array ByteArray) := Array.mkEmpty 8
  for lane in st3.mulLanes do
    arBatch := arBatch.push #[lane.gAigBA, lane.gArtBA]
    arBatch := arBatch.push #[lane.iAigBA, lane.iArtBA]
  let arProcE := mkApp (mkConst ``ariscaProc) (mkNatLit ariscaWorkCapBio)
  let arResults ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExecBatch arProcE arBatch {}
  let mut arPostPrfs : Array Lean.Expr := Array.mkEmpty 8
  for i in [0:8] do
    let got := (arResults[i]!).1.rc
    unless got == 20 do
      throwError "BioLiveWholeBlock: ariscaProc item {i} returned rc={got} (expected 20)"
    arPostPrfs := arPostPrfs.push (arResults[i]!).2
  let tAr := (← IO.monoMsNow) - tAr0
  IO.println <| s!"  [Phase 4] JIT checks OK: bound={tBound}ms cover={tCover}ms " ++
    s!"mulCut={tMulCut}ms cec={tCec}ms arisca={tAr}ms"
  return {
    hModWordPost, hEmapPost, trimPrfs, hCoverPost, hGoldCutPost, hImplCutPost, hMulLinkPost,
    cecPrfs, hShellCecPost, arPostPrfs, tBound, tCover, tMulCut, tCec, tAr
  }

/-! ## 3. Phase 5: Symbolic `SizedBytes` Slice Assembly & Ground Theorem Declaration -/

private structure BioShardProofs where
  origHdr20Sb : Lean.Expr
  origBodySb  : Lean.Expr
  nonMulListE : Lean.Expr
  mulTriple   : Lean.Expr
  mulSubSb    : Lean.Expr
  hOrigHdrV   : Lean.Expr
  hOrigBodyV  : Lean.Expr
  hOrigSplit  : Lean.Expr
  hOrigHdrLen : Lean.Expr
  hOrigOutEq  : Lean.Expr
  hOutValid   : Lean.Expr
  hAlign      : Lean.Expr
  hOrigIdxLen : Lean.Expr
  hTrimAll    : Lean.Expr
  hEntEq      : Lean.Expr
  hCovSplit   : Lean.Expr
  hNonMulAll  : Lean.Expr

private def buildBioPkgEqProof (ns : Name) (pkgC : Lean.Expr) : MetaM Lean.Expr := do
  let sbTy := mkConst ``SizedBytes
  let pkgVal := (← getConstInfo ``bioBdmaModWordPkg).value!
  let mut cur := (pkgVal.getArg! 0).getArg! 1
  let mut fnExprs : Array Lean.Expr := #[]
  while true do
    match cur with
    | .letE _ _ v b _ => cur := b.instantiate1 v
    | _ =>
      if cur.isAppOfArity ``List.cons 3 then
        fnExprs := fnExprs.push (cur.getArg! 1)
        cur := cur.getArg! 2
      else break
  let fns := bioBdmaModWordPkg.fns
  if fnExprs.size != fns.size then
    let msg := s!"BioLiveWholeBlock: expected {fns.size} fn exprs in bioBdmaModWordPkg, " ++
      s!"got {fnExprs.size}"
    throwError "{msg}"
  let mut litExprs : Array Lean.Expr := Array.mkEmpty fns.size
  let mut eqPrfs : Array Lean.Expr := Array.mkEmpty fns.size
  let encFnC := mkConst ``encodeModWordFnSizedFast
  for i in [0:fns.size] do
    let litE := mkSbLit (encodeModWordFnBA fns[i]!)
    litExprs := litExprs.push litE
    let lhs := mkApp encFnC fnExprs[i]!
    let ty ← mkEq lhs litE
    let nm := ns ++ Name.mkSimple s!"_chk_pkgFn_{i}"
    addDeclHB <| .thmDecl
      { name := nm, levelParams := [], type := ty, value := mkDefEqRefl sbTy lhs litE }
    eqPrfs := eqPrfs.push (mkConst nm)
  let nilSb := mkApp (mkConst ``List.nil [.zero]) sbTy
  let mut hMap :=
    mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``List [.zero]) sbTy) nilSb
  let mut lhsAcc := nilSb
  let mut rhsAcc := nilSb
  for revI in [0:fns.size] do
    let i := fns.size - 1 - revI
    let lhsI := mkApp encFnC fnExprs[i]!
    let rhsI := litExprs[i]!
    hMap := mkAppN (mkConst ``list_cons_eq) #[sbTy, lhsI, rhsI, lhsAcc, rhsAcc, eqPrfs[i]!, hMap]
    lhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy lhsI lhsAcc
    rhsAcc := mkApp3 (mkConst ``List.cons [.zero]) sbTy rhsI rhsAcc
  let hConcat := mkDefEqRefl sbTy
    (mkApp2 (mkConst ``sbConcatFast)
      (mkApp (mkConst ``ZeroGapSlice.encodeModWordPkgHdrSized) (mkNatLit fns.size))
      (mkApp (mkConst ``sbConcatListFast) rhsAcc))
    pkgC
  addCheckedThm ns "pkgEq" <| mkAppN (mkConst ``bioBdmaQuartzPkgSb_eq_of_fnLits)
    #[pkgC, rhsAcc, mkBltLen pkgC, hMap, hConcat]

private def buildBioShardProofs (ns : Name) (st3 : Phase3State) (st4 : Phase4State)
    (origSb coverSb : Lean.Expr) : MetaM BioShardProofs := do
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let pairSbTy ← mkAppM ``Prod #[sbTy, sbTy]
  let tripleSbTy ← mkAppM ``Prod #[sbTy, pairSbTy]
  let mut tripleExprs : Array Lean.Expr := Array.mkEmpty 47
  let mut outValPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut alignPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut origIdxPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut trimPrfs : Array Lean.Expr := Array.mkEmpty 47
  let mut nonMulEquivPrfs : Array Lean.Expr := Array.mkEmpty 46
  for i in [0:47] do
    let some tw := st3.bundle.shards[i]?
      | throwError "BioLiveWholeBlock: missing trimmed shard {i}"
    let hTrim := st4.trimPrfs[i]!
    let (tSbs, oT) ← Core.withCurrHeartbeats <| destructNativePost hTrim 3
    let subSb := tSbs[1]!; let witSb := tSbs[2]!
    let origIdxSb := mkSbLit (encodeU32ArrayBA tw.origIdx)
    let outIdxsSb := mkSbLit (encodeU32ArrayBA tw.outIdx)
    let hdr20Sb := mkSbLit (tw.subCec2BA.extract 0 20)
    let bodySb := mkSbLit (tw.subCec2BA.extract 20 tw.subCec2BA.size)
    let pairE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy sbTy origIdxSb outIdxsSb
    let tripleE := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sbTy pairSbTy subSb pairE
    tripleExprs := tripleExprs.push tripleE
    let hV1 := mkSbValidProof origIdxSb; let hV2 := mkSbValidProof outIdxsSb
    outValPrfs := outValPrfs.push hV2
    let hMod := mkDefEqRefl natTy
      (← mkAppM ``HMod.hMod #[mkApp (mkConst ``SizedBytes.len) outIdxsSb, mkNatLit 4]) (mkNatLit 0)
    alignPrfs := alignPrfs.push (mkApp2 (mkConst ``sb_toList_len_mod4_eq_zero) outIdxsSb hMod)
    let hHdrV := mkSbValidProof hdr20Sb; let hBodyV := mkSbValidProof bodySb
    let hSubSplit := mkSbConcatEq hdr20Sb bodySb subSb
    let hHdrLen ← mkDecideProof (← mkLe (mkNatLit 16) (mkApp (mkConst ``SizedBytes.len) hdr20Sb))
    let rd12 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) hdr20Sb) (mkNatLit 12))
    let hMatch := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) origIdxSb)
      (← mkMul (mkNatLit 4) rd12)
    origIdxPrfs := origIdxPrfs.push <|
      mkAppN (mkConst ``origIdx_len_eq_of_cecHdr20)
        #[origIdxSb, subSb, hdr20Sb, bodySb, hHdrV, hBodyV, hSubSplit, hHdrLen, hMatch]
    let hWitSplit := mkSbConcatEq origIdxSb outIdxsSb witSb
    trimPrfs := trimPrfs.push <|
      mkAppN (mkConst ``trimWitnessPost_of_sbSplit)
        #[origSb, subSb, witSb, origIdxSb, outIdxsSb, oT, hV1, hV2, hWitSplit, hTrim]
    if i < 46 then
      let hCec := st4.cecPrfs[i]!
      let (cSbs, oC) ← destructNativePost hCec 2
      nonMulEquivPrfs := nonMulEquivPrfs.push <|
        mkAppN (mkConst ``miterEquiv_of_cecRunExecPost)
          #[mkNatLit cecWorkCapBio, subSb, cSbs[1]!, oC, hCec]
  let nonMulTriples := tripleExprs.extract 0 46
  let mulTriple := tripleExprs[46]!
  let mulSubSb := mulTriple.getArg! 2
  let nonMulListE := nonMulTriples.foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)
  let mkAllForall (prfs : Array Lean.Expr) (mkProp : Lean.Expr → MetaM Lean.Expr) :
      MetaM Lean.Expr := do
    let (_, p) ← buildListForallGen tripleSbTy tripleExprs prfs mkProp; return p
  let hOutValid ← mkAllForall outValPrfs fun tF => do
    pure (mkApp (mkConst ``SizedBytes.Valid) (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]))
  let hAlign ← mkAllForall alignPrfs fun tF => do
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let l ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s2]
    mkEq (← mkAppM ``HMod.hMod #[l, mkNatLit 4]) (mkNatLit 0)
  let hOrigIdxLen ← mkAllForall origIdxPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]; let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      let lenL ← mkAppM ``List.length #[mkApp (mkConst ``SizedBytes.toList) s1]
      let gSz ← mkAppM ``Array.size
        #[mkApp (mkConst ``Aig.nodes) (mkApp (mkConst ``CecProb.orig) pF)]
      mkForallFVars #[pF] (mkForall `hSub .default parseTy (← mkEq lenL (← mkMul (mkNatLit 4) gSz)))
  let hTrimAll ← mkAllForall trimPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    let s1 ← mkAppM ``Prod.fst #[← mkAppM ``Prod.snd #[tF]]
    let s2 ← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]]
    let witL ← mkAppM ``HAppend.hAppend
      #[mkApp (mkConst ``SizedBytes.toList) s1, mkApp (mkConst ``SizedBytes.toList) s2]
    let insArr ← mkArrayLit (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      [mkApp (mkConst ``SizedBytes.toList) origSb, mkApp (mkConst ``SizedBytes.toList) s0, witL]
    let pred ← withLocalDeclD `obs (mkConst ``NativeObs) fun obsF => do
      let p1 := mkApp2 (mkConst ``trimWitnessPost) insArr obsF
      let p2 ← mkEq (mkApp (mkConst ``NativeObs.rc) obsF)
        (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1))
      mkLambdaFVars #[obsF] (mkApp2 (mkConst ``And) p1 p2)
    mkAppM ``Exists #[pred]
  let (_, hNonMulAll) ← buildListForallGen tripleSbTy nonMulTriples nonMulEquivPrfs fun tF => do
    let s0 ← mkAppM ``Prod.fst #[tF]
    withLocalDeclD `subProb (mkConst ``CecProb) fun pF => do
      let parseTy ← mkEq (mkApp (mkConst ``parseCecProb) (mkApp (mkConst ``SizedBytes.toList) s0))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``CecProb) pF)
      mkForallFVars #[pF] (mkForall `hSub .default parseTy
        (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) pF)))
  let allListE ← mkAppM ``HAppend.hAppend
    #[nonMulListE, mkApp3 (mkConst ``List.cons [.zero]) tripleSbTy mulTriple
      (mkApp (mkConst ``List.nil [.zero]) tripleSbTy)]
  let projOutLam ← withLocalDeclD `t tripleSbTy fun tF => do
    mkLambdaFVars #[tF] (← mkAppM ``Prod.snd #[← mkAppM ``Prod.snd #[tF]])
  let flatListE ← mkAppM ``List.map #[projOutLam, allListE]
  let flatSbE := mkApp (mkConst ``sbConcatList) flatListE
  let origHdr20Sb := mkSbLit (st3.bundle.origCec2BA.extract 0 20)
  let origBodySb := mkSbLit (st3.bundle.origCec2BA.extract 20 st3.bundle.origCec2BA.size)
  let hOrigHdrV := mkSbValidProof origHdr20Sb; let hOrigBodyV := mkSbValidProof origBodySb
  let hOrigSplit := mkSbConcatEq origHdr20Sb origBodySb origSb
  let hOrigHdrLen ← mkDecideProof
    (← mkLe (mkNatLit 20) (mkApp (mkConst ``SizedBytes.len) origHdr20Sb))
  let rd16 := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) origHdr20Sb) (mkNatLit 16))
  let hOrigOutEq := mkDefEqRefl natTy rd16 (mkNatLit st3.bundle.nOrigOuts)
  let hEntEq := mkDefEqRefl natTy
    (← mkAppM ``HDiv.hDiv #[mkApp (mkConst ``SizedBytes.len) flatSbE, mkNatLit 4])
    (mkNatLit st3.bundle.totalCoverEntries)
  let covHdrSbE := mkApp (mkConst ``SizedBytes.ofList)
    (mkApp2 (mkConst ``encodeCoverHdr) (mkNatLit st3.bundle.nOrigOuts)
      (mkNatLit st3.bundle.totalCoverEntries))
  let hCovSplit := mkSbConcatAndListEq covHdrSbE flatListE coverSb
  let hOrigSplit ← addCheckedThm ns "origSplit" hOrigSplit
  let hOrigOutEq ← addCheckedThm ns "origOutEq" hOrigOutEq
  let hOutValid ← addCheckedThm ns "outValid" hOutValid
  let hAlign ← addCheckedThm ns "align" hAlign
  let hOrigIdxLen ← addCheckedThm ns "origIdxLen" hOrigIdxLen
  let hTrimAll ← addCheckedThm ns "trimAll" hTrimAll
  let hEntEq ← addCheckedThm ns "entEq" hEntEq
  let hCovSplit ← addCheckedThm ns "covSplit" hCovSplit
  let hNonMulAll ← addCheckedThm ns "nonMulAll" hNonMulAll
  return { origHdr20Sb, origBodySb, nonMulListE, mulTriple, mulSubSb, hOrigHdrV, hOrigBodyV
         , hOrigSplit, hOrigHdrLen, hOrigOutEq, hOutValid, hAlign, hOrigIdxLen, hTrimAll
         , hEntEq, hCovSplit, hNonMulAll }

private structure BioBoundaryProofs where
  hWordHdr   : Lean.Expr
  hEmapDims  : Lean.Expr
  hOrigAVal  : Lean.Expr
  hMwwInPi   : Lean.Expr
  hMwwInSt   : Lean.Expr
  hEmapPiBnd : Lean.Expr
  hEmapFlop  : Lean.Expr
  hRmapAgree : Lean.Expr
  hPoIdxEq   : Lean.Expr

private def buildBioBoundaryProofs (ns : Name) (st2 : Phase2State) (st3 : Phase3State)
    (invMaskC origSb wordWitSb emapSb : Lean.Expr) (sp : BioShardProofs) :
    MetaM BioBoundaryProofs := do
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
  let inSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaSiliconWrapIn.qtype)
  let outSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaOut.qtype)
  let nFns := rdU32BA st3.mwwBA 4
  let nFr := rdU32BA st3.mwwBA 8
  let nSl := rdU32BA st3.mwwBA 12
  let nSL := rdU32BA st3.mwwBA 16
  let nAux := rdU32BA st3.mwwBA 20
  let rootFrOff := mwwFrameMetaOff nFns + 8 * (nFr - 1)
  let rootBase := rdU32BA st3.mwwBA (rootFrOff + 4)
  let rootSlOff := mwwSlotMetaOff nFns nFr + 12 * rootBase
  let rootInLitOff := rdU32BA st3.mwwBA rootSlOff
  let piByteOff := mwwSlotLitsOff nFns nFr nSl + 4 * rootInLitOff
  let stByteOff := piByteOff + 4 * BioBdmaSiliconWrapIn.qtype.size
  let stEndOff := stByteOff + 4 * BioBdmaState.qtype.size
  let poByteOff := mwwPoIdxOff nFns nFr nSl nSL nAux
  let rmByteOff := mwwRmapOff nFns nFr nSl nSL nAux 1297
  let sliceSb (ba : ByteArray) (lo hi : Nat) : Lean.Expr := mkSbLit (ba.extract lo hi)
  let wHdr40Sb := sliceSb st3.mwwBA 0 40
  let wRest0Sb := sliceSb st3.mwwBA 40 st3.mwwBA.size
  let hWHdrSp := mkSbConcatEq wHdr40Sb wRest0Sb wordWitSb
  let mkHdrRd (off : Nat) : Lean.Expr := mkApp (mkConst ``UInt32.toNat)
    (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) wHdr40Sb) (mkNatLit off))
  let hWordHdr := mkAppN (mkConst ``bioMwwHdr_of_split)
    #[ wHdr40Sb, wRest0Sb, wordWitSb, mkSbValidProof wHdr40Sb, mkSbValidProof wRest0Sb, hWHdrSp
     , ← mkDecideProof (← mkLe (mkNatLit 40) (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))
     , mkDefEqRefl natTy (mkHdrRd 24) (mkNatLit 1297)
     , mkDefEqRefl natTy (mkHdrRd 28) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 32) stateSzE
     , mkDefEqRefl natTy (mkHdrRd 36) outSzE ]
  let wPrePiSb := sliceSb st3.mwwBA 0 piByteOff
  let wPiSb := sliceSb st3.mwwBA piByteOff stByteOff
  let wPostPiSb := sliceSb st3.mwwBA stByteOff st3.mwwBA.size
  let wPreStSb := sliceSb st3.mwwBA 0 stByteOff
  let wStSb := sliceSb st3.mwwBA stByteOff stEndOff
  let wPostStSb := sliceSb st3.mwwBA stEndOff st3.mwwBA.size
  let wPrePoSb := sliceSb st3.mwwBA 0 poByteOff
  let wPoSb := sliceSb st3.mwwBA poByteOff rmByteOff
  let wRmSb := sliceSb st3.mwwBA rmByteOff st3.mwwBA.size
  let wPreRmSb := sliceSb st3.mwwBA 0 rmByteOff
  let eNPi := rdU32BA st3.emapBA 8
  let eHdr24Sb := sliceSb st3.emapBA 0 24
  let eRest0Sb := sliceSb st3.emapBA 24 st3.emapBA.size
  let ePiSb := sliceSb st3.emapBA 24 (24 + 4 * eNPi)
  let ePostPiSb := sliceSb st3.emapBA (24 + 4 * eNPi) st3.emapBA.size
  let ePreFlSb := sliceSb st3.emapBA 0 (24 + 4 * eNPi)
  let eFlSb := sliceSb st3.emapBA (24 + 4 * eNPi) (24 + 4 * (eNPi + BioBdmaState.qtype.size))
  let ePostFlSb := sliceSb st3.emapBA (24 + 4 * (eNPi + BioBdmaState.qtype.size)) st3.emapBA.size
  let hOrigAVal ← do
    let rd8 := mkApp (mkConst ``UInt32.toNat)
      (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) sp.origHdr20Sb) (mkNatLit 8))
    let hGe ← mkDecideProof (← mkLe (← mkAdd inSzE stateSzE) rd8)
    let hEq8 := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[sp.origHdr20Sb, sp.origBodySb, origSb, mkNatLit 8, sp.hOrigHdrV, sp.hOrigBodyV,
        sp.hOrigSplit,
        ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) sp.origHdr20Sb))]
    let hEq8N ← mkCongrArg (mkConst ``UInt32.toNat) hEq8
    let leLam ← withLocalDeclD `x natTy fun xF => do
      mkLambdaFVars #[xF] (← mkLe (← mkAdd inSzE stateSzE) xF)
    mkEqMPR (← mkCongrArg leLam hEq8N) hGe
  let hEmapSp0 := mkSbConcatEq eHdr24Sb eRest0Sb emapSb
  let mkEmapRdWordEq (idx want : Nat) : MetaM Lean.Expr := do
    let hRdU := mkAppN (mkConst ``rdU32At_sbConcat_left)
      #[eHdr24Sb, eRest0Sb, emapSb, mkNatLit (4 * idx), mkSbValidProof eHdr24Sb,
        mkSbValidProof eRest0Sb, hEmapSp0,
        ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
          (mkApp (mkConst ``SizedBytes.len) eHdr24Sb))]
    let hLenE ← mkDecideProof (← mkLe (mkNatLit (4 * idx + 4))
      (mkApp (mkConst ``SizedBytes.len) emapSb))
    let leLam ← withLocalDeclD `l natTy fun lF => do
      mkLambdaFVars #[lF] (← mkLe (mkNatLit (4 * idx + 4)) lF)
    let hLenList ← mkEqMPR
      (← mkCongrArg leLam (mkApp (mkConst ``SizedBytes.toList_length) emapSb)) hLenE
    let h32 := mkAppN (mkConst ``rd32At_eq_rdU32At)
      #[mkApp (mkConst ``SizedBytes.toList) emapSb, mkNatLit (4 * idx), hLenList]
    let hComb ← mkEqTrans h32 hRdU
    mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hComb)
      (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
        (mkApp2 (mkConst ``rdU32At) (mkApp (mkConst ``SizedBytes.toList) eHdr24Sb)
          (mkNatLit (4 * idx)))) (mkNatLit want))
  let hEmapNPi ← mkEmapRdWordEq 2 eNPi
  let hEmapNFlop ← mkEmapRdWordEq 3 BioBdmaState.qtype.size
  let hEmapNPo ← mkEmapRdWordEq 4 1297
  let hEmapDims ← mkAppM ``And.intro #[hEmapNFlop, hEmapNPo]
  let mkMwwWordEq (off val : Nat) : MetaM Lean.Expr := do
    if off + 4 ≤ 40 then
      let hRd := mkAppN (mkConst ``rdU32At_sbConcat_left)
        #[wHdr40Sb, wRest0Sb, wordWitSb, mkNatLit off, mkSbValidProof wHdr40Sb,
          mkSbValidProof wRest0Sb, hWHdrSp,
          ← mkDecideProof (← mkLe (mkNatLit (off + 4))
            (mkApp (mkConst ``SizedBytes.len) wHdr40Sb))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hRd)
        (mkDefEqRefl natTy (mkHdrRd off) (mkNatLit val))
    else
      let preS := sliceSb st3.mwwBA 0 off
      let midS := sliceSb st3.mwwBA off (off + 4)
      let postS := sliceSb st3.mwwBA (off + 4) st3.mwwBA.size
      let hSp := mkSbConcat3Eq preS midS postS wordWitSb
      let hOff := mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) preS) (mkNatLit off)
      let hMid := mkAppN (mkConst ``rdU32At_sbMiddle0)
        #[preS, midS, postS, wordWitSb, mkNatLit off, mkSbValidProof preS, mkSbValidProof midS,
          mkSbValidProof postS, hSp, hOff,
          ← mkDecideProof (← mkLe (mkNatLit 4) (mkApp (mkConst ``SizedBytes.len) midS))]
      mkEqTrans (← mkCongrArg (mkConst ``UInt32.toNat) hMid)
        (mkDefEqRefl natTy (mkApp (mkConst ``UInt32.toNat)
          (mkApp2 (mkConst ``sbWord32) midS (mkNatLit 0))) (mkNatLit val))
  let hW4 ← mkMwwWordEq 4 nFns
  let hW8 ← mkMwwWordEq 8 nFr
  let hW12 ← mkMwwWordEq 12 nSl
  let hW16 ← mkMwwWordEq 16 nSL
  let hW20 ← mkMwwWordEq 20 nAux
  let hW24 ← mkMwwWordEq 24 1297
  let hRootBase ← mkMwwWordEq (rootFrOff + 4) rootBase
  let hRootInOff ← mkMwwWordEq rootSlOff rootInLitOff
  let hFrOff := mkDefEqRefl natTy
    (← mkAdd (← mkAdd (mkApp (mkConst ``mwwFrameMetaOff) (mkNatLit nFns))
      (← mkMul (mkNatLit 8) (← mkSub (mkNatLit nFr) (mkNatLit 1)))) (mkNatLit 4))
    (mkNatLit (rootFrOff + 4))
  let hSlOff := mkDefEqRefl natTy
    (← mkAdd (mkApp2 (mkConst ``mwwSlotMetaOff) (mkNatLit nFns) (mkNatLit nFr))
      (← mkMul (mkNatLit 12) (mkNatLit rootBase)))
    (mkNatLit rootSlOff)
  let hPiOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (mkNatLit rootInLitOff)))
    (mkApp (mkConst ``SizedBytes.len) wPrePiSb)
  let hStOffConst := mkDefEqRefl natTy
    (← mkAdd (mkApp3 (mkConst ``mwwSlotLitsOff) (mkNatLit nFns) (mkNatLit nFr) (mkNatLit nSl))
      (← mkMul (mkNatLit 4) (← mkAdd (mkNatLit rootInLitOff) inSzE)))
    (mkApp (mkConst ``SizedBytes.len) wPreStSb)
  let hPoOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwPoIdxOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux])
    (mkApp (mkConst ``SizedBytes.len) wPrePoSb)
  let hRmOffConst := mkDefEqRefl natTy
    (mkAppN (mkConst ``mwwRmapOff)
      #[mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux, mkNatLit 1297])
    (mkApp (mkConst ``SizedBytes.len) wPreRmSb)
  let hPiOffEq := mkAppN (mkConst ``mwwPiOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPrePiSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hPiOffConst]
  let hStOffEq := mkAppN (mkConst ``bioMwwStOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit (rootFrOff + 4),
      mkNatLit rootBase, mkNatLit rootSlOff, mkNatLit rootInLitOff,
      mkApp (mkConst ``SizedBytes.len) wPreStSb,
      hW4, hW8, hW12, hFrOff, hRootBase, hSlOff, hRootInOff, hStOffConst]
  let hPoOffEq := mkAppN (mkConst ``mwwPoOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkApp (mkConst ``SizedBytes.len) wPrePoSb,
      hW4, hW8, hW12, hW16, hW20, hPoOffConst]
  let hRmOffEq := mkAppN (mkConst ``mwwRmOff_of_words)
    #[wordWitSb, mkNatLit nFns, mkNatLit nFr, mkNatLit nSl, mkNatLit nSL, mkNatLit nAux,
      mkNatLit 1297, mkApp (mkConst ``SizedBytes.len) wPreRmSb,
      hW4, hW8, hW12, hW16, hW20, hW24, hRmOffConst]
  let hMwwInPi ← do
    let pred ← withLocalDeclD `k natTy fun kF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[kF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``canonicalBioPiLit) kF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPiSb, pred, mkNatLit 0, inSzE]
    pure <| mkAppN (mkConst ``bioMwwRootInPi_of_slice)
      #[ wordWitSb, wPrePiSb, wPiSb, wPostPiSb
       , mkSbValidProof wPrePiSb, mkSbValidProof wPiSb, mkSbValidProof wPostPiSb
       , mkSbConcat3Eq wPrePiSb wPiSb wPostPiSb wordWitSb, hPiOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) inSzE) (mkApp (mkConst ``SizedBytes.len) wPiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hMwwInSt ← do
    let pred ← withLocalDeclD `g natTy fun gF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let idx ← mkMul (mkNatLit 2) (← mkAdd (← mkAdd inSzE (mkNatLit 1)) gF)
      mkLambdaFVars #[gF, wF] (← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) idx])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wStSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``bioMwwRootInSt_of_slice)
      #[ wordWitSb, wPreStSb, wStSb, wPostStSb
       , mkSbValidProof wPreStSb, mkSbValidProof wStSb, mkSbValidProof wPostStSb
       , mkSbConcat3Eq wPreStSb wStSb wPostStSb wordWitSb, hStOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wStSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hPoIdxEq ← do
    let pred ← withLocalDeclD `j natTy fun jF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      mkLambdaFVars #[jF, wF] (← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) wF,
        mkApp (mkConst ``bioOutSrcBit) jF])
    let chkE := mkAppN (mkConst ``checkSbWords) #[wPoSb, pred, mkNatLit 0, mkNatLit 1297]
    pure <| mkAppN (mkConst ``bioMwwPoIdx_of_slice)
      #[ wordWitSb, wPrePoSb, wPoSb, wRmSb
       , mkSbValidProof wPrePoSb, mkSbValidProof wPoSb, mkSbValidProof wRmSb
       , mkSbConcat3Eq wPrePoSb wPoSb wRmSb wordWitSb, hPoOffEq
       , ← mkDecideProof (← mkLe (mkNatLit (4 * 1297)) (mkApp (mkConst ``SizedBytes.len) wPoSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hRmapAgree ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c1 ← mkAppM ``BEq.beq #[mkApp (mkConst ``UInt32.toNat) sh,
        mkApp2 (mkConst ``PackedPerm16k.get) st2.rmapFwdC uF]
      let lo ← mkAppM ``HAnd.hAnd #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkAppM ``BEq.beq #[← mkAppM ``bne #[lo, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)],
        mkApp2 (mkConst ``Nat.testBit) invMaskC uF]
      mkLambdaFVars #[uF, wF] (mkApp2 (mkConst ``and) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[wRmSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``bioMwwRmap_of_slice)
      #[ wordWitSb, wPreRmSb, wRmSb, st2.rmapFwdC, st2.rmapInvC, st2.rmapChkC, invMaskC
       , mkSbValidProof wPreRmSb, mkSbValidProof wRmSb
       , mkSbConcatEq wPreRmSb wRmSb wordWitSb, hRmOffEq
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) wRmSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapPiBnd ← do
    let pred ← withLocalDeclD `i natTy fun iF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let c1 ← mkAppM ``BEq.beq #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0xFFFFFFFF)]
      let sh ← mkAppM ``HShiftRight.hShiftRight #[wF, mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1)]
      let c2 ← mkDecide (← mkLe (mkApp (mkConst ``UInt32.toNat) sh) inSzE)
      mkLambdaFVars #[iF, wF] (mkApp2 (mkConst ``or) c1 c2)
    let chkE := mkAppN (mkConst ``checkSbWords) #[ePiSb, pred, mkNatLit 0, mkNatLit eNPi]
    pure <| mkAppN (mkConst ``bioEmapPiBnd_of_slice)
      #[ emapSb, eHdr24Sb, ePiSb, ePostPiSb, mkNatLit eNPi
       , mkSbValidProof eHdr24Sb, mkSbValidProof ePiSb, mkSbValidProof ePostPiSb
       , mkSbConcat3Eq eHdr24Sb ePiSb ePostPiSb emapSb
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) eHdr24Sb) (mkNatLit 24), hEmapNPi
       , ← mkDecideProof (← mkLe (mkNatLit (4 * eNPi)) (mkApp (mkConst ``SizedBytes.len) ePiSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hEmapFlop ← do
    let pred ← withLocalDeclD `u natTy fun uF => withLocalDeclD `w (mkConst ``UInt32) fun wF => do
      let base := mkApp (mkConst ``UInt32.ofNat) (← mkMul (mkNatLit 2)
        (← mkAdd (← mkAdd inSzE (mkNatLit 1))
          (mkApp2 (mkConst ``PackedPerm16k.get) st2.rmapFwdC uF)))
      let invU ← mkAppM ``ite #[← mkEq (mkApp2 (mkConst ``Nat.testBit) invMaskC uF)
        (mkConst ``Bool.true),
        mkApp (mkConst ``UInt32.ofNat) (mkNatLit 1), mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)]
      let rhs ← mkAppM ``HXor.hXor #[base, invU]
      mkLambdaFVars #[uF, wF] (← mkAppM ``BEq.beq #[wF, rhs])
    let chkE := mkAppN (mkConst ``checkSbWords) #[eFlSb, pred, mkNatLit 0, stateSzE]
    pure <| mkAppN (mkConst ``bioEmapFlop_of_slice)
      #[ emapSb, ePreFlSb, eFlSb, ePostFlSb, mkNatLit eNPi
       , st2.rmapFwdC, st2.rmapInvC, st2.rmapChkC, invMaskC
       , mkSbValidProof ePreFlSb, mkSbValidProof eFlSb, mkSbValidProof ePostFlSb
       , mkSbConcat3Eq ePreFlSb eFlSb ePostFlSb emapSb, hEmapNPi
       , mkDefEqRefl natTy (mkApp (mkConst ``SizedBytes.len) ePreFlSb)
           (← mkMul (mkNatLit 4) (mkApp (mkConst ``offEmapFlop) (mkNatLit eNPi)))
       , ← mkDecideProof
           (← mkLe (← mkMul (mkNatLit 4) stateSzE) (mkApp (mkConst ``SizedBytes.len) eFlSb))
       , mkDefEqRefl boolTy chkE (mkConst ``Bool.true) ]
  let hWordHdr ← addCheckedThm ns "wordHdr" hWordHdr
  let hEmapDims ← addCheckedThm ns "emapDims" hEmapDims
  let hOrigAVal ← addCheckedThm ns "origAVal" hOrigAVal
  let hMwwInPi ← addCheckedThm ns "mwwInPi" hMwwInPi
  let hMwwInSt ← addCheckedThm ns "mwwInSt" hMwwInSt
  let hPoIdxEq ← addCheckedThm ns "poIdxEq" hPoIdxEq
  let hRmapAgree ← addCheckedThm ns "rmapAgree" hRmapAgree
  let hEmapPiBnd ← addCheckedThm ns "emapPiBnd" hEmapPiBnd
  let hEmapFlop ← addCheckedThm ns "emapFlop" hEmapFlop
  return { hWordHdr, hEmapDims, hOrigAVal, hMwwInPi, hMwwInSt, hEmapPiBnd, hEmapFlop
         , hRmapAgree, hPoIdxEq }

/-- Assemble the `LiveMulCutSbBundle` for Shard 47 (`mul_rd_ff_256`, `4 × 64 = 256` FFs) via
verified x86-64 `aigCutSubstCheckProc` × `2` + `mulCutLinkCheckProc` `MCL1` + shell `cecProc` +
`ariscaProc` (`spec = 1`) × `8` + `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast`. -/
private def buildBioMulCutBundle (ns : Name) (st3 : Phase3State) (st4 : Phase4State)
    (mulTriple mulSubSb : Lean.Expr) : MetaM Lean.Expr := do
  let sbTy := mkConst ``SizedBytes
  let natTy := mkConst ``Nat
  let boolTy := mkConst ``Bool
  let u32Ty := mkConst ``UInt32
  let optSbTy := mkApp (mkConst ``Option [.zero]) sbTy
  let p32 := mkNatLit (2 ^ 32)
  let mkLenLt (sbE : Lean.Expr) : MetaM Lean.Expr := do
    mkDecideProof (← mkLt (mkApp (mkConst ``SizedBytes.len) sbE) p32)
  let (gCutSbs, oG) ← destructNativePost st4.hGoldCutPost 1
  let (iCutSbs, oI) ← destructNativePost st4.hImplCutPost 1
  let (lnkSbs, oL) ← destructNativePost st4.hMulLinkPost 3
  let (shSbs, oShell) ← destructNativePost st4.hShellCecPost 2
  let goldCutSb := gCutSbs[0]!; let implCutSb := iCutSbs[0]!
  let cutsAndSubSb := lnkSbs[0]!; let bvpLanesSb := lnkSbs[1]!; let linkWitSb := lnkSbs[2]!
  let shellSb := shSbs[0]!; let shellHintsSb := shSbs[1]!
  let oneU32 ← mkNumeral u32Ty 1
  let mut bvpSbs : Array Lean.Expr := Array.mkEmpty 4
  let mut laneUnsatPrfs : Array Lean.Expr := Array.mkEmpty 4
  for c in [0:4] do
    let some lane := st3.mulLanes[c]? | throwError "BioLiveWholeBlock: missing mulLane {c}"
    let gGoldNm := ns ++ Name.mkSimple s!"_mulGoldCone_{c}"
    let gImplNm := ns ++ Name.mkSimple s!"_mulImplCone_{c}"
    let gGoldPNm := ns ++ Name.mkSimple s!"_mulGoldPerm_{c}"
    let gImplPNm := ns ++ Name.mkSimple s!"_mulImplPerm_{c}"
    let fwdNm := ns ++ Name.mkSimple s!"_mulFwdPerm_{c}"
    let invNm := ns ++ Name.mkSimple s!"_mulInvPerm_{c}"
    let natArrTy := mkApp (mkConst ``Array [.zero]) natTy
    addDeclHB <| .defnDecl
      { name := gGoldNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gGold, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := gImplNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gImpl, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := gGoldPNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gGoldP, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := gImplPNm, levelParams := [], type := mkConst ``AigerSeq
      , value := ← mkCombAigerSeqExpr lane.gImplP, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := fwdNm, levelParams := [], type := natArrTy
      , value := mkNatArrExpr lane.fwdPerm, hints := .regular 0, safety := .safe }
    addDeclHB <| .defnDecl
      { name := invNm, levelParams := [], type := natArrTy
      , value := mkNatArrExpr lane.invPerm, hints := .regular 0, safety := .safe }
    let gGoldC := mkConst gGoldNm; let gImplC := mkConst gImplNm
    let gGoldPC := mkConst gGoldPNm; let gImplPC := mkConst gImplPNm
    let fwdC := mkConst fwdNm; let invC := mkConst invNm
    let hPostG := st4.arPostPrfs[2 * c]!
    let hPostI := st4.arPostPrfs[2 * c + 1]!
    let (arGSbs, oArG) ← destructNativePost hPostG 2
    let (arISbs, oArI) ← destructNativePost hPostI 2
    let aigSbG := arGSbs[0]!; let artSbG := arGSbs[1]!
    let aigSbI := arISbs[0]!; let artSbI := arISbs[1]!
    let bvpSb := mkSbLit lane.bvpBA
    bvpSbs := bvpSbs.push bvpSb
    let hWfG := mkDefEqRefl boolTy (mkApp (mkConst ``checkCombAigerWf) gGoldC) (mkConst ``Bool.true)
    let hWfI := mkDefEqRefl boolTy (mkApp (mkConst ``checkCombAigerWf) gImplC) (mkConst ``Bool.true)
    let hWfGp := mkDefEqRefl boolTy
      (mkApp (mkConst ``checkCombAigerWf) gGoldPC) (mkConst ``Bool.true)
    let hWfIp := mkDefEqRefl boolTy
      (mkApp (mkConst ``checkCombAigerWf) gImplPC) (mkConst ``Bool.true)
    let hEqGp := mkDefEqRefl boolTy
      (mkApp3 (mkConst ``checkPermuteAigPis) invC gGoldC gGoldPC) (mkConst ``Bool.true)
    let hEqIp := mkDefEqRefl boolTy
      (mkApp3 (mkConst ``checkPermuteAigPis) invC gImplC gImplPC) (mkConst ``Bool.true)
    let hPermChk := mkDefEqRefl boolTy
      (mkApp3 (mkConst ``checkPiPermInv) (mkApp (mkConst ``AigerSeq.I) gGoldC) fwdC invC)
      (mkConst ``Bool.true)
    let hIEq := mkDefEqRefl natTy
      (mkApp (mkConst ``AigerSeq.I) gGoldC) (mkApp (mkConst ``AigerSeq.I) gImplC)
    let hOEq := mkDefEqRefl natTy
      (mkApp (mkConst ``AigerSeq.O) gGoldC) (mkApp (mkConst ``AigerSeq.O) gImplC)
    let hOLt ← mkDecideProof (← mkLt (mkApp (mkConst ``AigerSeq.O) gGoldC) p32)
    let hEncG := mkDefEqRefl sbTy (mkApp (mkConst ``encodeAigerSeqSizedFast) gGoldPC) aigSbG
    let hEncI := mkDefEqRefl sbTy (mkApp (mkConst ``encodeAigerSeqSizedFast) gImplPC) aigSbI
    let hEncBvp := mkDefEqRefl optSbTy
      (mkApp2 (mkConst ``encodeAigPairToBvp1SbFast) gGoldC gImplC)
      (mkApp2 (mkConst ``Option.some [.zero]) sbTy bvpSb)
    let hArtLenG ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) artSbG))
    let hArtLenI ← mkDecideProof (← mkLe (mkNatLit 12) (mkApp (mkConst ``SizedBytes.len) artSbI))
    let hSpecG := mkDefEqRefl u32Ty (mkApp2 (mkConst ``sbWord32) artSbG (mkNatLit 2)) oneU32
    let hSpecI := mkDefEqRefl u32Ty (mkApp2 (mkConst ``sbWord32) artSbI (mkNatLit 2)) oneU32
    let lanePrf ← addCheckedThm ns s!"mulLaneUnsat_{c}" <|
      mkAppN (mkConst ``bvp1_unsat_of_ariscaSpec1_perm_fast)
        #[ mkNatLit ariscaWorkCapBio, mkNatLit ariscaWorkCapBio
         , gGoldC, gImplC, gGoldPC, gImplPC, fwdC, invC
         , aigSbG, artSbG, aigSbI, artSbI, bvpSb, oArG, oArI
         , hWfG, hWfI, hWfGp, hWfIp, hEqGp, hEqIp, hPermChk
         , hIEq, hOEq, hOLt
         , mkBltLen aigSbG, mkBltLen aigSbI, mkBltLen bvpSb
         , hEncG, hEncI, hEncBvp, hArtLenG, hArtLenI, hSpecG, hSpecI, hPostG, hPostI ]
    laneUnsatPrfs := laneUnsatPrfs.push lanePrf
  let (arListE, hAriscaAll) ← buildListForallGen sbTy bvpSbs laneUnsatPrfs fun sbF => do
    withLocalDeclD `prog (mkConst ``BVProgInit.BVLogicalExpr) fun pF => do
      let parseTy ← mkEq
        (mkApp (mkConst ``BVProgInit.parse) (mkApp (mkConst ``SizedBytes.toList) sbF))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``BVProgInit.BVLogicalExpr) pF)
      mkForallFVars #[pF] (mkForall `hP .default parseTy
        (mkApp (mkConst ``BVProgInit.BVLogicalExpr.Unsat) pF))
  let hAriscaAll ← addCheckedThm ns "mulAriscaAll" hAriscaAll
  let arVLPrfs ← bvpSbs.mapM fun sbE => do
    mkAppM ``And.intro #[mkSbValidProof sbE, ← mkLenLt sbE]
  let (_, hArVLAll) ← buildListForallGen sbTy bvpSbs arVLPrfs fun sbF => do
    mkAppM ``And #[mkApp (mkConst ``SizedBytes.Valid) sbF,
      ← mkLt (mkApp (mkConst ``SizedBytes.len) sbF) p32]
  let hBufLens ← addCheckedThm ns "mulBufLens" <| ← mkAppM ``And.intro #[← mkLenLt mulSubSb,
    ← mkAppM ``And.intro #[← mkLenLt shellSb,
      ← mkAppM ``And.intro #[← mkLenLt goldCutSb,
        ← mkAppM ``And.intro #[← mkLenLt implCutSb, hArVLAll]]]]
  let hCutsValid ← addCheckedThm ns "mulCutsValid" <| ← mkAppM ``And.intro
    #[mkSbValidProof mulSubSb,
      ← mkAppM ``And.intro #[mkSbValidProof shellSb,
        ← mkAppM ``And.intro #[mkSbValidProof goldCutSb, mkSbValidProof implCutSb]]]
  let cutsListE := [mulSubSb, shellSb, goldCutSb, implCutSb].foldr
    (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) sbTy e acc)
    (mkApp (mkConst ``List.nil [.zero]) sbTy)
  let hCutsFrame ← addCheckedThm ns "mulCutsFrame" <|
    mkSbConcatListEq (mkApp (mkConst ``frameSbList) cutsListE) cutsAndSubSb
  let hLanesFrame ← addCheckedThm ns "mulLanesFrame" <|
    mkSbConcatListEq (mkApp (mkConst ``frameSbList) arListE) bvpLanesSb
  let hShellEquiv ← addCheckedThm ns "mulShellEquiv" <|
    mkAppN (mkConst ``miterEquiv_of_cecRunExecPost)
      #[mkNatLit cecWorkCapBio, shellSb, shellHintsSb, oShell, st4.hShellCecPost]
  let bundleVal := mkAppN (mkConst ``LiveMulCutSbBundle.mk)
    #[ mulTriple, goldCutSb, implCutSb, shellSb, cutsAndSubSb, bvpLanesSb, linkWitSb, arListE
     , oG, oI, oL, hBufLens, hCutsValid, hCutsFrame, hLanesFrame
     , st4.hGoldCutPost, st4.hImplCutPost, st4.hMulLinkPost, hShellEquiv, hAriscaAll ]
  let bNm := ns ++ `_mulRd256_bundle
  addDeclHB <| .defnDecl
    { name := bNm, levelParams := [], type := mkConst ``LiveMulCutSbBundle
    , value := bundleVal, hints := .abbrev, safety := .safe }
  return mkConst bNm

/-- Phase 5: Assemble `SizedBytes` boundary + Shard 47 `LiveMulCutSbBundle` proofs and declare
unconditional `Live.bio_silicon_verified`, explicit `Live.bio_silicon_inherits_top_props`,
standalone `Live.po_bridge_tieoffs_135_unsat_post`, and `Live.mut_po_irq0_sat_post`. -/
private def phase5DeclareZeroGapCerts (st1 : Phase1State) (st2 : Phase2State)
    (st3 : Phase3State) (st4 : Phase4State) : MetaM Unit := do
  let natTy := mkConst ``Nat
  let stateSzE := mkApp (mkConst ``QType.size) (mkConst ``BioBdmaState.qtype)
  let finStTy := mkApp (mkConst ``Fin) stateSzE
  let boolTy := mkConst ``Bool
  let invMaskVal := packInvBitMask st2.fullRMap
  let invMaskNm := liveNs ++ `invBitMask
  addDeclHB <| .defnDecl
    { name := invMaskNm, levelParams := [], type := natTy, value := mkNatLit invMaskVal
    , hints := .abbrev, safety := .safe }
  let invMaskC := mkConst invMaskNm
  let invBitNm := liveNs ++ `invBit
  let invBitVal ← withLocalDeclD `u finStTy fun uF => do
    mkLambdaFVars #[uF] (mkApp2 (mkConst ``Nat.testBit) invMaskC (← mkAppM ``Fin.val #[uF]))
  addDeclHB <| .defnDecl
    { name := invBitNm, levelParams := [], type := ← mkArrow finStTy boolTy, value := invBitVal
    , hints := .abbrev, safety := .safe }
  let invBitC := mkConst invBitNm
  let (covSbs, oCov) ← destructNativePost st4.hCoverPost 1
  let (mwSbs, oW) ← destructNativePost st4.hModWordPost 3
  let (elabSbs, oE) ← destructNativePost st2.hElabPost 1
  let (emapSbs, oM) ← destructNativePost st4.hEmapPost 3
  let (vspSbs, oV) ← destructNativePost st2.hVspPost 3
  let coverSb := covSbs[0]!
  let pkgC := mwSbs[0]!; let origC := mwSbs[1]!; let wordWitC := mwSbs[2]!
  let elabC := elabSbs[0]!; let emapC := emapSbs[2]!
  let nlC := vspSbs[0]!; let vspC := vspSbs[2]!
  let nlSbC := mkConst (liveNs ++ `bioNetlist_bytes)
  let elabSbC := mkConst (liveNs ++ `elabAigWire_bytes)
  let hNlEq := mkDefEqRefl (mkConst ``SizedBytes) nlSbC nlC
  let hBioShaRawC := mkConst (liveNs ++ `bioNetlist_sha256_verified)
  let shaLam := mkLambda `s .default (mkConst ``SizedBytes)
    (mkApp3 (mkConst ``Eq [.succ .zero])
      (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkBVar 0)))
      (mkConst ``bioNetlistSha256Bytes))
  let hBioShaC ← addCheckedThm liveNs "bioShaC" (← mkEqMP (← mkCongrArg shaLam hNlEq) hBioShaRawC)
  let hPkgEq ← Core.withCurrHeartbeats <| buildBioPkgEqProof liveNs pkgC
  IO.println "  [Phase 5a] pkgEq (59 W2AG fns) OK"
  let sp ← Core.withCurrHeartbeats <| buildBioShardProofs liveNs st3 st4 origC coverSb
  IO.println "  [Phase 5b] shard proofs (47 trims + 46 CEC + cover) OK"
  let bp ← Core.withCurrHeartbeats <|
    buildBioBoundaryProofs liveNs st2 st3 invMaskC origC wordWitC emapC sp
  IO.println "  [Phase 5c] boundary slice proofs (MWW1 + EMAP) OK"
  let mulBundleC ← Core.withCurrHeartbeats <|
    buildBioMulCutBundle liveNs st3 st4 sp.mulTriple sp.mulSubSb
  IO.println "  [Phase 5d] Shard 47 MulCut + MCL1 + shell + 4x ARiSCA kernel proofs OK"
  let emapBytesNm := liveNs ++ `emap_bytes
  let vspBytesNm := liveNs ++ `vsp_bytes
  addDeclHB <| .defnDecl
    { name := emapBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := emapC
    , hints := .regular 0, safety := .safe }
  addDeclHB <| .defnDecl
    { name := vspBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := vspC
    , hints := .regular 0, safety := .safe }
  let cutListE := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``LiveMulCutSbBundle)
    mulBundleC (mkApp (mkConst ``List.nil [.zero]) (mkConst ``LiveMulCutSbBundle))
  let exVal := mkAppN (mkConst ``bio_zero_gap_live)
    #[ mkNatLit maskCoverCapBio, st2.rmapC, invBitC, st2.bijC
     , nlC, elabC, pkgC, origC, emapC, vspC, wordWitC, coverSb
     , hPkgEq
     , sp.origHdr20Sb, sp.origBodySb
     , mkNatLit st3.bundle.nOrigOuts, mkNatLit st3.bundle.totalCoverEntries
     , sp.nonMulListE, cutListE
     , oW, oE, oM, oV, oCov
     , sp.hOrigHdrV, sp.hOrigBodyV, sp.hOrigSplit, sp.hOrigHdrLen, sp.hOrigOutEq
     , sp.hOutValid, sp.hAlign, sp.hOrigIdxLen, sp.hTrimAll, sp.hEntEq, sp.hCovSplit
     , st4.hCoverPost, sp.hNonMulAll
     , st4.hModWordPost, bp.hWordHdr, st2.hElabPost, st4.hEmapPost, st2.hVspPost, hBioShaC
     , bp.hEmapDims, bp.hOrigAVal, bp.hMwwInPi, bp.hMwwInSt, bp.hEmapPiBnd, bp.hEmapFlop
     , bp.hRmapAgree, bp.hPoIdxEq ]
  let exNm := liveNs ++ `zeroGap_exists
  let exTy ← withLocalDeclD `w (mkConst ``ElabAigWire) fun wF =>
    withLocalDeclD `emap (mkConst ``ElabToMiterMap) fun eF => do
      let flEq ← mkEq (mkApp (mkConst ``ElabAigWire.nFlop) wF) stateSzE
      withLocalDeclD `hFlopSz flEq fun hFlF => do
        let p1 ← mkEq (mkApp (mkConst ``parseElabAigWire)
            (mkApp (mkConst ``SizedBytes.toList) elabSbC))
          (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabAigWire) wF)
        let p2 ← mkEq (mkApp (mkConst ``parseElabToMiterMap)
            (mkApp (mkConst ``SizedBytes.toList) (mkConst emapBytesNm)))
          (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabToMiterMap) eF)
        let encPi := mkApp3 (mkConst ``encodePhysPiOfEmap)
          (mkConst ``BioBdmaSiliconWrapIn.qtype)
          (mkApp (mkConst ``ElabToMiterMap.piMap) eF)
          (mkApp (mkConst ``ElabAigWire.nPi) wF)
        let cert := mkAppN (mkConst ``BioZeroGapCert)
          #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
           , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
           , wF, mkApp (mkConst ``ElabToMiterMap.poMap) eF
           , hFlF, encPi, st2.rmapC, invBitC ]
        let inner ← mkAppM ``And #[p1, ← mkAppM ``And #[p2, cert]]
        let ex3 ← mkAppM ``Exists #[← mkLambdaFVars #[hFlF] inner]
        let ex2 ← mkAppM ``Exists #[← mkLambdaFVars #[eF] ex3]
        mkAppM ``Exists #[← mkLambdaFVars #[wF] ex2]
  addDeclHB <| .thmDecl { name := exNm, levelParams := [], type := exTy, value := exVal }
  let exC := mkConst exNm
  let wNm := liveNs ++ `siliconWire
  addDeclHB <| .defnDecl
    { name := wNm, levelParams := [], type := mkConst ``ElabAigWire
    , value := ← mkAppM ``Classical.choose #[exC], hints := .regular 0, safety := .safe }
  let exS1 ← mkAppM ``Classical.choose_spec #[exC]
  let emapNm := liveNs ++ `siliconEmap
  addDeclHB <| .defnDecl
    { name := emapNm, levelParams := [], type := mkConst ``ElabToMiterMap
    , value := ← mkAppM ``Classical.choose #[exS1], hints := .regular 0, safety := .safe }
  let exS2 ← mkAppM ``Classical.choose_spec #[exS1]
  let hFlopNm := liveNs ++ `siliconWire_nFlop
  let hFlopTy ← mkEq (mkApp (mkConst ``ElabAigWire.nFlop) (mkConst wNm)) stateSzE
  addDeclHB <| .thmDecl
    { name := hFlopNm, levelParams := [], type := hFlopTy
    , value := ← mkAppM ``Classical.choose #[exS2] }
  let exS3 ← mkAppM ``Classical.choose_spec #[exS2]
  let wParseTy ← mkEq (mkApp (mkConst ``parseElabAigWire)
      (mkApp (mkConst ``SizedBytes.toList) elabSbC))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabAigWire) (mkConst wNm))
  addDeclHB <| .thmDecl
    { name := liveNs ++ `siliconWire_parse, levelParams := [], type := wParseTy
    , value := ← mkAppM ``And.left #[exS3] }
  let eParseTy ← mkEq (mkApp (mkConst ``parseElabToMiterMap)
      (mkApp (mkConst ``SizedBytes.toList) (mkConst emapBytesNm)))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ElabToMiterMap) (mkConst emapNm))
  addDeclHB <| .thmDecl
    { name := liveNs ++ `siliconEmap_parse, levelParams := [], type := eParseTy
    , value := ← mkAppM ``And.left #[← mkAppM ``And.right #[exS3]] }
  let encNm := liveNs ++ `siliconEncodePhysPi
  let encVal := mkApp3 (mkConst ``encodePhysPiOfEmap)
    (mkConst ``BioBdmaSiliconWrapIn.qtype)
    (mkApp (mkConst ``ElabToMiterMap.piMap) (mkConst emapNm))
    (mkApp (mkConst ``ElabAigWire.nPi) (mkConst wNm))
  addDeclHB <| .defnDecl
    { name := encNm, levelParams := [], type := ← inferType encVal
    , value := encVal, hints := .abbrev, safety := .safe }
  let stepNm := liveNs ++ `siliconStep
  let stepVal := mkAppN (mkConst ``siliconStepOfElabWire)
    #[ mkConst ``BioBdmaSiliconWrapIn.qtype, mkConst ``BioBdmaState.qtype, mkNatLit 1297
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm ]
  addDeclHB <| .defnDecl
    { name := stepNm, levelParams := [], type := ← inferType stepVal
    , value := stepVal, hints := .abbrev, safety := .safe }
  let certNm := liveNs ++ `bio_silicon_verified
  let certTy := mkAppN (mkConst ``BioZeroGapCert)
    #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
     , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm, st2.rmapC, invBitC ]
  let certVal ← mkAppM ``And.right #[← mkAppM ``And.right #[exS3]]
  addDeclHB <| .thmDecl { name := certNm, levelParams := [], type := certTy, value := certVal }
  let allTopNm := liveNs ++ `bio_silicon_inherits_all_top_props
  let allTopTy := mkApp5 (mkConst ``BioSiliconAllTopProps)
    (mkConst ``BioFunctionalPins) (mkConst stepNm) st2.rmapC st2.bijC invBitC
  let allTopVal := mkAppN (mkConst ``bioZeroGapCert_inherits_all_top_props)
    #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
     , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm, st2.rmapC, invBitC
     , st2.bijC, mkConst certNm ]
  addDeclHB <| .thmDecl
    { name := allTopNm, levelParams := [], type := allTopTy, value := allTopVal }
  let topNm := liveNs ++ `bio_silicon_inherits_top_props
  let topTy := mkApp4 (mkConst ``BioSiliconTopProps)
    (mkConst stepNm) st2.rmapC invBitC st2.bijC
  let topVal := mkAppN (mkConst ``bioZeroGapCert_inherits_top_props)
    #[ mkApp (mkConst ``SizedBytes.toList) nlSbC
     , mkApp (mkConst ``SizedBytes.toList) (mkConst vspBytesNm)
     , mkConst wNm, mkApp (mkConst ``ElabToMiterMap.poMap) (mkConst emapNm)
     , mkConst hFlopNm, mkConst encNm, st2.rmapC, invBitC
     , st2.bijC, mkConst certNm ]
  addDeclHB <| .thmDecl { name := topNm, levelParams := [], type := topTy, value := topVal }
  let hBrTie := st4.cecPrfs[46]!
  addDeclHB <| .thmDecl
    { name := liveNs ++ `po_bridge_tieoffs_135_unsat_post, levelParams := []
    , type := ← inferType hBrTie, value := hBrTie }
  let hMut := st4.cecPrfs[47]!
  addDeclHB <| .thmDecl
    { name := liveNs ++ `mut_po_irq0_sat_post, levelParams := []
    , type := ← inferType hMut, value := hMut }
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  IO.println <| s!"BioLiveWholeBlock WHOLE-BLOCK OK: 11,849/11,849 FF + 1,297 POs " ++
    s!"(47/47 shards = 13,146/13,146 outs + standalone 135 bridge tie-offs rc=20 + " ++
    s!"mut_po_irq0 rc=10), imgs={imgs}, flat={fms}, sha={st1.tSha}ms, gold={st3.tGoldMs}ms, " ++
    s!"elabVsp={st2.tElabAig}ms, prep={st3.tPrep}ms, bound={st4.tBound}ms, " ++
    s!"cover={st4.tCover}ms, mulCut={st4.tMulCut}ms, cec={st4.tCec}ms, arisca={st4.tAr}ms"

end

/-! ## 4. Live Ground Attestation & Strict Axiom Audit -/

public section
run_meta do
  for nm in
      #[ ``sha256HashProc, ``LeanQbe.T.Amd64.Examples.NativeHmacHkdf.hmacHkdfRealX64
       , ``elabAigCheckProc, ``elabToMiterCheckProc
       , ``LeanQbe.T.Amd64.Examples.NativeElabAig.elabAigRealX64
       , ``verilogSpanCheckProc, ``LeanQbe.T.Amd64.Examples.NativeVerilogSpan.verilogSpanRealX64
       , ``modWordToMiterCheckProc, ``LeanQbe.T.Amd64.Examples.NativeWordAig.wordAigRealX64
       , ``trimWitnessProc, ``maskCoverProc
       , ``LeanQbe.T.Amd64.Examples.NativeShardCover.shardCoverRealX64
       , ``aigCutSubstCheckProc, ``mulCutLinkCheckProc
       , ``LeanQbe.T.Amd64.Examples.NativeMulCut.mulCutRealX64
       , ``cecProc, ``LeanQbe.T.Amd64.Examples.NativeCec.cecRealX64
       , ``ariscaProc, ``LeanQbe.T.Amd64.Examples.NativeAriscaCheck.ariscaReal ] do
    Core.withCurrHeartbeats <| LeanQbe.T.Native.Std3Guard.checkDeclStd3 nm
  let st1 ← Core.withCurrHeartbeats phase1AttestNetlistSha256
  let st2 ← Core.withCurrHeartbeats (phase2ElabAndAttestFrontend st1)
  let st3 ← Core.withCurrHeartbeats (phase3PrepareWitnesses st1 st2)
  let st4 ← Core.withCurrHeartbeats (phase4RunJitChecks st2 st3)
  Core.withCurrHeartbeats (phase5DeclareZeroGapCerts st1 st2 st3 st4)
end

#print axioms Live.bijective_rmap_11849
#print axioms Live.bioNetlist_sha256_verified
#print axioms Live.elab_aig_11849_verified
#print axioms Live.bio_silicon_verified
#print axioms Live.bio_silicon_inherits_all_top_props
#print axioms Live.bio_silicon_inherits_top_props
#print axioms Live.po_bridge_tieoffs_135_unsat_post
#print axioms Live.mut_po_irq0_sat_post

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 8 || (imgs == 0 && fms == 8) do
    let msg := s!"BioLiveWholeBlock: expected 8 loaded images " ++
      s!"(sha256+vsp+elabAig+wordAig+shardCover+mulCut+cec+arisca), got ({imgs},{fms})"
    throwError "{msg}"
  let bijAxs ← collectAxioms ``Live.bijective_rmap_11849
  for ax in bijAxs do
    unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
      throwError "BioLiveWholeBlock: Live.bijective_rmap_11849 has non-std3 axiom {ax}"
  auditStd3PlusNativeObs
    [ ``Live.bio_silicon_verified
    , ``Live.bio_silicon_inherits_all_top_props
    , ``Live.bio_silicon_inherits_top_props ] 111
  auditStd3PlusNativeObs
    [ ``Live.bioNetlist_sha256_verified
    , ``Live.elab_aig_11849_verified
    , ``Live.po_bridge_tieoffs_135_unsat_post
    , ``Live.mut_po_irq0_sat_post ] 1
  IO.println <| s!"BioLiveWholeBlock AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "kernel_bijective_rmap=std3, 111_obs_47_of_47_ground_thm, std3_plus_obs=true"

end Bao1xBioNetlist.BioLiveWholeBlock
