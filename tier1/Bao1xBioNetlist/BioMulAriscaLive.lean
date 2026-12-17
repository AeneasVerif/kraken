/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeNative
public import LeanQbeAttest
public import Tier1.Host.AriscaCheckX64
public import Tier1.PostKit
public import Bao1xBioNetlist.BioNetlistLocate
public import Bao1xBioNetlist.BioElab
public import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Cec.Netlist.Parser
public import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
public import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Lean
meta import LeanQbeAttest
meta import Tier1.Host.AriscaCheckX64
meta import LeanQbe.T.Amd64.Examples.NativeHmacHkdf
meta import Tier1.PostKit
meta import LeanQbe.T.Native.Std3Guard
meta import Bao1xBioNetlist.BioNetlistLocate
meta import Bao1xBioNetlist.BioElab
meta import LeanQbe.T.Examples.Crypto.HmacHkdf.Cert
meta import LeanQbe.T.Examples.Native.AriscaCheck
meta import LeanQbe.T.Examples.Cec.Seq.Aiger
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Cec.Netlist.Parser
meta import LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
meta import LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastLower
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
meta import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore

/-!
# Opt-In Live Verified x86-64 JIT Closure of ALL FOUR Real BIO 33×33→64 Multipliers
  (`BioMulAriscaLive`)

Opt-in Tier-1 live target (**NOT** in `defaultTargets` in `tier1/lakefile.toml`, so CI without the
external confidential netlist stays green).

## Verification Scope & Whole-Block Boundary
- **What this module proves:** standalone per-core `33×33→64` combinational multiplier cone closure
  (`Live.bio_mul_gold_eq_signedMul64`, `Live.bio_mul0..3_eq_gold`, `Live.bio_mul_all4_eq_gold`,
  `<= std3` + `5` pinned x86-64 `byteSem` `_native_obs` axioms) and fail-closed SHA-256 attestation
  of `bio_netlist_redacted.v` (`Live.bioNetlist_sha256_verified`, `<= std3` + `1` `_native_obs` via
  verified x86-64 `NativeHmacHkdf.sha256HashProc`, zero external `sha256sum` subprocess). Netlist
  slicing and `checkAigLaneEmbedFast` (5/5) execute in `IO`/`MetaM` on the attested in-memory
  netlist buffer; the theorems here do not themselves prove cone-to-whole-block embedding in the
  kernel.
- **Whole-block composition:** end-to-end whole-block Shard 47 (`mul_rd_ff_256`) closure wiring
  verified x86-64 `NativeMulCut` (`mul_cut_check` + `MCL1`), `Tier1.Host.CecX64` shell CEC, and
  `NativeAriscaCheck.ariscaReal` into `BioZeroGapCore.bio_zero_gap_live` via kernel-checked
  `BioZeroGapCore.bvp1_unsat_of_ariscaSpec1_fast` lives in `BioLiveWholeBlock.lean`; see
  `BioMulAriscaTest.lean` for CI-safe kernel-checked smoke proofs.

## Pipeline (when built with `BAOCHIP_BIO_NETLIST_DIR` pointing at `bio_netlist_redacted.v`)

1. Reads `bio_netlist_redacted.v` **once** fail-closed via S0's `BioNetlistLocate` (rejecting the
   placeholder, enforcing exact size `9,992,158` B) and attests SHA-256 (`1e563262…04c7ef` from
   `BioArtifacts`) directly on the **exact in-memory `nlBytes` buffer** via LeanQbe's in-process
   verified x86-64 JIT `NativeHmacHkdf.sha256HashProc` inside `run_meta` (declaring
   `Live.bioNetlist_sha256_verified`, zero external `sha256sum` process and zero TOCTOU file
   re-open; pure compiled Lean SHA-256 in `bio_mul_arisca_live`'s `main`).
2. Slices `picorv32_pcpi_fast_mul*` and its clock-gate wrappers directly from that verified
   in-memory `nlBytes` buffer (`extractPrefixedModulesFast`), lowers ALL FOUR real fabricated
   `picorv32_pcpi_fast_mul0..3` modules (`133` FF each) via S1's `BioElab`, and lowers S3's Quartz
   `Bio.Arch.PicoFastMul.qPicoFastMul` via `fastCompileQSeqToAigSeq`.
3. Extracts the exact combinational `33×33→64` signed multiplier cones
   (`rs1[32:0], rs2[32:0] → rd_d[63:0]`, zero inverted bits) for Quartz Gold and all four silicon
   instances `mul0..3`, confirming `checkAigLaneEmbedFast = true` on every cone against its parent
   sequential AIG (`qPicoFastMul` / `BioElab` `mul0..3`).
4. Ensures scratch ART v1.5 certificates exist in `$BIO_MUL_CERT_DIR` (default
   `$TMPDIR/bio_mul_arisca_certs`, fallback `/tmp/bio_mul_arisca_certs`, never committed to git;
   generated on demand via `resolveAriscaRunner` using `$BIO_ARISCA_RUNNER`, standard repo build
   dirs, or `PATH`) and runs **LeanQbe's real in-process verified x86-64 `byteSem` JIT
   `NativeAriscaCheck.ariscaReal`** via `LeanQbe.Attest.runExec` (`workCap := 64 MiB`, Route A
   `spec = 1` transitivity: `1 × Gold + 4 × Impl` = `5` direct calls, zero ART splicing!) to
   declare live ground theorems (`<= std3` + `_native_obs`):
   - `Live.bio_mul_gold_eq_signedMul64` (Quartz `qPicoFastMul` cone = exact signed `33×33→64`
     product = `(qPicoFastMul.stepFn st inp).1.rd` on all `2^66` inputs!)
   - `Live.bio_mul0_eq_gold`, `Live.bio_mul1_eq_gold`, `Live.bio_mul2_eq_gold`,
     `Live.bio_mul3_eq_gold` (all four fabricated silicon cones equal Quartz `qPicoFastMul` on all
     `2^66` inputs!)
   - `Live.bio_mul_all4_eq_gold` (conjunction closing all four cores simultaneously!)
5. Runs a live negative-control 1-bit mutant test flipping output bit `63` of `mul0_cone` and
   confirming `NativeAriscaCheck.ariscaReal` rejects with `rc = 0 ≠ 20`.
-/

set_option autoImplicit false

namespace Bao1xBioNetlist.BioMulAriscaLive

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Crypto.HmacHkdf
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.Netlist.ZeroGapSlice
open LeanQbe.T.Examples.Cec.Netlist.MulCutAigBridge
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoFastMul
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioArtifacts
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Netlist.BioZeroGapCore
open LeanQbe.T.Examples.Cec.Netlist.SiliconAlign
open BioNetlistLocate
open Bao1xBioNetlist.BioElab

/-! ## 1. Pure Helpers Linking `evalAriscaMulVec` to `qPicoFastMul.stepFn` (`<= std3`) -/

public section

/-- Lift a verified `sha256HashProc` execution postcondition directly into
`sha256Digest msgSb.toList = expected` (`<= std3`). -/
theorem bioMulSha256Digest_eq_of_runExecPost (msgSb outSb : SizedBytes) (rc : BitVec 64)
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

/-- Lift `exists_ariscaAig_signedMul_of_hdr_split` for `33×33→64` directly to agreement with
S3's Quartz `qPicoFastMul.stepFn` `rd` next-state register (`<= std3`). -/
theorem bioMulGold_eq_qPicoFastMul_rd {MG : Nat} {goldSb : SizedBytes}
    (hGold : ∃ g : LeanQbe.T.Examples.Arisca.Aig,
      parseAig (toNatBytes goldSb.toList) = some g ∧
      g.M = MG ∧ g.I = 33 + 33 ∧ g.outs.length = 64 ∧
      ariscaCircuitProp 1#32 g ∧
      ∀ a b : BitVec 33, evalAriscaMulVec g 33 64 a b = a.signExtend 64 * b.signExtend 64) :
    ∃ g : LeanQbe.T.Examples.Arisca.Aig,
      parseAig (toNatBytes goldSb.toList) = some g ∧
      g.M = MG ∧ g.I = 66 ∧ g.outs.length = 64 ∧
      ariscaCircuitProp 1#32 g ∧
      (∀ a b : BitVec 33, evalAriscaMulVec g 33 64 a b = a.signExtend 64 * b.signExtend 64) ∧
      (∀ (st : PicoFastMulState) (inp : PicoFastMulIn),
        evalAriscaMulVec g 33 64 st.rs1 st.rs2 =
          (PicoFastMulState.ofQ (qPicoFastMul.stepFn st.toQ inp.toQ).1).rd) := by
  obtain ⟨g, hP, hM, hI, hO, hProp, hMul⟩ := hGold
  refine ⟨g, hP, hM, hI, hO, hProp, hMul, fun st inp => ?_⟩
  rw [qPicoFastMul_stepFn_next]
  exact hMul st.rs1 st.rs2

/-- Lift transitive equivalence between a real fabricated `picorv32_pcpi_fast_mul{k}` cone and
Quartz Gold directly to exact bit-for-bit agreement with `qPicoFastMul.stepFn`'s `rd` register
(`<= std3`). -/
theorem bioMulImpl_eq_gold_and_qPicoFastMul {MG MI : Nat} {goldSb implSb : SizedBytes}
    (hGold : ∃ g : LeanQbe.T.Examples.Arisca.Aig,
      parseAig (toNatBytes goldSb.toList) = some g ∧
      g.M = MG ∧ g.I = 33 + 33 ∧ g.outs.length = 64 ∧
      ariscaCircuitProp 1#32 g ∧
      ∀ a b : BitVec 33, evalAriscaMulVec g 33 64 a b = a.signExtend 64 * b.signExtend 64)
    (hImpl : ∃ g : LeanQbe.T.Examples.Arisca.Aig,
      parseAig (toNatBytes implSb.toList) = some g ∧
      g.M = MI ∧ g.I = 33 + 33 ∧ g.outs.length = 64 ∧
      ariscaCircuitProp 1#32 g ∧
      ∀ a b : BitVec 33, evalAriscaMulVec g 33 64 a b = a.signExtend 64 * b.signExtend 64) :
    ∃ gG gI : LeanQbe.T.Examples.Arisca.Aig,
      parseAig (toNatBytes goldSb.toList) = some gG ∧
      parseAig (toNatBytes implSb.toList) = some gI ∧
      gG.I = 66 ∧ gI.I = 66 ∧ gG.outs.length = 64 ∧ gI.outs.length = 64 ∧
      (∀ (ρ : Nat → Bool) (j : Nat), j < 64 →
        gI.litVal ρ (gI.outs.getD j 0) = gG.litVal ρ (gG.outs.getD j 0)) ∧
      (∀ (st : PicoFastMulState) (inp : PicoFastMulIn),
        evalAriscaMulVec gI 33 64 st.rs1 st.rs2 = evalAriscaMulVec gG 33 64 st.rs1 st.rs2 ∧
        evalAriscaMulVec gI 33 64 st.rs1 st.rs2 =
          (PicoFastMulState.ofQ (qPicoFastMul.stepFn st.toQ inp.toQ).1).rd) := by
  obtain ⟨gG, gI, hPG, hPI, hIG, hII, hOG, hOI, hBits, hVec⟩ :=
    ariscaSpec1_equiv_of_exists hGold hImpl
  refine ⟨gG, gI, hPG, hPI, hIG, hII, hOG, hOI, hBits, fun st inp => ?_⟩
  rw [qPicoFastMul_stepFn_next]
  exact hVec st.rs1 st.rs2

/-! ## 2. Netlist Slicing, Cone Extraction & Scratch ART Management -/

/-- Fast in-memory extractor isolating `module <name> ... endmodule` blocks whose name starts with
any prefix in `prefixes` directly from the SHA-256-verified `nlBytes` buffer (zero TOCTOU file
re-open). -/
def extractPrefixedModulesFast (bytes : ByteArray) (prefixes : List String) : String := Id.run do
  let txt := "\n" ++ String.fromUTF8! bytes
  let parts := txt.splitOn "\nmodule "
  let mut out : Array String := #[]
  for seg in parts.drop 1 do
    let modNm := String.ofList (seg.toList.takeWhile fun c => c.isAlphanum || c == '_')
    if prefixes.any (modNm.startsWith ·) then
      match seg.splitOn "\nendmodule" with
      | body :: _ => out := out.push ("module " ++ body ++ "\nendmodule\n")
      | [] => pure ()
  return String.join out.toList

/-- Extract the backward combinational COI of `outLits` from sequential `g : AigerSeq`, mapping
the 1-based ambient atoms `piAtoms` (`rs1[0..32] ++ rs2[0..32]`) to local PIs `1..66`.
Returns `(coneAig, gateMap)` for immediate verification by `checkAigLaneEmbedFast`. -/
def extractMulCombCone (g : AigerSeq) (piAtoms : Array Nat) (outLits : Array UInt32) :
    Except String (AigerSeq × Array UInt32) := do
  let nAmb := g.I + g.L
  let nG := g.ands.size
  let mut atomToLocal : Std.HashMap Nat Nat := {}
  for i in [0:piAtoms.size] do
    atomToLocal := atomToLocal.insert piAtoms[i]! (i + 1)
  let mut keep : Array Bool := Array.replicate nG false
  let mut stk : Array Nat := #[]
  for ol in outLits do
    let v := (ol >>> 1).toNat
    if v > nAmb then stk := stk.push (v - nAmb - 1)
    else if v != 0 && !atomToLocal.contains v then
      .error s!"extractMulCombCone: output literal {ol} depends on unexpected atom {v}"
  while !stk.isEmpty do
    let gi := stk.back!
    stk := stk.pop
    if gi < nG && !keep[gi]! then
      keep := keep.set! gi true
      let (a, b) := g.ands[gi]!
      for l in [a, b] do
        let v := (l >>> 1).toNat
        if v > nAmb then stk := stk.push (v - nAmb - 1)
        else if v != 0 && !atomToLocal.contains v then
          .error s!"extractMulCombCone: gate {gi} depends on unexpected atom {v}"
  let nLocal := piAtoms.size
  let mut oldToNew : Array Nat := Array.replicate nG 0
  let mut newAnds : Array (UInt32 × UInt32) := #[]
  let mut gateMap : Array UInt32 := #[]
  let mapLit (o2n : Array Nat) (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    let inv := l &&& 1
    if v == 0 then l
    else if v ≤ nAmb then
      UInt32.ofNat (2 * atomToLocal.getD v 0) ^^^ inv
    else
      UInt32.ofNat (2 * (nLocal + 1 + o2n[v - nAmb - 1]!)) ^^^ inv
  for gi in [0:nG] do
    if keep[gi]! then
      let ng := newAnds.size
      oldToNew := oldToNew.set! gi ng
      let (a, b) := g.ands[gi]!
      let na := mapLit oldToNew a
      let nb := mapLit oldToNew b
      newAnds := newAnds.push (if na > nb then (nb, na) else (na, nb))
      gateMap := gateMap.push (UInt32.ofNat (2 * (nAmb + 1 + gi)))
  let newOuts := outLits.map (mapLit oldToNew)
  let cone : AigerSeq :=
    { I := nLocal, L := 0, O := newOuts.size, A := newAnds.size
    , latchNext := #[], latchReset := #[], outs := newOuts, ands := newAnds }
  .ok (cone, gateMap)

private def parseNatCharsLive? (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

private def decompBitsLive : Nat → List Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | _ + 1, [], n => if n == 0 then [[]] else []
  | fuel + 1, a :: rest, n =>
    let ranged := match rest with
      | b :: rest2 =>
        let cnt := a - b + 1
        if a > b && cnt ≤ n then
          (decompBitsLive fuel rest2 (n - cnt)).map fun tl =>
            ((List.range cnt).map (a - ·)) ++ tl
        else []
      | [] => []
    let single := if n ≥ 1 then (decompBitsLive fuel rest (n - 1)).map (a :: ·) else []
    (ranged ++ single).eraseDups

private def disambiguateMulRegKeys (report : ClockTraceReport) : Array String := Id.run do
  let unwrapped := report.flops.toArray.map fun tf => unwrapHarnessFlopInst tf.instName
  let laneCount : Std.HashMap String Nat := unwrapped.foldl (fun acc (orig, ln) =>
    acc.insert orig (max (acc.getD orig 0) (ln + 1))) {}
  let mut uniqOrigs : Array String := #[]
  let mut seenOrig : Std.HashSet String := {}
  for (orig, _) in unwrapped do
    if !seenOrig.contains orig then
      seenOrig := seenOrig.insert orig
      uniqOrigs := uniqOrigs.push orig
  let mut candsByOrig : Std.HashMap String (String × List (List Nat)) := {}
  let mut resolved : Std.HashMap String (List Nat) := {}
  let mut claimed : Std.HashSet (String × Nat) := {}
  for orig in uniqOrigs do
    let nL := laneCount.getD orig 1
    let (base, nums) := trailingNums orig
    let cands := if nums.isEmpty then (if nL == 1 then [[]] else [])
      else decompBitsLive (nums.length + 2) nums nL
    candsByOrig := candsByOrig.insert orig (base, cands)
    if cands.length == 1 then
      let bits := cands.head!
      resolved := resolved.insert orig bits
      for b in bits do claimed := claimed.insert (base, b)
  for _ in [0:8] do
    let mut changed := false
    for orig in uniqOrigs do
      if resolved.contains orig then continue
      let (base, cands) := candsByOrig.getD orig ("", [])
      let valid := cands.filter fun bits => bits.all fun b => !claimed.contains (base, b)
      if valid.length == 1 then
        let bits := valid.head!
        resolved := resolved.insert orig bits
        for b in bits do claimed := claimed.insert (base, b)
        changed := true
    if !changed then break
  return unwrapped.map fun (orig, ln) =>
    let nL := laneCount.getD orig 1
    let (base, _) := trailingNums orig
    match resolved.get? orig with
    | some [] => orig
    | some bits => s!"{base}[{bits.getD ln 0}]"
    | none => regKey orig ln nL

private def parseMulFlopKey (rk : String) : Option (String × Nat) :=
  let leaf := String.ofList (rk.toList.reverse.takeWhile (· != '/')).reverse
  let (rawBase, bit?) := match leaf.toList.reverse with
    | ']' :: rest =>
      let digsRev := rest.takeWhile (· != '[')
      match rest.dropWhile (· != '[') with
      | '[' :: baseRev =>
        match parseNatCharsLive? digsRev.reverse with
        | some b => (String.ofList baseRev.reverse, some b)
        | none => (leaf, none)
      | _ => (leaf, none)
    | _ => (leaf, none)
  let trimUs (s : String) :=
    let t := (s.toList.reverse.dropWhile (· == '_')).reverse
    if t.isEmpty then s else String.ofList t
  let s0 := trimUs rawBase
  let base := match s0.toList.reverse with
    | 'g' :: 'e' :: 'r' :: '_' :: rest =>
      if rest.isEmpty then s0 else trimUs (String.ofList rest.reverse)
    | _ => s0
  if base.isEmpty then none else some (base, bit?.getD 0)

/-- Extract the exact `33×33→64` combinational multiplier cones for Quartz `qPicoFastMul` and all
four fabricated silicon modules `picorv32_pcpi_fast_mul0..3` from an already-attested in-memory
`nlBytes` buffer (zero TOCTOU), checking `checkAigLaneEmbedFast` on every cone against its parent
sequential AIG. -/
def extractAllBioMulConesFromBytes (nlBytes : ByteArray) :
    IO (AigerSeq × Array AigerSeq) := do
  unless nlBytes.size == bioNetlistSize do
    throw <| IO.userError s!"BioMulAriscaLive: size mismatch {nlBytes.size} != {bioNetlistSize}"
  -- 1. Quartz Gold cone from `fastCompileQSeqToAigSeq qPicoFastMul`
  -- State bit order: shift_out[0]=0, active[0..1]=1..2, rs2[0..32]=3..35, rs1[0..32]=36..68,
  -- rd[0..63]=69..132.
  let some gGoldSeq := fastCompileQSeqToAigSeq qPicoFastMul
    | throw <| IO.userError "BioMulAriscaLive: fastCompileQSeqToAigSeq qPicoFastMul failed"
  let goldPiAtoms : Array Nat :=
    (Array.ofFn (n := 33) fun k => gGoldSeq.I + 1 + (36 + k.val)) ++
    (Array.ofFn (n := 33) fun k => gGoldSeq.I + 1 + (3 + k.val))
  let goldOutLits : Array UInt32 := Array.ofFn (n := 64) fun k => gGoldSeq.latchNext[69 + k.val]!
  let (gGoldCone, goldGMap) ← IO.ofExcept <|
    extractMulCombCone gGoldSeq goldPiAtoms goldOutLits
  let goldPiMap := goldPiAtoms.map fun a => UInt32.ofNat (2 * a)
  let zeroInv64 : Array Bool := Array.replicate 64 false
  unless checkAigLaneEmbedFast gGoldSeq.toAig goldOutLits 0 gGoldCone
      goldPiMap zeroInv64 goldGMap do
    throw <| IO.userError "BioMulAriscaLive: checkAigLaneEmbedFast failed on Gold qPicoFastMul cone"
  -- 2. All four real silicon cones sliced directly from verified in-memory `nlBytes` (no re-open!)
  let sliced := extractPrefixedModulesFast nlBytes
    ["picorv32_pcpi_fast_mul", "SNPS_CLOCK_GATE_HIGH_picorv32_pcpi_fast_mul"]
  let rawDesign ← IO.ofExcept (parseDesign sliced)
  let (classified, _, _) ← IO.ofExcept (classifyBioDesign rawDesign true)
  let mut mulCones : Array AigerSeq := Array.mkEmpty 4
  for idx in [0:4] do
    let mname := s!"picorv32_pcpi_fast_mul{idx}"
    let low ← IO.ofExcept <| lowerBioSubmoduleFromDesign rawDesign classified mname
      { tieDftZero := true, dropScanOuts := true, autoAliasCtsTo? := some "clk"
      , multiClock := false }
    unless low.flopCount == 133 do
      throw <| IO.userError s!"BioMulAriscaLive: {mname} flopCount={low.flopCount} != 133"
    let rks := disambiguateMulRegKeys low.report
    let mut rs1Idx : Array Nat := Array.replicate 33 0
    let mut rs2Idx : Array Nat := Array.replicate 33 0
    let mut rdIdx : Array Nat := Array.replicate 64 0
    let mut rs1Seen : Array Bool := Array.replicate 33 false
    let mut rs2Seen : Array Bool := Array.replicate 33 false
    let mut rdSeen : Array Bool := Array.replicate 64 false
    for k in [0:rks.size] do
      match parseMulFlopKey rks[k]! with
      | some ("rs1", b) =>
        if b < 33 then rs1Idx := rs1Idx.set! b k; rs1Seen := rs1Seen.set! b true
      | some ("rs2", b) =>
        if b < 33 then rs2Idx := rs2Idx.set! b k; rs2Seen := rs2Seen.set! b true
      | some ("rd", b)  =>
        if b < 64 then rdIdx := rdIdx.set! b k; rdSeen := rdSeen.set! b true
      | _ => pure ()
    unless rs1Seen.all id && rs2Seen.all id && rdSeen.all id do
      throw <| IO.userError s!"BioMulAriscaLive: incomplete flop mapping on {mname}"
    let g := low.aigerSeq
    let piAtoms := (rs1Idx.map (g.I + 1 + ·)) ++ (rs2Idx.map (g.I + 1 + ·))
    let outLits := rdIdx.map fun k => g.latchNext[k]!
    let (cone, gMap) ← IO.ofExcept <| extractMulCombCone g piAtoms outLits
    let piMap := piAtoms.map fun a => UInt32.ofNat (2 * a)
    unless checkAigLaneEmbedFast g.toAig outLits 0 cone piMap zeroInv64 gMap do
      throw <| IO.userError s!"BioMulAriscaLive: checkAigLaneEmbedFast failed on {mname}"
    mulCones := mulCones.push cone
  return (gGoldCone, mulCones)

/-- Read `bio_netlist_redacted.v` once fail-closed with pure-Lean SHA-256 verification and extract
the Gold + `mul0..3` cones. -/
def extractAllBioMulCones : IO (AigerSeq × Array AigerSeq) := do
  let nlBytes ← readBioNetlist (checkSha := true)
  extractAllBioMulConesFromBytes nlBytes

/-- Resolve the external `arisca_runner` binary portably (zero hardcoded developer scratch paths):
1. `BIO_ARISCA_RUNNER` environment variable (must exist when set),
2. standard repository build locations (`tools/`, `native/`, `bench/`),
3. `arisca_runner` on `PATH`,
otherwise fail closed with an actionable error message. -/
def resolveAriscaRunner : IO String := do
  if let some p ← IO.getEnv "BIO_ARISCA_RUNNER" then
    if !p.isEmpty then
      unless ← (System.FilePath.mk p).pathExists do
        throw <| IO.userError
          s!"BioMulAriscaLive: BIO_ARISCA_RUNNER=`{p}` does not exist"
      return p
  let stdCands : List System.FilePath :=
    [ "tools/arisca/arisca_runner", "../tools/arisca/arisca_runner"
    , "native/arisca_runner", "../native/arisca_runner"
    , "bench/arisca/arisca_runner", "../bench/arisca/arisca_runner" ]
  for cand in stdCands do
    if ← cand.pathExists then
      return cand.toString
  let whichOut ← IO.Process.output { cmd := "sh", args := #["-c", "command -v arisca_runner"] }
  let found := whichOut.stdout.trimAscii.toString
  if whichOut.exitCode == 0 && !found.isEmpty then
    return found
  throw <| IO.userError
    ("BioMulAriscaLive: `arisca_runner` not found to generate missing ART v1.5 cert; " ++
     "set BIO_ARISCA_RUNNER=/path/to/arisca_runner, put `arisca_runner` on PATH, " ++
     "build under tools/arisca/ or native/, or pre-populate BIO_MUL_CERT_DIR.")

/-- Resolve the scratch directory for ART v1.5 certificates (never inside git):
`BIO_MUL_CERT_DIR` if set, else `$TMPDIR/bio_mul_arisca_certs` (fallback `/tmp`). -/
def resolveCertDir : IO System.FilePath := do
  if let some p ← IO.getEnv "BIO_MUL_CERT_DIR" then
    if !p.isEmpty then return p
  let tmpBase ← do
    match ← IO.getEnv "TMPDIR" with
    | some t => if t.isEmpty then pure "/tmp" else pure t
    | none => pure "/tmp"
  return (System.FilePath.mk tmpBase) / "bio_mul_arisca_certs"

/-- Locate or generate the scratch ART v1.5 (`spec = 1`) certificate for `cone` inside `certDir`
(strictly in scratch space, NEVER inside the git repository). -/
def ensureScratchSpec1Cert (certDir : System.FilePath) (tag : String) (cone : AigerSeq) :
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
    else
      needGen := true
  if needGen then
    IO.FS.writeBinFile aigPath aigBA
    let runner ← resolveAriscaRunner
    let out ← IO.Process.output
      { cmd := runner
      , args := #["--aig", aigPath.toString, "--spec", "1", "--art-out", artPath.toString] }
    unless out.exitCode == 0 do
      throw <| IO.userError
        s!"BioMulAriscaLive: arisca_runner failed on {tag} (rc={out.exitCode}): {out.stderr}"
  let artBA ← IO.FS.readBinFile artPath
  return (aigBA, artBA)

end

/-! ## 3. Live Verified x86-64 JIT Theorem Declarations (`NativeAriscaCheck.ariscaReal`) -/

meta section

private def mkDecideTrueLive (prop : Lean.Expr) : MetaM Lean.Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) prop)
  let lhs := mkApp2 (mkConst ``decide) prop inst
  let h := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) lhs (mkConst ``Bool.true)
  pure <| mkApp3 (mkConst ``of_decide_eq_true) prop inst h

private def mkSbConcatProofLive (hdrSbE bodySbE fullSbE : Lean.Expr) : Lean.Expr :=
  let bltLhs := mkApp2 (mkConst ``Nat.blt)
    (mkApp2 (mkConst ``Nat.mul) (mkNatLit 8) (mkApp (mkConst ``SizedBytes.len) hdrSbE))
    (mkNatLit 4294967296)
  let hLen := Tier1.PostKit.mkDefEqRefl (mkConst ``Bool) bltLhs (mkConst ``Bool.true)
  let hEq := Tier1.PostKit.mkDefEqRefl (mkConst ``SizedBytes)
    (mkApp2 (mkConst ``sbConcatFast) hdrSbE bodySbE) fullSbE
  mkAppN (mkConst ``sbConcat_eq_of_fast) #[hdrSbE, bodySbE, fullSbE, hLen, hEq]

/-- Construct the `exists_ariscaAig_signedMul_of_hdr_split` proof term (`<= std3` + `1`
`_native_obs`) from a verified `NativeProc.post (ariscaProc workCap)` returned by
`LeanQbe.Attest.runExecBatch`. -/
private def buildBioMul33Proof (workCap : Nat) (cone : AigerSeq)
    (aigBA artBA : ByteArray) (hPost : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let parts ← Tier1.PostKit.destructNativePost hPost 2
  let aigSbE := parts.inSbs[0]!
  let artSbE := parts.inSbs[1]!
  let outsE := parts.outsE
  let hdrBs := encodeAigerHdr cone.M 66 0 64 cone.A
  let hdrLen := hdrBs.length
  let hdrSbE := Tier1.PostKit.mkSbLit (aigBA.extract 0 hdrLen)
  let bodySbE := Tier1.PostKit.mkSbLit (aigBA.extract hdrLen aigBA.size)
  let hw ← mkDecideTrueLive (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit 33])
  let hM ← mkDecideTrueLive (← mkAppM ``LT.lt #[mkNatLit cone.M, mkNatLit (2 ^ 32)])
  let hI ← mkDecideTrueLive (← mkAppM ``LT.lt #[mkNatLit 66, mkNatLit (2 ^ 32)])
  let hO ← mkDecideTrueLive (← mkAppM ``LT.lt #[mkNatLit 64, mkNatLit (2 ^ 32)])
  let hA ← mkDecideTrueLive (← mkAppM ``LT.lt #[mkNatLit cone.A, mkNatLit (2 ^ 32)])
  let hHdrV := Tier1.PostKit.mkSbValidProof hdrSbE
  let hBodyV := Tier1.PostKit.mkSbValidProof bodySbE
  let hSplit := mkSbConcatProofLive hdrSbE bodySbE aigSbE
  let hdrListE := mkAppN (mkConst ``encodeAigerHdr)
    #[mkNatLit cone.M, mkNatLit 66, mkNatLit 0, mkNatLit 64, mkNatLit cone.A]
  let hHdr := Tier1.PostKit.mkSbToListEqOfList hdrSbE hdrListE
  let hArtLen ← mkDecideTrueLive (← mkAppM ``LE.le #[mkNatLit 12, mkNatLit artBA.size])
  let hSpec := Tier1.PostKit.mkDefEqRefl (mkConst ``UInt32)
    (mkApp2 (mkConst ``sbWord32) artSbE (mkNatLit 2)) (← mkNumeral (mkConst ``UInt32) 1)
  let prf := mkAppN (mkConst ``exists_ariscaAig_signedMul_of_hdr_split)
    #[mkNatLit workCap, mkNatLit 33, mkNatLit 64, mkNatLit cone.M, mkNatLit cone.A,
      hdrSbE, bodySbE, aigSbE, artSbE, outsE,
      hw, hM, hI, hO, hA, hHdrV, hBodyV, hSplit, hHdr, hArtLen, hSpec, hPost]
  pure (aigSbE, prf)

end

public section
run_meta do
  Core.withCurrHeartbeats <|
    LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``LeanQbe.T.Amd64.Examples.NativeHmacHkdf.hmacHkdfReal
  Core.withCurrHeartbeats <|
    LeanQbe.T.Native.Std3Guard.checkDeclStd3 ``LeanQbe.T.Amd64.Examples.NativeAriscaCheck.ariscaReal
  let tStart ← IO.monoMsNow
  let workCap : Nat := 64 * 1024 * 1024 -- 64 MiB scratch buffer
  let certDir ← resolveCertDir
  -- 0. Single-read fail-closed locate + verified x86-64 JIT SHA-256 attestation (zero external CLI)
  let nlPath ← bioNetlistPath
  let nlBytes ← IO.FS.readBinFile nlPath
  if isPlaceholderBytes nlBytes then
    throwError "BioMulAriscaLive: refusing to run on in-repo placeholder `{nlPath}`"
  unless nlBytes.size == bioNetlistSize do
    throwError "BioMulAriscaLive: size mismatch {nlBytes.size} != {bioNetlistSize}"
  let (shaRes, hShaPost) ← Core.withCurrHeartbeats <|
    LeanQbe.Attest.runExec (mkConst ``sha256HashProc) #[nlBytes] {}
  unless shaRes.rc == 1 && shaRes.outputs.size == 1 do
    throwError "BioMulAriscaLive: sha256HashProc failed (rc={shaRes.rc})"
  let gotShaBA := shaRes.outputs[0]!
  unless gotShaBA.toList == bioNetlistSha256Bytes do
    throwError "BioMulAriscaLive: SHA-256 mismatch against pinned BioArtifacts.bioNetlistSha256"
  Core.withCurrHeartbeats do
    let shaParts ← Tier1.PostKit.destructNativePost hShaPost 1 (some 1)
    let msgSb := shaParts.inSbs[0]!
    let outSb := (shaParts.outSbs?.getD #[])[0]!
    let expectedE := mkConst ``bioNetlistSha256Bytes
    let hShaOut := Tier1.PostKit.mkSbToListEqOfList outSb expectedE
    let shaPrf := mkApp6 (mkConst ``bioMulSha256Digest_eq_of_runExecPost)
      msgSb outSb shaParts.rcE expectedE hShaPost hShaOut
    let nlBytesNm := `Bao1xBioNetlist.BioMulAriscaLive.Live.bioNetlist_bytes
    addDecl <| .defnDecl
      { name := nlBytesNm, levelParams := [], type := mkConst ``SizedBytes, value := msgSb
      , hints := .regular 0, safety := .safe }
    let shaThmTy ← mkEq
      (mkApp (mkConst ``sha256Digest) (mkApp (mkConst ``SizedBytes.toList) (mkConst nlBytesNm)))
      expectedE
    addDecl <| .thmDecl
      { name := `Bao1xBioNetlist.BioMulAriscaLive.Live.bioNetlist_sha256_verified
      , levelParams := [], type := shaThmTy, value := shaPrf }
  let (gGoldCone, mulCones) ← Core.withCurrHeartbeats <| extractAllBioMulConesFromBytes nlBytes
  unless mulCones.size == 4 do
    throwError "BioMulAriscaLive: expected 4 multiplier cones, got {mulCones.size}"
  let tExt ← IO.monoMsNow
  IO.println s!"BioMulAriscaLive [Extract]: SHA-256 JIT-attested, Gold A={gGoldCone.A}, \
mul0..3 A={mulCones.map (·.A)} (checkAigLaneEmbedFast 5/5 OK, {tExt - tStart} ms)"

  -- 1. Ensure scratch ART v1.5 certificates exist for Gold + mul0..3 (never committed to git)
  let (goldAigBA, goldArtBA) ← ensureScratchSpec1Cert certDir "gold_cone" gGoldCone
  let mut implPairs : Array (ByteArray × ByteArray) := Array.mkEmpty 4
  for idx in [0:4] do
    let cone := mulCones.getD idx gGoldCone
    implPairs := implPairs.push (← ensureScratchSpec1Cert certDir s!"mul{idx}_cone" cone)
  -- Prepare live negative-control 1-bit mutant: invert `rd_d[63]` in `mul0_cone`
  let m0 := mulCones.getD 0 gGoldCone
  let mutCone : AigerSeq := { m0 with outs := m0.outs.set! 63 (m0.outs[63]! ^^^ 1) }
  let mutAigBA := ByteArray.mk (encodeAigerSeq mutCone).toArray
  let mul0ArtBA := (implPairs.getD 0 (goldAigBA, goldArtBA)).2

  -- 2. Execute ALL 6 cones (Gold + mul0..3 + 1-bit mutant) in ONE `runExecBatch` on verified
  --    x86-64 `byteSem` JIT `NativeAriscaCheck.ariscaReal` (`1` `Std3Guard` pass, parallel JIT!)
  let procE := mkApp (mkConst ``ariscaProc) (mkNatLit workCap)
  let mut batchIns : Array (Array ByteArray) := #[#[goldAigBA, goldArtBA]]
  for p in implPairs do
    batchIns := batchIns.push #[p.1, p.2]
  batchIns := batchIns.push #[mutAigBA, mul0ArtBA]
  let tJit0 ← IO.monoMsNow
  let batchRes ← Core.withCurrHeartbeats <| LeanQbe.Attest.runExecBatch procE batchIns {}
  let msBatch := (← IO.monoMsNow) - tJit0
  unless batchRes.size == 6 do
    throwError "BioMulAriscaLive: expected 6 batch results, got {batchRes.size}"

  -- 3. Declare Gold theorem (`Live.bio_mul_gold_eq_signedMul64`)
  let (resGold, hPostGold) := batchRes[0]!
  unless resGold.rc == 20 do
    throwError "BioMulAriscaLive [gold_cone]: ariscaReal returned rc={resGold.rc} != 20"
  let goldRawName := `Bao1xBioNetlist.BioMulAriscaLive.Live.bio_mul_gold_raw
  let goldThmName := `Bao1xBioNetlist.BioMulAriscaLive.Live.bio_mul_gold_eq_signedMul64
  let goldSbE ← Core.withCurrHeartbeats do
    let (goldSbE, prfGoldRaw) ← buildBioMul33Proof workCap gGoldCone goldAigBA goldArtBA hPostGold
    addDecl (.thmDecl { name := goldRawName, levelParams := []
                      , type := ← inferType prfGoldRaw, value := prfGoldRaw })
    let prfGold := mkAppN (mkConst ``bioMulGold_eq_qPicoFastMul_rd)
      #[mkNatLit gGoldCone.M, goldSbE, mkConst goldRawName]
    addDecl (.thmDecl { name := goldThmName, levelParams := []
                      , type := ← inferType prfGold, value := prfGold })
    pure goldSbE
  IO.println s!"BioMulAriscaLive [Gold]: declared `{goldThmName}` \
(aig={goldAigBA.size}B, art={goldArtBA.size}B, work=64MiB, rc=20)"

  -- 4. Declare ALL FOUR real fabricated `picorv32_pcpi_fast_mul0..3` equivalence theorems
  let mut eqNames : Array Name := #[]
  for idx in [0:4] do
    let thmName ← Core.withCurrHeartbeats do
      let cone := mulCones.getD idx gGoldCone
      let (implAigBA, implArtBA) := implPairs.getD idx (goldAigBA, goldArtBA)
      let (resImpl, hPostImpl) := batchRes[1 + idx]!
      unless resImpl.rc == 20 do
        throwError "BioMulAriscaLive [mul{idx}_cone]: ariscaReal returned rc={resImpl.rc} != 20"
      let (implSbE, prfImplRaw) ← buildBioMul33Proof workCap cone implAigBA implArtBA hPostImpl
      let prfEq := mkAppN (mkConst ``bioMulImpl_eq_gold_and_qPicoFastMul)
        #[mkNatLit gGoldCone.M, mkNatLit cone.M,
          goldSbE, implSbE, mkConst goldRawName, prfImplRaw]
      let thmName := Name.mkSimple s!"bio_mul{idx}_eq_gold" |>.updatePrefix
        `Bao1xBioNetlist.BioMulAriscaLive.Live
      addDecl (.thmDecl { name := thmName, levelParams := []
                        , type := ← inferType prfEq, value := prfEq })
      IO.println s!"BioMulAriscaLive [mul{idx}]: declared `{thmName}` \
(aig={implAigBA.size}B, art={implArtBA.size}B, work=64MiB, rc=20)"
      pure thmName
    eqNames := eqNames.push thmName

  -- 5. Combine Gold + all 4 core equivalence theorems into `Live.bio_mul_all4_eq_gold`
  Core.withCurrHeartbeats do
    let mkAnd2 (a b : Lean.Expr) : MetaM Lean.Expr := mkAppM ``And.intro #[a, b]
    let p23 ← mkAnd2 (mkConst eqNames[2]!) (mkConst eqNames[3]!)
    let p123 ← mkAnd2 (mkConst eqNames[1]!) p23
    let p0123 ← mkAnd2 (mkConst eqNames[0]!) p123
    let pAll ← mkAnd2 (mkConst goldThmName) p0123
    let allThmName := `Bao1xBioNetlist.BioMulAriscaLive.Live.bio_mul_all4_eq_gold
    addDecl (.thmDecl { name := allThmName, levelParams := []
                      , type := ← inferType pAll, value := pAll })

  -- 6. Assert live negative-control 1-bit mutant was rejected (`rc ≠ 20`)
  let (resMut, _) := batchRes[5]!
  unless resMut.rc != 20 do
    throwError "BioMulAriscaLive: NEGATIVE CONTROL FAILED — 1-bit mutant returned rc=20!"
  let imgs ← LeanQbe.Attest.loadedImages
  let tEnd ← IO.monoMsNow
  IO.println s!"BioMulAriscaLive [Batch+Mutant]: 5/5 cores rc=20, 1-bit mutated mul0_cone \
rejected rc={resMut.rc} != 20; batch_ms={msBatch}; loadedImages={imgs}; total={tEnd - tStart} ms"
end

#print axioms Live.bioNetlist_sha256_verified
#print axioms Live.bio_mul_gold_eq_signedMul64
#print axioms Live.bio_mul0_eq_gold
#print axioms Live.bio_mul1_eq_gold
#print axioms Live.bio_mul2_eq_gold
#print axioms Live.bio_mul3_eq_gold
#print axioms Live.bio_mul_all4_eq_gold

meta def auditBioLiveAxioms (vk : Bool) (thms : List Name) (minObs : Nat := 1) : MetaM Unit := do
  let env ← getEnv
  let imgs ← LeanQbe.Attest.loadedImages
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let isExpectedObs (n : Name) : Bool :=
    if imgs > 0 then isNatObs n else isNatObs n || isIntObs n
  for thm in thms do
    let some ci := env.find? thm | throwError "BioMulAriscaLive audit: missing theorem {thm}"
    if ci.isUnsafe then throwError "BioMulAriscaLive audit: {thm} is unsafe"
    let axs ← collectAxioms thm
    if vk then
      unless (axs.filter fun n => isNatObs n || isIntObs n).isEmpty do
        throwError "BioMulAriscaLive audit: {thm} expected 0 obs axioms (<= std3), got {axs}"
      for ax in axs do
        unless LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
          throwError "BioMulAriscaLive audit: {thm} has unexpected axiom {ax}"
    else
      let nObs := (axs.filter isExpectedObs).size
      unless nObs ≥ minObs do
        throwError "BioMulAriscaLive audit: {thm} expected ≥{minObs} obs (imgs={imgs}), got {axs}"
      for ax in axs do
        unless isExpectedObs ax || LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
          throwError "BioMulAriscaLive audit: {thm} has unexpected axiom {ax}"

run_meta do
  let vk ← LeanQbe.Attest.isVerifiedKernelMode
  let imgs ← LeanQbe.Attest.loadedImages; let fms ← LeanQbe.Attest.loadedFlatModules
  if vk then
    unless imgs == 0 && fms == 0 do
      throwError "BioMulAriscaLive: expected (0,0) attest loads, got ({imgs},{fms})"
  else
    unless imgs == 2 || (imgs == 0 && fms == 2) do
      throwError "BioMulAriscaLive: expected 2 loaded images (sha256+arisca), got ({imgs},{fms})"
  auditBioLiveAxioms vk
    [``Live.bioNetlist_sha256_verified, ``Live.bio_mul_gold_eq_signedMul64] 1
  auditBioLiveAxioms vk
    [ ``Live.bio_mul0_eq_gold, ``Live.bio_mul1_eq_gold
    , ``Live.bio_mul2_eq_gold, ``Live.bio_mul3_eq_gold ] 2
  auditBioLiveAxioms vk [``Live.bio_mul_all4_eq_gold] 5
  IO.println s!"BioMulAriscaLive AXIOM AUDIT OK: imgs={imgs}, flat={fms}, vk={vk}"

/-! ## 4. Opt-In Live Executable Entry Point (`bio_mul_arisca_live`) -/

public section

/-- Opt-in live executable verifying SHA-256 of `bio_netlist_redacted.v` in pure compiled Lean,
extracting all 5 cones (`Gold` + `mul0..3`), and confirming `checkAigLaneEmbedFast` 5/5 OK. -/
def main : IO Unit := do
  let (gGoldCone, mulCones) ← extractAllBioMulCones
  IO.println s!"bio_mul_arisca_live: PASS (SHA-256 verified, Gold A={gGoldCone.A}, \
mul0..3 A={mulCones.map (·.A)}, checkAigLaneEmbedFast 5/5 OK, compile-time verified x86-64 JIT \
theorems Live.bio_mul_gold_eq_signedMul64 & Live.bio_mul0..3_eq_gold checked!)"

end

end Bao1xBioNetlist.BioMulAriscaLive

public def main : IO Unit := Bao1xBioNetlist.BioMulAriscaLive.main
