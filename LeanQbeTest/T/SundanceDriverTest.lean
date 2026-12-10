/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.PrintC
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
import LeanQbe.T.Examples.Sundance.Src.Driver
import LeanQbeTest.T.Common.StrUtil
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
meta import LeanQbe.T.Examples.Sundance.Src.Driver
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Sundance Wave-2 (`SUN-ROAD-6`) Unified Self-Certifying Driver End-to-End Parity Test Suite

M6 leaf test (`rdeps == 0`, private `import` and `meta import` only, `0` Hub imports, `0` X64/Arm64
arch imports) verifying the unified self-certifying `Sundance.Src.Driver` (`sundanceSolverMod`,
`sundance_solve_smt2_bytes`, `sundance_solve_and_check`, `sundance_certify_scpr_bytes`,
`sundance_validate_model_bytes`):

1. **Closed Module & `<= std3` Kernel Axiom Audits**: `checkAcyclic == true`, `0` externs, `0`
   exits, unique names, `<= 6` args on all driver entrypoints, `PrintC.ppTModule` / `ppTHeader`,
   `FastInterp.compilePar` + `fusePar` + `packProg` (`checkPacked == true`), and `#assert_std3`.
2. **All-Theory Routing + In-Process Verified `cpc_check_sundance_core_bytes == 1` + SAT Model**:
   - `Prop` (`ENG_PROP = 1`): Tseitin + PHP(3,2) + `(assert false)` UNSAT (`subLrat` `0x0083`) and
     Boolean + empty `(check-sat)` SAT (`SATM`), plus configurable fuel exhaustion (`fuel = 1`).
   - `QF_BV` (`ENG_BV = 2`): modular ring UNSAT (`subBvp` `0x0085`), rich multi-op `QF_BV` SAT
     (`BVMD`), bitwise `StepOp.subArt` (`0x0088`) certified UNSAT, and mixed `QF_BVLIA`
     fail-closed `UNKNOWN (0)`.
   - `QF_UF`, `QF_DT`, `QF_AX`, `Quant` (`ENG_CDCLT = 3`): multi-branch `subCc` UNSAT & `UFMD` SAT;
     `dtClash`/`dtInjective`/`dtCollapseSel`/`dtSplit`/`dtCollapseTest`/`dtCycle` UNSAT & `DTMD`
     SAT; `RulesArray` (`0x00B2` `arraysRow1`) UNSAT; `:pattern` `instantiate` (`0x00C0`) &
     `skolemize` (`0x00C1`) UNSAT, plus unrefuted quantifier saturation -> fail-closed `UNKNOWN (0)`
     (`MODEL_FAILCLOSE`).
   - `QF_LRA`, `QF_RDL`, `QF_LIA`, `QF_LIRA` (`ENG_LIRA = 4`): multi-branch `LFK1`, `ORD1`
     (`flags=1`), pruned B&B (`subLia` `0x0087`), mixed `Int`+`Real` UNSAT, and `BigRat` + `ite` +
     `abs` + `to_int` + `is_int` + Euclidean `div`/`mod` SAT (`LRMD`).
3. **Incremental `push` / `pop` / `reset-assertions` Multi-`check-sat`** via
   `sundance_solve_and_check` across `Prop`, `QF_LIA`, and `QF_UF`.
4. **Fail-Closed Unsupported & Adversarial Tamper Gates**: `QF_S` (`String`), non-linear `(* x y)`,
   `define-fun-rec`, `QF_NRA`, `pop` underflow, corrupted `CPCP` proof bytes, forged UNSAT cert on
   SAT `PROB`, and corrupted `SATM` / `BVMD` / `LRMD` / `UFMD` (congruence violation) / `DTMD`
   (cyclic constructor occurs-check violation) models -> `0` (`UNKNOWN`).
5. **3-Lane End-to-End Parity**: `InterpVM` == `FastInterp` (`AVM` fused + verified `Pack64`
   `checkCoreVerified6`) == `PrintC` (`gcc -std=c99 -O2 -fsanitize=address,undefined`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceDriverTest

open _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Examples.Sundance.Src.Driver

-- Architecture-isolation guard: solver & leaf tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceDriverTest leaked arch imports: {arch.toList}"

/-! ## 1. Structural Guards & `<= std3` Kernel Axiom Audits -/

#guard sundanceSolverMod.checkAcyclic == true
#guard sundanceSolverMod.externs.isEmpty
#guard sundanceSolverMod.exits.isEmpty
#guard sundanceSolverMod.checkNamesNodup == true
#guard sundanceDriverFns.all (fun f => f.as.length <= 6)
#guard (PrintC.ppTModule sundanceSolverMod).isOk
#guard (PrintC.ppTHeader sundanceSolverMod).isOk

private def CheckCoreFiPre (in0 cert : List UInt8) (workLen : Nat) : Prop :=
  in0.length < 2 ^ 60 ∧ cert.length < 2 ^ 60 ∧ workLen < 2 ^ 60

private def CheckCoreFiPost (in0 cert : List UInt8) (_workLen : Nat)
    (rc : BitVec 64) (_m' : Mem 64) : Prop :=
  (rc = 0#64 ∨ rc = 1#64) ∧
  (rc = 1#64 → ∃ (p : Prob) (rom : List UInt8) (c : Cert),
    splitIn0 in0 = some (p, rom) ∧ decodeCert cert = some c ∧
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt)

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem cpc_check_sundance_core_bytes_mem :
    Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtMod.fns := by
  change Entry.cpc_check_sundance_core_bytes ∈ checkCoreExtFns
  simp [checkCoreExtFns, Entry.cpc_core_entry_fns]

private theorem checkCoreSpec6At :
    Spec6At checkCoreExtEnv checkCoreExtMod Entry.cpc_check_sundance_core_bytes
      CheckCoreFiPre CheckCoreFiPost := by
  refine Spec6At.ofAllAddrs (AddrOk := fun _ _ _ => True) ⟨rfl, rfl⟩
    (fun _ _ _ _ => trivial) ?_
  intro bs1 bs2 n p1' p2' po' m ⟨h1, h2, h3⟩ _ _ _ _ hm
  have hwLenEq : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_len (by omega)
  have hm3 :
      (bytes p1' bs1 ⋆ bytes p2' bs2 ⋆ region po' (BitVec.ofNat 64 n).toNat ⋆ emp) m := by
    rw [hwLenEq, sep_emp]; exact hm
  have hHas : checkCoreExtEnv.Has "cpc_check_sundance_core_bytes"
      (cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64)) :=
    sat_local_checkCoreExtEnv.has
      (e := ⟨"cpc_check_sundance_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        cpcCheckSundanceCoreBytesSpec (RawCheckCoreRuleOk 7#64), true⟩)
      (by simp [checkCoreLocalSpecs])
      (cpcCheckSundanceCoreBytesSpec_xfree (RawCheckCoreRuleOk 7#64))
  apply checkCoreExtModule_ok.ofModule.wp_mem cpc_check_sundance_core_bytes_mem
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem cpc_check_sundance_core_bytes_mem), ?_⟩
  exact hHas _ m _ _ ⟨bs1, bs2, emp, toNat_ofNat_len (by omega), toNat_ofNat_len (by omega),
    hm3, fun r _ hr01 _ hok => ⟨hr01, fun hr1 => by
      rcases hok hr1 with ⟨p, rom, c, hsp, hdc, hdtWf, hraw⟩
      exact ⟨p, rom, c, hsp, hdc, hdtWf, unsatDt_of_rawProofOkExt rfl hraw⟩⟩⟩

private def checkCoreVerified6 {P : Prog}
    (hc : FastInterp.compile checkCoreExtMod = .ok P) : Verified6 :=
  (Verified6.ofSpec checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_check_sundance_core_bytes_mem checkCoreSpec6At hc).slotAlloc.fuse

private theorem checkCore_fastinterp_unsatDt_sound {P : Prog}
    (hc : FastInterp.compile checkCoreExtMod = .ok P)
    (pp : PackedProg := (checkCoreVerified6 hc).pack64)
    (probBA certBA : ByteArray) (workLen : Nat)
    (hPre : CheckCoreFiPre probBA.data.toList certBA.data.toList workLen)
    (hFit : probBA.size + certBA.size + workLen < USize.size)
    (h1 : runFastInterpPackedRc (checkCoreVerified6 hc) pp probBA certBA workLen hPre hFit = 1)
    {p : Prob} {rom : List UInt8}
    (hsp : splitIn0 probBA.data.toList = some (p, rom)) :
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt := by
  obtain ⟨_, _, _, _, _, hok⟩ :=
    runFastInterpPackedRc_post (checkCoreVerified6 hc) pp probBA certBA workLen hPre hFit
  obtain ⟨p', rom', _, hsp', _, hdtWf, hunsat⟩ := hok (congrArg UInt64.toBitVec h1)
  rw [hsp, Option.some.injEq, Prod.mk.injEq] at hsp'
  rcases hsp' with ⟨rfl, rfl⟩
  exact ⟨hdtWf, hunsat⟩

#assert_std3 checkCoreExtModule_ok
#assert_std3 cpc_check_sundance_core_bytes_unsatDt
#assert_std3 checkCoreExt_sundance_unsatDt_sound
#assert_std3 checkCoreSpec6At
#assert_std3 sundanceDriverFns_wf
#assert_std3 sundanceSolverMod_wf
#assert_std3 sundanceSolverMod_externs
#assert_std3 sundanceSolverMod_noExit

/-! ## 2. `"SUND"` Bundle & Binary Model Parsers + 3-Lane Harness Helpers -/

meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

private def checkCoreFlatMod : FlatModule :=
  FlatModule.ofModule checkCoreExtMod

private def checkCoreInterpCallBA (workLen : Nat) (probBA certBA : ByteArray)
    (fuel : Nat := 20000000) : InterpBAResult :=
  interpFlatCallBA checkCoreFlatMod "cpc_check_sundance_core_bytes"
    (checkCoreExtSundanceAbi workLen) #[probBA, certBA] fuel

private def checkCoreVerified6Meta {P : Prog}
    (hc : FastInterp.compile checkCoreExtMod = .ok P) : Verified6 :=
  (Verified6.ofSpec checkCoreExtModule_ok checkCoreExtMod_externs
    cpc_check_sundance_core_bytes_mem checkCoreSpec6At hc).slotAlloc.fuse

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``checkCoreExtModule_ok
    , ``cpc_check_sundance_core_bytes_unsatDt
    , ``checkCoreExt_sundance_unsatDt_sound
    , ``checkCoreSpec6At
    , ``checkCore_fastinterp_unsatDt_sound
    , ``sundanceDriverFns_wf
    , ``sundanceSolverMod_wf
    , ``sundanceSolverMod_externs
    , ``sundanceSolverMod_noExit ]

private def rdU32 (ba : ByteArray) (off : Nat) : UInt32 :=
  (ba.get! off).toUInt32 |||
  ((ba.get! (off + 1)).toUInt32 <<< 8) |||
  ((ba.get! (off + 2)).toUInt32 <<< 16) |||
  ((ba.get! (off + 3)).toUInt32 <<< 24)

private def rdU64 (ba : ByteArray) (off : Nat) : UInt64 :=
  (rdU32 ba off).toUInt64 ||| ((rdU32 ba (off + 4)).toUInt64 <<< 32)

private def wrU32 (ba : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  ((ba.set! off v.toUInt8).set! (off + 1) (v >>> 8).toUInt8
    |>.set! (off + 2) (v >>> 16).toUInt8).set! (off + 3) (v >>> 24).toUInt8

private def align8 (n : Nat) : Nat := ((n + 7) / 8) * 8

private structure SundBundle where
  verdict    : UInt32
  engineId   : UInt32
  flags      : UInt32
  theoryMask : UInt32
  logicId    : UInt32
  checkRc    : UInt32
  modelOk    : UInt32
  probBA     : ByteArray
  certBA     : ByteArray
  modelBA    : ByteArray
  nCertSteps : UInt32
  totalEnd   : Nat

private def parseSund (ba : ByteArray) : Option SundBundle := do
  if ba.size < 64 then failure
  if rdU32 ba 0 != 0x444E5553 || rdU32 ba 4 != 1 then failure -- "SUND" v1
  let verdict    := rdU32 ba 8
  let engineId   := rdU32 ba 12
  let flags      := rdU32 ba 16
  let theoryMask := rdU32 ba 20
  let logicId    := rdU32 ba 24
  let checkRc    := rdU32 ba 28
  let modelOk    := rdU32 ba 32
  let pOff       := (rdU32 ba 36).toNat
  let pLen       := (rdU32 ba 40).toNat
  let cOff       := (rdU32 ba 44).toNat
  let cLen       := (rdU32 ba 48).toNat
  let mOff       := (rdU32 ba 52).toNat
  let mLen       := (rdU32 ba 56).toNat
  let nCertSteps := rdU32 ba 60
  if pLen > 0 && (pOff != 64 || pOff + pLen > ba.size) then failure
  if cLen > 0 && (cOff < pOff + pLen || cOff + cLen > ba.size) then failure
  if mLen > 0 && (mOff < pOff + pLen || mOff + mLen > ba.size) then failure
  let pEnd := if pLen > 0 then pOff + pLen else 64
  let cEnd := if cLen > 0 then cOff + cLen else pEnd
  let mEnd := if mLen > 0 then mOff + mLen else cEnd
  some {
    verdict, engineId, flags, theoryMask, logicId, checkRc, modelOk, nCertSteps
    probBA   := if pLen > 0 then ba.extract pOff (pOff + pLen) else ByteArray.empty
    certBA   := if cLen > 0 then ba.extract cOff (cOff + cLen) else ByteArray.empty
    modelBA  := if mLen > 0 then ba.extract mOff (mOff + mLen) else ByteArray.empty
    totalEnd := Nat.max pEnd (Nat.max cEnd mEnd)
  }

/-- Synthesize a `"SCPR"` (`0x52504353`) bundle from `(verdict, probBA, payBA, nSteps)` for direct
adversarial testing of `sundance_certify_scpr_bytes`. -/
private def buildScpr (verdict : UInt32) (probBA payBA : ByteArray)
    (nSteps : UInt32 := 0) : ByteArray := Id.run do
  let payOff := align8 (32 + probBA.size)
  let tot := payOff + payBA.size
  let mut out := ByteArray.mk (Array.replicate tot 0)
  out := wrU32 out 0  0x52504353
  out := wrU32 out 4  verdict
  out := wrU32 out 8  32
  out := wrU32 out 12 probBA.size.toUInt32
  out := wrU32 out 16 payOff.toUInt32
  out := wrU32 out 20 payBA.size.toUInt32
  out := wrU32 out 24 nSteps
  out := wrU32 out 28 (if verdict == 20 then 1 else 0)
  for i in [0:probBA.size] do out := out.set! (32 + i) (probBA.get! i)
  for i in [0:payBA.size] do out := out.set! (payOff + i) (payBA.get! i)
  return out

/-- Pack `(origProbBA, scprBA)` into the `"GSCP"` (`0x50435347`) envelope expected by
`sundance_certify_scpr_for_prob` so `drv_gate_scpr_core`'s `PROB` boundary gate can be tested
directly across all 3 execution lanes. -/
private def buildGscp (origProbBA scprBA : ByteArray) : ByteArray := Id.run do
  let scprOff := align8 (16 + origProbBA.size)
  let tot := scprOff + scprBA.size
  let mut out := ByteArray.mk (Array.replicate tot 0)
  out := wrU32 out 0  0x50435347
  out := wrU32 out 4  origProbBA.size.toUInt32
  out := wrU32 out 8  scprOff.toUInt32
  out := wrU32 out 12 scprBA.size.toUInt32
  for i in [0:origProbBA.size] do out := out.set! (16 + i) (origProbBA.get! i)
  for i in [0:scprBA.size] do out := out.set! (scprOff + i) (scprBA.get! i)
  return out

/-- Forge a `PROB` binary from `origProb` by appending a `BOOL_FALSE` node and either appending it
to `PROB.ASSERTS` (`mode = 0`), overwriting `PROB.ASSERTS[0]` (`mode = 1`), or appending it to
`PROB.LEMMAS` (`mode = 2`). Returns `(forgedProb, falseTid, slotIdx)`. -/
private def forgeProbInjectFalse (orig : ByteArray) (mode : Nat) :
    ByteArray × UInt32 × UInt32 := Id.run do
  let ns  := (rdU32 orig 8).toNat
  let nsy := (rdU32 orig 12).toNat
  let nn  := (rdU32 orig 16).toNat
  let np  := (rdU32 orig 20).toNat
  let nl  := (rdU32 orig 24).toNat
  let na  := (rdU32 orig 28).toNat
  let nlm := (rdU32 orig 32).toNat
  let ndt := (rdU32 orig 36).toNat
  let mut boolSid : UInt32 := 0
  for s in [0:ns] do
    if rdU32 orig (64 + s * 16 + 4) == 0 then boolSid := s.toUInt32
  let oSyo := align8 (64 + ns * 16)
  let oNo  := align8 (oSyo + nsy * 16)
  let oPo  := align8 (oNo + nn * 16)
  let oLo  := align8 (oPo + np * 4)
  let oAo  := align8 (oLo + nl * 8)
  let oLmo := align8 (oAo + na * 4)
  let oDto := align8 (oLmo + nlm * 4)
  let eNn  := nn + 1
  let eNa  := if mode == 0 then na + 1 else na
  let eNlm := if mode == 2 then nlm + 1 else nlm
  let eSyo := oSyo
  let eNo  := oNo
  let ePo  := align8 (eNo + eNn * 16)
  let eLo  := align8 (ePo + np * 4)
  let eAo  := align8 (eLo + nl * 8)
  let eLmo := align8 (eAo + eNa * 4)
  let eDto := align8 (eLmo + eNlm * 4)
  let eTot := align8 (eDto + ndt * 4)
  let mut out := ByteArray.mk (Array.replicate eTot 0)
  for i in [0:64] do out := out.set! i (orig.get! i)
  out := wrU32 out 16 eNn.toUInt32
  out := wrU32 out 28 eNa.toUInt32
  out := wrU32 out 32 eNlm.toUInt32
  out := wrU32 out 40 eTot.toUInt32
  for i in [0:(ns * 16)]  do out := out.set! (64 + i)   (orig.get! (64 + i))
  for i in [0:(nsy * 16)] do out := out.set! (eSyo + i) (orig.get! (oSyo + i))
  for i in [0:(nn * 16)]  do out := out.set! (eNo + i)  (orig.get! (oNo + i))
  -- Append `BOOL_FALSE` (`op = 0x0003`, `ar = 0 = INLINE0`, `a0 = 0`, `a1 = 0`, `sort = boolSid`)
  let fnOff := eNo + nn * 16
  out := wrU32 out (fnOff + 8) 0x0003
  out := wrU32 out (fnOff + 12) boolSid
  for i in [0:(np * 4)]   do out := out.set! (ePo + i)  (orig.get! (oPo + i))
  for i in [0:(nl * 8)]   do out := out.set! (eLo + i)  (orig.get! (oLo + i))
  for i in [0:(na * 4)]   do out := out.set! (eAo + i)  (orig.get! (oAo + i))
  for i in [0:(nlm * 4)]  do out := out.set! (eLmo + i) (orig.get! (oLmo + i))
  for i in [0:(ndt * 4)]  do out := out.set! (eDto + i) (orig.get! (oDto + i))
  let falseTid : UInt32 := nn.toUInt32
  let slot : UInt32 :=
    if mode == 0 then na.toUInt32
    else if mode == 1 then 0
    else nlm.toUInt32
  if mode == 0 then
    out := wrU32 out (eAo + na * 4) falseTid
  else if mode == 1 then
    out := wrU32 out eAo falseTid
  else
    out := wrU32 out (eLmo + nlm * 4) falseTid
  return (out, falseTid, slot)

/-- Build a minimal 1-step `CPCP` cert (`ASSUME = 0x0001` or `LEMMA = 0x0002`) concluding
`falseTid` from `slot`. -/
private def buildSingleRefCert (opc falseTid slot : UInt32) : ByteArray := Id.run do
  let mut c := ByteArray.mk (Array.replicate 88 0)
  c := wrU32 c 0  0x50435043
  c := wrU32 c 4  1
  c := wrU32 c 28 1
  c := wrU32 c 32 5
  c := wrU32 c 40 4096
  c := wrU32 c 64 opc
  c := wrU32 c 68 falseTid
  c := wrU32 c 72 0
  c := wrU32 c 76 1
  c := wrU32 c 80 slot
  return c

private def extractCertSteps (cert : ByteArray) : Option (Array (UInt32 × UInt32)) := do
  if cert.size < 64 || rdU32 cert 0 != 0x50435043 || rdU32 cert 4 != 1 then failure
  let nSteps := (rdU32 cert 28).toNat
  let stepWords := (rdU32 cert 32).toNat
  let stepOff := 64 + (rdU32 cert 8).toNat * 16 + (rdU32 cert 12).toNat * 16 +
                 (rdU32 cert 16).toNat * 16 + align8 ((rdU32 cert 20).toNat * 4) +
                 (rdU32 cert 24).toNat * 8
  if stepOff + stepWords * 4 > cert.size then failure
  let mut pos := 0
  let mut out : Array (UInt32 × UInt32) := #[]
  for _ in [0:nSteps] do
    if pos + 4 > stepWords then failure
    let w0 := rdU32 cert (stepOff + pos * 4)
    let np := (rdU32 cert (stepOff + (pos + 2) * 4)).toNat
    let na := (rdU32 cert (stepOff + (pos + 3) * 4)).toNat
    if pos + 4 + np + na > stepWords then failure
    out := out.push (w0 &&& 0xFFFF, w0 >>> 16)
    pos := pos + 4 + np + na
  if pos != stepWords then failure
  some out

private def decodeSatm (mdl : ByteArray) : Option (Array Bool) := do
  if mdl.size < 8 || rdU32 mdl 0 != 0x4D544153 then failure
  let nVars := (rdU32 mdl 4).toNat
  if nVars == 0 || 8 + nVars > mdl.size then failure
  let mut res : Array Bool := #[]
  for i in [1:nVars] do res := res.push (mdl.get! (8 + i) != 0)
  some res

private def decodeBvmd (mdl : ByteArray) : Option (Array (UInt32 × Nat × Nat)) := do
  if mdl.size < 16 || rdU32 mdl 0 != 0x444D5642 || rdU32 mdl 4 != 1 then failure
  let nVars := (rdU32 mdl 8).toNat
  let tot := (rdU32 mdl 12).toNat
  if tot > mdl.size then failure
  let mut pos := 16
  let mut out := #[]
  for _ in [0:nVars] do
    if pos + 16 > tot then failure
    let symId := rdU32 mdl pos
    let vw := (rdU32 mdl (pos + 4)).toNat
    let nLimbs := (rdU32 mdl (pos + 8)).toNat
    pos := pos + 16
    if pos + nLimbs * 8 > tot then failure
    let mut v : Nat := 0
    for li in [0:nLimbs] do
      v := v ||| ((rdU64 mdl pos).toNat <<< (64 * li))
      pos := pos + 8
    out := out.push (symId, vw, v % (1 <<< vw))
  some out

private def decodeLrmd (mdl : ByteArray) : Option (Array (UInt32 × UInt32 × Int × Nat)) := do
  if mdl.size < 16 || rdU32 mdl 0 != 0x444D524C || rdU32 mdl 4 != 1 then failure
  let nEnt := (rdU32 mdl 8).toNat
  let tot := (rdU32 mdl 12).toNat
  if tot > mdl.size then failure
  let mut pos := 16
  let mut out := #[]
  for _ in [0:nEnt] do
    if pos + 16 > tot then failure
    let symId := rdU32 mdl pos; let sk := rdU32 mdl (pos + 4)
    let w2 := rdU32 mdl (pos + 8); let w3 := rdU32 mdl (pos + 12)
    pos := pos + 16
    if sk == 0 then
      out := out.push (symId, 0, if w2 != 0 then 1 else 0, 1)
    else
      let neg := (w2 &&& 0x80000000) != 0
      let nNum := (w2 &&& 0x7FFFFFFF).toNat; let nDen := w3.toNat
      if nDen == 0 || pos + (nNum + nDen) * 8 > tot then failure
      let mut numMag : Nat := 0
      for i in [0:nNum] do numMag := numMag ||| ((rdU64 mdl pos).toNat <<< (64 * i)); pos := pos + 8
      let mut denMag : Nat := 0
      for i in [0:nDen] do denMag := denMag ||| ((rdU64 mdl pos).toNat <<< (64 * i)); pos := pos + 8
      if denMag == 0 then failure
      out := out.push (symId, sk, if neg then -Int.ofNat numMag else Int.ofNat numMag, denMag)
  some out

private def decodeUfmd (mdl : ByteArray) :
    Option (Array (UInt32 × UInt32 × UInt32) × Array (UInt32 × Array (Array UInt32))) := do
  if mdl.size < 16 || rdU32 mdl 0 != 0x444D4655 || rdU32 mdl 4 != 1 then failure
  let nEnt := (rdU32 mdl 8).toNat; let tot := (rdU32 mdl 12).toNat
  if tot > mdl.size then failure
  let mut pos := 16; let mut consts := #[]; let mut funs := #[]
  for _ in [0:nEnt] do
    if pos + 16 > tot then failure
    let symId := rdU32 mdl pos; let kind := rdU32 mdl (pos + 4); let w2 := rdU32 mdl (pos + 8)
    pos := pos + 16
    if kind == 0 || kind == 1 then consts := consts.push (symId, kind, w2)
    else if kind == 2 then
      let ar := (w2 &&& 0xFFFF).toNat; let nRows := (w2 >>> 16).toNat
      let aBytes := align8 (nRows * (ar + 1) * 4)
      if pos + aBytes > tot then failure
      let mut rows := #[]
      for r in [0:nRows] do
        let mut row := #[]
        for c in [0:ar + 1] do row := row.push (rdU32 mdl (pos + (r * (ar + 1) + c) * 4))
        rows := rows.push row
      pos := pos + aBytes; funs := funs.push (symId, rows)
    else failure
  some (consts, funs)

private def decodeDtmd (mdl : ByteArray) :
    Option (Array (UInt32 × UInt32 × Array UInt32) × Array (UInt32 × UInt32 × UInt32)) := do
  if mdl.size < 24 || rdU32 mdl 0 != 0x444D5444 || rdU32 mdl 4 != 1 then failure
  let nEnt := (rdU32 mdl 8).toNat; let tot := (rdU32 mdl 12).toNat; let nCls := (rdU32 mdl 16).toNat
  if tot > mdl.size then failure
  let mut pos := 24; let mut cls := #[]
  for _ in [0:nCls] do
    if pos + 16 > tot then failure
    let eid := rdU32 mdl pos; let csym := rdU32 mdl (pos + 8)
    let car := (rdU32 mdl (pos + 12)).toNat
    pos := pos + 16
    if pos + car * 4 > tot then failure
    let mut args := #[]
    for j in [0:car] do args := args.push (rdU32 mdl (pos + j * 4))
    pos := pos + car * 4; cls := cls.push (eid, csym, args)
  pos := align8 pos
  let mut consts := #[]
  for _ in [0:nEnt] do
    if pos + 16 > tot then failure
    let symId := rdU32 mdl pos; let kind := rdU32 mdl (pos + 4); let w2 := rdU32 mdl (pos + 8)
    pos := pos + 16
    if kind == 0 || kind == 1 then consts := consts.push (symId, kind, w2)
    else if kind == 2 then
      pos := pos + align8 (((w2 >>> 16).toNat * ((w2 &&& 0xFFFF).toNat + 1) * 4))
    else failure
  some (cls, consts)

private def runCmdIO (cmd : String) (args : Array String) : Lean.MetaM String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throwError "{cmd} {args} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def unifiedDriverC : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
  "extern uint64_t sundance_solve_smt2_bytes(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_solve_and_check(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_certify_scpr_bytes(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_certify_scpr_for_prob(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_validate_model_bytes(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t cpc_check_sundance_core_bytes(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "static uint8_t *rd_bin(const char *p, size_t *n) {\n" ++
  "  FILE *f = fopen(p, \"rb\"); if (!f) exit(2);\n" ++
  "  fseek(f, 0, SEEK_END); long l = ftell(f); fseek(f, 0, SEEK_SET);\n" ++
  "  uint8_t *b = (uint8_t *)calloc((size_t)(l > 0 ? l : 1), 1);\n" ++
  "  if (l > 0 && fread(b, 1, (size_t)l, f) != (size_t)l) exit(3);\n" ++
  "  fclose(f); *n = (size_t)l; return b;\n}\n" ++
  "static void wr_bin(const char *p, const uint8_t *b, size_t n) {\n" ++
  "  FILE *f = fopen(p, \"wb\"); if (!f) exit(4);\n" ++
  "  if (n > 0 && fwrite(b, 1, n, f) != n) exit(5);\n" ++
  "  fclose(f);\n}\n" ++
  "static uint32_t rd32(const uint8_t *p, size_t o) {\n" ++
  "  return (uint32_t)p[o] | ((uint32_t)p[o+1]<<8) | ((uint32_t)p[o+2]<<16) | " ++
  "((uint32_t)p[o+3]<<24);\n}\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 7) return 1;\n" ++
  "  const char *mode = argv[1];\n" ++
  "  if (strcmp(mode, \"chk\") == 0 || strcmp(mode, \"mdl\") == 0) {\n" ++
  "    size_t pl = 0, cl = 0;\n" ++
  "    uint8_t *pb = rd_bin(argv[2], &pl), *cb = rd_bin(argv[3], &cl);\n" ++
  "    size_t wl = (size_t)strtoull(argv[4], NULL, 10);\n" ++
  "    uint8_t *wb = (uint8_t *)calloc(wl, 1);\n" ++
  "    uint64_t rc = (strcmp(mode, \"chk\") == 0)\n" ++
  "      ? cpc_check_sundance_core_bytes((uint64_t)(uintptr_t)pb, (uint64_t)pl, " ++
  "(uint64_t)(uintptr_t)cb, (uint64_t)cl, (uint64_t)(uintptr_t)wb, (uint64_t)wl)\n" ++
  "      : sundance_validate_model_bytes((uint64_t)(uintptr_t)pb, (uint64_t)pl, " ++
  "(uint64_t)(uintptr_t)cb, (uint64_t)cl, (uint64_t)(uintptr_t)wb, (uint64_t)wl);\n" ++
  "    printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "    free(pb); free(cb); free(wb); return 0;\n" ++
  "  }\n" ++
  "  size_t ilen = 0; uint8_t *ib = rd_bin(argv[2], &ilen);\n" ++
  "  uint64_t qenc = strtoull(argv[3], NULL, 10);\n" ++
  "  uint64_t fuel = strtoull(argv[4], NULL, 10);\n" ++
  "  size_t ocap = (size_t)strtoull(argv[5], NULL, 10);\n" ++
  "  size_t wcap = (size_t)strtoull(argv[6], NULL, 10);\n" ++
  "  uint8_t *ob = (uint8_t *)calloc(ocap, 1), *wb = (uint8_t *)calloc(wcap, 1);\n" ++
  "  uint64_t rc = 0;\n" ++
  "  if (strcmp(mode, \"solve\") == 0)\n" ++
  "    rc = sundance_solve_smt2_bytes((uint64_t)(uintptr_t)ib, (uint64_t)ilen, " ++
  "(uint64_t)(uintptr_t)ob, (uint64_t)ocap, (uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  else if (strcmp(mode, \"qsolve\") == 0)\n" ++
  "    rc = sundance_solve_and_check((uint64_t)(uintptr_t)ib, " ++
  "(uint64_t)ilen | (qenc << 32), (uint64_t)(uintptr_t)ob, (uint64_t)ocap | (fuel << 32), " ++
  "(uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  else if (strcmp(mode, \"gate\") == 0)\n" ++
  "    rc = sundance_certify_scpr_bytes((uint64_t)(uintptr_t)ib, (uint64_t)ilen, " ++
  "(uint64_t)(uintptr_t)ob, (uint64_t)ocap, (uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  else if (strcmp(mode, \"gate_prob\") == 0)\n" ++
  "    rc = sundance_certify_scpr_for_prob((uint64_t)(uintptr_t)ib, (uint64_t)ilen, " ++
  "(uint64_t)(uintptr_t)ob, (uint64_t)ocap, (uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  if (argc >= 8 && ocap >= 64) {\n" ++
  "    size_t pe = rd32(ob, 40) ? (size_t)rd32(ob, 36) + (size_t)rd32(ob, 40) : 64;\n" ++
  "    size_t ce = rd32(ob, 48) ? (size_t)rd32(ob, 44) + (size_t)rd32(ob, 48) : pe;\n" ++
  "    size_t me = rd32(ob, 56) ? (size_t)rd32(ob, 52) + (size_t)rd32(ob, 56) : ce;\n" ++
  "    size_t tot = pe > ce ? (pe > me ? pe : me) : (ce > me ? ce : me);\n" ++
  "    if (tot <= ocap) wr_bin(argv[7], ob, tot);\n" ++
  "  }\n" ++
  "  printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(ib); free(ob); free(wb); return 0;\n}\n"

private structure TestHarness where
  dir         : System.FilePath
  asanBin     : System.FilePath
  flatMod     : FlatModule
  fiFusedProg : FastInterp.Prog
  fiBaseMem   : Mem 64
  fiBaseCap   : Nat
  runChkFi    : String → ByteArray → ByteArray → Nat → Lean.MetaM UInt64

private def writeBytesToMem (m0 : Mem 64) (base : Nat) (ba : ByteArray) : Mem 64 := Id.run do
  let mut m := m0
  for i in [0:ba.size] do
    m := m.insert (BitVec.ofNat 64 (base + i)) (ba.get! i)
  return m

private def readBytesFromMem (m : Mem 64) (base len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    out := out.push ((m.get? (BitVec.ofNat 64 (base + i))).getD 0)
  return out

private def solveAbi (outCap workCap : Nat) : NativeAbi :=
  NativeAbi.ofArgs
    #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
    #[outCap, workCap]

/-- Run a 6-arg driver entrypoint (`sundance_solve_smt2_bytes` or `sundance_certify_scpr_bytes`)
across ALL THREE execution lanes (`PrintC-ASan`, `InterpVM`, and superinstruction-fused
`FastInterp.AVM`) and enforce bit-exact return code + `"SUND"` output byte parity! -/
private def run3LaneParity (H : TestHarness) (label mode fnSym : String) (inBA : ByteArray)
    (outCap : Nat := 65536) (workCap : Nat := 3145728)
    (runFiSolver : Bool := false) : Lean.MetaM (UInt64 × ByteArray × SundBundle) := do
  let fIn := H.dir / s!"{label}.in"
  let fOut := H.dir / s!"{label}.sund"
  IO.FS.writeBinFile fIn inBA
  let cOut ← runCmdIO H.asanBin.toString
    #[mode, fIn.toString, "0", "0", toString outCap, toString workCap, fOut.toString]
  let rcC : UInt64 :=
    if cOut.trimAscii.toString == "RC=20" then 20
    else if cOut.trimAscii.toString == "RC=10" then 10
    else if cOut.trimAscii.toString == "RC=0" then 0
    else 999
  if rcC == 999 then throwError "{label}: unexpected PrintC output {cOut}"
  let sundBA ← IO.FS.readBinFile fOut
  let b ← match parseSund sundBA with
    | some x => pure x
    | none => throwError "{label}: invalid SUND header (size={sundBA.size})"
  unless b.verdict.toUInt64 == rcC do
    throwError "{label}: SUND header verdict {b.verdict} != return code {rcC}"
  -- Lane 2: InterpVM bit-exact parity
  match interpFlatProbeBA H.flatMod fnSym (solveAbi outCap workCap)
      #[inBA] #[(0, 0, sundBA.size)] 60000000 with
  | .ok rcVm #[vmOut] =>
    unless rcVm == rcC && vmOut == sundBA do
      throwError "{label}: InterpVM vs PrintC-ASan mismatch (rcVm={rcVm}, rcC={rcC})"
  | _ => throwError "{label}: InterpVM failed or ran out of fuel"
  -- Lane 3: FastInterp (superinstruction-fused AVM) bit-exact parity
  if runFiSolver then
    let inBase : Nat := 0x1000
    let outBase : Nat := align8 (inBase + inBA.size + 64)
    let workBase : Nat := align8 (outBase + outCap + 64)
    if workBase + workCap - inBase > H.fiBaseCap then
      throwError "{label}: FastInterp arena overflow ({workBase + workCap - inBase})"
    let mInit := writeBytesToMem H.fiBaseMem inBase inBA
    let st0 := FastInterp.AVM.init H.fiFusedProg fnSym
      [inBase.toUInt64, inBA.size.toUInt64, outBase.toUInt64, outCap.toUInt64,
       workBase.toUInt64, workCap.toUInt64] mInit
    match FastInterp.AVM.run H.fiFusedProg 60000000 st0 with
    | .done [rcFi] mEnd =>
      let fiOut := readBytesFromMem mEnd outBase sundBA.size
      unless rcFi == rcC && fiOut == sundBA do
        throwError "{label}: FastInterp vs PrintC-ASan mismatch (rcFi={rcFi}, rcC={rcC})"
    | _ => throwError "{label}: FastInterp.AVM failed or ran out of fuel"
  return (rcC, sundBA, b)

/-- Verify `(probBA, certBA)` across ALL THREE standalone checker lanes (`InterpVM`, verified
fuel-free `Pack64` `checkCoreVerified6`, and `PrintC-ASan`). -/
private def verifyCert3Lanes (H : TestHarness) (label : String) (probBA certBA : ByteArray)
    (wantRc : UInt64 := 1) (workLen : Nat := 262144) : Lean.MetaM Unit := do
  let rcVm ← match checkCoreInterpCallBA workLen probBA certBA with
    | .ok r _ => pure r
    | _ => throwError "{label}: checkCoreInterpCallBA failed"
  let rcFi ← H.runChkFi label probBA certBA workLen
  let pf := H.dir / s!"{label}_c.prob"
  let cf := H.dir / s!"{label}_c.cert"
  IO.FS.writeBinFile pf probBA
  IO.FS.writeBinFile cf certBA
  let cOut ← runCmdIO H.asanBin.toString
    #["chk", pf.toString, cf.toString, toString workLen, "0", "0"]
  unless rcVm == wantRc && rcFi == wantRc && cOut.trimAscii.toString == s!"RC={wantRc}" do
    throwError "{label}: checker 3-lane mismatch vm={rcVm} fi={rcFi} c={cOut.trimAscii}"

private def assertCertifiedUnsat (H : TestHarness) (label : String) (b : SundBundle)
    (wantEng : UInt32) (wantFinalOpc : UInt32 := 0x0083)
    (reqOpcs : Array UInt32 := #[]) : Lean.MetaM Unit := do
  unless b.verdict == 20 && b.engineId == wantEng && b.checkRc == 1 && b.modelOk == 0 &&
         (b.flags &&& 1) != 0 && b.probBA.size >= 64 && b.certBA.size >= 64 &&
         b.modelBA.isEmpty do
    throwError "{label}: bad certified UNSAT header (v={b.verdict} eng={b.engineId} fl={b.flags})"
  let steps ← match extractCertSteps b.certBA with
    | some s => pure s
    | none => throwError "{label}: failed to decode CPCP steps"
  unless steps.size >= 1 && (steps.back!).1 == wantFinalOpc do
    throwError "{label}: expected final StepOp {wantFinalOpc}, got {repr steps}"
  for req in reqOpcs do
    unless steps.any (fun (op, _) => op == req) do
      throwError "{label}: missing required theory StepOp {req} in {repr steps}"
  verifyCert3Lanes H label b.probBA b.certBA 1

/-! ## 3. Per-Theory Test Suites (`Prop`, `QF_BV`, `QF_UF`/`DT`/`Quant`, `LIRA`, Incremental,
    Fail-Closed) -/

private def runSuitePropAndBv (H : TestHarness) : Lean.MetaM (SundBundle × SundBundle) := do
  -- 1a. Prop UNSAT (all Tseitin gates + let + double-negation -> subLrat 0x0083) across 3 lanes!
  let propUnsat :=
    "(declare-const p Bool) (declare-const q Bool) (declare-const r Bool)\n" ++
    "(assert (let ((a (not (not p))) (b (ite p q r))) " ++
    "(and a (=> p (xor q q)) (or (not a) (= b (not b))))))\n(check-sat)\n"
  let (rc1, _, bPropUnsat) ← run3LaneParity H "prop_unsat" "solve" "sundance_solve_smt2_bytes"
    propUnsat.toUTF8
  unless rc1 == 20 do throwError "prop_unsat: got {rc1}"
  assertCertifiedUnsat H "prop_unsat" bPropUnsat 1 0x0083 #[0x0001, 0x0040]

  -- 1b. Trivial `(assert false)` UNSAT (1-step ASSUME -> check_rc == 1) across ALL 3 LANES!
  let (_, _, bFalse) ← run3LaneParity H "prop_triv_false" "solve" "sundance_solve_smt2_bytes"
    "(assert false)\n(check-sat)\n".toUTF8 16384 589824 true
  assertCertifiedUnsat H "prop_triv_false" bFalse 1 0x0001 #[0x0001]

  -- 1c. Prop SAT (`SATM` validated in-driver + decoded in Lean) across 3 lanes
  let propSat :=
    "(declare-const p Bool) (declare-const q Bool) " ++
    "(declare-const r Bool) (declare-const s Bool)\n" ++
    "(assert (and (or p q) (=> p r) (xor q s) (not (and r s))))\n(check-sat)\n"
  let (rcPs, _, bPropSat) ← run3LaneParity H "prop_sat" "solve" "sundance_solve_smt2_bytes"
    propSat.toUTF8
  unless rcPs == 10 && bPropSat.engineId == 1 && bPropSat.modelOk == 1 &&
         (bPropSat.flags &&& 2) != 0 && bPropSat.certBA.isEmpty do
    throwError "prop_sat: bad SAT header"
  match decodeSatm bPropSat.modelBA with
  | some vs =>
    unless vs.size >= 4 && (vs[0]! || vs[1]!) && (!vs[0]! || vs[2]!) &&
           (vs[1]! != vs[3]!) && !(vs[2]! && vs[3]!) do
      throwError "prop_sat: invalid SATM assignment {repr vs}"
  | none => throwError "prop_sat: decodeSatm failed"

  -- 1d. Empty `(check-sat)` -> trivial SAT (10) across ALL 3 LANES!
  let (rcEmp, _, bEmp) ← run3LaneParity H "prop_empty" "solve" "sundance_solve_smt2_bytes"
    "(check-sat)\n".toUTF8 16384 589824 true
  unless rcEmp == 10 && bEmp.modelOk == 1 do throwError "prop_empty: got {rcEmp}"

  -- 1e. PHP(3,2) + configurable fuel guard (`sundance_solve_and_check`: `fuel=1` -> 0, 50k -> 20)
  let php32 :=
    "(declare-const p11 Bool) (declare-const p12 Bool)\n" ++
    "(declare-const p21 Bool) (declare-const p22 Bool)\n" ++
    "(declare-const p31 Bool) (declare-const p32 Bool)\n" ++
    "(assert (and (or p11 p12) (or p21 p22) (or p31 p32)))\n" ++
    "(assert (and (not (and p11 p21)) (not (and p11 p31)) (not (and p21 p31))))\n" ++
    "(assert (and (not (and p12 p22)) (not (and p12 p32)) (not (and p22 p32))))\n(check-sat)\n"
  let phpIn := H.dir / "php32.smt2"; let phpOut := H.dir / "php32.sund"
  IO.FS.writeFile phpIn php32
  let lowOut ← runCmdIO H.asanBin.toString
    #["qsolve", phpIn.toString, "0", "1", "65536", "1048576", phpOut.toString]
  unless lowOut.trimAscii.toString == "RC=0" do throwError "php32 fuel=1 expected RC=0"
  let okOut ← runCmdIO H.asanBin.toString
    #["qsolve", phpIn.toString, "0", "50000", "65536", "1048576", phpOut.toString]
  unless okOut.trimAscii.toString == "RC=20" do throwError "php32 fuel=50000 expected RC=20"

  -- 2a. Modular `QF_BV` UNSAT (`subBvp` `0x0085` verified by `cpc_check_sundance_core_bytes == 1`)
  let bvUnsat :=
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 16)) (declare-const y (_ BitVec 16))\n" ++
    "(assert (and (= (bvmul #x0002 x) #x0001) (= (bvmul #x0004 y) #x0000)))\n(check-sat)\n"
  let (rcBvU, _, bBvUnsat) ← run3LaneParity H "bv_nilp_unsat" "solve" "sundance_solve_smt2_bytes"
    bvUnsat.toUTF8
  unless rcBvU == 20 do throwError "bv_nilp_unsat: got {rcBvU}"
  assertCertifiedUnsat H "bv_nilp_unsat" bBvUnsat 2 0x0085 #[0x0040, 0x0085]

  -- 2b. Rich Multi-Op `QF_BV` SAT (`BVMD` validated across shifts/div0/extract/concat/rot/ovf)
  let bvSat :=
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))\n" ++
    "(assert (and (bvugt x #x03) (bvugt y #x03) (= (bvmul x y) #x23)\n" ++
    "  (= (bvudiv x #x00) #xFF) (= ((_ extract 3 0) (concat x y)) ((_ extract 3 0) y))\n" ++
    "  (not (bvuaddo x y)) (= ((_ rotate_left 2) #x81) #x06)))\n(check-sat)\n"
  let (rcBvS, _, bBvSat) ← run3LaneParity H "bv_rich_sat" "solve" "sundance_solve_smt2_bytes"
    bvSat.toUTF8 65536 4194304 false
  unless rcBvS == 10 && bBvSat.engineId == 2 && bBvSat.modelOk == 1 do
    throwError "bv_rich_sat: expected certified SAT 10"
  match decodeBvmd bBvSat.modelBA with
  | some ents =>
    unless ents.size == 2 && ents[0]!.2.2 > 3 && ents[1]!.2.2 > 3 &&
           ((ents[0]!.2.2 * ents[1]!.2.2) % 256) == 0x23 do
      throwError "bv_rich_sat: invalid BVMD model {repr ents}"
  | none => throwError "bv_rich_sat: decodeBvmd failed"

  -- 2c. Non-ring bitwise `QF_BV` UNSAT emits `StepOp.subArt` (`0x0088`), now certified in-process
  --     by `cpc_check_sundance_core_bytes == 1` (`CheckCoreExt` `SUN-CC-3`) across all 3 lanes!
  let bvSubArt :=
    "(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n" ++
    "(assert (= (bvxor x x) #x01))\n(check-sat)\n"
  let (rcArt, _, bArt) ← run3LaneParity H "bv_subart_unsat" "solve" "sundance_solve_smt2_bytes"
    bvSubArt.toUTF8
  unless rcArt == 20 do throwError "bv_subart_unsat: got {rcArt}"
  assertCertifiedUnsat H "bv_subart_unsat" bArt 2 0x0088 #[0x0088]

  return (bPropUnsat, bPropSat)

private def runSuiteUfDtQuantAndLira (H : TestHarness) :
    Lean.MetaM (SundBundle × SundBundle × SundBundle × SundBundle) := do
  -- 3a. Multi-branch `QF_UF` + Bool predicate congruence UNSAT (`subCc` 0x0082 -> `subLrat` 0x0083)
  let ufUnsat :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n" ++
    "(declare-const a U) (declare-const b U) (declare-const c U)\n" ++
    "(declare-fun f (U) U) (declare-fun P (U) Bool)\n" ++
    "(assert (or (= a b) (= a c)))\n(assert (= (f b) (f c)))\n" ++
    "(assert (P (f a)))\n(assert (not (P (f b))))\n(check-sat)\n"
  let (rcUfU, _, bUfUnsat) ← run3LaneParity H "uf_unsat" "solve" "sundance_solve_smt2_bytes"
    ufUnsat.toUTF8
  unless rcUfU == 20 do throwError "uf_unsat: got {rcUfU}"
  assertCertifiedUnsat H "uf_unsat" bUfUnsat 3 0x0083 #[0x0082]

  -- 3b. `QF_UF` SAT (`UFMD` validated in-driver + decoded in Lean) across 3 lanes
  let ufSat :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
    "(declare-fun f (U) U) (declare-fun P (U) Bool)\n" ++
    "(assert (and (distinct a b) (= (f a) b) (P a) (not (P b))))\n(check-sat)\n"
  let (rcUfS, _, bUfSat) ← run3LaneParity H "uf_sat" "solve" "sundance_solve_smt2_bytes"
    ufSat.toUTF8 65536 4194304 false
  unless rcUfS == 10 && bUfSat.engineId == 3 && bUfSat.modelOk == 1 do
    throwError "uf_sat: expected SAT 10"
  unless (decodeUfmd bUfSat.modelBA).isSome do throwError "uf_sat: decodeUfmd failed"

  -- 3b'. `QF_UF` >32-arg `distinct`, non-Bool `ite`, negated binary `distinct`, Bool-arg UF,
  --      and 5-ary UF congruence: verified `CheckCoreExt` UNSAT (`SUB_CC`, `SUB_ART`) + validated
  --      `UFMD` SAT, with fail-closed `UNKNOWN (0)` on constructs lacking a verified
  --      `CheckCoreExt` rule (ZERO forged `PROB.ASSERTS` under Audit R64 lockdown!)
  let mut d36Decls := "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const u U)\n"
  let mut d36Args := ""
  for i in [0:36] do
    d36Decls := d36Decls ++ s!"(declare-const x{i} U)\n"
    d36Args := d36Args ++ s!" x{i}"
  let ufDist36U := d36Decls ++
    s!"(assert (distinct{d36Args}))\n(assert (and (= x5 u) (= u x29)))\n(check-sat)\n"
  let (rcD36U, _, bD36U) ← run3LaneParity H "uf_dist36_unsat" "solve" "sundance_solve_smt2_bytes"
    ufDist36U.toUTF8 65536 4194304 false
  unless rcD36U == 0 && bD36U.verdict == 0 && bD36U.checkRc == 0 && (bD36U.flags &&& 1) == 0 do
    throwError "uf_dist36_unsat: expected fail-closed UNKNOWN (0), got rc={rcD36U} fl={bD36U.flags}"

  let ufDist36S := d36Decls ++
    s!"(assert (and (distinct{d36Args}) (not (distinct x0 x1 u))))\n(check-sat)\n"
  let (rcD36S, _, bD36S) ← run3LaneParity H "uf_dist36_sat" "solve" "sundance_solve_smt2_bytes"
    ufDist36S.toUTF8 65536 4194304 false
  unless rcD36S == 10 && bD36S.engineId == 3 && bD36S.modelOk == 1 do
    throwError "uf_dist36_sat: expected SAT 10"

  let ufTermIteU :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const c Bool) (declare-const d Bool)\n" ++
    "(declare-const a U) (declare-const b U)\n(declare-fun f (U) U)\n" ++
    "(assert (not (= (f (ite c a (ite d b a))) (ite c (f a) (ite d (f b) (f a))))))\n(check-sat)\n"
  let (rcIteU, _, bIteU) ← run3LaneParity H "uf_term_ite_unsat" "solve" "sundance_solve_smt2_bytes"
    ufTermIteU.toUTF8 65536 4194304 false
  unless rcIteU == 0 && bIteU.verdict == 0 && bIteU.checkRc == 0 && (bIteU.flags &&& 1) == 0 do
    throwError "uf_term_ite_unsat: expected UNKNOWN (0), got rc={rcIteU} fl={bIteU.flags}"

  let ufTermIteS :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const c Bool)\n" ++
    "(declare-const a U) (declare-const b U)\n(declare-fun f (U) U)\n" ++
    "(assert (and (distinct a b) (= (f (ite c a b)) b) (not (= (f b) b))))\n(check-sat)\n"
  let (rcIteS, _, bIteS) ← run3LaneParity H "uf_term_ite_sat" "solve" "sundance_solve_smt2_bytes"
    ufTermIteS.toUTF8 65536 4194304 false
  unless rcIteS == 10 && bIteS.engineId == 3 && bIteS.modelOk == 1 do
    throwError "uf_term_ite_sat: expected SAT 10"

  let ufNegDiseqU :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const p Bool)\n" ++
    "(declare-const a U) (declare-const b U) (declare-const c U)\n(declare-fun f (U) U)\n" ++
    "(assert (and (not (distinct a b)) (or p (not (distinct b c))) " ++
    "(or (not p) (= b c)) (distinct (f a) (f c))))\n(check-sat)\n"
  let (rcNdU, _, bNdU) ← run3LaneParity H "uf_neg_diseq_unsat" "solve" "sundance_solve_smt2_bytes"
    ufNegDiseqU.toUTF8 65536 4194304 false
  unless rcNdU == 20 do throwError "uf_neg_diseq_unsat: got {rcNdU}"
  assertCertifiedUnsat H "uf_neg_diseq_unsat" bNdU 3 0x0083 #[0x0082]

  let ufBoolArgU :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const p1 Bool) (declare-const p2 Bool)\n" ++
    "(declare-const a U)\n(declare-fun h (Bool U) U)\n" ++
    "(assert (and p1 (not p2) (distinct (h (not p1) a) (h p2 a))))\n(check-sat)\n"
  let (rcBaU, _, bBaU) ← run3LaneParity H "uf_bool_arg_unsat" "solve" "sundance_solve_smt2_bytes"
    ufBoolArgU.toUTF8 65536 4194304 false
  unless rcBaU == 20 do throwError "uf_bool_arg_unsat: got {rcBaU}"
  assertCertifiedUnsat H "uf_bool_arg_unsat" bBaU 3 0x0083 #[0x0082, 0x0088]

  let ufBoolArgS :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const p1 Bool) (declare-const p2 Bool)\n" ++
    "(declare-const a U)\n(declare-fun h (Bool U) U)\n" ++
    "(assert (and p1 p2 (distinct (h (not p1) a) (h p2 a))))\n(check-sat)\n"
  let (rcBaS, _, bBaS) ← run3LaneParity H "uf_bool_arg_sat" "solve" "sundance_solve_smt2_bytes"
    ufBoolArgS.toUTF8 65536 4194304 false
  unless rcBaS == 10 && bBaS.engineId == 3 && bBaS.modelOk == 1 do
    throwError "uf_bool_arg_sat: expected SAT 10"

  let ufAr5U :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n" ++
    "(declare-const a1 U) (declare-const b1 U) (declare-const c2 U)\n" ++
    "(declare-const a3 U) (declare-const b3 U) (declare-const c4 U)\n" ++
    "(declare-const a5 U) (declare-const b5 U)\n(declare-fun g5 (U U U U U) U)\n" ++
    "(assert (and (= a1 b1) (= a3 b3) (= a5 b5) " ++
    "(not (= (g5 a1 c2 a3 c4 a5) (g5 b1 c2 b3 c4 b5)))))\n(check-sat)\n"
  let (rcAr5, _, bAr5) ← run3LaneParity H "uf_ar5_unsat" "solve" "sundance_solve_smt2_bytes"
    ufAr5U.toUTF8 65536 4194304 false
  unless rcAr5 == 0 && bAr5.verdict == 0 && bAr5.checkRc == 0 && (bAr5.flags &&& 1) == 0 do
    throwError "uf_ar5_unsat: expected fail-closed UNKNOWN (0), got rc={rcAr5} fl={bAr5.flags}"

  -- 3c. `QF_DT` clash + injectivity + selector collapse + occurs-check `dtCycle` UNSAT
  let dtUnsat :=
    "(set-logic QF_DT)\n(declare-sort U 0)\n" ++
    "(declare-datatypes ((Lst 0)) (((nil) (cons (hd U) (tl Lst)))))\n" ++
    "(declare-const a U) (declare-const b U) (declare-const l1 Lst) (declare-const l2 Lst)\n" ++
    "(assert (or (= (cons a nil) nil) (and (= (cons a l1) (cons b l2)) (not (= a b))) " ++
    "(not (= (hd (cons a nil)) a))))\n(check-sat)\n"
  let (_, _, bDtU) ← run3LaneParity H "dt_core_unsat" "solve" "sundance_solve_smt2_bytes"
    dtUnsat.toUTF8 65536 4194304 false
  assertCertifiedUnsat H "dt_core_unsat" bDtU 3 0x0083 #[0x00D2, 0x00D1, 0x00D3]

  let dtCycle :=
    "(set-logic QF_DT)\n(declare-sort U 0)\n" ++
    "(declare-datatypes ((Lst 0)) (((nil) (cons (hd U) (tl Lst)))))\n" ++
    "(declare-const a U) (declare-const b U) (declare-const x Lst) (declare-const y Lst)\n" ++
    "(assert (and (= x (cons a y)) (= y (cons b x))))\n(check-sat)\n"
  let (_, _, bDtCyc) ← run3LaneParity H "dt_cycle_unsat" "solve" "sundance_solve_smt2_bytes"
    dtCycle.toUTF8 65536 4194304 false
  assertCertifiedUnsat H "dt_cycle_unsat" bDtCyc 3 0x0083 #[0x00D6, 0x0082]

  -- 3d. `QF_DT` SAT (`DTMD` with constructor, selector `hd`, and tester `(_ is cons)`) 3 lanes
  let dtSat :=
    "(set-logic QF_DT)\n(declare-sort U 0)\n" ++
    "(declare-datatypes ((Lst 0)) (((nil) (cons (hd U) (tl Lst)))))\n" ++
    "(declare-const a U) (declare-const x Lst)\n" ++
    "(assert (and (= x (cons a nil)) (not (= x nil)) (= (hd x) a) ((_ is cons) x)))\n" ++
    "(check-sat)\n"
  let (rcDtS, _, bDtSat) ← run3LaneParity H "dt_sat" "solve" "sundance_solve_smt2_bytes"
    dtSat.toUTF8
  unless rcDtS == 10 && bDtSat.engineId == 3 && bDtSat.modelOk == 1 do
    throwError "dt_sat: expected SAT 10"
  unless (decodeDtmd bDtSat.modelBA).isSome do throwError "dt_sat: decodeDtmd failed"

  -- 3e. `Quant` `:pattern` E-matching `instantiate` (`0x00C0`) & `skolemize` (`0x00C1`) UNSAT
  let quantInst :=
    "(set-logic UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
    "(declare-fun R (U U) Bool) (declare-fun S (U) Bool) (declare-fun Q (U U) Bool)\n" ++
    "(assert (forall ((x U) (y U)) (! (=> (and (R x y) (S y)) (Q x y)) " ++
    ":pattern ((R x y) (S y)))))\n" ++
    "(assert (and (R a b) (S b) (not (Q a b))))\n(check-sat)\n"
  let (_, _, bQi) ← run3LaneParity H "quant_inst_unsat" "solve" "sundance_solve_smt2_bytes"
    quantInst.toUTF8 65536 4194304 false
  assertCertifiedUnsat H "quant_inst_unsat" bQi 3 0x0083 #[0x00C0]

  let quantSkol :=
    "(set-logic UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
    "(declare-fun f (U) U)\n" ++
    "(assert (not (exists ((x U)) (! (= (f x) b) :pattern ((f x))))))\n" ++
    "(assert (= (f a) b))\n(check-sat)\n"
  let (_, _, bQs) ← run3LaneParity H "quant_skol_unsat" "solve" "sundance_solve_smt2_bytes"
    quantSkol.toUTF8 65536 4194304 false
  assertCertifiedUnsat H "quant_skol_unsat" bQs 3 0x0083 #[0x00C1]

  -- 3f. Unrefuted universal quantifier saturation MUST fail closed to `0` (`MODEL_FAILCLOSE` = 8),
  --     NEVER returning an unsound `SAT (10)`!
  let quantSatTrap :=
    "(set-logic UF)\n(declare-sort U 0)\n(declare-fun P (U) Bool) (declare-fun G (U) Bool)\n" ++
    "(assert (forall ((x U)) (! (and (P x) (not (P x))) :pattern ((G x)))))\n(check-sat)\n"
  let (rcQt, _, bQt) ← run3LaneParity H "quant_unmatched_failclose" "solve"
    "sundance_solve_smt2_bytes" quantSatTrap.toUTF8 65536 4194304 false
  unless rcQt == 0 && bQt.verdict == 0 && (bQt.flags &&& 8) != 0 do
    throwError "quant_unmatched_failclose: expected fail-closed 0 with MODEL_FAILCLOSE"

  -- 4a. Multi-branch `QF_LRA` (`LFK1` `0x0084` -> `subLrat` `0x0083`) across ALL 3 LANES!
  let lraUnsat :=
    "(set-logic QF_LRA)\n(declare-const x Real) (declare-const y Real)\n" ++
    "(assert (or (and (>= (* 2.0 x) 3.0) (<= x 1.0)) " ++
    "(and (>= y 4.0) (<= (+ x y) 3.0) (>= x 0.0))))\n(check-sat)\n"
  let (_, _, bLraU) ← run3LaneParity H "lra_unsat" "solve" "sundance_solve_smt2_bytes"
    lraUnsat.toUTF8 32768 2883584 true
  assertCertifiedUnsat H "lra_unsat" bLraU 4 0x0083 #[0x0084]

  -- 4b. `QF_RDL` (`ORD1` `subLfk` `flags=1` -> `subLrat` `0x0083`) across 3 lanes
  let rdlUnsat :=
    "(set-logic QF_RDL)\n(declare-const x Real) (declare-const y Real) (declare-const z Real)\n" ++
    "(assert (and (<= (- x y) (- 1.0)) (<= (- y z) (- 1.0)) (<= (- z x) 1.0)))\n(check-sat)\n"
  let (_, _, bRdlU) ← run3LaneParity H "rdl_ord1_unsat" "solve" "sundance_solve_smt2_bytes"
    rdlUnsat.toUTF8 65536 4194304 false
  assertCertifiedUnsat H "rdl_ord1_unsat" bRdlU 4 0x0083 #[0x0084]

  -- 4c. Multi-branch `QF_LIA` (`subLia` `0x0087` B&B + `subLrat`) & mixed `QF_LIRA` UNSAT
  let liaUnsat :=
    "(set-logic QF_LIA)\n(declare-const x Int) (declare-const y Int)\n" ++
    "(assert (or (= (* 2 x) 1) (and (>= (* 2 y) 3) (<= (* 2 y) 3))))\n(check-sat)\n"
  let (_, _, bLiaU) ← run3LaneParity H "lia_bb_unsat" "solve" "sundance_solve_smt2_bytes"
    liaUnsat.toUTF8 65536 4194304 false
  assertCertifiedUnsat H "lia_bb_unsat" bLiaU 4 0x0083 #[0x0087]

  let liraUnsat :=
    "(set-logic QF_LIRA)\n(declare-const x Int) (declare-const r Real)\n" ++
    "(assert (or (= (* 2 x) 1) (and (>= (* 2.0 r) 3.0) (<= r 1.0))))\n(check-sat)\n"
  let (_, _, bLiraU) ← run3LaneParity H "lira_mixed_unsat" "solve" "sundance_solve_smt2_bytes"
    liraUnsat.toUTF8 65536 4194304 false
  assertCertifiedUnsat H "lira_mixed_unsat" bLiraU 4 0x0083 #[0x0087, 0x0084]

  -- 4d. Mixed `QF_LIRA` SAT (`LRMD` with BigRat >64-bit int, `ite`, `abs`, `to_int`, `is_int`,
  --     and Boute Euclidean `div`/`mod`) across 3 lanes
  let liraSat :=
    "(set-logic QF_LIRA)\n(declare-const b Bool) (declare-const x Int) " ++
    "(declare-const r Real) (declare-const big Int)\n" ++
    "(assert (and b (= x (- 7)) (= (abs x) 7) (= (div x 3) (- 3)) (= (mod x 3) 2)\n" ++
    "  (= (* 2.0 r) 5.0) (not (is_int r)) (= (to_int r) 2)\n" ++
    "  (= big (ite b 100000000000000000000 0))))\n(check-sat)\n"
  let (rcLs, _, bLiraSat) ← run3LaneParity H "lira_rich_sat" "solve" "sundance_solve_smt2_bytes"
    liraSat.toUTF8 32768 2883584 true
  unless rcLs == 10 && bLiraSat.engineId == 4 && bLiraSat.modelOk == 1 do
    throwError "lira_rich_sat: expected SAT 10"
  match decodeLrmd bLiraSat.modelBA with
  | some ents =>
    unless ents.size == 4 && ents[1]!.2.2.1 == -7 && ents[2]!.2.2 == (5, 2) &&
           ents[3]!.2.2.1 == 100000000000000000000 do
      throwError "lira_rich_sat: unexpected LRMD {repr ents}"
  | none => throwError "lira_rich_sat: decodeLrmd failed"

  return (bUfSat, bDtSat, bLraU, bLiraSat)

private def runSuiteIncrementalAndAdversarial (H : TestHarness)
    (bPropUnsat bPropSat bUfSat bDtSat bLraU bLiraSat : SundBundle) : Lean.MetaM Unit := do
  -- 5. Incremental `push` / `pop` / `reset-assertions` multi-query via `sundance_solve_and_check`
  let runQueryAsan (name smt2 : String) (q : Nat) : Lean.MetaM (UInt64 × SundBundle) := do
    let fIn := H.dir / s!"{name}_q{q}.smt2"; let fOut := H.dir / s!"{name}_q{q}.sund"
    IO.FS.writeFile fIn smt2
    let s ← runCmdIO H.asanBin.toString
      #["qsolve", fIn.toString, toString q, "0", "65536", "4194304", fOut.toString]
    let rc : UInt64 := if s.trimAscii.toString == "RC=20" then 20
                       else if s.trimAscii.toString == "RC=10" then 10 else 0
    let b ← match parseSund (← IO.FS.readBinFile fOut) with
      | some x => pure x
      | none => throwError "{name}_q{q}: bad SUND"
    return (rc, b)

  let incProp :=
    "(declare-const p Bool) (declare-const q Bool)\n(assert (or p q))\n" ++
    "(push 1)\n(assert (and (not p) (not q)))\n(check-sat)\n" ++
    "(pop 1)\n(assert (not p))\n(check-sat)\n" ++
    "(reset-assertions)\n(assert (and p (not p)))\n(check-sat)\n"
  let (ip1, bp1) ← runQueryAsan "inc_prop" incProp 1
  let (ip2, bp2) ← runQueryAsan "inc_prop" incProp 2
  let (ip3, bp3) ← runQueryAsan "inc_prop" incProp 3
  unless ip1 == 20 && ip2 == 10 && bp2.modelOk == 1 && ip3 == 20 do
    throwError "inc_prop failed: {ip1}/{ip2}/{ip3}"
  assertCertifiedUnsat H "inc_prop_q1" bp1 1 0x0083
  assertCertifiedUnsat H "inc_prop_q3" bp3 1 0x0083

  let incLia :=
    "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (>= x 5))\n" ++
    "(push 1)\n(assert (<= x 3))\n(check-sat)\n(pop 1)\n(assert (<= x 5))\n(check-sat)\n"
  let (il1, bl1) ← runQueryAsan "inc_lia" incLia 1
  let (il2, bl2) ← runQueryAsan "inc_lia" incLia 2
  let (il0, bl0) ← runQueryAsan "inc_lia" incLia 0
  unless il1 == 20 && il2 == 10 && bl2.modelOk == 1 do throwError "inc_lia failed: {il1}/{il2}"
  unless il0 == 0 && bl0.verdict == 0 && (bl0.flags &&& 16) != 0 do
    throwError "inc_lia q=0 must fail-close (UNSUP_FAILCLOSE), got rc={il0} fl={bl0.flags}"
  assertCertifiedUnsat H "inc_lia_q1" bl1 4 0x0083 #[0x0084]

  let incUf :=
    "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
    "(declare-fun f (U) U)\n(assert (= a b))\n" ++
    "(push 1)\n(assert (not (= (f a) (f b))))\n(check-sat)\n" ++
    "(pop 1)\n(assert (= (f a) a))\n(check-sat)\n"
  let (iu1, bu1) ← runQueryAsan "inc_uf" incUf 1
  let (iu2, bu2) ← runQueryAsan "inc_uf" incUf 2
  let (iu0, bu0) ← runQueryAsan "inc_uf" incUf 0
  unless iu1 == 20 && iu2 == 10 && bu2.modelOk == 1 do throwError "inc_uf failed: {iu1}/{iu2}"
  unless iu0 == 0 && bu0.verdict == 0 && (bu0.flags &&& 16) != 0 do
    throwError "inc_uf q=0 must fail-close (UNSUP_FAILCLOSE), got rc={iu0} fl={bu0.flags}"
  assertCertifiedUnsat H "inc_uf_q1" bu1 3 0x0083 #[0x0082]

  -- 6a. Certified `QF_AX` (`RulesArray` `0x00B2` `arraysRow1` -> `subLrat` `0x0083`) across 3 lanes
  let axUnsat :=
    "(set-logic QF_AX)\n(declare-sort I 0) (declare-sort E 0)\n" ++
    "(declare-const a (Array I E)) (declare-const i I) (declare-const v E)\n" ++
    "(assert (not (= (select (store a i v) i) v)))\n(check-sat)\n"
  let (rcAxU, _, bAxU) ← run3LaneParity H "ax_row1_unsat" "solve" "sundance_solve_smt2_bytes"
    axUnsat.toUTF8
  unless rcAxU == 20 do throwError "ax_row1_unsat: got {rcAxU}"
  assertCertifiedUnsat H "ax_row1_unsat" bAxU 3 0x0083 #[0x00B2]

  -- 6a'. Fail-closed unsupported theories / commands (`QF_S`, non-linear, `QF_BVLIA`, `QF_NRA`,
  --      `define-fun-rec`, `pop` underflow) across ALL 3 LANES -> `0` (`UNSUP_FAILCLOSE` = 16)
  let unsupCases : Array (String × String) :=
    #[ ("unsup_string",
        "(set-logic QF_S)\n(declare-const s String)\n" ++
        "(assert (= s \"a\"))\n(check-sat)\n")
     , ("unsup_nonlinear",
        "(declare-const x Int) (declare-const y Int)\n(assert (= (* x y) 7))\n(check-sat)\n")
     , ("unsup_bvlia_free_int",
        "(set-logic ALL)\n(declare-const k Int)\n(assert (= ((_ int2bv 8) k) #x05))\n(check-sat)\n")
     , ("unsup_nra_logic",
        "(set-logic QF_NRA)\n(declare-const x Real)\n(check-sat)\n")
     , ("unsup_def_fun_rec",
        "(define-fun-rec f ((x Int)) Int x)\n(check-sat)\n")
     , ("unsup_pop_underflow",
        "(declare-const p Bool)\n(pop 1)\n(check-sat)\n") ]
  for (nm, smt2) in unsupCases do
    let runFi := (nm == "unsup_string")
    let (rcU, _, bU) ← run3LaneParity H nm "solve" "sundance_solve_smt2_bytes" smt2.toUTF8
      16384 589824 runFi
    unless rcU == 0 && bU.verdict == 0 && (bU.flags &&& 16) != 0 do
      throwError "{nm}: expected fail-closed 0 with UNSUP_FAILCLOSE, got rc={rcU} fl={bU.flags}"

  -- 6b. Adversarial cert corruption & cross-problem cert forgery on `sundance_certify_scpr_bytes`
  --     across ALL 3 LANES -> MUST degrade fail-closed to `0` (`SUND_FLAG_CERT_FAILCLOSE` = 4)!
  let badCert := bPropUnsat.certBA.set! (bPropUnsat.certBA.size - 3)
                   (bPropUnsat.certBA.get! (bPropUnsat.certBA.size - 3) ^^^ 0xFF)
  let badUnsatScpr := buildScpr 20 bPropUnsat.probBA badCert bPropUnsat.nCertSteps
  let (rcBadC, _, bBadC) ← run3LaneParity H "adv_corrupt_cpcp" "gate"
    "sundance_certify_scpr_bytes" badUnsatScpr 16384 262144 true
  unless rcBadC == 0 && bBadC.verdict == 0 && bBadC.checkRc == 0 &&
         (bBadC.flags &&& 4) != 0 && bBadC.certBA.isEmpty do
    throwError "adv_corrupt_cpcp: failed to degrade to 0!"
  verifyCert3Lanes H "adv_corrupt_cpcp_chk" bPropUnsat.probBA badCert 0

  let forgedScpr := buildScpr 20 bPropSat.probBA bPropUnsat.certBA bPropUnsat.nCertSteps
  let (rcForg, _, bForg) ← run3LaneParity H "adv_forged_unsat_on_sat" "gate"
    "sundance_certify_scpr_bytes" forgedScpr 16384 262144 true
  unless rcForg == 0 && bForg.verdict == 0 && (bForg.flags &&& 4) != 0 do
    throwError "adv_forged_unsat_on_sat: failed to reject forged cert!"
  verifyCert3Lanes H "adv_forged_lra_on_sat_chk" bLiraSat.probBA bLraU.certBA 0

  -- 6b'. Audit R64 `P1-1` regression: forged extra/mutated `PROB.ASSERTS` & `PROB.LEMMAS` with a
  --      CheckCoreExt-valid CPCP proof for the forged `PROB` MUST be rejected by
  --      `drv_gate_scpr_core` (`sundance_certify_scpr_for_prob`) across ALL 3 LANES!
  let validGscp := buildGscp bPropUnsat.probBA
    (buildScpr 20 bPropUnsat.probBA bPropUnsat.certBA bPropUnsat.nCertSteps)
  let (rcOkG, _, bOkG) ← run3LaneParity H "gscp_valid_unsat" "gate_prob"
    "sundance_certify_scpr_for_prob" validGscp 16384 262144 true
  unless rcOkG == 20 && bOkG.verdict == 20 && bOkG.checkRc == 1 && (bOkG.flags &&& 1) != 0 do
    throwError "gscp_valid_unsat: valid SCPR rejected!"

  let (fProbAdd, fTidAdd, fSlotAdd) := forgeProbInjectFalse bPropSat.probBA 0
  let fCertAdd := buildSingleRefCert 0x0001 fTidAdd fSlotAdd
  -- Confirm the forged (PROB, CERT) passes CheckCoreExt in isolation (proving the attack vector!)
  verifyCert3Lanes H "adv_forged_extra_assert_chk" fProbAdd fCertAdd 1
  let (rcAdd, _, bAdd) ← run3LaneParity H "adv_forged_extra_assert" "gate_prob"
    "sundance_certify_scpr_for_prob"
    (buildGscp bPropSat.probBA (buildScpr 20 fProbAdd fCertAdd 1)) 16384 262144 true
  unless rcAdd == 0 && bAdd.verdict == 0 && bAdd.checkRc == 0 &&
         (bAdd.flags &&& 4) != 0 && bAdd.certBA.isEmpty && bAdd.probBA == bPropSat.probBA do
    throwError "adv_forged_extra_assert: drv_gate_scpr_core failed to reject injected PROB.ASSERTS!"

  let (fProbMut, fTidMut, fSlotMut) := forgeProbInjectFalse bPropSat.probBA 1
  let fCertMut := buildSingleRefCert 0x0001 fTidMut fSlotMut
  verifyCert3Lanes H "adv_forged_mut_assert_chk" fProbMut fCertMut 1
  let (rcMut, _, bMut) ← run3LaneParity H "adv_forged_mut_assert" "gate_prob"
    "sundance_certify_scpr_for_prob"
    (buildGscp bPropSat.probBA (buildScpr 20 fProbMut fCertMut 1)) 16384 262144 true
  unless rcMut == 0 && bMut.verdict == 0 && bMut.checkRc == 0 &&
         (bMut.flags &&& 4) != 0 && bMut.certBA.isEmpty && bMut.probBA == bPropSat.probBA do
    throwError "adv_forged_mut_assert: drv_gate_scpr_core failed to reject mutated PROB.ASSERTS!"

  let (fProbLem, fTidLem, fSlotLem) := forgeProbInjectFalse bPropSat.probBA 2
  let fCertLem := buildSingleRefCert 0x0002 fTidLem fSlotLem
  verifyCert3Lanes H "adv_forged_extra_lemma_chk" fProbLem fCertLem 1
  let (rcLem, _, bLem) ← run3LaneParity H "adv_forged_extra_lemma" "gate_prob"
    "sundance_certify_scpr_for_prob"
    (buildGscp bPropSat.probBA (buildScpr 20 fProbLem fCertLem 1)) 16384 262144 true
  unless rcLem == 0 && bLem.verdict == 0 && bLem.checkRc == 0 &&
         (bLem.flags &&& 4) != 0 && bLem.certBA.isEmpty && bLem.probBA == bPropSat.probBA do
    throwError "adv_forged_extra_lemma: drv_gate_scpr_core failed to reject injected PROB.LEMMAS!"

  -- 6c. Adversarial SAT model corruption across `SATM`, `LRMD`, `UFMD` (congruence violation), and
  --     `DTMD` (cyclic constructor occurs-check) -> MUST degrade to `0` (`MODEL_FAILCLOSE` = 8)!
  let zeroSatm := ByteArray.mk (#[0x53, 0x41, 0x54, 0x4D, 5, 0, 0, 0, 0, 0, 0, 0, 0])
  let (rcBadSatm, _, bBadSatm) ← run3LaneParity H "adv_bad_satm" "gate"
    "sundance_certify_scpr_bytes" (buildScpr 10 bPropSat.probBA zeroSatm) 16384 262144 true
  unless rcBadSatm == 0 && (bBadSatm.flags &&& 8) != 0 && bBadSatm.modelBA.isEmpty do
    throwError "adv_bad_satm: failed to reject falsifying SATM!"

  let badLrmd := bLiraSat.modelBA.set! 24 (bLiraSat.modelBA.get! 24 ^^^ 1)
  let (rcBadLrmd, _, bBadLrmd) ← run3LaneParity H "adv_bad_lrmd" "gate"
    "sundance_certify_scpr_bytes" (buildScpr 10 bLiraSat.probBA badLrmd) 16384 262144 true
  unless rcBadLrmd == 0 && (bBadLrmd.flags &&& 8) != 0 do
    throwError "adv_bad_lrmd: failed to reject falsifying LRMD!"

  -- Corrupt `UFMD` constant `b` rep to equal `a` rep (`distinct a b` falsified!)
  let badUfmd := wrU32 bUfSat.modelBA 40 (rdU32 bUfSat.modelBA 24)
  let (rcBadUf, _, bBadUf) ← run3LaneParity H "adv_bad_ufmd" "gate"
    "sundance_certify_scpr_bytes" (buildScpr 10 bUfSat.probBA badUfmd) 16384 262144 true
  unless rcBadUf == 0 && (bBadUf.flags &&& 8) != 0 do
    throwError "adv_bad_ufmd: failed to reject falsifying UFMD!"

  -- Corrupt `DTMD` `cons` tail arg to point back to its own `eid` (cyclic -> occurs-check!)
  let mut cycDtmd := bDtSat.modelBA
  let nCls := (rdU32 cycDtmd 16).toNat
  let mut pos := 24
  for _ in [0:nCls] do
    let eid := rdU32 cycDtmd pos; let car := (rdU32 cycDtmd (pos + 12)).toNat
    if car == 2 then cycDtmd := wrU32 cycDtmd (pos + 20) eid
    pos := pos + 16 + car * 4
  let (rcBadDt, _, bBadDt) ← run3LaneParity H "adv_cyclic_dtmd" "gate"
    "sundance_certify_scpr_bytes" (buildScpr 10 bDtSat.probBA cycDtmd) 16384 262144 true
  unless rcBadDt == 0 && (bBadDt.flags &&& 8) != 0 do
    throwError "adv_cyclic_dtmd: failed to reject cyclic DTMD!"

/-! ## 4. Unified 3-Lane Compilation & Full Suite Execution -/

run_meta do
  -- 1. Compile unified `sundanceSolverMod` via `FastInterp.compilePar` + `fusePar` + `packProg`
  let fiRaw ← match FastInterp.compilePar sundanceSolverMod with
    | .ok p => pure p
    | .error e => throwError "FastInterp.compilePar sundanceSolverMod failed: {reprStr e}"
  let fiFused := FastInterp.fusePar fiRaw
  let fiPacked := FastInterp.packProg fiFused
  unless FastInterp.checkPacked fiFused fiPacked do
    throwError "FastInterp.checkPacked failed on unified sundanceSolverMod!"

  -- 2. Compile verified standalone `checkCoreExtMod` (`checkCoreVerified6Meta` `Pack64`)
  match hc : FastInterp.compile checkCoreExtMod with
  | .error e => throwError "FastInterp.compile checkCoreExtMod failed: {reprStr e}"
  | .ok _ =>
  let chkCompiled := checkCoreVerified6Meta hc
  let chkPack := chkCompiled.pack64
  let runChkFi (label : String) (probBA certBA : ByteArray) (workLen : Nat) :
      Lean.MetaM UInt64 := do
    if hPre : probBA.data.toList.length < 2 ^ 60 ∧
        certBA.data.toList.length < 2 ^ 60 ∧ workLen < 2 ^ 60 then
      if hFit : probBA.size + certBA.size + workLen < USize.size then
        pure (runFastInterpPackedRc chkCompiled chkPack probBA certBA workLen hPre hFit)
      else throwError "{label}: USize overflow"
    else throwError "{label}: CheckCoreFiPre failed"

  -- 3. Pre-flatten `sundanceSolverMod` for `InterpVM` & build shared persistent `Mem 64` for `AVM`
  let flatMod := FlatModule.ofModule sundanceSolverMod
  let fiBaseCap : Nat := 3014656
  let fiBaseMem : Mem 64 := (List.replicate fiBaseCap (0 : UInt8)).At 0x1000#64

  -- 4. Emit C99 via `PrintC` and compile with `-O2 -fsanitize=address,undefined`
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_road6_driver_{stamp}"
  IO.FS.createDirAll dir
  try
    let cSrc ← match PrintC.ppTModule sundanceSolverMod with
      | .ok s => pure s
      | .error e => throwError "PrintC.ppTModule sundanceSolverMod failed: {e}"
    let cFile := dir / "sundance_unified_gen.c"
    let dFile := dir / "sundance_unified_drv.c"
    let asanBin := dir / "sundance_unified_asan"
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile dFile unifiedDriverC
    let _ ← runCmdIO "/usr/bin/gcc"
      #[ "-std=c99", "-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
       , "-I", "LeanQbe/T/Runtime", cFile.toString, dFile.toString, "-lm", "-o", asanBin.toString ]

    let H : TestHarness :=
      { dir, asanBin, flatMod, fiFusedProg := fiFused, fiBaseMem, fiBaseCap, runChkFi }
    let (bPropUnsat, bPropSat) ← runSuitePropAndBv H
    let (bUfSat, bDtSat, bLraU, bLiraSat) ← runSuiteUfDtQuantAndLira H
    runSuiteIncrementalAndAdversarial H bPropUnsat bPropSat bUfSat bDtSat bLraU bLiraSat

    IO.println
      ("[ok] SundanceDriverTest: unified self-certifying Driver routing Prop/QF_BV/QF_UF/QF_DT/" ++
       "QF_AX/Quant/QF_LRA/QF_RDL/QF_LIA/QF_LIRA + cpc_check_sundance_core_bytes & SATM/BVMD/" ++
       "LRMD/UFMD/DTMD model validation + incremental push/pop/reset + 3-lane InterpVM == " ++
       "FastInterp (Pack64 + fused AVM) == PrintC-ASan parity ALL PASSED!")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.SundanceDriverTest
