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
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
import LeanQbe.T.Examples.Sundance.Src.KissatBridge
import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
import LeanQbe.T.Examples.Sundance.Src.CdclT
import LeanQbeTest.T.Common.StrUtil
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Logic.FrameCalc
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
meta import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
meta import LeanQbe.T.Examples.Sundance.Src.KissatBridge
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
meta import LeanQbe.T.Examples.Sundance.Src.CdclT
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.Common.StrUtil

/-!
# Sundance Wave-1 (`SUN-ROAD-5`) End-to-End Multi-Step `CPCP -> subLrat` Proof Closure Test Suite

M6 leaf test (`rdeps == 0`, private `import` and `meta import` only, `0` Hub imports, `0` X64/Arm64
arch imports) verifying end-to-end SMT-LIB2 -> solver -> `cpc_check_sundance_core_bytes == 1`
closure and binary SAT model serialization across all Sundance Wave-1 engines:

1. **`Prop` (`KissatBridge.sundance_prop_solve_smt2`)**: Tseitin `let`/`and`/`or`/`=>`/`xor`/`=`/
   `ite` + nested `not` double-negation + PHP(3,2) pigeonhole UNSAT -> `CPCP -> StepOp.subLrat`
   (`0x0083`); configurable `solve_fuel`; symbol-indexed `"SATM"` (`0x4D544153`) SAT models.
2. **Modular `QF_BV` (`KissatBridge.sundance_bv_solve_smt2` & `sundance_bv_can_route_prob`)**:
   `BvPoly` ring wraparound & nilpotent `2*x = 1` UNSAT -> `StepOp.subBvp` (`0x0085`) with `vmap`
   accepted by `cpc_check_sundance_core_bytes == 1`; `"BVMD"` (`0x444D5642`) SAT models; `int2bv`
   mixed `QF_BVLIA` fail-closed routing guard (`0`).
3. **`QF_LRA`, `QF_RDL`, `QF_LIA`, `QF_LIRA` (`LiraSmt2.sundance_lira_solve_cpcp`)**: multi-branch
   Simplex Farkas `LFK1` (`subLfk` `flags=0`), difference-logic `ORD1` (`subLfk` `flags=1`),
   pruned Branch-and-Bound (`subLia` `0x0087`), and mixed `Int`+`Real` multi-branch refutations
   closed by `StepOp.subLrat` (`0x0083`); exact arbitrary-precision `"LRMD"` (`0x444D524C`) models.
4. **`QF_UF`, `QF_DT`, `Quant` + `:pattern` (`CdclT.sundance_cdclt_solve_fe_bytes`)**: multi-branch
   congruence + Bool predicate congruence (`subCc`), algebraic datatype `dtClash` / `dtInjective` /
   `dtCollapseSel` / `dtCollapseTest` / `dtSplit` / 2-hop `dtCycle`, and `:pattern` E-matching
   `instantiate` (`0x00C0`) + negated-`exists` `skolemize` (`0x00C1`) closed by `StepOp.subLrat`;
   `"UFMD"` (`0x444D4655`) and `"DTMD"` (`0x444D5444`) SAT models.
5. **Incremental `push` / `pop` / `reset-assertions` Multi-`check-sat` Closure** across `Prop`,
   `QF_LIRA`, and `QF_UF`, verifying UNSAT before `pop` (`cpc_check_sundance_core_bytes == 1`),
   SAT after `pop` (valid model), and UNSAT after `reset-assertions`
   (`cpc_check_sundance_core_bytes == 1`).
6. **3-Lane Checker Verification (`InterpVM` + `FastInterp` `checkCoreVerified6` `Pack64` +
   `PrintC` C99 `-O2 -fsanitize=address,undefined`) & Solver `InterpVM` == `PrintC-ASan` Parity**.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceCertClosureTest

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
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Sundance.Src
open LeanQbe.T.Examples.Sundance.Src.KissatBridge
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit
open LeanQbe.T.Examples.Sundance.Src.LiraSmt2

-- Architecture-isolation guard: solver & leaf tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceCertClosureTest leaked arch imports: {arch.toList}"

/-! ## 1. Closed Module Assembly, Structural Guards, & `<= std3` Kernel Axiom Audits -/

private def fullPropBvMod : LeanQbe.T.Module :=
  linkSundancePropBvBackend bvpoly_fns

private theorem bvpolyFns_wf : ∀ f ∈ bvpoly_fns, f.Wf := by
  intro f hf
  rcases List.mem_iff_append.mp hf with ⟨pre, post, hsplit⟩
  exact (bvPolyModule_ok.ofModule.fnsOk pre f post hsplit).1

theorem fullPropBvMod_wf : ∀ f ∈ fullPropBvMod.fns, f.Wf :=
  linkSundancePropBvBackend_wf bvpolyFns_wf

#guard fullPropBvMod.checkAcyclic == true
#guard fullPropBvMod.externs.isEmpty
#guard fullPropBvMod.exits.isEmpty
#guard fullPropBvMod.fns.all (fun f => f.as.length <= 6)
#guard sundanceLiraFullMod.checkAcyclic == true
#guard sundanceLiraFullMod.externs.isEmpty
#guard sundanceLiraFullMod.exits.isEmpty
#guard cdclTFullModule.checkAcyclic == true
#guard cdclTFullModule.externs.isEmpty
#guard cdclTFullModule.exits.isEmpty
#guard (PrintC.ppTModule fullPropBvMod).isOk
#guard (PrintC.ppTModule sundanceLiraFullMod).isOk
#guard (PrintC.ppTModule cdclTFullModule).isOk
#guard (PrintC.ppTModule checkCoreExtMod).isOk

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
#assert_std3 checkCoreExtSundance_callSpec
#assert_std3 checkCoreExt_sundance_unsatDt_sound
#assert_std3 checkCoreSpec6At
#assert_std3 fullPropBvMod_wf
#assert_std3 farkasEmitFns_wf
#assert_std3 sundanceLiraCoreMod_wf
#assert_std3 liraSmt2Fns_wf
#assert_std3 sundanceLiraFullMod_wf
#assert_std3 cdclt_fns_wf
#assert_std3 cdclTFull_fns_wf

/-! ## 2. `"SCPR"` Wire Parsers, Binary Model Decoders, & C99 ASan+UBSan Harness -/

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
    , ``checkCore_fastinterp_unsatDt_sound
    , ``kissatBridgeModule_wf
    , ``sundanceBvBackendModule_wf
    , ``sundancePropBvModule_wf
    , ``fullPropBvMod_wf
    , ``farkasEmitFns_wf
    , ``sundanceLiraCoreMod_wf
    , ``liraSmt2Fns_wf
    , ``sundanceLiraFullMod_wf
    , ``cdclt_fns_wf
    , ``cdclTFull_fns_wf ]

private def rdU32 (ba : ByteArray) (off : Nat) : UInt32 :=
  (ba.get! off).toUInt32 |||
  ((ba.get! (off + 1)).toUInt32 <<< 8) |||
  ((ba.get! (off + 2)).toUInt32 <<< 16) |||
  ((ba.get! (off + 3)).toUInt32 <<< 24)

private def rdU64 (ba : ByteArray) (off : Nat) : UInt64 :=
  (rdU32 ba off).toUInt64 ||| ((rdU32 ba (off + 4)).toUInt64 <<< 32)

private structure ScprBundle where
  verdict  : UInt32
  probBA   : ByteArray
  payBA    : ByteArray
  nSteps   : UInt32
  flags    : UInt32
  totalEnd : Nat

private def parseScpr (ba : ByteArray) : Option ScprBundle := do
  if ba.size < 32 then failure
  if rdU32 ba 0 != 0x52504353 then failure -- "SCPR"
  let verdict := rdU32 ba 4
  let pOff := (rdU32 ba 8).toNat
  let pLen := (rdU32 ba 12).toNat
  let payOff := (rdU32 ba 16).toNat
  let payLen := (rdU32 ba 20).toNat
  let nSteps := rdU32 ba 24
  let flags  := rdU32 ba 28
  if pOff != 32 || pLen == 0 || payLen == 0 then failure
  if pOff + pLen > payOff || payOff + payLen > ba.size then failure
  some {
    verdict
    probBA := ba.extract pOff (pOff + pLen)
    payBA  := ba.extract payOff (payOff + payLen)
    nSteps
    flags
    totalEnd := payOff + payLen
  }

/-- Extract the ordered list of `(opc, flags)` pairs from a `CPCP` certificate blob. -/
private def extractCertSteps (cert : ByteArray) : Option (Array (UInt32 × UInt32)) := do
  if cert.size < 64 then failure
  if rdU32 cert 0 != 0x50435043 || rdU32 cert 4 != 1 then failure
  let nSteps := (rdU32 cert 28).toNat
  let stepWords := (rdU32 cert 32).toNat
  let nSx := (rdU32 cert 8).toNat
  let nSyx := (rdU32 cert 12).toNat
  let nNx := (rdU32 cert 16).toNat
  let nPx := (rdU32 cert 20).toNat
  let nLx := (rdU32 cert 24).toNat
  let align8 (n : Nat) : Nat := ((n + 7) / 8) * 8
  let stepOff := 64 + nSx * 16 + nSyx * 16 + nNx * 16 + align8 (nPx * 4) + nLx * 8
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

/-- Decode `"SATM"` (`0x4D544153`): returns `sym_id -> Bool`. -/
private def decodeSatm (mdl : ByteArray) : Option (Array Bool) := do
  if mdl.size < 8 || rdU32 mdl 0 != 0x4D544153 then failure
  let nVars := (rdU32 mdl 4).toNat
  if nVars == 0 || 8 + nVars > mdl.size then failure
  let mut res : Array Bool := #[]
  for i in [1:nVars] do
    res := res.push (mdl.get! (8 + i) != 0)
  some res

/-- Decode `"BVMD"` (`0x444D5642`): returns `Array (sym_id × width × Nat)`. -/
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
      let limb := (rdU64 mdl pos).toNat
      pos := pos + 8
      v := v ||| (limb <<< (64 * li))
    v := v % (1 <<< vw)
    out := out.push (symId, vw, v)
  some out

/-- Decode `"LRMD"` (`0x444D524C`): `Array (sym_id × sort_kind × Int × Nat)` `(num, den)`. -/
private def decodeLrmd (mdl : ByteArray) : Option (Array (UInt32 × UInt32 × Int × Nat)) := do
  if mdl.size < 16 || rdU32 mdl 0 != 0x444D524C || rdU32 mdl 4 != 1 then failure
  let nEnt := (rdU32 mdl 8).toNat
  let tot := (rdU32 mdl 12).toNat
  if tot > mdl.size then failure
  let mut pos := 16
  let mut out := #[]
  for _ in [0:nEnt] do
    if pos + 16 > tot then failure
    let symId := rdU32 mdl pos
    let sk := rdU32 mdl (pos + 4)
    let w2 := rdU32 mdl (pos + 8)
    let w3 := rdU32 mdl (pos + 12)
    pos := pos + 16
    if sk == 0 then
      out := out.push (symId, 0, if w2 != 0 then 1 else 0, 1)
    else
      let neg := (w2 &&& 0x80000000) != 0
      let nNum := (w2 &&& 0x7FFFFFFF).toNat
      let nDen := w3.toNat
      if nDen == 0 || pos + (nNum + nDen) * 8 > tot then failure
      let mut numMag : Nat := 0
      for i in [0:nNum] do
        numMag := numMag ||| ((rdU64 mdl pos).toNat <<< (64 * i))
        pos := pos + 8
      let mut denMag : Nat := 0
      for i in [0:nDen] do
        denMag := denMag ||| ((rdU64 mdl pos).toNat <<< (64 * i))
        pos := pos + 8
      if denMag == 0 then failure
      let num : Int := if neg then -Int.ofNat numMag else Int.ofNat numMag
      out := out.push (symId, sk, num, denMag)
  some out

/-- Decode `"UFMD"` (`0x444D4655`): returns `(0-ary map sym->val, fun rows sym->Array row)`. -/
private def decodeUfmd (mdl : ByteArray) :
    Option (Array (UInt32 × UInt32 × UInt32) × Array (UInt32 × Array (Array UInt32))) := do
  if mdl.size < 16 || rdU32 mdl 0 != 0x444D4655 || rdU32 mdl 4 != 1 then failure
  let nEnt := (rdU32 mdl 8).toNat
  let tot := (rdU32 mdl 12).toNat
  if tot > mdl.size then failure
  let mut pos := 16
  let mut consts := #[]
  let mut funs := #[]
  for _ in [0:nEnt] do
    if pos + 16 > tot then failure
    let symId := rdU32 mdl pos
    let kind := rdU32 mdl (pos + 4)
    let w2 := rdU32 mdl (pos + 8)
    pos := pos + 16
    if kind == 0 || kind == 1 then
      consts := consts.push (symId, kind, w2)
    else if kind == 2 then
      let ar := (w2 &&& 0xFFFF).toNat
      let nRows := (w2 >>> 16).toNat
      let rBytes := nRows * (ar + 1) * 4
      let aBytes := ((rBytes + 7) / 8) * 8
      if pos + aBytes > tot then failure
      let mut rows := #[]
      for r in [0:nRows] do
        let mut row := #[]
        for c in [0:ar + 1] do
          row := row.push (rdU32 mdl (pos + (r * (ar + 1) + c) * 4))
        rows := rows.push row
      pos := pos + aBytes
      funs := funs.push (symId, rows)
    else failure
  some (consts, funs)

/-- Decode `"DTMD"` (`0x444D5444`): returns `(eclasses (eid × csym × args), consts (sym × rep))`. -/
private def decodeDtmd (mdl : ByteArray) :
    Option (Array (UInt32 × UInt32 × Array UInt32) × Array (UInt32 × UInt32 × UInt32)) := do
  if mdl.size < 24 || rdU32 mdl 0 != 0x444D5444 || rdU32 mdl 4 != 1 then failure
  let nEnt := (rdU32 mdl 8).toNat
  let tot := (rdU32 mdl 12).toNat
  if tot > mdl.size then failure
  let nCls := (rdU32 mdl 16).toNat
  let mut pos := 24
  let mut cls := #[]
  for _ in [0:nCls] do
    if pos + 16 > tot then failure
    let eid := rdU32 mdl pos
    let csym := rdU32 mdl (pos + 8)
    let car := (rdU32 mdl (pos + 12)).toNat
    pos := pos + 16
    if pos + car * 4 > tot then failure
    let mut args := #[]
    for j in [0:car] do
      args := args.push (rdU32 mdl (pos + j * 4))
    pos := pos + car * 4
    cls := cls.push (eid, csym, args)
  pos := ((pos + 7) / 8) * 8
  let mut consts := #[]
  for _ in [0:nEnt] do
    if pos + 16 > tot then failure
    let symId := rdU32 mdl pos
    let kind := rdU32 mdl (pos + 4)
    let w2 := rdU32 mdl (pos + 8)
    pos := pos + 16
    if kind == 0 || kind == 1 then
      consts := consts.push (symId, kind, w2)
    else if kind == 2 then
      let ar := (w2 &&& 0xFFFF).toNat
      let nRows := (w2 >>> 16).toNat
      pos := pos + (((nRows * (ar + 1) * 4) + 7) / 8) * 8
    else failure
  some (cls, consts)

private def runCmdIO (cmd : String) (args : Array String) : Lean.MetaM String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throwError "{cmd} {args} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
  return out.stdout

private def cCommonHelpers : String :=
  "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n" ++
  "#include \"tqbe_rt.h\"\n" ++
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
  "((uint32_t)p[o+3]<<24);\n}\n"

private def propBvDriverC : String :=
  cCommonHelpers ++
  "extern uint64_t sundance_prop_solve_smt2(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_bv_solve_smt2(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_frontend_query_bytes(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "extern uint64_t sundance_bv_can_route_prob(uint64_t,uint64_t,uint64_t,uint64_t);\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 7) return 1;\n" ++
  "  size_t ilen = 0; uint8_t *ib = rd_bin(argv[2], &ilen);\n" ++
  "  uint64_t qenc = strtoull(argv[3], NULL, 10);\n" ++
  "  uint64_t fuel = strtoull(argv[4], NULL, 10);\n" ++
  "  size_t ocap = (size_t)strtoull(argv[5], NULL, 10);\n" ++
  "  size_t wcap = (size_t)strtoull(argv[6], NULL, 10);\n" ++
  "  uint8_t *ob = (uint8_t *)calloc(ocap, 1), *wb = (uint8_t *)calloc(wcap, 1);\n" ++
  "  uint64_t in_q = (uint64_t)ilen | (qenc << 32);\n" ++
  "  uint64_t out_f = (uint64_t)ocap | (fuel << 32);\n" ++
  "  uint64_t rc = 0;\n" ++
  "  if (strcmp(argv[1], \"prop\") == 0)\n" ++
  "    rc = sundance_prop_solve_smt2((uint64_t)(uintptr_t)ib, in_q, " ++
  "(uint64_t)(uintptr_t)ob, out_f, (uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  else if (strcmp(argv[1], \"bv\") == 0)\n" ++
  "    rc = sundance_bv_solve_smt2((uint64_t)(uintptr_t)ib, in_q, " ++
  "(uint64_t)(uintptr_t)ob, out_f, (uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  else if (strcmp(argv[1], \"fe\") == 0) {\n" ++
  "    uint64_t fq = (uint64_t)ilen | ((qenc == 0 ? 0xFFFFFFFFULL : (qenc - 1ULL)) << 32);\n" ++
  "    rc = sundance_frontend_query_bytes((uint64_t)(uintptr_t)ib, fq, " ++
  "(uint64_t)(uintptr_t)ob, (uint64_t)ocap, (uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "    if (rc == 1 && argc >= 8) wr_bin(argv[7], ob, ocap);\n" ++
  "  } else if (strcmp(argv[1], \"bv_route\") == 0) {\n" ++
  "    rc = sundance_bv_can_route_prob((uint64_t)(uintptr_t)ib, (uint64_t)ilen, " ++
  "(uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  }\n" ++
  "  if ((rc == 10 || rc == 20) && argc >= 8) {\n" ++
  "    size_t tot = (size_t)rd32(ob, 16) + (size_t)rd32(ob, 20);\n" ++
  "    if (tot <= ocap) wr_bin(argv[7], ob, tot);\n" ++
  "  }\n" ++
  "  printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(ib); free(ob); free(wb); return 0;\n}\n"

private def liraDriverC : String :=
  cCommonHelpers ++
  "extern uint64_t sundance_lira_solve_cpcp(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 7) return 1;\n" ++
  "  size_t ilen = 0; uint8_t *ib = rd_bin(argv[1], &ilen);\n" ++
  "  uint64_t qenc = strtoull(argv[2], NULL, 10);\n" ++
  "  size_t ocap = (size_t)strtoull(argv[3], NULL, 10);\n" ++
  "  size_t wcap = (size_t)strtoull(argv[4], NULL, 10);\n" ++
  "  uint8_t *ob = (uint8_t *)calloc(ocap, 1), *wb = (uint8_t *)calloc(wcap, 1);\n" ++
  "  uint64_t rc = sundance_lira_solve_cpcp((uint64_t)(uintptr_t)ib, " ++
  "(uint64_t)ilen | (qenc << 32), (uint64_t)(uintptr_t)ob, (uint64_t)ocap, " ++
  "(uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  if (rc == 10 || rc == 20) {\n" ++
  "    size_t tot = (size_t)rd32(ob, 16) + (size_t)rd32(ob, 20);\n" ++
  "    if (tot <= ocap) wr_bin(argv[6], ob, tot);\n" ++
  "  }\n" ++
  "  printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(ib); free(ob); free(wb); return 0;\n}\n"

private def cdcltDriverC : String :=
  cCommonHelpers ++
  "extern uint64_t sundance_cdclt_solve_fe_bytes(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 6) return 1;\n" ++
  "  size_t flen = 0; uint8_t *fb = rd_bin(argv[1], &flen);\n" ++
  "  size_t ocap = (size_t)strtoull(argv[2], NULL, 10);\n" ++
  "  size_t wcap = (size_t)strtoull(argv[3], NULL, 10);\n" ++
  "  uint8_t *ob = (uint8_t *)calloc(ocap, 1), *wb = (uint8_t *)calloc(wcap, 1);\n" ++
  "  uint64_t rc = sundance_cdclt_solve_fe_bytes((uint64_t)(uintptr_t)fb, (uint64_t)flen, " ++
  "(uint64_t)(uintptr_t)ob, (uint64_t)ocap, (uint64_t)(uintptr_t)wb, (uint64_t)wcap);\n" ++
  "  if (rc == 10 || rc == 20) {\n" ++
  "    size_t tot = (size_t)rd32(ob, 16) + (size_t)rd32(ob, 20);\n" ++
  "    if (tot <= ocap) wr_bin(argv[5], ob, tot);\n" ++
  "  }\n" ++
  "  printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(fb); free(ob); free(wb); return 0;\n}\n"

private def chkDriverC : String :=
  cCommonHelpers ++
  "extern uint64_t cpc_check_sundance_core_bytes(uint64_t,uint64_t,uint64_t,uint64_t," ++
  "uint64_t,uint64_t);\n" ++
  "int main(int argc, char **argv) {\n" ++
  "  if (argc < 4) return 1;\n" ++
  "  size_t plen = 0, clen = 0;\n" ++
  "  uint8_t *pb = rd_bin(argv[1], &plen), *cb = rd_bin(argv[2], &clen);\n" ++
  "  size_t wlen = (size_t)strtoull(argv[3], NULL, 10);\n" ++
  "  uint8_t *wb = (uint8_t *)calloc(wlen, 1);\n" ++
  "  uint64_t rc = cpc_check_sundance_core_bytes((uint64_t)(uintptr_t)pb, (uint64_t)plen, " ++
  "(uint64_t)(uintptr_t)cb, (uint64_t)clen, (uint64_t)(uintptr_t)wb, (uint64_t)wlen);\n" ++
  "  printf(\"RC=%llu\\n\", (unsigned long long)rc);\n" ++
  "  free(pb); free(cb); free(wb); return 0;\n}\n"

private def compilePrintCBin (dir : System.FilePath) (stem : String)
    (mod : LeanQbe.T.Module) (driverSrc : String) : Lean.MetaM System.FilePath := do
  let cSrc ← match PrintC.ppTModule mod with
    | .ok s => pure s
    | .error e => throwError "PrintC.ppTModule {stem} failed: {e}"
  let cFile := dir / s!"{stem}_gen.c"
  let dFile := dir / s!"{stem}_drv.c"
  let bin   := dir / s!"{stem}_asan"
  IO.FS.writeFile cFile cSrc
  IO.FS.writeFile dFile driverSrc
  let _ ← runCmdIO "/usr/bin/gcc"
    #[ "-std=c99", "-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"
     , "-I", "LeanQbe/T/Runtime", cFile.toString, dFile.toString, "-lm", "-o", bin.toString ]
  return bin

/-! ## 3. End-to-End Multi-Theory `CPCP -> subLrat` & SAT Model Closure Execution -/

run_meta do
  match FastInterp.compile cdclTFullModule with
  | .error e => throwError "FastInterp.compile cdclTFullModule failed: {reprStr e}"
  | .ok _ => pure ()
  match FastInterp.compile sundanceLiraFullMod with
  | .error e => throwError "FastInterp.compile sundanceLiraFullMod failed: {reprStr e}"
  | .ok _ => pure ()
  match hc : FastInterp.compile checkCoreExtMod with
  | .error e => throwError "FastInterp.compile checkCoreExtMod failed: {reprStr e}"
  | .ok _ =>
  let chkCompiled := checkCoreVerified6Meta hc
  let chkPack := chkCompiled.pack64

  let propBvFlat := FlatModule.ofModule (linkSundancePropBvBackend bvpoly_fns)
  let liraFlat   := FlatModule.ofModule sundanceLiraFullMod
  let cdcltFlat  := FlatModule.ofModule cdclTFullModule
  let solveAbi (outCap workCap : Nat) : NativeAbi :=
    NativeAbi.ofArgs
      #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
      #[outCap, workCap]

  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_road5_closure_{stamp}"
  IO.FS.createDirAll dir
  try
    let propBvBin ← compilePrintCBin dir "prop_bv" (linkSundancePropBvBackend bvpoly_fns)
      propBvDriverC
    let liraBin   ← compilePrintCBin dir "lira" sundanceLiraFullMod liraDriverC
    let cdcltBin  ← compilePrintCBin dir "cdclt" cdclTFullModule cdcltDriverC
    let chkBin    ← compilePrintCBin dir "chk" checkCoreExtMod chkDriverC

    -- Verify `(probBA, certBA)` across ALL THREE checker lanes (`InterpVM`, `FastInterp`, `PrintC`)
    let checkAll3Lanes (label : String) (probBA certBA : ByteArray)
        (wantRc : UInt64 := 1) (workLen : Nat := 262144) : Lean.MetaM Unit := do
      let rcVm ← match checkCoreInterpCallBA workLen probBA certBA with
        | .ok r _ => pure r
        | _ => throwError "{label}: checkCoreInterpCallBA failed"
      let rcFi ←
        if hPre : probBA.data.toList.length < 2 ^ 60 ∧
            certBA.data.toList.length < 2 ^ 60 ∧ workLen < 2 ^ 60 then
          if hFit : probBA.size + certBA.size + workLen < USize.size then
            pure (runFastInterpPackedRc chkCompiled chkPack probBA certBA workLen hPre hFit)
          else throwError "{label}: USize overflow"
        else throwError "{label}: CheckCoreFiPre failed"
      let pf := dir / s!"{label}_chk.prob"
      let cf := dir / s!"{label}_chk.cert"
      IO.FS.writeBinFile pf probBA
      IO.FS.writeBinFile cf certBA
      let cOut ← runCmdIO chkBin.toString #[pf.toString, cf.toString, toString workLen]
      unless rcVm == wantRc && rcFi == wantRc && cOut.trimAscii.toString == s!"RC={wantRc}" do
        throwError
          s!"{label}: 3-lane mismatch! vm={rcVm}, fi={rcFi}, c={cOut.trimAscii} (want {wantRc})"

    let verifyUnsatScpr (label : String) (scprBA : ByteArray)
        (wantFinalOpc : UInt32 := 0x0083) (mustContainOpcs : Array UInt32 := #[]) :
        Lean.MetaM ScprBundle := do
      let b ← match parseScpr scprBA with
        | some x => pure x
        | none => throwError "{label}: invalid SCPR bundle (size={scprBA.size})"
      unless b.verdict == 20 do
        throwError "{label}: expected UNSAT verdict 20, got {b.verdict}"
      let steps ← match extractCertSteps b.payBA with
        | some s => pure s
        | none => throwError "{label}: failed to parse CPCP steps"
      unless steps.size >= 2 && (steps.back!).1 == wantFinalOpc do
        throwError "{label}: expected final StepOp {wantFinalOpc}, got steps={repr steps}"
      for req in mustContainOpcs do
        unless steps.any (fun (op, _) => op == req) do
          throwError "{label}: missing required theory StepOp {req} in {repr steps}"
      checkAll3Lanes label b.probBA b.payBA 1
      return b

    -- =========================================================================
    -- SUITE 1: `Prop` (`KissatBridge.sundance_prop_solve_smt2`)
    -- =========================================================================
    let propAllGatesSmt2 :=
      "(set-logic QF_UF)\n" ++
      "(declare-const p Bool)\n(declare-const q Bool)\n(declare-const r Bool)\n" ++
      "(assert (let ((a (not (not p))) (b (ite p q r))) " ++
      "(and a (=> p (xor q q)) (or (not a) (= b (not b))))))\n" ++
      "(check-sat)\n"
    let propIn := dir / "prop_gates.smt2"
    let propOut := dir / "prop_gates.scpr"
    IO.FS.writeFile propIn propAllGatesSmt2
    let propRc ← runCmdIO propBvBin.toString
      #["prop", propIn.toString, "0", "0", "65536", "1048576", propOut.toString]
    unless propRc.trimAscii.toString == "RC=20" do
      throwError "prop_gates: expected RC=20, got {propRc}"
    let propScprBA ← IO.FS.readBinFile propOut
    let propB ← verifyUnsatScpr "prop_gates" propScprBA 0x0083 #[0x0001, 0x0040]

    -- Byte-exact InterpVM vs PrintC-ASan parity on Prop CPCP->subLrat!
    match interpFlatProbeBA propBvFlat "sundance_prop_solve_smt2" (solveAbi 65536 1048576)
        #[propAllGatesSmt2.toUTF8] #[(0, 0, propScprBA.size)] 30000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == propScprBA do
        throwError "prop_gates: InterpVM vs PrintC-ASan SCPR byte parity mismatch!"
    | _ => throwError "prop_gates: InterpVM failed"

    -- PHP(3,2) pigeonhole UNSAT + configurable `solve_fuel` guard (`fuel=1` -> `0`)
    let php32Smt2 :=
      "(declare-const p11 Bool) (declare-const p12 Bool)\n" ++
      "(declare-const p21 Bool) (declare-const p22 Bool)\n" ++
      "(declare-const p31 Bool) (declare-const p32 Bool)\n" ++
      "(assert (and (or p11 p12) (or p21 p22) (or p31 p32)))\n" ++
      "(assert (and (not (and p11 p21)) (not (and p11 p31)) (not (and p21 p31))))\n" ++
      "(assert (and (not (and p12 p22)) (not (and p12 p32)) (not (and p22 p32))))\n" ++
      "(check-sat)\n"
    let phpIn := dir / "php32.smt2"
    let phpOut := dir / "php32.scpr"
    IO.FS.writeFile phpIn php32Smt2
    let phpLowFuel ← runCmdIO propBvBin.toString
      #["prop", phpIn.toString, "0", "1", "65536", "1048576", phpOut.toString]
    unless phpLowFuel.trimAscii.toString == "RC=0" do
      throwError "php32 fuel=1: expected RC=0 budget exhaustion, got {phpLowFuel}"
    let phpOk ← runCmdIO propBvBin.toString
      #["prop", phpIn.toString, "0", "50000", "65536", "1048576", phpOut.toString]
    unless phpOk.trimAscii.toString == "RC=20" do
      throwError "php32 fuel=50000: expected RC=20, got {phpOk}"
    let _ ← verifyUnsatScpr "prop_php32" (← IO.FS.readBinFile phpOut) 0x0083

    -- Prop SAT -> `"SATM"` model validation + InterpVM parity
    let propSatSmt2 :=
      "(declare-const p Bool) (declare-const q Bool)\n" ++
      "(declare-const r Bool) (declare-const s Bool)\n" ++
      "(assert (and (or p q) (=> p r) (xor q s) (not (and r s))))\n(check-sat)\n"
    let psIn := dir / "prop_sat.smt2"
    let psOut := dir / "prop_sat.scpr"
    IO.FS.writeFile psIn propSatSmt2
    let psRc ← runCmdIO propBvBin.toString
      #["prop", psIn.toString, "0", "0", "65536", "1048576", psOut.toString]
    unless psRc.trimAscii.toString == "RC=10" do throwError "prop_sat: got {psRc}"
    let psScprBA ← IO.FS.readBinFile psOut
    let psB ← match parseScpr psScprBA with
      | some x => pure x
      | none => throwError "prop_sat: invalid SCPR"
    match decodeSatm psB.payBA with
    | some vals =>
      unless vals.size >= 4 do throwError "prop_sat: SATM too few symbols ({vals.size})"
      let vp := vals[0]!; let vq := vals[1]!; let vr := vals[2]!; let vs := vals[3]!
      unless (vp || vq) && (!vp || vr) && (vq != vs) && !(vr && vs) do
        throwError "prop_sat: SATM model falsifies formula: {repr vals}"
    | none => throwError "prop_sat: failed to decode SATM"

    -- =========================================================================
    -- SUITE 2: Modular `QF_BV` (`subBvp` `0x0085` + `BVMD` + `int2bv` Guard)
    -- =========================================================================
    let bvIdealSmt2 :=
      "(set-logic QF_BV)\n" ++
      "(declare-const x (_ BitVec 64)) (declare-const y (_ BitVec 64)) " ++
      "(declare-const z (_ BitVec 64))\n" ++
      "(assert (= (bvmul x x) y))\n(assert (= (bvmul y y) z))\n" ++
      "(assert (not (= (bvmul (bvmul x x) (bvmul x x)) z)))\n(check-sat)\n"
    let bvwIn := dir / "bv_ideal.smt2"
    let bvwOut := dir / "bv_ideal.scpr"
    IO.FS.writeFile bvwIn bvIdealSmt2
    let bvwRc ← runCmdIO propBvBin.toString
      #["bv", bvwIn.toString, "0", "0", "65536", "1048576", bvwOut.toString]
    unless bvwRc.trimAscii.toString == "RC=20" do throwError "bv_ideal: got {bvwRc}"
    let bvwScprBA ← IO.FS.readBinFile bvwOut
    let _ ← verifyUnsatScpr "bv_ideal_subbvp" bvwScprBA 0x0085 #[0x0001, 0x0085]
    match interpFlatProbeBA propBvFlat "sundance_bv_solve_smt2" (solveAbi 65536 1048576)
        #[bvIdealSmt2.toUTF8] #[(0, 0, bvwScprBA.size)] 30000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == bvwScprBA do
        throwError "bv_ideal: InterpVM vs PrintC-ASan SCPR byte parity mismatch!"
    | _ => throwError "bv_ideal: InterpVM failed"

    let bvNilpSmt2 :=
      "(set-logic QF_BV)\n(declare-const x (_ BitVec 16)) (declare-const y (_ BitVec 16))\n" ++
      "(assert (and (= (bvmul #x0002 x) #x0001) (= (bvmul #x0004 y) #x0000)))\n(check-sat)\n"
    let bvnIn := dir / "bv_nilp.smt2"
    let bvnOut := dir / "bv_nilp.scpr"
    IO.FS.writeFile bvnIn bvNilpSmt2
    let bvnRc ← runCmdIO propBvBin.toString
      #["bv", bvnIn.toString, "0", "0", "65536", "1048576", bvnOut.toString]
    unless bvnRc.trimAscii.toString == "RC=20" do throwError "bv_nilp: got {bvnRc}"
    let _ ← verifyUnsatScpr "bv_nilp_subbvp" (← IO.FS.readBinFile bvnOut) 0x0085 #[0x0040, 0x0085]

    let bvSatSmt2 :=
      "(set-logic QF_BV)\n(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))\n" ++
      "(assert (and (bvugt x #x03) (bvugt y #x03) (= (bvmul x y) #x23)))\n(check-sat)\n"
    let bvsIn := dir / "bv_sat.smt2"
    let bvsOut := dir / "bv_sat.scpr"
    IO.FS.writeFile bvsIn bvSatSmt2
    let bvsRc ← runCmdIO propBvBin.toString
      #["bv", bvsIn.toString, "0", "0", "65536", "1048576", bvsOut.toString]
    unless bvsRc.trimAscii.toString == "RC=10" do throwError "bv_sat: got {bvsRc}"
    let bvsB ← match parseScpr (← IO.FS.readBinFile bvsOut) with
      | some x => pure x
      | none => throwError "bv_sat: invalid SCPR"
    match decodeBvmd bvsB.payBA with
    | some entries =>
      unless entries.size == 2 do throwError "bv_sat: expected 2 BVMD entries"
      let vx := entries[0]!.2.2; let vy := entries[1]!.2.2
      unless vx > 3 && vy > 3 && ((vx * vy) % 256) == 0x23 do
        throwError "bv_sat: invalid BVMD model x={vx} y={vy}"
    | none => throwError "bv_sat: failed to decode BVMD"

    -- `int2bv` mixed `QF_BVLIA` fail-closed routing guard (`sundance_bv_can_route_prob`)
    let pureBvProbF := dir / "pure_bv.prob"
    IO.FS.writeBinFile pureBvProbF bvsB.probBA
    let rPure ← runCmdIO propBvBin.toString
      #["bv_route", pureBvProbF.toString, "0", "0", "64", "16384"]
    unless rPure.trimAscii.toString == "RC=1" do
      throwError "bv_route pure: expected RC=1, got {rPure}"
    -- Synthesize minimal mixed QF_BVLIA PROB with free Int sym `k` + `((_ int2bv 8) k)`
    let mixedBvLiaSmt2 :=
      "(set-logic ALL)\n(declare-const k Int)\n" ++
      "(assert (= ((_ int2bv 8) k) #x05))\n(check-sat)\n"
    let mixIn := dir / "mix_bvlia.smt2"
    let mixFe := dir / "mix_bvlia.fe"
    IO.FS.writeFile mixIn mixedBvLiaSmt2
    let mixFeRc ← runCmdIO propBvBin.toString
      #["fe", mixIn.toString, "0", "0", "65536", "1048576", mixFe.toString]
    unless mixFeRc.trimAscii.toString == "RC=1" do throwError "mix_bvlia fe failed"
    let mixFeBA ← IO.FS.readBinFile mixFe
    let mpOff := (rdU32 mixFeBA 48).toNat; let mpLen := (rdU32 mixFeBA 52).toNat
    let mixProbF := dir / "mix_bvlia.prob"
    IO.FS.writeBinFile mixProbF (mixFeBA.extract mpOff (mpOff + mpLen))
    let rMix ← runCmdIO propBvBin.toString
      #["bv_route", mixProbF.toString, "0", "0", "64", "16384"]
    unless rMix.trimAscii.toString == "RC=0" do
      throwError "bv_route mixed QF_BVLIA: expected fail-closed RC=0, got {rMix}"

    -- =========================================================================
    -- SUITE 3: `QF_LRA`, `QF_RDL`, `QF_LIA`, `QF_LIRA` (`sundance_lira_solve_cpcp`)
    -- =========================================================================
    let runLiraCase (name : String) (smt2 : String) (qEnc : Nat := 0) :
        Lean.MetaM (UInt64 × ByteArray) := do
      let fIn := dir / s!"{name}.smt2"
      let fOut := dir / s!"{name}.scpr"
      IO.FS.writeFile fIn smt2
      let rcS ← runCmdIO liraBin.toString
        #[fIn.toString, toString qEnc, "131072", "4194304", "0", fOut.toString]
      let rc : UInt64 :=
        if rcS.trimAscii.toString == "RC=20" then 20
        else if rcS.trimAscii.toString == "RC=10" then 10 else 0
      let ba ← if rc == 10 || rc == 20 then IO.FS.readBinFile fOut else pure ByteArray.empty
      return (rc, ba)

    -- 3a. Multi-branch QF_LRA Farkas (`>= 2` branch `subLfk` steps + `subLrat`)
    let lraMultiSmt2 :=
      "(set-logic QF_LRA)\n(declare-const x Real) (declare-const y Real)\n" ++
      "(assert (or (and (>= (* 2.0 x) 3.0) (<= x 1.0)) " ++
      "(and (>= y 4.0) (<= (+ x y) 3.0) (>= x 0.0))))\n(check-sat)\n"
    let (lraRc, lraBA) ← runLiraCase "lra_multibranch" lraMultiSmt2
    unless lraRc == 20 do throwError "lra_multibranch: got rc={lraRc}"
    let lraB ← verifyUnsatScpr "lra_multibranch" lraBA 0x0083 #[0x0084]
    let lraSteps := (extractCertSteps lraB.payBA).getD #[]
    let nLfkSteps := (lraSteps.filter (fun (op, _) => op == 0x0084)).size
    unless nLfkSteps >= 2 do
      throwError "lra_multibranch: expected >= 2 branch subLfk steps, got {nLfkSteps}"
    match interpFlatProbeBA liraFlat "sundance_lira_solve_cpcp" (solveAbi 131072 4194304)
        #[lraMultiSmt2.toUTF8] #[(0, 0, lraBA.size)] 30000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == lraBA do
        throwError "lra_multibranch: InterpVM vs PrintC-ASan SCPR byte parity mismatch!"
    | _ => throwError "lra_multibranch: InterpVM failed"

    -- 3b. Difference-logic `ORD1` (`subLfk` `flags = 1`) + `subLrat`
    let rdlOrdSmt2 :=
      "(set-logic QF_RDL)\n(declare-const x Real) (declare-const y Real) " ++
      "(declare-const z Real)\n" ++
      "(assert (<= (- x y) (- 1.0)))\n(assert (<= (- y z) (- 1.0)))\n" ++
      "(assert (<= (- z x) 1.0))\n(check-sat)\n"
    let (ordRc, ordBA) ← runLiraCase "rdl_ord1" rdlOrdSmt2
    unless ordRc == 20 do throwError "rdl_ord1: got rc={ordRc}"
    let ordB ← verifyUnsatScpr "rdl_ord1" ordBA 0x0083 #[0x0084]
    let ordSteps := (extractCertSteps ordB.payBA).getD #[]
    unless ordSteps.any (fun (op, fl) => op == 0x0084 && fl == 1) do
      throwError "rdl_ord1: expected ORD1 (subLfk flags=1) step in {repr ordSteps}"

    -- 3c. Multi-branch QF_LIA pruned Branch-and-Bound (`subLia` `0x0087`) + `subLrat`
    let liaMultiSmt2 :=
      "(set-logic QF_LIA)\n(declare-const x Int) (declare-const y Int)\n" ++
      "(assert (or (= (* 2 x) 1) (and (>= (* 2 y) 3) (<= (* 2 y) 3))))\n(check-sat)\n"
    let (liaRc, liaBA) ← runLiraCase "lia_multibranch_bb" liaMultiSmt2
    unless liaRc == 20 do throwError "lia_multibranch_bb: got rc={liaRc}"
    let liaB ← verifyUnsatScpr "lia_multibranch_bb" liaBA 0x0083 #[0x0087]
    let liaSteps := (extractCertSteps liaB.payBA).getD #[]
    unless (liaSteps.filter (fun (op, _) => op == 0x0087)).size >= 2 do
      throwError "lia_multibranch_bb: expected >= 2 branch subLia B&B steps in {repr liaSteps}"
    match interpFlatProbeBA liraFlat "sundance_lira_solve_cpcp" (solveAbi 131072 4194304)
        #[liaMultiSmt2.toUTF8] #[(0, 0, liaBA.size)] 40000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == liaBA do
        throwError "lia_multibranch_bb: InterpVM vs PrintC-ASan SCPR byte parity mismatch!"
    | _ => throwError "lia_multibranch_bb: InterpVM failed"

    -- 3d. Mixed QF_LIRA combining `subLia` (`0x0087` Int B&B) + `subLfk` (`0x0084` Real Farkas)
    let liraMixedSmt2 :=
      "(set-logic QF_LIRA)\n(declare-const x Int) (declare-const r Real)\n" ++
      "(assert (or (= (* 2 x) 1) (and (>= (* 2.0 r) 3.0) (<= r 1.0))))\n(check-sat)\n"
    let (mixLiraRc, mixLiraBA) ← runLiraCase "lira_mixed_unsat" liraMixedSmt2
    unless mixLiraRc == 20 do throwError "lira_mixed_unsat: got rc={mixLiraRc}"
    let _ ← verifyUnsatScpr "lira_mixed_unsat" mixLiraBA 0x0083 #[0x0087, 0x0084]

    -- 3e. Mixed QF_LIRA SAT -> `"LRMD"` exact rational/integer/Bool model validation
    let liraSatSmt2 :=
      "(set-logic QF_LIRA)\n(declare-const b Bool) (declare-const x Int) " ++
      "(declare-const r Real)\n" ++
      "(assert (and b (= (* 2 x) 6) (not (= x 0)) (= (* 2.0 r) 3.0)))\n(check-sat)\n"
    let (lsRc, lsBA) ← runLiraCase "lira_sat_lrmd" liraSatSmt2
    unless lsRc == 10 do throwError "lira_sat_lrmd: got rc={lsRc}"
    let lsB ← match parseScpr lsBA with
      | some x => pure x
      | none => throwError "lira_sat_lrmd: invalid SCPR"
    match decodeLrmd lsB.payBA with
    | some ents =>
      unless ents.size == 3 do throwError "lira_sat_lrmd: expected 3 LRMD entries"
      let (_, sk0, n0, d0) := ents[0]!
      let (_, sk1, n1, d1) := ents[1]!
      let (_, sk2, n2, d2) := ents[2]!
      unless sk0 == 0 && n0 == 1 && d0 == 1 &&
             sk1 == 1 && n1 == 3 && d1 == 1 &&
             sk2 == 2 && n2 == 3 && d2 == 2 do
        throwError "lira_sat_lrmd: unexpected LRMD values: {repr ents}"
    | none => throwError "lira_sat_lrmd: failed to decode LRMD"

    -- =========================================================================
    -- SUITE 4: `QF_UF`, `QF_DT`, `Quant` + `:pattern` (`CdclT`)
    -- =========================================================================
    let runCdclTCase (name : String) (smt2 : String) (qEnc : Nat := 0) :
        Lean.MetaM (UInt64 × ByteArray × ByteArray) := do
      let fIn := dir / s!"{name}.smt2"
      let fFe := dir / s!"{name}.fe"
      let fOut := dir / s!"{name}.scpr"
      IO.FS.writeFile fIn smt2
      let feRc ← runCmdIO propBvBin.toString
        #["fe", fIn.toString, toString qEnc, "0", "131072", "1048576", fFe.toString]
      unless feRc.trimAscii.toString == "RC=1" do
        throwError "{name}: frontend failed ({feRc})"
      let feBA ← IO.FS.readBinFile fFe
      let rcS ← runCmdIO cdcltBin.toString
        #[fFe.toString, "262144", "4194304", "0", fOut.toString]
      let rc : UInt64 :=
        if rcS.trimAscii.toString == "RC=20" then 20
        else if rcS.trimAscii.toString == "RC=10" then 10 else 0
      let ba ← if rc == 10 || rc == 20 then IO.FS.readBinFile fOut else pure ByteArray.empty
      return (rc, ba, feBA)

    -- 4a. Multi-branch QF_UF + Bool predicate congruence (`subCc` + `CNF_EQV_*` + `subLrat`)
    let ufMultiSmt2 :=
      "(set-logic QF_UF)\n(declare-sort U 0)\n" ++
      "(declare-const a U) (declare-const b U) (declare-const c U)\n" ++
      "(declare-fun f (U) U) (declare-fun P (U) Bool)\n" ++
      "(assert (or (= a b) (= a c)))\n(assert (= (f b) (f c)))\n" ++
      "(assert (P (f a)))\n(assert (not (P (f b))))\n(check-sat)\n"
    let (ufRc, ufBA, ufFeBA) ← runCdclTCase "uf_multibranch_pred" ufMultiSmt2
    unless ufRc == 20 do throwError "uf_multibranch_pred: got rc={ufRc}"
    let _ ← verifyUnsatScpr "uf_multibranch_pred" ufBA 0x0083 #[0x0082]
    match interpFlatProbeBA cdcltFlat "sundance_cdclt_solve_fe_bytes" (solveAbi 262144 4194304)
        #[ufFeBA] #[(0, 0, ufBA.size)] 30000000 with
    | .ok rcVm #[vmOut] =>
      unless rcVm == 20 && vmOut == ufBA do
        throwError "uf_multibranch_pred: InterpVM vs PrintC-ASan SCPR byte parity mismatch!"
    | _ => throwError "uf_multibranch_pred: InterpVM failed"

    -- 4b. QF_UF SAT -> `"UFMD"` model validation
    let ufSatSmt2 :=
      "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
      "(declare-fun f (U) U) (declare-fun P (U) Bool)\n" ++
      "(assert (distinct a b))\n(assert (= (f a) b))\n" ++
      "(assert (and (P a) (not (P b))))\n(check-sat)\n"
    let (ufsRc, ufsBA, _) ← runCdclTCase "uf_sat_ufmd" ufSatSmt2
    unless ufsRc == 10 do throwError "uf_sat_ufmd: got rc={ufsRc}"
    let ufsB ← match parseScpr ufsBA with
      | some x => pure x
      | none => throwError "uf_sat_ufmd: invalid SCPR"
    match decodeUfmd ufsB.payBA with
    | some (consts, funs) =>
      unless consts.size == 2 && funs.size == 2 do
        throwError "uf_sat_ufmd: unexpected UFMD counts ({consts.size}, {funs.size})"
      let repA := consts[0]!.2.2; let repB := consts[1]!.2.2
      unless repA != repB do throwError "uf_sat_ufmd: rep(a) == rep(b) == {repA}"
      let fRows := funs[0]!.2; let pRows := funs[1]!.2
      unless fRows.any (fun r => r == #[repA, repB]) &&
             pRows.any (fun r => r == #[repA, 1]) &&
             pRows.any (fun r => r == #[repB, 0]) do
        throwError "uf_sat_ufmd: UFMD function tables violate assertions: {repr funs}"
    | none => throwError "uf_sat_ufmd: failed to decode UFMD"

    -- 4c. QF_DT multi-branch `dtClash` (`0x00D2`) + `dtInjective` (`0x00D1`) +
    --     `dtCollapseSel` (`0x00D3`) + `subCc` (`0x0082`) -> `subLrat` (`0x0083`)
    let dtCoreSmt2 :=
      "(set-logic QF_DT)\n(declare-sort U 0)\n" ++
      "(declare-datatypes ((Lst 0)) (((nil) (cons (hd U) (tl Lst)))))\n" ++
      "(declare-const a U) (declare-const b U) (declare-const l1 Lst) (declare-const l2 Lst)\n" ++
      "(assert (or (= (cons a nil) nil) (and (= (cons a l1) (cons b l2)) (not (= a b))) " ++
      "(not (= (hd (cons a nil)) a))))\n(check-sat)\n"
    let (dtcRc, dtcBA, _) ← runCdclTCase "dt_clash_inj_sel" dtCoreSmt2
    unless dtcRc == 20 do throwError "dt_clash_inj_sel: got rc={dtcRc}"
    let _ ← verifyUnsatScpr "dt_clash_inj_sel" dtcBA 0x0083 #[0x00D2, 0x00D1, 0x00D3]

    -- 4d. QF_DT `dtSplit` (`0x00D0`) & `dtCollapseTest` (`0x00D4`) -> `subLrat`
    let dtSplitTestSmt2 :=
      "(set-logic QF_DT)\n(declare-datatypes ((Bit 0)) (((b0) (b1))))\n" ++
      "(declare-const x Bit)\n" ++
      "(assert (or ((_ is b0) b1) (and (not ((_ is b0) x)) (not ((_ is b1) x)))))\n" ++
      "(check-sat)\n"
    let (dtsRc, dtsBA, _) ← runCdclTCase "dt_split_collapse_test" dtSplitTestSmt2
    unless dtsRc == 20 do throwError "dt_split_collapse_test: got rc={dtsRc}"
    let _ ← verifyUnsatScpr "dt_split_collapse_test" dtsBA 0x0083 #[0x00D0, 0x00D4]

    -- 4e. QF_DT 2-hop occurs-check `dtCycle` (`0x00D6`) + `subCc` -> `subLrat`
    let dtCycleSmt2 :=
      "(set-logic QF_DT)\n(declare-sort U 0)\n" ++
      "(declare-datatypes ((Lst 0)) (((nil) (cons (hd U) (tl Lst)))))\n" ++
      "(declare-const a U) (declare-const b U) (declare-const x Lst) (declare-const y Lst)\n" ++
      "(assert (= x (cons a y)))\n(assert (= y (cons b x)))\n(check-sat)\n"
    let (dtcyRc, dtcyBA, _) ← runCdclTCase "dt_cycle_2hop" dtCycleSmt2
    unless dtcyRc == 20 do throwError "dt_cycle_2hop: got rc={dtcyRc}"
    let _ ← verifyUnsatScpr "dt_cycle_2hop" dtcyBA 0x0083 #[0x00D6, 0x0082]

    -- 4f. QF_DT SAT -> `"DTMD"` model validation
    let dtSatSmt2 :=
      "(set-logic QF_DT)\n(declare-sort U 0)\n" ++
      "(declare-datatypes ((Lst 0)) (((nil) (cons (hd U) (tl Lst)))))\n" ++
      "(declare-const a U) (declare-const x Lst)\n" ++
      "(assert (and (= x (cons a nil)) (not (= x nil))))\n(check-sat)\n"
    let (dtsatRc, dtsatBA, _) ← runCdclTCase "dt_sat_dtmd" dtSatSmt2
    unless dtsatRc == 10 do throwError "dt_sat_dtmd: got rc={dtsatRc}"
    let dtsatB ← match parseScpr dtsatBA with
      | some x => pure x
      | none => throwError "dt_sat_dtmd: invalid SCPR"
    match decodeDtmd dtsatB.payBA with
    | some (cls, consts) =>
      unless cls.size >= 2 && consts.size == 2 do
        throwError "dt_sat_dtmd: unexpected DTMD shape ({cls.size}, {consts.size})"
      let repX := consts[1]!.2.2
      unless cls.any (fun (e, csym, args) => e == repX && csym != 0xFFFFFFFF && args.size == 2) do
        throwError "dt_sat_dtmd: x rep {repX} missing cons(a, nil) in {repr cls}"
    | none => throwError "dt_sat_dtmd: failed to decode DTMD"

    -- 4f2. QF_DT finite-enum pigeonhole (Bouvier `vlsat3` regression: never false SAT)
    let dtEnumPigeonSmt2 :=
      "(set-logic QF_DT)\n(declare-datatype Bit ((b0) (b1)))\n" ++
      "(declare-const x Bit) (declare-const y Bit) (declare-const z Bit)\n" ++
      "(assert (distinct x y)) (assert (distinct y z)) (assert (distinct x z))\n(check-sat)\n"
    let (depRc, _, _) ← runCdclTCase "dt_enum_pigeon_no_false_sat" dtEnumPigeonSmt2
    unless depRc != 10 do
      throwError "dt_enum_pigeon_no_false_sat: false SAT (rc=10) on unsat finite enum DT!"

    -- 4f3. QF_DT finite-enum SAT without explicit testers -> valid `DTMD` with concrete ctors
    let dtEnumSatSmt2 :=
      "(set-logic QF_DT)\n(declare-datatype Bit ((b0) (b1)))\n" ++
      "(declare-const x Bit) (declare-const y Bit)\n(assert (distinct x y))\n(check-sat)\n"
    let (desRc, desBA, _) ← runCdclTCase "dt_enum_sat_dtmd" dtEnumSatSmt2
    unless desRc == 10 do throwError "dt_enum_sat_dtmd: got rc={desRc}"
    let desB ← match parseScpr desBA with
      | some x => pure x
      | none => throwError "dt_enum_sat_dtmd: invalid SCPR"
    match decodeDtmd desB.payBA with
    | some (cls, consts) =>
      unless consts.size == 2 do
        throwError "dt_enum_sat_dtmd: expected 2 consts, got {consts.size}"
      let repX := consts[0]!.2.2; let repY := consts[1]!.2.2
      unless repX != repY do throwError "dt_enum_sat_dtmd: rep(x) == rep(y)"
      let cx := cls.find? (fun (e, _, _) => e == repX)
      let cy := cls.find? (fun (e, _, _) => e == repY)
      match cx, cy with
      | some (_, sx, _), some (_, sy, _) =>
        unless sx != 0xFFFFFFFF && sy != 0xFFFFFFFF && sx != sy do
          throwError "dt_enum_sat_dtmd: invalid ctor assignment ({sx}, {sy})"
      | _, _ => throwError "dt_enum_sat_dtmd: missing e-class for x or y"
    | none => throwError "dt_enum_sat_dtmd: failed to decode DTMD"

    -- 4f4. QF_DT recursive DT SAT without explicit ctors -> terminates with valid `DTMD`
    let dtRecSatSmt2 :=
      "(set-logic QF_DT)\n(declare-sort U 0)\n" ++
      "(declare-datatypes ((Lst 0)) (((nil) (cons (hd U) (tl Lst)))))\n" ++
      "(declare-const x Lst) (declare-const y Lst)\n(assert (distinct x y))\n(check-sat)\n"
    let (drsRc, drsBA, _) ← runCdclTCase "dt_rec_sat_dtmd" dtRecSatSmt2
    unless drsRc == 10 do throwError "dt_rec_sat_dtmd: got rc={drsRc}"
    unless ((parseScpr drsBA).bind (fun b => decodeDtmd b.payBA)).isSome do
      throwError "dt_rec_sat_dtmd: missing DTMD"

    -- 4g. Quantified UF with explicit 2-pattern `:pattern` trigger -> `instantiate` (`0x00C0`)
    let quantPatSmt2 :=
      "(set-logic UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
      "(declare-fun R (U U) Bool) (declare-fun S (U) Bool) (declare-fun Q (U U) Bool)\n" ++
      "(assert (forall ((x U) (y U)) (! (=> (and (R x y) (S y)) (Q x y)) " ++
      ":pattern ((R x y) (S y)))))\n" ++
      "(assert (R a b))\n(assert (S b))\n(assert (not (Q a b)))\n(check-sat)\n"
    let (qpRc, qpBA, _) ← runCdclTCase "quant_explicit_pattern" quantPatSmt2
    unless qpRc == 20 do throwError "quant_explicit_pattern: got rc={qpRc}"
    let _ ← verifyUnsatScpr "quant_explicit_pattern" qpBA 0x0083 #[0x00C0]

    -- 4h. Negated existential with `:pattern` -> `skolemize` (`0x00C1`) + `subCc` -> `subLrat`
    let quantExSmt2 :=
      "(set-logic UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
      "(declare-fun f (U) U)\n" ++
      "(assert (not (exists ((x U)) (! (= (f x) b) :pattern ((f x))))))\n" ++
      "(assert (= (f a) b))\n(check-sat)\n"
    let (qeRc, qeBA, _) ← runCdclTCase "quant_neg_exists" quantExSmt2
    unless qeRc == 20 do throwError "quant_neg_exists: got rc={qeRc}"
    let _ ← verifyUnsatScpr "quant_neg_exists" qeBA 0x0083 #[0x00C1]

    -- =========================================================================
    -- SUITE 5: Incremental `push` / `pop` / `reset-assertions` Multi-`check-sat`
    -- =========================================================================
    -- 5a. Incremental Prop (`q=1` UNSAT -> verified cert; `q=2` after `pop` SAT -> SATM;
    --     `q=3` after `reset-assertions` UNSAT -> verified cert)
    let incPropSmt2 :=
      "(declare-const p Bool) (declare-const q Bool)\n" ++
      "(assert (or p q))\n(push 1)\n(assert (and (not p) (not q)))\n(check-sat)\n" ++
      "(pop 1)\n(assert (not p))\n(check-sat)\n" ++
      "(reset-assertions)\n(assert (and p (not p)))\n(check-sat)\n"
    let ipIn := dir / "inc_prop.smt2"
    let ipOut0 := dir / "inc_prop_q0.scpr"
    let ipOut1 := dir / "inc_prop_q1.scpr"
    let ipOut2 := dir / "inc_prop_q2.scpr"
    IO.FS.writeFile ipIn incPropSmt2
    let ipRc0 ← runCmdIO propBvBin.toString
      #["prop", ipIn.toString, "1", "0", "65536", "1048576", ipOut0.toString]
    let ipRc1 ← runCmdIO propBvBin.toString
      #["prop", ipIn.toString, "2", "0", "65536", "1048576", ipOut1.toString]
    let ipRc2 ← runCmdIO propBvBin.toString
      #["prop", ipIn.toString, "3", "0", "65536", "1048576", ipOut2.toString]
    unless ipRc0.trimAscii.toString == "RC=20" &&
           ipRc1.trimAscii.toString == "RC=10" &&
           ipRc2.trimAscii.toString == "RC=20" do
      throwError s!"inc_prop: got {ipRc0} / {ipRc1} / {ipRc2}"
    let _ ← verifyUnsatScpr "inc_prop_q0" (← IO.FS.readBinFile ipOut0) 0x0083
    let _ ← verifyUnsatScpr "inc_prop_q2" (← IO.FS.readBinFile ipOut2) 0x0083
    match (parseScpr (← IO.FS.readBinFile ipOut1)).bind (fun b => decodeSatm b.payBA) with
    | some vs => unless vs.size >= 2 && !vs[0]! && vs[1]! do throwError "inc_prop_q1 bad SATM"
    | none => throwError "inc_prop_q1 missing SATM"

    -- 5b. Incremental QF_LIRA (`q=1` UNSAT -> verified cert; `q=2` after `pop` SAT -> LRMD)
    let incLiraSmt2 :=
      "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (>= x 5))\n" ++
      "(push 1)\n(assert (<= x 3))\n(check-sat)\n" ++
      "(pop 1)\n(assert (<= x 5))\n(check-sat)\n"
    let (ilRc0, ilBA0) ← runLiraCase "inc_lira_q0" incLiraSmt2 1
    let (ilRc1, ilBA1) ← runLiraCase "inc_lira_q1" incLiraSmt2 2
    unless ilRc0 == 20 && ilRc1 == 10 do
      throwError "inc_lira: got {ilRc0} / {ilRc1}"
    let _ ← verifyUnsatScpr "inc_lira_q0" ilBA0 0x0083 #[0x0084]
    match (parseScpr ilBA1).bind (fun b => decodeLrmd b.payBA) with
    | some ents => unless ents.size == 1 && ents[0]!.2.2.1 == 5 do throwError "inc_lira_q1 bad x"
    | none => throwError "inc_lira_q1 missing LRMD"

    -- 5c. Incremental QF_UF (`q=1` UNSAT -> verified cert; `q=2` after `pop` SAT -> UFMD)
    let incUfSmt2 :=
      "(set-logic QF_UF)\n(declare-sort U 0)\n(declare-const a U) (declare-const b U)\n" ++
      "(declare-fun f (U) U)\n(assert (= a b))\n" ++
      "(push 1)\n(assert (not (= (f a) (f b))))\n(check-sat)\n" ++
      "(pop 1)\n(assert (= (f a) a))\n(check-sat)\n"
    let (iuRc0, iuBA0, _) ← runCdclTCase "inc_uf_q0" incUfSmt2 1
    let (iuRc1, iuBA1, _) ← runCdclTCase "inc_uf_q1" incUfSmt2 2
    unless iuRc0 == 20 && iuRc1 == 10 do
      throwError "inc_uf: got {iuRc0} / {iuRc1}"
    let _ ← verifyUnsatScpr "inc_uf_q0" iuBA0 0x0083 #[0x0082]
    unless ((parseScpr iuBA1).bind (fun b => decodeUfmd b.payBA)).isSome do
      throwError "inc_uf_q1 missing UFMD"

    -- =========================================================================
    -- SUITE 6: Negative / Tampered-Certificate Fail-Closed Soundness Guards
    -- =========================================================================
    -- 6a. Valid UNSAT cert presented against a SAT `PROB` MUST return `0` across all 3 lanes!
    checkAll3Lanes "forged_prop_cert_on_sat" psB.probBA propB.payBA 0
    checkAll3Lanes "forged_lra_cert_on_sat" lsB.probBA lraB.payBA 0
    -- 6b. Corrupting final `StepOp.subLrat` (`0x0083` -> `0x0088`) MUST return `0` across 3 lanes!
    let tailIdx := propB.payBA.size - 3
    let badCert := propB.payBA.set! tailIdx (propB.payBA.get! tailIdx ^^^ 0xFF)
    checkAll3Lanes "corrupted_lrat_tail" propB.probBA badCert 0

    IO.println
      ("[ok] SundanceCertClosureTest: Prop/QF_BV/QF_LRA/QF_RDL/QF_LIA/QF_LIRA/QF_UF/QF_DT/Quant " ++
       "CPCP->subLrat + subBvp verified across InterpVM/FastInterp(Pack64)/PrintC-ASan, " ++
       "SATM/BVMD/LRMD/UFMD/DTMD models, incremental push/pop/reset, & InterpVM parity ALL PASSED!")
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.SundanceCertClosureTest
