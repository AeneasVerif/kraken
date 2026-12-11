/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.BlockOptLemmas
import LeanQbe.T.FastInterp.RB64.E2ELemmas
import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.FastInterp.KissatFi
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BvFi
import LeanQbe.T.Examples.FastInterp.CecFi
import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Cec.KissatLinkMod
import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.Examples.FastInterp.KissatFi
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.Examples.FastInterp.BvFi
meta import LeanQbe.T.Examples.FastInterp.CecFi
meta import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Cec.KissatLinkMod
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
meta import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbeTest.T.Common.MemFixtures

/-!
# RB64 `OptPasses` Scalar/CFG/Amode Peepholes & 7-Suite Census Tests (`RB64OptPassesPeepholeTest`)

Verifies the unified `RB64.OptPasses` + `RB64.BlockOptCheck` (`checkProgOpt`) peephole pack:
1. Compile-time `<= std3` axiom audits for `evalSym_mkAndI`, `evalSym_mkAddizw`, `evalSym_mkCmpI`,
   `evalSymCond_mkUlt`, `evalSymCond_mkUge`, `replayEvents_noStore_mem_eq`, `checkProgOpt_sound`,
   `optProg_sound`, `optProgPar_eq`, and `compileModuleToVM_runPackedSafe_sound`.
2. Direct `checkProgOpt` + `Pack64` + `RB64.run`/`AVM.run` unit tests for:
   - `peepholeScalar`: `cold255` (`op 255`) elimination (`xori mask64 -> not`, `addizw` mod-`2^32`,
     `mulzw -> mul + zextw`, `negzw -> neg + zextw`, `.w64` `cmpi` `o ∈ {0,1,3,4}`) and
     block-local `knownMask` redundant `zextw` (`op 37`) / `andi` / identity-op stripping.
   - Stage-2 dead no-store diamond & fallthrough-branch elimination (`checkNoStoreEvents` 0-step
     branch/sync validation in `checkBlockAt`).
   - Stage-3a scaled-base reuse (`matchScaledBaseReuse?`: `base + ((idx + C) << sh) + off` reusing
     `prevP = base + (idx << sh) + off0` into `addi + ld4`/`ld8`).
3. Full 7-suite `compileVMPar` + `checkProgOpt` + `checkPacked` + `verifySuperDead` + opcode census
   (`LRAT`, `BigNum`, `Arisca`, `CpcLratParse`, `BV`, `Cec`, `Kissat`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64OptPassesPeepholeTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.FastInterp.QbeToRB64
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Compile-Time `<= std3` Axiom Audits -/

#assert_std3 LeanQbe.T.FastInterp.RB64.evalSym_mkAndI
#assert_std3 LeanQbe.T.FastInterp.RB64.evalSym_mkAddizw
#assert_std3 LeanQbe.T.FastInterp.RB64.evalSym_mkCmpI
#assert_std3 LeanQbe.T.FastInterp.RB64.evalSymCond_mkUlt
#assert_std3 LeanQbe.T.FastInterp.RB64.evalSymCond_mkUge
#assert_std3 LeanQbe.T.FastInterp.RB64.replayEvents_noStore_mem_eq
#assert_std3 LeanQbe.T.FastInterp.RB64.checkProgOpt_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.optProg_sound

/-- info:
'LeanQbe.T.FastInterp.RB64.optProgPar_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.optProgPar_eq

/-- info:
'LeanQbe.T.FastInterp.RB64.compileModuleToVM_runPackedSafe_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.compileModuleToVM_runPackedSafe_sound

/-! ## 2. Direct Unit Tests for Scalar, Dead-Diamond, and Scaled-Base Peepholes -/

private meta def countStreamOps (pp : PackedProg) : Nat × Nat × Nat × Nat := Id.run do
  let n := pp.words.size / 8
  let mut op255 := 0
  let mut op37 := 0
  let mut op130 := 0
  let mut op160 := 0
  let mut pc := 0
  while pc < n do
    let op := pp.words.get! (pc * 8)
    match superDescOfOp? op with
    | some d =>
      if op == 160 then op160 := op160 + 1
      pc := pc + d.shape.len
    | none =>
      if op == 255 then op255 := op255 + 1
      if op == 37 then op37 := op37 + 1
      if op == 130 then op130 := op130 + 1
      pc := pc + 1
  return (op255, op37, op130, op160)

private meta def runRB64Mem (P : RB64.Prog) (entry : String) (args : List UInt64)
    (m0 : Mem 64 := emptyMem) : Option (List UInt64) :=
  match RB64.run P 10000 (RB64.init P entry args m0) with
  | .done rs _ => some rs
  | _ => none

-- 2a. `peepholeScalar`: eliminates `cold255` (`xori mask64`, `addizw > 32b`, `mulzw`, `negzw`,
-- `.w64` `cmpi` `o ∈ {0, 1, 3, 4}`) and strips redundant `zextw`/`andi` via `knownMask`.
#guard
  let pScalar : RB64.Prog := {
    code := #[
      .core (.xori 2 0 0xffffffffffffffff),
      .core (.addizw 3 1 0x100000005),
      .core (.zextw 3 3),
      .core (.mulzw 4 0 1),
      .core (.zextw 4 4),
      .opt (.negzw 5 1),
      .core (.andi 5 5 0xffffffff),
      .core (.srli 6 0 40),
      .core (.zextw 6 6),
      .opt (.cmpi 0 7 0 0xffffffffffffffff .w64),
      .opt (.cmpi 3 8 1 10 .w64),
      .opt (.cmpi 4 9 0 0 .w64),
      .core (.andi 9 9 1),
      .core (.ori 9 9 0),
      .core (.add 0 2 3),
      .core (.add 0 0 4),
      .core (.add 0 0 5),
      .core (.add 0 0 6),
      .core (.add 0 0 7),
      .core (.add 0 0 8),
      .core (.add 0 0 9),
      .core (.bret 0)
    ]
    fns := #[⟨0, 22, 2, 1, 10⟩]
    fnNames := #["scalar_peep"]
  }
  let (pOpt, certs, _) := RB64.optProgWithCerts pScalar
  match RB64.compileVM pScalar with
  | .error _ => false
  | .ok cp =>
    let (op255, _, _, _) := countStreamOps cp.packed
    let inputs : List (UInt64 × UInt64) :=
      [(0, 0), (0xffffffffffffffff, 10), (0x123456789abcdef0, 11), (1, 0xffffffff)]
    let eqRuns := inputs.all fun (a, b) =>
      runRB64Mem pScalar "scalar_peep" [a, b] == runRB64Mem pOpt "scalar_peep" [a, b]
    pScalar.wf && pScalar.closed &&
      RB64.checkProgOpt pScalar pOpt certs &&
      cp.isReady && op255 == 0 && eqRuns

-- 2b. Stage-2 nested dead no-store diamond + fallthrough conditional branch elimination (`0`-step
-- sync & branch validation in `checkBlockAt`).
#guard
  let pDiamond : RB64.Prog := {
    code := #[
      .core (.addi 2 0 7),
      .core (.beqz 0 6),
      .core (.addi 3 1 99),
      .core (.beqz 1 5),
      .core (.slli 3 3 2),
      .core (.slli 2 2 1),
      .core (.add 0 0 1),
      .core (.bret 0)
    ]
    fns := #[⟨0, 8, 2, 1, 4⟩]
    fnNames := #["dead_diamond"]
  }
  let (pOpt, certs, _) := RB64.optProgWithCerts pDiamond
  pDiamond.wf && pDiamond.closed &&
    RB64.checkProgOpt pDiamond pOpt certs &&
    pOpt.wf && pOpt.closed && pOpt.canon &&
    pOpt.code == #[.core (.add 0 0 1), .core (.bret 0)] &&
    runRB64Mem pOpt "dead_diamond" [19, 23] == some [42]

-- 2c. Stage-3a `matchScaledBaseReuse?`: reuses `prevP = base + (idx << 2)` for `(idx + 1) << 2`
-- so `(idx + 1)` and the second `slli` die.
#guard
  let m0 := seedMemRange 92#64 24 7
  let pScale : RB64.Prog := {
    code := #[
      .core (.slli 2 1 2),
      .core (.add 3 0 2),
      .core (.lwu 4 3 0),
      .core (.addi 5 1 1),
      .core (.slli 6 5 2),
      .core (.add 7 0 6),
      .core (.lwu 8 7 0),
      .core (.add 0 4 8),
      .core (.add 0 0 3),
      .core (.bret 0)
    ]
    fns := #[⟨0, 10, 2, 1, 9⟩]
    fnNames := #["scale_reuse"]
  }
  let (pOpt, certs, _) := RB64.optProgWithCerts pScale
  let slliCnt := pOpt.code.foldl (fun c i => match i with | .core (.slli ..) => c + 1 | _ => c) 0
  pScale.wf && pScale.closed &&
    RB64.checkProgOpt pScale pOpt certs &&
    pOpt.wf && pOpt.closed && slliCnt == 1 &&
    runRB64Mem pScale "scale_reuse" [92, 2] m0 == runRB64Mem pOpt "scale_reuse" [92, 2] m0

/-! ## 3. Full 7-Suite `checkProgOpt` + `Pack64` Opcode Census -/

private meta def checkSuiteCensus (M : Module) (maxOp255 maxOp37 minOp130 minOp160 : Nat) :
    Bool :=
  match QbeToRB64.compileModulePar M with
  | .error _ => false
  | .ok R =>
    let rbAlloc := RB64.slotAllocPar R
    let (rbOpt, certs, _) := RB64.optProgWithCerts rbAlloc (protFn := RB64.fiKernelProt)
    let optOk := RB64.checkProgOpt rbAlloc rbOpt certs
    match RB64.compileVMPar R with
    | .error _ => false
    | .ok cp =>
      let (op255, op37, op130, op160) := countStreamOps cp.packed
      optOk && cp.isReady &&
        FastInterp.verifySuperDead cp.optLir cp.packed &&
        op255 ≤ maxOp255 &&
        op37 ≤ maxOp37 &&
        op130 ≥ minOp130 &&
        op160 ≥ minOp160

-- 1..4: LRAT, BigNum, Arisca, CpcLratParse (`0` `op255` on LRAT, Arisca, and CpcLratParse!)
#guard
  let lratMod := fiPrepassPar (policyToInlPlan InlinePolicy.b5 lratBytesModule) lratBytesModule
  let ariscaMod := fiPrepassPar ariscaFiPlan ariscaFiMod
  let cpcMod0 : Module :=
    { fns := cpc_validate_fns ++ cpc_sub_bvp_lrat_fns, externs := [], exits := [] }
  let cpcInl := cpcMod0.inlinePlan
    [ ("cpc_lrat_skip_ws_comments", ["cpc_rd_u8", "cpc_lrat_is_ws"])
    , ("cpc_lrat_parse_nat", ["cpc_rd_u8", "cpc_lrat_is_ws"])
    , ("cpc_lrat_parse_clause",
        ["cpc_lrat_skip_ws_comments", "cpc_rd_u8", "cpc_lrat_parse_nat"]) ]
  let cpcKeep := cpcInl.fns.filter fun (f : Fn) => f.name == "cpc_lrat_parse_clause"
  let cpcClosed : Module := { fns := cpcKeep.map fiPrepassFn, externs := [], exits := [] }
  checkSuiteCensus lratMod 0 5 24 0 &&
    checkSuiteCensus bignumFiOptMod 130 2 36 0 &&
    checkSuiteCensus ariscaMod 0 22 40 3 &&
    checkSuiteCensus cpcClosed 0 0 0 0

-- 5..7: BV, Cec, Kissat (`op255` reduced to <= 21 / <= 19, `op37` <= 401, `op130` >= 345/355/358)
#guard
  let kInl := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
    LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan
  let kb : Module := {
    fns := kInl.fns ++ LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns
    externs := []
    exits := []
  }
  let bvM0 := bvFiModOf kb
  let bvPlan := mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) bvM0)
    [("bv_dimacs_write", ["bv_write_lit"])]
  let bvMod := fiPrepassPar bvPlan bvM0
  let cecM0 := cecFiModOf LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod
  let cecMod := fiPrepassPar (policyToInlPlan (InlinePolicy.const 40) cecM0) cecM0
  let kissatMod := fiPrepassPar kissatFiPlan kissatFiMod
  let propCompact :=
    match QbeToRB64.compileModulePar kissatMod with
    | .error _ => false
    | .ok R =>
      match RB64.compileVMPar R with
      | .error _ => false
      | .ok cp =>
        match cp.optLir.findFn "kissat_search_propagate" with
        | none => false
        | some idx => (cp.optLir.fns.getD idx default).codeLen.toNat ≤ 495
  checkSuiteCensus bvMod 21 400 345 220 &&
    checkSuiteCensus cecMod 21 401 355 220 &&
    checkSuiteCensus kissatMod 19 401 358 185 &&
    propCompact

end LeanQbeTest.T.FastInterp.RB64OptPassesPeepholeTest
