/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.LeanLCNF.Lower1Fast
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.LeanLCNF.Sem.H
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.SelfHostWaveA1Kernels
meta import Lean
meta import LeanQbe.T.LeanLCNF.FromIRElab
meta import LeanQbe.T.LeanLCNF.Lower1Fast
meta import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ElfLower
meta import LeanQbeTest.T.SelfHostWaveA1Kernels

/-!
# Self-Hosting Wave A1 End-to-End Verification & Native Parity Suite (`SelfHostWaveA1Test`, SH-1)

M6 private-import leaf test (`rdeps == 0`) verifying Phase `SH-1`:
1. **Formal `<= std3` Theorems (`#assert_std3`)**:
   - `> 37`-parameter spill-slot layout compatibility (`extraSlotOff_of_lt`, `extraSlotOff_of_ge`)
     preserving `LcnfC0Rt.sizeof = 33672` and `LcnfC0FullRt.sizeof = 33688` (`ZERO Claims/*` diff).
   - `O(N log N)` total kernel-reducible `Lower1Fast` equivalence (`StrTrie.find?_insert`,
     `NatMap.find?_insert`, `dedupStrFast_eq`, `dedupNatFast_eq`, `symsNodupFast_eq`,
     `cloTargetsFast_eq`, `lExprToTFlatFast_eq`, `wfCheckFast_eq`, `finishFnFast_eq`,
     `lowerCodeFast_eq`, `lowerDeclFast_eq`, `genCloThunkFast_eq`, `genApplyFast_eq`,
     `lowerModuleFast_eq`, `lowerModuleHoFast_eq`).
   - Topological split around `lcnf_apply_k`: acyclic higher-order + `40`-parameter spilled closure
     module (`sh1HoSpill40Mod`) satisfies `(linkLcnfWithRtC0 tfs).checkAcyclic = true` and `Fn.Wf`.
2. **Live Cross-Module Compilation, Native Execution, `LEAKCHECK`, & `leanc -O3` Timing Parity**:
   - `FromIRElab` + `O(N log N)` `lowerModuleHoFast` on all 5 Wave A1 targets
     (`Dimacs.parseDimacs`, `Std.Tactic.BVDecide.LRAT.check`, `Cec.Seq.parseAiger19`,
     `Cec.Model.cecCheckWith`, `Rega.lowerFlatFn`) + `64`-param `runSpill64WaveA1`, plus
     `Driver.compileFns` (`96`-parameter spilling check).
   - Compiles all Wave A1 targets + 80-fn pure-C0 runtime (`rtC0CoreMod`, `0` `lcnf_rt.c` fns)
     to native x86-64 machine code and runs 3 interleaved timing & checksum-parity rounds
     against Lean 4's built-in compiler (`lean -c` → `leanc -O3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SelfHostWaveA1Test

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbeTest.T.SelfHostWaveA1Kernels

/-! ## 1. Acyclic Higher-Order Topological Split + `> 37`-Param Kernel Theorems & `#assert_std3` -/

/-- `40`-parameter boxed declaration (`40 > regArgs + rtExtraSlots = 37`), exercising overflow
`extra_hi` spill slots (`33688..`) in both direct calls and callee prologues. -/
private def spill40LeafDecl : LcDecl :=
  { name := "SH1.spill40Leaf"
    params := (List.range 40).map fun i => { id := i + 1, ty := .object }
    retTy := .object
    body := .let_ 100 .object (.fap "Nat.add" [.var 1, .var 40]) (.ret (.var 100)) }

private def spill40CallerDecl : LcDecl :=
  { name := "SH1.spill40Caller"
    params := [{ id := 1, ty := .object }, { id := 2, ty := .object }]
    retTy := .object
    body :=
      .let_ 10 .object (.fap "SH1.spill40Leaf" ((List.range 40).map fun i =>
        if i % 2 == 0 then .var 1 else .var 2)) <|
      .ret (.var 10) }

private def sh1Spill40Mod : LcModule :=
  { name := "sh1Spill40"
    roots := ["SH1.spill40Caller"]
    decls := [spill40LeafDecl, spill40CallerDecl]
    externs := [{ name := "Nat.add", params := [.object, .object], retTy := .object }]
    snaps := [] }

/-- Higher-order `8`-parameter module (`2` captured + `6` applied, `6 + 1 = 7 > regArgs = 5`)
verifying topological split (`preFns ++ helperGroups ++ applies ++ postFns`) makes
`(linkLcnfWithRtC0 tfs).checkAcyclic = true` hold on acyclic higher-order programs. -/
private def hoSpill8LeafDecl : LcDecl :=
  { name := "SH1.hoLeaf8"
    params := (List.range 8).map fun i => { id := i + 1, ty := .object }
    retTy := .object
    body := .let_ 20 .object (.fap "Nat.add" [.var 1, .var 8]) (.ret (.var 20)) }

private def hoSpill8CallerDecl : LcDecl :=
  { name := "SH1.hoCaller8"
    params := [{ id := 1, ty := .object }, { id := 2, ty := .object }]
    retTy := .object
    body :=
      .let_ 10 .object (.pap "SH1.hoLeaf8" [.var 1, .var 2]) <|
      .let_ 11 .object (.ap 10 [.var 1, .var 2, .var 1, .var 2, .var 1, .var 2]) <|
      .ret (.var 11) }

private def sh1HoTopoMod : LcModule :=
  { name := "sh1HoTopo"
    roots := ["SH1.hoCaller8"]
    decls := [hoSpill8LeafDecl, hoSpill8CallerDecl]
    externs := [{ name := "Nat.add", params := [.object, .object], retTy := .object }]
    snaps := [] }

theorem sh1Spill40_lower_eq :
    lowerModuleHoFast sh1Spill40Mod = lowerModuleHo sh1Spill40Mod :=
  lowerModuleHoFast_eq sh1Spill40Mod

theorem sh1Spill40_isOk : (lowerModule sh1Spill40Mod).isOk = true := by
  t_kernel_rfl

theorem sh1HoTopo_lower_eq :
    lowerModuleHoFast sh1HoTopoMod = lowerModuleHo sh1HoTopoMod :=
  lowerModuleHoFast_eq sh1HoTopoMod

theorem sh1HoTopo_isOk : (lowerModuleHo sh1HoTopoMod).isOk = true := by
  t_kernel_rfl

private def sh1HoTopoTfs : List Frontend.C0.TFlatFn :=
  (lowerModuleHo sh1HoTopoMod).toOption.getD []

/-- Topological split places `SH1.hoLeaf8` before `lcnf_clo_apply_*` and `SH1.hoCaller8` after
`lcnf_apply_*`, so the full linked module (`rtC0CoreMod ++ sh1HoTopoTfs`) is strictly acyclic. -/
theorem sh1HoTopo_checkAcyclic :
    (linkLcnfWithRtC0 sh1HoTopoTfs).checkAcyclic = true := by
  t_kernel_rfl

theorem sh1HoTopo_fns_wf :
    ∀ f ∈ Frontend.C0.tflatFnsToFns sh1HoTopoTfs, f.Wf :=
  Frontend.C0.tflatFnsToFns_wf sh1HoTopoTfs

/-- Exported root witness referencing all private `SelfHostWaveA1Test` theorems so `audit_axioms`
verifies their transitive proof DAG at `.exported` level while keeping leaf-test imports strictly
private (`[M6]`). -/
public theorem sh1_wave_a1_test_suite_std3 : True :=
  let _ := @sh1Spill40_lower_eq
  let _ := @sh1Spill40_isOk
  let _ := @sh1HoTopo_lower_eq
  let _ := @sh1HoTopo_isOk
  let _ := @sh1HoTopo_checkAcyclic
  let _ := @sh1HoTopo_fns_wf
  trivial

#guard extraSlotOff 0 == 0
#guard extraSlotOff 31 == 248
#guard extraSlotOff 32 == 33688
#guard extraSlotOff 95 == 33688 + 8 * 63
#guard LcnfC0Rt.sizeof == 33672
#guard LcnfC0FullRt.sizeof == 33688

#assert_std3 LeanQbe.T.LeanLCNF.extraSlotOff_of_lt
#assert_std3 LeanQbe.T.LeanLCNF.extraSlotOff_of_ge
#assert_std3 LeanQbe.T.LeanLCNF.StrTrie.find?_empty
#assert_std3 LeanQbe.T.LeanLCNF.StrTrie.find?_insert
#assert_std3 LeanQbe.T.LeanLCNF.NatMap.find?_empty
#assert_std3 LeanQbe.T.LeanLCNF.NatMap.find?_insert
#assert_std3 LeanQbe.T.LeanLCNF.NatMap.find?_insert_ne
#assert_std3 LeanQbe.T.LeanLCNF.dedupStrFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.dedupNatFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.symsNodupFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.papTargetsFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.maxApFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.cloTargetsFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.lExprToTFlatFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.wfCheckFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.finishFnFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.lowerCodeFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.lowerDeclFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.genApplyPanicFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.genCloThunkFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.genApplyHelpersFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.genApplyFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.lowerModuleFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.partitionHoFnsFast_apReachingSetFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.lowerModuleHoFast_eq
#assert_std3 LeanQbe.T.LeanLCNF.Sem.lowerModuleHo_eq_lowerModule_of_no_closures
#assert_std3 LeanQbeTest.T.SelfHostWaveA1Test.sh1Spill40_lower_eq
#assert_std3 LeanQbeTest.T.SelfHostWaveA1Test.sh1Spill40_isOk
#assert_std3 LeanQbeTest.T.SelfHostWaveA1Test.sh1HoTopo_lower_eq
#assert_std3 LeanQbeTest.T.SelfHostWaveA1Test.sh1HoTopo_isOk
#assert_std3 LeanQbeTest.T.SelfHostWaveA1Test.sh1HoTopo_checkAcyclic
#assert_std3 LeanQbeTest.T.SelfHostWaveA1Test.sh1HoTopo_fns_wf
#assert_std3 LeanQbeTest.T.SelfHostWaveA1Test.sh1_wave_a1_test_suite_std3

/-! ## 2. Live Wave A1 Native Execution, Zero-Leak Verification & `leanc -O3` Timing Parity -/

meta section

open Lean
open LeanQbe.T.Amd64

/-- Bounded `TFlat` AST size estimate used to select `-O3` on compact hot kernels while avoiding
bytecode-interpreter timeouts on `> 400`-op generated functions during `#eval`. -/
private def tflatSizeCap : {rs : List Ty} → TFlat rs → Nat → Nat
  | _, _, 0 => 0
  | _, .let_ _ k, b => tflatSizeCap k (b - 1)
  | _, .roAddr _ k, b | _, .fnAddr _ k, b => tflatSizeCap k (b - 1)
  | _, .load _ _ k, b => tflatSizeCap k (b - 1)
  | _, .store _ _ k, b => tflatSizeCap k (b - 1)
  | _, .call _ _ _ k _, b => tflatSizeCap k (b - 1)
  | _, .callTable _ _ _ _ k, b | _, .callInd _ _ _ k, b => tflatSizeCap k (b - 1)
  | _, .stackalloc _ _ _ body k, b =>
    let b1 := tflatSizeCap body (b - 1)
    if b1 == 0 then 0 else tflatSizeCap k b1
  | _, .jnz _ t e, b =>
    let b1 := tflatSizeCap t (b - 1)
    if b1 == 0 then 0 else tflatSizeCap e b1
  | _, .group bs k, b =>
    let b1 := tblocksSizeCap bs (b - 1)
    if b1 == 0 then 0 else tflatSizeCap k b1
  | _, .jump _ _, b | _, .ret _, b | _, .exit _ _, b | _, .hlt, b => b
where
  tblocksSizeCap : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Nat → Nat
    | _, _, _, 0 => 0
    | _, _, .nil, b => b
    | _, _, .cons hd tl, b =>
      let b1 := tflatSizeCap hd (b - 1)
      if b1 == 0 then 0 else tblocksSizeCap tl b1

/-- Parallel x86-64 compilation of `List TFlatFn` appending any `.callTable` trampolines. -/
private def compileTFlatParallelX64 (ffs : List TFlatFn) (fullOptAll : Bool := false) :
    IO (List x64Isa.Directive) := do
  let tasks := ffs.map fun ff =>
    Task.spawn fun _ =>
      let useFull := fullOptAll || tflatSizeCap ff.body 350 > 0
      let cfg := if useFull then ({} : OptConfig) else OptConfig.o0
      Driver.compileTFlatFnTablesWith cfg x64Isa x64LegalTarget ff false
  let mut revChunks : List (List x64Isa.Directive) := []
  let mut revTbls : List CallTable := []
  for tk in tasks do
    match tk.get with
    | .ok (c, tbls) =>
      revChunks := c :: revChunks
      revTbls := tbls.foldl (fun acc t => addCallTable t acc) revTbls
    | .error e => throw (IO.userError s!"x64 codegen failed: {e}")
  let fnDirs := revChunks.reverse.flatten
  let tables := revTbls.reverse
  return if tables.isEmpty then fnDirs else fnDirs ++ emitTables x64Isa tables

private def runCmdChecked (cmd : String) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO String := do
  let out ← IO.Process.output { cmd, args, env := extraEnv }
  if out.exitCode != 0 then
    let argStr := String.intercalate " " args.toList
    throw (IO.userError
      (s!"command `{cmd} {argStr}` failed (rc={out.exitCode}):\n" ++
       s!"stdout:\n{out.stdout}\nstderr:\n{out.stderr}"))
  return out.stdout

private def pickHostCC : IO String := do
  for cc in ["/usr/bin/clang", "gcc", "cc", "clang"] do
    try
      let r ← IO.Process.output
        { cmd := cc
          args := #["-x", "c", "-std=c11", "-Wall", "-Wextra", "-Werror",
            "-fsyntax-only", "/dev/null"] }
      if r.exitCode == 0 then return cc
    catch _ => pure ()
  throw (IO.userError "SelfHostWaveA1Test: no working host C compiler (clang/gcc/cc)")

private def cByteArrayInit (cname : String) (ba : ByteArray) : String :=
  let elems := String.intercalate ", " (ba.toList.map fun b => toString b.toNat)
  s!"static const uint8_t {cname}[{ba.size}] = \{ {elems} };\n" ++
  s!"static const size_t {cname}_len = {ba.size}U;\n"

private def renderWaveA1CMain : String :=
  let sDimacs := mangleLc (``runDimacsWaveA1).toString
  let sLrat := mangleLc (``runLratWaveA1).toString
  let sAiger := mangleLc (``runAiger19WaveA1).toString
  let sCec := mangleLc (``runCecWaveA1).toString
  let sRega := mangleLc (``runRegaWaveA1).toString
  let sSpill := mangleLc (``runSpill64WaveA1).toString
  String.join
    [ "#define _POSIX_C_SOURCE 200809L\n"
    , "#define LCNF_C0RT 1\n"
    , "#include \"lcnf_rt.h\"\n"
    , "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <time.h>\n\n"
    , s!"extern u64 {sDimacs}(u64 rt, u64 goodBa, u64 badBa, u64 reps);\n"
    , s!"extern u64 {sLrat}(u64 rt, u64 cnfBa, u64 goodBa, u64 badBa, u64 reps);\n"
    , s!"extern u64 {sAiger}(u64 rt, u64 ba5, u64 ba9, u64 baBad, u64 reps);\n"
    , s!"extern u64 {sCec}(u64 rt, u64 eqP, u64 eqSatH, u64 eqArtH, u64 neqP, u64 cexH);\n"
    , s!"extern u64 {sRega}(u64 rt, u64 nOps, u64 reps);\n"
    , s!"extern u64 {sSpill}(u64 rt, u64 seed, u64 reps);\n\n"
    , cByteArrayInit "k_dimacs_good" dimacsGoodBytes
    , cByteArrayInit "k_dimacs_bad" dimacsBadBytes
    , cByteArrayInit "k_lrat_cnf" lratCnfBytes
    , cByteArrayInit "k_lrat_good" lratGoodBytes
    , cByteArrayInit "k_lrat_bad" lratBadBytes
    , cByteArrayInit "k_aig5" aiger5Bytes
    , cByteArrayInit "k_aig9" aiger9Bytes
    , cByteArrayInit "k_aig_bad" aigerBadBytes
    , cByteArrayInit "k_cec_eq_p" cecEqProbBytes
    , cByteArrayInit "k_cec_eq_sat_h" cecEqSatHintsBytes
    , cByteArrayInit "k_cec_eq_art_h" cecEqArtHintsBytes
    , cByteArrayInit "k_cec_neq_p" cecNeqProbBytes
    , cByteArrayInit "k_cec_cex_h" cecCexHintsBytes
    , cByteArrayInit "k_cec_bad_h" cecBadHintsBytes
    , "\nstatic LcnfC0RtBlock g_blk;\n"
    , "static uint64_t mono_ns(void) {\n"
    , "  struct timespec ts;\n"
    , "  clock_gettime(CLOCK_MONOTONIC, &ts);\n"
    , "  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;\n"
    , "}\n"
    , "static u64 mk_ba(u64 rt, const uint8_t *buf, size_t len) {\n"
    , "  u64 ba = lcnf_ba_mk_empty(rt, ((u64)len << 1) | 1ULL);\n"
    , "  for (size_t i = 0; i < len; ++i) ba = lcnf_ba_push(rt, ba, (u64)buf[i]);\n"
    , "  return ba;\n"
    , "}\n"
    , "static void drop_ba(u64 rt, u64 ba) {\n"
    , "  if ((ba & 1ULL) == 0ULL && *(uint32_t *)(uintptr_t)ba == 1U) lcnf_dec_ref_cold(rt, ba);\n"
    , "}\n"
    , "static void check_no_leak(u64 rt, const char *tag) {\n"
    , "  LcnfStats *st = &lcnf_state(rt)->st;\n"
    , "  if (st->live != st->persistent) {\n"
    , "    fprintf(stderr, \"FAIL leak after %s: live=%llu persistent=%llu\\n\", tag,\n"
    , "      (unsigned long long)st->live, (unsigned long long)st->persistent);\n"
    , "    exit(2);\n"
    , "  }\n"
    , "}\n"
    , "int main(void) {\n"
    , "  u64 rt = (u64)(uintptr_t)&g_blk;\n"
    , "  lcnf_rt_init(rt);\n"
    , "  uint64_t t0, t1; u64 r;\n"
    , "  { u64 b1 = mk_ba(rt, k_dimacs_good, k_dimacs_good_len);\n"
    , "    u64 b2 = mk_ba(rt, k_dimacs_bad, k_dimacs_bad_len);\n"
    , s!"    (void){sDimacs}(rt, b1, b2, 2ULL);\n"
    , s!"    t0 = mono_ns(); r = {sDimacs}(rt, b1, b2, 2500ULL); t1 = mono_ns();\n"
    , "    drop_ba(rt, b2); drop_ba(rt, b1); check_no_leak(rt, \"dimacs\");\n"
    , "    printf(\"CASE dimacs chk=%llu ns=%llu\\n\", (unsigned long long)r,\n"
    , "      (unsigned long long)(t1 - t0)); }\n"
    , "  { u64 b1 = mk_ba(rt, k_lrat_cnf, k_lrat_cnf_len);\n"
    , "    u64 b2 = mk_ba(rt, k_lrat_good, k_lrat_good_len);\n"
    , "    u64 b3 = mk_ba(rt, k_lrat_bad, k_lrat_bad_len);\n"
    , s!"    (void){sLrat}(rt, b1, b2, b3, 2ULL);\n"
    , s!"    t0 = mono_ns(); r = {sLrat}(rt, b1, b2, b3, 1500ULL); t1 = mono_ns();\n"
    , "    drop_ba(rt, b3); drop_ba(rt, b2); drop_ba(rt, b1); check_no_leak(rt, \"lrat\");\n"
    , "    printf(\"CASE lrat chk=%llu ns=%llu\\n\", (unsigned long long)r,\n"
    , "      (unsigned long long)(t1 - t0)); }\n"
    , "  { u64 b1 = mk_ba(rt, k_aig5, k_aig5_len);\n"
    , "    u64 b2 = mk_ba(rt, k_aig9, k_aig9_len);\n"
    , "    u64 b3 = mk_ba(rt, k_aig_bad, k_aig_bad_len);\n"
    , s!"    (void){sAiger}(rt, b1, b2, b3, 2ULL);\n"
    , s!"    t0 = mono_ns(); r = {sAiger}(rt, b1, b2, b3, 3000ULL); t1 = mono_ns();\n"
    , "    drop_ba(rt, b3); drop_ba(rt, b2); drop_ba(rt, b1); check_no_leak(rt, \"aiger19\");\n"
    , "    printf(\"CASE aiger19 chk=%llu ns=%llu\\n\", (unsigned long long)r,\n"
    , "      (unsigned long long)(t1 - t0)); }\n"
    , "  { u64 b1 = mk_ba(rt, k_cec_eq_p, k_cec_eq_p_len);\n"
    , "    u64 b2 = mk_ba(rt, k_cec_eq_sat_h, k_cec_eq_sat_h_len);\n"
    , "    u64 b3 = mk_ba(rt, k_cec_eq_art_h, k_cec_eq_art_h_len);\n"
    , "    u64 b4 = mk_ba(rt, k_cec_neq_p, k_cec_neq_p_len);\n"
    , "    u64 b5 = mk_ba(rt, k_cec_cex_h, k_cec_cex_h_len);\n"
    , "    u64 b6 = mk_ba(rt, k_cec_bad_h, k_cec_bad_h_len);\n"
    , "    g_blk.base.extra_args[0] = b6; g_blk.base.extra_args[1] = 1ULL;\n"
    , s!"    (void){sCec}(rt, b1, b2, b3, b4, b5);\n"
    , "    t0 = mono_ns();\n"
    , "    g_blk.base.extra_args[0] = b6; g_blk.base.extra_args[1] = 250ULL;\n"
    , s!"    r = {sCec}(rt, b1, b2, b3, b4, b5);\n"
    , "    t1 = mono_ns();\n"
    , "    drop_ba(rt, b6); drop_ba(rt, b5); drop_ba(rt, b4);\n"
    , "    drop_ba(rt, b3); drop_ba(rt, b2); drop_ba(rt, b1); check_no_leak(rt, \"cec\");\n"
    , "    printf(\"CASE cec chk=%llu ns=%llu\\n\", (unsigned long long)r,\n"
    , "      (unsigned long long)(t1 - t0)); }\n"
    , s!"  (void){sRega}(rt, 24ULL, 2ULL);\n"
    , s!"  t0 = mono_ns(); r = {sRega}(rt, 24ULL, 1000ULL); t1 = mono_ns();\n"
    , "  check_no_leak(rt, \"rega\");\n"
    , "  printf(\"CASE rega chk=%llu ns=%llu\\n\", (unsigned long long)r,\n"
    , "    (unsigned long long)(t1 - t0));\n"
    , s!"  (void){sSpill}(rt, 42ULL, 2ULL);\n"
    , s!"  t0 = mono_ns(); r = {sSpill}(rt, 42ULL, 4000ULL); t1 = mono_ns();\n"
    , "  check_no_leak(rt, \"spill64\");\n"
    , "  printf(\"CASE spill64 chk=%llu ns=%llu\\n\", (unsigned long long)r,\n"
    , "    (unsigned long long)(t1 - t0));\n"
    , "  lcnf_rt_print_stats(rt, \"wave_a1_total\", stdout);\n"
    , "  printf(\"LEAKCHECK ok\\n\");\n"
    , "  lcnf_rt_free(rt);\n"
    , "  return 0;\n"
    , "}\n" ]

private def renderWaveA1LeanRefMain : String :=
  "import LeanQbeTest.T.SelfHostWaveA1Kernels\n" ++
  "open LeanQbeTest.T.SelfHostWaveA1Kernels\n\n" ++
  "private def benchOne (name : String) (warm : Unit → UInt64) (run : Unit → UInt64) :\n" ++
  "    IO Unit := do\n" ++
  "  let w := warm ()\n" ++
  "  if w == 0xdead0001 then IO.eprintln \"bad warmup\"\n" ++
  "  let t0 ← IO.monoNanosNow\n" ++
  "  let r := run ()\n" ++
  "  let t1 ← IO.monoNanosNow\n" ++
  "  IO.println s!\"CASE {name} chk={r} ns={t1 - t0}\"\n\n" ++
  "def main : IO Unit := do\n" ++
  "  benchOne \"dimacs\"\n" ++
  "    (fun _ => runDimacsWaveA1 dimacsGoodBytes dimacsBadBytes 2)\n" ++
  "    (fun _ => runDimacsWaveA1 dimacsGoodBytes dimacsBadBytes 2500)\n" ++
  "  benchOne \"lrat\"\n" ++
  "    (fun _ => runLratWaveA1 lratCnfBytes lratGoodBytes lratBadBytes 2)\n" ++
  "    (fun _ => runLratWaveA1 lratCnfBytes lratGoodBytes lratBadBytes 1500)\n" ++
  "  benchOne \"aiger19\"\n" ++
  "    (fun _ => runAiger19WaveA1 aiger5Bytes aiger9Bytes aigerBadBytes 2)\n" ++
  "    (fun _ => runAiger19WaveA1 aiger5Bytes aiger9Bytes aigerBadBytes 3000)\n" ++
  "  benchOne \"cec\"\n" ++
  "    (fun _ => runCecWaveA1 cecEqProbBytes cecEqSatHintsBytes cecEqArtHintsBytes\n" ++
  "      cecNeqProbBytes cecCexHintsBytes cecBadHintsBytes 1)\n" ++
  "    (fun _ => runCecWaveA1 cecEqProbBytes cecEqSatHintsBytes cecEqArtHintsBytes\n" ++
  "      cecNeqProbBytes cecCexHintsBytes cecBadHintsBytes 250)\n" ++
  "  benchOne \"rega\" (fun _ => runRegaWaveA1 24 2) (fun _ => runRegaWaveA1 24 1000)\n" ++
  "  benchOne \"spill64\" (fun _ => runSpill64WaveA1 42 2) (fun _ => runSpill64WaveA1 42 4000)\n"

/-- Collect the exact `LeanQbe*`/`Kraken*` module import closure of `rootMod` from `env.header`. -/
private def collectRepoImportClosure (env : Environment) (rootMod : Name) : List Name :=
  let names := env.header.moduleNames
  let mods := env.header.moduleData
  let isRepoMod (n : Name) : Bool :=
    let s := n.toString
    s.startsWith "LeanQbe" || s.startsWith "Kraken"
  Id.run do
    let mut idxMap : Std.HashMap Name Nat := {}
    for i in [0:names.size] do
      idxMap := idxMap.insert names[i]! i
    let mut vis : Std.HashSet Name := {rootMod}
    let mut queue : List Name := [rootMod]
    let mut acc : List Name := [rootMod]
    for _ in [0 : names.size + 1] do
      match queue with
      | [] => break
      | cur :: rest =>
        queue := rest
        if let some idx := idxMap[cur]? then
          if h : idx < mods.size then
            for imp in mods[idx].imports do
              let m := imp.module
              if isRepoMod m && !vis.contains m then
                vis := vis.insert m
                queue := m :: queue
                acc := m :: acc
    return acc.reverse

private def parseCaseLines (txt : String) : Except String (List (String × UInt64 × Nat)) := do
  let mut out : List (String × UInt64 × Nat) := []
  for ln in txt.splitOn "\n" do
    let ln := ln.trimAscii.toString
    if ln.startsWith "CASE " then
      match ln.splitOn " " with
      | ["CASE", nm, chkTok, nsTok] =>
        let some chkNat := (chkTok.drop 4).toString.toNat?
          | .error s!"bad chk token `{chkTok}` in `{ln}`"
        let some nsNat := (nsTok.drop 3).toString.toNat?
          | .error s!"bad ns token `{nsTok}` in `{ln}`"
        out := (nm, UInt64.ofNat chkNat, nsNat) :: out
      | _ => .error s!"malformed CASE line `{ln}`"
  return out.reverse

private def textSectionBytes (objPath : System.FilePath) : IO Nat := do
  let out ← runCmdChecked "size" #["-A", objPath.toString]
  let mut tot : Nat := 0
  for ln in out.splitOn "\n" do
    let ps := (ln.splitOn " ").filter (!·.isEmpty)
    match ps with
    | sec :: szStr :: _ =>
      if sec == ".text" || sec.startsWith ".text." then
        if let some n := szStr.toNat? then tot := tot + n
    | _ => pure ()
  return tot

#eval show CoreM Unit from do
  -- 2a. Verify individual Wave A1 targets + 96-param `Driver.compileFns` spilling
  let env ← getEnv
  let perTarget : List (String × List Name × Nat × Nat) :=
    [ ("Dimacs.parseDimacs",   [``LeanQbe.T.Examples.Dimacs.parseDimacs], 20, 0)
    , ("Std.LRAT.check",       [``Std.Tactic.BVDecide.LRAT.check],        60, 0)
    , ("Aiger19.parseAiger19", [``LeanQbe.T.Examples.Cec.Seq.parseAiger19], 20, 0)
    , ("Cec.cecCheckWith",     [``LeanQbe.T.Examples.Cec.Model.cecCheckWith], 85, 3)
    , ("Rega.lowerFlatFn",     [``LeanQbe.T.Rega.lowerFlatFn],           900, 60)
    , ("Spill64.ho40",         [``runSpill64WaveA1],                      10, 1) ]
  for (lbl, roots, minDecls, minPaps) in perTarget do
    let t0 ← IO.monoMsNow
    let m ← readLcModuleIRCore lbl roots
    let tfs ← IO.ofExcept (lowerModuleHoFast m)
    let dt := (← IO.monoMsNow) - t0
    let paps := (papTargetsFast m).length
    if m.decls.length < minDecls || paps < minPaps || tfs.length < m.decls.length then
      throwError "{lbl}: unexpected shape decls={m.decls.length} paps={paps} tfs={tfs.length}"
    IO.println (s!"[SH-1 lower] {lbl}: decls={m.decls.length} paps={paps} " ++
      s!"maxAp={maxApFast m} tfs={tfs.length} ({dt} ms)")

  let mDrv ← readLcModuleIRCore "Driver" [``LeanQbe.T.Driver.compileFns]
  let maxPDrv := mDrv.decls.foldl (fun a d => Nat.max a d.params.length) 0
  let bigDecls := mDrv.decls.filter fun d => d.params.length > regArgs + rtExtraSlots
  if maxPDrv < 90 || bigDecls.isEmpty then
    throwError "expected >37-param (max >= 90) declarations in Driver.compileFns, got {maxPDrv}"
  let cDrv := mDrv.decls.filter fun d => d.params.isEmpty && !d.retTy.isScalar
  let lDrv := collectModuleLits mDrv.decls
  let envDrv := buildFastLEnv mDrv.decls (papTargetsFast mDrv) cDrv
    (dedupStrFast lDrv.1) (dedupNatFast lDrv.2)
  for d in bigDecls do
    match lowerDeclFast envDrv d with
    | .ok tf =>
      if tf.as.length != 1 + regArgs then
        throwError "expected 6 register params on spilled {d.name}, got {tf.as.length}"
    | .error e => throwError ">37-param spilling failed on {d.name} ({d.params.length} params): {e}"
  IO.println (s!"[SH-1 spill] Driver.compileFns: {bigDecls.length}/{bigDecls.length} " ++
    s!">37-param decls (maxParams={maxPDrv}) lowered cleanly!")

  -- 2b. Unified Wave A1 native x86-64 binary (`rtC0CoreMod` 80 fns + `lcnf_c0rt_shim.c` 5 fns)
  --     vs `lean -c` + `leanc -O3` reference binary
  let allRoots : List Name :=
    [ ``runDimacsWaveA1, ``runLratWaveA1, ``runAiger19WaveA1
    , ``runCecWaveA1, ``runRegaWaveA1, ``runSpill64WaveA1 ]
  let waveMod ← readLcModuleIRCore "WaveA1All" allRoots
  let waveTfs ← IO.ofExcept (lowerModuleHoFast waveMod)
  let waveCoreFfs := waveTfs.map Frontend.C0.TFlatFn.toCoreFlat
  let rtCoreFfs := rtC0CoreMod.fns.map Driver.toFlatFn

  let cc ← pickHostCC
  let appBinDir := (← IO.appPath).parent.getD ⟨"."⟩
  let leanCmd := if ← (appBinDir / "lean").pathExists then (appBinDir / "lean").toString else "lean"
  let leancCmd :=
    if ← (appBinDir / "leanc").pathExists then (appBinDir / "leanc").toString else "leanc"
  let repoMods := collectRepoImportClosure env `LeanQbeTest.T.SelfHostWaveA1Kernels

  IO.FS.withTempDir fun dir => do
    let objDir := dir / "obj"
    IO.FS.createDirAll objDir

    let tCode0 ← IO.monoMsNow
    let rtDirs ← compileTFlatParallelX64 rtCoreFfs true
    let waveDirs ← compileTFlatParallelX64 waveCoreFfs false
    let codegenMs := (← IO.monoMsNow) - tCode0

    let rtObjPath := objDir / "rt_c0_x64.o"
    let waveObjPath := objDir / "wave_a1_x64.o"
    let shimObjPath := objDir / "c0rt_shim.o"
    let mainCPath := dir / "wave_a1_main.c"
    let mainObjPath := objDir / "wave_a1_main.o"
    let qbeBinPath := dir / "wave_a1_leanqbe"

    let rtElfBytes ← IO.ofExcept <|
      LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64
        (rtC0CoreMod.fns.map Fn.name) rtDirs true true
    let waveElfBytes ← IO.ofExcept <|
      LeanQbe.T.Amd64.AsmV2.assembleDirectivesToElf64
        (waveTfs.map (·.name)) waveDirs true true
    IO.FS.writeBinFile rtObjPath rtElfBytes
    IO.FS.writeBinFile waveObjPath waveElfBytes
    IO.FS.writeFile mainCPath renderWaveA1CMain

    -- Audit pure-C0 runtime object symbols: 80 defined fns, ONLY `lcnf_panic` undefined!
    let nmDef ← runCmdChecked "nm" #["-g", "--defined-only", rtObjPath.toString]
    let defCnt := (nmDef.splitOn "\n").filter (fun s => !s.trimAscii.isEmpty) |>.length
    if defCnt != 80 then
      throwError "expected 80 exported functions in rt_c0_x64.o, got {defCnt}"
    let nmUndef ← runCmdChecked "nm" #["-u", rtObjPath.toString]
    let undefSyms := (nmUndef.splitOn "\n").filterMap fun s =>
      let ps := (s.splitOn " ").filter (!·.isEmpty)
      ps.getLast?
    if undefSyms != ["lcnf_panic"] then
      throwError "unexpected undefined symbols in rt_c0_x64.o: {undefSyms}"

    let cflags := #["-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-DLCNF_C0RT", "-Itest/lcnf"]
    discard <| runCmdChecked cc (cflags ++ #["-c", "test/lcnf/lcnf_c0rt_shim.c",
      "-o", shimObjPath.toString])
    discard <| runCmdChecked cc (cflags ++ #["-c", mainCPath.toString, "-o", mainObjPath.toString])
    discard <| runCmdChecked cc #["-O3", "-no-pie", "-Wl,-z,noexecstack",
      mainObjPath.toString, waveObjPath.toString, rtObjPath.toString, shimObjPath.toString,
      "-o", qbeBinPath.toString]

    -- Build `leanc -O3` reference binary over the exact same `SelfHostWaveA1Kernels` module
    let refLeanPath := dir / "WaveA1RefMain.lean"
    let refCPath := dir / "WaveA1RefMain.c"
    let refMainObj := objDir / "WaveA1RefMain.o"
    let leancBinPath := dir / "wave_a1_leanc"
    IO.FS.writeFile refLeanPath renderWaveA1LeanRefMain
    discard <| runCmdChecked leanCmd #["-R", dir.toString, "-c", refCPath.toString,
      refLeanPath.toString]

    let irRoot : System.FilePath := ".lake/build/ir"
    let mut depObjs : Array String := #[]
    let mut toCompile : Array (System.FilePath × System.FilePath) := #[]
    for m in repoMods do
      let rel := System.FilePath.mk (m.toString.replace "." "/")
      let preObj := irRoot / s!"{rel}.c.o.export"
      let cSrc := irRoot / s!"{rel}.c"
      if ← preObj.pathExists then
        depObjs := depObjs.push preObj.toString
      else if ← cSrc.pathExists then
        let outObj := objDir / s!"{m.toString.replace "." "_"}.o"
        depObjs := depObjs.push outObj.toString
        toCompile := toCompile.push (cSrc, outObj)
      else
        throwError "missing IR C artifact for {m} at {cSrc}"

    let mut cTasks : Array (Task (Except IO.Error String)) := #[]
    for (cSrc, outObj) in toCompile do
      let t ← IO.asTask <| runCmdChecked leancCmd
        #["-c", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", cSrc.toString, "-o", outObj.toString]
      cTasks := cTasks.push t
    for t in cTasks do
      discard <| IO.ofExcept t.get

    discard <| runCmdChecked leancCmd
      #["-c", "-O3", "-DNDEBUG", refCPath.toString, "-o", refMainObj.toString]
    discard <| runCmdChecked leancCmd
      (#["-O3", refMainObj.toString] ++ depObjs ++ #["-o", leancBinPath.toString])

    -- 2c. Run 3 interleaved rounds of `wave_a1_leanqbe` vs `wave_a1_leanc`, check 100% parity &
    --     zero leaks, and report timing + `.text` code size telemetry
    let mut qbeBestNs : Std.HashMap String Nat := {}
    let mut leanBestNs : Std.HashMap String Nat := {}
    let mut chks : List (String × UInt64) := []

    for rnd in [0:3] do
      let qbeOut ← runCmdChecked qbeBinPath.toString #[]
      let leanOut ← runCmdChecked leancBinPath.toString #[]
      if !(qbeOut.splitOn "\n" |>.any (fun l => l.trimAscii.toString == "LEAKCHECK ok")) then
        throwError "missing `LEAKCHECK ok` in wave_a1_leanqbe output:\n{qbeOut}"
      let qbeCases ← IO.ofExcept (parseCaseLines qbeOut)
      let leanCases ← IO.ofExcept (parseCaseLines leanOut)
      if qbeCases.length != 6 || leanCases.length != 6 then
        throwError "expected 6 CASE lines, got qbe={qbeCases.length} leanc={leanCases.length}"
      for ((nm1, chk1, ns1), (nm2, chk2, ns2)) in qbeCases.zip leanCases do
        if nm1 != nm2 then
          throwError "workload order mismatch: {nm1} vs {nm2}"
        if chk1 != chk2 then
          throwError "PARITY MISMATCH on {nm1}: LeanQbe={chk1} vs leanc={chk2}"
        if chk1 >= 0xdead0001 && chk1 <= 0xdead0006 then
          throwError "sentinel failure checksum {chk1} on {nm1}"
        let prev1 := qbeBestNs.getD nm1 ns1
        qbeBestNs := qbeBestNs.insert nm1 (if rnd == 0 then ns1 else Nat.min prev1 ns1)
        let prev2 := leanBestNs.getD nm1 ns2
        leanBestNs := leanBestNs.insert nm1 (if rnd == 0 then ns2 else Nat.min prev2 ns2)
      if rnd == 0 then
        chks := qbeCases.map fun (nm, c, _) => (nm, c)

    let qbeTextB ← textSectionBytes waveObjPath
    let rtTextB ← textSectionBytes rtObjPath
    IO.println (s!"[SH-1 x64] codegen={codegenMs}ms wave_a1.text={qbeTextB}B " ++
      s!"rt_c0.text={rtTextB}B (80 pure-C0 fns, 0 lcnf_rt.c fns, LEAKCHECK ok)")
    for (nm, chk) in chks do
      let qUs := (qbeBestNs.getD nm 0) / 1000
      let lUs := (leanBestNs.getD nm 1) / 1000
      let ratioX100 := if lUs == 0 then 100 else (qUs * 100) / lUs
      let rem := ratioX100 % 100
      let remStr := if rem < 10 then s!"0{rem}" else s!"{rem}"
      let hexChk := String.ofList (Nat.toDigits 16 chk.toNat)
      IO.println (s!"[SH-1 parity] {nm}: LeanQbe={qUs}us leanc-O3={lUs}us " ++
        s!"({ratioX100 / 100}.{remStr}x) chk=0x{hexChk} PASS")

end

end LeanQbeTest.T.SelfHostWaveA1Test
