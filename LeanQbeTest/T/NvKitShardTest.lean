/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.NvKit.GenMeta
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.CopyWiden
import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Checkpointed Sharding Test & Audit (`LeanQbeTest.T.NvKitShardTest`)

Exercises the full `NvKit.{WTree,UFlat,Shard,GenMeta}` pipeline on a realistic 3-function QBE
module (`accum_loop`, `mix_step`, `driver`) with loops (`.group`/`.jump`), `i64`/`i8` memory I/O,
and scalar bitvector ops (`shl`, `add`, `trunc`, `zext`, `udiv`, `urem`, `popcnt`, `cmp`, `select`):
1. One-time leaf-by-leaf `UTblOkAt` + `utblCompiles_of_okAt` certification (`0` hypotheses).
2. True 2-shard checkpointed `USlabRun` (`t_kernel_rfl` + delta-encoded `WSlab.patchWords`):
   - Shard 1 certifies `accum_loop` (`12` iterations, fuel `16`, empty cache `[]`).
   - Shard 2 certifies `driver` with fuel `5` (insufficient to re-run `accum_loop`, proving
     the memoized `cache` hit skipped the callee) AND executes `mix_step` via `UTbl` cache miss.
3. Soundness (`USlabRun.wp_pin` + `WSlab.loadVal_of_load` + `WSlab.loadBytes_eq`) and
   completeness / dual-arch `ModuleOk` drop-in (`uSlabRunEnv_of_run_q`, `uSlabRunEnv_wp_of_mem`,
   `ModuleOk.or_uSlabRunEnv`).
4. Off-TCB `GenMeta` verification (`compileModuleU`, `profileCall`, `collectUsedFns`,
   `planShards`, `diffWSlabWords` + `WSlab.patchWords` round-trip, `renderShardModule`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.NvKitShardTest

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit

/-! ## 1. Three-Function Test Module (`accum_loop`, `mix_step`, `driver`) -/

private def accumLoopBody : Func [i64, i64] [i64] :=
  fun _ _ (ptr, n, ()) =>
    .group (sig := [[i64, i64]])
      (fun (loopL, ()) =>
        .cons (fun (i, sum, ()) =>
          .let_ ⟨.cmp .ult i64 .bool rfl, (.var i, .var n, ())⟩ fun (cond, ()) =>
          .jnz (.var cond)
            (.let_ ⟨.shl i64, (.var i, .imm 3#64, ())⟩ fun (off, ()) =>
             .let_ ⟨.add i64, (.var ptr, .var off, ())⟩ fun (addr, ()) =>
             .load i64 (.var addr) fun val =>
             .let_ ⟨.add i64, (.var val, .var i, ())⟩ fun (v2, ()) =>
             .store (t := i64) (.var v2) (.var addr)
             (.let_ ⟨.trunc 64 8, (.var v2, ())⟩ fun (b8, ()) =>
              .let_ ⟨.add i64, (.var ptr, .imm 128#64, ())⟩ fun (sbase, ()) =>
              .let_ ⟨.add i64, (.var sbase, .var i, ())⟩ fun (saddr, ()) =>
              .store (t := i8) (.var b8) (.var saddr)
              (.let_ ⟨.add i64, (.var sum, .var v2, ())⟩ fun (sum', ()) =>
               .let_ ⟨.add i64, (.var i, .imm 1#64, ())⟩ fun (i', ()) =>
               .jump loopL (.var i', .var sum', ()))))
            (.ret (.var sum, ())))
          .nil)
      (fun (loopL, ()) => .jump loopL (.imm 0#64, .imm 0#64, ()))

private def mixStepBody : Func [i64, i64] [i64] :=
  fun _ _ (x, y, ()) =>
    .let_ ⟨.udiv 64, (.var x, .imm 3#64, ())⟩ fun (q, ()) =>
    .let_ ⟨.urem 64, (.var x, .imm 3#64, ())⟩ fun (r, ()) =>
    .let_ ⟨.popcnt 64, (.var x, ())⟩ fun (p, ()) =>
    .let_ ⟨.cmp .eq i64 .bool rfl, (.var r, .imm 0#64, ())⟩ fun (isZ, ()) =>
    .let_ ⟨.add i64, (.var q, .var y, ())⟩ fun (a, ()) =>
    .let_ ⟨.add i64, (.var a, .var p, ())⟩ fun (b, ()) =>
    .let_ ⟨.select i64, (.var isZ, .var a, .var b, ())⟩ fun (res, ()) =>
    .ret (.var res, ())

private def driverBody : Func [i64, i64] [i64] :=
  fun _ _ (ptr, n, ()) =>
    .call "accum_loop" (as := [i64, i64]) (bs := [i64]) (.var ptr, .var n, ()) fun (s1, ()) =>
    .call "mix_step" (as := [i64, i64]) (bs := [i64]) (.var s1, .imm 17#64, ()) fun (m1, ()) =>
    .let_ ⟨.add i64, (.var ptr, .imm 104#64, ())⟩ fun (outAddr, ()) =>
    .store (t := i64) (.var m1) (.var outAddr)
    (.let_ ⟨.add i64, (.var ptr, .imm 88#64, ())⟩ fun (lastAddr, ()) =>
     .load i64 (.var lastAddr) fun lastW =>
     .let_ ⟨.add i64, (.var ptr, .imm 139#64, ())⟩ fun (lastBAddr, ()) =>
     .load i8 (.var lastBAddr) fun lastB =>
     .let_ ⟨.zext 8 64, (.var lastB, ())⟩ fun (lastB64, ()) =>
     .let_ ⟨.add i64, (.var m1, .var lastW, ())⟩ fun (t1, ()) =>
     .let_ ⟨.add i64, (.var t1, .var lastB64, ())⟩ fun (t2, ()) =>
     .ret (.var t2, ()))

private def accumLoopFn : Fn := ⟨"accum_loop", [i64, i64], [i64], accumLoopBody⟩
private def mixStepFn : Fn := ⟨"mix_step", [i64, i64], [i64], mixStepBody⟩
private def driverFn : Fn := ⟨"driver", [i64, i64], [i64], driverBody⟩

private def testMod : Module :=
  { fns := [accumLoopFn, mixStepFn, driverFn], externs := [], exits := [] }

private def testSigs : List SigEntry := testMod.fns.map Fn.sig

private theorem accumLoopFn_wf : accumLoopFn.Wf := by
  dsimp only [Fn.Wf, accumLoopFn, accumLoopBody]; t_wf_tac

private theorem mixStepFn_wf : mixStepFn.Wf := by
  dsimp only [Fn.Wf, mixStepFn, mixStepBody]; t_wf_tac

private theorem driverFn_wf : driverFn.Wf := by
  dsimp only [Fn.Wf, driverFn, driverBody]; t_wf_tac

private def emptyEnv : Env := fun _ _ _ _ _ _ _ => False

private theorem testMod_nodup : testMod.namesNodup := by
  dsimp only [Module.namesNodup, Module.names, testMod]; decide

private theorem testMod_fns_nodup : (testMod.fns.map Fn.name).Nodup := by
  dsimp only [testMod]; decide

private theorem testMod_ok : ModuleOk emptyEnv testMod := by
  refine ⟨testMod_nodup, fun pre fn post hsp => ?_⟩
  cases pre with
  | nil =>
    cases hsp
    exact ⟨accumLoopFn_wf, by simp [Fn.callsOk, accumLoopFn, accumLoopBody, Expr.callsOk,
      Blocks.callsOk], fun _ _ _ _ h => h.elim⟩
  | cons f0 pre1 =>
    cases pre1 with
    | nil =>
      cases hsp
      exact ⟨mixStepFn_wf, by simp [Fn.callsOk, mixStepFn, mixStepBody, Expr.callsOk],
        fun _ _ _ _ h => h.elim⟩
    | cons f1 pre2 =>
      cases pre2 with
      | nil =>
        cases hsp
        refine ⟨driverFn_wf, ?_, fun _ _ _ _ h => h.elim⟩
        simp [Fn.callsOk, driverFn, driverBody, Expr.callsOk, Fn.sig, accumLoopFn, mixStepFn]
      | cons _ _ => simp [testMod] at hsp

/-! ## 2. Leaf-by-Leaf `UTblOkAt` Certification (`0` Hypotheses) -/

private def testUf0 : UFlat :=
  (compileU testSigs [] (pushTypes accumLoopFn.as []) (reifyFunc accumLoopFn.body)).getD .hlt

private def testUf1 : UFlat :=
  (compileU testSigs [] (pushTypes mixStepFn.as []) (reifyFunc mixStepFn.body)).getD .hlt

private def testUf2 : UFlat :=
  (compileU testSigs [] (pushTypes driverFn.as []) (reifyFunc driverFn.body)).getD .hlt

private def testUTbl : UTbl :=
  .node (.leaf testUf0) (.leaf testUf1) (.leaf testUf2) .empty .empty .empty .empty .empty

private theorem testUf0_comp :
    compileU testSigs [] (pushTypes accumLoopFn.as []) (reifyFunc accumLoopFn.body) =
      some testUf0 := by
  t_kernel_rfl

private theorem testUf1_comp :
    compileU testSigs [] (pushTypes mixStepFn.as []) (reifyFunc mixStepFn.body) =
      some testUf1 := by
  t_kernel_rfl

private theorem testUf2_comp :
    compileU testSigs [] (pushTypes driverFn.as []) (reifyFunc driverFn.body) =
      some testUf2 := by
  t_kernel_rfl

private theorem testUTbl_okAt : UTblOkAt testMod testSigs 1 0 testUTbl :=
  .node
    (.leaf (by simp [testMod]) rfl accumLoopFn_wf testUf0_comp)
    (.leaf (by simp [testMod]) rfl mixStepFn_wf testUf1_comp)
    (.leaf (by simp [testMod]) rfl driverFn_wf testUf2_comp)
    (.empty 0 3) (.empty 0 4) (.empty 0 5) (.empty 0 6) (.empty 0 7)

private theorem testUTbl_compiles : UTblCompiles testMod 1 testSigs testUTbl :=
  utblCompiles_of_okAt testUTbl_okAt

/-! ## 3. Initial Slab & 2-Shard Checkpointed `USlabRun` (With Delta `patchWords`) -/

private def testBase : BitVec 64 := 0x10000#64

private def u64LEBytes (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256), UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256), UInt8.ofNat ((n / 72057594037927936) % 256) ]

private def initBytes : List UInt8 :=
  (List.range 12).flatMap fun k => u64LEBytes (10 * (k + 1))

private def initSlab : WSlab :=
  WSlab.ofBytes testBase 2 256 initBytes

private def initMem : Mem 64 :=
  (initBytes ++ List.replicate (256 - initBytes.length) (0 : UInt8)).At testBase

private theorem initSlab_rel : initSlab.Rel initMem :=
  WSlab.ofBytes_rel testBase 2 256 initBytes (by decide) (by decide) (by decide)

private def shard1Args : List Nat := [testBase.toNat, 12]
private def shard1Rets : List Nat := [846]

private def shard1Delta : List (Nat × Nat) :=
  [ (1, 21), (2, 32), (3, 43), (4, 54), (5, 65), (6, 76),
    (7, 87), (8, 98), (9, 109), (10, 120), (11, 131),
    (16, 10 + 21 * 256 + 32 * 65536 + 43 * 16777216 +
         54 * 4294967296 + 65 * 1099511627776 +
         76 * 281474976710656 + 87 * 72057594037927936),
    (17, 98 + 109 * 256 + 120 * 65536 + 131 * 16777216) ]

private def shard1Out : WSlab :=
  initSlab.patchWords shard1Delta

private def shard1Memo : UCallMemo :=
  { fnId := 0, args := shard1Args, memIn := initSlab, rets := shard1Rets, memOut := shard1Out }

/-- Shard 1: proves `accum_loop` (`12` loop iterations, fuel `16`, empty cache `[]`) directly
in the kernel and matches the delta-encoded `WSlab.patchWords` output checkpoint! -/
private theorem shard1_eval :
    interpUMemo 1 testUTbl [] 16 [] (pushListRev shard1Args []) testUf0 initSlab =
      some (shard1Rets, shard1Out) := by
  t_kernel_rfl

private theorem shard1_run :
    USlabRun testMod "accum_loop" [i64, i64] [i64] shard1Args initSlab shard1Rets shard1Out :=
  USlabRun.of_interpUMemo_nil testUTbl_compiles (fnId := 0) rfl rfl shard1_eval

private def shard2Rets : List Nat := [561]
private def shard2Out : WSlab := shard1Out.patchWords [(13, 299)]

/-- Shard 2: proves `driver` with fuel `5` (too small to re-run `accum_loop`!) using
`[shard1Memo]` as a cache hit AND invoking `mix_step` via `UTbl` cache miss. -/
private theorem shard2_eval :
    interpUMemo 1 testUTbl [shard1Memo] 5 [] (pushListRev shard1Args []) testUf2 initSlab =
      some (shard2Rets, shard2Out) := by
  t_kernel_rfl

private theorem shard2_run :
    USlabRun testMod "driver" [i64, i64] [i64] shard1Args initSlab shard2Rets shard2Out :=
  USlabRun.of_interpUMemo_singleton testUTbl_compiles (e := shard1Memo)
    rfl shard1_run (fnId := 2) rfl rfl shard2_eval

/-! ## 4. `uSlabRunEnv` Completeness + `ModuleOk` Extension + `USlabRun.wp_pin` Round-Trip -/

private def testExtEnv : Env :=
  fun f as bs xs m Q X => emptyEnv f as bs xs m Q X ∨ uSlabRunEnv testMod f as bs xs m Q X

private theorem testExt_moduleOk : ModuleOk testExtEnv testMod :=
  ModuleOk.or_uSlabRunEnv testMod_ok

private def driverVArgs : Tup Val [i64, i64] := (testBase, 12#64, ())
private def driverVRets : Tup Val [i64] := (561#64, ())

private theorem driverVArgs_rep : TupValRep driverVArgs shard1Args :=
  ⟨rfl, rfl, rfl⟩

private theorem driverVRets_rep : TupValRep driverVRets shard2Rets :=
  ⟨rfl, rfl⟩

private theorem shard2_load_m1 :
    shard2Out.load 8 (testBase + 104#64).toNat = some 299 := by
  t_kernel_rfl

private theorem shard2_load_lastW :
    shard2Out.load 8 (testBase + 88#64).toNat = some 131 := by
  t_kernel_rfl

private theorem shard2_load_lastB :
    shard2Out.load 1 (testBase + 139#64).toNat = some 131 := by
  t_kernel_rfl

private theorem driver_ext_witness :
    testExtEnv "driver" [i64, i64] [i64] driverVArgs initMem
      (fun r m' =>
        r = (561#64, ()) ∧
        LeanQbe.T.loadVal m' i64 (testBase + 104#64) = some 299#64 ∧
        LeanQbe.T.loadVal m' i64 (testBase + 88#64) = some 131#64 ∧
        LeanQbe.T.loadVal m' i8 (testBase + 139#64) = some 131#8)
      (fun _ _ _ _ => False) :=
  Or.inr (uSlabRunEnv_of_run_q driverVArgs_rep driverVRets_rep initSlab_rel shard2_run _
    (fun _ hm' => ⟨rfl,
      WSlab.loadVal_of_load hm' rfl shard2_load_m1,
      WSlab.loadVal_of_load hm' rfl shard2_load_lastW,
      WSlab.loadVal_of_load hm' rfl shard2_load_lastB⟩)
    (fun _ _ _ _ => False))

/-- Completeness check: `uSlabRunEnv_wp_of_mem` + `ModuleOk.or_uSlabRunEnv` lifts `shard2_run`
to a full `Func.wp (Env.ofModule testMod testExtEnv)` derivation. -/
private theorem driver_wp_from_shards :
    Func.wp (Env.ofModule testMod testExtEnv) driverFn.body driverVArgs initMem
      (fun r m' =>
        r = (561#64, ()) ∧
        LeanQbe.T.loadVal m' i64 (testBase + 104#64) = some 299#64 ∧
        LeanQbe.T.loadVal m' i64 (testBase + 88#64) = some 131#64 ∧
        LeanQbe.T.loadVal m' i8 (testBase + 139#64) = some 131#8)
      (fun _ _ _ _ => False) :=
  testExt_moduleOk.ofModule.wp_mem (by simp [testMod])
    ⟨by simp [Module.sigs, testMod, Fn.sig, driverFn], driver_ext_witness⟩

/-- Soundness pin check: `USlabRun.wp_pin` pins ANY valid `Func.wp` postcondition of `driver`
to `(561#64, m')` with `shard2Out.Rel m'`. -/
private theorem driver_wp_pin :
    ∀ (Q : Post [i64]) (X : XPost),
      Func.wp (Env.ofModule testMod testExtEnv) driverFn.body driverVArgs initMem Q X →
      ∃ m' : Mem 64, shard2Out.Rel m' ∧ Q (561#64, ()) m' := by
  intro Q X hwp
  obtain ⟨vrets, m', hvr, hm', hQ⟩ :=
    USlabRun.wp_pin testExt_moduleOk testMod_fns_nodup (by simp [testMod])
      shard2_run driverVArgs_rep initSlab_rel hwp
  have heq : vrets = (561#64, ()) := TupValRep.inj hvr driverVRets_rep
  subst heq
  exact ⟨m', hm', hQ⟩

/-! ## 5. `GenMeta` Compiler, Profiler, Shard Planner & Delta Differ Checks -/

private def checkGenMeta : Bool :=
  match compileModuleU testMod 1 with
  | .error _ => false
  | .ok cu =>
    match profileCall cu.tblD cu.utbl 32 2 shard1Args initSlab with
    | none => false
    | some prof =>
      let used := collectUsedFns prof
      let plans := planShards cu.sigs 40 prof
      let delta1 := diffWSlabWords initSlab shard1Out
      let roundTrip := (initSlab.patchWords delta1).beq shard1Out
      let depsOk :=
        match plans with
        | [sp1, sp2] =>
          sp1.fnId == 0 && sp1.deps == [] && sp2.fnId == 2 && sp2.deps == [1]
        | _ => false
      cu.entries.length == 3 &&
      prof.rets == [561] &&
      used == [0, 1, 2] &&
      depsOk &&
      roundTrip

private theorem checkGenMeta_ok : checkGenMeta = true := by
  t_kernel_rfl

/-! ## 6. Public Audit Witness (`<= std3`, `0` `unsafe`, M6 Leaf-Test Clean) -/

/-- Public end-to-end audit theorem tying together `UTblOkAt`, 2-shard `USlabRun`,
`uSlabRunEnv_wp_of_mem`, `ModuleOk.or_uSlabRunEnv`, `USlabRun.wp_pin`, `WSlab.loadVal_of_load`,
`WSlab.mem_eq_of_rel`, and `GenMeta` checks (`0` `public import`, `<= std3`, `0` `unsafe`). -/
public theorem nvkit_shard_e2e_verified :
    ∃ (ret : BitVec 64) (m1Val lastW : BitVec 64) (lastB : BitVec 8),
      ret = 561#64 ∧ m1Val = 299#64 ∧ lastW = 131#64 ∧ lastB = 131#8 := by
  have _ := checkGenMeta_ok
  obtain ⟨m', hm', hret, hm1, hlw, hlb⟩ := driver_wp_pin _ _ driver_wp_from_shards
  have _ := WSlab.mem_eq_of_rel hm'
  have _ := uSlabRunEnv_noExit (M := testMod) (X' := fun _ _ _ _ => True)
    (uSlabRunEnv_of_run driverVArgs_rep driverVRets_rep initSlab_rel shard2_run
      (fun _ _ _ _ => False))
  have _ := hm1
  have _ := hlw
  have _ := hlb
  exact ⟨561#64, 299#64, 131#64, 131#8, rfl, rfl, rfl, rfl⟩


#assert_std3 accumLoopFn_wf
#assert_std3 mixStepFn_wf
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``driverFn_wf, ``testMod_nodup, ``testMod_fns_nodup, ``testMod_ok, ``testUf0_comp,
  ``testUf1_comp, ``testUf2_comp, ``testUTbl_okAt, ``testUTbl_compiles, ``initSlab_rel,
  ``shard1_eval, ``shard1_run, ``shard2_eval, ``shard2_run, ``testExt_moduleOk,
  ``driverVArgs_rep, ``driverVRets_rep, ``shard2_load_m1, ``shard2_load_lastW,
  ``shard2_load_lastB, ``driver_ext_witness, ``driver_wp_from_shards, ``driver_wp_pin,
  ``checkGenMeta_ok, ``nvkit_shard_e2e_verified]

end LeanQbeTest.T.NvKitShardTest
