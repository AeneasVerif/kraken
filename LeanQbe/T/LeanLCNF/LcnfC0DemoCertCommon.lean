/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ExampleCertCommonKit
public import LeanQbe.T.LeanLCNF.LcnfC0ArrayDemoProof
public import LeanQbe.T.LeanLCNF.LcnfC0LoopDemoProof

/-!
# Shared Arch-Free Demo Runners for `ArrayDemo` & `FactLoop` (`LcnfC0DemoCertCommon`)

Target-generic (`0` ISA imports, `0` `MainHints`/`Spill`/`Live`, `<= std3`) concrete `BenchAbi`
machine-execution proofs factored out of the `{Amd64,Arm64}/LcnfC0{Array,Loop}DemoCert*` pairs,
delegating generic `BenchAbi` execution wrappers to `Examples.ExampleCertCommonKit`:

1. **`ArrayDemo`**: `arrayDemo_mem_tf0/1/2` and `arrayDemo_{arrayPushSetGet,baPushSetGet,
   baCowSetGet_shared}_run_of_abi`.
2. **`FactLoop`**: `factLoop_factStr_{prog,linked}_mem`, `loopRtBytes_len`, and
   `factLoop_fact25_run_of_abi`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Examples.ExampleCertCommonKit
open Runtime.Spec Runtime.Spec.Containers Runtime.Spec.Strings Runtime.Proofs.Lib

/-! ## 1. `ArrayDemo` Concrete `BenchAbi` Runners -/

theorem arrayDemo_mem_tf0 :
    arrayDemoTfs.tf_0.toFn ∈ (lcnfProgMod arrayDemoTfs).fns := by
  rw [arrayDemoProgMod_fns_eq]; exact List.mem_cons_self

theorem arrayDemo_mem_tf1 :
    arrayDemoTfs.tf_1.toFn ∈ (lcnfProgMod arrayDemoTfs).fns := by
  rw [arrayDemoProgMod_fns_eq]; simp

theorem arrayDemo_mem_tf2 :
    arrayDemoTfs.tf_2.toFn ∈ (lcnfProgMod arrayDemoTfs).fns := by
  rw [arrayDemoProgMod_fns_eq]; simp

/-- Shared `BenchAbi` concrete execution proof for `ArrayDemo.arrayPushSetGet (10, 20, 42)`. -/
theorem arrayDemo_arrayPushSetGet_run_of_abi (A : BenchmarkCertKit.BenchAbi) {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl arrayDemoLinkedMod [] rtExitSyms 64 maxB)
    (hfn : A.T.FnSpec cert.host arrayDemoArrName arrayPushSetGetSpec
      (cert.bound arrayDemoArrName) 64)
    (hb : maxB ≤ A.maxStack) (hm64 : 65536 ≤ A.maxMem)
    (hargs : (A.T.toIsa.assignArgs [i64, i64, i64, i64]).isSome = true) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = boxNat 62 ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m') ⋆
          A.initExitFrame (cert.bound arrayDemoArrName) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (as := [i64, i64, i64, i64])
          (cert.bound arrayDemoArrName) arrayRtBytes
          (arrayRtBase, boxNat 10, boxNat 20, boxNat 42, ()))
        (A.T.mach.labelAddr cert.host arrayDemoArrName)) := by
  let P : Mem 64 → Prop := fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m'
  let Q : Post [i64] := fun r m' => r = (boxNat 62, ()) ∧ P m'
  have hrem : arrAllocBytes 4 ≤ arrayRtState.rem := by
    unfold RtC0State.rem
    simp only [arrayRtState, initRtC0State, arrayRtBase, arrayRtWorkCap, arrayRtRem]
    decide
  have hspec : arrayPushSetGetSpec (arrayRtBase, boxNat 10, boxNat 20, boxNat 42, ())
      (arrayRtBytes.At 0x1000#64) Q (fun _ _ _ _ => False) :=
    ⟨10, 20, 42, arrayRtState, emp, rfl, rfl, rfl, by decide, by decide, by decide,
      Or.inr hrem, by rw [sep_emp]; exact arrayRtBytes_ok.2,
      fun st' m' _ _ hm' => by rw [sep_emp] at hm'; exact ⟨rfl, st', hm'⟩⟩
  exact abi_run_ret1_sep_i64_mem A cert hfn arrayRtBytes
    (arrayRtBase, boxNat 10, boxNat 20, boxNat 42, ()) (boxNat 62) P
    (Nat.le_trans (by rw [arrayRtBytes_ok.1]; decide) hm64) hb hargs hspec (fun _ _ h => h)

/-- Shared `BenchAbi` concrete execution proof for `ArrayDemo.baPushSetGet (4, 10, 20, 42)`. -/
theorem arrayDemo_baPushSetGet_run_of_abi (A : BenchmarkCertKit.BenchAbi) {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl arrayDemoLinkedMod [] rtExitSyms 64 maxB)
    (hfn : A.T.FnSpec cert.host arrayDemoBaName baPushSetGetSpec
      (cert.bound arrayDemoBaName) 64)
    (hb : maxB ≤ A.maxStack) (hm64 : 65536 ≤ A.maxMem)
    (hargs : (A.T.toIsa.assignArgs [i64, i64, i8, i8, i8]).isSome = true)
    (h8 : ∀ v' s', A.T.RetsIn (bs := [i8]) (v', ()) s' → (A.retGpr s').setWidth 8 = v') :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧
        (A.retGpr (A.T.mach.data st)).setWidth 8 = 62#8 ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m') ⋆
          A.initExitFrame (cert.bound arrayDemoBaName) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (as := [i64, i64, i8, i8, i8])
          (cert.bound arrayDemoBaName) arrayRtBytes
          (arrayRtBase, boxNat 4, 10#8, 20#8, 42#8, ()))
        (A.T.mach.labelAddr cert.host arrayDemoBaName)) := by
  let P : Mem 64 → Prop := fun m' => ∃ st' : RtC0State, rtC0Inv arrayRtBase st' m'
  let Q : Post [i8] := fun r m' => r = (62#8, ()) ∧ P m'
  have hrem : baAllocBytes 4 ≤ arrayRtState.rem := by
    unfold RtC0State.rem
    simp only [arrayRtState, initRtC0State, arrayRtBase, arrayRtWorkCap, arrayRtRem]
    decide
  have hspec : baPushSetGetSpec (arrayRtBase, boxNat 4, 10#8, 20#8, 42#8, ())
      (arrayRtBytes.At 0x1000#64) Q (fun _ _ _ _ => False) :=
    ⟨4, arrayRtState, emp, rfl, by decide, by decide, by decide, Or.inr hrem,
      by rw [sep_emp]; exact arrayRtBytes_ok.2,
      fun st' m' _ _ hm' => by
        rw [sep_emp] at hm'; rw [baPushSetGet_eq]; exact ⟨rfl, st', hm'⟩⟩
  exact abi_run_ret1_sep_i8_mem A cert hfn arrayRtBytes
    (arrayRtBase, boxNat 4, 10#8, 20#8, 42#8, ()) 62#8 P
    (Nat.le_trans (by rw [arrayRtBytes_ok.1]; decide) hm64) hb hargs h8 hspec (fun _ _ h => h)

/-- Shared `BenchAbi` concrete execution proof for shared `rc = 2` `ArrayDemo.baCowSetGet`. -/
theorem arrayDemo_baCowSetGet_shared_run_of_abi (A : BenchmarkCertKit.BenchAbi) {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl arrayDemoLinkedMod [] rtExitSyms 64 maxB)
    (hfn : A.T.FnSpec cert.host arrayDemoBaCowName baCowSetGetSpec
      (cert.bound arrayDemoBaCowName) 64)
    (hb : maxB ≤ A.maxStack) (hm64 : 65536 ≤ A.maxMem)
    (hargs : (A.T.toIsa.assignArgs [i64, i64, i8]).isSome = true)
    (h8 : ∀ v' s', A.T.RetsIn (bs := [i8]) (v', ()) s' → (A.retGpr s').setWidth 8 = v') :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧
        (A.retGpr (A.T.mach.data st)).setWidth 8 = 62#8 ∧
        (A.T.mach.mem (A.T.mach.data st) =⋆
          (fun m' => ∃ st' : RtC0State,
            (rtC0Inv arrayRtBase st' ⋆ lcnfObjMem sharedBaObjAfter) m') ⋆
          A.initExitFrame (cert.bound arrayDemoBaCowName) ⋆ emp))
      (A.T.mach.mkState (A.init.initState (as := [i64, i64, i8])
          (cert.bound arrayDemoBaCowName) arrayCowBytes
          (arrayRtBase, sharedBaAddr, 42#8, ()))
        (A.T.mach.labelAddr cert.host arrayDemoBaCowName)) := by
  let P : Mem 64 → Prop := fun m' =>
    ∃ st' : RtC0State, (rtC0Inv arrayRtBase st' ⋆ lcnfObjMem sharedBaObjAfter) m'
  let Q : Post [i8] := fun r m' => r = (62#8, ()) ∧ P m'
  have hrem : baAllocBytes sharedBaObj.cap ≤ arrayRtState.rem := by
    unfold RtC0State.rem
    simp only [arrayRtState, initRtC0State, arrayRtBase, arrayRtWorkCap, arrayRtRem, sharedBaObj,
      mkBaObj]
    decide
  have hspec : baCowSetGetSpec (arrayRtBase, sharedBaAddr, 42#8, ())
      (arrayCowBytes.At 0x1000#64) Q (fun _ _ _ _ => False) := by
    refine ⟨arrayRtState, sharedBaObj, 10, 20, [], emp, rfl, sharedBaObj_canon, rfl, by decide,
      fun _ => Or.inr hrem, by rw [sep_emp]; exact arrayCowBytes_ok.2, ?_⟩
    dsimp only
    intro st' m' _ _ hm'
    rw [sep_emp] at hm'
    have hne : sharedBaObj.rc ≠ 1#32 := by decide
    have hdec : sharedBaObj.withRc (decNonExclRc sharedBaObj.rc) = sharedBaObjAfter := by
      simp [sharedBaObj, sharedBaObjAfter, mkBaObj, LcnfObj.withRc, decNonExclRc]
    rw [ite_eq_right hne, hdec] at hm'
    exact ⟨rfl, st', hm'⟩
  exact abi_run_ret1_sep_i8_mem A cert hfn arrayCowBytes
    (arrayRtBase, sharedBaAddr, 42#8, ()) 62#8 P
    (Nat.le_trans (by rw [arrayCowBytes_ok.1]; decide) hm64) hb hargs h8 hspec (fun _ _ h => h)

/-! ## 2. `FactLoop` Concrete `BenchAbi` Runner -/

theorem factLoop_factStr_prog_mem :
    factLoopTfs.tf_1.toFn ∈ (lcnfProgMod factLoopTfs).fns := by
  simp [lcnfProgMod, factLoopTfs, Frontend.C0.tflatFnsToFns]

theorem factLoop_factStr_linked_mem :
    factLoopTfs.tf_1.toFn ∈ factLoopLinkedMod.fns :=
  List.mem_append_right _ factLoop_factStr_prog_mem

theorem loopRtBytes_len : loopRtBytes.length = 36056 := by
  simp only [loopRtBytes, List.length_append, bytes64_length, List.length_replicate,
    loopRtState.extraLen, loopRtState.globalsLen, loopRtState.freeListLen, loopRtState.workLen,
    rtExtraSlots, rtGlobalSlots, rtNumClasses, loopRem,
    loopScrLimbs, loopScrCap]
  dsimp [nvBnHdrWords]
  decide

/-- Shared `BenchAbi` concrete execution proof for `FactLoop.factStr (boxNat 25)` returning
`fact25Bytes` (`"15511210043330985984000000"`) after `1044480` zero-padding bytes at `0x1000#64`. -/
theorem factLoop_fact25_run_of_abi (A : BenchmarkCertKit.BenchAbi) {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl factLoopLinkedMod [] rtExitSyms 64 maxB)
    (hfn : A.T.FnSpec cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"
      (factLoopEnv "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" [i64, i64] [i64])
      (cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr") 64)
    (hb : cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" ≤ A.maxStack)
    (hm : 1044480 + loopRtBytes.length ≤ A.maxMem) :
    let b := cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"
    let args : Tup Val [i64, i64] := (loopRtBase, boxNat 25, ())
    let padBytes := List.replicate 1044480 (0 : UInt8)
    let s0 := A.init.initState b (padBytes ++ loopRtBytes) args
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        ∃ (s : BitVec 64) (st' : RtC0State) (objs' : List LcnfObj)
          (scrLimbs' : List (BitVec 64)) (m' : Mem 64),
          A.retGpr (A.T.mach.data st) = s ∧
          s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
          st'.PreservesMeta loopRtState ∧ st'.rem ≤ loopRtState.rem ∧
          StrCanon (mkStrObj s 1#32 27 fact25Bytes 26) ∧
          (rtC0Inv loopRtBase st' ⋆
            lcnfObjMem (mkStrObj s 1#32 27 fact25Bytes 26) ⋆
            lcnfHeap objs' ⋆
            cell64 (loopRtBase + 33672#64) loopScr ⋆
            cell64 (loopRtBase + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
            array64 loopScr scrLimbs') m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆ Eq m' ⋆
            A.initExitFrame b ⋆
            region 0x1000#64 1044480))
      (A.T.mach.mkState s0
        (A.T.mach.labelAddr cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr")) := by
  intro b args padBytes s0
  let Q : Post [i64] := fun (s, ()) m' =>
    s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
    ∃ (st' : RtC0State) (objs' : List LcnfObj) (scrLimbs' : List (BitVec 64)),
      st'.PreservesMeta loopRtState ∧ st'.rem ≤ loopRtState.rem ∧
      StrCanon (mkStrObj s 1#32 27 fact25Bytes 26) ∧
      (rtC0Inv loopRtBase st' ⋆
        lcnfObjMem (mkStrObj s 1#32 27 fact25Bytes 26) ⋆
        lcnfHeap objs' ⋆
        cell64 (loopRtBase + 33672#64) loopScr ⋆
        cell64 (loopRtBase + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆
        array64 loopScr scrLimbs') m'
  have hspec :
      factLoopEnv "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" [i64, i64] [i64]
        args loopRtMem Q (fun _ _ _ _ => False) :=
    fact25_str_spec Q (fun _ _ _ _ => False) fun s st' objs' scrLimbs' m' hs0 hs8 hpr hrem hcan
        hm' =>
      ⟨hs0, hs8, st', objs', scrLimbs', hpr, hrem, hcan, hm'⟩
  have hrun := abi_padRt_of_returns A cert.host hfn args hb hm
    (by rw [loopRtBytes_len]; decide) (A.assignArgs_i64 2 (by decide))
    (by decide : (0x1000#64 : BitVec 64) + BitVec.ofNat 64 1044480 = loopRtBase) rfl hspec
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, m', ⟨hs0, hs8, st', objs', scrLimbs', hpr, hrem, hcan, hm'⟩, hmMem⟩
  exact ⟨hpc, A.retGpr (A.T.mach.data st), st', objs', scrLimbs', m',
    rfl, hs0, hs8, hpr, hrem, hcan, hm', hmMem⟩

end LeanQbe.T.LeanLCNF
