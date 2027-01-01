module

public import LeanQbe.T.Amd64.LcnfC0RecDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0TreeDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0LoopDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0ArrayDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0MutRecDemoCertX64

/-!
# Lean LCNF C0 X64 Demo Certificates (`Claims/X64/LcnfRuntime.lean`)

**Assurance Level:** **Assembly** (demo `FnSpec` and runs at fixed `cert.host`; `step1` over
directives; `80`-fn runtime & composed E2E live in `Claims/X64/LcnfRuntimeCore.lean`).

## Plain-English Claim
**5 hand-proved demos (`cert.host`):** `recDemoX64_listSum_fnSpec` (`_run`), `treeDemoX64_*`,
`factLoopX64_factStr_fnSpec`, `arrayDemoX64_fnSpecs`, `mutRecDemoX64_fnSpecs` (`_run`).

## Trusted Definitions (TCB)
* LCNF demo specs (`listSumSpec`, `treeSumSpec`, `factStrSpec`, `arrayPushSetGetSpec`,
  `baCowSetGetSpec`, `roseSumSpec`) and Kraken x86-64 (`x64Target`, `x64Init`, `Host`, `step1`).

## Explicit Non-Claims / Known Gaps
* **Demos at fixed `cert.host`**: the `5` hand-proved demos (and `3` runs, `rt = 0#64`, `0` heap
  allocation) bypass `Perceus`/`LowerSound`; pipeline certs live in `T.Amd64.LcnfC0E2ECertX64`.
* Kraken directives (not byte-fetching `stepB`); `lcnf_of_lean!` is out-of-kernel, `3` float ops
  stay external, `.recBudgetSCC` bounds finite depth, and C `lcnf_rt_init` is unverified.
* Only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.LcnfRuntime

open Std.ExtHashMap
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

public section

section KeyDefinitions
/-- `listSumSpec D`: returns `boxNat (RecDemo.listSum xs)` preserving `listNatAt p xs ⋆ R`. -/
public theorem listSumSpec_def (D : Nat) :
    listSumSpec D = fun (_rt, p, ()) m Q _ => ∃ (xs : List Nat) (R : Mem 64 → Prop),
      xs.length ≤ D ∧ RecDemo.listSum xs < 2 ^ 63 ∧ (listNatAt p xs ⋆ R) m ∧
      Q (boxNat (RecDemo.listSum xs), ()) m := rfl
/-- `treeSumSpec D` & `treeSizeSpec D`: return boxed `treeSum t` / `treeSize t` preserving tree. -/
public theorem treeDemoSpecs_def (D : Nat) :
    treeSumSpec D = (fun (_rt, p, ()) m Q _ => ∃ (t : TreeDemo.Tree) (R : Mem 64 → Prop),
      t.depth ≤ D ∧ TreeDemo.treeSum t < 2 ^ 63 ∧ (treeNatAt p t ⋆ R) m ∧
      Q (boxNat (TreeDemo.treeSum t), ()) m) ∧
    treeSizeSpec D = (fun (_rt, p, ()) m Q _ => ∃ (t : TreeDemo.Tree) (R : Mem 64 → Prop),
      t.depth ≤ D ∧ TreeDemo.treeSize t < 2 ^ 63 ∧ (treeNatAt p t ⋆ R) m ∧
      Q (boxNat (TreeDemo.treeSize t), ()) m) := ⟨rfl, rfl⟩
/-- `factLoopEnv` on `"l_LeanQbe_T_LeanLCNF_FactLoop_factStr"` reduces to `factStrSpec`. -/
public theorem factLoopEnv_factStr_iff (xs : Tup Val [i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) :
    factLoopEnv "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" [i64, i64] [i64] xs m Q X ↔
      factStrSpec xs m Q X := by
  have hmem : ("l_LeanQbe_T_LeanLCNF_FactLoop_factStr" ∈ rtCoreFnNames) = false := by decide
  simp [factLoopEnv, factLoopProgEnv, hmem]
/-- `factStrSpec`: computes `FactLoop.factAcc k 1` and returns decimal `String` object `sObj`. -/
public theorem factStrSpec_def :
    factStrSpec = fun (rt, n, ()) m Q _X =>
      ∃ st scr scrLimbs k R, let resVal := FactLoop.factAcc k 1; k < 2 ^ 63 ∧ n = boxNat k ∧
        BigNumRtWf rt st scr scrLimbs ∧ 2 ≤ st.workCap ∧
        2 * (1 + limbLenNat resVal) + 2 ≤ scrLimbs.length ∧ limbLenNat resVal ≤ mpzMaxLimbs ∧
        (resVal < 2 ^ 63 ∨ limbLenNat resVal = 2) ∧ k * mpzAllocBytes (limbLenNat resVal) +
          (mpzAllocBytes 2 + sarrayAllocBytes 40 + strAllocBytes 41) ≤ st.rem ∧
        (bigNumRtInv rt st scr scrLimbs ⋆ R) m ∧
        ∀ s st' objs' scrLimbs' m', s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st →
          st'.rem ≤ st.rem → have dec := natToDecimalBytes resVal;
          have sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length; StrCanon sObj →
          (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs' ⋆ cell64 (rt + 33672#64) scr ⋆
            cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs'.length) ⋆ array64 scr scrLimbs' ⋆
            R) m' → Q (s, ()) m' := rfl
/-- `arrayPushSetGetSpec` & `baPushSetGetSpec`: match functional Lean `ArrayDemo` specs. -/
public theorem arrayPushSetGetSpec_def :
    arrayPushSetGetSpec = fun (rt, a, b, c, ()) m Q _ =>
      ∃ (aVal bVal cVal : Nat) (st : RtC0State) (R : Mem 64 → Prop),
        a = boxNat aVal ∧ b = boxNat bVal ∧ c = boxNat cVal ∧ aVal < 2 ^ 63 ∧
        cVal + bVal < 2 ^ 63 ∧ 1 ≤ st.workCap ∧
        (st.hasFree (arrAllocBytes 4) ∨ arrAllocBytes 4 ≤ st.rem) ∧ (rtC0Inv rt st ⋆ R) m ∧
        ∀ (st' : RtC0State) (m' : Mem 64), st'.PreservesMeta st → st'.rem ≤ st.rem →
          (rtC0Inv rt st' ⋆ R) m' → Q (boxNat (ArrayDemo.arrayPushSetGet aVal bVal cVal), ()) m' :=
  rfl
/-- `baCowSetGetSpec`: tests exclusive (`rc = 1#32`) vs shared (`rc ≥ 2`) copy-on-write mutation. -/
public theorem baCowSetGetSpec_def :
    baCowSetGetSpec = fun (rt, ba, v, ()) m Q _ =>
      ∃ (st : RtC0State) (baObj : LcnfObj) (b0 b1 : UInt8) (rest : List UInt8)
        (R : Mem 64 → Prop), baObj.addr = ba ∧ BaCanon baObj ∧
        baObj.scalarData = b0 :: b1 :: rest ∧ 1 ≤ st.workCap ∧
        (baObj.rc ≠ 1#32 → st.hasFree (baAllocBytes baObj.cap) ∨
          baAllocBytes baObj.cap ≤ st.rem) ∧ (rtC0Inv rt st ⋆ lcnfObjMem baObj ⋆ R) m ∧
        let oldKeep := if baObj.rc = 1#32 then emp
          else lcnfObjMem (baObj.withRc (decNonExclRc baObj.rc))
        ∀ (st' : RtC0State) (m' : Mem 64), st'.PreservesMeta st → st'.rem ≤ st.rem →
          (rtC0Inv rt st' ⋆ oldKeep ⋆ R) m' → Q (v + b1.toBitVec, ()) m' := rfl
/-- `roseSumSpec D` & `forestSumSpec D`: mutual recursion returns boxed rose/forest sums. -/
public theorem mutRecDemoSpecs_def (D : Nat) :
    roseSumSpec D = (fun (_rt, p, ()) m Q _ => ∃ (r : MutRecDemo.Rose) (R : Mem 64 → Prop),
      MutRecDemo.roseDepth r ≤ D ∧ MutRecDemo.roseSum r < 2 ^ 63 ∧ (roseNatAt p r ⋆ R) m ∧
      Q (boxNat (MutRecDemo.roseSum r), ()) m) ∧
    forestSumSpec D = (fun (_rt, p, ()) m Q _ => ∃ (f : MutRecDemo.Forest) (R : Mem 64 → Prop),
      MutRecDemo.forestDepth f ≤ D ∧ MutRecDemo.forestSum f < 2 ^ 63 ∧ (forestNatAt p f ⋆ R) m ∧
      Q (boxNat (MutRecDemo.forestSum f), ()) m) := ⟨rfl, rfl⟩
end KeyDefinitions

/-- Demo 1 (`RecDemo`): `FnSpec` for recursive `RecDemo.listSum` (`81` linked fns). -/
theorem recDemoX64_listSum_fnSpec :
    x64Target.Defined recDemoX64Cert.host recDemoListSumName ∧
      x64Target.FnSpec recDemoX64Cert.host recDemoListSumName (listSumSpec recDemoDepthBudget)
        (recDemoX64Cert.bound recDemoListSumName) 64 := LeanQbe.T.Amd64.recDemoX64_listSum_fnSpec
/-- Demo 1 concrete trace: `RecDemo.listSum [10, 20, 30] = boxNat 60` (`121#64`). -/
theorem recDemoX64_listSum_10_20_30_run :
    letI : Host := recDemoX64Cert.host
    Eventually (step1 recDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = boxNat 60)
      ⟨x64Init.initState (as := [i64, i64]) (recDemoX64Cert.bound recDemoListSumName)
          recList3Bytes (0#64, 0x1000#64, ()), Labels.label! recDemoListSumName⟩ :=
  LeanQbe.T.Amd64.recDemoX64_listSum_10_20_30_run
/-- Demo 2 (`TreeDemo`): `FnSpec` for two-branch `TreeDemo.{treeSum, treeSize}` (`82` fns). -/
theorem treeDemoX64_treeSum_fnSpec :
    (x64Target.Defined treeDemoX64Cert.host treeDemoSumName ∧
      x64Target.FnSpec treeDemoX64Cert.host treeDemoSumName (treeSumSpec treeDemoDepthBudget)
        (treeDemoX64Cert.bound treeDemoSumName) 64) ∧
    (x64Target.Defined treeDemoX64Cert.host treeDemoSizeName ∧
      x64Target.FnSpec treeDemoX64Cert.host treeDemoSizeName (treeSizeSpec treeDemoDepthBudget)
        (treeDemoX64Cert.bound treeDemoSizeName) 64) :=
  ⟨LeanQbe.T.Amd64.treeDemoX64_treeSum_fnSpec, LeanQbe.T.Amd64.treeDemoX64_treeSize_fnSpec⟩
/-- Demo 2 concrete trace: `TreeDemo.treeSum sampleTree = boxNat 65`. -/
theorem treeDemoX64_treeSum_sample_run :
    letI : Host := treeDemoX64Cert.host
    Eventually (step1 treeDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = boxNat 65)
      ⟨x64Init.initState (as := [i64, i64]) (treeDemoX64Cert.bound treeDemoSumName)
          sampleTreeBytes (0#64, 0x1000#64, ()), Labels.label! treeDemoSumName⟩ :=
  LeanQbe.T.Amd64.treeDemoX64_treeSum_sample_run
/-- Demo 3 (`LoopDemo`): `FnSpec` for loop-compiled `FactLoop.factStr`. -/
theorem factLoopX64_factStr_fnSpec :
    x64Target.Defined factLoopX64Cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" ∧
      x64Target.FnSpec factLoopX64Cert.host "l_LeanQbe_T_LeanLCNF_FactLoop_factStr"
        (factLoopEnv "l_LeanQbe_T_LeanLCNF_FactLoop_factStr" [i64, i64] [i64])
        (factLoopX64Cert.bound "l_LeanQbe_T_LeanLCNF_FactLoop_factStr") 64 :=
  LeanQbe.T.Amd64.factLoopX64_factStr_fnSpec
/-- Demo 4 (`ArrayDemo`): `FnSpec` for COW `Array` / `ByteArray` operations (`83` linked fns). -/
theorem arrayDemoX64_fnSpecs :
    (x64Target.Defined arrayDemoX64Cert.host arrayDemoArrName ∧
      x64Target.FnSpec arrayDemoX64Cert.host arrayDemoArrName arrayPushSetGetSpec
        (arrayDemoX64Cert.bound arrayDemoArrName) 64) ∧
    (x64Target.Defined arrayDemoX64Cert.host arrayDemoBaName ∧
      x64Target.FnSpec arrayDemoX64Cert.host arrayDemoBaName baPushSetGetSpec
        (arrayDemoX64Cert.bound arrayDemoBaName) 64) ∧
    (x64Target.Defined arrayDemoX64Cert.host arrayDemoBaCowName ∧
      x64Target.FnSpec arrayDemoX64Cert.host arrayDemoBaCowName baCowSetGetSpec
        (arrayDemoX64Cert.bound arrayDemoBaCowName) 64) :=
  ⟨LeanQbe.T.Amd64.arrayDemoX64_arrayPushSetGet_fnSpec,
   LeanQbe.T.Amd64.arrayDemoX64_baPushSetGet_fnSpec,
   LeanQbe.T.Amd64.arrayDemoX64_baCowSetGet_fnSpec⟩
/-- Demo 5 (`MutRecDemo`): `FnSpec` for mutually recursive `roseSum` / `forestSum`. -/
theorem mutRecDemoX64_fnSpecs :
    (x64Target.Defined mutRecDemoX64Cert.host mutRecDemoRoseName ∧
      x64Target.FnSpec mutRecDemoX64Cert.host mutRecDemoRoseName
        (roseSumSpec mutRecDemoDepthBudget) (mutRecDemoX64Cert.bound mutRecDemoRoseName) 64) ∧
    (x64Target.Defined mutRecDemoX64Cert.host mutRecDemoForestName ∧
      x64Target.FnSpec mutRecDemoX64Cert.host mutRecDemoForestName
        (forestSumSpec mutRecDemoDepthBudget)
        (mutRecDemoX64Cert.bound mutRecDemoForestName) 64) :=
  ⟨LeanQbe.T.Amd64.mutRecDemoX64_roseSum_fnSpec, LeanQbe.T.Amd64.mutRecDemoX64_forestSum_fnSpec⟩
/-- Demo 5 concrete trace: `MutRecDemo.roseSum sampleRose = boxNat 90`. -/
theorem mutRecDemoX64_roseSum_sample_run :
    letI : Host := mutRecDemoX64Cert.host
    Eventually (step1 mutRecDemoX64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = boxNat 90)
      ⟨x64Init.initState (as := [i64, i64]) (mutRecDemoX64Cert.bound mutRecDemoRoseName)
          sampleRoseBytes (0#64, 0x1000#64, ()), Labels.label! mutRecDemoRoseName⟩ :=
  LeanQbe.T.Amd64.mutRecDemoX64_roseSum_sample_run

end

/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.listSumSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms listSumSpec_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.treeDemoSpecs_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms treeDemoSpecs_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.factLoopEnv_factStr_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms factLoopEnv_factStr_iff
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.factStrSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms factStrSpec_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.arrayPushSetGetSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arrayPushSetGetSpec_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.baCowSetGetSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms baCowSetGetSpec_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.mutRecDemoSpecs_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mutRecDemoSpecs_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.recDemoX64_listSum_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms recDemoX64_listSum_fnSpec
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.recDemoX64_listSum_10_20_30_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms recDemoX64_listSum_10_20_30_run
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.treeDemoX64_treeSum_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms treeDemoX64_treeSum_fnSpec
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.treeDemoX64_treeSum_sample_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms treeDemoX64_treeSum_sample_run
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.factLoopX64_factStr_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms factLoopX64_factStr_fnSpec
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.arrayDemoX64_fnSpecs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arrayDemoX64_fnSpecs
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.mutRecDemoX64_fnSpecs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mutRecDemoX64_fnSpecs
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.mutRecDemoX64_roseSum_sample_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mutRecDemoX64_roseSum_sample_run

end LeanQbe.Claims.X64.LcnfRuntime
