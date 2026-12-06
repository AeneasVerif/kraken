module

public import LeanQbe.T.Amd64.LcnfC0FullCertX64
public import LeanQbe.T.Amd64.LcnfC0RecDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0TreeDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0LoopDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0ArrayDemoCertX64
public import LeanQbe.T.Amd64.LcnfC0MutRecDemoCertX64
public import LeanQbe.T.LeanLCNF.Sem.E2E

/-!
# Lean LCNF C0 Runtime, Composed E2E & X64 Demo Certificates (`Claims/X64/LcnfRuntime.lean`)

**Assurance Level:** **Assembly** (runtime + composed E2E over ARBITRARY `[hh : Host]` containing
`cert.code` at `k₀`; demo `FnSpec`/runs at fixed `cert.host`; `step1` over directives).

## Plain-English Claim
1. **80-function C0 runtime (`rtC0CoreCert`):** `rtC0CoreCert_bounds_len` (`= 80`),
   `rtC0CoreCert_bounds_le` (`≤ 272 B`); `rtC0Core_{all,alloc,nat_slow,nat_to_str}_fnSpec` hold on
   ANY host containing `rtC0CoreCert.code` (unique labels, `lcnf_panic` defined, `nX = 64`).
2. **Composed first-order E2E (`lean_fn_compiled_x64`):** `perceus_sound_idx` +
   `lowerModule_moduleOk_idx` + `LinkedCert.fnSpec`: any lowered first-order LCNF decl meets
   `encDeclSpec` on ANY host containing the linked `cert.code` (subsumes the acyclic case).
3. **5 hand-proved demos (`cert.host`):** `recDemoX64_listSum_fnSpec` (`_run`), `treeDemoX64_*`,
   `factLoopX64_factStr_fnSpec`, `arrayDemoX64_fnSpecs`, `mutRecDemoX64_fnSpecs` (`_run`).

## Trusted Definitions (TCB)
* LCNF specs (`rtC0CoreEnv`, `lcnfAllocRemSpec`, `lcnfNatSlowSpec`, `lcnfNatToStrSpec`,
  `encDeclSpec`), demo specs, and Kraken x86-64 (`x64Target`, `x64Init`, `Host`, `step1`).

## Explicit Non-Claims / Known Gaps
* **Demos at fixed `cert.host`**: the `5` hand-proved demos (and `3` runs, `rt = 0#64`, `0` heap
  allocation) bypass `Perceus`/`LowerSound`; pipeline certs live in `T.Amd64.LcnfC0E2ECertX64`.
* Kraken directives (not byte-fetching `stepB`); `lcnf_of_lean!` is out-of-kernel, `3` float ops
  stay external, `.recBudgetSCC` bounds finite depth, and C `lcnf_rt_init` is unverified.
* Only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.LcnfRuntime

open Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

public section

section KeyDefinitions
/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl
/-- `x64Target.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid SysV
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly (`≥ nX`). -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ args m Q X, spec args m Q X → ∀ s ra R, x64Target.ArgsIn args s →
        x64Target.frameSpec.raReg s ra → x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ rets m', Q rets m' ∧ x64Target.RetsIn rets st.data ∧
            x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ sym' cs xs m', X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ ra' n' F, nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl
/-- Core runtime slab separation invariant (`rtC0Inv`): extraArgs, globals, freelist, header,
workBuf, small pools, large freelist, and remaining bump region `st.rem`. -/
public theorem rtC0Inv_def (rt : BitVec 64) (st : RtC0State) :
    rtC0Inv rt st = (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff)
        st.globals ⋆ array64 (rt + 33024#64) st.freeList ⋆ LcnfC0Rt.At rt st.hdr ⋆
        array64 st.hdr.s_work st.workBuf ⋆ smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
        largeFreeList st.hdr.s_large_free st.largeNodes ⋆ region st.hdr.s_cur st.rem) := rfl
/-- `lcnfAllocRemSpec`: aligned alloc yields `p ≠ 0` owning `region p (align8 sz)` + `rtC0Inv`. -/
public theorem lcnfAllocRemSpec_def :
    lcnfAllocRemSpec = fun (rt, sz, ()) m Q _ =>
      let bytes := align8 sz.toNat
      ∃ (st : RtC0State) (R : Mem 64 → Prop), sz.toNat ≤ 268435448 ∧ rtMinObjBytes ≤ bytes ∧
        bytes < rtMaxObjBytes ∧ (st.hasFree bytes ∨ bytes ≤ st.rem) ∧ (rtC0Inv rt st ⋆ R) m ∧
        ∀ p st' m', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
          st.rem - bytes ≤ st'.rem → (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m' → Q (p, ()) m' :=
  rfl
/-- `lcnfNatSlowSpec` arithmetic (`op ∈ [1..8, 17]`): big-Nat op obeying `natArithPost`. -/
public theorem lcnfNatSlowSpec_arith {rt op a b : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hop : op.toNat ∈ [1, 2, 3, 4, 5, 6, 7, 8, 17]) :
    lcnfNatSlowSpec (rt, op, a, b, ()) m Q X ↔
      ∃ st scr scrLimbs objs R, BigNumRtWf rt st scr scrLimbs ∧
        (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m ∧
        ∃ aVal bVal, natRep a aVal objs ∧ (op.toNat = 17 ∨ natRep b bVal objs) ∧
          natArithOk op.toNat aVal bVal scrLimbs.length st ∧
          ∀ res st' scrLimbs' objs' m', st'.PreservesMeta st → st'.rem ≤ st.rem →
            BigNumRtWf rt st' scr scrLimbs' → natArithPost op.toNat aVal bVal res objs objs' →
            (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m' := by
  simp [lcnfNatSlowSpec, hop]
/-- `lcnfNatToStrSpec` fast path (`n &&& 1 ≠ 0`): allocates canonical decimal `String` object. -/
public theorem lcnfNatToStrSpec_unboxed {rt n : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hn : (n &&& 1#64) ≠ 0#64) :
    lcnfNatToStrSpec (rt, n, ()) m Q X ↔
      ∃ st val objs R, NatInHeap n val objs ∧ (∀ o ∈ objs, o.Wf) ∧
        (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧ let dec := natToDecimalBytes val
        let bytes := strAllocBytes (dec.length + 1); (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
        ∀ s st' m', s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
          let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
          StrCanon sObj → (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
          Q (s, ()) m' := by simp [lcnfNatToStrSpec, hn]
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

/-- All `80` core LCNF C0 runtime functions have recorded x86-64 stack bounds. -/
theorem rtC0CoreCert_bounds_len : rtC0CoreCert.bounds.length = 80 :=
  LeanQbe.T.Amd64.rtC0CoreCert_bounds_len
/-- Every function in `rtC0CoreCert` has stack bound `≤ 272` bytes. -/
theorem rtC0CoreCert_bounds_le : rtC0CoreCert.bounds.all (fun p => Nat.ble p.2 272) = true :=
  LeanQbe.T.Amd64.rtC0CoreCert_bounds_le
section AnyHostRt
variable [hh : Host] (k₀ : Nat) (hc : rtC0CoreCert.code.IsInfixAt Host.prog k₀)
  (hu : Host.LabelsUnique) (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g)
include hc hu hexits
/-- Legalized `x64Target.Defined` + `FnSpec` across all `80` runtime fns on ANY host `hh`. -/
theorem rtC0Core_all_fnSpec {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    x64Target.Defined hh fn.name ∧
    x64Target.FnSpec hh fn.name
      (legalEnv x64LegalTarget (Env.ofModule rtC0CoreMod rtC0CoreEnv)
        fn.name (x64LegalTarget.legalSig fn.as) (x64LegalTarget.legalSig fn.rs))
      (rtC0CoreCert.bound fn.name) 64 := rtC0Core_all_fnSpec_any rtC0CoreCert hh k₀ hc hu hexits hfn
/-- Unwrapped arbitrary-host `FnSpec` for `lcnf_alloc`. -/
theorem rtC0Core_alloc_fnSpec :
    x64Target.Defined hh "lcnf_alloc" ∧
    x64Target.FnSpec hh "lcnf_alloc" lcnfAllocRemSpec (rtC0CoreCert.bound "lcnf_alloc") 64 :=
  rtC0Core_alloc_fnSpec_any rtC0CoreCert rtC0CoreMod_legalSig hh k₀ hc hu hexits
/-- Unwrapped arbitrary-host `FnSpec` for arbitrary-precision `lcnf_nat_slow`. -/
theorem rtC0Core_nat_slow_fnSpec :
    x64Target.Defined hh "lcnf_nat_slow" ∧
    x64Target.FnSpec hh "lcnf_nat_slow" lcnfNatSlowSpec (rtC0CoreCert.bound "lcnf_nat_slow") 64 :=
  rtC0Core_nat_slow_fnSpec_any rtC0CoreCert rtC0CoreMod_legalSig hh k₀ hc hu hexits
/-- Unwrapped arbitrary-host `FnSpec` for `lcnf_nat_to_str`. -/
theorem rtC0Core_nat_to_str_fnSpec :
    x64Target.Defined hh "lcnf_nat_to_str" ∧
    x64Target.FnSpec hh "lcnf_nat_to_str" lcnfNatToStrSpec
      (rtC0CoreCert.bound "lcnf_nat_to_str") 64 :=
  rtC0Core_nat_to_str_fnSpec_any rtC0CoreCert rtC0CoreMod_legalSig hh k₀ hc hu hexits
end AnyHostRt
/-- Composed first-order E2E (`lean_fn_compiled_loop`, subsumes acyclic): every lowered first-order
LCNF decl `d` linked with the C0 runtime meets `encDeclSpec` on ANY x86-64 host `hh`. -/
theorem lean_fn_compiled_x64 [hh : Host] {L : TargetLayout x64Target} {lt : LegalTarget}
    {hcl : Rega.LabelClean x64Target.toIsa} {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {maxB : Nat} (hfrag : m.inFirstOrderFragment = true) (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true) (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true) {Δp : Nat → PEnv}
    (hp : PModuleOkIdx Δp m) (k : Nat)
    (cert : LinkedCert x64Target L lt hcl (linkLcnfWithRtC0 progTfs false) [] rtExitSyms 64 maxB)
    (k₀ : Nat) (hc : cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, x64Target.Defined hh g)
    (hleg : LegalSigAll lt (linkLcnfWithRtC0 progTfs false).fns)
    {d : LcDecl} (hd : d ∈ m.decls) {tf : Frontend.C0.TFlatFn} (htf : tf ∈ progTfs)
    (hlowD : lowerDecl (firstOrderLEnv m) d = .ok tf)
    {PreP : List PVal → Nat → Nat → Nat → Prop} {PostP : List PVal → PVal → Nat → Nat → Nat → Prop}
    {Δr : Nat → PResEnv} (hresOk : PResOkIdx Δr m)
    (hpre : ∀ pvs rem₀ wr₀ rcr₀, PreP pvs rem₀ wr₀ rcr₀ → ∃ Qp Pr,
      Δp k d.name pvs Qp (fun _ => False) ∧
      Δr k d.name pvs rem₀ wr₀ rcr₀ Pr (fun _ _ _ _ => False) ∧
      (∀ r rem' wr' rcr', Qp r → Pr r rem' wr' rcr' → PostP pvs r rem' wr' rcr'))
    (ha : tf.toFn.as = i64 :: (d.params.map (·.ty.toTTy) |>.take regArgs) :=
      (lowerDecl_sig hlowD).2.1)
    (hr : tf.toFn.rs = [d.retTy.toTTy] := (lowerDecl_sig hlowD).2.2) :
    x64Target.Defined hh tf.toFn.name ∧ x64Target.FnSpec hh tf.toFn.name
      (fun xs mem Q X => encDeclSpec d PreP PostP (ha ▸ xs) mem (hr ▸ Q) X)
      (cert.bound tf.toFn.name) 64 :=
  lean_fn_compiled_loop hfrag hrc hmwf hlow hacyc hp k cert hh k₀ hc hu hexits hleg hd htf hlowD
    hresOk hpre ha hr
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
          recList3Bytes (0#64, 0x1000#64, ()), Labels.label recDemoListSumName⟩ :=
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
          sampleTreeBytes (0#64, 0x1000#64, ()), Labels.label treeDemoSumName⟩ :=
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
          sampleRoseBytes (0#64, 0x1000#64, ()), Labels.label mutRecDemoRoseName⟩ :=
  LeanQbe.T.Amd64.mutRecDemoX64_roseSum_sample_run

end

/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.x64Target_Defined_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.x64Target_FnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.rtC0Inv_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtC0Inv_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.lcnfAllocRemSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lcnfAllocRemSpec_def
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.lcnfNatSlowSpec_arith'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lcnfNatSlowSpec_arith
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.lcnfNatToStrSpec_unboxed'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lcnfNatToStrSpec_unboxed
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
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.rtC0CoreCert_bounds_len'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtC0CoreCert_bounds_len
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.rtC0CoreCert_bounds_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtC0CoreCert_bounds_le
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.rtC0Core_all_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtC0Core_all_fnSpec
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.rtC0Core_alloc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtC0Core_alloc_fnSpec
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.rtC0Core_nat_slow_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtC0Core_nat_slow_fnSpec
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.rtC0Core_nat_to_str_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rtC0Core_nat_to_str_fnSpec
/-- info: 'LeanQbe.Claims.X64.LcnfRuntime.lean_fn_compiled_x64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lean_fn_compiled_x64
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
