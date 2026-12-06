module

public import LeanQbe.T.Arm64.LcnfC0FullCertArm64
public import LeanQbe.T.Arm64.LcnfC0RecDemoCertArm64
public import LeanQbe.T.Arm64.LcnfC0TreeDemoCertArm64
public import LeanQbe.T.Arm64.LcnfC0E2ECertArm64

/-!
# Lean LCNF Runtime & E2E Demos on AAPCS64 (`LeanQbe/Claims/Arm64/LcnfRuntime.lean`)

**Assurance Level:** **Assembly** (runtime, composed E2E, and `e2e*` pipeline theorems over
ARBITRARY `[hh : Host]` containing `cert.code` at `k₀`; `step1` over directives).

## Plain-English Claim
1. **80-function C0 runtime (`rtC0CoreArm64Cert`)**: Compiles all `80` functions of `rtC0CoreMod`
   (`0` externs, `exits = ["lcnf_panic"]`, `nX = 64`, stack `≤ 272` B), proving `armTarget.Defined`
   + `armTarget.FnSpec` (`rtC0CoreArm64_all_fnSpec`) and specs for `lcnf_alloc`, `lcnf_nat_slow`,
   and `lcnf_nat_to_str` on ANY host containing `rtC0CoreArm64Cert.code` (`lcnf_panic` defined).
2. **Composed first-order E2E (`lean_fn_compiled_arm64`)**: `perceus_sound_idx` +
   `lowerModule_moduleOk_idx` + `LinkedCert.fnSpec`: any lowered first-order LCNF decl meets
   `encDeclSpec` on ANY host containing the linked `cert.code` (subsumes the acyclic case).
3. **5 E2E compiled Lean functions (`LeanQbe.T.Arm64.LcnfC0E2ECertArm64`)**: arbitrary-host
   `armTarget.Defined` + `FnSpec` against pure Lean functions `E2EAddNat.addNat`,
   `E2EFactAcc.factAcc`, `RecDemo.listSum`, `TreeDemo.treeSum`, and `TreeDemo.treeSize`.
4. **Concrete `Mem 64` non-vacuity**: `recDemoArm64_listSum_10_20_30_run` runs on
   `recDemoArm64Cert.host` via hand-proved `listSumSpec` (`rt = 0#64`, `0` heap allocation).

## Trusted Definitions (TCB)
* Pure Lean functions (`addNat`, `factAcc`, `listSum`, `treeSum`, `treeSize`), `encDeclSpec`,
  `PEnc`, `HInv`, `RcInv`, `ValRep`, and Kraken AArch64 semantics (`step1`, `Host.exe`, `Mem 64`).

## Explicit Non-Claims / Known Gaps
* **Concrete run at `cert.host` only**: `recDemoArm64_listSum_10_20_30_run` binds
  `recDemoArm64Cert.host`; all theorems govern Kraken directives (not byte-fetching `stepB`).
* **NV gap**: the `5` `e2e*Arm64_fnSpec` pipeline theorems have `0` pipeline runs here (the run
  uses `listSumSpec` with `rt = 0#64`); `lcnf_of_lean!` is out-of-kernel, `3` float ops stay
  external, and C `lcnf_rt_init` is unverified.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.LcnfRuntime

open Kraken LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem LeanQbe.T.Arm64
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Spec.Rt Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
open LeanQbe.T.LeanLCNF.E2EDemos LeanQbe.T.Arm64.LcnfC0E2ECertArm64

public section

section KeyDefinitions
/-- Unboxed tagged-scalar Lean `Nat` representation (`2 * n + 1` in lower 64 bits). -/
public theorem boxNat_def (n : Nat) : boxNat n = BitVec.ofNat 64 (2 * n + 1) := rfl

/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : _root_.Host) (l : Sym) :
    armTarget.Defined h l ↔
      ∃ k : Nat, (armTarget.mach.prog h)[k]? = some (armTarget.frame.label l) := Iff.rfl

/-- `armTarget.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid AAPCS64
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly (`≥ nX`). -/
public theorem armTarget_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ rets m', Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ sym' cs xs m', X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl

/-- Core runtime slab separation invariant (`rtC0Inv`): extraArgs, globals, freelist, header,
workBuf, small pools, large freelist, and remaining bump region `st.rem`. -/
public theorem rtC0Inv_def (rt : BitVec 64) (st : RtC0State) :
    rtC0Inv rt st = (array64 rt st.extraArgs ⋆ array64 (rt + BitVec.ofNat 64 rtGlobalsOff)
        st.globals ⋆ array64 (rt + 33024#64) st.freeList ⋆ LcnfC0Rt.At rt st.hdr ⋆
        array64 st.hdr.s_work st.workBuf ⋆ smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
        largeFreeList st.hdr.s_large_free st.largeNodes ⋆ region st.hdr.s_cur st.rem) := rfl

/-- `lcnfAllocRemSpec`: 8B-aligned heap allocation via freelist/large_free/bump preserving `R`,
metadata, and `st.rem - align8 sz ≤ st'.rem`. -/
public theorem lcnfAllocRemSpec_def (rt sz : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    lcnfAllocRemSpec (rt, sz, ()) m Q X ↔ let bytes := align8 sz.toNat
      ∃ (st : RtC0State) (R : Mem 64 → Prop),
        sz.toNat ≤ 268435448 ∧ rtMinObjBytes ≤ bytes ∧ bytes < rtMaxObjBytes ∧
        (st.hasFree bytes ∨ bytes ≤ st.rem) ∧ (rtC0Inv rt st ⋆ R) m ∧
        ∀ p st' m', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
          st.rem - bytes ≤ st'.rem → (rtC0Inv rt st' ⋆ region p bytes ⋆ R) m' → Q (p, ()) m' :=
  Iff.rfl

/-- `encDeclSpec`: Tier-T `Spec` linking encoded `PVal`s (`pvs`), Lean heap `HInv`, Perceus
RC frame (`RcInv`), resource bounds (`ResStateInv`), `ValRep`, and `CallPreserve`. -/
public theorem encDeclSpec_def (d : LcDecl) (Pre : List PVal → Nat → Nat → Nat → Prop)
    (PostR : List PVal → PVal → Nat → Nat → Nat → Prop)
    (rt : BitVec 64) (xs : Tup Val ((d.params.map (·.ty.toTTy)).take regArgs))
    (mem : Mem 64) (Q : Post [d.retTy.toTTy]) (X : XPost) :
    encDeclSpec d Pre PostR (rt, xs) mem Q X ↔
      let spilled := (d.params.map (·.ty.toTTy)).drop regArgs
      ∃ (σ : HState) (R : Mem 64 → Prop) (pvs : List PVal) (extH ghostH : List (BitVec 64))
        (rem₀ wr₀ rcr₀ : Nat), let as := wordsOfTup xs ++ spilledWords σ.st.extraArgs spilled
        spilled.length ≤ σ.st.extraArgs.length ∧ HInv rt σ ∧ (σ.mem rt ⋆ R) mem ∧
        RcInv rt (entryRcFrame d pvs as extH ghostH) σ ∧ HandlesInHeap (extH ++ ghostH) σ.objs ∧
        ResStateInv σ rem₀ wr₀ rcr₀ ∧ pvs.length = d.params.length ∧ Pre pvs rem₀ wr₀ rcr₀ ∧
        (∀ r rw σ' rem' wr' rcr' (h : rw.1 = d.retTy.toTTy), PostR pvs r rem' wr' rcr' →
          HeapClean rt σ' → ResStateInv σ' rem' wr' rcr' → ValRep d.retTy r rw σ'.objs →
          HandlesRcSound (retHandles d.retTy rw ++ extH ++ ghostH) σ'.objs →
          CallPreserve (nonScalarWords d.params as) (extH ++ ghostH) σ σ' →
          ∀ m', HInv rt σ' → (σ'.mem rt ⋆ R) m' → Q (h ▸ rw.2, ()) m') := Iff.rfl

/-- 1-arg `encSpec1`: specializes `encDeclSpec` so `Pre a` ensures encoded return `f a`. -/
public theorem encSpec1_def {α β : Type} [PEnc α] [PEnc β] (d : LcDecl)
    (Pre : α → Nat → Nat → Nat → Prop) (f : α → β) :
    encSpec1 d Pre f = encDeclSpec d (fun pvs rem wr rcr => ∃ a, pvs = [PEnc.enc a] ∧ Pre a rem wr
      rcr) (fun pvs r _ _ _ => ∀ a, pvs = [PEnc.enc a] → r = PEnc.enc (f a) ∧ True) := rfl

/-- 2-arg `encSpec2`: specializes `encDeclSpec` so `Pre a₁ a₂` ensures encoded return `f a₁ a₂`. -/
public theorem encSpec2_def {α₁ α₂ β : Type} [PEnc α₁] [PEnc α₂] [PEnc β] (d : LcDecl)
    (Pre : α₁ → α₂ → Nat → Nat → Nat → Prop) (f : α₁ → α₂ → β) :
    encSpec2 d Pre f = encDeclSpec d (fun pvs rem wr rcr => ∃ a₁ a₂,
      pvs = [PEnc.enc a₁, PEnc.enc a₂] ∧ Pre a₁ a₂ rem wr rcr) (fun pvs r _ _ _ =>
        ∀ a₁ a₂, pvs = [PEnc.enc a₁, PEnc.enc a₂] → r = PEnc.enc (f a₁ a₂) ∧ True) := rfl
end KeyDefinitions

/-- `rtC0CoreArm64Cert` covers all `80` pure-C0 runtime functions (`stack ≤ 272`). -/
theorem rtC0CoreArm64Cert_bounds_len : rtC0CoreArm64Cert.bounds.length = 80 :=
  LeanQbe.T.Arm64.rtC0CoreArm64Cert_bounds_len

/-- Every stack bound in `rtC0CoreArm64Cert` is at most `272` bytes. -/
theorem rtC0CoreArm64Cert_bounds_le :
    rtC0CoreArm64Cert.bounds.all (fun p => Nat.ble p.2 272) = true :=
  LeanQbe.T.Arm64.rtC0CoreArm64Cert_bounds_le

/-- Whole-module `FnSpec` across all `80` runtime fns on ANY host `hh` (`nX = 64`). -/
theorem rtC0CoreArm64_all_fnSpec [hh : Host] (k₀ : Nat)
    (hc : rtC0CoreArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g)
    {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns) :
    armTarget.Defined hh fn.name ∧
    armTarget.FnSpec hh fn.name (legalEnv armLegalTarget
      (Env.ofModule rtC0CoreMod rtC0CoreEnv) fn.name (armLegalTarget.legalSig fn.as)
      (armLegalTarget.legalSig fn.rs)) (rtC0CoreArm64Cert.bound fn.name) 64 :=
  rtC0Core_all_fnSpec_any rtC0CoreArm64Cert hh k₀ hc hu hexits hfn

/-- Unwrapped arbitrary-host `FnSpec` for `lcnf_alloc` (`[i64, i64] → [i64]`). -/
theorem rtC0CoreArm64_alloc_fnSpec [hh : Host] (k₀ : Nat)
    (hc : rtC0CoreArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh "lcnf_alloc" ∧
    armTarget.FnSpec hh "lcnf_alloc" lcnfAllocRemSpec (rtC0CoreArm64Cert.bound "lcnf_alloc") 64 :=
  rtC0Core_alloc_fnSpec_any rtC0CoreArm64Cert rtC0CoreMod_arm64_legalSig hh k₀ hc hu hexits

/-- Unwrapped arbitrary-host `FnSpec` for `lcnf_nat_slow` (`[i64, i64, i64, i64] → [i64]`). -/
theorem rtC0CoreArm64_nat_slow_fnSpec [hh : Host] (k₀ : Nat)
    (hc : rtC0CoreArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh "lcnf_nat_slow" ∧
    armTarget.FnSpec hh "lcnf_nat_slow" lcnfNatSlowSpec
      (rtC0CoreArm64Cert.bound "lcnf_nat_slow") 64 :=
  rtC0Core_nat_slow_fnSpec_any rtC0CoreArm64Cert rtC0CoreMod_arm64_legalSig hh k₀ hc hu hexits

/-- Unwrapped arbitrary-host `FnSpec` for `lcnf_nat_to_str` (`[i64, i64] → [i64]`). -/
theorem rtC0CoreArm64_nat_to_str_fnSpec [hh : Host] (k₀ : Nat)
    (hc : rtC0CoreArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh "lcnf_nat_to_str" ∧
    armTarget.FnSpec hh "lcnf_nat_to_str" lcnfNatToStrSpec
      (rtC0CoreArm64Cert.bound "lcnf_nat_to_str") 64 :=
  rtC0Core_nat_to_str_fnSpec_any rtC0CoreArm64Cert rtC0CoreMod_arm64_legalSig hh k₀ hc hu hexits

/-- Composed first-order E2E (`lean_fn_compiled_loop`, subsumes acyclic): every lowered first-order
LCNF decl `d` linked with the C0 runtime meets `encDeclSpec` on ANY AArch64 host `hh`. -/
theorem lean_fn_compiled_arm64 [hh : Host] {L : TargetLayout armTarget} {lt : LegalTarget}
    {hcl : Rega.LabelClean armTarget.toIsa} {m : LcModule} {progTfs : List Frontend.C0.TFlatFn}
    {maxB : Nat} (hfrag : m.inFirstOrderFragment = true) (hrc : RcCheck m = true)
    (hmwf : perceusModWf m = true) (hlow : lowerModule m = .ok progTfs)
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true) {Δp : Nat → PEnv}
    (hp : PModuleOkIdx Δp m) (k : Nat)
    (cert : LinkedCert armTarget L lt hcl (linkLcnfWithRtC0 progTfs false) [] rtExitSyms 64 maxB)
    (k₀ : Nat) (hc : cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g)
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
    armTarget.Defined hh tf.toFn.name ∧ armTarget.FnSpec hh tf.toFn.name
      (fun xs mem Q X => encDeclSpec d PreP PostP (ha ▸ xs) mem (hr ▸ Q) X)
      (cert.bound tf.toFn.name) 64 :=
  lean_fn_compiled_loop hfrag hrc hmwf hlow hacyc hp k cert hh k₀ hc hu hexits hleg hd htf hlowD
    hresOk hpre ha hr

/-- Arbitrary-host AArch64 `FnSpec` for extracted `E2EAddNat.addNat` on `hh`. -/
theorem e2eAddNatArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eAddNatArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh e2eAddNatName ∧
      armTarget.FnSpec hh e2eAddNatName (encSpec2 (e2eAddNatLcMod.decls[0])
        (fun a b _ _ _ => E2EAddNat.addNat a b < 2 ^ 63) E2EAddNat.addNat)
        (e2eAddNatArm64Cert.bound e2eAddNatName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eAddNatArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for extracted `E2EFactAcc.factAcc` (`k = 20`). -/
theorem e2eFactAccArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : e2eFactAccArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh e2eFactAccName ∧
      armTarget.FnSpec hh e2eFactAccName (encSpec2 (e2eFactAccLcMod.decls[0])
        (fun n acc _ _ _ => n ≤ 20 ∧ n < 2 ^ 63 ∧ acc < 2 ^ 63 ∧ E2EFactAcc.factAcc n acc <
          2 ^ 63) E2EFactAcc.factAcc) (e2eFactAccArm64Cert.bound e2eFactAccName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eFactAccArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for `RecDemo.listSum` reusing `recDemoArm64Cert`. -/
theorem e2eListSumArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : recDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh recDemoListSumName ∧
      armTarget.FnSpec hh recDemoListSumName (encSpec1 (recDemoLcMod.decls[0])
        (fun xs _ _ _ => xs.length < recDemoDepthBudget ∧ RecDemo.listSum xs < 2 ^ 63)
        RecDemo.listSum) (recDemoArm64Cert.bound recDemoListSumName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eListSumArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for `TreeDemo.treeSum` reusing `treeDemoArm64Cert`. -/
theorem e2eTreeSumArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh treeDemoSumName ∧
      armTarget.FnSpec hh treeDemoSumName (encSpec1 (treeDemoLcMod.decls[0])
        (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSum t < 2 ^ 63)
        TreeDemo.treeSum) (treeDemoArm64Cert.bound treeDemoSumName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eTreeSumArm64_fnSpec k₀ hc hu hexits

/-- Arbitrary-host AArch64 `FnSpec` for `TreeDemo.treeSize` reusing `treeDemoArm64Cert`. -/
theorem e2eTreeSizeArm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : treeDemoArm64Cert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (hexits : ∀ g ∈ rtExitSyms, armTarget.Defined hh g) :
    armTarget.Defined hh treeDemoSizeName ∧
      armTarget.FnSpec hh treeDemoSizeName (encSpec1 (treeDemoLcMod.decls[1])
        (fun t _ _ _ => t.depth < treeDemoDepthBudget ∧ TreeDemo.treeSize t < 2 ^ 63)
        TreeDemo.treeSize) (treeDemoArm64Cert.bound treeDemoSizeName) 64 :=
  LeanQbe.T.Arm64.LcnfC0E2ECertArm64.e2eTreeSizeArm64_fnSpec k₀ hc hu hexits

/-- Concrete AArch64 execution of `RecDemo.listSum` on `[10, 20, 30]` returning `boxNat 60`. -/
theorem recDemoArm64_listSum_10_20_30_run :
    letI : Host := recDemoArm64Cert.host
    Eventually (step1 recDemoArm64Cert.host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = boxNat 60)
      ⟨armInit.initState (as := [i64, i64]) (recDemoArm64Cert.bound recDemoListSumName)
          recList3Bytes (0#64, 0x1000#64, ()), Labels.label recDemoListSumName⟩ :=
  LeanQbe.T.Arm64.recDemoArm64_listSum_10_20_30_run
end

/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.boxNat_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.boxNat_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.lcnfAllocRemSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.lcnfAllocRemSpec_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.encDeclSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.encDeclSpec_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.encSpec1_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.encSpec1_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.encSpec2_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.encSpec2_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64Cert_bounds_len'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64Cert_bounds_len
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64Cert_bounds_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64Cert_bounds_le
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_all_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_all_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_alloc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_alloc_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_nat_slow_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_nat_slow_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_nat_to_str_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.rtC0CoreArm64_nat_to_str_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.lean_fn_compiled_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.lean_fn_compiled_arm64
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eAddNatArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eAddNatArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eFactAccArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eFactAccArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eListSumArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eListSumArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSumArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSumArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSizeArm64_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.e2eTreeSizeArm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntime.recDemoArm64_listSum_10_20_30_run'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntime.recDemoArm64_listSum_10_20_30_run
end LeanQbe.Claims.Arm64.LcnfRuntime
