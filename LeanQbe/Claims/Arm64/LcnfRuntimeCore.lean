/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.LcnfC0FullCertArm64
public import LeanQbe.T.LeanLCNF.Sem.E2E

/-!
# Lean LCNF Runtime & Composed E2E on AAPCS64 (`Claims/Arm64/LcnfRuntimeCore.lean`)

**Assurance Level:** **Assembly** (runtime and composed first-order E2E over ARBITRARY
`[hh : Host]` containing `cert.code` at `k₀`; `step1` over directives; `e2e*` pipeline and demo
certificates live in `Claims/Arm64/LcnfRuntime.lean`).

## Plain-English Claim
1. **80-function C0 runtime (`rtC0CoreArm64Cert`)**: Compiles all `80` functions of `rtC0CoreMod`
   (`0` externs, `exits = ["lcnf_panic"]`, `nX = 64`, stack `≤ 272` B), proving `armTarget.Defined`
   + `armTarget.FnSpec` (`rtC0CoreArm64_all_fnSpec`) and specs for `lcnf_alloc`, `lcnf_nat_slow`,
   and `lcnf_nat_to_str` on ANY host containing `rtC0CoreArm64Cert.code` (`lcnf_panic` defined).
2. **Composed first-order E2E (`lean_fn_compiled_arm64`)**: `perceus_sound_idx` +
   `lowerModule_moduleOk_idx` + `LinkedCert.fnSpec`: any lowered first-order LCNF decl meets
   `encDeclSpec` on ANY host containing the linked `cert.code` (subsumes the acyclic case).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.LcnfRuntimeCore

open LeanQbe.T LeanQbe.T.LeanLCNF LeanQbe.T.LeanLCNF.Sem LeanQbe.T.Arm64
open Kraken.AArch64
open LeanQbe.T.LeanLCNF.Runtime.Spec LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

public section

section KeyDefinitions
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

end

/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.armTarget_Defined_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.armTarget_FnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.armTarget_FnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0Inv_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0Inv_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.lcnfAllocRemSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.lcnfAllocRemSpec_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.encDeclSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.encDeclSpec_def
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64Cert_bounds_len'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64Cert_bounds_len
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64Cert_bounds_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64Cert_bounds_le
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_all_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_all_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_alloc_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_alloc_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_nat_slow_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_nat_slow_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_nat_to_str_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.rtC0CoreArm64_nat_to_str_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.LcnfRuntimeCore.lean_fn_compiled_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.LcnfRuntimeCore.lean_fn_compiled_arm64
end LeanQbe.Claims.Arm64.LcnfRuntimeCore
