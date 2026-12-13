/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.BoringSslDispatchDemoCommon
public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainHints
public import LeanQbe.T.Native.CertBridge
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free `CO-3` BoringSSL `LinkedCertTables` & `Realization` Lifts
(`BoringSslDispatchDemoDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `<= std3`):
1. Dual arch-isolation guard (`checkEnvNoArmOrVll` + `checkEnvNoX64OrVll`).
2. Target-generic `[PostPairOkTables T]` whole-module `compileTables_sound` and
   `bsslDemoUnit.nativeSpec` bridges over `LinkedCertTables`.
3. Generic `Realization` corollaries (`bssl_spec_of`, `bssl_tls13_returns_of`,
   `bssl_dtls13_returns_of`, `bssl_reject_returns_of`, `bssl_consistent_of`) and live
   `compileModuleTables` driver helper shared by `BoringSslDispatchDemoX64Test` and
   `BoringSslDispatchDemoArm64Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.BoringSslDispatchDemoDualCommon

open LeanQbe.T LeanQbe.T.Native
open LeanQbeTest.T.BoringSslDispatchDemoCommon

/-! ## 1. Compile-Time Dual Arch-Isolation Guard (`0` Arm64 / `0` X64 / `0` Vll Imports) -/

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "BoringSslDispatchDemoDualCommon"
  checkEnvNoX64OrVll "BoringSslDispatchDemoDualCommon"
end

/-! ## 2. Shared Exports, Live Compilation Helper, & Generic `LinkedCertTables` Bridges -/

@[expose] public section

def bsslExports : List Sym := ["bssl_tls_checked_dispatch"]

def hasSubstr (s sub : String) : Bool := (s.splitOn sub).length > 1

def evalBsslLiveCode (I : Isa) (lt : LegalTarget) :
    Except String (List Sym × List I.Directive) := do
  let fns := bsslDemoMod_module.fns
  let globals := fns.map Fn.name
  let hints := fns.map (Fn.computeHintsTables I lt)
  let tables := (fns.flatMap (fun f => (f.midTables lt).tables)).eraseDups
  let (liveCode, _) ← compileModuleTables I lt I.frame.raBytes [] [] 0 tables fns hints
  return (globals, liveCode)

end

public section

theorem bsslTablesFlatInfix {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {P : List T.Directive}
    (cert : LinkedCertTables T L lt hcl mod tables [] [] 0 2048)
    (hinf : cert.code.IsInfixAt P 0) :
    (cert.tablesList.flatMap T.frame.emitTable).IsInfixAt P (0 + cert.fnCode.length) :=
  (List.IsInfixAt.append (a := cert.fnCode) (b := emitTables T.toIsa cert.tablesList) hinf).2

theorem bssl_bound_le_max {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {tables : List CallTable}
    (cert : LinkedCertTables T L lt hcl bsslDemoMod_module tables [] [] 0 2048)
    (fn : Sym) :
    cert.bound fn ≤ maxNativeStack :=
  Nat.le_trans (cert.bound_le_max fn) (by decide : 2048 ≤ maxNativeStack)

theorem bssl_compileTables_sound_of {T : Target} [PostPairOkTables T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {tables : List CallTable}
    (cert : LinkedCertTables T L lt hcl bsslDemoMod_module tables [] [] 0 2048)
    (h : T.mach.Host) (hinf : cert.code.IsInfixAt (T.mach.prog h) 0)
    (hu : T.LabelsUnique h) (htables : T.TablesOk h cert.tablesList) :
    ∀ p ∈ cert.bounds, ∃ f ∈ bsslDemoMod_module.fns,
      p.1 = f.name ∧ T.Defined h p.1 ∧
      T.FnSpec h p.1
        (legalEnv lt (Env.ofModule bsslDemoMod_module bsslDemoUnit.bodyEnv)
          p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 0 := by
  have hcm : compileModuleTables T.toIsa lt T.frame.raBytes [] [] 0
      cert.tablesList bsslDemoMod_module.fns (chunksHintsTables cert.chunks) =
      .ok (cert.code, cert.bounds) :=
    cert.fns_eq ▸ cert.compiled.compileModuleTables_eq
  exact compileTables_sound T h lt bsslDemoMod_module bsslDemoUnit.bodyEnv [] [] 0 cert.tablesList
    (chunksHintsTables cert.chunks) cert.code cert.bounds 0 hcm hinf hu bsslDemoMod_checkAcyclic
    (fun f hf => bsslDemoUnit.fn_wf hf) cert.supportsAll (fun f hf => bsslDemoUnit.bodyEnv_wp hf)
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) htables

theorem bssl_nativeFnSpec_of {T : Target} [PostPairOkTables T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {tables : List CallTable}
    (h64 : lt.legalSig [i64] = [i64])
    (cert : LinkedCertTables T L lt hcl bsslDemoMod_module tables [] [] 0 2048)
    (h : T.mach.Host) (hinf : cert.code.IsInfixAt (T.mach.prog h) 0)
    (hu : T.LabelsUnique h) (htables : T.TablesOk h cert.tablesList)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ bsslDemoUnit.mod.fns) :
    T.FnSpec h fn (bsslDemoUnit.nativeSpec fn l) (cert.bound fn) 0 := by
  have hfn := (cert.fnSpec h bsslDemoUnit.bodyEnv 0 hinf hu bsslDemoMod_checkAcyclic
    (fun f hf => bsslDemoUnit.fn_wf hf) (fun f hf => bsslDemoUnit.bodyEnv_wp hf)
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) htables hmem).2
  have hsig : (fn, nativeSig l, [i64]) ∈ bsslDemoUnit.mod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmem)
  refine Target.FnSpec.of_spec T
    (fnSpec_of_legalEnv_legalSig_eq (nativeSig_legalSig h64 l) h64 hsig hfn) fun _ _ _ X hs => ?_
  obtain ⟨_, _, hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hs
    (fun g cs ys m' => X g (lt.legalSig cs) (encodeTup lt cs ys) m')
  exact hΓ

theorem bssl_spec_of {sem : NativeSem} (R : Realization sem bsslDemoUnit)
    (hExp : "bssl_tls_checked_dispatch" ∈ R.exports) (mTag aTag dTag : UInt64) :
    R.image.Spec sem (bsslDom mTag aTag dTag) "bssl_tls_checked_dispatch"
      (bsslAbi mTag aTag dTag) (bsslPost mTag aTag dTag) :=
  R.lift hExp (bssl_callSpec mTag aTag dTag)

theorem bssl_tls13_returns_of {sem : NativeSem} (R : Realization sem bsslDemoUnit)
    (hExp : "bssl_tls_checked_dispatch" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "bssl_tls_checked_dispatch" (bsslAbi 0 0 0) #[] obs ∧
      (bsslProc 0 0 0).Returns #[] obs ∧ obs.rc = 0x000a01050070207a#64 :=
  R.exists_returns (P := bsslProc 0 0 0) hExp (bsslDom_empty 0 0 0)

theorem bssl_dtls13_returns_of {sem : NativeSem} (R : Realization sem bsslDemoUnit)
    (hExp : "bssl_tls_checked_dispatch" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "bssl_tls_checked_dispatch" (bsslAbi 1 1 1) #[] obs ∧
      (bsslProc 1 1 1).Returns #[] obs ∧ obs.rc = 0x01140206007a6954#64 :=
  R.exists_returns (P := bsslProc 1 1 1) hExp (bsslDom_empty 1 1 1)

theorem bssl_reject_returns_of {sem : NativeSem} (R : Realization sem bsslDemoUnit)
    (hExp : "bssl_tls_checked_dispatch" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "bssl_tls_checked_dispatch" (bsslAbi 2 0 0) #[] obs ∧
      (bsslProc 2 0 0).Returns #[] obs ∧ obs.rc = 0#64 :=
  R.exists_returns (P := bsslProc 2 0 0) hExp (bsslDom_empty 2 0 0)

theorem bssl_consistent_of {sem : NativeSem} (R : Realization sem bsslDemoUnit)
    (hExp : "bssl_tls_checked_dispatch" ∈ R.exports) (mTag aTag dTag : UInt64) :
    ¬ QbeCallSpec bsslDemoUnit "bssl_tls_checked_dispatch"
        (bsslAbi mTag aTag dTag) (bsslDom mTag aTag dTag) (fun _ _ => False) :=
  R.consistent (P := bsslProc mTag aTag dTag) hExp (bsslDom_empty mTag aTag dTag)

end

#assert_std3 bsslDemoMod_ok
#assert_std3 bssl_callSpec

end LeanQbeTest.T.BoringSslDispatchDemoDualCommon
