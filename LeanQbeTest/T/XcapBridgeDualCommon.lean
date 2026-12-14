/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.XcapBridgeTest
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Shared Arch-Free Dual-Direction `Xcap.Bridge` Helpers (`XcapBridgeDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken ISA imports, `0` hub imports, `<= std3`) target-generic
`AddrCodec`, Direction 1 (`LinkedCert` → `Xcap.cptr` + `run_i64_of_cptr`), and Direction 2
(combined opaque XCAP callee + compiled caller `LinkedCert` / `XcapExtTableOk` / round-trip
`Xcap.cptr` + `run_i64_of_cptr`) shared by `XcapBridgeX64Test` and `XcapBridgeArm64Test`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.XcapBridgeDualCommon

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Xcap
open LeanQbeTest.T.XcapBridgeTest

meta section
open Lean LeanQbeTest.T.Common.AxiomAudit in
#eval show CoreM Unit from do
  checkEnvNoArmOrVll "XcapBridgeDualCommon"
  checkEnvNoX64OrVll "XcapBridgeDualCommon"
end

/-! ## 1. `Int64` `AddrCodec` & Caller Builders -/

@[expose] public section

def int64AddrCodec (T : Target) (hAddr : T.mach.Addr = Int64) : AddrCodec T where
  toBits a := Int64.toBitVec (cast hAddr a)
  ofBits bv := cast hAddr.symm (Int64.ofBitVec bv)
  of_to a := by
    have h : ∀ (α : Type) (e : α = Int64) (x : α),
        cast e.symm (Int64.ofBitVec (Int64.toBitVec (cast e x))) = x := by
      rintro _ rfl x; exact Int64.ofBitVec_toBitVec x
    exact h T.mach.Addr hAddr a

abbrev CallerCompiled (T : Target) (lt : LegalTarget) (hints : List T.toIsa.Hints) :=
  Compiled T lt (extCalleesOfTable lt opaqueExtRows) [] 0 callerFns hints 2048

abbrev CallerCert (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) :=
  LinkedCert T L lt hcl callerMod (extCalleesOfTable lt opaqueExtRows) [] 0 2048

def mkCallerCompiled (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (hints : List T.toIsa.Hints)
    (code : List T.Directive) (bounds : List (Sym × Nat))
    (hcm : compileModule T.toIsa lt T.frame.raBytes
      (extCalleesOfTable lt opaqueExtRows) [] 0 callerFns hints = .ok (code, bounds))
    (hmeta : checkCompileLit T.frame.label L.progSmall
      code bounds (callerFns.map Fn.name) [] 2048 = true) : CallerCompiled T lt hints :=
  compileCheckedLit T L lt hcl (extCalleesOfTable lt opaqueExtRows) [] 0
    callerFns hints 2048 code bounds hcm hmeta

def mkCallerChunk {T : Target} {lt : LegalTarget} {hints : List T.toIsa.Hints}
    (compiled : CallerCompiled T lt hints) : CompiledChunk T lt [] 0 :=
  ⟨extCalleesOfTable lt opaqueExtRows, callerFns, hints, 2048, compiled⟩

def mkCallerCert {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    (hcl : Rega.LabelClean T.toIsa) {hints : List T.toIsa.Hints}
    (compiled : CallerCompiled T lt hints)
    (hlink : checkLinkList L (extCalleesOfTable lt opaqueExtRows) [mkCallerChunk compiled] = true) :
    CallerCert T L lt hcl where
  chunks := [mkCallerChunk compiled]; linkCheck := hlink; fns_eq := rfl
  supportsAll := compiled.supportsSource; maxBound_le := Nat.le_refl 2048

def combinedProg (T : Target) (opaqueBody callerCode : List T.Directive) : List T.Directive :=
  opaqueIncCode T opaqueBody ++ callerCode

@[instance_reducible] def combinedHost (T : Target) (L : TargetLayout T)
    (opaqueBody callerCode : List T.Directive)
    (hsmall : L.progSmall (combinedProg T opaqueBody callerCode) = true) : T.mach.Host :=
  L.layoutOf (combinedProg T opaqueBody callerCode) hsmall

end

/-! ## 2. Contract Propositions (Non-Exposed) & Target-Generic Direction 1 / 2 Theorems -/

public section

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}

def SelfDoubleAddTenCptrProp {hclT : Rega.LabelClean T.toIsa} (C : AddrCodec T)
    (cert : LinkedCert T L lt hclT selfMod [] [] 0 2048) : Prop :=
  ∀ {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop}, TargetClosed T C cert.host Ψ H →
    T.Defined cert.host "double_add_ten" ∧
      cptr Ψ (C.toBits (T.mach.labelAddr cert.host "double_add_ten"))
        (targetCallPre T C cert.host (Env.ofTable selfTbl "double_add_ten" [i64] [i64])
          (cert.bound "double_add_ten") 0 Ψ)

def SelfDoubleAddTenRunProp {hclT : Rega.LabelClean T.toIsa} {maxMem : Nat}
    (I : TargetInit T 2048 maxMem) (cert : LinkedCert T L lt hclT selfMod [] [] 0 2048) : Prop :=
  Eventually (T.mach.step cert.host)
    (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = 34#64)
    (T.mach.mkState (I.initState (as := [i64]) (cert.bound "double_add_ten") [] (7#64, ()))
      (T.mach.labelAddr cert.host "double_add_ten"))

def OpaqueIncCptrProp (C : AddrCodec T) (host : T.mach.Host) : Prop :=
  ∀ {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop}, TargetClosed T C host Ψ H →
    cptr Ψ (C.toBits (T.mach.labelAddr host "opaque_inc"))
      (targetCallPre T C host opaqueIncRow.eff 0 0 Ψ)

def CallerFnSpecProp {hints : List T.toIsa.Hints} (compiled : CallerCompiled T lt hints)
    (host : T.mach.Host) : Prop :=
  T.Defined host "call_opaque" ∧
    T.FnSpec host "call_opaque" (Env.ofTable callerTbl "call_opaque" [i64] [i64])
      (compiled.bound "call_opaque") 0

def CallerCertCptrProp {hclT : Rega.LabelClean T.toIsa} (C : AddrCodec T)
    (cert : CallerCert T L lt hclT) (host : T.mach.Host) : Prop :=
  ∀ {Ψ : CodeSpec T.mach.MData} {H : T.mach.State → Prop}, TargetClosed T C host Ψ H →
    T.Defined host "call_opaque" ∧
      cptr Ψ (C.toBits (T.mach.labelAddr host "call_opaque"))
        (targetCallPre T C host (Env.ofTable callerTbl "call_opaque" [i64] [i64])
          (cert.bound "call_opaque") 0 Ψ)

def CallerRunProp {hclT : Rega.LabelClean T.toIsa} {maxMem : Nat} (I : TargetInit T 2048 maxMem)
    (cert : CallerCert T L lt hclT) (host : T.mach.Host) : Prop :=
  Eventually (T.mach.step host)
    (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = 41#64)
    (T.mach.mkState (I.initState (as := [i64]) (cert.bound "call_opaque") [] (20#64, ()))
      (T.mach.labelAddr host "call_opaque"))

theorem int64AddrCodec_to_of (T : Target) (hAddr : T.mach.Addr = Int64) (bv : BitVec 64) :
    (int64AddrCodec T hAddr).toBits ((int64AddrCodec T hAddr).ofBits bv) = bv := by
  have h : ∀ (α : Type) (e : α = Int64),
      Int64.toBitVec (cast e (cast e.symm (Int64.ofBitVec bv))) = bv := by
    rintro _ rfl; exact Int64.toBitVec_ofBitVec bv
  exact h T.mach.Addr hAddr

theorem int64AddrCodec_ofNat_roundtrip (T : Target) (hAddr : T.mach.Addr = Int64) (n : Nat) :
    (int64AddrCodec T hAddr).toBits ((int64AddrCodec T hAddr).ofBits (BitVec.ofNat 64 n)) =
      BitVec.ofNat 64 n :=
  int64AddrCodec_to_of T hAddr (BitVec.ofNat 64 n)

theorem self_doubleAddTen_cptr_of [PostPairOk T] {hclT : Rega.LabelClean T.toIsa}
    (C : AddrCodec T) (cert : LinkedCert T L lt hclT selfMod [] [] 0 2048)
    (hl : lt.legalSig [i64] = [i64] := by rfl) : SelfDoubleAddTenCptrProp C cert :=
  fun hcl => linkedCert_host_to_cptr_src C cert (Env.ofTable selfTbl) selfMod_acyclic
    selfMod_moduleOk (f := fnDoubleAddTen) (List.mem_cons_of_mem _ List.mem_cons_self) hl hl
    (Env.ofTable_noExit selfTbl_noExit "double_add_ten" [i64] [i64]) hcl

theorem self_doubleAddTen_run_via_cptr_of [PostPairOk T] {hclT : Rega.LabelClean T.toIsa}
    {maxMem : Nat} (C : AddrCodec T) (I : TargetInit T 2048 maxMem)
    (cert : LinkedCert T L lt hclT selfMod [] [] 0 2048)
    (hl : lt.legalSig [i64] = [i64] := by rfl)
    (hargs : (T.toIsa.assignArgs [i64]).isSome = true := by rfl) :
    SelfDoubleAddTenRunProp I cert := by
  have hcptr := (self_doubleAddTen_cptr_of C cert hl
    (TargetSafe.closed T C cert.host
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = 34#64))).2
  refine run_i64_of_cptr C I hcptr [] (7#64, ())
    (cert.bound_le_max "double_add_ten") (Nat.zero_le _) hargs
    (Q := fun rets _ => rets = (34#64, ())) ?_ (fun _ _ h => h)
  exact Or.inr ⟨(fun h => absurd h.1 (by decide)), Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩

theorem opaqueInc_cptr_of (L : TargetLayout T) (C : AddrCodec T)
    {arg0 ret0 : T.Reg} {vh : VariantHint} {clob : FlagMask}
    (opaqueBody callerCode : List T.Directive)
    (hsmall : L.progSmall (combinedProg T opaqueBody callerCode) = true)
    (hnodup : L.labelsNodup (combinedProg T opaqueBody callerCode) = true)
    (hassignA : T.toIsa.assignArgs [i64] = some (.gpr arg0, ()))
    (hassignR : T.toIsa.assignRets [i64] = some (.gpr ret0, ()))
    (harg_ns : arg0 ∉ T.frame.scratch) (hret_ns : ret0 ∉ T.frame.scratch)
    (hret_sp : ret0 ≠ T.frame.sp) (hret_cs : ret0 ∉ T.frame.calleeSaved)
    (hret_ra : ret0 ∉ T.frame.raRegs) (hra_bd : 0 + T.frame.raBytes ≤ 2 ^ 64)
    (hop : T.gpr.op (.add i64) (.gpr arg0, .imm 1#64, ()) (.gpr ret0, ()) vh =
      some (opaqueBody, clob)) :
    OpaqueIncCptrProp C (combinedHost T L opaqueBody callerCode hsmall) := by
  have hinf : (opaqueIncCode T opaqueBody).IsInfixAt
      (T.mach.prog (combinedHost T L opaqueBody callerCode hsmall)) 0 := by
    rw [combinedHost, L.prog_layoutOf]; exact ⟨callerCode, rfl⟩
  intro _ _ hcl
  exact opaqueInc_xcap_cptr C hassignA hassignR harg_ns hret_ns hret_sp hret_cs
    hret_ra hra_bd hop hinf (L.labelsUnique_layoutOf hsmall hnodup) hcl

section Caller
variable (L : TargetLayout T) (hclT : Rega.LabelClean T.toIsa) {hints : List T.toIsa.Hints}
  (C : AddrCodec T) (opaqueBody callerCode : List T.Directive) {bounds : List (Sym × Nat)}
  (hcm : compileModule T.toIsa lt T.frame.raBytes
    (extCalleesOfTable lt opaqueExtRows) [] 0 callerFns hints = .ok (callerCode, bounds))
  (hmeta : checkCompileLit T.frame.label L.progSmall
    callerCode bounds (callerFns.map Fn.name) [] 2048 = true)
  (hsmall : L.progSmall (combinedProg T opaqueBody callerCode) = true)

private theorem caller_infix_of :
    (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta).code.IsInfixAt
      (T.mach.prog (combinedHost T L opaqueBody callerCode hsmall))
      (opaqueIncCode T opaqueBody).length := by
  have h : (opaqueIncCode T opaqueBody ++ callerCode).IsInfixAt
      (T.mach.prog (combinedHost T L opaqueBody callerCode hsmall)) 0 := by
    rw [combinedHost, L.prog_layoutOf]; exact ⟨[], List.append_nil _⟩
  simpa [mkCallerCompiled, compileCheckedLit, Nat.zero_add] using (List.IsInfixAt.append h).2

private theorem extTableOk_of {host : T.mach.Host} (hcptr : OpaqueIncCptrProp C host)
    (hl : lt.legalSig [i64] = [i64]) :
    XcapExtTableOk C lt host callerMod callerTbl 0 opaqueExtRows where
  tbl_nodup := callerTbl_nodup
  tbl_noExit := callerTbl_noExit
  sub r hr := by simp only [opaqueExtRows, List.mem_singleton] at hr; subst hr; simp [callerTbl]
  sigs r hr := by
    simp only [opaqueExtRows, List.mem_singleton] at hr; subst hr
    simp [callerMod, Module.sigs, Extern.sig, opaqueIncRow]
  legal r hr := by
    simp only [opaqueExtRows, List.mem_singleton] at hr; subst hr; exact ⟨hl, hl⟩
  ext_nodup := by decide
  ext_disj r hr := by
    simp only [opaqueExtRows, List.mem_singleton] at hr; subst hr
    simp [callerMod, callerFns, fnCallOpaque, opaqueIncRow]
  cptrs r hr H := by
    simp only [opaqueExtRows, List.mem_singleton] at hr; subst hr
    exact hcptr (TargetSafe.closed T C host H)

variable (hnodup : L.labelsNodup (combinedProg T opaqueBody callerCode) = true)
  (hcptr : OpaqueIncCptrProp C (combinedHost T L opaqueBody callerCode hsmall))

include C hnodup hcptr in
theorem caller_fnSpec_via_xcap_of [PostPairOk T] (hl : lt.legalSig [i64] = [i64] := by rfl) :
    CallerFnSpecProp (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta)
      (combinedHost T L opaqueBody callerCode hsmall) :=
  compiled_ofTable_fnSpec_src C (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta)
    callerMod rfl callerTbl (combinedHost T L opaqueBody callerCode hsmall)
    (opaqueIncCode T opaqueBody).length
    (caller_infix_of L hclT opaqueBody callerCode hcm hmeta hsmall)
    (L.labelsUnique_layoutOf hsmall hnodup)
    callerMod_acyclic callerMod_allWf callerTbl_impl (extTableOk_of C hcptr hl)
    (fun _ hx => nomatch hx) (f := fnCallOpaque) List.mem_cons_self hl hl

variable (hlink : checkLinkList L (extCalleesOfTable lt opaqueExtRows)
    [mkCallerChunk (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta)] = true)

include hnodup hcptr in
theorem callerCert_cptr_roundtrip_of [PostPairOk T] (hl : lt.legalSig [i64] = [i64] := by rfl) :
    CallerCertCptrProp C
      (mkCallerCert hclT (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta) hlink)
      (combinedHost T L opaqueBody callerCode hsmall) :=
  fun hcl => linkedCert_ofTable_cptr_src C
    (mkCallerCert hclT (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta) hlink)
    callerTbl (combinedHost T L opaqueBody callerCode hsmall) (opaqueIncCode T opaqueBody).length
    (by simpa [LinkedCert.code, LinkedCert.compiled, linkCompiledList, chunksCode,
      mkCallerCert, mkCallerChunk] using
      caller_infix_of L hclT opaqueBody callerCode hcm hmeta hsmall)
    (L.labelsUnique_layoutOf hsmall hnodup) callerMod_acyclic callerMod_allWf callerTbl_impl
    (extTableOk_of C hcptr hl) (fun _ hx => nomatch hx) (f := fnCallOpaque)
    List.mem_cons_self hl hl hcl

include C hnodup hcptr in
theorem caller_run_via_cptr_of [PostPairOk T] {maxMem : Nat} (I : TargetInit T 2048 maxMem)
    (hl : lt.legalSig [i64] = [i64] := by rfl)
    (hargs : (T.toIsa.assignArgs [i64]).isSome = true := by rfl) :
    CallerRunProp I
      (mkCallerCert hclT (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta) hlink)
      (combinedHost T L opaqueBody callerCode hsmall) := by
  have hc := (callerCert_cptr_roundtrip_of L hclT C opaqueBody callerCode hcm hmeta hsmall hnodup
    hcptr hlink hl (TargetSafe.closed T C (combinedHost T L opaqueBody callerCode hsmall)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = 41#64))).2
  refine run_i64_of_cptr C I hc [] (20#64, ())
    ((mkCallerCert hclT (mkCallerCompiled T L lt hclT hints callerCode bounds hcm hmeta)
      hlink).bound_le_max "call_opaque")
    (Nat.zero_le _) hargs (Q := fun rets _ => rets = (41#64, ())) ?_ (fun _ _ h => h)
  exact Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩

end Caller
end

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``int64AddrCodec_to_of, ``int64AddrCodec_ofNat_roundtrip,
  ``self_doubleAddTen_cptr_of, ``self_doubleAddTen_run_via_cptr_of,
  ``opaqueInc_cptr_of, ``caller_fnSpec_via_xcap_of,
  ``callerCert_cptr_roundtrip_of, ``caller_run_via_cptr_of
]

end LeanQbeTest.T.XcapBridgeDualCommon
