/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Wasm.HostGuestLink
public import LeanQbe.T.Examples.Cec.HybLink
import LeanQbe.T.FlatLemmas

/-!
# Arch-Free Plan-Linked Certificate Bridge for Hybrid CEC v2 (`Cec.HybLinkedPlanBridge`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`) bridge
composing `Wasm.HostGuestLink.linked_certScc_host_fnSpec` and `HybLink.cecHybPlanLinked_moduleOk`
with ANY `decodeNormalizeAndLowerWasm`-validated `.wasm` guest `LinkedCertScc` (`0` `ModuleOk`
hypotheses, NO LRAT, strictly `.checked` Wasm32 guest) and ANY `LinkedCert` for
`HybLink.cecHybPlanLinkedMod`:
1. `cec_check_bytes_hybrid_fnSpec_of_plan_cert`: `T.Defined h "cec_check_bytes_hybrid"` and
   `T.FnSpec h "cec_check_bytes_hybrid" cecCheckBytesHybridSpec`.
2. `cec_check_bytes_hybrid_sound_of_plan_cert`: combined `BenchAbi` `Eventually` accept
   (`retGpr = 20#64 → MiterEquiv`) + CEX (`retGpr = 10#64 → MiterNonEquiv`) + framing.
4. `cec_check_bytes_hybrid_{fnSpec,sound,accept_sound,cex_sound}_of_validate_renorm`:
   direct `validateModule`-checked, `Fn.renorm`-materialized Wasm guest variants (`0`
   `decodeNormalizeAndLowerWasm` hypotheses).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.HybLinkedPlanBridge

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaFull
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.Proofs.HybFull
open LeanQbe.T.Examples.Cec.HybLink
open Kraken

private theorem ofTable_elim_nodup {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable tbl e.name e.as e.rs xs m Q X) : e.eff xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons e' es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : e'.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact ih hmem hnd.2 ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

private theorem cecHybPlanLinkedEnv_elim_wasmGuest
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (h : cecHybPlanLinkedEnv "arisca_wasm_solve_aig"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X) :
    wasmI32x3GuestSpec xs m Q X := by
  have hnotCec : (cecHybModule.fns.map Fn.name).all (· != "arisca_wasm_solve_aig") = true := by
    t_kernel_rfl
  have hnotK :
      (fullSpecs.map SpecEntry.name).all (· != "arisca_wasm_solve_aig") = true := by
    t_kernel_rfl
  rcases h with ⟨_, hBaK⟩ | ⟨hCec, _⟩
  · rcases hBaK with ⟨_, hBa⟩ | ⟨hK, _⟩
    · rcases hBa with hBaFull | ⟨hEq, _⟩
      · have heff := ofTable_elim_nodup (e := ⟨"arisca_wasm_solve_aig",
          [i64, i64, i32, i32, i32], [i32, i64, i32], wasmSolveAigSpec, true⟩)
          (List.mem_of_getElem? (i := 114) rfl)
          baFullSpecTable_nodup hBaFull
        rcases heff with ⟨mb, ml, mc, R, hi, hp⟩
        exact ⟨mb, ml, mc, R, hi, hp⟩
      · exact absurd hEq (by decide)
    · obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hK
      have hfnK := (List.mem_filter.mp hfn).1
      have hs := Module.inlinePlan_sigs kissatModule fullPlan
      simp only [Module.sigs, Module.inlinePlan, kissatModule, List.map_nil,
        List.append_nil] at hs
      have hfnSig : fn.sig ∈ kissatModule.fns.map Fn.sig := hs ▸ List.mem_map_of_mem hfnK
      obtain ⟨fn', hfn', hfeq⟩ := List.mem_map.mp hfnSig
      have hname : "arisca_wasm_solve_aig" ∈ kissatModule.fns.map Fn.name :=
        List.mem_map.mpr ⟨fn', hfn', (congrArg Prod.fst hfeq).trans (congrArg Prod.fst hsig)⟩
      rw [← fullSpecs_names] at hname
      have hne := List.all_eq_true.mp hnotK "arisca_wasm_solve_aig" hname
      simp at hne
  · obtain ⟨fn, hfn, hsig⟩ := List.mem_map.mp hCec
    have hname : "arisca_wasm_solve_aig" ∈ cecHybModule.fns.map Fn.name :=
      List.mem_map.mpr ⟨fn, hfn, congrArg Prod.fst hsig⟩
    have hne := List.all_eq_true.mp hnotCec "arisca_wasm_solve_aig" hname
    simp at hne

/-- Target-generic arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"`
(`cecCheckBytesHybridSpec`) composing `cecHybPlanLinked_moduleOk` + `hostCert` with ANY
`decodeNormalizeAndLowerWasm`-validated `.wasm` guest `LinkedCertScc` (`0` `ModuleOk`
hypotheses). -/
theorem cec_check_bytes_hybrid_fnSpec_of_plan_cert
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl cecHybPlanLinkedMod [(wasmGuestExtern.sig, guestBound)]
      [] 0 maxBH)
    (hh : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog hh) k_h)
    (hu : T.LabelsUnique hh)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined hh "cec_check_bytes_hybrid" ∧
      T.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (hostCert.bound "cec_check_bytes_hybrid") 0 := by
  have hhas : lt.legalSig cecCheckBytesHybridFn.as = cecCheckBytesHybridFn.as := by
    simp [cecCheckBytesHybridFn, LegalTarget.legalSig, h64]
  have hhrs : lt.legalSig cecCheckBytesHybridFn.rs = cecCheckBytesHybridFn.rs := by
    simp [cecCheckBytesHybridFn, LegalTarget.legalSig, h64]
  exact linked_certScc_host_fnSpec cecHybPlanLinkedMod cecHybPlanLinkedEnv
    "arisca_wasm_solve_aig" cecHybPlanLinked_moduleOk rfl
    (cecHybLinkedEnvOf_noExit _)
    (fun xs m Q X h => cecHybPlanLinkedEnv_elim_wasmGuest h)
    (cecCheckBytesHybridFn_mem_linked (kissatModule.inlinePlan fullPlan))
    cecCheckBytesHybridSpec
    (fun _ _ _ _ hs => cecHybLinkedEnvOf_cecCheckBytesHybridSpec _ hs)
    hhas hhrs hdec haux hsub hwf hname hmem hft hmemTopo guestCert hacyc hbound hbound64
    hostCert hh k_g k_h hc_g hc_h hu h8 h32 h64

/-- Target-generic arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"`
(`cecCheckBytesHybridSpec`) composing `cecHybPlanLinked_moduleOk` + `hostCert` with ANY
`validateModule`-checked, `Fn.renorm`-materialized Wasm guest `LinkedCertScc` (`0` `ModuleOk` and
`0` `decodeNormalizeAndLowerWasm` hypotheses). -/
theorem cec_check_bytes_hybrid_fnSpec_of_validate_renorm
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl cecHybPlanLinkedMod [(wasmGuestExtern.sig, guestBound)]
      [] 0 maxBH)
    (hh : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog hh) k_h)
    (hu : T.LabelsUnique hh)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined hh "cec_check_bytes_hybrid" ∧
      T.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (hostCert.bound "cec_check_bytes_hybrid") 0 := by
  have hhas : lt.legalSig cecCheckBytesHybridFn.as = cecCheckBytesHybridFn.as := by
    simp [cecCheckBytesHybridFn, LegalTarget.legalSig, h64]
  have hhrs : lt.legalSig cecCheckBytesHybridFn.rs = cecCheckBytesHybridFn.rs := by
    simp [cecCheckBytesHybridFn, LegalTarget.legalSig, h64]
  exact linked_certScc_host_fnSpec_of_validate_renorm cecHybPlanLinkedMod cecHybPlanLinkedEnv
    "arisca_wasm_solve_aig" cecHybPlanLinked_moduleOk rfl
    (cecHybLinkedEnvOf_noExit _)
    (fun xs m Q X h => cecHybPlanLinkedEnv_elim_wasmGuest h)
    (cecCheckBytesHybridFn_mem_linked (kissatModule.inlinePlan fullPlan))
    cecCheckBytesHybridSpec
    (fun _ _ _ _ hs => cecHybLinkedEnvOf_cecCheckBytesHybridSpec _ hs)
    hhas hhrs hval haux hsub hwf hname hmem hft hmemTopo guestCert hacyc hbound hbound64
    hostCert hh k_g k_h hc_g hc_h hu h8 h32 h64

private theorem cec_check_bytes_hybrid_sound_of_fnSpec (A : BenchAbi) [PostPairOk A.T]
    {hh : A.T.mach.Host} {hostBound : Nat}
    (hfn : A.T.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec hostBound 0)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = vmCtx) (ha5 : A.argAt 5 s = hdPtr)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆ A.entryFrame s ra hostBound ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 ∨
            A.retGpr (A.T.mach.data st) = cecSat64 ∨
            A.retGpr (A.T.mach.data st) = cecReject64) ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (A.retGpr (A.T.mach.data st) = cecSat64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s hostBound ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes_hybrid")) := by
  have hspec :
      cecCheckBytesHybridSpec (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m
        (fun (res, ()) m' =>
          ∃ workBs' : List UInt8,
            workBs'.length = d.work_cap.toNat ∧
            (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) ∧
            (res = cecAccept64 →
              ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
            (res = cecSat64 →
              ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
            (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
              bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
              cecWasmMem vmCtx memBase memCap ⋆ Rm) m')
        (fun _ _ _ _ => False) :=
    ⟨d, probBs, hintsBs, workBs, memBase, memCap, Rm, hplen, hhlen, hwlen, hm,
      fun _ workBs' _ hwl hdom h20 h10 hm' => ⟨workBs', hwl, hdom, h20, h10, hm'⟩⟩
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_6 ha0 ha1 ha2 ha3 ha4 ha5) hsp hmem)
  rintro st ⟨hpc, hcs, hspR, m', ⟨workBs', hwl, hdom, h20, h10, hbm'⟩, hmem'⟩
  exact ⟨hpc, hcs, hspR, workBs', m', hwl, hdom, h20, h10, hbm', hmem'⟩

/-- Arbitrary-host `BenchAbi` `Eventually` soundness for `"cec_check_bytes_hybrid"` covering
both `retGpr = 20#64 → MiterEquiv` and `retGpr = 10#64 → MiterNonEquiv`, return-code domain
`{20#64, 10#64, 0#64}`, callee-saved/SP restoration, and hybrid buffer/Wasm SFI framing. -/
theorem cec_check_bytes_hybrid_sound_of_plan_cert (A : BenchAbi) [PostPairOk A.T]
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl cecHybPlanLinkedMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    (h8 : A.lt.legalTys i8 = [i8]) (h32 : A.lt.legalTys i32 = [i32])
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = vmCtx) (ha5 : A.argAt 5 s = hdPtr)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆
      A.entryFrame s ra (hostCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 ∨
            A.retGpr (A.T.mach.data st) = cecSat64 ∨
            A.retGpr (A.T.mach.data st) = cecReject64) ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (A.retGpr (A.T.mach.data st) = cecSat64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (hostCert.bound "cec_check_bytes_hybrid") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes_hybrid")) :=
  cec_check_bytes_hybrid_sound_of_fnSpec A
    (cec_check_bytes_hybrid_fnSpec_of_plan_cert hdec haux hsub hwf hname hmemW hft hmemTopo
      guestCert hacyc hbound hbound64 hostCert hh k_g k_h hc_g hc_h hu
      h8 h32 A.legalSig_i64).2
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem

/-- Arbitrary-host `BenchAbi` `Eventually` soundness for `"cec_check_bytes_hybrid"` using a
`validateModule`-checked, `Fn.renorm`-materialized Wasm guest `LinkedCertScc`. -/
theorem cec_check_bytes_hybrid_sound_of_validate_renorm (A : BenchAbi) [PostPairOk A.T]
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl cecHybPlanLinkedMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    (h8 : A.lt.legalTys i8 = [i8]) (h32 : A.lt.legalTys i32 = [i32])
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = vmCtx) (ha5 : A.argAt 5 s = hdPtr)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆
      A.entryFrame s ra (hostCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 ∨
            A.retGpr (A.T.mach.data st) = cecSat64 ∨
            A.retGpr (A.T.mach.data st) = cecReject64) ∧
          (A.retGpr (A.T.mach.data st) = cecAccept64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (A.retGpr (A.T.mach.data st) = cecSat64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (hostCert.bound "cec_check_bytes_hybrid") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes_hybrid")) :=
  cec_check_bytes_hybrid_sound_of_fnSpec A
    (cec_check_bytes_hybrid_fnSpec_of_validate_renorm hval haux hsub hwf hname hmemW hft hmemTopo
      guestCert hacyc hbound hbound64 hostCert hh k_g k_h hc_g hc_h hu
      h8 h32 A.legalSig_i64).2
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem

/-- Arbitrary-host `BenchAbi` `Eventually` accept-soundness projection
(`retGpr = 20#64 → MiterEquiv`) with callee-saved/SP/Wasm SFI frame preservation. -/
theorem cec_check_bytes_hybrid_accept_sound_of_plan_cert (A : BenchAbi) [PostPairOk A.T]
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl cecHybPlanLinkedMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    (h8 : A.lt.legalTys i8 = [i8]) (h32 : A.lt.legalTys i32 = [i32])
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = vmCtx) (ha5 : A.argAt 5 s = hdPtr)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆
      A.entryFrame s ra (hostCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = cecAccept64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (hostCert.bound "cec_check_bytes_hybrid") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes_hybrid")) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcs, hspR, workBs', m', hwl, _, h20, _, hbm', hm'⟩ =>
      ⟨hpc, hcs, hspR, h20, workBs', m', hwl, hbm', hm'⟩)
    (cec_check_bytes_hybrid_sound_of_plan_cert A hdec haux hsub hwf hname hmemW hft hmemTopo
      guestCert hacyc hbound hbound64 hostCert hh k_g k_h hc_g hc_h hu h8 h32
      probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
      m Rm R s ra hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem)

/-- Arbitrary-host `BenchAbi` `Eventually` counterexample-soundness projection
(`retGpr = 10#64 → MiterNonEquiv`) with callee-saved/SP/Wasm SFI frame preservation. -/
theorem cec_check_bytes_hybrid_cex_sound_of_plan_cert (A : BenchAbi) [PostPairOk A.T]
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl cecHybPlanLinkedMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    (h8 : A.lt.legalTys i8 = [i8]) (h32 : A.lt.legalTys i32 = [i32])
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = vmCtx) (ha5 : A.argAt 5 s = hdPtr)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆
      A.entryFrame s ra (hostCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = cecSat64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (hostCert.bound "cec_check_bytes_hybrid") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes_hybrid")) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcs, hspR, workBs', m', hwl, _, _, h10, hbm', hm'⟩ =>
      ⟨hpc, hcs, hspR, h10, workBs', m', hwl, hbm', hm'⟩)
    (cec_check_bytes_hybrid_sound_of_plan_cert A hdec haux hsub hwf hname hmemW hft hmemTopo
      guestCert hacyc hbound hbound64 hostCert hh k_g k_h hc_g hc_h hu h8 h32
      probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
      m Rm R s ra hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem)

/-- Arbitrary-host `BenchAbi` `Eventually` accept-soundness projection (`retGpr = 20#64 →
MiterEquiv`) using a `validateModule`-checked, `Fn.renorm`-materialized Wasm guest
`LinkedCertScc`. -/
theorem cec_check_bytes_hybrid_accept_sound_of_validate_renorm (A : BenchAbi) [PostPairOk A.T]
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl cecHybPlanLinkedMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    (h8 : A.lt.legalTys i8 = [i8]) (h32 : A.lt.legalTys i32 = [i32])
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = vmCtx) (ha5 : A.argAt 5 s = hdPtr)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆
      A.entryFrame s ra (hostCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = cecAccept64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (hostCert.bound "cec_check_bytes_hybrid") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes_hybrid")) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcs, hspR, workBs', m', hwl, _, h20, _, hbm', hm'⟩ =>
      ⟨hpc, hcs, hspR, h20, workBs', m', hwl, hbm', hm'⟩)
    (cec_check_bytes_hybrid_sound_of_validate_renorm A hval haux hsub hwf hname hmemW hft hmemTopo
      guestCert hacyc hbound hbound64 hostCert hh k_g k_h hc_g hc_h hu h8 h32
      probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
      m Rm R s ra hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem)

/-- Arbitrary-host `BenchAbi` `Eventually` counterexample-soundness projection
(`retGpr = 10#64 → MiterNonEquiv`) using a `validateModule`-checked, `Fn.renorm`-materialized
Wasm guest `LinkedCertScc`. -/
theorem cec_check_bytes_hybrid_cex_sound_of_validate_renorm (A : BenchAbi) [PostPairOk A.T]
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl cecHybPlanLinkedMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    (h8 : A.lt.legalTys i8 = [i8]) (h32 : A.lt.legalTys i32 = [i32])
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (ha0 : A.argAt 0 s = probPtr) (ha1 : A.argAt 1 s = probLen)
    (ha2 : A.argAt 2 s = hintsPtr) (ha3 : A.argAt 3 s = hintsLen)
    (ha4 : A.argAt 4 s = vmCtx) (ha5 : A.argAt 5 s = hdPtr)
    (hsp : A.stackPre s ra)
    (hmem : A.T.mach.mem s =⋆ Eq m ⋆
      A.entryFrame s ra (hostCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = cecSat64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            Eq m' ⋆ A.exitFrame s (hostCert.bound "cec_check_bytes_hybrid") ⋆ R))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_bytes_hybrid")) :=
  eventually_weaken _ _ _ _
    (fun _ ⟨hpc, hcs, hspR, workBs', m', hwl, _, _, h10, hbm', hm'⟩ =>
      ⟨hpc, hcs, hspR, h10, workBs', m', hwl, hbm', hm'⟩)
    (cec_check_bytes_hybrid_sound_of_validate_renorm A hval haux hsub hwf hname hmemW hft hmemTopo
      guestCert hacyc hbound hbound64 hostCert hh k_g k_h hc_g hc_h hu h8 h32
      probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
      m Rm R s ra hplen hhlen hwlen hm ha0 ha1 ha2 ha3 ha4 ha5 hsp hmem)

end LeanQbe.T.Examples.Cec.HybLinkedPlanBridge
