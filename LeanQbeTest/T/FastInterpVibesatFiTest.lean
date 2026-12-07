/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.VibesatFi
import LeanQbe.T.Examples.FastInterp.VibesatFiLemmas
import LeanQbe.T.Examples.FastInterp.VibesatFiDetOrRun
import LeanQbe.T.Examples.FastInterp.VibesatFiDet
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FlatInterp
import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.VibesatFi
meta import LeanQbe.T.Examples.FastInterp.VibesatFiLemmas
meta import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
meta import LeanQbe.T.Examples.Vibesat.Proofs.Full
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Notation

/-!
# Vibesat FastInterp + Theorem B Test & Axiom Audit Suite (`FastInterpVibesatFiTest`)

Exercises and audits all `sd4b-vibesat-fi` deliverables (`0` `public import`s for `[M6]`
leaf-test hygiene, `0` ISA imports, `<= std3` axioms, `0` unsafe):
1. Lowering, signature, `checkAcyclic`, sizing, `fiSupported`, and runtime `FastInterp.compile`
   + pure-Lean bytecode VM execution checks on `vibesatFiAllMod` (`484` fns including the shipped
   `11`-fn Wasm `XorGauss` guest linked via `linkGuestWithHost`, testing UNSAT `20`, SAT `10`, and
   `vibesatFiRecheckModelBA`).
2. Strict mock callee (`vibesat_solve_bytes`) base-0 `interpFn` checks verifying null/short/OOB
   guards, 64-byte alignment padding, and exact forwarded 5 inner arguments.
3. Minimal validated Wasm guest instantiation (`dummyWm`) of `vibesatFi_spec6At`,
   `vibesatFi_verified6`, `vibesatFi_runFastInterpRc_sound`, and
   `vibesatFi_runFastInterpWith_unsat`.
4. Theorem B type-level instantiation checks (`vibesatFi_run_eq_irDet`,
   `vibesatFi_eq_native_zero_work`, `vibesatFiLinkedModOf_eq_native_zero_work`).
5. Single-line `#print axioms` audit (`<= std3`, `0` unsafe) across EVERY exported theorem of
   `VibesatFiLemmas`, `VibesatFiDetOrRun`, and `VibesatFiDet`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpVibesatFiTest

open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Kissat.KissatCertCommon
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc

/-! ## 1. Lowering, Signature, Acyclicity & Sizing Checks -/

#guard vibesat_solve_fi.name == "vibesat_solve_fi"
#guard vibesat_solve_fi.as == [i64, i64, i64, i64, i64, i64]
#guard vibesat_solve_fi.rs == [i64]
#guard vibesatFiWrapMod.checkAcyclic == true
#guard vibesatFiWrapMod.exits == []
#guard vibesatFiWrapMod.externs == [vibesatSolveBytesExtern]
#guard vibesatFiMinWasmCarveWorkCap == 1048576
#guard vibesatFiOutlen 0x200000 == 0x200040
#guard vibesatFiOutlenPolicy.sizeFor 100 == 0x200040

/-! ## 2. Strict Mock Callee: Base-0 Forwarding, Bounds & 64-Byte Alignment -/

private def mockVibesatFn : Fn :=
  tqbe $vibesat_solve_bytes(%cp:l, %cl:l, %wp:l, %wc:l, %fl:l) -> l {
    %z1:b = ceql %cp, 0
    jnz %z1, { ret 999 }, {
      %z2:b = ceql %wp, 0
      jnz %z2, { ret 998 }, {
        %a:l = and %wp, 63
        %bada:b = cnel %a, 0
        jnz %bada, { ret 997 }, {
          %t1:l = mul %cp, 1000000
          %t2:l = mul %cl, 10000
          %t3:l = mul %wp, 100
          %t4:l = mul %wc, 10
          %s1:l = add %t1, %t2
          %s2:l = add %t3, %t4
          %s3:l = add %s1, %s2
          %s4:l = add %s3, %fl
          ret %s4
        }
      }
    }
  }

private def mockChecksum (cp cl wp wc fl : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (cp * 1000000 + cl * 10000 + wp * 100 + wc * 10 + fl)

private def mockVibesatFiMod : Module :=
  vibesatFiModOf { fns := [mockVibesatFn], externs := [], exits := [] }

private def runMockVibesatFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockVibesatFiMod 64 vibesat_solve_fi (fiCanonArgs bs1.length bs2.length n)
      ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

-- Short input (`< 16` bytes) returns `0#64`.
#guard runMockVibesatFi [1, 2, 3] [] 256 == some 0#64
-- Padding exceeds `n` (`len1 = 19, len2 = 0 => pad = 45, n = 44`) returns `0#64`.
#guard runMockVibesatFi (vibesatFiInput1List 77 [1, 2, 3]) [] 44 == some 0#64
-- Exact boundary (`len1 = 19, len2 = 0 => w = 64, pad = 45, n = 45 => cap = 0`) forwards
-- `(cp=16, cl=3, wp=64, wc=0, fuel=77)`.
#guard runMockVibesatFi (vibesatFiInput1List 77 [1, 2, 3]) [] 45 ==
  some (mockChecksum 16 3 64 0 77)
-- Aligned workspace with `bs2` (`len1 = 21, len2 = 2 => w = 64, pad = 41, n = 41 + 128`).
#guard runMockVibesatFi (vibesatFiInput1List 123 [1, 2, 3, 4, 5]) [6, 7] (41 + 128) ==
  some (mockChecksum 16 5 64 128 123)

/-! ## 3. Minimal Validated Wasm Guest Instantiation & Live `vibesatFiAllMod` Compile Check -/

private def dummyWf : WFunc :=
  { name := "vibesat_wasm_xorgauss", typeIdx := 0, locals := [], body := [.i32_const 2#32] }

private def dummyWm : WModule :=
  { types := [⟨[.i32, .i32, .i32], [.i32]⟩]
    funcs := [dummyWf]
    memory := some { initPages := 1, maxPages := none }
    globals := [] }

private def dummyQm : Module :=
  lowerModule dummyWm

private theorem dummy_val_ok : validateModule dummyWm = true := by decide
private theorem dummy_acyclic : dummyQm.checkAcyclic = true :=
  lowerModule_checkAcyclic dummy_val_ok (by decide)

private theorem dummy_disj :
    ∀ nm ∈ dummyQm.fns.map Fn.name, nm ∉ vibesatHostFns.map Fn.name := by
  intro nm hnm hhost
  have hnames : dummyQm.fns.map Fn.name = ["vibesat_wasm_xorgauss"] := rfl
  rw [hnames] at hnm
  have hneq : nm = "vibesat_wasm_xorgauss" := List.mem_singleton.mp hnm
  rw [← vibesatHostSpecs_names] at hhost
  have hcheck :
      (vibesatHostSpecs.map SpecEntry.name).all (· != "vibesat_wasm_xorgauss") = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hcheck nm hhost
  subst hneq
  simp at h1

private theorem dummy_fresh : "vibesat_solve_fi" ∉ dummyQm.fns.map Fn.name := by
  have hnames : dummyQm.fns.map Fn.name = ["vibesat_wasm_xorgauss"] := rfl
  rw [hnames]
  decide

private def checkDummyVerified6 {prog : Prog}
    (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod dummyQm)) = .ok prog) :
    Verified6 :=
  vibesatFi_verified6 dummy_val_ok rfl (fun _ h => h) dummy_acyclic rfl rfl
    List.mem_cons_self rfl rfl rfl List.mem_cons_self dummy_disj dummy_fresh hc

-- End-to-end runtime bytecode compilation + verified pure-Lean VM execution checks (`20` UNSAT,
-- `10` SAT + `vibesatFiRecheckModelBA`) plus full `484`-fn `vibesatFiAllMod` compile check.
#guard
  let unsatCnf : ByteArray := vibesatFiInput1 100000 ("p cnf 1 2\n1 0\n-1 0\n").toUTF8
  let satCnfBytes : ByteArray := ("p cnf 2 2\n1 2 0\n-1 2 0\n").toUTF8
  let satCnf : ByteArray := vibesatFiInput1 100000 satCnfBytes
  let work : Nat := 16384
  let dummyOk :=
    match hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod dummyQm)) with
    | .error _ => false
    | .ok prog =>
      let v := checkDummyVerified6 hc
      if h1 : unsatCnf.size + 0 + work < USize.size then
        if h2 : satCnf.size + 0 + work < USize.size then
          let rcU := runFastInterpRc v unsatCnf ByteArray.empty work trivial h1
          let resS := runFastInterp v satCnf ByteArray.empty work trivial h2
          let obsS := vibesatFiObs satCnf.size 0 resS.1 resS.2
          prog.fns.size == 474 &&
          rcU == 20 &&
          resS.1 == 10 &&
          vibesatFiRecheckModelBA satCnfBytes obsS.model
        else false
      else false
  let allOk :=
    vibesatFiAllMod.checkAcyclic &&
    vibesatFiAllMod.externs.isEmpty &&
    vibesatFiAllMod.exits.isEmpty &&
    vibesatFiAllMod.fiSupported &&
    match FastInterp.compile vibesatFiAllMod with
    | .ok prog => prog.fns.size == 484 && (prog.findFn "vibesat_solve_fi").isSome
    | .error _ => false
  dummyOk && allOk

/-! ## 4. Theorem B Type-Level Instantiation Checks -/

example {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (hFresh : "vibesat_solve_fi" ∉ topoMod.fns.map Fn.name) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ {prog : Prog}
        (hc : FastInterp.compile (vibesatFiModOf (vibesatLinkedMod topoMod)) = .ok prog)
        (bs1 bs2 : ByteArray) (n : Nat)
        (_h16 : 16 ≤ bs1.size) (_hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
        (_h56 : bs1.size + bs2.size + n < 2 ^ 56) (hFit : bs1.size + bs2.size + n < USize.size),
        let ⟨hv, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
        let V := vibesatFi_verified6 hv haux (fun f hf => hqm ▸ hsub f hf) hacyc hext hexits
          hwf hnm hmem hty hfEntry (hdisj_host_of_inl hdisj) hFresh hc
        let fiRes := runFastInterp V bs1 bs2 n trivial hFit
        let fiObs := vibesatFiObs bs1.size bs2.size fiRes.1 fiRes.2
        let cnf := FiHdr.payload bs1.data.toList
        let cap := fiInnerWorkCap bs1.size bs2.size n
        let fuel := readU64LE bs1.data.toList 0
        fiObs.rc.toBitVec = (F cnf (List.replicate cap 0) fuel).1 := by
  obtain ⟨F, _, hrun⟩ := vibesatFi_run_eq_irDet hdec haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry hdisj hGuestEntrySig hGuestReloc hFresh
  refine ⟨F, fun {prog} hc bs1 bs2 n h16 hpad h56 hFit => ?_⟩
  obtain ⟨rc, mem', _, hres, _, _, _, _, _, _, _, _, hobs_rc, _⟩ :=
    hrun hc bs1 bs2 n h16 hpad h56 hFit
      (fun rc mem' => (rc, extractOut bs1.size bs2.size n mem'))
  have h1 : runFastInterp
      (vibesatFi_verified6 (decodeNormalizeAndLowerWasm_ok hdec).1 haux
        (fun f hf => (decodeNormalizeAndLowerWasm_ok hdec).2 ▸ hsub f hf)
        hacyc hext hexits hwf hnm hmem hty hfEntry (hdisj_host_of_inl hdisj) hFresh hc)
      bs1 bs2 n trivial hFit = (rc, extractOut bs1.size bs2.size n mem') := hres
  dsimp only
  rw [h1]
  exact hobs_rc

example (A : ArchKissatAbi) [PostPairOk A.T] {maxBG maxBH guestBound : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm : Module}
    {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ (vibesatTopoGuestMod qm.fns).fns)
    (hdisj : ∀ nm ∈ (vibesatTopoGuestMod qm.fns).fns.map Fn.name,
      nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints
      (vibesatTopoGuestMod qm.fns).fns = true)
    (guestCert : LinkedCertScc A.T A.L A.lt A.hcl (vibesatTopoGuestMod qm.fns) [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ guestBound)
    (hmax : guestBound + A.T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert A.T A.L A.lt A.hcl vibesatHostInlMod [(vibesatWasmExtSig, guestBound)]
      [] 0 maxBH)
    (h32 : A.lt.legalTys i32 = [i32]) (h64 : A.lt.legalTys i64 = [i64])
    (hFresh : "vibesat_solve_fi" ∉ (vibesatTopoGuestMod qm.fns).fns.map Fn.name)
    (hh : A.T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (A.T.mach.prog hh) k_g)
    (hc_h : hostCert.code.IsInfixAt (A.T.mach.prog hh) k_h)
    (hu : A.T.LabelsUnique hh)
    {prog : Prog} (hc : FastInterp.compile (vibesatFiLinkedModOf qm.fns) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat)
    (h16 : 16 ≤ bs1.size) (hpad : fiInnerWorkPad bs1.size bs2.size ≤ n)
    (h56 : bs1.size + bs2.size + n < 2 ^ 56) (hFit : bs1.size + bs2.size + n < USize.size)
    (inPtr workPtr : BitVec 64)
    (hbuf : DetBuffersOk inPtr workPtr (FiHdr.payload bs1.data.toList).length
      (fiInnerWorkCap bs1.size bs2.size n))
    (hdj : DisjointBytes inPtr (FiHdr.payload bs1.data.toList).length
      workPtr (fiInnerWorkCap bs1.size bs2.size n))
    (s : A.T.mach.MData) (ra : A.T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : A.args5Ok s inPtr (BitVec.ofNat 64 (FiHdr.payload bs1.data.toList).length)
      workPtr (BitVec.ofNat 64 (fiInnerWorkCap bs1.size bs2.size n))
      (readU64LE bs1.data.toList 0))
    (hsp : A.stackPre s ra)
    (hmemPre : (A.T.mach.mem s =⋆
      Eq (((FiHdr.payload bs1.data.toList).At inPtr).union
        ((List.replicate (fiInnerWorkCap bs1.size bs2.size n) 0).At workPtr)) ⋆
      A.entryFrame s ra (hostCert.bound "vibesat_solve_bytes") ⋆ R)) :=
  vibesatFiLinkedModOf_eq_native_zero_work A hdec haux hwf hnm hmem hty hfEntry hdisj
    hGuestEntrySig hGuestReloc guestCert hacyc hble hmax hostCert h32 h64 hFresh hh k_g k_h
    hc_g hc_h hu hc bs1 bs2 n h16 hpad h56 hFit inPtr workPtr hbuf hdj s ra R hargs hsp hmemPre

/-! ## 5. Single-Line Axiom Audit (`<= std3`, `0` unsafe) -/

#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_externs
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_exits
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_entry_mem
#print axioms LeanQbe.T.Examples.FastInterp.linkGuestWithHost_eq_vibesatLinkedMod
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_eq_fiLinked
#print axioms LeanQbe.T.Examples.FastInterp.vibesatLinkedMod_eq_closed
#print axioms LeanQbe.T.Examples.FastInterp.vibesatHostFns_no_vibesat_solve_fi
#print axioms LeanQbe.T.Examples.FastInterp.vibesatLinkedMod_fresh_fi
#print axioms LeanQbe.T.Examples.FastInterp.vibesatSolveBytesExtern_sig_mem_linked
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_wp_pass
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_dual_wp
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiModOfDual_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.vibesatLinkedMod_namesNodup_of_disj
#print axioms LeanQbe.T.Examples.FastInterp.vibesatLinkedMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinked_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_solve_fi_base0_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_verified6
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_runFastInterpWith_sound
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_runFastInterpWith_unsat
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_spec6At
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_verified6
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_runFastInterpRc_sound
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_runFastInterpWith_sound
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_runFastInterpWith_unsat
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_runFastInterpRc_eq_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiRecheckModel_sound
#print axioms LeanQbe.T.Examples.FastInterp.vibesatHostFns_opsDet
#print axioms LeanQbe.T.Examples.FastInterp.vibesatLinkedMod_opsDet
#print axioms LeanQbe.T.Examples.FastInterp.vibesatHostModule_ok_orRun
#print axioms LeanQbe.T.Examples.FastInterp.vibesat_linked_solve_bytes_fnSpec_orRun
#print axioms LeanQbe.T.Examples.FastInterp.hdisj_host_of_inl
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_detOutcome_eq_inner
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_runFastInterpWith_eq_inner
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_run_eq_irDet
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFi_eq_native_zero_work
#print axioms LeanQbe.T.Examples.FastInterp.vibesatFiLinkedModOf_eq_native_zero_work

end LeanQbeTest.T.FastInterpVibesatFiTest
