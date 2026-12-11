/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SundanceProcBridge
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
public import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk0
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk1
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk2
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk3
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk4
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SSk5
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk0
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk1
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk2
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk3
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk4
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk5
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk6
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk7
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk8
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk9
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk10
import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk11
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SCert
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SMeta
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SLit
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk0
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk1
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk2
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk3
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk4
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk5
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk6
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk7
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk8
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk9
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk10
meta import LeanQbe.T.Amd64.Examples.NativeCheckCoreExt.SChk11

/-!
# Closed Host-Free x86-64 `byteSem` Realization of the `CheckCoreExt` Checker
(`LeanQbe.T.Amd64.Examples.NativeCheckCoreExt`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `cceImg`: kernel-validated `Nat`-literal x86-64 machine-code image of `cceX64Cert.code`
  (`401` functions, assembled from `23` sharded `ImageCheck` slices).
- `checkCoreExtRealX64 : Realization byteSem checkCoreExtUnit`: closed host-free realization for
  `cpc_check_sundance_core_bytes` and `cpc_check_phase1_core_bytes`, checked for `abiClean`.
- `checkCoreExtX64_sundance_spec`: closed host-free `CodeImage.Spec` (`byteSem`) for
  `cpc_check_sundance_core_bytes`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCheckCoreExt

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image cceImg := cceX64Cert.code
  from [ds0, ds1, ds2, ds3, ds4, ds5, ds6, ds7, ds8, ds9, ds10, ds11, ds12, ds13, ds14, ds15, ds16,
    ds17, ds18, ds19, ds20, ds21, ds22]
  with [chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, chk9, chk10, chk11, chk12, chk13,
    chk14, chk15, chk16, chk17, chk18, chk19, chk20, chk21, chk22]
  using cceMeta
  proof cceCode_eq_flatten

public theorem cce_abiClean : abiClean cceX64Cert.code = true := by
  rw [cceCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    abiClean_ds6, abiClean_ds7, abiClean_ds8, abiClean_ds9, abiClean_ds10, abiClean_ds11,
    abiClean_ds12, abiClean_ds13, abiClean_ds14, abiClean_ds15, abiClean_ds16, abiClean_ds17,
    abiClean_ds18, abiClean_ds19, abiClean_ds20, abiClean_ds21, abiClean_ds22, Bool.and_self]

public theorem cce_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cceImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (cceImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg cceX64Cert.code = true
  rw [cceCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, noBareRel_ds4, noBareRel_ds5,
    noBareRel_ds6, noBareRel_ds7, noBareRel_ds8, noBareRel_ds9, noBareRel_ds10, noBareRel_ds11,
    noBareRel_ds12, noBareRel_ds13, noBareRel_ds14, noBareRel_ds15, noBareRel_ds16, noBareRel_ds17,
    noBareRel_ds18, noBareRel_ds19, noBareRel_ds20, noBareRel_ds21, noBareRel_ds22, Bool.and_self]

public theorem cceImg_ok :
    ImageOk cceImg ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] :=
  ImageOk.of_checkValidNat cceImg.valid

/-- Closed host-free x86-64 `byteSem` realization of `checkCoreExtUnit` (`0` `hbuild`,
`abiClean`, `<= std3`, `@[expose]` for `runExec` discovery). -/
@[expose, native_realization] public noncomputable def checkCoreExtRealX64 :
    Realization byteSem checkCoreExtUnit :=
  realizeLinked checkCoreExtUnit cceX64Cert (by decide)
    cceImg ["cpc_check_sundance_core_bytes", "cpc_check_phase1_core_bytes"] cceImg_ok
    cceImg.hostOf cceImg.loaded cce_abiClean cce_noBareRelLabel

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `cpc_check_sundance_core_bytes`. -/
public theorem checkCoreExtX64_sundance_spec (workLen : Nat := 65536) :
    cceImg.Spec byteSem (checkCoreExtSundanceDom workLen) "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) checkCoreExtSundancePost :=
  checkCoreExtRealX64.lift List.mem_cons_self (checkCoreExtSundance_callSpec workLen)

/-- End-to-end host-free x86-64 `byteSem` `Prob.UnsatDt` soundness (`<= std3`) for
`cpc_check_sundance_core_bytes`. -/
public theorem checkCoreExtX64_sundance_unsatDt_sound {workLen : Nat}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {obs : NativeObs}
    (hdom : checkCoreExtSundanceDom workLen #[in0, cert] = true)
    (hret : cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi workLen) #[in0, cert] obs)
    (hrc : obs.rc = 1#64) (hsp : splitIn0 in0 = some (p, rom)) :
    LeanQbe.T.Examples.Cpc.Wire.DtDeclsWf p ∧ p.UnsatDt :=
  checkCoreExt_sundance_unsatDt_sound
    (checkCoreExtRealX64.returns (P := checkCoreExtSundanceProc workLen)
      (ins := #[in0, cert]) List.mem_cons_self hdom hret)
    hrc (by simp) hsp

/-- Consistency: no contract of `cpc_check_sundance_core_bytes` is vacuous on admitted inputs. -/
public theorem checkCoreExtX64_sundance_consistent (workLen : Nat := 65536) {ins : NativeInputs}
    (hdom : checkCoreExtSundanceDom workLen ins = true) :
    ¬ QbeCallSpec checkCoreExtUnit "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) (checkCoreExtSundanceDom workLen)
        (fun _ _ => False) :=
  checkCoreExtRealX64.consistent (P := checkCoreExtSundanceProc workLen) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying
`checkCoreExtSundancePost`. -/
public theorem checkCoreExtX64_sundance_exists_returns (workLen : Nat := 65536)
    {ins : NativeInputs} (hdom : checkCoreExtSundanceDom workLen ins = true) :
    ∃ obs, cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
        (checkCoreExtSundanceAbi workLen) ins obs ∧
      (checkCoreExtSundanceProc workLen).Returns ins obs ∧ checkCoreExtSundancePost ins obs :=
  checkCoreExtRealX64.exists_returns (P := checkCoreExtSundanceProc workLen) List.mem_cons_self hdom

/-! ## Concrete Accept (`1#64`) & Reject (`0#64`) `byteSem` `Returns` Witnesses -/

private theorem checkCoreExtX64_pinned_spec (workLen : Nat := 65536) :
    cceImg.Spec (pinnedSem cceImg.hostOf) (checkCoreExtSundanceDom workLen)
      "cpc_check_sundance_core_bytes" (checkCoreExtSundanceAbi workLen) checkCoreExtSundancePost :=
  spec_of_linkedCert checkCoreExtUnit cceX64Cert (by decide)
    cceImg_ok cceImg.loaded List.mem_cons_self (checkCoreExtSundance_callSpec workLen)

private def sp0Ptr : BitVec 64 := 0x20008#64

private theorem x64InitMemAt_entryFrame (s : MachineData) (hsp : s.regs.get64 .rsp = sp0Ptr) :
    (x64BenchAbi.entryFrame s 0x1234 maxNativeStack)
      (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) := by
  have hs := x64_initMemAt_split_bound sp0Ptr 0x1234 [] maxNativeStack (Nat.le_refl _)
    (by decide) (by unfold maxNativeStack sp0Ptr; decide)
    (by unfold maxNativeArenaBytes sp0Ptr; decide)
  simp only [Nat.sub_self, List.take_zero] at hs
  rw [← eq_nil_At (sp0Ptr + 8#64), ← eq_nil_At (sp0Ptr - BitVec.ofNat 64 maxNativeStack),
    emp_sep, sep_emp] at hs
  simpa [x64BenchAbi, x64Target, x64FrameTarget, x64FramePreds, hsp] using hs

private theorem mem_At_inter_empty (bs1 bs2 : List UInt8) (a1 a2 : BitVec 64)
    (h1 : a1.toNat + bs1.length ≤ a2.toNat) (h2 : a2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At a1).inter (bs2.At a2) = ∅ := by
  rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
  intro p hp
  rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hp
  have h1' := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
  have h2' := Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp.2
  rw [get?_At bs1 a1 p (by omega)] at h1'
  rw [get?_At bs2 a2 p (by omega)] at h2'
  have hlt1 : (p - a1).toNat < bs1.length :=
    match Nat.lt_or_ge (p - a1).toNat bs1.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h1'; cases h1'
  have hlt2 : (p - a2).toNat < bs2.length :=
    match Nat.lt_or_ge (p - a2).toNat bs2.length with
    | Or.inl h => h
    | Or.inr h => by rw [List.getElem?_eq_none h] at h2'; cases h2'
  simp only [BitVec.toNat_sub] at hlt1 hlt2
  have := p.isLt; have := a1.isLt; have := a2.isLt
  omega

private theorem cceImg_hfit0 :
    (0x400000 : Int64).toUInt64.toNat + cceImg.text.size < 2 ^ 64 := by
  have hsz : cceImg.text.size < 2 ^ 63 := cceImg_ok.size_lt
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsz _) (by decide)

private theorem cceImg_hosts : HostsImage cceImg cceX64Cert.code cceImg.hostOf :=
  cceImg.loaded

private theorem cceImg_hc : cceX64Cert.code.IsInfixAt (cceImg.hostOf 0x400000).prog 0 :=
  (cceImg_hosts 0x400000 cceImg_hfit0).1

private theorem cceImg_hload :
    X64V2CodeLoaded XedKrakenDecodeRel cceImg 0x400000 (cceImg.hostOf 0x400000) :=
  (cceImg_hosts 0x400000 cceImg_hfit0).2

private def acceptInBufs : List (BitVec 64 × List UInt8) :=
  [(nvProbPtr, nvAcceptProbBytes), (nvAcceptCertPtr, nvAcceptCertBytes)]

private def acceptScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr, nvWorkBs)]

private noncomputable def acceptState0 : MachineData :=
  { regs := { rdi := 0x1100, rsi := 104, rdx := 0x1168, rcx := 88,
              r8 := 0x1000, r9 := 256, rsp := 0x20008 },
    dmem := nvAcceptMem.union (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) }

private theorem acceptBufs_arenaMem :
    (arenaMem acceptInBufs ⋆ arenaMem acceptScrBufs) nvAcceptMem := by
  have hl_w : nvWorkBs.length = 256 := nvWorkBs_length
  have hl_p : nvAcceptProbBytes.length = 104 := nvAcceptProbBytes_length
  have hl_c : nvAcceptCertBytes.length = 88 := nvAcceptCertBytes_length
  have hl_wp : (nvWorkBs ++ nvAcceptProbBytes).length = 360 := by
    rw [List.length_append, hl_w, hl_p]
  have hsep1 := Mem.At_append_sep (nvWorkBs ++ nvAcceptProbBytes) nvAcceptCertBytes nvWorkPtr
    (by rw [hl_wp, hl_c]; decide)
  have hsep2 := Mem.At_append_sep nvWorkBs nvAcceptProbBytes nvWorkPtr
    (by rw [hl_w, hl_p]; decide)
  have hadr1 : nvWorkPtr + BitVec.ofNat 64 (nvWorkBs ++ nvAcceptProbBytes).length =
      nvAcceptCertPtr := by rw [hl_wp]; rfl
  have hadr2 : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  have hself : Eq (nvAcceptSlabBytes.At nvWorkPtr) nvAcceptMem := rfl
  rw [show nvAcceptSlabBytes = (nvWorkBs ++ nvAcceptProbBytes) ++ nvAcceptCertBytes from rfl,
    hsep1, hadr1, hsep2, hadr2] at hself
  dsimp only [acceptInBufs, acceptScrBufs, arenaMem]
  rw [sep_emp, sep_emp]
  exact sep_cast hself (by ac_rfl)

private theorem accept_disj :
    nvAcceptMem.inter (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) = ∅ :=
  mem_At_inter_empty nvAcceptSlabBytes
    ((stackZeros maxNativeStack ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++ [])
    nvWorkPtr (sp0Ptr - BitVec.ofNat 64 maxNativeStack)
    (by
      have hlen : nvAcceptSlabBytes.length = 448 := by
        rw [nvAcceptSlabBytes, List.length_append, List.length_append,
          nvWorkBs_length, nvAcceptProbBytes_length, nvAcceptCertBytes_length]
      have hsp : (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat = 0x18008 := by
        unfold sp0Ptr maxNativeStack; decide
      have hwk : nvWorkPtr.toNat = 0x1000 := rfl
      omega)
    (by
      rw [List.length_append, List.length_append, stackZeros_length, Int.toBytes_length,
        List.length_nil]
      unfold sp0Ptr maxNativeStack; decide)

private theorem accept_dmem_max :
    (acceptState0.dmem =⋆
      (arenaMem acceptInBufs ⋆ arenaMem acceptScrBufs) ⋆
      x64BenchAbi.entryFrame acceptState0 0x1234 maxNativeStack ⋆ emp) := by
  rw [sep_assoc, sep_iff]
  refine ⟨nvAcceptMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
    rfl, accept_disj, acceptBufs_arenaMem, ?_⟩
  rw [sep_emp]; exact x64InitMemAt_entryFrame acceptState0 rfl

private theorem nvAccept_conforming :
    ∃ R, X64ConformingCall cceImg 0x400000 (checkCoreExtSundanceAbi nvWorkLen)
      #[nvAcceptProbBytes, nvAcceptCertBytes] acceptInBufs acceptScrBufs
      acceptState0 0x1234 maxNativeStack R := by
  refine ⟨emp,
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [acceptInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [nvAcceptProbBytes_length]; decide
        · rw [nvAcceptCertBytes_length]; decide
      no_wrap_scr := by
        intro b hb; simp only [acceptScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        rw [nvWorkBs_length]; decide
      abi_wf := by
        simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, checkCoreExtSundanceAbi,
          NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => rfl
        | 1, _, _ =>
          change acceptState0.regs.get64 .rsi = BitVec.ofNat 64 nvAcceptProbBytes.length
          rw [nvAcceptProbBytes_length]; rfl
        | 2, _, _ => rfl
        | 3, _, _ =>
          change acceptState0.regs.get64 .rcx = BitVec.ofNat 64 nvAcceptCertBytes.length
          rw [nvAcceptCertBytes_length]; rfl
        | 4, _, _ => rfl
        | 5, _, _ =>
          change acceptState0.regs.get64 .r9 = BitVec.ofNat 64 nvWorkBs.length
          rw [nvWorkBs_length]; rfl
      stack_pre := by decide
      mem_sep := accept_dmem_max }⟩

private theorem nvAccept_hev (off : Nat)
    (hent : cceImg.entry? "cpc_check_sundance_core_bytes" = some off) :
    letI := cceImg.hostOf 0x400000
    Eventually (step1 (@Host.exe (cceImg.hostOf 0x400000)))
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 1#64 ∧
        ArenaReadsOuts st.data.dmem acceptScrBufs (checkCoreExtSundanceAbi nvWorkLen).outs #[])
      ⟨acceptState0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := cceImg_hload.entry_label_eq hent
  let h := cceImg.hostOf 0x400000
  have hboundLe : cceX64Cert.bound "cpc_check_sundance_core_bytes" ≤ maxNativeStack :=
    Nat.le_trans (cceX64Cert.bound_le_max "cpc_check_sundance_core_bytes") (by decide)
  obtain ⟨Plo, hShrink⟩ := x64Machine.shrink_entryFrame acceptState0 0x1234
    (cceX64Cert.bound "cpc_check_sundance_core_bytes") maxNativeStack hboundLe (by decide)
    (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) (x64InitMemAt_entryFrame acceptState0 rfl)
  have hmem : (acceptState0.dmem =⋆ Eq nvAcceptMem ⋆
      x64BenchAbi.entryFrame acceptState0 0x1234
        (cceX64Cert.bound "cpc_check_sundance_core_bytes") ⋆ Plo) := by
    rw [sep_assoc, sep_iff]
    refine ⟨nvAcceptMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
      rfl, accept_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, hrax⟩ =>
      ⟨hpc, hrax, ArenaReadsOuts.empty⟩)
    (checkCoreExt_sundance_nv_accept_of_host x64BenchAbi cceX64Cert
      h 0 cceImg_hc cceImg_hload.labels_unique acceptState0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl (by decide) hmem)

private theorem nvAccept_pinned :
    cceImg.Returns (pinnedSem cceImg.hostOf) "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvAcceptProbBytes, nvAcceptCertBytes]
      { rc := 1#64 } := by
  obtain ⟨off, hent, hoff⟩ :=
    cceImg_ok.entry_ok "cpc_check_sundance_core_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvAccept_conforming
  exact x64V2_returns_of_eventually (hostOf := cceImg.hostOf) 0x400000 cceImg_hfit0
    cceImg_hload off hent hoff acceptInBufs acceptScrBufs acceptState0 0x1234 R hconf
    (nvAccept_hev off hent)

/-- Closed host-free x86-64 operational `byteSem` `Returns` witness for accepting UNSAT
certificate (`nvAcceptProbBytes` / `nvAcceptCertBytes`, `rax = 1#64`, `<= std3`). -/
public theorem checkCoreExtX64_returns_accept :
    cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvAcceptProbBytes, nvAcceptCertBytes]
      { rc := 1#64 } :=
  returns_byteSem_of_pinned (checkCoreExtX64_pinned_spec nvWorkLen)
    cceImg_ok.size_lt nvAcceptDom cce_noBareRelLabel nvAccept_pinned

private def rejectInBufs : List (BitVec 64 × List UInt8) :=
  [(nvProbPtr, nvRejectProbBytes), (nvRejectCertPtr, nvRejectCertBytes)]

private def rejectScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvWorkPtr, nvWorkBs)]

private noncomputable def rejectState0 : MachineData :=
  { regs := { rdi := 0x1100, rsi := 4, rdx := 0x1104, rcx := 0,
              r8 := 0x1000, r9 := 256, rsp := 0x20008 },
    dmem := nvRejectMem.union (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) }

private theorem rejectBufs_arenaMem :
    (arenaMem rejectInBufs ⋆ arenaMem rejectScrBufs) nvRejectMem := by
  have hl_w : nvWorkBs.length = 256 := nvWorkBs_length
  have hl_p : nvRejectProbBytes.length = 4 := nvRejectProbBytes_length
  have hsep := Mem.At_append_sep nvWorkBs nvRejectProbBytes nvWorkPtr (by rw [hl_w, hl_p]; decide)
  have hadr : nvWorkPtr + BitVec.ofNat 64 nvWorkBs.length = nvProbPtr := by
    rw [hl_w]; rfl
  have hself : Eq (nvRejectSlabBytes.At nvWorkPtr) nvRejectMem := rfl
  rw [show nvRejectSlabBytes = nvWorkBs ++ nvRejectProbBytes from rfl, hsep, hadr] at hself
  dsimp only [rejectInBufs, rejectScrBufs, arenaMem, nvRejectCertBytes]
  rw [← eq_nil_At nvRejectCertPtr, sep_emp, sep_emp, sep_emp]
  exact sep_cast hself (sep_comm _ _)

private theorem reject_disj :
    nvRejectMem.inter (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) = ∅ :=
  mem_At_inter_empty nvRejectSlabBytes
    ((stackZeros maxNativeStack ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++ [])
    nvWorkPtr (sp0Ptr - BitVec.ofNat 64 maxNativeStack)
    (by
      have hlen : nvRejectSlabBytes.length = 260 := by
        rw [nvRejectSlabBytes, List.length_append, nvWorkBs_length, nvRejectProbBytes_length]
      have hsp : (sp0Ptr - BitVec.ofNat 64 maxNativeStack).toNat = 0x18008 := by
        unfold sp0Ptr maxNativeStack; decide
      have hwk : nvWorkPtr.toNat = 0x1000 := rfl
      omega)
    (by
      rw [List.length_append, List.length_append, stackZeros_length, Int.toBytes_length,
        List.length_nil]
      unfold sp0Ptr maxNativeStack; decide)

private theorem reject_dmem_max :
    (rejectState0.dmem =⋆
      (arenaMem rejectInBufs ⋆ arenaMem rejectScrBufs) ⋆
      x64BenchAbi.entryFrame rejectState0 0x1234 maxNativeStack ⋆ emp) := by
  rw [sep_assoc, sep_iff]
  refine ⟨nvRejectMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
    rfl, reject_disj, rejectBufs_arenaMem, ?_⟩
  rw [sep_emp]; exact x64InitMemAt_entryFrame rejectState0 rfl

private theorem nvReject_conforming :
    ∃ R, X64ConformingCall cceImg 0x400000 (checkCoreExtSundanceAbi nvWorkLen)
      #[nvRejectProbBytes, nvRejectCertBytes] rejectInBufs rejectScrBufs
      rejectState0 0x1234 maxNativeStack R := by
  refine ⟨emp,
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [rejectInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> decide
      no_wrap_scr := by
        intro b hb; simp only [rejectScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        rw [nvWorkBs_length]; decide
      abi_wf := by
        simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, checkCoreExtSundanceAbi,
          NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => rfl
        | 1, _, _ => rfl
        | 2, _, _ => rfl
        | 3, _, _ => rfl
        | 4, _, _ => rfl
        | 5, _, _ =>
          change rejectState0.regs.get64 .r9 = BitVec.ofNat 64 nvWorkBs.length
          rw [nvWorkBs_length]; rfl
      stack_pre := by decide
      mem_sep := reject_dmem_max }⟩

private theorem nvReject_hev (off : Nat)
    (hent : cceImg.entry? "cpc_check_sundance_core_bytes" = some off) :
    letI := cceImg.hostOf 0x400000
    Eventually (step1 (@Host.exe (cceImg.hostOf 0x400000)))
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 0#64 ∧
        ArenaReadsOuts st.data.dmem rejectScrBufs (checkCoreExtSundanceAbi nvWorkLen).outs #[])
      ⟨rejectState0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := cceImg_hload.entry_label_eq hent
  let h := cceImg.hostOf 0x400000
  have hboundLe : cceX64Cert.bound "cpc_check_sundance_core_bytes" ≤ maxNativeStack :=
    Nat.le_trans (cceX64Cert.bound_le_max "cpc_check_sundance_core_bytes") (by decide)
  obtain ⟨Plo, hShrink⟩ := x64Machine.shrink_entryFrame rejectState0 0x1234
    (cceX64Cert.bound "cpc_check_sundance_core_bytes") maxNativeStack hboundLe (by decide)
    (x64InitMemAt sp0Ptr maxNativeStack 0x1234 []) (x64InitMemAt_entryFrame rejectState0 rfl)
  have hmem : (rejectState0.dmem =⋆ Eq nvRejectMem ⋆
      x64BenchAbi.entryFrame rejectState0 0x1234
        (cceX64Cert.bound "cpc_check_sundance_core_bytes") ⋆ Plo) := by
    rw [sep_assoc, sep_iff]
    refine ⟨nvRejectMem, x64InitMemAt sp0Ptr maxNativeStack 0x1234 [],
      rfl, reject_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, hrax⟩ =>
      ⟨hpc, hrax, ArenaReadsOuts.empty⟩)
    (checkCoreExt_sundance_nv_reject_of_host x64BenchAbi cceX64Cert
      h 0 cceImg_hc cceImg_hload.labels_unique rejectState0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl (by decide) hmem)

private theorem nvReject_pinned :
    cceImg.Returns (pinnedSem cceImg.hostOf) "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvRejectProbBytes, nvRejectCertBytes]
      { rc := 0#64 } := by
  obtain ⟨off, hent, hoff⟩ :=
    cceImg_ok.entry_ok "cpc_check_sundance_core_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvReject_conforming
  exact x64V2_returns_of_eventually (hostOf := cceImg.hostOf) 0x400000 cceImg_hfit0
    cceImg_hload off hent hoff rejectInBufs rejectScrBufs rejectState0 0x1234 R hconf
    (nvReject_hev off hent)

/-- Closed host-free x86-64 operational `byteSem` `Returns` witness for rejecting malformed
header (`nvRejectProbBytes = [0, 0, 0, 0]`, `rax = 0#64`, `<= std3`). -/
public theorem checkCoreExtX64_returns_reject :
    cceImg.Returns byteSem "cpc_check_sundance_core_bytes"
      (checkCoreExtSundanceAbi nvWorkLen) #[nvRejectProbBytes, nvRejectCertBytes]
      { rc := 0#64 } :=
  returns_byteSem_of_pinned (checkCoreExtX64_pinned_spec nvWorkLen)
    cceImg_ok.size_lt nvRejectDom cce_noBareRelLabel nvReject_pinned

end LeanQbe.T.Amd64.Examples.NativeCheckCoreExt
