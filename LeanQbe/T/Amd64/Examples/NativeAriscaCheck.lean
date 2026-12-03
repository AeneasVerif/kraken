/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
public import LeanQbe.T.Amd64.AriscaCert
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Amd64.AriscaCert
meta import LeanQbe.T.Native.ExecConfig

/-!
# Closed x86-64 Realization of ARiSCA Checker (`LeanQbe.T.Amd64.Examples.NativeAriscaCheck`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `ariscaImg`: kernel-validated `Nat`-literal image of `Amd64.AriscaCert.ariscaX64Cert.code`.
- `ariscaReal : Realization byteSem ariscaUnit`: closed host-free realization for
  `["arisca_check_bytes"]`, checked for `abiClean` (`DF`/`MXCSR`/raw-data cleanliness).
- Closed operational `ByteSteps` (`byteSem`) `Returns` witnesses for accepting `2×2` unsigned
  multiplier (`20#64`) and rejecting header (`0#64`), plus `consistent` and `NativeProc.Returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeAriscaCheck

open Std Std.ExtHashMap
open Kraken
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.CertBridge
open LeanQbe.T.Examples.Arisca.Proofs.FullNvMem
open LeanQbe.T.Examples.Arisca.Proofs.FullNv
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AriscaCert

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
private noncomputable def segs0 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [AriscaCertS0.cert.part0, AriscaCertFnParseArt.cert, AriscaCertS1.cert.part0]

private noncomputable def segs1 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [AriscaCertFnSortCombine.cert, AriscaCertS1.cert.part1, AriscaCertFnApply.cert]

private noncomputable def segs2 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [AriscaCertS2.cert.part0, AriscaCertFnBuildSp0.cert]

private noncomputable def segs3 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [AriscaCertS2.cert.part1, AriscaCertFnBuildR.cert, AriscaCertFnTtsim.cert]

private noncomputable def segs4 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [AriscaCertS3.cert.part0, AriscaCertFnDcanon.cert, AriscaCertS3.cert.part1]

private noncomputable def segs5 : List (SegChunks x64Target x64LegalTarget [] 0 2048) :=
  [AriscaCertFnDoGate.cert, AriscaCertS4.cert.part0]

private noncomputable def ds0 : _root_.Program := chunksCode (SegChunks.allChunks segs0)
private noncomputable def ds1 : _root_.Program := chunksCode (SegChunks.allChunks segs1)
private noncomputable def ds2 : _root_.Program := chunksCode (SegChunks.allChunks segs2)
private noncomputable def ds3 : _root_.Program := chunksCode (SegChunks.allChunks segs3)
private noncomputable def ds4 : _root_.Program := chunksCode (SegChunks.allChunks segs4)
private noncomputable def ds5 : _root_.Program := chunksCode (SegChunks.allChunks segs5)

private theorem ariscaSegs_eq :
    ariscaX64Segs = segs0 ++ (segs1 ++ (segs2 ++ (segs3 ++ (segs4 ++ segs5)))) := rfl

private theorem ariscaCode_eq_flatten :
    ariscaX64Cert.code = [ds0, ds1, ds2, ds3, ds4, ds5].flatten := by
  change chunksCode (SegChunks.allChunks ariscaX64Segs) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ (ds5 ++ [])))))
  rw [ariscaSegs_eq]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, ds5, List.append_nil]

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk0 := ds0
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk1 := ds1
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk2 := ds2
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk3 := ds3
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk4 := ds4
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_sketch_shard sk5 := ds5

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_img_meta ariscaMeta := [sk0, sk1, sk2, sk3, sk4, sk5]
  exports ["arisca_check_bytes"] (sortSlices := 6)

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc0 := ds0 from ariscaMeta at 0
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc1 := ds1 from ariscaMeta at 1
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc2 := ds2 from ariscaMeta at 2
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc3 := ds3 from ariscaMeta at 3
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc4 := ds4 from ariscaMeta at 4
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_encode_shard enc5 := ds5 from ariscaMeta at 5

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_img_lit ariscaImg := ariscaMeta
  with [enc0.rawNat, enc1.rawNat, enc2.rawNat, enc3.rawNat, enc4.rawNat, enc5.rawNat]
  exports ["arisca_check_bytes"]

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk0 := ds0 with enc0 on ariscaImg using ariscaMeta at 0
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk1 := ds1 with enc1 on ariscaImg using ariscaMeta at 1
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk2 := ds2 with enc2 on ariscaImg using ariscaMeta at 2
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk3 := ds3 with enc3 on ariscaImg using ariscaMeta at 3
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk4 := ds4 with enc4 on ariscaImg using ariscaMeta at 4
open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_check_shard chk5 := ds5 with enc5 on ariscaImg using ariscaMeta at 5

open LeanQbe.T.Amd64.AsmV2.ImageCheck in
x64_chain_image ariscaImg := ariscaX64Cert.code
  from [ds0, ds1, ds2, ds3, ds4, ds5]
  with [chk0, chk1, chk2, chk3, chk4, chk5]
  using ariscaMeta
  proof ariscaCode_eq_flatten

private theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
private theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
private theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl

public theorem arisca_abiClean : abiClean ariscaX64Cert.code = true := by
  rw [ariscaCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    Bool.and_self]

private theorem noBareRel_ds0 : noBareRelLabelProg ds0 = true := by t_kernel_rfl
private theorem noBareRel_ds1 : noBareRelLabelProg ds1 = true := by t_kernel_rfl
private theorem noBareRel_ds2 : noBareRelLabelProg ds2 = true := by t_kernel_rfl
private theorem noBareRel_ds3 : noBareRelLabelProg ds3 = true := by t_kernel_rfl
private theorem noBareRel_ds4 : noBareRelLabelProg ds4 = true := by t_kernel_rfl
private theorem noBareRel_ds5 : noBareRelLabelProg ds5 = true := by t_kernel_rfl

public theorem arisca_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + ariscaImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (ariscaImg.hostOf base).prog = true := by
  intro base _
  change noBareRelLabelProg ariscaX64Cert.code = true
  rw [ariscaCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noBareRelLabelProg_append,
    noBareRel_ds0, noBareRel_ds1, noBareRel_ds2, noBareRel_ds3, noBareRel_ds4, noBareRel_ds5,
    Bool.and_self]

public theorem ariscaImg_ok : ImageOk ariscaImg ["arisca_check_bytes"] :=
  ImageOk.of_checkValidNat ariscaImg.valid

/-- Closed host-free x86-64 realization of `ariscaUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction). -/
@[expose, native_realization] public noncomputable def ariscaReal :
    Realization byteSem ariscaUnit :=
  realizeLinked ariscaUnit ariscaX64Cert (Nat.le_refl _)
    ariscaImg ["arisca_check_bytes"] ariscaImg_ok
    ariscaImg.hostOf ariscaImg.loaded arisca_abiClean arisca_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `arisca_check_bytes`. -/
public theorem ariscaX64_pinned_spec (workLen : Nat := 16000) :
    ariscaImg.Spec (pinnedSem ariscaImg.hostOf) (ariscaDom workLen) "arisca_check_bytes"
      (ariscaAbi workLen) ariscaPost :=
  spec_of_linkedCert ariscaUnit ariscaX64Cert (Nat.le_refl _)
    ariscaImg_ok ariscaImg.loaded List.mem_cons_self
    (arisca_callSpec workLen)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `arisca_check_bytes`. -/
public theorem ariscaX64_spec (workLen : Nat := 16000) :
    ariscaImg.Spec byteSem (ariscaDom workLen) "arisca_check_bytes"
      (ariscaAbi workLen) ariscaPost :=
  ariscaReal.lift List.mem_cons_self (arisca_callSpec workLen)

/-- Consistency: no contract of `arisca_check_bytes` is vacuous on admitted inputs. -/
public theorem ariscaX64_consistent :
    ¬ QbeCallSpec ariscaUnit "arisca_check_bytes" (ariscaAbi 16000) (ariscaDom 16000)
        (fun _ _ => False) := by
  intro h
  have hfn : "arisca_check_bytes" ∈ ariscaReal.exports := List.mem_cons_self
  exact CodeImage.domOk_not_spec_false ariscaDom_nvMul2 (ariscaReal.lift hfn h)

/-! ## Concrete Reject (`0#64`) & Accept (`20#64`) `byteSem` `Returns` Witnesses -/

private def nvRejectInBufs : List (BitVec 64 × List UInt8) :=
  [(ariscaNvAigPtr, nvAigBytes), (ariscaNvArtPtr, nvArtBytes)]

private def nvRejectScrBufs : List (BitVec 64 × List UInt8) :=
  [(ariscaNvWorkPtr, List.replicate 4096 0)]

private theorem nvRejectBufs_arenaMem :
    (arenaMem nvRejectInBufs ⋆ arenaMem nvRejectScrBufs)
      (ariscaNvPayload.At 0x1000#64) := by
  have hl_aig : nvAigBytes.length = 18 := rfl
  have hl_art : nvArtBytes.length = 4 := rfl
  have hl_rep : (List.replicate 0x1000 (0 : UInt8)).length = 0x1000 := List.length_replicate
  have hlen1 : nvAigBytes.length + (nvArtBytes ++ List.replicate 0x1000 (0 : UInt8)).length ≤
      2 ^ 64 := by
    rw [List.length_append, hl_aig, hl_art, hl_rep]; decide
  have hlen2 : nvArtBytes.length + (List.replicate 0x1000 (0 : UInt8)).length ≤ 2 ^ 64 := by
    rw [hl_art, hl_rep]; decide
  have hsep1 := Mem.At_append_sep nvAigBytes
    (nvArtBytes ++ List.replicate 0x1000 (0 : UInt8)) ariscaNvAigPtr hlen1
  have hsep2 := Mem.At_append_sep nvArtBytes
    (List.replicate 0x1000 (0 : UInt8)) ariscaNvArtPtr hlen2
  have hadr1 : ariscaNvAigPtr + BitVec.ofNat 64 nvAigBytes.length = ariscaNvArtPtr := by
    rw [hl_aig]; rfl
  have hadr2 : ariscaNvArtPtr + BitVec.ofNat 64 nvArtBytes.length = ariscaNvWorkPtr := by
    rw [hl_art]; rfl
  have hself : Eq ((nvAigBytes ++ nvArtBytes ++ List.replicate 0x1000 (0 : UInt8)).At
      ariscaNvAigPtr) (ariscaNvPayload.At 0x1000#64) := rfl
  rw [List.append_assoc, hsep1, hadr1, hsep2, hadr2] at hself
  dsimp only [nvRejectInBufs, nvRejectScrBufs, arenaMem]
  rw [show (4096 : Nat) = 0x1000 from rfl, sep_emp, sep_emp]
  exact sep_cast hself (by ac_rfl)

private theorem nvReject_init_mem (b : Nat) (hb : b ≤ maxNativeStack) :
    let s := x64InitState maxNativeStack ariscaNvPayload ariscaNvArgs
    s.regs.get64 .rsp = 0x0ff8#64 ∧
    (s.dmem =⋆ Eq (ariscaNvPayload.At 0x1000#64) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 b) b ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack))) := by
  let s := x64InitState maxNativeStack ariscaNvPayload ariscaNvArgs
  have hspEq : s.regs.get64 .rsp = 0x0ff8#64 :=
    x64Init.get_sp maxNativeStack ariscaNvPayload ariscaNvArgs
  have hpayLen : ariscaNvPayload.length ≤ maxNativeArenaBytes :=
    Nat.le_trans ariscaNvPayload_length (by decide)
  refine ⟨hspEq, ?_⟩; rw [hspEq]
  exact x64_initMem_split_bound 0x1234 ariscaNvPayload b hb hpayLen

private theorem nvReject_conforming :
    ∃ R, X64ConformingCall ariscaImg 0x400000 (ariscaAbi 4096) #[nvAigBytes, nvArtBytes]
      nvRejectInBufs nvRejectScrBufs
      (x64InitState maxNativeStack ariscaNvPayload ariscaNvArgs) 0x1234 maxNativeStack R := by
  let s := x64InitState maxNativeStack ariscaNvPayload ariscaNvArgs
  obtain ⟨hspEq, hsplit⟩ := nvReject_init_mem maxNativeStack (Nat.le_refl _)
  have hmemA : s.dmem =⋆
      (arenaMem nvRejectInBufs ⋆ arenaMem nvRejectScrBufs) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
        cell64 (s.regs.get64 .rsp) (0x1234 : Int64).toBitVec) ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)) :=
    sep_mono (fun _ hL => sep_mono (fun _ heq => heq ▸ nvRejectBufs_arenaMem) hL) hsplit
  have hargsIn := x64Init.argsIn maxNativeStack ariscaNvPayload ariscaNvArgs (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
  refine ⟨Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack)),
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [nvRejectInBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;> decide
      no_wrap_scr := by
        intro b hb; simp only [nvRejectScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        rw [show (List.replicate 4096 (0 : UInt8)).length = 4096 from List.length_replicate]
        decide
      abi_wf := by
        simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, ariscaAbi, NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => exact hrdi.2
        | 1, _, _ => exact hrsi.2
        | 2, _, _ => exact hrdx.2
        | 3, _, _ => exact hrcx.2
        | 4, _, _ => exact hr8.2
        | 5, _, _ =>
          change s.regs.get64 .r9 = BitVec.ofNat 64 (List.replicate 4096 (0 : UInt8)).length
          rw [List.length_replicate]; exact hr9.2
      stack_pre := by dsimp only [x64Machine, x64BenchAbi]; rw [hspEq]; decide
      mem_sep := hmemA }⟩

private theorem ariscaImg_hosts :
    HostsImage ariscaImg ariscaX64Cert.code ariscaImg.hostOf :=
  ariscaImg.loaded

private theorem nvReject_hfit0 :
    (0x400000 : Int64).toUInt64.toNat + ariscaImg.text.size < 2 ^ 64 := by
  have hsz : ariscaImg.text.size < 2 ^ 63 := ariscaImg_ok.size_lt
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsz _) (by decide)

private theorem nvReject_hc :
    ariscaX64Cert.code.IsInfixAt (ariscaImg.hostOf 0x400000).prog 0 :=
  (ariscaImg_hosts 0x400000 nvReject_hfit0).1

private theorem nvReject_hload :
    X64V2CodeLoaded XedKrakenDecodeRel ariscaImg 0x400000 (ariscaImg.hostOf 0x400000) :=
  (ariscaImg_hosts 0x400000 nvReject_hfit0).2

private theorem nvReject_hev (off : Nat) (hent : ariscaImg.entry? "arisca_check_bytes" = some off) :
    letI := ariscaImg.hostOf 0x400000
    Eventually (step1 (@Host.exe (ariscaImg.hostOf 0x400000)))
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 0#64 ∧
        ArenaReadsOuts st.data.dmem nvRejectScrBufs (ariscaAbi 4096).outs #[])
      ⟨x64InitState maxNativeStack ariscaNvPayload ariscaNvArgs,
        (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := nvReject_hload.entry_label_eq hent
  let h := ariscaImg.hostOf 0x400000
  let s := x64InitState maxNativeStack ariscaNvPayload ariscaNvArgs
  have hboundLe : ariscaX64Cert.bound "arisca_check_bytes" ≤ maxNativeStack :=
    ariscaX64Cert.bound_le_max "arisca_check_bytes"
  obtain ⟨hspEq, hmem⟩ := nvReject_init_mem (ariscaX64Cert.bound "arisca_check_bytes") hboundLe
  have hargsIn := x64Init.argsIn maxNativeStack ariscaNvPayload ariscaNvArgs (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : x64Target.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr .rdi, .gpr .rsi, .gpr .rdx, .gpr .rcx, .gpr .r8, .gpr .r9, ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hrdi, _ | ⟨hrsi, _ | ⟨hrdx, _ | ⟨hrcx, _ | ⟨hr8, _ | ⟨hr9, _⟩⟩⟩⟩⟩⟩
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, hrax, _⟩ =>
      ⟨hpc, hrax, ArenaReadsOuts.empty⟩)
    (arisca_check_bytes_reject_nv_host_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll
      h 0 nvReject_hc nvReject_hload.labels_unique s 0x1234 _
      hrdi.2 hrsi.2 hrdx.2 hrcx.2 hr8.2 hr9.2
      (by dsimp only [x64Machine, x64BenchAbi]; rw [hspEq]; decide) hmem)

private theorem nvReject_pinned :
    ariscaImg.Returns (pinnedSem ariscaImg.hostOf) "arisca_check_bytes"
      (ariscaAbi 4096) #[nvAigBytes, nvArtBytes] { rc := 0#64 } := by
  obtain ⟨off, hent, hoff⟩ := ariscaImg_ok.entry_ok "arisca_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvReject_conforming
  exact x64V2_returns_of_eventually (hostOf := ariscaImg.hostOf) 0x400000 nvReject_hfit0
    nvReject_hload off hent hoff nvRejectInBufs nvRejectScrBufs
    (x64InitState maxNativeStack ariscaNvPayload ariscaNvArgs) 0x1234 R hconf
    (nvReject_hev off hent)

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for rejecting header
(`nvArtBytes = [0,0,0,0]`, `rax = 0#64`). -/
public theorem ariscaX64_returns_reject :
    ariscaImg.Returns byteSem "arisca_check_bytes" (ariscaAbi 4096)
      #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  returns_byteSem_of_pinned (ariscaX64_pinned_spec 4096)
    ariscaImg_ok.size_lt ariscaDom_nvReject arisca_noBareRelLabel
    nvReject_pinned

private def nvMul2InBufs : List (BitVec 64 × List UInt8) :=
  [(nvMul2AigPtr, nvMul2AigBytes), (nvMul2ArtPtr, nvMul2ArtBytes)]

private def nvMul2ScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvMul2WorkPtr, List.replicate 16000 0)]

private noncomputable def mul2State0 : MachineData :=
  { regs := { rdi := 0x10000, rsi := 48, rdx := 0x10030, rcx := 248,
              r8 := 0x10128, r9 := 16000, rsp := 0x0ff8 },
    dmem := (nvMul2Payload.At nvMul2AigPtr).union
      (x64InitMem maxNativeStack 0x1234 []) }

private theorem nvMul2Bufs_arenaMem :
    (arenaMem nvMul2InBufs ⋆ arenaMem nvMul2ScrBufs)
      (nvMul2Payload.At nvMul2AigPtr) := by
  have hl_aig : nvMul2AigBytes.length = 48 := nvMul2AigBytes_length
  have hl_art : nvMul2ArtBytes.length = 248 := nvMul2ArtBytes_length
  have hl_rep : (List.replicate 16000 (0 : UInt8)).length = 16000 := List.length_replicate
  have hlen1 : nvMul2AigBytes.length + (nvMul2ArtBytes ++ List.replicate 16000 (0 : UInt8)).length ≤
      2 ^ 64 := by
    rw [List.length_append, hl_aig, hl_art, hl_rep]; decide
  have hlen2 : nvMul2ArtBytes.length + (List.replicate 16000 (0 : UInt8)).length ≤ 2 ^ 64 := by
    rw [hl_art, hl_rep]; decide
  have hsep1 := Mem.At_append_sep nvMul2AigBytes
    (nvMul2ArtBytes ++ List.replicate 16000 (0 : UInt8)) nvMul2AigPtr hlen1
  have hsep2 := Mem.At_append_sep nvMul2ArtBytes
    (List.replicate 16000 (0 : UInt8)) nvMul2ArtPtr hlen2
  have hadr1 : nvMul2AigPtr + BitVec.ofNat 64 nvMul2AigBytes.length = nvMul2ArtPtr := by
    rw [hl_aig]; rfl
  have hadr2 : nvMul2ArtPtr + BitVec.ofNat 64 nvMul2ArtBytes.length = nvMul2WorkPtr := by
    rw [hl_art]; rfl
  have hself : Eq ((nvMul2AigBytes ++ nvMul2ArtBytes ++ List.replicate 16000 (0 : UInt8)).At
      nvMul2AigPtr) (nvMul2Payload.At nvMul2AigPtr) := rfl
  rw [List.append_assoc, hsep1, hadr1, hsep2, hadr2] at hself
  dsimp only [nvMul2InBufs, nvMul2ScrBufs, arenaMem]
  rw [sep_emp, sep_emp]
  exact sep_cast hself (by ac_rfl)

private theorem mul2_disj :
    (nvMul2Payload.At nvMul2AigPtr).inter (x64InitMem maxNativeStack 0x1234 []) = ∅ :=
  disjoint_symm (mem_At_inter_empty
    ((stackZeros maxNativeStack ++ Int.toBytes 8 (0x1234 : Int64).toBitVec.toInt) ++ [])
    nvMul2Payload (0x0ff8#64 - BitVec.ofNat 64 maxNativeStack) nvMul2AigPtr
    (by rw [List.length_append, List.length_append, stackZeros_length, Int.toBytes_length,
          List.length_nil]; decide)
    (by rw [nvMul2Payload_length]; decide))

private theorem mul2_dmem_max :
    (mul2State0.dmem =⋆
      (arenaMem nvMul2InBufs ⋆ arenaMem nvMul2ScrBufs) ⋆
      x64BenchAbi.entryFrame mul2State0 0x1234 maxNativeStack ⋆ emp) := by
  have hStack : (x64BenchAbi.entryFrame mul2State0 0x1234 maxNativeStack ⋆ emp)
      (x64InitMem maxNativeStack 0x1234 []) := by
    have hs := x64InitMem_entry maxNativeStack 0x1234 [] (by decide) (by decide)
    rw [← eq_nil_At 0x1000#64, emp_sep] at hs
    exact hs
  rw [sep_assoc, sep_iff]
  refine ⟨nvMul2Payload.At nvMul2AigPtr, x64InitMem maxNativeStack 0x1234 [],
    rfl, mul2_disj, nvMul2Bufs_arenaMem, hStack⟩

private theorem nvMul2_conforming :
    ∃ R, X64ConformingCall ariscaImg 0x400000 (ariscaAbi 16000)
      #[nvMul2AigBytes, nvMul2ArtBytes] nvMul2InBufs nvMul2ScrBufs
      mul2State0 0x1234 maxNativeStack R := by
  refine ⟨emp,
    { matches_inputs := ⟨rfl, fun i hi => by match i, hi with | 0, _ => rfl | 1, _ => rfl⟩
      matches_scratch := ⟨rfl, fun j hj => by match j, hj with | 0, _ => rfl⟩
      no_wrap_in := by
        intro b hb; simp only [nvMul2InBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · rw [nvMul2AigBytes_length]; decide
        · rw [nvMul2ArtBytes_length]; decide
      no_wrap_scr := by
        intro b hb; simp only [nvMul2ScrBufs, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl
        rw [show (List.replicate 16000 (0 : UInt8)).length = 16000 from List.length_replicate]
        decide
      abi_wf := by
        simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, ariscaAbi, NativeAbi.ofArgs]
      ra_outside := Or.inl (by decide)
      args_in := fun i hi h6 => by
        match i, hi, h6 with
        | 0, _, _ => rfl
        | 1, _, _ =>
          change mul2State0.regs.get64 .rsi = BitVec.ofNat 64 nvMul2AigBytes.length
          rw [nvMul2AigBytes_length]; rfl
        | 2, _, _ => rfl
        | 3, _, _ =>
          change mul2State0.regs.get64 .rcx = BitVec.ofNat 64 nvMul2ArtBytes.length
          rw [nvMul2ArtBytes_length]; rfl
        | 4, _, _ => rfl
        | 5, _, _ =>
          change mul2State0.regs.get64 .r9 =
            BitVec.ofNat 64 (List.replicate 16000 (0 : UInt8)).length
          rw [List.length_replicate]; rfl
      stack_pre := by decide
      mem_sep := mul2_dmem_max }⟩

private theorem nvMul2_hev (off : Nat) (hent : ariscaImg.entry? "arisca_check_bytes" = some off) :
    letI := ariscaImg.hostOf 0x400000
    Eventually (step1 (@Host.exe (ariscaImg.hostOf 0x400000)))
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 20#64 ∧
        ArenaReadsOuts st.data.dmem nvMul2ScrBufs (ariscaAbi 16000).outs #[])
      ⟨mul2State0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := nvReject_hload.entry_label_eq hent
  let h := ariscaImg.hostOf 0x400000
  have hb : ariscaX64Cert.bound "arisca_check_bytes" = 704 := ariscaX64_entry_bound
  have hStackMax : (x64BenchAbi.entryFrame mul2State0 0x1234 maxNativeStack)
      (x64InitMem maxNativeStack 0x1234 []) := by
    have hs := x64InitMem_entry maxNativeStack 0x1234 [] (by decide) (by decide)
    rw [← eq_nil_At 0x1000#64, emp_sep, sep_emp] at hs
    exact hs
  obtain ⟨Plo, hShrink⟩ := x64Machine.shrink_entryFrame mul2State0 0x1234 704 maxNativeStack
    (by decide) (by decide) (x64InitMem maxNativeStack 0x1234 []) hStackMax
  have hmem : (mul2State0.dmem =⋆ Eq (nvMul2Payload.At nvMul2AigPtr) ⋆
      x64BenchAbi.entryFrame mul2State0 0x1234
        (ariscaX64Cert.bound "arisca_check_bytes") ⋆ Plo) := by
    rw [hb, sep_assoc, sep_iff]
    refine ⟨nvMul2Payload.At nvMul2AigPtr, x64InitMem maxNativeStack 0x1234 [],
      rfl, mul2_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, hrax, _⟩ =>
      ⟨hpc, hrax, ArenaReadsOuts.empty⟩)
    (arisca_check_bytes_accept_mul2_abi x64BenchAbi ariscaX64Cert ariscaX64_legalSigAll
      h 0 nvReject_hc nvReject_hload.labels_unique mul2State0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl (by decide) hmem)

private theorem nvMul2_pinned :
    ariscaImg.Returns (pinnedSem ariscaImg.hostOf) "arisca_check_bytes"
      (ariscaAbi 16000) #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } := by
  obtain ⟨off, hent, hoff⟩ := ariscaImg_ok.entry_ok "arisca_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvMul2_conforming
  exact x64V2_returns_of_eventually (hostOf := ariscaImg.hostOf) 0x400000 nvReject_hfit0
    nvReject_hload off hent hoff nvMul2InBufs nvMul2ScrBufs mul2State0 0x1234 R hconf
    (nvMul2_hev off hent)

/-- Closed host-free x86-64 operational `ByteSteps` `Returns` witness for accepting `2×2` unsigned
multiplier (`nvMul2AigBytes` / `nvMul2ArtBytes`, `rax = 20#64`). -/
public theorem ariscaX64_returns_accept_mul2 :
    ariscaImg.Returns byteSem "arisca_check_bytes" (ariscaAbi 16000)
      #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  returns_byteSem_of_pinned (ariscaX64_pinned_spec 16000)
    ariscaImg_ok.size_lt ariscaDom_nvMul2 arisca_noBareRelLabel
    nvMul2_pinned

/-- Closed arch-free `NativeProc.Returns` witness for accepting `2×2` unsigned multiplier lifted
from the x86-64 realization. -/
public theorem ariscaProc_x64_returns_accept_mul2 :
    (ariscaProc 16000).Returns #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  let hfn : (ariscaProc 16000).fn ∈ ariscaReal.exports := List.mem_cons_self
  ariscaReal.returns (P := ariscaProc 16000) hfn ariscaDom_nvMul2 ariscaX64_returns_accept_mul2

/-- Closed arch-free `NativeProc.Returns` witness for rejecting header lifted from the x86-64
realization. -/
public theorem ariscaProc_x64_returns_reject :
    (ariscaProc 4096).Returns #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  let hfn : (ariscaProc 4096).fn ∈ ariscaReal.exports := List.mem_cons_self
  ariscaReal.returns (P := ariscaProc 4096) hfn ariscaDom_nvReject ariscaX64_returns_reject

end LeanQbe.T.Amd64.Examples.NativeAriscaCheck
