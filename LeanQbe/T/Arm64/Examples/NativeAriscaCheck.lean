/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
public import LeanQbe.T.Arm64.AriscaCert
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Arm64.AriscaCert
meta import LeanQbe.T.Native.ExecConfig

/-!
# Closed AArch64 Realization of ARiSCA Checker (`LeanQbe.T.Arm64.Examples.NativeAriscaCheck`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `ariscaImg`: kernel-validated `Nat`-literal image of `Arm64.AriscaCert.ariscaArm64Cert.code`.
- `ariscaReal : Realization byteSem ariscaUnit`: closed host-free realization for
  `["arisca_check_bytes"]`, checked for `abiClean` (`x18`/`d8–d15`/raw-data cleanliness).
- Closed operational `ByteSteps` (`byteSem`) `Returns` witnesses for accepting `2×2` unsigned
  multiplier (`20#64`) and rejecting header (`0#64`), plus `consistent` and `NativeProc.Returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeAriscaCheck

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
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native
open LeanQbe.T.Arm64.AriscaCert

private theorem ariscaCode_unique : ∀ (i j : Nat) (l : String),
    ariscaArm64Cert.code[i]? = some (.label l) →
    ariscaArm64Cert.code[j]? = some (.label l) → i = j := by
  have hpart := checkLinkList_parts ariscaArm64Cert.linkCheck
  intro i j l hi hj
  have h := compileModule_labelsUnique armLabelClean
    ariscaArm64Cert.compiled.compileModule_eq hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩) i j l
  simp only [List.map_nil, List.append_nil] at h
  exact h hi hj

private noncomputable def segs0 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [AriscaCertS0.cert.part0, AriscaCertFnParseArt.cert, AriscaCertS1.cert.part0]

private noncomputable def segs1 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [AriscaCertFnSortCombine.cert, AriscaCertS1.cert.part1, AriscaCertFnApply.cert]

private noncomputable def segs2 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [AriscaCertS2.cert.part0, AriscaCertFnBuildSp0.cert]

private noncomputable def segs3 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [AriscaCertS2.cert.part1, AriscaCertFnBuildR.cert, AriscaCertFnTtsim.cert]

private noncomputable def segs4 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [AriscaCertS3.cert.part0, AriscaCertFnDcanon.cert, AriscaCertS3.cert.part1]

private noncomputable def segs5 : List (SegChunks armTarget armLegalTarget [] 0 2048) :=
  [AriscaCertFnDoGate.cert, AriscaCertS4.cert.part0]

private noncomputable def ds0 : _root_.Program := chunksCode (SegChunks.allChunks segs0)
private noncomputable def ds1 : _root_.Program := chunksCode (SegChunks.allChunks segs1)
private noncomputable def ds2 : _root_.Program := chunksCode (SegChunks.allChunks segs2)
private noncomputable def ds3 : _root_.Program := chunksCode (SegChunks.allChunks segs3)
private noncomputable def ds4 : _root_.Program := chunksCode (SegChunks.allChunks segs4)
private noncomputable def ds5 : _root_.Program := chunksCode (SegChunks.allChunks segs5)

private theorem ariscaSegs_eq :
    ariscaArm64Segs = segs0 ++ (segs1 ++ (segs2 ++ (segs3 ++ (segs4 ++ segs5)))) := rfl

private theorem ariscaCode_eq_flatten :
    ariscaArm64Cert.code = [ds0, ds1, ds2, ds3, ds4, ds5].flatten := by
  change chunksCode (SegChunks.allChunks ariscaArm64Segs) =
    ds0 ++ (ds1 ++ (ds2 ++ (ds3 ++ (ds4 ++ (ds5 ++ [])))))
  rw [ariscaSegs_eq]
  simp only [SegChunks.allChunks_append, SegChunks.chunksCode_append,
    ds0, ds1, ds2, ds3, ds4, ds5, List.append_nil]

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_meta_shard sk0 := ds0
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_meta_shard sk1 := ds1
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_meta_shard sk2 := ds2
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_meta_shard sk3 := ds3
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_meta_shard sk4 := ds4
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_meta_shard sk5 := ds5

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_img_meta ariscaMeta := [sk0, sk1, sk2, sk3, sk4, sk5]
  exports ["arisca_check_bytes"] allowDup

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_encode_shard enc0 := ds0 from ariscaMeta at 0
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_encode_shard enc1 := ds1 from ariscaMeta at 1
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_encode_shard enc2 := ds2 from ariscaMeta at 2
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_encode_shard enc3 := ds3 from ariscaMeta at 3
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_encode_shard enc4 := ds4 from ariscaMeta at 4
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_encode_shard enc5 := ds5 from ariscaMeta at 5

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_img_lit ariscaImg := ariscaMeta
  with [enc0, enc1, enc2, enc3, enc4, enc5]
  exports ["arisca_check_bytes"]

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_walk_shard wk0 := ds0 on ariscaImg using ariscaMeta at 0
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_walk_shard wk1 := ds1 on ariscaImg using ariscaMeta at 1
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_walk_shard wk2 := ds2 on ariscaImg using ariscaMeta at 2
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_walk_shard wk3 := ds3 on ariscaImg using ariscaMeta at 3
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_walk_shard wk4 := ds4 on ariscaImg using ariscaMeta at 4
open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_walk_shard wk5 := ds5 on ariscaImg using ariscaMeta at 5

open LeanQbe.T.Arm64.AsmV2.ImageCheck in
arm64_chain_image ariscaImg := ariscaArm64Cert.code
  from [ds0, ds1, ds2, ds3, ds4, ds5]
  with [wk0, wk1, wk2, wk3, wk4, wk5]
  unique ariscaCode_unique
  proof ariscaCode_eq_flatten

private theorem abiClean_ds0 : abiClean ds0 = true := by t_kernel_rfl
private theorem abiClean_ds1 : abiClean ds1 = true := by t_kernel_rfl
private theorem abiClean_ds2 : abiClean ds2 = true := by t_kernel_rfl
private theorem abiClean_ds3 : abiClean ds3 = true := by t_kernel_rfl
private theorem abiClean_ds4 : abiClean ds4 = true := by t_kernel_rfl
private theorem abiClean_ds5 : abiClean ds5 = true := by t_kernel_rfl

public theorem arisca_abiClean : abiClean ariscaArm64Cert.code = true := by
  rw [ariscaCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, abiClean_append,
    abiClean_ds0, abiClean_ds1, abiClean_ds2, abiClean_ds3, abiClean_ds4, abiClean_ds5,
    Bool.and_self]

private theorem noLitAddr_ds0 : noLitAddrProg ds0 = true := by t_kernel_rfl
private theorem noLitAddr_ds1 : noLitAddrProg ds1 = true := by t_kernel_rfl
private theorem noLitAddr_ds2 : noLitAddrProg ds2 = true := by t_kernel_rfl
private theorem noLitAddr_ds3 : noLitAddrProg ds3 = true := by t_kernel_rfl
private theorem noLitAddr_ds4 : noLitAddrProg ds4 = true := by t_kernel_rfl
private theorem noLitAddr_ds5 : noLitAddrProg ds5 = true := by t_kernel_rfl
private theorem noLitAddr_pool : noLitAddrProg ariscaImg.poolTail = true := by t_kernel_rfl

public theorem arisca_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + ariscaImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf ariscaImg.core base).prog = true := by
  intro base _
  rw [imageHostOf_prog, noLitAddrProg_append, ariscaCode_eq_flatten]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, noLitAddrProg_append,
    noLitAddr_ds0, noLitAddr_ds1, noLitAddr_ds2, noLitAddr_ds3, noLitAddr_ds4, noLitAddr_ds5,
    noLitAddr_pool, Bool.and_self]

public theorem ariscaImg_ok : ImageOk ariscaImg.image ["arisca_check_bytes"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat ariscaImg.core)

/-- Closed host-free AArch64 realization of `ariscaUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runAttested`'s kernel reduction). -/
@[expose, native_realization] public noncomputable def ariscaReal :
    Realization byteSem ariscaUnit :=
  realizeLinked ariscaUnit ariscaArm64Cert (Nat.le_refl _)
    ariscaImg.image ["arisca_check_bytes"] ariscaImg_ok
    (imageHostOf ariscaImg.core) ariscaImg.hosts arisca_abiClean arisca_noLitAddr

/-- Host-pinned AArch64 `CodeImage.Spec` for `arisca_check_bytes`. -/
public theorem ariscaArm64_pinned_spec (workLen : Nat := 16000) :
    ariscaImg.image.Spec (pinnedSem (imageHostOf ariscaImg.core)) (ariscaDom workLen)
      "arisca_check_bytes" (ariscaAbi workLen) ariscaPost :=
  spec_of_linkedCert ariscaUnit ariscaArm64Cert (Nat.le_refl _)
    ariscaImg_ok ariscaImg.hosts List.mem_cons_self (arisca_callSpec workLen)

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `arisca_check_bytes`. -/
public theorem ariscaArm64_spec (workLen : Nat := 16000) :
    ariscaImg.image.Spec byteSem (ariscaDom workLen) "arisca_check_bytes"
      (ariscaAbi workLen) ariscaPost :=
  ariscaReal.lift List.mem_cons_self (arisca_callSpec workLen)

/-- Consistency: no contract of `arisca_check_bytes` is vacuous on admitted inputs. -/
public theorem ariscaArm64_consistent :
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
    let s := armInitState maxNativeStack ariscaNvPayload ariscaNvArgs
    s.regs.SP.toBitVec = 0x1000#64 ∧
    (s.dmem =⋆ Eq (ariscaNvPayload.At 0x1000#64) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - b)).At
        (0x1000#64 - BitVec.ofNat 64 maxNativeStack))) := by
  let s := armInitState maxNativeStack ariscaNvPayload ariscaNvArgs
  have hspBv : s.regs.SP.toBitVec = 0x1000#64 :=
    armInit.get_sp maxNativeStack ariscaNvPayload ariscaNvArgs
  have hpayLen : ariscaNvPayload.length ≤ maxNativeArenaBytes :=
    Nat.le_trans ariscaNvPayload_length (by decide)
  refine ⟨hspBv, ?_⟩; rw [hspBv]
  exact arm64_initMem_split_bound ariscaNvPayload b hb hpayLen

private theorem nvReject_conforming :
    ∃ R, Arm64ConformingCall ariscaImg.image 0x400000 (ariscaAbi 4096)
      #[nvAigBytes, nvArtBytes] nvRejectInBufs nvRejectScrBufs
      (armInitState maxNativeStack ariscaNvPayload ariscaNvArgs) 0x1234 maxNativeStack R := by
  let s := armInitState maxNativeStack ariscaNvPayload ariscaNvArgs
  obtain ⟨hspBv, hsplit⟩ := nvReject_init_mem maxNativeStack (Nat.le_refl _)
  have hspU64 : s.regs.SP = 0x1000 := UInt64.toBitVec_inj.mp hspBv
  have hraReg : s.regs.X30 = (0x1234 : Int64).toUInt64 := UInt64.toBitVec_inj.mp
    (armInit.raReg maxNativeStack ariscaNvPayload ariscaNvArgs)
  have hmemA : s.dmem =⋆
      (arenaMem nvRejectInBufs ⋆ arenaMem nvRejectScrBufs) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 maxNativeStack) maxNativeStack ⋆
      Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
        (0x1000#64 - BitVec.ofNat 64 maxNativeStack)) :=
    sep_mono (fun _ hL => sep_mono (fun _ heq => heq ▸ nvRejectBufs_arenaMem) hL) hsplit
  have hargsIn := armInit.argsIn maxNativeStack ariscaNvPayload ariscaNvArgs (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : armTarget.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr (.reg .X0), .gpr (.reg .X1), .gpr (.reg .X2),
            .gpr (.reg .X3), .gpr (.reg .X4), .gpr (.reg .X5), ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hx0, _ | ⟨hx1, _ | ⟨hx2, _ | ⟨hx3, _ | ⟨hx4, _ | ⟨hx5, _⟩⟩⟩⟩⟩⟩
  refine ⟨Eq (((stackZeros maxNativeStack).take (maxNativeStack - maxNativeStack)).At
      (0x1000#64 - BitVec.ofNat 64 maxNativeStack)),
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
        | 0, _, _ => exact hx0.2
        | 1, _, _ => exact hx1.2
        | 2, _, _ => exact hx2.2
        | 3, _, _ => exact hx3.2
        | 4, _, _ => exact hx4.2
        | 5, _, _ =>
          change (s.regs.getXReg .X5).toBitVec =
            BitVec.ofNat 64 (List.replicate 4096 (0 : UInt8)).length
          rw [List.length_replicate]; exact hx5.2
      stack_pre := ⟨hraReg, by rw [hspU64]; decide⟩
      mem_sep := hmemA }⟩

private theorem ariscaImg_hosts :
    HostsImage ariscaImg.image ariscaArm64Cert.code (imageHostOf ariscaImg.core) :=
  ariscaImg.hosts

private theorem nvReject_hfit0 :
    (0x400000 : Int64).toUInt64.toNat + ariscaImg.image.text.size < 2 ^ 64 := by
  have hsz : ariscaImg.image.text.size < 2 ^ 63 := ariscaImg_ok.size_lt
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsz _) (by decide)

private theorem nvReject_hc :
    ariscaArm64Cert.code.IsInfixAt (imageHostOf ariscaImg.core 0x400000).prog 0 :=
  (ariscaImg_hosts 0x400000 nvReject_hfit0).1

private theorem nvReject_hload :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel ariscaImg.image 0x400000
      (imageHostOf ariscaImg.core 0x400000) :=
  (ariscaImg_hosts 0x400000 nvReject_hfit0).2

private theorem nvReject_hev (off : Nat)
    (hent : ariscaImg.image.entry? "arisca_check_bytes" = some off) :
    letI := imageHostOf ariscaImg.core 0x400000
    Eventually (step1 (@Host.exe (imageHostOf ariscaImg.core 0x400000)))
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 0#64 ∧
        ArenaReadsOuts st.data.dmem nvRejectScrBufs (ariscaAbi 4096).outs #[])
      ⟨armInitState maxNativeStack ariscaNvPayload ariscaNvArgs,
        (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := nvReject_hload.entry_label_eq hent
  let h := imageHostOf ariscaImg.core 0x400000
  let s := armInitState maxNativeStack ariscaNvPayload ariscaNvArgs
  have hboundLe : ariscaArm64Cert.bound "arisca_check_bytes" ≤ maxNativeStack :=
    ariscaArm64Cert.bound_le_max "arisca_check_bytes"
  obtain ⟨hspBv, hmem⟩ := nvReject_init_mem (ariscaArm64Cert.bound "arisca_check_bytes") hboundLe
  have hspU64 : s.regs.SP = 0x1000 := UInt64.toBitVec_inj.mp hspBv
  have hraReg : s.regs.X30 = (0x1234 : Int64).toUInt64 := UInt64.toBitVec_inj.mp
    (armInit.raReg maxNativeStack ariscaNvPayload ariscaNvArgs)
  have hargsIn := armInit.argsIn maxNativeStack ariscaNvPayload ariscaNvArgs (by decide)
  rcases hargsIn with ⟨locs, hlocs, htrel⟩
  have hassign : armTarget.toIsa.assignArgs [i64, i64, i64, i64, i64, i64] =
      some (.gpr (.reg .X0), .gpr (.reg .X1), .gpr (.reg .X2),
            .gpr (.reg .X3), .gpr (.reg .X4), .gpr (.reg .X5), ()) := rfl
  rw [hassign] at hlocs
  have hlocsEq := Option.some.inj hlocs.symm; subst hlocsEq
  rcases htrel with _ | ⟨hx0, _ | ⟨hx1, _ | ⟨hx2, _ | ⟨hx3, _ | ⟨hx4, _ | ⟨hx5, _⟩⟩⟩⟩⟩⟩
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, hx0', _⟩ =>
      ⟨hpc, hx0', ArenaReadsOuts.empty⟩)
    (arisca_check_bytes_reject_nv_host_abi arm64BenchAbi ariscaArm64Cert
      ariscaArm64_legalSigAll h 0 nvReject_hc nvReject_hload.labels_unique s 0x1234 _
      hx0.2 hx1.2 hx2.2 hx3.2 hx4.2 hx5.2 ⟨hraReg, by rw [hspU64]; decide⟩ hmem)

private theorem nvReject_pinned :
    ariscaImg.image.Returns (pinnedSem (imageHostOf ariscaImg.core))
      "arisca_check_bytes" (ariscaAbi 4096) #[nvAigBytes, nvArtBytes] { rc := 0#64 } := by
  obtain ⟨off, hent, hoff⟩ := ariscaImg_ok.entry_ok "arisca_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvReject_conforming
  exact arm64V2_returns_of_eventually (hostOf := imageHostOf ariscaImg.core) 0x400000
    nvReject_hfit0 off hent hoff nvRejectInBufs nvRejectScrBufs
    (armInitState maxNativeStack ariscaNvPayload ariscaNvArgs) 0x1234 R
    nvReject_hload hconf (nvReject_hev off hent)

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for rejecting header
(`nvArtBytes = [0,0,0,0]`, `X0 = 0#64`). -/
public theorem ariscaArm64_returns_reject :
    ariscaImg.image.Returns byteSem "arisca_check_bytes" (ariscaAbi 4096)
      #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  returns_byteSem_of_pinned (ariscaArm64_pinned_spec 4096)
    ariscaImg_ok.size_lt ariscaDom_nvReject arisca_noLitAddr nvReject_pinned

private def nvMul2InBufs : List (BitVec 64 × List UInt8) :=
  [(nvMul2AigPtr, nvMul2AigBytes), (nvMul2ArtPtr, nvMul2ArtBytes)]

private def nvMul2ScrBufs : List (BitVec 64 × List UInt8) :=
  [(nvMul2WorkPtr, List.replicate 16000 0)]

private noncomputable def mul2State0 : MachineData :=
  { regs := { X0 := 0x10000, X1 := 48, X2 := 0x10030, X3 := 248,
              X4 := 0x10128, X5 := 16000, SP := 0x1000, X30 := (0x1234 : Int64).toUInt64 },
    dmem := (nvMul2Payload.At nvMul2AigPtr).union (armInitMem maxNativeStack []) }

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
    (nvMul2Payload.At nvMul2AigPtr).inter (armInitMem maxNativeStack []) = ∅ :=
  disjoint_symm (mem_At_inter_empty (stackZeros maxNativeStack ++ []) nvMul2Payload
    (0x1000#64 - BitVec.ofNat 64 maxNativeStack) nvMul2AigPtr
    (by rw [List.length_append, stackZeros_length, List.length_nil]; decide)
    (by rw [nvMul2Payload_length]; decide))

private theorem mul2_entryFrame_max :
    (arm64BenchAbi.entryFrame mul2State0 0x1234 maxNativeStack)
      (armInitMem maxNativeStack []) := by
  have hs := armInitMem_entry maxNativeStack [] (by decide) (by decide)
  rw [← eq_nil_At 0x1000#64, emp_sep, sep_emp] at hs
  dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds] at hs
  rw [region_zero, sep_emp] at hs
  exact hs

private theorem mul2_dmem_max :
    (mul2State0.dmem =⋆
      (arenaMem nvMul2InBufs ⋆ arenaMem nvMul2ScrBufs) ⋆
      arm64BenchAbi.entryFrame mul2State0 0x1234 maxNativeStack ⋆ emp) := by
  rw [sep_assoc, sep_iff]
  refine ⟨nvMul2Payload.At nvMul2AigPtr, armInitMem maxNativeStack [],
    rfl, mul2_disj, nvMul2Bufs_arenaMem, ?_⟩
  rw [sep_emp]; exact mul2_entryFrame_max

private theorem nvMul2_conforming :
    ∃ R, Arm64ConformingCall ariscaImg.image 0x400000 (ariscaAbi 16000)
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
          change (mul2State0.regs.getXReg .X1).toBitVec =
            BitVec.ofNat 64 nvMul2AigBytes.length
          rw [nvMul2AigBytes_length]; rfl
        | 2, _, _ => rfl
        | 3, _, _ =>
          change (mul2State0.regs.getXReg .X3).toBitVec =
            BitVec.ofNat 64 nvMul2ArtBytes.length
          rw [nvMul2ArtBytes_length]; rfl
        | 4, _, _ => rfl
        | 5, _, _ =>
          change (mul2State0.regs.getXReg .X5).toBitVec =
            BitVec.ofNat 64 (List.replicate 16000 (0 : UInt8)).length
          rw [List.length_replicate]; rfl
      stack_pre := ⟨rfl, by decide⟩
      mem_sep := mul2_dmem_max }⟩

private theorem nvMul2_hev (off : Nat)
    (hent : ariscaImg.image.entry? "arisca_check_bytes" = some off) :
    letI := imageHostOf ariscaImg.core 0x400000
    Eventually (step1 (@Host.exe (imageHostOf ariscaImg.core 0x400000)))
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 20#64 ∧
        ArenaReadsOuts st.data.dmem nvMul2ScrBufs (ariscaAbi 16000).outs #[])
      ⟨mul2State0, (0x400000 : Int64) + Int64.ofNat off⟩ := by
  obtain ⟨hlbl, _⟩ := nvReject_hload.entry_label_eq hent
  let h := imageHostOf ariscaImg.core 0x400000
  have hb : ariscaArm64Cert.bound "arisca_check_bytes" = 672 := ariscaArm64_entry_bound
  obtain ⟨Plo, hShrink⟩ := arm64Machine.shrink_entryFrame mul2State0 0x1234 672 maxNativeStack
    (by decide) (by decide) (armInitMem maxNativeStack []) mul2_entryFrame_max
  have hmem : (mul2State0.dmem =⋆ Eq (nvMul2Payload.At nvMul2AigPtr) ⋆
      arm64BenchAbi.entryFrame mul2State0 0x1234
        (ariscaArm64Cert.bound "arisca_check_bytes") ⋆ Plo) := by
    rw [hb, sep_assoc, sep_iff]
    refine ⟨nvMul2Payload.At nvMul2AigPtr, armInitMem maxNativeStack [],
      rfl, mul2_disj, rfl, ?_⟩
    exact sep_cast hShrink (sep_comm _ _)
  letI : _root_.Host := h; rw [← hlbl]
  refine eventually_weaken _ _ _ _ (fun _ ⟨hpc, hx0, _⟩ =>
      ⟨hpc, hx0, ArenaReadsOuts.empty⟩)
    (arisca_check_bytes_accept_mul2_abi arm64BenchAbi ariscaArm64Cert ariscaArm64_legalSigAll
      h 0 nvReject_hc nvReject_hload.labels_unique mul2State0 0x1234 Plo
      rfl rfl rfl rfl rfl rfl ⟨rfl, by decide⟩ hmem)

private theorem nvMul2_pinned :
    ariscaImg.image.Returns (pinnedSem (imageHostOf ariscaImg.core))
      "arisca_check_bytes" (ariscaAbi 16000) #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } := by
  obtain ⟨off, hent, hoff⟩ := ariscaImg_ok.entry_ok "arisca_check_bytes" List.mem_cons_self
  obtain ⟨R, hconf⟩ := nvMul2_conforming
  exact arm64V2_returns_of_eventually (hostOf := imageHostOf ariscaImg.core) 0x400000
    nvReject_hfit0 off hent hoff nvMul2InBufs nvMul2ScrBufs mul2State0 0x1234 R
    nvReject_hload hconf (nvMul2_hev off hent)

/-- Closed host-free AArch64 operational `ByteSteps` `Returns` witness for accepting `2×2`
unsigned multiplier (`nvMul2AigBytes` / `nvMul2ArtBytes`, `X0 = 20#64`). -/
public theorem ariscaArm64_returns_accept_mul2 :
    ariscaImg.image.Returns byteSem "arisca_check_bytes" (ariscaAbi 16000)
      #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  returns_byteSem_of_pinned (ariscaArm64_pinned_spec 16000)
    ariscaImg_ok.size_lt ariscaDom_nvMul2 arisca_noLitAddr nvMul2_pinned

/-- Closed arch-free `NativeProc.Returns` witness for accepting `2×2` unsigned multiplier lifted
from the AArch64 realization. -/
public theorem ariscaProc_arm64_returns_accept_mul2 :
    (ariscaProc 16000).Returns #[nvMul2AigBytes, nvMul2ArtBytes] { rc := 20#64 } :=
  let hfn : (ariscaProc 16000).fn ∈ ariscaReal.exports := List.mem_cons_self
  ariscaReal.returns (P := ariscaProc 16000) hfn ariscaDom_nvMul2 ariscaArm64_returns_accept_mul2

/-- Closed arch-free `NativeProc.Returns` witness for rejecting header lifted from the AArch64
realization. -/
public theorem ariscaProc_arm64_returns_reject :
    (ariscaProc 4096).Returns #[nvAigBytes, nvArtBytes] { rc := 0#64 } :=
  let hfn : (ariscaProc 4096).fn ∈ ariscaReal.exports := List.mem_cons_self
  ariscaReal.returns (P := ariscaProc 4096) hfn ariscaDom_nvReject ariscaArm64_returns_reject

end LeanQbe.T.Arm64.Examples.NativeAriscaCheck
